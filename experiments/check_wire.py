"""Deterministic bit-level check of Algorithm 1, using the padded PIR split.

Run python -B check_wire.py with Python 3.10+ in the experiments directory.
Each party gets one packed byte string. The decoder knows only its own
party number, the public parameters, and the public neighbor order.
SHAKE and fixed tapes serve as reproducible correctness tests only.
"""
from dataclasses import dataclass
from itertools import product
from random import Random

from check_owner_pir import require
from check_vector_dpf import (CompactPIR, make_public_tables, parity, query3,
                              tensor, xor_all)
from dpf_triangle import SEED_BYTES, descend, expand, xor


PARTIES = range(3)
KAPPA = 8 * SEED_BYTES
Q, B = 12, 88
SUBKEY = KAPPA + Q * (KAPPA + 2) + B
L = 4 * SUBKEY
MASK = (1 << B) - 1


def long(seed):
    """EdgeStretch.long for B <= kappa+2. Seed integers are big-endian."""
    (continuation, left_ctrl), (spare, right_ctrl) = expand(seed)
    chunk = left_ctrl | (right_ctrl << 1) | (int.from_bytes(spare, "big") << 2)
    return expand(continuation), chunk & MASK


@dataclass(frozen=True)
class Key:
    root: bytes
    corrections: tuple
    terminal: int


def generate_pair(address, payload, tape):
    """Two-party keys with the first root control 0 and the second 1."""
    roots = (tape.randbytes(SEED_BYTES), tape.randbytes(SEED_BYTES))
    nodes = [(roots[0], 0), (roots[1], 1)]
    corrections = []
    for level in reversed(range(Q)):
        keep = (address >> level) & 1
        lose = 1 - keep
        blocks = [long(seed)[0] for seed, _ in nodes]
        left, right = blocks
        cw = (xor(left[lose][0], right[lose][0]),
              left[0][1] ^ right[0][1] ^ int(keep == 0),
              left[1][1] ^ right[1][1] ^ int(keep == 1))
        corrections.append(cw)
        nodes = [descend(block[keep], ctrl, cw, keep)
                 for block, (_, ctrl) in zip(blocks, nodes, strict=True)]
    terminal = payload ^ xor_all(long(seed)[1] for seed, _ in nodes)
    return tuple(Key(root, tuple(corrections), terminal) for root in roots)


def vector(key, role):
    states = [(key.root, role)]
    for cw in key.corrections:
        states = [descend(child, ctrl, cw, d) for seed, ctrl in states
                  for d, child in enumerate(long(seed)[0])]
    return [long(seed)[1] ^ (key.terminal if ctrl else 0)
            for seed, ctrl in states]


def seed_bits(seed):
    return format(int.from_bytes(seed, "big"), f"0{KAPPA}b")


def wire(key):
    """Root and correction seeds MSB first, terminal coordinates in index order."""
    levels = "".join(seed_bits(seed) + str(c0) + str(c1)
                     for seed, c0, c1 in key.corrections)
    out = seed_bits(key.root) + levels + format(key.terminal, f"0{B}b")[::-1]
    require(len(out) == SUBKEY, "wrong subkey length")
    return out


def read_key(word):
    require(len(word) == SUBKEY, "incomplete subkey")
    root = int(word[:KAPPA], 2).to_bytes(SEED_BYTES, "big")
    offset = KAPPA
    corrections = []
    for _ in range(Q):
        end = offset + KAPPA
        delta = int(word[offset:end], 2).to_bytes(SEED_BYTES, "big")
        corrections.append((delta, int(word[end]), int(word[end + 1])))
        offset = end + 2
    return Key(root, tuple(corrections), int(word[offset:][::-1], 2))


def neighbors(i):
    return [j for j in PARTIES if j != i]


def pack_party(i, pairs):
    # Outgoing left endpoint, then incoming right endpoint, for each neighbor.
    out = "".join(wire(pairs[i, j][0]) + wire(pairs[j, i][1]) for j in neighbors(i))
    require(len(out) == L and L % 8 == 0, "wrong packet length")
    return int(out, 2).to_bytes(L // 8, "big")


def unpack_party(i, packet):
    require(len(packet) * 8 == L, "incomplete packet")
    word = format(int.from_bytes(packet, "big"), f"0{L}b")
    cursor = 0
    local = {}
    for j in neighbors(i):
        for edge in ((i, j), (j, i)):
            local[edge] = read_key(word[cursor:cursor + SUBKEY])
            cursor += SUBKEY
    require(cursor == len(word), "trailing packet bits")
    return local


def public_tables(P, R):
    top, second, third = make_public_tables(P, R)
    # Coordinate zero in each R.B-wide block holds the retained answer.
    padded = [[tensor(v, 1, R.B) for v in top[q & ((1 << P.q) - 1)]]
              for q in range(1 << Q)]
    return [padded, second, third]


def generate(P, R, a, beta, tape):
    q, c = query3(P, R, a, tape.getrandbits(P.q), tape.getrandbits(R.q))
    # The retained query is zero-padded above its low P.q bits.
    c[0] = tensor(c[0], 1, R.B)
    pairs, messages = {}, {}
    for i in PARTIES:
        mask = tape.getrandbits(B)
        payloads = (mask, mask ^ (beta * c[i]))
        for j, payload in zip(neighbors(i), payloads, strict=True):
            pairs[i, j] = generate_pair(q[i], payload, tape)
            messages[i, j] = (q[i], payload)
    packets = [pack_party(i, pairs) for i in PARTIES]
    for i, packet in enumerate(packets):
        decoded = unpack_party(i, packet)
        for edge, key in decoded.items():
            require(pairs[edge][int(i == edge[1])] == key, ("round trip", i, edge))
    return packets, messages


def local_eval(i, packet, public):
    """The test harness keeps each local vector for separate edge checks."""
    evaluations = {}
    out = 0
    for edge, key in unpack_party(i, packet).items():
        values = vector(key, int(i == edge[1]))
        evaluations[edge] = values
        for v, row in zip(values, public[edge[0]], strict=True):
            for x, column in enumerate(row):
                out ^= parity(v & column) << x
    return out, evaluations


def main():
    P = CompactPIR(3, [(0, 1), (2,)])
    R = CompactPIR(3, [(0,), (0,), (1,), (1,), (2,), (2,)])
    require((P.q, P.B, R.q, R.B) == (6, 4, 12, 22), "PIR inputs")
    require(P.q == R.w and Q == R.q and B == P.B * R.B, "split sizes")
    require((KAPPA, SUBKEY, L) == (128, 1776, 7104), "wire sizes")
    require(0 < B <= KAPPA + 2, "one spare chunk required")
    public = public_tables(P, R)
    points = addresses = transcripts = 0
    for a, beta in product(range(P.n), (0, 1)):
        tape = Random(20261217 + 2 * a + beta)
        packets, messages = generate(P, R, a, beta, tape)
        results = [local_eval(i, packets[i], public) for i in PARTIES]
        shares = [result[0] for result in results]
        for edge, (q, payload) in messages.items():
            left, right = (results[i][1][edge] for i in edge)
            for v, (u, w) in enumerate(zip(left, right, strict=True)):
                require(u ^ w == (payload if v == q else 0), ("edge", a, beta, edge, v))
                addresses += 1
        for x in range(P.n):
            require((xor_all(shares) >> x) & 1 == beta * (x == a), ("point", a, beta, x))
            points += 1
        if beta:
            upload = "".join(format(int.from_bytes(p, "big"), f"0{L}b") for p in packets)
            for db in range(1 << P.n):
                replies = "".join(str(parity(share & db)) for share in shares)
                transcript = upload + replies
                require(len(transcript) == 21315, "PIR transcript length")
                recovered = xor_all(map(int, transcript[-3:]))
                require(recovered == ((db >> a) & 1), ("PIR", a, db))
                transcripts += 1
    require((points, addresses, transcripts) == (32, 196608, 64), "case counts")
    print(f"PASS padded DPF q={Q} B={B} kappa={KAPPA} subkey_bits={SUBKEY} "
          f"party_bits={L} edge_addresses={addresses} points={points}")
    print(f"PASS PIR transcripts={transcripts} upload_bits={3*L} "
          f"reply_bits=3 total_bits={3*L+3}")


if __name__ == "__main__":
    main()
