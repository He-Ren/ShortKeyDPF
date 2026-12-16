"""Three-party, two-private DPF compiler. Research demonstration, Python 3.10+.

This tests the compiler with a simple parity-table PIR. It does NOT implement
Ragavan's asymptotic DEPIR. SHAKE is an illustrative tree expander, not a
security proof or a production cryptographic implementation.
"""

from collections import Counter
from dataclasses import dataclass
from hashlib import shake_256
from itertools import product
from secrets import randbits, token_bytes

SEED_BYTES = 16
EDGES = ((0, 1), (1, 2), (2, 0))


def xor(a, b):
    return bytes(x ^ y for x, y in zip(a, b, strict=True))


def expand(seed):
    """Stand-in for G: lambda -> 2*lambda+2, parsed as two (seed, bit) pairs."""
    b = SEED_BYTES
    out = shake_256(b"triangle-dpf-demo-v1" + seed).digest(2*b + 1)
    return ((out[:b], out[-1] & 1), (out[b:2*b], (out[-1] >> 1) & 1))


@dataclass(frozen=True)
class BitKey:
    seed: bytes
    side: int
    corrections: tuple


def descend(child, parent_bit, cw, direction):
    seed, bit = child
    if parent_bit:
        return xor(seed, cw[0]), bit ^ cw[1 + direction]
    return seed, bit


def gen2(address, depth):
    """Two keys whose control bits XOR to one exactly at address."""
    assert 0 <= address < 1 << depth
    roots = (token_bytes(SEED_BYTES), token_bytes(SEED_BYTES))
    active = [(roots[i], i) for i in range(2)]
    cws = []
    for level in reversed(range(depth)):
        keep = (address >> level) & 1
        lose = 1 - keep
        left, right = [expand(s) for s, _ in active]
        cw = (xor(left[lose][0], right[lose][0]),
              left[0][1] ^ right[0][1] ^ (keep == 0),
              left[1][1] ^ right[1][1] ^ (keep == 1))
        cws.append(cw)
        active = [descend(children[keep], active[i][1], cw, keep)
                  for i, children in enumerate((left, right))]
    return tuple(BitKey(roots[i], i, tuple(cws)) for i in range(2))


def eval2_all(key):
    """Bit j is the output of this key on j. Padding bits are harmless."""
    states = [(key.seed, key.side)]
    for cw in key.corrections:
        states = [descend(child, bit, cw, d) for seed, bit in states
                  for d, child in enumerate(expand(seed))]
    return sum(bit << j for j, (_, bit) in enumerate(states))


@dataclass(frozen=True)
class ParityPIR:
    """Block table of parities, with n-bit DB split into b-bit blocks.

    Each of three servers reads one cell per block. Queries are two random
    masks and their XOR with the unit vector. Any two masks are uniform.
    Storage M = T*2^b, probes T = ceil(n/b), b = ceil(log2 n) by default.
    Coefficients deliberately depend on the target. They must stay hidden.
    """
    n: int
    b: int

    def __post_init__(self):
        assert self.n >= 1 and self.b >= 1

    @property
    def t(self):
        return (self.n + self.b - 1) // self.b

    @property
    def m(self):
        return self.t << self.b

    def table(self, db):
        """Bit 0 reserved for dummy. Bit j>=1 is the public dictionary cell."""
        assert 0 <= db < 1 << self.n
        value = 0
        for block in range(self.t):
            for mask in range(1 << self.b):
                j = 1 + (block << self.b) + mask
                value |= (((db >> (block * self.b)) & mask).bit_count() & 1) << j
        return value

    def query(self, target, coins=None):
        assert 0 <= target < self.n
        bits = self.t * self.b
        u, v = (randbits(bits), randbits(bits)) if coins is None else coins
        masks = (u, v, u ^ v ^ (1 << target))
        addresses = tuple(tuple(1 + (r << self.b) +
                                ((w >> (r * self.b)) & ((1 << self.b) - 1))
                                for r in range(self.t)) for w in masks)
        # Non-target block coefficients vanish, but their slots remain.
        coef = (1 << (target // self.b),) * 3
        return addresses, coef


def split_lists(pir, target, beta, coins=None, masks=None):
    """Return dealer-only edge lists. Only two-party keys leave the dealer."""
    assert beta in (0, 1)
    addresses, coeff = pir.query(target, coins)
    if masks is None:
        masks = tuple(randbits(pir.t) for _ in range(3))
    def slots(i, weight):
        return tuple(a if weight >> r & 1 else 0 for r, a in enumerate(addresses[i]))
    # At vertex i the outgoing edge gets the mask, incoming gets mask + beta*c_i.
    return tuple(slots(i, masks[i]) + slots(j, masks[j] ^ (beta * coeff[j]))
                 for i, j in EDGES)


def gen3(pir, target, beta):
    keys = [[], [], []]
    for (i, j), slots in zip(EDGES, split_lists(pir, target, beta), strict=True):
        assert len(slots) == 2 * pir.t
        for address in slots:
            ki, kj = gen2(address, pir.m.bit_length())
            keys[i].append(ki)
            keys[j].append(kj)
    return tuple(tuple(key) for key in keys)


def local_weights(key):
    """Optional per-party cache. Can be recomputed using only this key."""
    w = 0
    for subkey in key:
        w ^= eval2_all(subkey)
    return w


def eval3(pir, key, x):
    assert 0 <= x < pir.n
    return (local_weights(key) & pir.table(1 << x)).bit_count() & 1


def check_complete_edge():
    """Exact enumeration before the inner DPF for all targets, beta and pairs."""
    pir = ParityPIR(2, 1)
    reference = None
    cases = 0
    for target, beta in product(range(2), repeat=2):
        counts = [Counter() for _ in EDGES]
        for u, v, r0, r1, r2 in product(range(4), repeat=5):
            lists = split_lists(pir, target, beta, (u, v), (r0, r1, r2))
            for counter, seq in zip(counts, lists, strict=True):
                counter[seq] += 1
            vec = 0
            for seq in lists:
                for a in seq:
                    vec ^= 1 << a
            for x in range(2):
                assert ((vec & pir.table(1 << x)).bit_count() & 1) == beta * (x == target)
            cases += 1
        if reference is None:
            reference = counts
        assert counts == reference
    print(f"Complete-edge distributions and masked reconstruction: {cases} cases OK")


def self_test():
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are enabled")
    for depth in range(1, 8):
        for a in range(1 << depth):
            k0, k1 = gen2(a, depth)
            assert eval2_all(k0) ^ eval2_all(k1) == 1 << a
    print("Two-party DPF: all 254 target addresses at depths 1 through 7 OK")
    check_complete_edge()
    count = 0
    for n in (1, 2, 3, 4, 5, 8, 9, 13, 17):
        pir = ParityPIR(n, max(1, (n - 1).bit_length()))
        columns = [pir.table(1 << x) for x in range(n)]
        for target, beta in product(range(n), (0, 1)):
            keys = gen3(pir, target, beta)
            assert all(len(k) == 4 * pir.t for k in keys)
            assert sum(eval3(pir, k, target) for k in keys) % 2 == beta
            weights = [local_weights(k) for k in keys]
            for x, col in enumerate(columns):
                bit = sum((w & col).bit_count() for w in weights) % 2
                assert bit == (beta * (x == target))
                count += 1
    print(f"Three-party local evaluation: {count} (N, target, payload, x) cases OK")
    print("Toy PIR only. These tests do not prove PRG security or the DEPIR bound.")


if __name__ == "__main__":
    self_test()
