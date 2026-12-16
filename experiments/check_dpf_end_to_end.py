"""Exhaustively check the seed-recursion and fingerprint experiments at toy sizes.

Run python -B check_dpf_end_to_end.py next to check_nested_seeds.py.
No Lean, third-party packages, network, persistent cache, or secret data needed.
These tests address correctness and finite counting, not computational privacy.
"""
from collections import Counter
from functools import lru_cache
from itertools import product

from check_nested_seeds import (
    generate, evaluate, hash_stream, width, check_field, require, compress_three,
    recover_three, FIELD_BITS
)


class Tape:
    def __init__(self, k, raw):
        self.k = k
        self.raw = raw
        self.used = 0

    def getrandbits(self, k):
        require(k == self.k, ("wrong seed width", k))
        self.used += k
        return (self.raw >> (self.used - k)) & ((1 << k) - 1)


def cases(m, k, n):
    size = 2 * (m - 1) * k
    for raw, a, b in product(range(1 << size), range(1 << n), range(2)):
        tape = Tape(k, raw)
        seeds, cw = generate(m, k, n, a, b, tape)
        require(tape.used == size and len(seeds) == m, "randomness or key count")
        yield tuple(seeds), cw, a, b


def lookup(strings, z):
    # A tag has to identify one distinct CW, not one generating tape.
    d = {}
    for w in strings:
        h = hash_stream(w, z)
        d[h] = w if h not in d else None
    return d


def exhaustive(m, k, n):
    T = width(k, n) + (m - 2) * width(k, k)
    s = 2 * (m - 1) * k + n + 1
    require(FIELD_BITS >= s + k + T.bit_length(), "size inequality")
    freq = Counter(w for _, w, _, _ in cases(m, k, n))
    require(sum(freq.values()) == 1 << s, "tape count")
    require(max(freq).bit_length() <= T, "bit budget")
    tables = {z: lookup(freq, z) for z in (0, 1, 2, 0xC01D5EED)}
    # For these small values, evaluation at X has no reduction in GF(2^32).
    require(T <= FIELD_BITS and len(tables[2]) == len(freq), "separating fallback")
    require(None in tables[0].values(), "negative collision control")
    encoded = {}
    for w in freq:
        # Force the collision branch. The decoder will be given only (z, tag).
        for z in (0, 1, 2):
            tag = hash_stream(w, z)
            if tables[z].get(tag) == w:
                encoded[w] = (z, tag)
                break
        require(w in encoded, "no separating point")

    @lru_cache(None)
    def local(party, seed, z, tag):
        w = tables[z][tag]
        require(w is not None, "ambiguous public word")
        return sum(evaluate(m, k, n, w, party, seed, x) << x for x in range(1 << n))

    count = repairs = pir_checks = 0
    # Each server can compute its own answer with only its local key and db.
    # Exhaust all databases on the four-record domain and mix dense and sparse
    # databases on eight records. Both possible values of beta are tested.
    dbs = range(16) if n == 2 else (0, 1, 0x12, 0x39, 0x80, 0xAA, 0xFF)
    for seeds, w, a, b in cases(m, k, n):
        z, tag = encoded[w]
        repairs += int(z != 0)
        shares = [local(i, seed, z, tag) for i, seed in enumerate(seeds)]
        out = 0
        for share in shares:
            out ^= share
        require(out == b << a, (m, k, n, a, b, seeds, out))
        for db in dbs:
            ans = 0
            for share in shares:
                ans ^= (share & db).bit_count() & 1
            require(ans == (b & (db >> a)), (m, k, n, a, b, db, ans))
            pir_checks += 1
        count += 1 << n
    require(repairs > 0, "collision path not exercised")
    print(f"m={m} k={k} n={n}: {1<<s} tapes, {len(freq)} distinct CW, "
          f"{repairs} repaired, {count} output bits, {pir_checks} PIR checks PASS")
    return count


def all_field_points():
    # Use GF(2^12) for all z and all tapes at n=2,k=1,m=3.
    # Modulus X^12 + X^6 + X^4 + X + 1. Multiplication is independent of
    # check_nested_seeds.py. Check every nonzero element is a unit by
    # verifying that multiplication by X permutes the entire nonzero field.
    def times_x(v):
        return (v << 1) ^ (0x1053 if v & 0x800 else 0)

    powers = [1]
    for _ in range(4094):
        powers.append(times_x(powers[-1]))
    require(len(set(powers)) == 4095 and times_x(powers[-1]) == 1, "field generator")
    k, n, m = 1, 2, 3
    T, s = 11, 7
    words = set(w for _, w, _, _ in cases(m, k, n))
    require(len(words) <= 1 << s and 2**12 >= (1 << (s+k)) * (T+1), "budget")
    counts = Counter()
    for j in range(4096):
        basis = [1] + [(powers[(j * i) % 4095] if j < 4095 else 0)
                       for i in range(1, T)]
        buckets = {}
        for w in words:
            tag = 0
            for i in range(T):
                if w >> i & 1:
                    tag ^= basis[i]
            buckets.setdefault(tag, []).append(w)
        for bucket in buckets.values():
            if len(bucket) > 1:
                counts.update(bucket)
    worst = max(counts.values())
    require(0 < worst <= (len(words)-1)*(T-1) <= 4096 >> k, "collision count")
    print(f"All 4096 field elements, {len(words)} CW, worst bad-z count {worst}, "
          f"union bound {(len(words)-1)*(T-1)} PASS")


def real_compression():
    m, k, n = 3, 2, 14
    T = width(k, n) + width(k, k)
    require(2 * FIELD_BITS < T, "must actually save bits")
    total = 0
    for target, beta in ((0, 0), (731, 1), ((1 << n) - 1, 1)):
        seeds, w = generate(m, k, n, target, beta, Tape(k, 0x93))
        z, tag, _ = compress_three(k, n, w, 0x19E12A33)
        restored = recover_three(k, n, z, tag)
        require(restored == w, (target, "decode"))
        for x in range(1 << n):
            value = 0
            for i, seed in enumerate(seeds):
                value ^= evaluate(m, k, n, restored, i, seed, x)
            require(value == beta * (x == target), (target, x))
            total += 1
    print(f"{T} -> {2 * FIELD_BITS} public bits, {total} output bits PASS")
    return total


if __name__ == "__main__":
    check_field()
    all_field_points()
    total = sum(exhaustive(*p) for p in ((3, 2, 3), (4, 2, 2), (5, 1, 3)))
    print("End-to-end total:", total + real_compression(), "output bits PASS")
