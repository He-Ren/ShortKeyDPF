"""Small correctness tests for nested two-party DPF seeds, Python 3.10+.

Run python -B check_nested_seeds.py. Tiny SHAKE-based trees and reproducible
test randomness are used only to check identities. Local evaluation enumerates
the seed space. The optional public-word compressor also searches exhaustively.
These tests do not establish security or polynomial-time evaluation.
"""

from functools import lru_cache
from hashlib import shake_256
from itertools import product
from random import Random


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


@lru_cache(maxsize=None)
def expand(k, seed):
    """Two k-bit seeds with their low control bits, for the tiny test widths."""
    raw = shake_256(b"nested-seeds-v1" + bytes([k, seed])).digest(2)
    return tuple(x & ((1 << (k + 1)) - 1) for x in raw)


def child(state, direction, word, k):
    branch = expand(k, state >> 1)[direction]
    if state & 1:
        branch ^= ((word >> 2) << 1) | ((word >> direction) & 1)
    return branch


@lru_cache(maxsize=None)
def step(k, left, right, keep):
    a, b = expand(k, left >> 1), expand(k, right >> 1)
    diff = (a[1 - keep] ^ b[1 - keep]) >> 1
    word = (diff << 2) | (1 << keep)
    for d in (0, 1):
        word ^= ((a[d] ^ b[d]) & 1) << d
    return child(left, keep, word, k), child(right, keep, word, k), word


def pair_words(k, depth, roots, target, beta):
    """Pack the first level at low bits, followed by the final output correction."""
    left, right = roots[0] << 1, (roots[1] << 1) | 1
    words = 0
    for i in range(depth):
        keep = (target >> (depth - 1 - i)) & 1
        left, right, word = step(k, left, right, keep)
        words |= word << (i * (k + 2))
    final = beta ^ (((left ^ right) >> 1) & 1)
    return words | (final << (depth * (k + 2)))


def width(k, depth):
    return depth * (k + 2) + 1


def generate(m, k, n, target, beta, rng):
    """At each layer keep the left root and share the right root in the next."""
    private = []
    public = offset = 0
    for depth in [n] + [k] * (m - 2):
        roots = rng.getrandbits(k), rng.getrandbits(k)
        private.append(roots[0])
        public |= pair_words(k, depth, roots, target, beta) << offset
        offset += width(k, depth)
        target, beta = roots[1], 1
    private.append(target)
    return private, public


@lru_cache(maxsize=8192)
def point(k, depth, words, side, seed, x):
    state = (seed << 1) | side
    for i in reversed(range(depth)):
        word = words & ((1 << (k + 2)) - 1)
        state = child(state, (x >> i) & 1, word, k)
        words >>= k + 2
    return ((state >> 1) & 1) ^ ((state & 1) & words)


def evaluate(m, k, n, public, party, seed, x):
    """Use one party's private seed. Propagate right-hand tables from the root."""
    weights = None
    for layer in range(m - 1):
        depth = n if layer == 0 else k
        size = width(k, depth)
        words = public & ((1 << size) - 1)
        public >>= size

        def contribution(side, root):
            if weights is None:
                return point(k, depth, words, side, root, x)
            result = 0
            for j, flag in enumerate(weights):
                if flag:
                    result ^= point(k, depth, words, side, root, j)
            return result

        if layer == party or layer == m - 2:
            return contribution(int(party == m - 1), seed)
        weights = [contribution(1, s) for s in range(1 << k)]


def check_local(m, k, n, private, public, target, beta, points):
    for x in points:
        bit = 0
        for i, seed in enumerate(private):
            bit ^= evaluate(m, k, n, public, i, seed, x)
        require(bit == beta * (x == target), (m, k, n, target, beta, x))


# Public bit-polynomial fingerprint H_z(C) = sum_j C_j z^j, low bit first.
FIELD_BITS = 32
MOD = (1 << FIELD_BITS) | 0x8D  # X^32 + X^7 + X^3 + X^2 + 1


def multiply(a, b):
    value = 0
    while b:
        if b & 1:
            value ^= a
        b >>= 1
        a <<= 1
        if a >> FIELD_BITS:
            a ^= MOD
    return value


def polynomial_gcd(a, b):
    while b:
        while a and a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length() - b.bit_length())
        a, b = b, a
    return a


def check_field():
    # Rabin's irreducibility criterion, with 2 the sole prime divisor of 32.
    xpow = 2
    for j in range(1, FIELD_BITS + 1):
        xpow = multiply(xpow, xpow)
        if j == FIELD_BITS // 2:
            require(polynomial_gcd(xpow ^ 2, MOD) == 1, "proper factor")
    require(xpow == 2, "Frobenius check")


def fingerprint_tables(z, k, depth):
    """Tables for hashing one correction word at any outer level."""
    power = 1
    tables = []
    for _ in range(depth):
        values = [0]
        for _ in range(k + 2):
            values += [v ^ power for v in values]
            power = multiply(power, z)
        tables.append(values)

    return tables, power


def hash_stream(words, z):
    value = 0
    for i in reversed(range(words.bit_length())):
        value = multiply(value, z) ^ ((words >> i) & 1)
    return value


def recover_three(k, n, z, tag):
    """Find the unique *public string* in the preimage, merging repeated tapes.

    For a fixed hidden outer root r, index all possible inner corrections by
    their shifted hash. Search the outer tree and join on the missing hash.
    Neither a private seed nor the actual target is available to this decoder.
    """
    outer_size = width(k, n)
    roots = range(1 << k)
    tables, final_power = fingerprint_tables(z, k, n)
    found = None
    for r in roots:
        inner = {}
        for pair in product(roots, repeat=2):
            tail = pair_words(k, k, pair, r, 1) << outer_size
            inner.setdefault(hash_stream(tail, z), set()).add(tail)
        # All targets with a common prefix share its state and partial hash.
        stack = [(0, s << 1, (r << 1) | 1, 0, 0) for s in roots]
        while stack:
            level, left, right, base, h = stack.pop()
            if level < n:
                for keep in (0, 1):
                    a, b, word = step(k, left, right, keep)
                    prefix = base | (word << (level * (k + 2)))
                    stack.append((level + 1, a, b, prefix, h ^ tables[level][word]))
                continue
            # The two possible payloads give both final output corrections.
            for bit in (0, 1):
                outer = base | (bit << (outer_size - 1))
                for tail in inner.get(tag ^ h ^ (bit * final_power), ()):
                    candidate = outer | tail
                    if found is not None and found != candidate:
                        return None
                    found = candidate
    return found


def compress_three(k, n, public, first_z):
    """Try the sampled z first. On collision search all remaining field points."""
    for attempt in range(1, (1 << FIELD_BITS) + 1):
        z = (first_z + attempt - 1) % (1 << FIELD_BITS)
        tag = hash_stream(public, z)
        recovered = recover_three(k, n, z, tag)
        if recovered is not None:
            require(recovered == public, "wrong preimage")
            return z, tag, attempt
    raise AssertionError("no separating field element")


def check_compression(rng):
    check_field()
    m, k, n = 3, 2, 14
    S = 2 * (m - 1) * k + n + 1
    T = width(k, n) + width(k, k)
    require(S + k + (T - 1).bit_length() <= FIELD_BITS, "field too small")
    require(2 * FIELD_BITS < T, "no compression")
    target, beta = rng.randrange(1 << n), 1
    private, public = generate(m, k, n, target, beta, rng)
    z, tag, tries = compress_three(k, n, public, rng.getrandbits(FIELD_BITS))
    restored = recover_three(k, n, z, tag)
    require(restored == public, "compressed key")
    check_local(m, k, n, private, restored, target, beta, [0, target, (1 << n) - 1])
    # Force a collision in a smaller test. At z=0 only the low bit is visible.
    small_n = 3
    private, public = generate(m, k, small_n, 6, 0, rng)
    # Independently check the search against the 4096 small generator inputs.
    roots = range(1 << k)
    support = {
        pair_words(k, small_n, (s, r), a, b)
        | (pair_words(k, k, (u, v), r, 1) << width(k, small_n))
        for s, r, u, v in product(roots, repeat=4)
        for a, b in product(range(1 << small_n), (0, 1))
    }
    for test_z in (0, 1, 2, 0x903BABEF):
        test_tag = hash_stream(public, test_z)
        matches = {c for c in support if hash_stream(c, test_z) == test_tag}
        expected = public if matches == {public} else None
        require(recover_three(k, small_n, test_z, test_tag) == expected,
                ("fingerprint preimage", test_z, len(matches)))
    z2, tag2, retries = compress_three(k, small_n, public, 0)
    require(retries > 1 and z2 != 0, "expected a collision")
    restored = recover_three(k, small_n, z2, tag2)
    require(restored == public, "collision repair")
    check_local(m, k, small_n, private, restored, 6, 0, range(1 << small_n))
    print(f"GF(2^32) irreducible, m=3 k=2 n=14, S={S}, T={T} -> 64 bits, "
          f"tries={tries}, forced collision on n=3 repaired in {retries} tries")


def main():
    rng = Random(20261214)
    for m, k in product((3, 4), (3, 4, 5)):
        n = 3
        domain = range(1 << n)
        tests = 0
        for target, beta in product(domain, (0, 1)):
            for _ in range(4):
                private, public = generate(m, k, n, target, beta, rng)
                check_local(m, k, n, private, public, target, beta, domain)
                tests += len(domain)
        print(f"m={m} k={k} n={n}: {tests} point checks OK")
    check_compression(rng)


if __name__ == "__main__":
    main()
