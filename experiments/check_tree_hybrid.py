"""Finite two-party tree hybrids. Small parameters test algebra only."""

from itertools import product
from fractions import Fraction
from check_nested_seeds import child, expand, pair_words, require, step


def split(k, known, keep, hidden):
    """Treat the unknown expansion as one independent challenge."""
    a = expand(k, known >> 1)
    delta = (a[1 - keep] ^ hidden[1 - keep]) >> 1
    cw = (delta << 2) | (1 << keep)
    for d in (0, 1):
        cw ^= ((a[d] ^ hidden[d]) & 1) << d
    unknown_next = hidden[keep] >> 1
    if not (known & 1):
        unknown_next ^= delta
    return cw, unknown_next


def bijection():
    count = 0
    for k in (1, 2, 3):
        nodes = range(2 << k)
        for known, keep in product(nodes, (0, 1)):
            outputs = set()
            for pair in product(nodes, repeat=2):
                outputs.add(split(k, known, keep, pair))
                count += 1
            require(len(outputs) == (2 << k)**2, "challenge is not a permutation")
            for seed in range(1 << k):
                unknown = (seed << 1) | (1 - (known & 1))
                a, b, cw = step(k, known, unknown, keep)
                require(step(k, unknown, known, keep) == (b, a, cw), "orientation")
                require(split(k, known, keep, expand(k, seed)) == (cw, b >> 1), "real")
                require((a ^ b) & 1 == 1, "active")
    print(f"Tree split: {count} ideal expansion cases PASS")


def hybrid():
    k, n = 2, 2
    seeds = range(1 << k)
    words = range(4 << k)
    pairs = list(product(range(2 << k), repeat=2))

    def avg(universe, f):
        return sum(f(i) for i in universe) / Fraction(len(universe))

    def real(known, hidden, ks, beta):
        if not ks:
            return beta ^ ((known >> 1) & 1) ^ (hidden & 1)
        cw, r = split(k, known, ks[0], expand(k, hidden))
        nxt = child(known, ks[0], cw, k)
        return cw | (real(nxt, r, ks[1:], beta) << (k+2))

    def gap(known, ks, beta, test):
        if not ks:
            # The leaf function is the low bit of a uniform k-bit seed.
            return Fraction(0)
        def suffix(cw, r):
            nxt = child(known, ks[0], cw, k)
            return test(cw | (real(nxt, r, ks[1:], beta) << (k+2)))
        def challenge(e):
            return suffix(*split(k, known, ks[0], e))
        first = avg(seeds, lambda s: challenge(expand(k, s))) - avg(pairs, challenge)
        return first + avg(words, lambda c: gap(
            child(known, ks[0], c, k), ks[1:], beta, lambda w: test(c | (w << (k+2)))))

    checks = 0
    for ko, target, beta in product(range(2 << k), range(1 << n), range(2)):
        ks = (target >> 1, target & 1)
        def test(c):
            return int(((c + 7*ko) % 17) < 6)
        for s in seeds:
            roots = (s, ko >> 1) if ko & 1 else (ko >> 1, s)
            require(real(ko, s, ks, beta) == pair_words(k, n, roots, target, beta),
                    "tree encoding")
        actual = avg(seeds, lambda s: test(real(ko, s, ks, beta)))
        ideal = avg(range(2 << (n*(k+2))), test)
        require(actual - ideal == gap(ko, ks, beta, test), "hybrid identity")
        checks += 1
    print(f"Tree hybrid: {checks} exact rational identities, both roles PASS")


def resampling():
    """Exact raw-game contrasts, including every missing position and fresh coins."""
    k, n = 1, 2
    roots = list(product(range(1 << k), repeat=2))
    checks = 0
    for m in (3, 4, 5):
        tapes = list(product(roots, repeat=m-1))
        for h in range(m):
            stop = min(m-2, h)
            def score(tape, world, cut):
                addr, beta = (3, 1) if world else (1, 0)
                seeds = [r[0] for r in tape] + [tape[-1][1]]
                words = []
                for i, pair in enumerate(tape):
                    words.append(pair_words(k, k if i else n, pair, addr, beta))
                    addr, beta = (0 if i < cut else pair[1]), 1
                obs = words + seeds[:h] + seeds[h+1:]
                return int(sum((i+7)*v for i, v in enumerate(obs)) % 11 < 5)

            def term(t, j):
                if j == 0:
                    return score(t, 0, stop) - score(t, 1, stop)
                return sum((-1)**w * (score(t, w, j-1) - score(t, w, j))
                           for w in (0, 1))

            original = sum(score(t, 0, 0) - score(t, 1, 0) for t in tapes)
            mixed = 0
            for j in range(stop+1):
                fresh = sum(term(t[:j]+(r,)+t[j+1:], j) for t in tapes for r in roots)
                require(fresh == len(roots)*sum(term(t, j) for t in tapes), "resampling")
                mixed += fresh
                checks += 1
            require(mixed == len(roots)*original, (m, h, "coalition decomposition"))
    print(f"Coalitions: {checks} fresh-coin identities, 12 missing positions PASS")


if __name__ == "__main__":
    bijection()
    hybrid()
    resampling()
