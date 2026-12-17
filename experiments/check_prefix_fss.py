"""Exhaustive tests of the FSS reductions with a small XOR table DPF.

This stand-in has long keys. Deterministic tapes exercise reconstruction,
including zero payloads, without making any computational privacy claim.
"""
from functools import reduce
from operator import xor
from random import Random


def point(d, a, beta, ell, rng):
    """One full vector table per party, with two independent test pads."""
    pad = [[rng.getrandbits(ell) for _ in range(1 << d)] for _ in range(2)]
    last = [u ^ v ^ (beta if x == a else 0)
            for x, (u, v) in enumerate(zip(*pad))]
    return (*pad, last)


def less(n, a, beta, ell, rng):
    layers = []
    for i in range(1, n + 1):
        prefix = a >> (n - i)
        layers.append(point(i, prefix & ~1, beta if prefix & 1 else 0, ell, rng))
    return tuple(zip(*layers))


def evaluate(key, x):
    return reduce(xor, (table[x >> shift]
                        for shift, table in enumerate(reversed(key))), 0)


def check():
    rng = Random(20261217)
    comparisons = intervals = 0
    for n in range(1, 6):
        domain = range(1 << n)
        for ell in (1, 3):
            for beta in range(1 << ell):
                left = [less(n, a, beta, ell, rng) for a in domain]
                right = [less(n, b, beta, ell, rng) for b in domain]
                ends = [point(n, b, beta, ell, rng) for b in domain]
                for a in domain:
                    for key in left[a]:
                        assert tuple(map(len, key)) == tuple(1 << i for i in range(1, n + 1))
                    for x in domain:
                        result = reduce(xor, (evaluate(k, x) for k in left[a]))
                        assert result == (beta if x < a else 0)
                        comparisons += 1
                        for b in range(a, len(domain)):
                            shares = (evaluate(lo, x) ^ evaluate(hi, x) ^ end[x]
                                      for lo, hi, end in zip(left[a], right[b], ends[b]))
                            assert reduce(xor, shares) == (beta if a <= x <= b else 0)
                            intervals += 1
    print(f"PASS prefix FSS m=3 n=1..5 ell=1,3 comparisons={comparisons} intervals={intervals}")


if __name__ == "__main__":
    check()
