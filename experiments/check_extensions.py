"""Finite correctness checks for the two extensions. Run python -B check_extensions.py.

The tree test uses fixed tapes. The vector test exhausts tiny root spaces and
uses a deliberately bad fingerprint point. Neither test estimates security.
"""
from functools import lru_cache
from itertools import product
from random import Random

from check_nested_seeds import (child, expand, pair_words, point, polynomial_gcd,
                                require, step, width)
from check_vector_dpf import xor_all
from check_wire import B, Q, generate_pair, long
from dpf_triangle import descend


def traversal(m):
    """One party has two endpoints for each neighbor. Count every Long call."""
    rng = Random(20261217 + m)
    calls = 0

    def sample(seed):
        nonlocal calls
        calls += 1
        return long(seed)

    def dfs(node, depth):
        seed, ctrl = node
        children, mask = sample(seed)
        if depth == Q:
            yield mask ^ (key.terminal if ctrl else 0)
            return
        for d, block in enumerate(children):
            yield from dfs(descend(block, ctrl, key.corrections[depth], d), depth + 1)

    def walk(node, x):
        seed, ctrl = node
        for shift, cw in zip(reversed(range(Q)), key.corrections, strict=True):
            d = x >> shift & 1
            seed, ctrl = descend(sample(seed)[0][d], ctrl, cw, d)
        return sample(seed)[1] ^ (key.terminal if ctrl else 0)

    shared = separate = 0
    for _, side in product(range(m - 1), range(2)):
        key = generate_pair(rng.getrandbits(Q), rng.getrandbits(B), rng)[side]
        root = key.root, side
        calls = 0
        table = list(dfs(root, 0))
        shared += calls
        calls = 0
        require(table == [walk(root, x) for x in range(1 << Q)], "path mismatch")
        separate += calls
    paths = 2 * (m - 1) * (1 << Q)
    require(shared == 2 * (m - 1) * (2 ** (Q + 1) - 1), "DFS calls")
    require(separate == paths * (Q + 1), "path calls")
    print(f"PASS m={m} q={Q} endpoints={2*(m-1)} paths={paths} "
          f"separate={separate} shared={shared}")


def fingerprints(bodies, t):
    """Check the binary field, then repair from z=0 in increasing order."""
    modulus = {13: 0x201B, 18: 0x40009, 22: 0x400003}[t]

    def mul(x, y):
        result = 0
        while y:
            if y & 1:
                result ^= x
            x <<= 1
            if x >> t:
                x ^= modulus
            y >>= 1
        return result

    power = 2
    for i in range(1, t + 1):
        power = mul(power, power)
        if i <= t // 2:
            require(polynomial_gcd(power ^ 2, modulus) == 1, "proper factor")
    require(power == 2, "Frobenius check")

    def tag(body, z):
        if z == 0:
            return body & 1
        if z == 1:
            return body.bit_count() & 1
        h = 0
        for j in reversed(range(body.bit_length())):
            h = mul(h, z) ^ (body >> j & 1)
        return h

    code, inverse = {}, {}
    for z in range(1 << t):
        # Test for collisions against the whole support, including repaired words.
        by_tag = {}
        for body in bodies:
            h = tag(body, z)
            by_tag[h] = body if h not in by_tag else None
        for h, body in by_tag.items():
            if body is not None and body not in code:
                code[body] = z, h
                inverse[z, h] = body
        if len(code) == len(bodies):
            break
    require(len(code) == len(bodies) and z > 0, "repair coverage")
    return code, inverse


K = N_BITS = 2
SEEDS, POINTS = range(1 << K), range(1 << N_BITS)


def tapes(m):
    """Omit the outer terminal correction. All inner trees have payload one."""
    for roots, a in product(product(SEEDS, repeat=2*(m-1)), POINTS):
        left, right = roots[0] << 1, roots[1] << 1 | 1
        body = 0
        for i in range(N_BITS):
            left, right, cw = step(K, left, right, a >> (N_BITS-1-i) & 1)
            body |= cw << (i * (K+2))
        for j in range(1, m - 1):
            inner = pair_words(K, K, roots[2*j:2*j+2], roots[2*j-1], 1)
            body |= inner << (N_BITS*(K+2) + (j-1)*width(K, K))
        yield roots[::2] + roots[-1:], a, body, left >> 1, right >> 1


@lru_cache(None)
def leaf(seed, length):
    """Use seed bits for a short vector and successive PRG chunks otherwise."""
    if length <= K:
        return seed & ((1 << length) - 1)
    mask = 0
    for offset in range(0, length, K + 2):
        left, right = expand(K, seed)
        mask |= ((right << 1) | (left & 1)) << offset
        seed = left >> 1
    return mask & ((1 << length) - 1)


def vectors(m):
    T = width(K, N_BITS) + (m - 2) * width(K, K)
    s = N_BITS + 1 + 2*(m-1)*K
    t = s + K + T.bit_length()
    data = list(tapes(m))
    bodies = {row[2] for row in data}
    require(len(data) == 1 << (s - 1) and max(bodies) < 1 << (T - 1), "body width")
    code, inverse = fingerprints(bodies, t)

    @lru_cache(None)
    def outer(head, side, root, length):
        # Each slot packs the vector mask and its terminal-control bit.
        # All inner actions are scalar, so both propagate by identical XORs.
        value = 0
        for x in POINTS:
            state = root << 1 | side
            for i in range(N_BITS):
                step_word = head >> (i*(K+2)) & ((1 << (K+2))-1)
                state = child(state, x >> (N_BITS-1-i) & 1, step_word, K)
            v = leaf(state >> 1, length) | ((state & 1) << length)
            value |= v << (x*(length+1))
        return value

    @lru_cache(None)
    def local(party, seed, z, tag, length):
        body = inverse[z, tag]
        head = body & ((1 << (N_BITS*(K+2))) - 1)
        if party == 0 or m == 2:
            return outer(head, party, seed, length)
        weights = [outer(head, 1, u, length) for u in SEEDS]
        for j in range(1, m - 1):
            word = body >> (N_BITS*(K+2) + (j-1)*width(K, K))
            word &= (1 << width(K, K)) - 1

            def contribution(side, root):
                return xor_all(weights[u] for u in SEEDS if point(K, K, word, side, root, u))

            if party == j or j == m - 2:
                return contribution(int(party == m-1), seed)
            weights = [contribution(1, u) for u in SEEDS]

    tests = 0
    for length in (2, 5):
        # Multiplication by this sparse selector places one copy of w per
        # active point. Adjacent copies cannot overlap.
        selector = sum(1 << (x*(length+1)) for x in POINTS)
        mask = selector * ((1 << length) - 1)
        for seeds, a, body, left, right in data:
            z, tag = code[body]
            require(inverse[z, tag] == body, "decoder")
            pieces = [local(i, root, z, tag, length) for i, root in enumerate(seeds)]
            correction = leaf(left, length) ^ leaf(right, length)
            for beta in range(1 << length):
                w = beta ^ correction
                result = xor_all((v & mask) ^ (((v >> length) & selector) * w)
                                 for v in pieces)
                require(result == beta << (a*(length+1)), (m, a, beta, seeds))
                tests += len(POINTS)
        local.cache_clear()
    repairs = sum(z != 0 for z, _ in code.values())
    print(f"PASS m={m} k={K} n={N_BITS} field_bits={t} fingerprint_input={T-1} "
          f"bodies={len(bodies)} repairs={repairs} lengths=2,5 vector_outputs={tests}")


if __name__ == "__main__":
    for parties in (2, 3, 4):
        traversal(parties)
        vectors(parties)
