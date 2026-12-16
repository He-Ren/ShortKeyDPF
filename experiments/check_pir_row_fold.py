"""Small exact checks for the binary row-polynomial PIR construction.

Run with Python 3.10+  python -B check_pir_row_fold.py

We check the gap at every Boolean translate, derive the public polynomial
and the residual, and symbolically fold three XOR shares.  Coefficients in
the last test are vectors of independent database ANF coefficients.  A
separate finite experiment enumerates the joint views of every pair for
three masked messages, including messages that reuse previous labels.
These are small examples, not a proof of the general construction.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product


def bits(x):
    """Yield one-hot masks in increasing order."""
    while x:
        b = x & -x
        yield b
        x ^= b


def add(d, key, value):
    value ^= d.get(key, 0)
    if value:
        d[key] = value
    else:
        d.pop(key, None)


def row_terms(m, gap):
    # P1(X)=X^3+X^5+X^6.  Its two translates only have terms of
    # binary weight >= 2 besides the constant.  Separate successive
    # rows by three binary places to prevent carries in total degrees.
    if gap == 1:
        return [(1,) * m]
    assert gap == 2
    return [tuple(a << (3 * j) for j, a in enumerate(row))
            for row in product((3, 5, 6), repeat=m)]


def verify_row(terms, m, gap):
    for b in product(range(2), repeat=m):
        translated = {}
        for row in terms:
            # The nonzero binomial coefficients mod 2 are the submasks.
            choices = [[p for p in range(a + 1) if (p & a) == p]
                       if bit else [a] for bit, a in zip(b, row)]
            for power in product(*choices):
                add(translated, power, 1)
        assert translated.pop((0,) * m, 0) == int(all(b))
        assert all(sum(row).bit_count() >= gap for row in translated)


@lru_cache(None)
def field(k):
    # Binary polynomial basis, modulus encoded by its coefficient bits.
    modulus = {1: 3, 2: 7, 3: 11, 4: 19, 5: 37, 6: 67}[k]
    order = 1 << k

    def multiply(x, y):
        r = 0
        while y:
            if y & 1:
                r ^= x
            y >>= 1
            x <<= 1
            if x >= order:
                x ^= modulus
        return r

    table = [[multiply(x, y) for y in range(order)] for x in range(order)]
    assert all(0 not in row[1:] for row in table[1:])
    powers = []
    for x in range(order):
        line = [1]
        for _ in range(order - 1):
            line.append(table[line[-1]][x])
        powers.append(line)
    return table, powers


def mobius(values, k):
    for p in range(k):
        for x in range(1 << k):
            if x & (1 << p):
                values[x] ^= values[x ^ (1 << p)]
    return [(u, mask) for u, row in enumerate(values) for mask in sorted(row)]


@lru_cache(None)
def lower(k, m, gap):
    """Return public and residual ANFs as (u-support, local-support).

    Local word/pad (j,i) uses bit j*k+i. The residual also has the old
    hidden variables at bits k*m+j.  All Boolean products use mask OR.
    """
    terms = row_terms(m, gap)
    verify_row(terms, m, gap)
    mul, power = field(k)
    q = (1 << k) - 1
    assert max(map(sum, terms)) <= q
    entry = max(sum(a.bit_count() for a in row) for row in terms)
    public, residual = [], []
    for u in range(1 << k):
        z = q ^ u
        for honest, result in ((False, public), (True, residual)):
            # Fix u and keep every other variable symbolic. Use the
            # low coordinate as an F2-linear projection sending 1 to 1.
            output = set()
            for row in terms:
                poly = {0: power[z][q - sum(row)]}
                for j, a in enumerate(row):
                    for p in bits(a):
                        factors = [(1 << (j * k + i), power[1 << i][p])
                                   for i in range(k)]
                        if honest:
                            factors.append((1 << (k * m + j), power[z][p]))
                        tmp = {}
                        for mask, c in poly.items():
                            for label, d in factors:
                                add(tmp, mask | label, mul[c][d])
                        poly = tmp
                output ^= {mask for mask, c in poly.items() if c & 1}
            if honest and u == q:
                output ^= {((1 << m) - 1) << (k * m)}
            result.append(output)
    public, residual = mobius(public, k), mobius(residual, k)
    assert all(u.bit_count() + y.bit_count() <= k + entry for u, y in public)
    assert all(u.bit_count() <= k - gap and y.bit_count() <= entry
               for u, y in residual)
    return public, residual


def relabel(mask, labels):
    result = 0
    for b in bits(mask):
        result |= labels[b.bit_length() - 1]
    return result


def symbolic_fold(n):
    """Fold X2 against Q1, then X3 against the enlarged Q1 and Q2.

    A term has (owner, client factor, local factor) as its key. The
    client factor includes untouched higher-numbered initial shares.
    Keep low-degree prefixes separate even if they occur locally too.
    """
    initial = [(1 << n) - 1 << (i * n) for i in range(3)]
    labels = [x for block in initial for x in bits(block)]
    owners = {x: i for i, block in enumerate(initial) for x in bits(block)}
    terms, target = {}, {}
    # Every monomial of f(X1+X2+X3) at once. A nonzero coefficient
    # on bit T stands for the independently variable ANF coefficient f_T.
    for choices in product(range(4), repeat=n):
        flat = sum(labels[(j - 1) * n + p] for p, j in enumerate(choices) if j)
        index = sum(1 << p for p, j in enumerate(choices) if j)
        terms[0, flat & ~initial[0], flat & initial[0]] = 1 << index
        target[flat] = 1 << index
    # Allocate only referenced slots of the fixed universal query arrays.
    # This formal manipulation uses no input values or database values.
    messages = {}
    substitutions = []
    stats = Counter()

    def pair(stage, h, i, u, gamma):
        key = stage, h, i, u, gamma
        if key not in messages:
            assert owners[gamma] == h and owners[u] == i
            pad = 1 << len(owners)
            word = pad << 1
            owners[pad], owners[word] = h, i
            messages[key] = pad, word
            substitutions.append((word, pad, gamma, u))
        return messages[key]

    for i in (1, 2):
        finished = {}
        for stage in range(n):
            pending = {}
            for (h, client, local), coefficient in terms.items():
                assert h < i
                support = client & initial[i]
                k, m = support.bit_count(), local.bit_count()
                if k < 2:
                    add(finished, (h, client, local), coefficient)
                    continue
                prefix = client ^ support
                if m == 0:
                    add(finished, (i, prefix, support), coefficient)
                    continue
                gap = 2 if m == 1 and k >= 3 else 1
                stats[h + 1, i + 1, gap] += 1
                us, gammas = list(bits(support)), list(bits(local))
                pairs = [pair(stage, h, i, u, g) for g in gammas for u in us]
                pads, words = map(list, zip(*pairs))
                pub, rem = lower(k, m, gap)
                for p, y in pub:
                    new = relabel(p, us) | relabel(y, words)
                    add(finished, (i, prefix, new), coefficient)
                for p, y in rem:
                    new = relabel(y, pads + gammas)
                    add(pending, (h, prefix | relabel(p, us), new), coefficient)
            terms = pending
        assert not terms
        terms = finished
        for h, client, local in terms:
            assert all(owners[b] == h for b in bits(local))
            assert all((client & initial[j]).bit_count() < 2
                       for j in range(1, i + 1))
    assert {(h, i) for h, i, _ in stats} == {(1, 2), (1, 3), (2, 3)}
    assert any(gap == 2 for _, _, gap in stats)
    # Substitute every honest word in reverse order and cancel all pads.
    flat = {}
    for (_, client, local), c in terms.items():
        add(flat, client | local, c)
    for word, pad, gamma, u in reversed(substitutions):
        for mask in [key for key in flat if key & word]:
            c = flat.pop(mask)
            for sub in (pad, gamma, gamma | u):
                add(flat, (mask ^ word) | sub, c)
    assert flat == target
    print(f"fold: n={n}, {1 << n} independent ANF coefficients, "
          f"{len(terms)} output terms, {len(messages)} used pads, "
          f"all identities exact, calls (hidden,public,gap)={dict(stats)}")


def privacy(k=3):
    """Exhaust every target and coin string of a small fixed schedule."""
    q = 1 << k
    full = q - 1
    pairs = list(combinations(range(3), 2))
    baseline = None
    for x in range(q):
        hist = [Counter() for _ in pairs]
        for a, b, r, s, t in product(range(q), repeat=5):
            c = x ^ a ^ b
            # Three pairs, one hidden label per pair. The last two
            # labels are a pad and a word from the first pair.
            ab = r ^ ((full ^ b) * (a & 1))
            ac = s ^ ((full ^ c) * (r & 1))
            bc = t ^ ((full ^ c) * (ab & 1))
            views = ((a, r, s), (b, ab, t), (c, ac, bc))
            for counter, (i, j) in zip(hist, pairs):
                counter[views[i], views[j]] += 1
        if baseline is None:
            baseline = hist
        assert hist == baseline
    print(f"privacy: {q} targets, {q ** 6} states, all three pair histograms equal")


if __name__ == "__main__":
    for k, m in ((3, 1), (6, 2)):
        pub, rem = lower(k, m, 2)
        print(f"gap=2: k={k}, m={m}, public terms={len(pub)}, "
              f"residual terms={len(rem)}, "
              f"residual public degree={max(u.bit_count() for u, _ in rem)}")
    symbolic_fold(5)
    privacy()
