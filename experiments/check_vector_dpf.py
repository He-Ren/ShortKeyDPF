"""Verify the coefficient PIR and the complete three-party vector DPF compiler.

Run python -B check_vector_dpf.py with check_owner_pir.py and dpf_triangle.py
in the same directory. Python 3.10+, no dependencies. This is a correctness
test. SHAKE is only used for the demonstration of a PRG-based tree.
"""
from functools import lru_cache
from hashlib import shake_256
from itertools import combinations, product
from random import Random
from secrets import randbits

from check_owner_pir import bits, subsets, distributions, make_design, require
from dpf_triangle import SEED_BYTES, gen2, expand, descend


def parity(x):
    return x.bit_count() & 1


def xor_all(values):
    out = 0
    for x in values:
        out ^= x
    return out


class CompactPIR:
    """Coefficients use monomials in u. Row x is the database e_x."""
    def __init__(self, m, incidences):
        self.w = len(incidences)
        self.n = 1 << self.w
        self.full = self.n - 1
        owners_at = [sum(1 << i for i in s) for s in incidences]
        dist, _, _ = distributions(m, owners_at)
        F, _ = make_design(m, owners_at, dist)
        self.d = max(a.bit_count() for a, _ in F)
        self.answer = [a for a in range(self.n) if a.bit_count() <= self.d]
        self.B = len(self.answer)
        H = [sum(1 << p for p, s in enumerate(owners_at) if s >> i & 1)
             for i in range(m)]
        self.labels = [(i, U) for i in range(m) for U in subsets(H[i])]
        self.q = len(self.labels)
        idx = {v: j for j, v in enumerate(self.labels)}
        self.terms = [(a, [idx[i, U] for i, U in enumerate(u) if U >= 0])
                      for a, u in F]
        self.mixing = [[(idx[i, V], U ^ V) for V in subsets(U)]
                       for i, U in self.labels]
        self.coef_idx = {a: j for j, a in enumerate(self.answer)}

    def shift(self, a):
        return sum(1 << j for j, (_, U) in enumerate(self.labels) if U & a == U)

    def decoder(self, a):
        return sum(1 << j for j, J in enumerate(self.answer) if J & a == J)

    @lru_cache(maxsize=None)
    def column(self, x):
        # For fixed x, Y is linear in the received query Q.
        mix = [sum(1 << j for j, r in lst if not r & x) for lst in self.mixing]
        # Expand product(1+x_p+u_p) on the set a of a term.
        poly = {a: sum(1 << self.coef_idx[J] for J in subsets(a)
                       if not (a ^ J) & x) for a, _ in self.terms}
        return mix, [(poly[a], indices) for a, indices in self.terms]

    def response(self, Q, x):
        mix, terms = self.column(x)
        y = [parity(mask & Q) for mask in mix]
        result = 0
        for coef, indices in terms:
            if all(y[j] for j in indices):
                result ^= coef
        return result

    def check(self, seed=311):
        random = Random(seed)
        count = 0
        for _ in range(12):
            Q, a = random.getrandbits(self.q), random.randrange(self.n)
            Q2, c = Q ^ self.shift(a), self.decoder(a)
            for x in random.sample(range(self.n), min(32, self.n)):
                bit = parity(c & (self.response(Q, x) ^ self.response(Q2, x)))
                require(bit == (x == a), ("coefficient PIR", Q, a, x))
                count += 1
            require(parity(c & (self.response(Q, a) ^ self.response(Q2, a))) == 1,
                    ("target", Q, a))
            count += 1
        print(f"Compact two-server PIR: w={self.w}, q={self.q}, B={self.B}, {count} checks OK")


def leaves(key):
    states = [(key.seed, key.side)]
    for cw in key.corrections:
        states = [descend(child, ctrl, cw, d) for seed, ctrl in states
                  for d, child in enumerate(expand(seed))]
    return states


def mask(seed, B):
    data = shake_256(b"vector-output-v1" + seed).digest((B + 7) // 8)
    return int.from_bytes(data, "little") & ((1 << B) - 1)


def gen_vector(address, q, payload, B):
    """Tree control bits select a common final B-bit correction."""
    pair = gen2(address, q)
    # Walk only the distinguished path for generation.
    correction = payload
    for key in pair:
        seed, bit = key.seed, key.side
        for level, cw in enumerate(key.corrections):
            d = (address >> (q - 1 - level)) & 1
            seed, bit = descend(expand(seed)[d], bit, cw, d)
        correction ^= mask(seed, B)
    return tuple((key, correction, B) for key in pair)


def eval_vector(key):
    tree, correction, B = key
    return [mask(seed, B) ^ (correction if bit else 0)
            for seed, bit in leaves(tree)]


def tensor(outer, inner, width):
    # For each set bit j of outer the block j equals inner.
    return sum(inner << (j * width) for j in bits(outer))


def make_public_tables(P, R):
    """tables[i][v][x] is server i's packed response to address v on e_x."""
    top = [[P.response(v, x) for x in range(P.n)] for v in range(1 << P.q)]
    # Precompute the action of each answer-table column on each input.
    weighted = [[(x, j) for x, word in enumerate(row) for j in bits(word)]
                for row in top]
    sub = []
    for v in range(1 << R.q):
        cols = [0] * P.n
        for t, pairs in enumerate(weighted):
            w = R.response(v, t)
            for x, j in pairs:
                cols[x] ^= w << (j * R.B)
        sub.append(cols)
    return [top, sub, sub]


def query3(P, R, a, first, second):
    target_of_second = first ^ P.shift(a)
    Q = [first, second, second ^ R.shift(target_of_second)]
    c = P.decoder(a)
    d = tensor(c, R.decoder(target_of_second), R.B)
    return Q, [c, d, d]


def generate3(P, R, a, beta):
    Q, c = query3(P, R, a, randbits(P.q), randbits(R.q))
    keys = [[], [], []]
    for i in range(3):
        q, B = (P.q, P.B) if i == 0 else (R.q, P.B * R.B)
        r = randbits(B)
        for j, share in (((i + 1) % 3, r), ((i + 2) % 3, r ^ (beta * c[i]))):
            left, right = gen_vector(Q[i], q, share, B)
            keys[i].append((i, left))
            keys[j].append((i, right))
    return keys


def all_local(key, public, n):
    """Only this player's key and public tables are used."""
    out = 0
    for i, subkey in key:
        for vector, row in zip(eval_vector(subkey), public[i], strict=True):
            for x in range(n):
                out ^= parity(vector & row[x]) << x
    return out


def integration():
    # First layer with overlapping sets. The next PIR addresses 64 queries.
    P = CompactPIR(3, [(0, 1), (2,)])
    R = CompactPIR(3, [(0,), (0,), (1,), (1,), (2,), (2,)])
    require(P.q == R.w, "table width")
    public = make_public_tables(P, R)
    print(f"Outer and inner (q,B): ({P.q},{P.B}), ({R.q},{R.B})")
    # Exhaustively compare each of the three two-party query distributions.
    # For each missing party the two visible queries should cover the same
    # Cartesian product uniformly. The map a -> delta(a) is injective here.
    require(len({R.shift(t) for t in range(R.n)}) == R.n, "inner shift")
    trials = 0
    for a in range(P.n):
        hist = [{}, {}, {}]
        for first, second in product(range(1 << P.q), range(1 << R.q)):
            q, c = query3(P, R, a, first, second)
            for h in range(3):
                obs = (q[(h+1) % 3], q[(h+2) % 3])
                hist[h][obs] = hist[h].get(obs, 0) + 1
            for x in range(P.n):
                word = xor_all(c[i] & public[i][q[i]][x] for i in range(3))
                require(parity(word) == (x == a), ("3-server PIR", a, q, x))
            trials += 1
        if not a:
            reference = hist
        require(hist == reference, ("joint query privacy", a))
    print(f"All 3-server query-pair distributions and reconstruction: {trials} cases OK")
    total = 0
    for a, beta in product(range(P.n), (0, 1)):
        keys = generate3(P, R, a, beta)
        require(all(len(k) == 4 for k in keys), "number of keys")
        result = xor_all(all_local(k, public, P.n) for k in keys)
        require(result == beta << a, ("vector compiler", a, beta))
        total += P.n
    print(f"Full three-party DPF: {total} output bits OK with {SEED_BYTES*8}-bit seeds")


if __name__ == "__main__":
    CompactPIR(3, [(0, 1), (1, 2), (0, 2), (0, 1, 2), (0, 1), (2,)]).check()
    CompactPIR(5, list(combinations(range(5), 2))).check()
    integration()
