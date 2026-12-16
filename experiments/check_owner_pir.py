"""用 Python 3.10+ 标准库核对 owner 分配、布尔多项式和两服务器 PIR。

直接执行 python check_owner_pir.py 即可。位置、owner 和记录都从 0 编号。
每个非空符号胞腔只计一次，包含低维平局面，不采样实数点。
例子中的几何、边际、ANF 和差分检查均为穷举。PIR 使用固定种子抽取
目标和随机表，逐次检验线性重构对所有数据库成立，再模拟实际收发。
这些测试不证明任意规模的存在性或密码安全性。
"""

from itertools import combinations
from random import Random
from time import perf_counter


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def bits(mask):
    """枚举一个位掩码中的非零位下标。"""
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def subsets(mask):
    full = mask
    while True:
        yield mask
        if not mask:
            return
        mask = (mask - 1) & full


def flip(support, term):
    """F₂ 上加一项，同一项第二次出现即相消。"""
    if term in support:
        support.remove(term)
    else:
        support.add(term)


def add_bound(dist, i, j, bound):
    """在已闭包的差分约束中加入 X_j-X_i <= bound。None 表示不可行。"""
    if dist[j][i] + bound < 0:
        return None
    if dist[i][j] <= bound:
        return dist
    # 新的最短路至多用一次新边。由旧矩阵直接得到全部新距离。
    return tuple(
        tuple(min(old, row[i] + bound + suffix)
              for old, suffix in zip(row, dist[j]))
        for row in dist
    )


def cells(m, active, owners_at, offsets):
    """穷举所有 p 上各对 x_i+c_ip 与 x_j+c_jp 的 <,=,> 符号。

    所有边权都是整数。放大 m+1 倍后将严格上界减 1，可精确判定实数
    可行性。简单环长最多 m，原总权为正的环扣减后依然为正，零权环
    则恰在包含严格不等式时变负。全源最短路负责检测这些负环。
    """
    scale = m + 1
    pairs = [
        (i, j, scale * (offsets[p][i] - offsets[p][j]))
        for p, mask in enumerate(owners_at)
        for i, j in combinations(bits(mask & active), 2)
    ]
    inf = float("inf")
    initial = tuple(tuple(0 if i == j else inf for j in range(m)) for i in range(m))
    selected = []

    def visit(k, dist):
        if k == len(pairs):
            # 加一个零权超级源。最短路势给出胞腔中的一个精确有理点 X/scale。
            X = tuple(map(min, zip(*dist)))
            for (i, j, b), sign in zip(pairs, selected):
                gap = X[i] - X[j] + b
                require((gap > 0) - (gap < 0) == sign, ("sign", k, X, i, j))
            yield X, scale
            return
        i, j, b = pairs[k]
        # gap = X_i - X_j + b。gap<0 和 gap>0 分别给出单向严格边。
        lt = add_bound(dist, j, i, -b - 1)
        gt = add_bound(dist, i, j, b - 1)
        eq = add_bound(dist, j, i, -b)
        if eq is not None:
            eq = add_bound(eq, i, j, b)
        for sign, nxt in ((-1, lt), (0, eq), (1, gt)):
            if nxt is not None:
                selected.append(sign)
                yield from visit(k + 1, nxt)
                selected.pop()

    yield from visit(0, initial)


def distributions(m, owners_at):
    # 每个关联 (p,i) 都分到不同的二次幂，防止胜者平局边构成环。
    offsets = []
    exponent = 0
    for mask in owners_at:
        c = {}
        for i in bits(mask):
            c[i] = 1 << exponent
            exponent += 1
        offsets.append(c)

    P = {}
    count = tied_cells = 0
    for active in range(1 << m):
        support = set()
        for X, scale in cells(m, active, owners_at, offsets):
            count += 1
            # -1 是不在 S 中。0 是在 S 中、但 U_i 为空，仍有变量 y_{i,∅}。
            u = [0 if active >> i & 1 else -1 for i in range(m)]
            ties = 0
            for p, mask in enumerate(owners_at):
                if not mask & active:
                    continue
                scores = {i: X[i] + scale * offsets[p][i] for i in bits(mask & active)}
                best = max(scores.values())
                winners = [i for i, v in scores.items() if v == best]
                if len(winners) == 1:
                    u[winners[0]] |= 1 << p
                else:
                    ties += 1
            require(ties <= max(0, active.bit_count() - 1), ("tie bound", active, X))
            tied_cells += int(ties > 0)
            flip(support, tuple(u))
        require(len(support) % 2 == 1, ("mass", active))
        P[active] = support
        for i in bits(active):
            projection = set()
            for u in support:
                flip(projection, u[:i] + (-1,) + u[i + 1:])
            require(projection == P[active ^ (1 << i)], ("marginal", active, i))
    if any(mask.bit_count() >= 2 for mask in owners_at):
        require(tied_cells > 0, "no ties tested")
    return P, count, tied_cells


def make_design(m, owners_at, P):
    """从多数函数的 ANF 构造 F，以 (z 的支集, 各 owner 的 y 下标) 编码单项。"""
    full = (1 << len(owners_at)) - 1
    anf = [int(s.bit_count() > m // 2) for s in range(1 << m)]
    for i in range(m):
        for s in range(1 << m):
            if s >> i & 1:
                anf[s] ^= anf[s ^ (1 << i)]
    for s in range(1 << m):
        require(sum(anf[t] for t in subsets(s)) % 2 == (s.bit_count() > m // 2),
                ("majority ANF", s))
    F = set()
    cap = 0
    for s, coeff in enumerate(anf):
        if not coeff:
            continue
        require(s.bit_count() > m // 2, ("degree", s))
        missing = sum(not (mask & s) for mask in owners_at)
        cap = max(cap, missing + s.bit_count() - 1)
        for u in P[s]:
            union = 0
            for i in bits(s):
                require(not union & u[i], ("overlap", s, u))
                require(all(owners_at[p] >> i & 1 for p in bits(u[i])), ("owner", i, u))
                union |= u[i]
            a = full ^ union
            require(a.bit_count() <= missing + s.bit_count() - 1, ("answer", s, u))
            flip(F, (a, u))

    # 直接做符号代入，不借用边际恒等式。x²=x，故 z 的乘法是按位并集。
    delta = set()
    for a, u in F:
        active = sum(1 << i for i, mask in enumerate(u) if mask >= 0)
        for replaced in subsets(active):
            if not replaced:  # 这一项与未移位的 F 相消
                continue
            z = a
            rest = list(u)
            for i in bits(replaced):
                z |= u[i]
                rest[i] = -1
            flip(delta, (z, tuple(rest)))
    require(delta == {(full, (-1,) * m)}, ("delta polynomial", len(delta)))
    return F, cap


def restrict(x, mask):
    return sum(((x >> p) & 1) << j for j, p in enumerate(bits(mask)))


def check_pir(m, owners_at, F, trials):
    w = len(owners_at)
    N = 1 << w
    H = [sum(1 << p for p, s in enumerate(owners_at) if s >> i & 1) for i in range(m)]
    variables = sorted({(i, v) for _, u in F for i, v in enumerate(u) if v >= 0})
    answer_sets = sorted({a for a, _ in F})
    query_size = sum(1 << v.bit_count() for _, v in variables)
    answer_size = sum(1 << a.bit_count() for a in answer_sets)
    require(query_size <= sum(3 ** h.bit_count() for h in H), "query bound")
    require(max(v.bit_count() for _, v in variables) <= max(h.bit_count() for h in H),
            "query degree")
    # 对每个支集和它的每种局部赋值，预先算出满足该赋值的记录位图。
    masks = set(answer_sets) | {v for _, v in variables}
    fibers = {a: [0] * (1 << a.bit_count()) for a in masks}
    for a in masks:
        for x in range(N):
            fibers[a][restrict(x, a)] |= 1 << x
    all_rows = (1 << N) - 1
    terms = [(a, [(i, v) for i, v in enumerate(u) if v >= 0]) for a, u in F]

    def evaluate_tables(query):
        # 第 x 位是相应系数多项式 f_a 在 Y[x] 处的值。
        y = {var: sum(fibers[var[1]][j] for j in bits(table))
             for var, table in query.items()}
        values = dict.fromkeys(answer_sets, 0)
        for a, entries in terms:
            active = all_rows
            for var in entries:
                active &= y[var]
            values[a] ^= active
        return values

    def answer(values, db):
        return {a: [((rows & values[a] & db).bit_count() & 1) for rows in fibers[a]]
                for a in answer_sets}

    rng = Random(20261214 + m)
    for trial in range(trials):
        target = trial if trials == N else rng.randrange(N)
        q0 = {v: rng.getrandbits(1 << v[1].bit_count()) for v in variables}
        q1 = {v: table ^ (1 << restrict(target, v[1])) for v, table in q0.items()}
        v0, v1 = evaluate_tables(q0), evaluate_tables(q1)
        decoder = 0
        for a in answer_sets:
            decoder ^= (v0[a] ^ v1[a]) & fibers[a][restrict(target, a)]
        require(decoder == 1 << target, ("basis databases", m, trial, target))
        db = rng.getrandbits(N)
        recovered = 0
        for response in (answer(v0, db), answer(v1, db)):
            for a in answer_sets:
                recovered ^= response[a][restrict(target, a)]
        require(recovered == (db >> target & 1), ("PIR", m, trial, target))
    return query_size, answer_size


def test(m, incidences, trials):
    owners_at = [sum(1 << i for i in s) for s in incidences]
    P, count, tied = distributions(m, owners_at)
    F, cap = make_design(m, owners_at, P)
    query, answer = check_pir(m, owners_at, F, trials)
    print(f"PASS m={m} w={len(owners_at)} cells={count} cells_with_ties={tied} "
          f"marginals={m * (1 << (m - 1))} F_terms={len(F)} "
          f"answer_degree={max(a.bit_count() for a, _ in F)}<={cap} "
          f"query_bits={query} answer_bits={answer} PIR_trials={trials}")


if __name__ == "__main__":
    start = perf_counter()
    # 三方例含平行比较面、三者同时胜出和只有一名 owner 的位置。
    test(3, [(0, 1), (1, 2), (0, 2), (0, 1, 2), (0, 1), (2,)], 64)
    # 五方例中任意两名 owner 恰共享一个位置。
    test(5, list(combinations(range(5), 2)), 64)
    print(f"All checks passed in {perf_counter() - start:.3f}s.")
