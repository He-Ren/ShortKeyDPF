"""Exhaustively compare two preprocessing algorithms for the shift polynomial.

Run with Python 3.10+ and the standard library. The direct algorithm tests
a prescribed set of strict wins by Bellman-Ford. A binary upper zeta
transform converts feasibility to exact weights. The reference algorithm
in check_owner_pir enumerates sign cells by incremental shortest-path
closure, including equality faces. All examples and offsets are fixed.
"""
from itertools import combinations, product

from check_owner_pir import bits, cells, flip, require, subsets


def feasible(m, edges):
    """Solve x_j - x_i <= cost for all edges, with a zero-cost super-source."""
    x = [0] * m
    for _ in range(m):
        changed = False
        for i, j, cost in edges:
            if x[j] > x[i] + cost:
                x[j] = x[i] + cost
                changed = True
        if not changed:
            return True
    return False  # A relaxation on round m certifies a negative cycle.


def upper_transform(values):
    """Replace f(A) by XOR_{B containing A} f(B). Over F_2 this is involutive."""
    result = values.copy()
    step = 1
    while step < len(result):
        for start in range(0, len(result), 2 * step):
            for k in range(start, start + step):
                result[k] ^= result[k + step]
        step *= 2
    return result


def direct(m, races, offsets, labels):
    """Each bit stands for the event that owner i wins position p strictly.

    Two different winners at p are impossible, so those entries remain zero.
    For a required win by i, add x_j - x_i < b_ip - b_jp for every rival j.
    Integer offsets allow exact conversion to weak constraints by scaling
    by m+1 and subtracting one. A simple cycle has at most m edges, so a
    positive integer cycle sum stays positive and a zero sum becomes negative.
    """
    choices = []
    for p, owners in enumerate(races):
        row = [(0, ())]
        for i in owners:
            edges = tuple((i, j, (m + 1) * (offsets[p][i] - offsets[p][j]) - 1)
                          for j in owners if j != i)
            row.append((labels[p, i], edges))
        choices.append(row)
    events = bytearray(1 << len(labels))
    rejected = 0
    for demands in product(*choices):
        index = sum(bit for bit, _ in demands)
        edges = [edge for _, group in demands for edge in group]
        if feasible(m, edges):
            events[index] = 1
        else:
            rejected += 1
    return events, upper_transform(events), rejected


def reference(m, active, owners_at, offsets, races, labels):
    hist = bytearray(1 << len(labels))
    count = tied = triple = 0
    max_ties = 0
    for x, scale in cells(m, active, owners_at, offsets):
        count += 1
        exact = 0
        omissions = 0
        high = 0
        for p, owners in enumerate(races):
            if not owners:
                continue
            scores = [(x[i] + scale * offsets[p][i], i) for i in owners]
            best = max(scores)[0]
            winners = [i for v, i in scores if v == best]
            if len(winners) == 1:
                exact |= labels[p, winners[0]]
            else:
                omissions += 1
                high = max(high, len(winners))
        require(omissions <= max(0, active.bit_count() - 1),
                ("tie bound", active, x, omissions))
        tied += omissions > 0
        triple += high >= 3
        max_ties = max(max_ties, omissions)
        hist[exact] ^= 1
    return hist, count, tied, triple, max_ties


def compare(a, b, detail):
    if a != b:
        first = next(k for k in range(len(a)) if a[k] != b[k])
        raise AssertionError((detail, first, a[first], b[first]))


def check(m, incidences):
    owners_at = [sum(1 << i for i in owners) for owners in incidences]
    offsets = [{i: (m + 3) ** (m * p + i) for i in owners}
               for p, owners in enumerate(incidences)]
    supports = {}
    tests = n_cells = ties = triples = max_ties = projections = rejected = odd = 0
    for active in range(1 << m):
        races = [tuple(bits(mask & active)) for mask in owners_at]
        pairs = [(p, i) for p, row in enumerate(races) for i in row]
        labels = {pair: 1 << k for k, pair in enumerate(pairs)}
        events, weights, cycles = direct(m, races, offsets, labels)
        hist, count, tied, triple, largest = reference(
            m, active, owners_at, offsets, races, labels)
        compare(events, upper_transform(hist), ("upper cone", m, active))
        compare(weights, hist, ("exact histogram", m, active))
        tests += len(events)
        rejected += cycles
        n_cells += count
        ties += tied
        triples += triple
        max_ties = max(max_ties, largest)

        # Embed the exact support in the common ambient incidence set.
        support = {sum(1 << (m * pairs[k][0] + pairs[k][1]) for k in bits(index))
                   for index, value in enumerate(weights) if value}
        require(len(support) % 2 == 1, ("total mass", active))
        odd += len(support)
        supports[active] = support
        for retained in subsets(active):
            keep = sum(retained << (m * p) for p in range(len(incidences)))
            projected = set()
            for item in support:
                flip(projected, item & keep)
            require(projected == supports[retained], ("projection", active, retained))
            projections += 1
    require(projections == 3 ** m, "projection count")
    require(ties > 0 or all(len(row) < 2 for row in incidences), "ties absent")
    require(triples > 0 or all(len(row) < 3 for row in incidences), "triple tie absent")
    print(f"PASS groups={m} positions={len(incidences)} events={tests} "
          f"negative_cycles={rejected} cells={n_cells} tied={ties} "
          f"triple_or_more={triples} max_omissions={max_ties} "
          f"odd_weights={odd} projections={projections}")


if __name__ == "__main__":
    check(1, [(), (0,)])
    check(2, [(0, 1), (0, 1), (0,), ()])
    check(3, [(0, 1), (1, 2), (0, 2), (0, 1, 2), (0, 1), (2,)])
    check(4, [(0, 1, 2, 3), (0, 2, 3), (1, 3), ()])
    check(5, list(combinations(range(5), 2)))
