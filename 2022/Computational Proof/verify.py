"""Independent, standard-library verification of the entry and the 15 integer bounds.

All decisions are made with integers and fractions. Decimal arithmetic is used
only for the optional numerical display and a check via the original leg formula.
"""
import ast
import re
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations, product
from math import isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOLUTION = ROOT.parent / "Lean" / "Solution"
R = 10**9
SHIFT = 100 * R
UNIT = Fraction(125, 4 * R)


def check(ok, message):
    if not ok:
        raise ValueError(message)


def d2(a, b):
    return (a[0]-b[0])**2 + (a[1]-b[1])**2


def key(a, b):
    d = d2(a, b)
    check((a[2]-b[2])**2 <= 16*d, f"Forbidden leg {a} -> {b}")
    return d, a[2] + b[2]


def weight(k):
    d, s = k
    t = isqrt(d * R**2)
    return 16*t + min(4*t, R*s)


def radicals(keys):
    """Coefficients of sqrt(n) in the exact symmetric cost, before scaling."""
    result = Counter()
    for d, s in keys:
        f = max(i for i in range(1, isqrt(d)+1) if d % (i*i) == 0)
        if 16*d <= s*s:
            result[d//(f*f)] += 20*f
        else:
            result[d//(f*f)] += 16*f
            result[1] += s
    return result


def original_time(stops):
    total = Decimal(0)
    slope = Decimal(3)/4
    for a, b in zip(stops, stops[1:]):
        d = Decimal(d2(a, b)).sqrt()
        h1, h2 = Decimal(3*a[2])/16, Decimal(3*b[2])/16
        h = max(0, (h1 + h2 - slope*d)/2)
        down, up = (h1-h)/slope, (h2-h)/slope
        total += 1000*(down/4 + (d-down-up)/2 + up)
    return total


def read_list(text, name):
    data = re.search(r"def " + name + r" : List ℕ := (\[[^\]]*\])", text)
    return ast.literal_eval(data[1])


def exceptional(order):
    return {tuple(sorted(e)) for e in zip([0]+order, order+[0])}


def certificates(graph, winners, target):
    text = (SOLUTION/"Leaves.lean").read_text(encoding="utf8")
    rx = (r"def prices(\d+) : Prices :=\s+⟨0x([0-9a-f]+),\s+\[(.*?)\], "
          r"(false|true), (\d+)⟩\s+theorem leaf\1 : check prices\1 "
          r"(\[.*?\]) (\[.*?\]) = true")
    cases, rows = [], []
    for n, packed, cuts, second, saving, f, b in re.findall(rx, text):
        check(int(n) == len(cases)+1, "Unexpected order of certificates")
        prices = [(int(packed, 16) >> (40*i)) % 2**40 for i in range(61)]
        cuts = [(int(m), int(v)) for m, v in re.findall(r"⟨(\d+),(\d+)⟩", cuts)]
        for m, v in cuts:
            check(0 < m < 2**61 and m % 2 == 0 and v >= 0, "Invalid cut")
        forced, banned = set(ast.literal_eval(f)), set(ast.literal_eval(b))
        check(not forced & banned and forced | banned <= graph.keys(), "Invalid branch")
        cases.append((forced, banned))

        # Discounts are subtracted at most once. A positive surplus on a
        # forced edge must be paid. No other surplus is needed in this bound.
        delta = {}
        for (i, j), k in graph.items():
            crossing = sum(v for m, v in cuts if ((m >> i) ^ (m >> j)) & 1)
            delta[i, j] = prices[i] + prices[j] + crossing - SHIFT - weight(k)
        saving = int(saving)
        if saving:
            special = winners[second == "true"]
            check(not (special & banned), "Blocked reference edge")
            check(all(delta[e] >= saving for e in special-forced), "Missed credit")
        bill = 2*(sum(prices) + sum(v for m, v in cuts))
        credits = sum(max(delta[e], 0) for e in graph.keys()-banned)
        surplus = sum(max(-delta[e], 0) for e in forced)
        gap = bill + surplus + saving - credits - 61*SHIFT - target
        check(gap >= 0, f"Insufficient bound in case {n}")
        rows.append((int(n), len(cuts), saving, gap))
    check(len(rows) == 15, "Expected all 15 certificates")

    # Check coverage independently of the order of splits in Branches.lean.
    decisions = sorted(set().union(*(f | b for f, b in cases)))
    for flags in product([False, True], repeat=len(decisions)):
        yes = {e for e, on in zip(decisions, flags) if on}
        check(sum(f <= yes and not b & yes for f, b in cases) == 1,
              f"Branches fail to partition {yes}")
    return rows, decisions, cases


def verify():
    data = (SOLUTION/"Data.lean").read_text(encoding="utf8")
    summits = [(x, y, c) for x, y, c in product(range(1, 28), repeat=3)
               if x*x+y*y+c*c == 734]
    shore = [(x, y, 0) for x, y in product(range(29), repeat=2)
             if x*x+y*y >= 784 and ((x and (x-1)**2+y*y < 784) or
                                    (y and x*x+(y-1)**2 < 784))]
    triples = re.findall(r"⟨⟨(\d+),(\d+)⟩,(\d+)⟩", data)
    check([tuple(map(int, t)) for t in triples] == summits, "Summit table mismatch")
    check((len(summits), len(shore)) == (60, 41), "Unexpected grid counts")
    sites = [None] + summits
    near = [0] + [min(d2(a, b) for b in shore) for a in summits]
    check(near == read_list(data, "nearSq"), "Shore minima mismatch")
    order = read_list(data, "orderA")
    other = read_list(data, "orderB")
    check(sorted(order) == list(range(1, 61)), "Repeating or missing vertex")
    check([sites[i] for i in other] == [(y, x, c) for x, y, c in (sites[i] for i in order)],
          "Reflection mismatch")
    lines = (ROOT/"Submission.txt").read_text(encoding="utf8").splitlines()
    coords = [tuple(map(int, s.split(","))) for s in lines[1:]]
    check(len(coords) == 62 and all(re.fullmatch(r"\d+,\d+", s) for s in lines[1:]),
          "Invalid submission format")
    check(coords[1:-1] == [sites[i][:2] for i in order], "Entry differs from Lean order")
    check(coords[0] == (24, 15) and coords[-1] == (28, 2) and
          "⟨⟨24,15⟩, Proof.orderA.map Proof.site, ⟨28,2⟩⟩" in data, "Wrong endpoints")
    stops = [coords[0]+(0,)] + [sites[i] for i in order] + [coords[-1]+(0,)]
    check(stops[0] in shore and stops[-1] in shore, "Endpoint off shore")
    keys = [key(a, b) for a, b in zip(stops, stops[1:])]
    graph = {(0, j): (near[j], sites[j][2]) for j in range(1, 61)}
    for i, j in combinations(range(1, 61), 2):
        a, b = sites[i], sites[j]
        if (a[2]-b[2])**2 <= 16*d2(a, b):
            graph[i, j] = key(a, b)
    winners = [exceptional(order), exceptional(other)]
    for edges in winners:
        check(len(edges) == 61 and edges <= graph.keys(), "Bad reference tour")
        check(Counter(graph[e] for e in edges) == Counter(keys), "Reference cost mismatch")
    lo = sum(map(weight, keys))
    target = lo + 20*len(keys)
    check(f"def target : ℕ := {target}" in data, "Different threshold")
    small, large = lo*UNIT, target*UNIT
    cents = int(100*small + Fraction(1, 2))
    check(cents == int(100*large + Fraction(1, 2)), "Inconclusive time interval")
    check(lines[0] == f"{cents//100}.{cents%100:02}", "Rounding error")
    coef = radicals(keys)
    with localcontext() as ctx:
        ctx.prec = 50
        seconds = original_time(stops)
        exact = sum(v*Decimal(k).sqrt() for k, v in coef.items())*125/4
        check(abs(seconds-exact) < Decimal("1e-40"), "Leg formula check failed")
    rows, decisions, cases = certificates(graph, winners, target)
    return dict(graph=graph, shore=shore, stops=stops, lines=lines, coef=coef,
                seconds=seconds, small=small, large=large, rows=rows,
                decisions=decisions, cases=cases, count=len(decisions))


if __name__ == "__main__":
    d = verify()
    print("60 summits, 41 shore points, 61 feasible legs.")
    print("Seconds via the original speeds:", d["seconds"])
    print("Exact coefficients before multiplying by 125/4:", sorted(d["coef"].items()))
    print("Enclosure: %.9f to %.9f seconds" % (d["small"], d["large"]))
    print(f'{len(d["graph"])} edges, {2**d["count"]} branch assignments, {len(d["rows"])} cases.')
    print("Case  Cuts  Omission credit  Excess over target")
    for n, cuts, saving, gap in d["rows"]:
        print(f"{n:4}  {cuts:4}  {saving:15,}  {gap:18,}")
    print("All checks passed. Optimal entry:", d["lines"][0])
