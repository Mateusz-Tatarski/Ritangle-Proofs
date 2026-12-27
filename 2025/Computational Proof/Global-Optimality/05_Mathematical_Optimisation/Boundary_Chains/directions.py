"""Verification of the displayed extremal-direction inequalities.

Each proof line supplies its own sites and substitutions. No owner assignment
is constructed. The two intervals at a site are necessary bounds only.
"""

from collections import defaultdict
from pathlib import Path

from rows import (
    D,
    bounds,
    chord,
    eps,
    half,
    horizontal,
    indices,
    reach,
    screen,
    sqrt,
    switch,
    upper,
    w2,
)


def norm(x, y):
    return sqrt(x * x + y * y)


def geometry(shape, L, U, cut, sign, sites):
    B, V, n, k, p, q, l, x, X, y, T = shape
    assert k == p == q == l and T < D(".02") and sign in (-1, 1)
    assert 2 <= len(sites) <= 12 and 345 < L <= U < 460
    # Opposite the displacement (+), or towards it (-).
    h = []
    g = []
    r = []
    for u, v in sites:
        assert u >= 0 and v >= 0 and (u - n) % 1 == (v - n) % 1 == 0
        d = norm(u, v)
        r.append(d)
        if sign < 0:
            lo = d - U - w2 * T - eps
            hi = d - L + eps
        else:
            lo = d - U - eps
            if cut and u * u + v * v == cut:
                lo = D(0)
            extra = max(0, u - k + v - n, v - n) * T / B
            hi = min(d - B + extra, d - L + w2 * T) + eps
        assert lo > 0 or (sign > 0 and cut and u * u + v * v == cut)
        assert 0 <= lo <= hi < D(".779")
        h.append(hi)
        g.append(lo)
    gap = {}
    for j, (u, v) in enumerate(sites):
        for i, (a, b) in enumerate(sites[:j]):
            # Directions run clockwise throughout this short arc.
            d2 = (u - a) ** 2 + (v - b) ** 2
            assert b * u - a * v > T * (abs(u - a) + abs(v - b)) + eps and d2 < 625
            e = w2 * T * sqrt(d2) / 344 + eps
            z = abs(r[i] - r[j])
            lo = (
                sqrt(max(0, d2 - (z + e) ** 2) / ((1 + h[i] / L) * (1 + h[j] / L)))
                - eps
            )
            hi = (1 + d2 / (22 * L * L)) * sqrt(
                (d2 - max(0, z - e) ** 2) / ((1 + g[i] / U) * (1 + g[j] / U))
            ) + eps
            assert 0 < lo <= hi
            gap[i, j] = lo, hi
            gap[j, i] = -hi, -lo
    return h, gap


def inequalities(L, U, b, S, a, A, h, gap, proof):
    assert D(".79") <= b < S <= D(".91") and D("3.535") <= a < A <= D("11.5")
    low = (b, a)
    high = (S, A)
    I = {}
    for i, x in enumerate(h):
        for t, B in enumerate(high):
            d = reach(B, x) / sqrt(1 + B / U) + eps
            I[i, t] = (-d, d)

    def lift(i, t):
        l, u = I[i, t]
        d = max(0, l, -u)
        B = high[t]
        return min(h[i], h[i] - B + sqrt(max(0, B * B - d * d / D("1.0002"))) + eps)

    def restrict(i, t, j):
        l, u = I[i, t]
        lo, hi = gap[i, j]
        p = low[t]
        z = lift(i, t)
        bounds = []
        if (j, t) in I:
            r, s = I[j, t]
            bounds.append((r + lo - eps, s + hi + eps))
        for T, q in enumerate(low):
            if (j, T) not in I:
                continue
            r, s = I[j, T]
            if switch(L, p, q, h[i], h[j], max(-lo, hi)):
                continue
            v = lift(j, T)
            K = min((2 * p + z) * (2 * q - z), (2 * p - v) * (2 * q + v))
            sep = sqrt(K / ((1 + (p + z) / L) * (1 + (q + v) / L))) - eps
            if i < j:
                bounds.append((l, hi + s - sep + eps))
            else:
                bounds.append((lo + r + sep - eps, u))
        parts = [(max(l, x), min(u, y)) for x, y in bounds if max(l, x) <= min(u, y)]
        if parts:
            I[i, t] = min(p for p, q in parts), max(q for p, q in parts)
        else:
            del I[i, t]
        return (i, 0) not in I and (i, 1) not in I

    for step in proof:
        i, t, j = int(step[0], 16), int(step[1]), int(step[2], 16)
        if restrict(i, t, j):
            return True
    return False


# For the three exceptional labels the interval may straddle a lattice norm.
def bands(t):
    L, U, n, k = t[:4]
    cut = {
        (D("354.5"), D("23.5")): D("78.5") ** 2 + D("346.5") ** 2,
        (346, 23): 35**2 + 345**2,
        (358, 24): 36**2 + 357**2,
    }.get((n, k))
    if cut and L < sqrt(cut) < U:
        yield L, sqrt(cut) + eps, cut
        yield sqrt(cut) - eps, U, None
    else:
        yield L, U, None


def read_lemmas():
    cases = defaultdict(list)
    for raw in Path("inequalities.txt").read_text().splitlines():
        head, *row = raw.split()
        if head == "case":
            i, j, n, k = map(int, row)
            part = []
            cases[n, k].append((i, j, part))
        else:
            sign, count = map(int, row[:2])
            xy = [D(q) / 2 for q in row[2 : 2 + 2 * count]]
            sites = list(zip(xy[::2], xy[1::2]))
            part.append((int(head), sign, sites, row[2 + 2 * count :]))
    return cases


def check_label(t, start, cases):
    L, U, n, k, p, q, l, *_ = t
    assert k == p == q == l, (start, t)
    picks = [z for z in cases[2 * n, 2 * k] if start <= z[0] < start + 50]
    cursor = start
    count = 0
    for i, j, part in picks:
        assert cursor == i < j <= start + 50
        cursor = j
        b, S = D(i) / 10000, D(j) / 10000
        # Subintervals may sharpen away the original label.
        here = [v for v in indices(n, b, S) if v[3:7] == t[3:7] and not screen(v, b, S)]
        rows = iter(part)
        for v in here:
            for low, high, cut in bands(v):
                a = 3535
                while a < 11500:
                    A, sign, points, proof = next(rows)
                    assert a < A <= 11500
                    h, gap = geometry(v, low, high, cut, sign, points)
                    assert inequalities(
                        low, high, b, S, D(a) / 1000, D(A) / 1000, h, gap, proof
                    )
                    a = A
                    count += 1
        assert next(rows, None) is None
    assert cursor == start + 50, (start, n, k)
    return count


def check():
    assert D(".70710678") ** 2 < half
    for i in range(707, 910):
        horizontal(D(i) / 1000 if i > 707 else D(".70710678"), D(i + 1) / 1000)
    for b, S in [(D(".91"), D(".92")), (D(".92"), D(1))]:
        t = D(".45")
        h = [j * w2 * sqrt(2 * t / 345) + D(j * j) / 345 + eps for j in range(1, 11)]
        assert upper(D(345), b, S, w2, 1 / w2 - t + eps, 6)
        assert chord(D(345), b, S, w2, h)
    cases = read_lemmas()
    total = [0, 0, 0, 0]
    count = 0
    for i in range(780, 910, 5):
        b, S = D(i) / 1000, D(i + 5) / 1000
        bounds(D(345), b, S)
        stats = [0, 0, 0, 0]
        for j in range(689, 920):
            for t in indices(D(j) / 2, b, S):
                z = screen(t, b, S)
                stats[z] += 1
                if z == 0:
                    count += check_label(t, 10 * i, cases)
        print(
            "1000s",
            i,
            i + 5,
            "local / axial / upper diagonal / lower diagonal",
            *stats,
            flush=True,
        )
        total = [a + b for a, b in zip(total, stats)]
    print("PASS chord indices", *total, "and", count, "local inequalities")


if __name__ == "__main__":
    check()
