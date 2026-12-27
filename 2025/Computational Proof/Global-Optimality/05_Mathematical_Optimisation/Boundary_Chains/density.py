"""Density comparisons for the two lower bands."""

from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

import area
import scan
from face_bound import check as verify_faces
from pricing import RT, G, P, ceilroot, fillers, point, root

ROOT = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Assertions required")


def interiors():
    rows = [
        tuple(map(int, s.split())) for s in Path("rates.txt").read_text().splitlines()
    ]
    args = []
    for n, l, h, rate, m, T, bins, *coeff in rows:
        assert 4 < n <= 112 and 4096 * F("12.5") <= l < h <= 4096 * 34
        assert m in (128, 256) and 2100 <= rate <= 3000
        assert ceilroot(F(h, 4096)) + ceilroot(F(2)) / m < F("1.02") * root(F(l, 4096))
        assert 0 <= T <= 8 and 1 <= bins <= 10 and len(coeff) == T * (T + 1) * bins // 2
        for index, (a, b) in enumerate(combinations(range(T + 1), 2)):
            assert all(
                abs(x) <= min(2000, 500 * (a + b))
                for x in coeff[index * bins : (index + 1) * bins]
            )
        args.append((n, 4, rate, l, h, m, T, bins, 0, *coeff))
    verify_faces(7, args)
    return rows


CUTS = [(3800, 4040), (4510, 4650), (5900, 6100), (8000, 8300), (10000, 10500)]


def compare(rows):
    for A, B, g, c, intervals in [
        (110, 200, 697, 172, [(3535, 14000)]),
        (250, 255, 702, 94, [*CUTS, (5700, 5710), (7905, 7911)]),
    ]:
        G[4] = F(g, 1000)
        assert (A + G[4]) ** 2 < (A + F(".707")) ** 2 - F("1.415") ** 2
        cover = []
        for n, l, h, rate, *_ in rows:
            q, end = F(l, 4096), F(h, 4096)
            val = point(
                4, n, q, F(rate, 3000), True, B, end, 75 if B == 200 else A, F(c, 1000)
            )
            if val < 0:
                cover.append((q, end))
        for lo, hi in intervals:
            low, high = max(F(lo, 1000) ** 2, F("12.5")), F(hi, 1000) ** 2
            for n, d in enumerate(area.jumps, 1):
                q = max(low, F(d, 512**2))
                h = min(high, F(area.jumps[n], 512**2) if n < len(area.jumps) else high)
                if q >= h:
                    continue
                for l, u in sorted(cover):
                    if l <= q:
                        q = max(q, u)
                if q < h:
                    val = point(
                        4,
                        n,
                        q,
                        (n - 4) / q / RT,
                        False,
                        B,
                        None,
                        75 if B == 200 else A,
                        F(c, 1000),
                    )
                    assert val < 0, (n, q, h, val)
        print("PASS density comparisons", A, B)


def check():
    fillers()
    assert scan.scan()[250] <= 295 and F(".295") < P * F(".094")
    assert F(".54") < P * F(".172")
    compare(interiors())


if __name__ == "__main__":
    check()
