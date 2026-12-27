"""Finite inputs to the edge projection and side monotonicity lemmas."""

from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from pathlib import Path
import os
import subprocess
import csv

if not __debug__:
    raise RuntimeError("Python assertions are required")
ROOT = Path(__file__).resolve().parent
SIZES = {5: (789, 413), 6: (84, 34), 7: (16, 9), 8: (99, 47)}


def constants():
    def series(q, n):
        return sum(F((-1) ** j, (2 * j + 1) * q ** (2 * j + 1)) for j in range(n))

    lo, hi = (
        16 * series(5, 12) - 4 * series(239, 5),
        16 * series(5, 13) - 4 * series(239, 4),
    )
    assert F("3.141") < lo < hi < F("3.142")

    def below(d):
        t = d * lo / 180
        return t - t**3 / 6 + t**5 / 120 - t**7 / 5040

    t = hi * 34 / 180
    assert t - t**3 / 6 + t**5 / 120 < F(100, 177)
    assert below(64) > F(".89") and below(73) > F(".956")
    a = F(100, 177)
    assert 4 * a * a * (1 - a * a) > F(".931") ** 2
    assert F(".8660254") ** 2 < F(3, 4)
    assert 17320508**2 < 3 * 10**14 < 17320510**2
    assert F(".931") ** 2 < 1 - F(".36") ** 2
    assert F(".956") ** 2 < 1 - F(".25") ** 2


def lower_band():
    """Arithmetic checks for the closed-form 32-site argument in the paper."""
    a, b, pivot = F(581, 64), F(594, 64), F(101, 11)
    p = F(14, 15) - F(6, 10**6)
    assert 2 * F("2.155")**2 > b and F("3.05")**2 > b
    assert F("3.04")**2 + F(".20")**2 > b
    assert 4 + F("2.30")**2 > b and 9 + F(".531")**2 > b
    assert F("2.95")**2 + F(".80")**2 > b
    assert F("2.96")**2 + F(".73")**2 > b
    assert F("2.95")**2 + F(".95")**2 > b
    assert 2 * F(".345") + 2 * F(".345")**2 > b - F(17, 2)
    assert 3 * F(".45") - 5 * F(".031") > b - F(17, 2)
    assert F(4, 17)**2 + F(1, 17)**2 < F(1, 16)
    A, C = F(".8660254") * 4 * a * p, F(".956") * 4 * a * p
    assert A > F("29.35") and 4 * a * p * F(".931") > 30
    s0, s1 = 30 - F(1, 3), 30 - F(34, 180)
    assert s0 + (s1 - s0) * (s0 - A) / (C - A - s1 + s0) < F("29.7")

    def below(q, score, e):
        L = 4 * q
        assert 0 < L - e and (L - e)**2 < 4 * (L**2 - (score / p)**2)

    def slope(q, score):
        # F'_s = 4 - sqrt(slope), increasing in q.
        return (32 * q)**2 / ((4 * q)**2 - (score / p)**2)

    below(a, 30, F("2.524"))
    assert slope(a, 30) < 18**2 and slope(b, 30) > 15**2
    assert slope(b, F("29.7")) > 15**2
    shift = F(9, 20) * (b - F(17, 2))
    assert (F("6.025") - shift)**2 > 32 and F("6.025")**2 < 4 * a
    assert (F("6.234") + shift)**2 < 45 and F("6.234")**2 > 4 * a + F("2.524")
    # Once the proxies are confined, the tiny hand table can be checked directly.
    points = {(x, y) for x in range(-6, 7) for y in range(-6, 7)
              if 34 <= x*x + y*y <= 44}
    norm = lambda x, y: x*x + y*y
    assert {norm(x,y) for x,y in points} == {34,36,37,40,41}
    assert {(x,y,i,j) for x,y in points if x >= y >= 0 for i,j in points
            if x*j > y*i and (i-x,j-y) in points
            and norm(x,y) <= min(norm(i,j),norm(i-x,j-y))} == {(5,3,0,6),(6,1,2,6)}
    assert F(9,8) + F(13,8) == F(11,4) and 41 < F(13,2)**2
    below(a, F("29.7"), 41 - 4*a - F(11,2)*(a-F(17,2)))
    assert 40 - 4*pivot - F(24,5)*(pivot - F(17,2)) == 0
    below(pivot, 30, 41 - 4*pivot - F(9,2)*(pivot-F(17,2)))
    print("PASS half-integer centres, 13 hand-proved intervals, 581/64 <= q <= 594/64")



def build():
    target = ROOT / ("face_bound.exe" if os.name == "nt" else "face_bound")
    flags = ["-std=c++20", "-O3", "-UNDEBUG", "-Wall", "-Wextra"]
    if os.getenv("CHECK_UB"):
        flags.extend(["-fsanitize=undefined", "-fsanitize-undefined-trap-on-error"])
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            *flags,
            str(ROOT / "face_bound.cpp"),
            "-o",
            str(target),
        ],
        check=True,
    )
    return target


def check(stage, items, exe=None):
    """Input fields are cap, k, rate, l, h, m, T, B, beta*3000 and coefficients."""
    constants()
    projection = {}
    for line in (ROOT / "projection.txt").read_text().splitlines():
        z, k, l, h, m = map(int, line.split())
        if z == stage:
            assert (k, l, h) not in projection
            projection[k, l, h] = m
    assert (len(items), len(projection)) == SIZES[stage]
    jobs, manual = [], []
    if stage == 5:
        lower_band()
    for n, k, r, l, h, m, T, B, f, *coeff in items:
        original = m
        mode = 2
        if (k, l, h) in projection:
            mode = 1
            m = projection.pop((k, l, h))
            assert m >= original and m % original == 0 and T == 0
            # A finer nested mesh only removes grants. Setting beta to
            # zero also weakens the mixed-face requirement, checked below.
            if f:
                assert stage == 5 and n >= 31 and n * (F(1, 15) + F(6, 10**6)) > 2
            f = 0
        assert m in (64, 128, 256, 512) and 37184 <= l < h <= 100 * 4096
        assert 0 <= T <= 8 and 1 <= B <= 10 and len(coeff) == B * T * (T + 1) // 2
        for j, (a, b) in enumerate(combinations(range(T + 1), 2)):
            assert max(map(abs, coeff[j * B : j * B + B])) <= (
                2000 if stage == 5 else min(2000, 500 * (a + b))
            )
        assert isqrt(h * m * m // 4096 * 1000**2) + 1 + 1415 <= isqrt(
            l * m * m // 4096 * 1020**2
        )
        if stage == 5:
            assert k == 2 and r == 2800 and 0 <= f <= 1400
            p = F(2800 - f, 3000) - F(6, 10**6)
            g = 1 - F(f, 3000)
            assert p > F(".874") * g
            j = int(l >= 11 * 4096) + int(l >= 35 * 4096)
            W = F((3810, 3730, 3600)[j], 1000)
            extra = max(0, F(max(map(abs, coeff), default=0), 3000) - g / 6)
            assert g * n - 2 + extra / F(".85" if j == 2 else ".90") <= W * p * F(
                l, 4096
            )
        else:
            assert not f and (k in (4, 5, 6) if stage == 6 else k == 4)
        if stage == 5 and l < 594 * 64:
            assert (n, h, T, f) == (32, l + 64, 0, 0)
            manual.append((k, l, h, 0, 0, n, 0, 0, 0, 0, 0))
            continue
        jobs.append((n, [mode, stage, l, h, m, k, r, T, B, f, *coeff]))
    assert not projection
    assert [row[1] for row in manual] == (list(range(581*64, 594*64, 64)) if stage == 5 else [])
    exe = exe or build()
    workers = min(int(os.getenv("JOBS", min(os.cpu_count() or 1, 8))), len(jobs))
    assert workers >= 1

    def run(batch):
        raw = "".join(" ".join(map(str, entry)) + "\n" for _, entry in batch)
        proc = subprocess.run(
            [str(exe)], input=raw, text=True, stdout=subprocess.PIPE, check=True
        )
        lines = proc.stdout.splitlines()
        assert len(lines) == len(batch)
        result = []
        for line, (cap, entry) in zip(lines, batch):
            mode, z, l, h, m, k, r, T, B, f, *_ = entry
            key, x, ok, n, count, visits, slices, queries = map(int, line.split())
            assert (key, x, ok) == (z, l, 1) and k < n <= cap, (entry[:10], line)
            assert count > 0 and (mode == 2 or visits == 0)
            result.append((k, l, h, m, mode, n, f, count, visits, slices, queries))
        return result

    with ThreadPoolExecutor(max_workers=workers) as pool:
        outputs = sorted(
            row
            for part in pool.map(run, [jobs[i::workers] for i in range(workers)])
            for row in part
        )
    outputs = sorted(outputs + manual)
    with (ROOT / f"faces_{stage:02d}.csv").open(
        "w", newline="", encoding="ascii"
    ) as out:
        w = csv.writer(out, lineterminator="\n")
        w.writerow(
            [
                "k",
                "l",
                "h",
                "mesh",
                "mode",
                "cap",
                "beta3000",
                "nodes",
                "joint_tests",
                "slices",
                "range_maxima",
            ]
        )
        w.writerows(outputs)
    one = [row for row in outputs if row[4] == 1]
    assert (len(outputs), len(one)) == SIZES[stage]
    print(
        "PASS interior triangles",
        len(outputs),
        "intervals,",
        len(one),
        "edge projections,",
        len(outputs) - len(one) - len(manual),
        "joint rows",
    )
    print(
        "PASS analytic angle bound,",
        sum(row[8] for row in outputs),
        "joint tests,",
        sum(row[10] for row in outputs),
        "column queries",
    )


def shared(replay, source, exe=None):
    rows = {}
    for line in source.read_text().splitlines():
        l, h, *fields = map(int, line.split())
        assert (l, h) not in rows
        rows[l, h] = fields
    items = []
    direct = 0
    for l, h in replay.intervals():
        if replay.count_ok(replay.cap(h, 256 if l < 35 * 4096 else 128), l):
            direct += 1
            continue
        m, T, B, f, *coeff = rows.pop((l, h))
        n = replay.cap(h, m)
        replay.check_dummy(n, l, f, max(map(abs, coeff), default=0))
        if f:
            replay.check_dummy(n, l, 0, max(map(abs, coeff), default=0))
        items.append((n, 2, 2800, l, h, m, T, B, f, *coeff))
    assert direct == 1916 and not rows
    check(5, items, exe)
    print("PASS shared 02a and 05 bound, 1916 direct intervals and 789 weighted rows")


if __name__ == "__main__":
    import replay

    shared(replay, ROOT / "rows.txt")
