"""Verify the trapped-disc inequality and exclude the whole stage 07 radius range."""

import csv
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
    assert len(rows) == 99
    args = []
    for n, l, h, rate, m, T, bins, *coeff in rows:
        assert 4 < n <= 208 and 4096 * F("12.5") <= l < h <= 4096 * 65
        assert m in (128, 256, 512) and 2100 <= rate <= 3000
        assert ceilroot(F(h, 4096)) + ceilroot(F(2)) / m < F("1.02") * root(F(l, 4096))
        assert 0 <= T <= 8 and 1 <= bins <= 10 and len(coeff) == T * (T + 1) * bins // 2
        for index, (a, b) in enumerate(combinations(range(T + 1), 2)):
            assert all(
                abs(x) <= min(2000, 500 * (a + b))
                for x in coeff[index * bins : (index + 1) * bins]
            )
        args.append((n, 4, rate, l, h, m, T, bins, 0, *coeff))
    verify_faces(8, args)
    return rows


LOW = F(25, 2)
HIGH = F(196)
BANDS = range(200, 345, 5)


def one_disc():
    # jumps[n-1] is a lower bound on 512^2 r^2 for n covered sites.
    jumps = [F(d, 512**2) for d in area.jumps]
    assert jumps == sorted(jumps) and jumps[0] <= LOW and jumps[-1] <= HIGH
    return jumps


def compare(rows):
    jumps = one_disc()
    caps = scan.scan()
    weighted = sorted(
        (F(l, 4096), F(h, 4096), n, F(rate, 3000)) for n, l, h, rate, *_ in rows
    )
    # Fill only the suffix not already paid for by overlapping closed weighted rows.
    # A single ordinary estimate works from its left endpoint up to the next jump.
    ordinary = []
    for n, (start, end) in enumerate(zip(jumps, jumps[1:] + [HIGH]), 1):
        q = max(LOW, start)
        if q >= end:
            continue
        for a, b, _, _ in weighted:
            if a <= q:
                q = max(q, b)
        if q < end:
            ordinary.append((q, end, n, (n - 4) / q / RT))
    print(
        "PASS one-disc bounds,",
        len(jumps),
        "thresholds,",
        len(ordinary),
        "ordinary intervals",
    )
    results = []
    for L in BANDS:
        G[4] = g = F(".701" if L < 250 else ".702")
        assert (L + g) ** 2 < (L + F(".707")) ** 2 - F("1.415") ** 2
        assert 0 <= caps[L] <= 400
        loss = F(caps[L], 1000) / P
        for kind, group in [("weighted", weighted), ("ordinary", ordinary)]:
            for q, end, n, mu in group:
                use_faces = kind == "weighted"
                excess = point(
                    4, n, q, mu, use_faces, L + 5, end if use_faces else None, L, loss
                )
                assert -1 < excess < 0, (L, kind, q, end, n, excess)
                results.append((L, caps[L], kind, q, end, n, mu, -excess))
    with open("comparisons.csv", "w", newline="", encoding="ascii") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(["L", "gamma", "kind", "low", "high", "cap", "rate", "slack"])
        writer.writerows(results)
    print("PASS strict rational density comparisons", len(results))


def audit(rows):
    """Check the saved cover independently of the prefix algorithm.
    Count active intervals between successive endpoints. All left ends are closed.
    Check ordinary caps directly against their next threshold, including ties.
    """
    weighted = {
        (F(l, 4096), F(h, 4096), n, F(rate, 3000)) for n, l, h, rate, *_ in rows
    }
    events = {L: {} for L in BANDS}
    worst = F(1)
    cells = 0
    with open("comparisons.csv", encoding="ascii", newline="") as src:
        for rec in csv.DictReader(src):
            L = int(rec["L"])
            a, b, n, mu, slack = (
                F(rec["low"]),
                F(rec["high"]),
                int(rec["cap"]),
                F(rec["rate"]),
                F(rec["slack"]),
            )
            assert LOW <= a < b <= HIGH and slack > 0 and L in events
            if rec["kind"] == "weighted":
                assert (a, b, n, mu) in weighted
            else:
                assert rec["kind"] == "ordinary" and 4 < n <= len(area.jumps)
                assert n == len(area.jumps) or b * 512**2 <= area.jumps[n]
                assert mu * RT * a == n - 4
            points = events[L]
            points[a] = points.get(a, 0) + 1
            points[b] = points.get(b, 0) - 1
            if slack < worst:
                worst = slack
                closest = (L, a, b, n, rec["kind"])
    for L, points in events.items():
        assert min(points) == LOW and max(points) == HIGH
        active = 0
        for q, delta in sorted(points.items()):
            active += delta
            if q < HIGH:
                assert active > 0, (L, q)
                cells += 1
        assert active == 0
    print(
        "PASS independent interval sweep", len(events), "bands,", cells, "cells, 0 open"
    )
    print("Closest comparison (L, low, high, cap, type)", *closest)
    print(
        "Minimum slack exceeds",
        worst.numerator * 10**12 // worst.denominator,
        "/ 10^12 (rounded down)",
    )


def main():
    area.constants()
    fillers()
    assert F(".707") ** 2 < F(1, 2) and F("1.415") ** 2 > 2
    rows = interiors()
    compare(rows)
    audit(rows)
    print(
        "PASS trapped-disc exclusion: 200 <= R < 345, 25/2 <= r^2 < 196, 1/sqrt(2) <= s < 1"
    )


if __name__ == "__main__":
    main()
