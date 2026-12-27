"""Independent check of the density inequality on every emitted interval.

Uses the CSV and the explicit formulae in the proof, without importing the
verifier, NumPy or pricing.py. This is an additional check, not a source of rates.
"""

import csv
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

P, U = F("3.141592"), F("3.141593")
R = F("3.464101")


def lower(x, n=10**6):
    return F(x.numerator * n // x.denominator, n)


def upper(x, n=10**6):
    return -lower(-x, n)


def root(x):
    return F(isqrt(x.numerator * 10**16 // x.denominator), 10**8)


def high(x):
    return root(x) + F(1, 10**8)


def check(row):
    L = F(row["L"])
    H = L + 5
    q = F(row["low"])
    wt = row["kind"] == "weighted"
    mu = F(row["rate"])
    a = F(row["gamma"]) / (1000 * P)
    g = F(701 if L < 250 else 702, 1000)
    v = root(q)
    z = high(F(row["high"]) if wt else q)
    W = F("3.464102")
    b = F(1)
    if wt:
        W = max(W, upper((F(row["cap"]) - 4) / (q * mu)))
        b = F(".885")
    i = lower(L / z, 1000)
    j = upper(H / v, 1000)
    assert i >= 8
    t = lower(g / z, 10000)
    u = lower(b * (1 - 2 * b / i))
    w = upper(F(".578") * (1 + 1 / i) ** 2)
    c = lower(1 - W / 4 - F(".18") / i)
    assert 0 < c < u < b and 0 < t < u and W <= F("3.75")

    def endpoint(x, Z):
        h = (P * i**2 - Z) / (P * (i + t) ** 2)
        d = x - t
        V = d * (2 + d / i)
        y = 2 * c * t - t * t + Z / U + h * (d * d / 3 - V * V / 5)
        f = 2 * (t - c + h * d / 3) + y / ((i if y < 0 else j) + t)
        assert f > 0
        return (
            (2 * root(d * (2 + (x + t) / j)) * f - Z / root(i))
            * i
            / (4 * w * (i + u) * (u - t) * high(j))
        )

    alpha = lower(
        min(
            F(".18"),
            ((R - U) * i / 2 - U * c) / (3 * w * u * (2 + u / i)),
            endpoint(1, W),
            endpoint(b, 0),
        )
    )
    assert alpha >= 0
    p = (
        1
        - mu
        + (a - 2 * c * mu * v) / (L if a >= 2 * c * mu * v else H)
        - 4 / (U * H * H)
    )
    q0 = F(".9069") / (1 + g / H) ** 2
    q1 = F(".9069") / (1 + u * v / H) ** 2
    assert q0 > q1 > 0
    gaps = [
        1 - F(400, 32223) - mu - p * x + mu * alpha * max(0, x / q1 - 1)
        for x in (0, q1, q0)
    ]
    assert min(gaps) == F(row["slack"]) > F(765208, 10**12)
    return (
        gaps.index(min(gaps)),
        min(gaps),
        (v, z, i, j, t, u, w, W, c, alpha, p, q0, q1),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    count = [0, 0, 0]
    closest = F(1)
    with Path(__file__).with_name("comparisons.csv").open(encoding="ascii") as f:
        for row in csv.DictReader(f):
            piece, gap, values = check(row)
            count[piece] += 1
            if gap < closest:
                closest = gap
                best = values
    assert sum(count) == 16878
    print("PASS independent evaluation of (8), minimisers at 0, q1, q0", *count)
    print("Minimum exact slack", closest)
    print("Parameters at the minimum, rounded down to units of 1e-8")
    for key, x in zip("v- v+ i j t u w W c alpha p q0 q1".split(), best):
        print(key, x * 10**8 // 1)
