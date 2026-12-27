"""Exact arithmetic checks for the two Ritangle text reports.

Run from the Ritangle folder:
    python -B verification/verify_bounds.py

Only integers and fractions decide assertions. Decimal displays at the end
are illustrative, not proof inputs. The analytic geometric proofs are in
the reports; this script is not an exhaustive search over arrangements.
"""

from fractions import Fraction as F


def residue_m(x, y):
    """Canonical class modulo M = <(6,0),(3,5)>."""
    b, remainder = divmod(y, 5)
    return (x - 3 * b) % 6, remainder


def verify_microscopic_cover():
    witnesses = {}
    for x in range(6):
        for y in range(5):
            for b in (-1, 0, 1):
                for a in (-2, -1, 0, 1, 2):
                    cx2 = 1 + 12 * a + 6 * b
                    cy2 = 1 + 10 * b
                    if (2 * x - cx2) ** 2 + (2 * y - cy2) ** 2 <= 34:
                        witnesses[x, y] = (a, b)
            assert (x, y) in witnesses
    assert len(witnesses) == 30

    # The entire disc lies in [-3,4]^2. The slightly larger range is safe.
    points = [
        (x, y)
        for x in range(-4, 6)
        for y in range(-4, 6)
        if (2 * x - 1) ** 2 + (2 * y - 1) ** 2 <= 34
    ]
    assert len(points) == 32
    assert len({residue_m(x, y) for x, y in points}) == 30
    print("PASS: all 30 micro-cover classes; 32 raw points, 30 classes.")


def verify_rejected_candidates():
    points = [
        (x, y)
        for x in range(-4, 6)
        for y in range(-4, 6)
        if (2 * x - 1) ** 2 + (2 * y - 1) ** 2 <= 26
    ]
    residues = {((5 * x - y) % 24, (-x + 5 * y) % 24) for x, y in points}
    assert len(points) == 24
    assert len(residues) == 22
    assert 6**2 < 4 * 10  # L=<(6,2),(0,6)>, radius=sqrt(10).
    print("PASS: index-24 candidate misses two classes; index-36 overlaps.")


def arctan_interval(x, number_of_terms):
    """Even alternating partial sum and its first omitted positive term."""
    assert 0 < x < 1
    assert number_of_terms > 0 and number_of_terms % 2 == 0
    lower = sum(
        ((-1) ** k * x ** (2 * k + 1) / (2 * k + 1)
         for k in range(number_of_terms)),
        F(0),
    )
    upper = lower + x ** (2 * number_of_terms + 1) / (2 * number_of_terms + 1)
    return lower, upper


def verify_pi_bounds():
    low5, high5 = arctan_interval(F(1, 5), 10)
    low239, high239 = arctan_interval(F(1, 239), 4)
    pi_lower = 16 * low5 - 4 * high239
    pi_upper = 16 * high5 - 4 * low239
    assert F("3.14159") < pi_lower < pi_upper < F("3.141593")
    assert 3 < pi_lower
    assert pi_upper < F(22, 7)

    short_lower = 16 * (
        F(1, 5) - F(1, 375) + F(1, 15625) - F(1, 546875)
    ) - F(4, 239)
    assert short_lower == F(1_231_847_548, 392_109_375)
    assert short_lower > F(6283, 2000)
    print("PASS: both Machin-series pi certificates.")


def verify_finite_lower_bound():
    m, n = 1_000_000, 1_732_051
    assert n * n - 3 * m * m == 666_601
    assert (n - 1) ** 2 - 3 * m * m == -2_797_500
    assert (n - 1) ** 2 < 3 * m * m < n * n
    r, h = 30 * m, 30 * n
    area = 2 * r * h
    assert r == 30_000_000
    assert h == 51_961_530
    assert area == 3_117_691_800_000_000
    assert F(1, 4 * r + 4) == F(1, 120_000_004)

    coefficient = -F(r * r, 30) + F(82 * r + 234, 5)
    assert coefficient == -F(149_997_539_999_766, 5)
    assert coefficient < 0
    disc_upper = F(area, 30) + F(6283, 2000) * coefficient + 1
    assert disc_upper == F(48_398_028_090_740_111, 5000)
    gap = area - 322 * disc_upper
    assert gap == F(2_146_977_390_842_129, 2500)
    assert gap > 0
    p_lower = area / disc_upper
    assert p_lower == F(15_588_459_000_000_000_000, 48_398_028_090_740_111)
    assert p_lower > F("322.0887")
    print("PASS: explicit finite construction has P > 322.0887.")
    return p_lower


def verify_upper_bound():
    # Square-root bounds used in the report.
    assert F("1.73205") ** 2 < 3 < F(7, 4) ** 2
    assert F("1.414214") ** 2 > 2
    assert F("2.236068") ** 2 > 5
    assert F("3.162277") ** 2 < 10

    g0 = F(8667, 1_000_000)
    delta_upper = F(3_141_593, 3_464_100)
    assert 0 < delta_upper < 1
    assert (1 - delta_upper) ** 2 > g0
    beta_upper = 1 - g0
    assert beta_upper == F("0.991333")

    a0, b0 = F(559, 1000), F(546, 125)
    assert F("3.1416") * beta_upper / 10 < a0 * a0
    sigma_upper = (
        4 + 2 * F("1.414214")
        + F(8, 5) * F("2.236068")
        - F(8, 5) * F("3.162277")
    )
    assert sigma_upper == F("5.3464936") < F("5.3465")
    b_fourth_upper = (
        4 * beta_upper * F("5.3465") ** 6 / (81 * F("3.14159"))
    )
    assert b_fourth_upper < 364 < b0**4

    # Exact maxima in the two elementary inequalities.
    square_max = a0 * a0 / 156
    z_star = 3 * b0 / (4 * 39)
    quartic_max = b0 * z_star**3 - 39 * z_star**4
    assert quartic_max == 27 * b0**4 / (256 * 39**3)
    constant = square_max + quartic_max
    assert constant == F(496_934_269, 187_500_000_000)
    gap = g0 - constant
    assert gap == F(1_128_128_231, 187_500_000_000)
    assert gap > 0
    upper = 79 / gap
    assert upper == F(14_812_500_000_000, 1_128_128_231)
    assert 13131 * upper.denominator - upper.numerator == 951_801_261
    assert upper < 13131
    assert 1_080_914 / upper > 82
    print("PASS: all global upper-bound constants; supremum <= U < 13131.")
    return upper


def main():
    verify_microscopic_cover()
    verify_rejected_candidates()
    verify_pi_bounds()
    lower = verify_finite_lower_bound()
    upper = verify_upper_bound()
    print("Exact finite-member P lower certificate:", lower)
    print("Exact global supremum upper certificate:", upper)
    print("All exact arithmetic checks passed.")


if __name__ == "__main__":
    main()
