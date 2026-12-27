"""Arithmetic companion to Critical_Radius.pdf. Run with Python 3.10+.

The geometric, separation and charging arguments are in the paper. This
file checks fixed polynomial identities, endpoint inequalities and the
index-30 example. There is no search for neighbours or owners.
"""
from collections import Counter
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Run without -O so that all arithmetic checks execute.")

lo, hi = F(17, 2), F(581, 64)
eta, rmax = F(".36"), F("3.013")
B = {(x, y) for x in range(-2, 4) for y in range(-2, 4)
     if (2*x-1)**2 + (2*y-1)**2 <= 34}
T = {(x, y) for x in range(-3, 5) for y in range(-3, 5)
     if (2*x-1)**2 + (2*y-1)**2 == 50}
P, X, Y = (3, 3), (4, 1), (1, 4)
A0 = B - {(-2, -1), (-1, -2), (-2, 2)}
A1 = (A0 - {(-2, 0)}) | {P, X}
A2 = (A0 - {(2, -2)}) | {P}
A3 = (A1 - {(2, -2), (0, -2)}) | {Y}


def geometry():
    assert hi < rmax**2 and (rmax + eta)**2 < F(25, 2)
    assert F("5.83")**2 < 34 and (F("5.83") - 2*eta)**2 > 26
    assert lo < (F("3.36")-eta)**2 and 3*F("3.36")**2 < 34
    assert 2*F(".254")**2 < eta**2 and 2*F(".254")+eta**2 > hi-lo
    assert F("3.5")-rmax == F(".487") and hi-9 < F(".28")**2
    assert F("3.28")**2 + 4 < 2*lo
    assert (5-F(".738"))**2 > 2*hi
    assert F("2.92")**2+F(".818")**2 > hi
    assert F("1.08")**2+F("2.818")**2 > hi
    assert F("2.987")**2+F(".5")**2 > hi
    assert max(F("10.25"), F("2.131")**2+F("2.5")**2,
               F("3.131")**2+F(".5")**2) < F("3.34")**2
    # sqrt(a)+sqrt(b) < 2 sqrt(q) for the two ends in each configuration.
    for h, t, half, q in [(F("3.25"), F(".5"), F("1.5"), lo),
                          (F("3.28"), F(".5"), F("1.5"), 9),
                          (F("3.014"), F(".014"), 1, 9)]:
        a, b = h*h+t*t, q-half*half
        assert 4*q-a-b > 0 and (4*q-a-b)**2 > 4*a*b


def pairs():
    s, alpha, beta = F("1.733"), F(".55"), F(".45")
    assert s*s > 3 and alpha+beta == 1 and 1/beta < 4
    c = (1/alpha-35/beta)/144
    assert c < 0 < F(3, 4)/alpha+c

    def upper(h, y, q):
        return ((s*h/2+F(1, 4))**2 + 3*y*y/4-y/6)/alpha + (
            (h-s/2)**2+y*y)*c + q*(1/beta-4)

    for q, width, top, limits in [
            (lo, "3.25", "1.25", ("-2.74", "-1.32", "-1.01", "-.08")),
            (9, "3.28", "1.50", ("-3.63", "-2.21", "-1.68", "-.26"))]:
        corners = [(3, 0), (3, "1.5"), (width, 0), (width, top)]
        for (h, y), limit in zip(corners, limits):
            assert upper(F(h), F(y), q) < F(limit)
    t = F(".014")
    assert (4+t)**2+t*t < F("16.113")
    assert (3+t)**2+(1+t)**2 < F("10.113")
    assert 25+(1-t)**2 > F("25.97")
    assert (4+t)*(3+t)+t*(1+t)+s*(4+2*t) < F("19.094")
    m2 = (F("16.113")+4*F("10.113")+2*F("19.094"))/9
    v = 2*(F("25.97")-F("19.094"))/9
    assert m2/alpha+(9-v)/beta-36 < F("-.25")


def product(A, C):
    """Coefficients of p_A(x,y) p_C(1/x,1/y)."""
    return Counter((a-c, b-d) for a, b in A for c, d in C)


# Each row gives ordinate, abscissas with coefficient 1, then those with 2.
# All omitted coefficients of the positive part vanish.
rows0 = [
    (6, [-2, 2], [-1, 0, 1]), (5, [-4, 4], []), (4, [5], []),
    (3, [], [-5]), (2, [-5, 6], []), (1, [-6], [6]), (0, [], [-6, 6]),
    (-1, [-6], [6]), (-2, [6], []), (-3, [-5], []), (-4, [-4, 5], []),
    (-5, [-3, 4], []), (-6, [-1, 2], [0, 1])]
rows1 = [
    (6, [-2, 3], [-1, 0, 1, 2]), (5, [-4, 5], []), (3, [], [-5, 6]),
    (1, [-6, 7], []), (0, [-6, 7], []), (-2, [], [-5, 6]),
    (-4, [-4, 5], []), (-5, [-3, 4], []), (-6, [-1, 2], [0, 1])]
rows2 = [
    (6, [-2, 3], [-1, 0, 1, 2]), (5, [-4, 5], []), (3, [6], [-5]),
    (2, [-5], [6]), (1, [-6], [6]), (0, [], [-6, 6]), (-1, [-6], [6]),
    (-2, [6], []), (-3, [-5], []), (-4, [-4, 5], []),
    (-5, [-3, 2], [3]), (-6, [-1, 1], [0])]
rows3 = [
    (7, [0, 1], []), (6, [], [-2, 3]), (5, [-4, 5], []), (3, [], [-5, 6]),
    (1, [-6, 7], []), (0, [-6, 7], []), (-2, [], [-5, 6]),
    (-4, [-4, 5], []), (-5, [], [-2, 3]), (-6, [0, 1], [])]


def polynomial_tables():
    assert (len(B), len(T)) == (32, 12)
    assert (F("3.536")+F("2.916"))**2 < 42
    assert F("3.536")**2 > F(25, 2) and F("2.916")**2 > lo
    hits, shared = product(T, B), product(B, B)
    cols = [(4, 4), (5, 2), (5, 3), (5, 4), (6, 0), (6, 1), (6, 2)]
    assert [hits[d] for d in cols] == [1, 3, 2, 1, 2, 2, 1]
    assert [shared[d] for d in cols] == [2, 2, 1, 0, 0, 0, 0]
    for A, size, rows, cap in [(A0, 29, rows0, 11), (A1, 30, rows1, 9),
                               (A2, 29, rows2, 11), (A3, 29, rows3, 11)]:
        assert len(A) == size and 2*size+cap == 69
        coeff = product(A, T)
        common = product(A, B)
        coeff.subtract(common)
        coeff.subtract(common)
        expected = {(x, y): k for y, ones, twos in rows
                    for k, xs in [(1, ones), (2, twos)] for x in xs}
        assert +coeff == expected  # unary + takes the positive part


def constants():
    rt = F("1.415")
    assert rt**2 > 2 and (F("3.536")+eta)**2 < 2*lo
    assert F(".97")+rt*rmax < F("5.24")
    assert F(".97")+(rt-1)*rmax < F("2.222")
    assert 34-F("2.222")**2 > F("5.38")**2
    assert F("4.5")*(1+F("5.24")/250)/F("5.38") < F(".855")
    assert 14*F(".079")-F(".086")-F(".855") > F(".16")
    assert 14*F(".12")-F(".1073")-F(".855") > F(".6")


def verify_shell():
    geometry()
    pairs()
    polynomial_tables()
    constants()
    print("PASS analytic critical radius: two-site bounds, shell, four footprints and density")
    # The separate equality construction from the cutoff report, p. 15.
    assert len({((x-3*(y//5)) % 6, y % 5) for x, y in B}) == 30
    assert 3**2 + 5**2 == 34 < 6**2 < 10**2
    print("PASS equality pattern, index 30 and squared separation 34.")


if __name__ == "__main__":
    verify_shell()
