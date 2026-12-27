"""Rational certificates for the four-piece rectangle proof. Run with Python 3.9+."""

from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt, lcm

if not __debug__:
    raise RuntimeError("Run without -O so the checks execute.")


def atan_sum(m, n):
    return sum(Q((-1)**j, (2*j + 1) * m**(2*j + 1)) for j in range(n))


# Put a = atan(1/5), b = atan(1/239). Then 0 < b < a < pi/8
# since tan(pi/8) = sqrt(2) - 1 > 1/5. Doubling twice gives tan(4a)
# = 120/119, hence tan(4a-b) = 1 and 4a-b = pi/4. Alternating
# partial sums with even and odd term counts enclose each arctangent.
pi_lo = 16*atan_sum(5, 12) - 4*atan_sum(239, 13)
pi_hi = 16*atan_sum(5, 13) - 4*atan_sum(239, 12)
assert Q("3.14159265358979") < pi_lo < pi_hi < Q("3.14159265358980")


def root(x, upper=False):
    """Floor the square root on a decimal grid, adding one step for an upper bound."""
    x = Q(x)
    scale = 10**14
    return Q(isqrt(x.numerator * scale**2 // x.denominator) + upper, scale)


k_lo = root(1 + pi_lo/3 - root(3, True))
k_hi = root(1 + pi_hi/3 - root(3), True)
assert Q(".56137932240") < k_lo < k_hi < Q(".56137932241")
square_lo, square_hi = root(2) + k_lo, root(2, True) + k_hi
wide_lo = 1 + pi_lo/3 + root(3)/2
wide_hi = 1 + pi_hi/3 + root(3, True)/2
for label, lo, hi, answer in [
    ("Square", square_lo, square_hi, 19756),
    ("Wide", wide_lo, wide_hi, 29132),
]:
    assert 2*answer - 1 < 20000*lo < 20000*hi < 2*answer + 1
    print(label, "in ten-thousandths =", answer)


@lru_cache(None)
def F(t, p=1, offset=0, upper=False):
    """Bound the integral of sqrt(1 - (offset + p*s)^2) from 0 to t."""
    t, p, offset = Q(t), Q(p), Q(offset)
    assert t >= 0 and p >= 0 and 0 <= offset <= offset + p*t <= 1
    # All arguments at right endpoints have the same denominator den.
    n, scale = 200000, 10**9
    step = p*t/n
    den = lcm(offset.denominator, step.denominator)
    start, jump = int(offset*den), int(step*den)
    total = 0
    for i in range(1, n+1):
        x = start + i*jump
        total += isqrt((den**2 - x**2) * scale**2 // den**2)
    # The decreasing integrand makes this a lower sum. Root flooring
    # loses at most t/scale and the two endpoint sums differ by at most t/n.
    return t*total/(n*scale) + (t/scale + t/n if upper else 0)


def C(t):
    return F(t) + F(1-t)


assert C(Q(1, 3)) > Q(".94")
assert F(".8") > Q(".7")
assert C(Q(".62")) > Q(".948")
assert 4*(2*F(".5", upper=True) - pi_lo/4) < Q(".69")
assert Q("1.5") + pi_lo/4 + root(pi_lo/2) - Q("2.914") > Q(".62")


def G(t, upper=False):
    return F(t, ".4", ".6", upper)


def A(u):
    return F(1-u, ".6") + F(u) + G(u)


assert A(Q(".62")) > Q("1.3769")
assert A(1) > Q("1.3445")
for w, v, target in [
    (Q(".62"), Q(".3107"), Q("1.5698")),
    (Q("1.15"), Q(".7664"), Q("1.5752")),
]:
    B = Q("1.35") - Q(".6")*w + F(w, ".5") + F(v, ".1") - w*v/2 - G(v, True)
    assert B > target
    x, y = 1 - (v/10)**2, 1 - (Q(".6") + Q(".4")*v)**2
    assert root(x) - w/2 - root(y, True) > -Q(".00003")
    assert root(x, True) - w/2 - root(y) < Q(".00003")
assert Q("1.3445") + Q("1.5698") - Q(".00003") > Q("2.914")
print("Arm integrals and tangent bounds passed.")

# Bounds for the H configuration. Squaring below compares positive quantities.
m, delta, c = Q(".071"), Q(".187"), Q(".914")
assert wide_hi - root(pi_lo) < Q("1.141")
assert (Q("1.141") - 1)/2 < m
assert 2*root(pi_lo) - wide_hi > Q(".63")
assert wide_hi - 2 < c and 1/(2*c) > Q(".547")
assert Q("1.38")*m**2 < (Q(".547") - Q(".345"))*delta**2
assert Q("1.38")*m**2 + Q(".345")*delta**2 < Q(".020")
r = Q(".665")
assert r**6 < (3*Q(".29"))**2 * (1 - ((1+m)*r)**2)**3
assert c**3/6 < Q(".13")
print("H configuration bounds passed.")

# Near comparisons in the case analysis and in the final length enclosures.
assert Q("1.97559") < square_lo < square_hi < Q("1.97560")
assert Q("2.91322") < wide_lo < wide_hi < Q("2.91323") < Q("2.914")
assert 3/root(2, True) + root(2)*k_lo > Q("2.9152") > wide_hi
corner, single, interior = root(pi_lo/2), root(pi_lo), root(2*pi_lo)
assert 1 + corner + single > 2*square_hi
assert 5*single/4 > square_hi
assert interior + min(1 + 2*corner, 2 + single) > 2*wide_hi
assert 2 + single + 2*corner > 2*wide_hi
assert Q("1.914") - corner < Q(2, 3)
assert min(single + Q(".2"), corner + single/2) > Q("1.914")
assert wide_hi - single - 1 < Q(".142")
assert wide_hi + Q(".142") < interior + 1
assert single + corner > wide_hi
assert Q("2.914") - min(2*corner, 1 + single) < Q(".408")
assert Q("2.914") - pi_lo/4 - Q("1.5") < Q(".629")
assert 2*Q(".629") + Q(".408") < single
assert Q("1.5") + Q(".948") + corner - Q("2.914") > Q(".787")
assert Q(".63") - Q(".020") >= Q(".61")
assert (Q("1.141") + delta)/2 < Q(".665")
assert 2/root(3, True) > Q("1.15")
assert Q("1.20") + Q("1.15") - Q(".58") - Q(".13") - Q("1.38") > 0
print("Case comparisons and length enclosures passed.")
