"""Rational endpoints of the two area estimates. See Analytic_Radius_Reduction.tex."""
from fractions import Fraction as F
from math import isqrt
from functools import lru_cache

P, Q = F('3.141592'), F('3.141593')
D, RT, RTU = F('.9069'), F('3.464101'), F('3.464102')
CAP = {4: 460, 5: 235, 6: 190, 7: 135, 9: 95}
G = {4: F('.69'), 5: F('.98'), 6: F('1.095'), 7: F('1.22'), 9: F('1.375')}


def root(x):
    return F(isqrt(x.numerator*10**16//x.denominator), 10**8)


def ceilroot(x):
    return root(x) + F(1, 10**8)


def down(x, d=10**6):
    return F(x*d//1, d)


def up(x, d=10**6):
    return -down(-x, d)


@lru_cache(None)
def tangent(i, c, W):
    # Monotonicity in A reduces both saturation choices to A=i.
    U = root(i*i+2*i)
    z = 1/U
    assert 2*U-2*(i*i+2*c*i-W/Q)*(z-z**3/3+z**5/5) > W


def fillers():
    # Rows list lower/upper A, break d0, h*. At U=None use the limiting slope.
    cases = [(8,9,1436,1034), (9,10,1439,1030), (10,12,1444,1023),
             (12,15,1449,1016), (15,20,1455,1007), (20,30,1461,999),
             (30,50,1465,992), (50,100,1469,986), (100,None,1473,980)]
    b = F('.885')
    for real in (True,False):
        a = F(1) if real else b
        start = 8
        for L,U,d0,h0 in (cases if real else [(8,None,1540,850)]):
            assert L == start
            start = U
            d0, h0 = F(d0,1000), F(h0,1000)
            z0 = 2*a+d0
            assert h0*h0+d0*d0 <= 4*b*b
            slope = z0-2*b-F('1.733')*h0
            const = a*(a+d0)-h0*h0/2+3*b*b-F('1.733')*h0*z0/2
            assert L*slope+const > 0 and (slope >= 0 or U and U*slope+const > 0)
            for W in (RT,F('3.75')):
                c = 1-W/4-(F('.18')/U if U else 0)
                def test(d, h, loss, angle):
                    z = 2*a+d
                    assert h*(L*(z-2*c)+a*(a+d)-loss) > angle*W*(L+z/2)
                test(F(0), 2*b, F('.54'), F(1,2))
                if real:
                    test(F(1), root(4*b*b-1), F('.54'), F('.816'))
                    test(F('1.4'), root(4*b*b-F('1.4')**2), F('.54'), F('.816'))
                    test(d0, h0, F('.21'), F('.816'))
                else:
                    test(d0, h0, F('.54'), F(1,2))
        assert start is None
    x = F('.316')*P
    assert x-x**3/6+x**5/120-x**7/5040 > F('1.733')*F('1.655')/F('1.885')*(1-x*x/2+x**4/24)
    assert RT**2 < 12 < RTU**2 and Q/RT < D
    assert F('3.75')*F(145,180) < RT*b
    assert F('3.75')*F(146,180) < 4*b*F('.89')
    assert F('3.75')*F(2,3) < RT*b*b


def point(k,n,q,mu,weighted,B,upper=None,L=75,loss=None):
    """Maximum excess in the necessary density inequality. Negative excludes."""
    v, z, g = root(q), ceilroot(upper or q), G[k]
    b = F('.885') if weighted else F(1)
    W = max(RTU, up(F(n-k)/(mu*q))) if weighted else RTU
    assert W <= F('3.75') and v > 3 and mu > 0
    worst = F(-100)
    while L < B:
        U = min(B, L+L//6)
        if L < 200 < U:
            U = 200
        if U < 8*v:
            L = U
            continue
        i, j = max(F(8), down(L/z,1000)), up(U/v,1000)
        t = down(g/z,10000)
        c = down(1-W/4-F('.18')/i)
        u = down(b-2*b*b/i)
        w = up(F('.578')*(1+1/i)**2)
        assert i <= j and 0 < c < F('.134') and 0 < t < u and g < u*v
        tangent(i,c,W)
        Y = 2 if b == 1 else root(2*i*(1-u))
        assert 4*Y*(u-c)/(1+u/i) > W

        def cost(a,Z):
            H = (1-Z/(P*i*i))/(1+t/i)**2
            V = 2*(a-t)+(a-t)**2/i
            d = 2*c*t-t*t+Z/Q+H*((a-t)**2/3-V**2/5)
            f = 2*(t-c)+H*2*(a-t)/3+min(d/(i+t),d/(j+t))
            assert f > 0
            return ((2*root(2*(a-t)+(a*a-t*t)/j)*f-Z/root(i)) /
                    (4*w*(1+u/i)*(u-t)*ceilroot(j)))

        alpha = down(min(cost(b,0), cost(1,W), F('.18'),
                         (RT/2-Q/2-Q*c/i)*i/(3*w*(2*u+u*u/i))))
        assert alpha >= 0
        q0 = D*(U/(U+g))**2
        q1 = D*(U/(U+u*v))**2
        a = F('.119') if L >= 200 and U <= 350 else F('.172')
        h = (loss if loss is not None else a)-mu*2*c*v
        slope = 1-mu+max(h/U,h/L)-4/(Q*U*U)
        rhs = k/F('322.23')+mu+max(0,slope*q1,slope*q0-mu*alpha*(q0/q1-1))
        worst = max(worst,rhs-1)
        L = U
    return worst
