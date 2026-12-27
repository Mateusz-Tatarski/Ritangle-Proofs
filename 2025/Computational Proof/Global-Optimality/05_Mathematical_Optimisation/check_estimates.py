"""Exact checks for the global-optimality optimisation note.

Run with Python 3.10+ from any directory, inside the supplied source tree.
Uses only the standard library. The triangle arguments are analytic. This script
checks their numerical endpoints and the listed reductions of archived data.
It does not execute the geometric search or certify the complete theorem.
"""
from collections import defaultdict
from csv import DictReader
from fractions import Fraction as F
from io import StringIO
from math import isqrt
from pathlib import Path
from zipfile import ZipFile

if not __debug__:
    raise RuntimeError("Enable assertions")
HERE = Path(__file__).resolve().parent
BASE = HERE.parent
CHAIN = BASE / "01_Proof_Chain"


def lower(x):
    x = F(x)
    m = 10**14
    return F(isqrt(x.numerator * m**2 // x.denominator), m)


def upper(x):
    return lower(x) + F(1, 10**14)


def archive(stage, name):
    path, = CHAIN.glob(f"{stage:02d}_*/*.zip")
    with ZipFile(path) as z:
        return z.read(name)


# A0, 10000 c, 100000 f. Rows of Minimum, Chains and Weighted.
ordinary = [(a, c, 100000) for a, c in
            [(8, 800), (12, 1100), (16, 1220), (24, 1260), (31, 1280), (35, 1290)]]
weighted = [
    (40, 1232, 100800), (40, 1248, 100600), (40, 1265, 100400),
    (40, 1282, 100200), (38, 1230, 100800), (36, 1226, 100800),
    (35, 1200, 101000), (31, 1190, 101000), (30, 1170, 101200),
    (25, 1140, 101400), (24, 1100, 101800)]
coupled = {40: (3000, 1930, 8800), 48: (3150, 2050, 8700),
           55: (3200, 2100, 8800)}
Wmax = F("3.527")
PIlo, PIhi = F("3.141592"), F("3.141593")


def ordinary_endpoints():
    assert 2 * upper(3) * F('1.018') < Wmax
    assert 2 * lower(3) / PIhi > F("1.10")
    assert 2 * lower(3) * F("1.018") / PIhi > F("1.12")
    assert 1 - 2 * F(".129") - Wmax / PIlo + F(16, 27) > 0
    margins = []
    for a, C, f in ordinary + weighted:
        c = F(C, 10000)
        w_lo = 2 * lower(3) * F(f, 100000)
        w_hi = 2 * upper(3) * F(f, 100000)
        U = lower(a*a + 2*a)
        C_hi = a*a + 2*c*a - w_lo/PIhi
        assert 2*c*a > w_hi/PIlo
        t = 1 / U
        margin = 2*U - 2*C_hi*(t - t**3/3 + t**5/5) - w_hi
        assert margin > 0
        margins.append((margin, a, C, f))
        assert 2*lower(2*a + 1)*(F(2, 3) - 2*c) > w_hi
    # Cauchy's tangent for the .94 support, then the far-end height and area.
    b, k, j = F("1.94"), F(".842"), F(".49")
    assert upper(b*b-1)/b - F(".06")/b**2 < k
    assert F("1.88")/b**2 > j
    # For p >= 25, polynomials in p-25 have nonnegative coefficients.
    def positive_quadratic(fun):
        a, b, c = [fun(F(x)) for x in (25, 26, 27)]
        quadratic = (c - 2*b + a) / 2
        assert a > 0 and b-a-quadratic >= 0 and quadratic >= 0
    positive_quadratic(lambda p: p*p - (k*p-j)**2 - (F(".539")*p+F(".69"))**2)
    def far(p):
        denom = p*p + 2*(k*p-j)
        C = (p-1)**2 + F(".258")*(p-1) - F("1.10")
        return 2*(F(".539")*p + F(".69"))*(denom-C) - Wmax*denom
    positive_quadratic(far)
    m, a, c, f = min(margins)
    assert m > F(".00066650")
    print(f"17 ordinary tangent tests pass. Minimum margin > {int(m*10**8)/10**8:.8f}"
          f" at A={a}, c={c/10000:g}, f={f/100000:g}.")


def mixed_faces():
    # For the support inequality the chord bound is used only at large d.
    assert upper(F("1.94")**2 - 1) < F("1.663")
    assert 2*upper(F("1.94")**2-F(".97")**2)/F("1.94") < F("1.734")
    assert F(".06")*F("3.82")/(2*F("1.94")) < F(".06")
    assert F(".94")*(F(".94")+F("1.65"))-F("1.08")**2/2+F(".94")**2+2*F(".94")**2 > F("4.4")
    for d, z, factor, h, extra, ell in [
        ("1.68","3.68","1.663","1.08","0","2"),
        ("1.65","3.65","1.734","1.015","0","1.94"),
        ("1.65","3.53","1.734",".85",".12","1.94")]:
        D,Z,P,H,E,L = map(F, (d,z,factor,h,extra,ell))
        assert L*L - D*D > H*H
        assert P*H+E < Z - F("1.88")
        assert (P*H+E)*Z/2 < F("4.4")
    assert F(2, 3)/(1-F(1, 24**2)) < F(".67")
    assert F('1.82') / lower(F("1.82")**2+F("1.015")**2) < F(".89")
    assert 1-(PIhi/7)**2/2 > F(".89")
    # Near filler, far real. Both end values of the concave chord product.
    for d,h in [(0,F("1.94")), (F("1.65"),F(".85"))]:
        assert h*(F("1.24")+d)/F("1.12") > Wmax/2
    # Near real, far filler. Split at 1.5, use a constant after 1.65.
    for d,h in [(0,F("1.94")), (F("1.5"),lower(F("1.94")**2-F("1.5")**2)),
                (F("1.65"),F("1.015"))]:
        angle = F(6,7) if d>F("1.5") else F(1,2)+d/F("3.88")
        assert h*(F("1.742")+d)/F("1.12") > Wmax*angle
        assert h*(F("1.36")+d)/F("1.072")+F(".386") > Wmax*angle
    assert 2*F("1.015")/F("1.072") > 2*F(".88")
    # Coupled, two real neighbours. Check the linear radial estimate at its endpoints.
    for s in [F(0), F("2.1")]:
        assert F("1.45")+s+40*F(".05")*s >= (F("1.4")+F(".95")*s)*(1+s/2)
    assert F("1.08")*(F("1.36")+F(".95")*F("2.1")) > Wmax
    assert 2*F(".95")*lower(4-F(".24")**2) > 4*F(".88")
    assert 2*F(".95")*F("1.08") > 2*F(".88")
    margins = []
    levels = {40: (3572,3583,3621), 48: (3560,3575,3613), 55: (3560,3570,3612)}
    for A,(C,B,T) in coupled.items():
        c,b,t = [F(v,10000) for v in (C,B,T)]
        D = b/t
        assert D < F(".24")
        for d,level in zip([F(0), D, F("1.68")], levels[A]):
            h = lower(4-d*d) if d < 1 else F("1.08")
            value = h*(2-2*c+F(".95")*d) + 2*b + 2*max(0,b-t*d)
            assert value >= F(level,1000) > Wmax
            margins.append(value-Wmax)
        # Two large vertices at the near endpoint g=.12, with a real vertex.
        g = F(".12")
        assert 2*A*(c-g) > g*g+Wmax/PIlo
        assert 2*lower(2*A*(1-g))*(2*(g-c)+2*(1-g)/3) > Wmax
    # Filler near endpoint and real far endpoint, ordinary and coupled.
    assert 2*F('.94') + F('.94')**2/24 < F('1.92')
    assert -2*F('.129') + 2*F('.94')/3 - F('1.92')**2/120 > 0
    assert 2*lower(48*F('.06'))*2*(F('.94')-F('.129'))/(1+F('.94')/24) > Wmax
    assert 2*F('.82') + F('.82')**2/40 < F('1.78')
    assert 2*(F(".12")-F(".32"))+2*F(".82")/3-F("1.78")**2/200 > 0
    assert 2*lower(80*F(".06"))*2*(F(".94")-F(".32"))/(1+F(".94")/40) > Wmax
    assert F("2.125")**2/5 < F("1.10")
    assert F("1.3")*lower(3)/PIhi > F(".71")
    assert F(4,82)+F(".30")/F("1.94") < F(".21")
    assert 1-F("1.3")**2/2+F("1.3")**4/24-F("1.3")**6/720 > F(".21")
    print(f"Coupled mixed faces pass. Minimum endpoint slack against 3.527 = {float(min(margins)):.6f}.")


def gap_and_rows():
    b = F(".707")
    assert lower(150*b+b*b)-upper(F("74.75")) > F("1.676")
    assert F("74.5")/upper(F("74.75")) > F("8.6")
    assert F("1.676")+F("8.6")*F(".07") > upper(2)+b
    assert upper((1+b)**2-F(".43")**2) < F("1.676")
    assert b*upper(1+F(".57")**2) < F(".815")
    assert F("1.53")+F("1.57")**2/F("19.2") < F("1.676")

    def rows(L,b,Q,t,k,m,domain=None,main=False):
        h = F(".708")
        assert h < b <= Q <= L and 0<t<1 and k>=2 and m>=2
        u,v,w = F(1,L),1/Q,1/b
        diff = 1/h-u-v-w
        assert diff>0 and diff**2>4*(u*v+u*w+v*w)
        bound=Q
        if domain:
            S,r,z=domain
            assert b<=S<=r<=z
            bound=min(Q, S if r>=Q else z)
        def G(a,u,v):
            assert 0<=u<=v<b<=a and v<2*h and 2*L*v+v*v<=2*L*b
            return 2*lower(a*b/((1+a/L)*(1+b/L)))-upper(u*(2*a-u))-upper(v*(2*b-v))
        def M(n,x):
            assert 0<x<b and 2*x<n-1
            return (F((n-1)**2,4)+x*x)/(2*x)
        u=1-t+F(k*k,8*L)
        assert G(b,u,u)>1 and M(k,1-t+F(1,8*L))>bound
        rate=F(".1266") if main else upper(2*t/L)
        assert rate**2>=2*t/L
        def e(j):
            return j*rate+F(j*j,2*L)
        a=b
        for n in range(2,m+1):
            g=G(a,e(n-1),e(n))
            p=M(n,e(F(n+1,2)))
            assert g>1
            if main:
                assert p>F([".712","1.926","3.320","4.767","6.217"][n-2])
                assert g>F(["1.730","1.249","1.001","1.233","1.267"][n-2])
                a=max(a,F([".712","1.926","3.320","4.767","6.217"][n-2]))
            else:
                a=max(a,p)
                if domain and a>S:
                    a=max(a,r)
        assert a>bound
    rows(75,F("1.7"),F("6.18"),F(".601"),6,6,main=True)
    print("Analytic path constants and the s < 1.7 obstruction pass.")
    packed, = (BASE/"04_Research"/"Replay_Optimisation").glob("*.zip")
    with ZipFile(packed) as z:
        raw=z.read("Ritangle_replay_experiments/two_row_witnesses.csv").decode()
    seen=set()
    tables={}
    for stage,file in [(6,"logs/counts.txt"),(7,"counts.txt")]:
        tables[stage]=[list(map(int,line.split())) for line in
                       archive(stage,file).decode().splitlines() if line.strip()]
    visits=defaultdict(int)
    for witness in DictReader(StringIO(raw)):
        stage,i=int(witness['stage']),int(witness['line'])
        assert (stage,i) not in seen and 1<=i<=len(tables[stage])
        seen.add((stage,i))
        line=tables[stage][i-1]
        assert line==list(map(int,witness['source_row'].split()))
        L,B,s,S,r,z=line[:6]
        assert 75<=L<B and 707<=s<S<=r<z
        rows(L,F(s,1000),F(witness['Q']),F(witness['tau']),
             int(witness['k']),int(witness['m']),tuple(F(x,1000) for x in (S,r,z)))
        visits[stage]+=line[12 if stage==6 else 13]
    assert len(seen)==2352 and visits=={6:29438078,7:787056}
    print("2,352 distinct archived two-row witnesses pass, covering 30,225,134 recorded visits.")


def final_rows():
    folder, = CHAIN.glob("10_*")
    folder /= "Certificate_Data"
    def records(name):
        data=archive(10,name)
        assert data==(folder/name).read_bytes()
        return data.decode().splitlines()
    assert archive(9,"remaining.csv")==archive(10,"before.csv")
    boxes=[tuple(map(int,line.split(','))) for line in records('before.csv')[1:]]
    assert len(boxes)==109
    # The geometric validity of the caps, factors and local rows is an input.
    factors={}
    source={}
    for line in records("comparisons.csv")[1:]:
        i,j,f,num,den=map(int,line.split(','))
        assert (i,j) not in source and factors.setdefault(j,f)==f
        source[i,j]=F(num,den)
    assert len(factors)==177 and len(source)==9106
    tests=[]
    leftovers=set(source)
    rows=records("rows.txt")
    for i,line in enumerate(rows,1):
        L,B,s,S,x,y,rho,n,f,bet,lam,k,*_=map(int,line.split())
        C,b,t=coupled[k]
        assert (b,t)==(bet,lam) and B==L+5 and 1000*L>=k*y
        assert (s-8)*1000>=120*y and 1000*B<=78*x
        active=sorted({j for a,d,l,u,i0,t0 in boxes if a==L and d==B and l<S and s<u
                       for j in range(max(x,i0),min(t0,y))})
        assert active
        q=F('.9069')*(B/(B+F(s-8,1000)))**2
        c=F(C,10000)
        best=None
        for j in active:
            leftovers.remove((i,j))
            ff=factors[j]
            assert f<=ff<=101800
            v=F(j,1000)
            product=j*j*ff
            if best is not None and best<=product:
                continue
            best=product
            mu=F(n-4)/(F('3.464101')*v*v*F(ff,100000))
            t=F(rho,1000)/PIlo-2*c*mu*v
            assert t<=0 and mu>0 and 1-(1+2*c*v/L)*q>0
            p=1-mu+t/B-4/PIhi/B**2
            slack=1-F(4)/F("322.23")-mu-max(F(0),q*p)
            assert slack==source[i,j] and slack>0
            tests.append((slack,i,j))
    assert not leftovers and len(rows)==295 and len(tests)==296
    assert [(i,j) for _,i,j in tests if i==269]==[(269,4506),(269,4527)]
    worst,i,j=min(tests)
    assert (i,j)==(294,5124) and worst>F("0.000000838949")
    print(f"Final comparisons: 296 retained out of 9,106. Minimum retained slack {float(worst):.12g} at row {i}, j={j}.")
    print("All checks passed. Archived geometric outcomes are inputs to the reductions.")


if __name__=="__main__":
    ordinary_endpoints()
    mixed_faces()
    gap_and_rows()
    final_rows()

