"""Stage 06. Called in a fresh extraction by verify_global.py --only 06."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

import verify
import chords
import scan
from face_bound import check as verify_faces
from pricing import CAP, G, RT, P, Q, D, fillers, point, root, ceilroot

ROOT = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError('Assertions required')

SMALL = {4:707, 5:1000, 6:1118, 7:1250, 9:1408}


def preliminary(t, wide):
    verify.verify_area(t, wide)
    assert t[5] >= 128**2*F('1.118')**2
    assert 8*F('9.375') == 75
    for k, m in zip(SMALL, (1023,1019,1017,1015,1012)):
        b = F(SMALL[k],1000)
        assert (75+G[k])**2 < (75+b)**2-(b+F('.708'))**2
        lam = F(m,1000)
        assert lam >= F('1.0023') and F(k,322)+lam*verify.fl(F(1,8)) < 1
        assert all((n-k)*4096 <= lam*P*max(600**2,z)
                   for n,z in enumerate(wide,1) if z <= (75*64)**2)

    # Two uses of the archived two-size estimate before the chord lemma.
    for k,z,L,B,mu in [(4,25,460,900,F('.9151')), (5,20,235,460,F('.91562'))]:
        assert all((n-k)*4096 <= mu*RT*max((64*z)**2,d)
                   for n,d in enumerate(wide,1) if d <= (75*64)**2)
        assert F('1.0023')*D < mu
        a = min((F('.22')*z*mu-F('.172'))/B, F('.16')*mu/12-F('.172')/L)
        assert 0 < a < 1-mu
        assert F(k,322)+mu+(1-mu-a)*D*(B/(B+G[k]))**2 < 1

    # A single translated-disc cap, independent of any ownership information.
    limits = scan.scan()
    assert set(limits) == set(range(200,350,5)) and max(limits.values()) <= 372
    assert F('.372') < F('.119')*P
    print('PASS one-disc bounds, ratio and preliminary middle-radius exclusions')


def short_runs(t):
    assert t[32] >= F('9.5')*256**2
    a = F('2.915')
    assert a*a < F('8.5') and F('9.5') < F('3.1')**2
    d = 2*a/(1+a/150)
    f = lambda x: ceilroot(x*(2*a-x))
    assert d-2*f(F(1)) > F('1.001')
    assert d-f(F(1))-f(F('.73')) > F('1.415')
    assert 24/(1+F(1,150))**2 > 4*(2*F('3.1')-1)
    for k,B in {**CAP, 6:235}.items():
        def budget(R):
            return (Q*R*R+F('.54')*R-32-(1-32/F('322.23'))*RT*(R+G[k])**2)
        assert Q > (1-32/F('322.23'))*RT
        assert max(budget(75),budget(min(B,150))) < 0
        if B > 150:
            for R in (150,B):
                assert budget(R) < (32-k)*4*(F('.55')*R-8)/(7 if k == 4 else 9)
    print('PASS eight-arc count below r^2 = 9.5')


def interiors():
    # Only middle centres occur in this calculation. Reuse the established
    # antisymmetric coefficients and check all charges on the new rows.
    source = (ROOT/'base'/'rows.txt').read_text().splitlines()
    table = {int(line.split()[0]): list(map(int,line.split())) for line in source}
    lines = (ROOT/'interior.txt').read_text().splitlines()
    rows = [tuple(map(int,line.split())) for line in lines if line.strip()]
    args = []
    for k,n,l,h,rate,m,key in rows:
        assert k in (4,5,6) and k < n and 4096*F('9.5') <= l < h <= 65*4096
        assert m in (128,256,512) and 2100 <= rate <= 3000
        assert ceilroot(F(h,4096))+ceilroot(F(2))/m < F('1.02')*root(F(l,4096))
        T, bins, coeff = 0, 1, []
        if key:
            _,_,_,T,bins,_,*coeff = table[key]
            assert 1 <= T <= 8 and 1 <= bins <= 10 and len(coeff) == T*(T+1)*bins//2
            for index,(a,b) in enumerate(combinations(range(T+1),2)):
                assert all(abs(x) <= min(2000,500*(a+b))
                           for x in coeff[index*bins:(index+1)*bins])
        args.append((n, k, rate, l, h, m, T, bins, 0, *coeff))
    verify_faces(6, args)
    return rows


def coverage(rows,t,wide):
    # The preliminary k=6 pass permits the stronger chord lemma at L=190.
    cases = [(6,235,F('9.5'),F('12.5')), (4,460,F('9.5'),F('12.5')),
             (4,110,F('12.5'),F(100))]
    cases += [(k,CAP[k],F('9.5'),F(100)) for k in (5,6,7,9)]
    for k,B,low,high in cases:
        proved = []
        for p,n,l,h,rate,m,key in rows:
            if p > k or h <= 4096*low or l >= 4096*high:
                continue
            q, end = F(l,4096), F(h,4096)
            mu = F(rate,3000)*F(n-k,n-p)
            if point(k,n,q,mu,True,B,end) < 0:
                proved.append((q,end))
        # Each maximal count occupies a half-open interval. Extend through
        # verified closed intervals, then use an ordinary cap on any suffix.
        assert t[0] == 0 and t == sorted(t)
        for n,d in enumerate(t,1):
            q = max(low,F(d,65536))
            h = min(high,F(t[n],65536) if n < len(t) else high)
            if q >= h:
                continue
            for left,right in sorted(proved):
                if left <= q:
                    q = max(q,right)
            if q < h:
                assert point(k,n,q,(n-k)/q/RT,False,B) < 0, (k,B,n,q,h)
        if high == 100:
            for v in range(10,(B+7)//8):
                end = min(F(B*B,64),F((v+1)**2))
                mu = max(F(n-k)/max(F(v*v),F(d,4096))/RT
                         for n,d in enumerate(wide,1) if d <= 4096*end)
                assert point(k,0,F(v*v),mu,False,B,end) < 0, (k,B,v)
        print('PASS density comparisons for k =',k,'up to R =',B)


if __name__ == '__main__':
    t = verify.thresholds(256,10)
    wide = verify.thresholds(64,76)
    preliminary(verify.thresholds(128,14),wide)
    chords.check()
    short_runs(t)
    fillers()
    coverage(interiors(),t,wide)
    print('PASS analytic reduction: 110 < R < 460, s < 1, 25/2 <= r^2 < 196')

