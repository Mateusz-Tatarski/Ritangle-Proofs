"""Fixed witnesses for the straight-row lemma. All lengths here are unscaled."""
from fractions import Fraction as F
from pricing import root, ceilroot, down

# L, lower and upper 1000s, 1000*tau, upper run length, owner bound,
# lower obstruction (1 = lens, 2 = triple, >=3 = singletons), squared pitch.
CHOICES = [
    (460, 707, 865, 850, 4, 25, 3, 1),
    (460, 865, 890, 510, 6, 25, 5, 2),
    (460, 890, 1000, 495, 6, 25, 4, 2),
    (460, 1000, 1250, 900, 8, 31, 1, 1),
    (460, 1250, 1700, 900, 8, 12, 2, 1),
    (235, 1000, 1020, 878, 4, 20, 1, 1),
    (235, 1020, 1025, 868, 4, 20, 1, 1),
    (235, 1025, 1030, 861, 6, 20, 1, 1),
    (235, 1030, 1035, 852, 6, 20, 1, 1),
    (235, 1035, 1040, 842, 8, 20, 1, 1),
    (235, 1040, 1045, 833, 8, 20, 1, 1),
    (235, 1045, 1050, 820, 10, 20, 1, 1),
    (235, 1050, 1060, 804, 10, 20, 1, 1),
    (235, 1060, 1080, 768, 12, 20, 1, 1),
    (235, 1080, 1118, 690, 14, 20, 1, 1),
    (235, 1118, 1178, 600, 12, 19, 1, 1),
    (235, 1178, 1250, 600, 10, 15, 2, 1),
    (190, 1118, 1130, 545, 14, 19, 1, 1),
    (190, 1130, 1158, 516, 12, 18, 1, 1),
    (190, 1158, 1200, 520, 10, 17, 2, 1),
    (190, 1200, 1250, 570, 10, 15, 2, 1),
    (135, 1250, 1260, 541, 8, 13, 2, 1),
    (135, 1260, 1270, 555, 8, 13, 2, 1),
    (135, 1270, 1280, 570, 8, 13, 2, 1),
    (135, 1280, 1408, 605, 6, 12, 2, 1),
    (95, 1408, 1480, 640, 6, 10, 2, 1),
    (95, 1480, 1578, 670, 4, 9, 2, 1),
    (75, 1578, 1700, 640, 4, F("7.3"), 2, 1),
]


def row(L, lo, hi, tau, n, cap, m, pitch2):
    b, S, t = (F(i, 1000) for i in (lo, hi, tau))
    w, W = root(F(pitch2)), ceilroot(F(pitch2))
    r0 = F('3.535') if L == 190 else F('2.915')
    assert 0 < t < 1/W and n >= 4 and n % 2 == 0 and pitch2 in (1, 2)
    if not ((L == 460 and hi <= 1000 and cap >= 25) or
            (L == 235 and hi <= 1118 and cap >= 20)):
        u, v, z = F(1, L), F(1, cap), 1/b
        assert u+v+z+2*ceilroot(u*v+v*z+u*z) < 1/F('.708')

    def f(a, h):
        x = min(a, h)
        return ceilroot(x*(2*a-x))

    def switch(a, x, y):
        H = max(x, y)
        assert H < 2*b/(1+b/L) and H < min(2*b, F('1.38')) and 2*H+H*H/L <= 4*a*b/(a+b)
        return (2*root(a*b/((1+a/L)*(1+b/L)))
                - f(a,x)/root(1+a/L) - f(b,y)/root(1+b/L) > W)

    def M(j, x):
        if x >= min(b, (j-1)*w/2):
            return F(0)
        return (F((j-1)**2*pitch2, 4)+x*x)/(2*x)

    def D(x):
        return root(4*b*b-x*x)/(1+(b+x)/L)

    def high(j):
        return 1/w-t+F(j*j*pitch2, 8*L)

    def e(j):
        return j*ceilroot(2*t*pitch2/L)+F(j*j*pitch2, 2*L)

    # Upper row. Heights at the two ends of any step are bounded by
    # high(n) and high(n-2), in either order.
    H, z = high(n), high(n-2)
    N = max(n, 8)
    assert 2*high(N)+high(N)**2/L < 2*b
    if not (M(n, high(1)) > cap and switch(b, H, z)):
        assert M(N, high(1)) > cap and switch(r0, high(N), high(N-2)), 'upper middle'
        if not (switch(b, H, z) and M(n, high(1)) > S):
            if M(2, high(n-1)) > S:
                assert (n-1)*(D(H)-W) > 2*f(b,H), 'singletons'
            else:
                assert pitch2 == 1 and M(3,z) > S, 'triple'
                assert n//2*D(H) > n-1+2*f(b,H), 'extra run'
                X = high(n-1)-S+ceilroot(S*S-F(1,4))
                assert X < 0 or (n//2-1)*D(X) > n-3+2*f(S,z), 'pairs'

    # Chord row. An initial middle run propagates until it exceeds cap.
    initial = m+1 if m <= 2 else m
    a = r0
    for j in range(2, 21):
        x, y = e(j-1), e(j)
        assert switch(a, x, y), ('propagation', j)
        if j <= initial and not switch(r0, y, x):
            # If the first middle occurs here, all preceding discs are
            # distinct singletons. Add the projected centre gaps.
            assert m >= 3 and j >= 3 and 2*y+y*y/L < 2*b
            dist = min((2*b+x)*(2*r0-x), (2*b-y)*(2*r0+y))
            mix = root(dist/((1+(b+x)/L)*(1+(r0+y)/L)))
            assert (j-2)*D(x)+mix > (j-1)*W+f(b,e(1))+f(r0,y), ('span', j)
        d = (j-1)*w*(1-t/L)/(1+y/L)**2
        a = down(max(a, M(j, e(F(j+1,2))),
                     (d/(ceilroot(2*e(1))+ceilroot(2*y)))**2))
        if a > cap and j >= initial:
            break
    assert a > cap
    if m == 1:
        assert pitch2 == 1 and switch(b,e(1),e(2))
        Y = ceilroot(S*S-F(1,4))
        p = ceilroot(2*t*L)
        assert (p+F(3,2))*Y < (L-t)/2
        assert 3*p+2 < 2*L*S-2*(L-t)*Y, 'lens'
    elif m == 2:
        assert switch(b,e(2),e(3)) and M(3,e(2)) > S
    else:
        assert M(2,e(m-F(1,2))) > S and 2*e(m)+e(m)**2/L < 2*b
        assert (m-1)*(D(e(m))-W) > f(b,e(1))+f(b,e(m))


def check():
    for L, start, end in [(460,707,1700), (235,1000,1250), (190,1118,1250),
                          (135,1250,1408), (95,1408,1578), (75,1578,1700)]:
        for args in CHOICES:
            if args[0] != L:
                continue
            assert args[1] == start < args[2]
            try:
                row(*args)
            except AssertionError as exc:
                raise AssertionError((args, exc.args)) from exc
            start = args[2]
        assert start == end
    print('PASS straight rows and clearance inputs', len(CHOICES), 'choices')


if __name__ == '__main__':
    check()



