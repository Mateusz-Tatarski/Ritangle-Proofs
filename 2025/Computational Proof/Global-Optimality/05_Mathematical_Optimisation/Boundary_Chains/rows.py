"""Scalar inequalities for two adjacent rows, and the four chord indices."""

from decimal import Decimal as D
from decimal import getcontext
from itertools import combinations_with_replacement
from math import floor

getcontext().prec = 48
eps = D("1e-14")
half = D(".5")
a0 = D("3.535")


def sqrt(q):
    return D(q).sqrt()


w2 = sqrt(2)


def reach(a, x):
    h = min(x, a)
    return sqrt(h * (2 * a - h))


def switch(L, a, b, x, y, w):
    H = max(x, y)
    return (
        H < D("1.38")
        and H < 2 * min(a, b) / (1 + min(a, b) / L) - eps
        and 2 * H + H * H / L < 4 * a * b / (a + b) - eps
        and 2 * sqrt(a * b / ((1 + a / L) * (1 + b / L)))
        > w + reach(a, x) / sqrt(1 + a / L) + reach(b, y) / sqrt(1 + b / L) + eps
    )


def singles(L, b, H):
    return sqrt(4 * b * b - H * H) / (1 + (b + H) / L)


def upper(L, b, S, w, h, n):
    # n centred sites, and eight or more for the middle-disc obstruction
    def high(j):
        return h + (j * w) ** 2 / (8 * L)

    N = max(n, 8)
    X = high(1)
    H = high(n)
    return (
        X > 0
        and high(N) < b - D(".002")
        and ((N - 1) * w) ** 2 / 4 + X * X > 28 * X + eps
        and switch(L, a0, b, high(N), high(N - 2), w)
        and high(n - 1) < S - sqrt(S * S - w * w / 4) - eps
        and (n - 1) * (singles(L, b, H) - w) > 2 * reach(b, H) + eps
    )


def propagate(L, b, w, h, depth):
    # If the first site has a middle owner, its radius is at least a.
    a = a0
    for i in range(1, len(h)):
        v = h[i]
        if not switch(L, a, b, h[i - 1], v, w):
            return False
        span = i * w * (1 - depth / L) / (1 + v / L) ** 2
        x = (v + h[0]) / 2
        if x < min(b, i * w / 2) - eps:
            a = max(a, ((i * w) ** 2 / 4 + x * x) / (2 * x) - eps)
        a = max(a, (span / (sqrt(2 * h[0]) + sqrt(2 * v))) ** 2 - eps)
        if a > 14:
            return True
    return False


def chord(L, b, S, w, h):
    # Test a prefix in which no small disc can cover two sites.
    if not h:
        return False
    ss = 0
    for i in range(1, len(h)):
        x, y = h[i - 1], h[i]
        if y >= b - D(".002") or (x + y) / 2 >= S - sqrt(S * S - w * w / 4) - eps:
            break
        if not switch(L, a0, b, y, x, w):
            m = min((2 * b + x) * (2 * a0 - x), (2 * b - y) * (2 * a0 + y))
            mix = sqrt(m / ((1 + (b + x) / L) * (1 + (a0 + y) / L)))
            if ss + mix <= i * w + reach(b, h[0]) + reach(a0, y) + eps:
                break
        ss += singles(L, b, y)
        if (i == 1 and switch(L, b, b, x, y, w)) or ss > i * w + reach(b, h[0]) + reach(
            b, y
        ) + eps:
            return propagate(L, b, w, h, D(6))
    return False


def horizontal(b, S):
    for L, U in [(D(345), D(355)), (D(355), D(460))]:
        j = 4 if b < D(".78") else 3
        Y = sqrt(S * S - D(".25"))
        u = 1 - S + Y + D((j - 1) ** 2) / (8 * L) + eps * 3
        assert upper(L, b, S, D(1), 1 - u, j)

        def heights(t, d, L=L):
            p = sqrt(t * (2 * L - t))
            return [sqrt((p + d + i) ** 2 + (L - t) ** 2) - L + eps for i in range(10)]

        h = heights(u, D(1))
        assert propagate(L, b, D(1), h, u)
        assert all(switch(L, a0, b, h[i], h[i - 1], D(1)) for i in [1, 2])
        assert (h[0] + h[1]) / 2 < S - Y - eps and h[2] < D(".24")
        for t, d, g, H in [
            (D(".77"), D(1), D(0), D(0)),
            (u, D(".96"), D(0), D(0)),
            (u, D(1), D(".77"), D(".064") if U == 355 else D(0)),
        ]:
            a, c, e = heights(t, d)[:3]
            if H:
                assert (
                    sqrt((sqrt(g * (2 * U - g)) + D(".96")) ** 2 + (U - g) ** 2)
                    > U + H + eps
                )
            f = lambda x, U=U: (
                reach(b, x) * D("1.000001") / sqrt((1 + b / U) * (1 + x / U))
            )
            D0 = lambda z, L=L: sqrt(
                (4 * b * b - z * z) / ((1 + b / L) * (1 + (b + z) / L))
            )
            off = max(0, D0(c) - 1 - f(a) - eps)
            z = c - off * off / (D("2.00001") * b) + eps
            assert (
                0 < z < D(".24")
                and 2 * D0(z) > 2 * (1 - g / U) / (1 + H / U) ** 2 + f(a) + f(e) + eps
            ), (L, b, d)
        if j == 4:
            assert 5 * sqrt(2 * u * L) + 6 < 2 * L * (S - Y) - eps, (L, S)
    # For j=3 the three sites force the second pair. Read off t and d below.


def bounds(L, b, S):
    Y = sqrt(S * S - D(".25"))
    u = 1 - S + Y + half / L + eps * 4
    v = (2 * L * (S - Y) - 6) ** 2 / (50 * L) - eps
    if v > u:
        return
    assert v > half and u - v < D(".4")
    p = sqrt(u * (2 * L - u))
    width = D("2.5") + p - sqrt(p * p + 2 * L * (S - Y) + D(".25") + 2 * v * Y) + eps
    if width < 0:
        return

    def h(i):
        return i * sqrt(2 * u / L) + i * i / (2 * L)

    if b > D(".82"):
        # Any one successful switch inequality bounds the first-site offset.
        lo, hi = 0, 1024
        while hi - lo > 1:
            m = (lo + hi) // 2
            d = D(m) / 1024
            if switch(L, b, b, h(d), h(d + 1), D(1)):
                lo = m
            else:
                hi = m
        width = min(width, 1 - D(lo) / 1024)
    assert width < D(".4")
    return Y, u, v, width


def indices(n, b, S):
    """Bounds from (6) for the ordered indices k, p, q, l on opposite rows."""
    vals = bounds(max(n + half, D(345)), b, S)
    if not vals:
        return
    Y, u, v, width = vals
    M = min(u - v, width) / 2 + eps
    opts = []
    for i in range(17, 33):
        k = D(i) + n % 1
        lo = max(k * k / (2 * n), v) - eps
        hi = min((k + width) ** 2 / (2 * n), u + u * u / (2 * n)) + eps
        if lo <= hi:
            opts.append((k, lo, hi))
    for (k, A, B), (l, C, E) in combinations_with_replacement(opts, 2):
        if C - B > 2 * M + eps:
            continue
        for (p, G, H), (q, I, J) in combinations_with_replacement(opts, 2):
            if p < k or q > l:
                continue
            z0 = max(A + C, G + I) / 2 - eps
            z1 = min(B + E, H + J) / 2 + eps
            if z0 > z1:
                continue
            x, X, y, T = D(0), M, D(0), M
            for _ in range(5):
                L = sqrt(n * n + 2 * n * z0 + x * x + y * y) - eps
                U = sqrt(n * n + 2 * n * z1 + X * X + T * T) + eps
                if U < 345 or L > 460:
                    break

                def ends(j, d, h, L=L):
                    w = j + D("2.5")
                    return (
                        j * (j + 2 * d) / (2 * n) - eps,
                        min(
                            (j + width) * (j + width - 2 * d) / (2 * n),
                            (w * w - 2 * w * d + 2 * Y * (n + h) - 2 * S * L - D(".25"))
                            / (2 * n),
                        )
                        + eps,
                    )

                a, c = ends(k, x, T)
                d, e = ends(l, x, -y)
                f, g = ends(p, y, X)
                i, j = ends(q, y, -x)
                z0 = max(z0, (a + d) / 2 - eps, (f + i) / 2 - eps)
                z1 = min(z1, (c + e) / 2 + eps, (g + j) / 2 + eps)
                x = max(x, max((i - g) / 2, z0 - g, i - z1) - eps)
                X = min(X, min((j - f) / 2, z1 - f, j - z0) + eps)
                y = max(y, x, max((d - c) / 2, z0 - c, d - z1) - eps)
                T = min(T, min((e - a) / 2, z1 - a, e - z0, u - L + n) + eps)
                X = min(X, T)
                if x > X or y > T or z0 > z1:
                    break
            else:
                yield L, U, n, k, p, q, l, x, X, y, T


def screen(t, b, S):
    """Apply Section 8. Return 0 when a local inequality is needed."""
    L, U, n, k, p, q, l, x, X, y, T = t
    for w, u, v, a, c in [
        (D(1), x, X, y, T),
        (D(1), y, T, x, X),
        (w2, x + y, X + T, D(0), T - x),
        (w2, max(0, y - X), T - x, x + y, X + T),
    ]:
        for u0, v0 in [(u, v), (-v, -u)]:
            levels = (
                [n - i for i in range(1, 5)] if w == 1 else [D(floor(w * L + u0 - eps))]
            )
            for m in levels:
                low = (m - v0) / w - eps
                high = (m - u0) / w + eps
                if w != 1 and (m + 1 - v0) / w > U + eps:
                    h = (m + 1 - u0) / w - L + eps
                    if h < D(".45") and any(
                        upper(L, b, S, w, h, i) for i in [8, 9, 10, 7, 6]
                    ):
                        return 2
                if high > L:
                    continue
                assert U - low < 6
                off = n % 1 if w == 1 else (m / 2 + n) % 1
                z = sqrt((U - low) * (U + low)) / w
                for r, R in [(a, c), (-c, -a)]:
                    j = floor(z + R / (w * w) - off + eps) + 1 + off
                    u1 = (j - r / (w * w)) * w
                    h = [
                        sqrt(high * high + (u1 + i * w) ** 2) - L + eps
                        for i in range(10)
                    ]
                    if chord(L, b, S, w, h):
                        return 1 if w == 1 else 3
    return 0
