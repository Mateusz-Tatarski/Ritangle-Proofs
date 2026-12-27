// A uniform analytical bound for middle-disc faces, stages 02a and 05-08.
// See Interior_Faces.tex. All comparisons use integers. The sqrt seed is
// corrected in both directions. Ties in the grant squares are included.
// The grant masks, repair tests and transfer bounds adapt the stage 05 and
// stage 08 checkers. There is no trigonometric table or per-angle search.
// Each row starts with mode, family, lower/upper q*4096, mesh, k, rate,
// transfer cutoff, bin count and beta*3000. Mode 1 projects onto an edge.
// Mode 2 also bounds the incidence of lattice sites in a three-cell box.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <vector>
using I = std::int64_t;
using Wide = __int128_t;
constexpr int span = 24;
using Rows = std::array<unsigned, span>;
struct Phase {
    Rows common{};
    int max_count = 0;
};
struct Cell {
    int x, y, side;
};
struct Range {
    I l, h;
};
I square(I x) { return x * x; }
Range distance(int v, int w, int z, int s) {
    int l = w - v - s, h = w + z - v;
    return {l <= 0 && h >= 0 ? 0 : std::min(square(l), square(h)), std::max(square(l), square(h))};
}
Range side(Cell a, Cell b) {
    Range x = distance(a.x, b.x, b.side, a.side), y = distance(a.y, b.y, b.side, a.side);
    return {x.l + y.l, x.h + y.h};
}
int mesh;
constexpr int diameter = 177;
I g, pay, transfer, rebate;
int stage;
int k, rate;
I rad;
constexpr I unit = 18000;
I low, high, branches, rroot;
std::vector<std::vector<Phase>> phases;
int mod(int x) { return (x % mesh + mesh) % mesh; }
const Phase &phase(Cell c) {
    int n = mesh / c.side;
    return phases[std::countr_zero(unsigned(c.side))][(mod(c.x) / c.side) * n + mod(c.y) / c.side];
}
void prepare() {
    phases.clear();
    phases.emplace_back(mesh * mesh);
    for (int x = 0; x < mesh; ++x)
        for (int y = 0; y < mesh; ++y) {
            Phase &p = phases[0][x * mesh + y];
            for (int j = -11; j <= 12; ++j)
                for (int i = -11; i <= 12; ++i) {
                    I dx = std::max({0, x - i * mesh, i * mesh - x - 1}),
                      dy = std::max({0, y - j * mesh, j * mesh - y - 1});
                    if (dx * dx + dy * dy <= high) {
                        p.common[j + 11] |= 1u << (i + 11);
                        ++p.max_count;
                    }
                }
        }
    for (int s = 2; s <= mesh; s *= 2) {
        int n = mesh / s;
        phases.emplace_back(n * n);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                auto &p = phases.back()[i * n + j];
                p.common.fill((1u << span) - 1);
                for (int dx : {0, s / 2})
                    for (int dy : {0, s / 2}) {
                        auto &v = phase({i * s + dx, j * s + dy, s / 2});
                        p.max_count = std::max(p.max_count, v.max_count);
                        for (int y = 0; y < span; ++y)
                            p.common[y] &= v.common[y];
                    }
            }
    }
}
int overlap(Cell a, Cell b) {
    int dx = ((b.x - mod(b.x)) - (a.x - mod(a.x))) / mesh;
    int dy = ((b.y - mod(b.y)) - (a.y - mod(a.y))) / mesh;
    if (std::abs(dx) >= span || std::abs(dy) >= span)
        return 0;
    const Rows &A = phase(a).common;
    const Rows &B = phase(b).common;
    int n = 0;
    for (int j = std::max(0, dy); j < std::min(span, span + dy); ++j) {
        unsigned shifted = dx >= 0 ? B[j - dy] << dx : B[j - dy] >> (-dx);
        n += std::popcount(A[j] & shifted);
    }
    return n;
}
I min_heron(const std::array<Range, 3> &d) {
    I m = INT64_MAX;
    for (auto a : {d[0].l, d[0].h})
        for (auto b : {d[1].l, d[1].h})
            for (auto c : {d[2].l, d[2].h})
                m = std::min(m, 4 * a * b - square(a + b - c));
    return m;
}
bool score_ok(I score, I area16) {
    if (score <= 0)
        return true;
    Wide left = Wide(2) * score * mesh * mesh;
    Wide right = Wide(unit) * pay - 324;
    return left * left <= right * right * area16;
}
I mincross(Cell a, Cell b, int x, int y) {
    I ans = INT64_MAX;
    for (I X : {a.x, a.x + a.side})
        for (I Y : {a.y, a.y + a.side})
            for (I V : {b.x, b.x + b.side})
                for (I W : {b.y, b.y + b.side})
                    ans = std::min(ans, (V - X) * (y - Y) - (W - Y) * (x - X));
    return ans;
}

// Return -1 for an impossible face, otherwise a lower bound on wasted capacity.
// A forced site is strictly inside and outside every possible vertex grant.
// Count a possible site unless a vertex surely grants it or an edge excludes it.
// Both tests are conservative for all finest descendants of these three cells.
int unused(std::array<Cell, 3> c, bool empty) {
    I cr = INT64_MAX, rev = INT64_MAX;
    for (int x : {c[2].x, c[2].x + c[2].side})
        for (int y : {c[2].y, c[2].y + c[2].side}) {
            cr = std::min(cr, mincross(c[0], c[1], x, y));
            rev = std::min(rev, mincross(c[1], c[0], x, y));
        }
    if (cr <= 0) {
        if (rev <= 0)
            return 0;
        std::swap(c[0], c[1]);
    }
    int left = 20000, right = -20000, bottom = 20000, top = -20000;
    for (auto z : c) {
        left = std::min(left, z.x);
        right = std::max(right, z.x + z.side);
        bottom = std::min(bottom, z.y);
        top = std::max(top, z.y + z.side);
    }
    int loX = 20000, loY = 20000, hiX = -20000, hiY = -20000, must = 0, may = 0;
    for (int x = (left / mesh - 1) * mesh; x <= right; x += mesh)
        for (int y = (bottom / mesh - 1) * mesh; y <= top; y += mesh) {
            bool outside = true, inside = false;
            for (auto z : c) {
                I dx = std::max({0, z.x - x, x - z.x - z.side}),
                  dy = std::max({0, z.y - y, y - z.y - z.side});
                if (dx * dx + dy * dy <= high) {
                    outside = false;
                    if (z.side == 1) {
                        inside = true;
                        break;
                    }
                }
                dx = std::max(std::abs(z.x - x), std::abs(z.x + z.side - x));
                dy = std::max(std::abs(z.y - y), std::abs(z.y + z.side - y));
                if (dx * dx + dy * dy <= low) {
                    inside = true;
                    break;
                }
            }
            if (inside)
                continue;
            bool sure = true, possible = true;
            for (int j = 0; j < 3; j++) {
                Cell a = c[j], b = c[(j + 1) % 3];
                if (mincross(b, a, x, y) >= 0) {
                    possible = false;
                    break;
                }
                if (mincross(a, b, x, y) <= 0)
                    sure = false;
            }
            if (!possible)
                continue;
            ++may;
            if (sure && outside) {
                if (empty)
                    return -1;
                for (int j = 0; j < 3; j++) {
                    // Sum squared separations after internally shrinking the owner.
                    Cell a = c[j], b = c[(j + 1) % 3];
                    auto far = [](I v, I w) { return std::max(square(v), square(v + w)); };
                    I A = far(a.x - x, a.side) + far(a.y - y, a.side);
                    I B = far(b.x - x, b.side) + far(b.y - y, b.side);
                    I C = far(a.x + b.x - 2 * x, a.side + b.side) +
                          far(a.y + b.y - 2 * y, a.side + b.side);
                    const I rr = rroot;
                    I loss = 2 * low + 4 * rr * rad - A - B;
                    if (loss > 0 && loss * loss > 4 * rad * rad * C)
                        return -1;
                }
                loX = std::min(loX, x);
                loY = std::min(loY, y);
                hiX = std::max(hiX, x);
                hiY = std::max(hiY, y);
                ++must;
            }
        }
    if (!must)
        return 0;
    int need = (must + 3) / 4;
    if (hiX - loX >= 2 * mesh || hiY - loY >= 2 * mesh)
        need = std::max(need, 2);
    if (need == 1 && must == 4 && hiX - loX == mesh && hiY - loY == mesh) {
        // Coordinates from the square centre. Test every nonempty subset
        // of the vertex constraints, optionally increasing one weight.
        // The necessary affine inequality need only be tested at both endpoints.
        I sq[3], dx[3], dy[3], e[3];
        for (int i = 0; i < 3; i++) {
            dx[i] = loX + mesh / 2 - c[i].x;
            dy[i] = loY + mesh / 2 - c[i].y;
            e[i] = c[i].side;
            sq[i] = std::max(square(dx[i]), square(dx[i] - e[i])) +
                    std::max(square(dy[i]), square(dy[i] - e[i]));
        }
        for (int mask = 1; mask < 8; ++mask)
            for (int heavy = 0; heavy < 3; ++heavy)
                for (int mult : {1, 3, 5, 8}) {
                    I X = 0, Y = 0, D = 0, E = 0, N = 0;
                    for (int j = 0; j < 3; j++)
                        if (mask >> j & 1) {
                            I w = heavy == j ? mult : 1;
                            X += w * dx[j];
                            Y += w * dy[j];
                            D += w * sq[j];
                            E += w * e[j];
                            N += w;
                        }
                    I M = std::max({std::abs(X), std::abs(X - E), std::abs(Y), std::abs(Y - E)});
                    I W = std::max(2 * M, N * mesh);
                    const I rr = rroot;
                    if (1000 * (D - N * (low + mesh * mesh / 2)) < 2 * 707 * N * rr * mesh &&
                        1000 * (D - N * (low + 2 * rr * mesh + mesh * mesh / 2)) +
                                415 * (W - N * mesh) * mesh <
                            0) {
                        need = 2;
                        break;
                    }
                }
    }
    return std::max(0, 4 * need - may);
}
bool unpairable(const std::array<Cell, 3> &c, int x, int y) {
    // Split the lens for a possible pair of adjacent sites.
    const I U = 1000000;
    const I excess = 250000;
    for (auto [dx, dy] : {std::pair{mesh / 2, 0}, {-mesh / 2, 0}, {0, mesh / 2}, {0, -mesh / 2}}) {
        for (int sg : {-1, 1}) {
            for (int step = 0; step < 50;) {
                // First try all remaining normal offsets. Otherwise check one bin.
                bool last = false;
                for (int L : {500000, (step + 1) * 10000}) {
                    if (L > 500000)
                        return false;
                    bool blocked = false;
                    // Parallel offset bound in millionths, using |x| + x^2 + y^2 <= s^2 - 1/4.
                    I H = excess - step * step * 100;
                    for (auto a : c) {
                        I u = a.x - x - dx, v = a.y - y - dy;
                        if (dy)
                            std::swap(u, v);
                        I X = std::max(std::abs(u), std::abs(u + a.side)),
                          Y = std::max(std::abs(v), std::abs(v + a.side));
                        I V = sg > 0 ? -v : v + a.side;
                        I z = (X * X + Y * Y - low - square(mesh / 2)) * U +
                              2 * mesh *
                                  (V * (V >= 0 ? L : step * 10000) +
                                   std::max(I(0), X - mesh / 2) * H);
                        // 2s >= sqrt(1+4y^2) >= 1+1.65y^2.
                        I scale = U + 165 * step * step;
                        if (z < 0 || Wide(z) * z < Wide(low) * square(scale * mesh)) {
                            blocked = true;
                            break;
                        }
                    }
                    if (blocked) {
                        if (L == 500000)
                            last = true;
                        break;
                    }
                    // At step 49 the two upper endpoints coincide.
                    // Failure to exclude [0.49,0.50] must reject the deduction.
                    if (L != 500000 || step == 49)
                        return false;
                }
                if (last)
                    break;
                step++;
            }
        }
    }
    return true;
}
using Pt = std::pair<int, int>;
// Can two repairs cover these two specified pairs simultaneously?
bool two(std::array<Cell, 3> c, Pt p, Pt q, Pt r, Pt s) {
    auto adj = [&](Pt u, Pt v) {
        return std::abs(u.first - v.first) + std::abs(u.second - v.second) == mesh;
    };
    if (!adj(p, q) || !adj(r, s))
        return false;
    auto box = [&](Pt i, Pt j) {
        return Cell{(i.first + j.first - mesh) / 2, (i.second + j.second - mesh) / 2, mesh};
    };
    auto minrad = [&](Cell a, Pt i, Pt j) {
        return std::max({square(mesh / 2), side(a, {i.first, i.second, 0}).l,
                         side(a, {j.first, j.second, 0}).l});
    };
    auto rec = [&](auto &&self, Cell a, Cell b) -> bool {
        I h = std::max(minrad(a, p, q), minrad(b, r, s));
        if (h > square(mesh) / 2 || side(a, b).h < 4 * h)
            return false;
        for (auto v : c)
            for (auto u : {a, b}) {
                I z = side(u, v).h - low - h;
                if (z < 0 || Wide(z) * z < Wide(4) * low * h)
                    return false;
            }
        auto &larger = a.side >= b.side ? a : b;
        if (larger.side <= 1)
            return true;
        Cell t = larger;
        for (int x : {0, t.side / 2})
            for (int y : {0, t.side / 2}) {
                larger = {t.x + x, t.y + y, t.side / 2};
                if (self(self, a, b))
                    return true;
            }
        return false;
    };
    return rec(rec, box(p, q), box(r, s));
}

bool granted(Cell a, int x, int y) {
    int i = (x - a.x + mod(a.x)) / mesh + 11, j = (y - a.y + mod(a.y)) / mesh + 11;
    return i >= 0 && i < span && j >= 0 && j < span && (phase(a).common[j] >> i & 1u);
}
I holes(std::array<Cell, 3> c, I score, I area16) {
    // The triangle orientation is fixed if its interval determinant is signed.
    I cr = INT64_MAX, rev = INT64_MAX;
    for (int x : {c[2].x, c[2].x + c[2].side})
        for (int y : {c[2].y, c[2].y + c[2].side}) {
            cr = std::min(cr, mincross(c[0], c[1], x, y));
            rev = std::min(rev, mincross(c[1], c[0], x, y));
        }
    if (cr <= 0) {
        if (rev <= 0)
            return 0;
        std::swap(c[0], c[1]);
    }
    int left = 20000, right = -20000, bottom = 20000, top = -20000;
    for (auto z : c) {
        left = std::min(left, z.x);
        right = std::max(right, z.x + z.side);
        bottom = std::min(bottom, z.y);
        top = std::max(top, z.y + z.side);
    }
    std::array<I, 3> guard{};
    for (int i = 0; i < 3; ++i)
        if (side(c[i], c[(i + 1) % 3]).h >= 12 * low)
            guard[i] = (high + 1) / 2;
    I n = 0;
    int cnt = 0;
    std::array<std::pair<int, int>, 64> pos;
    for (int x = (left / mesh - 1) * mesh; x <= right; x += mesh)
        for (int y = (bottom / mesh - 1) * mesh; y <= top; y += mesh) {
            bool outside = true;
            for (auto z : c) {
                I dx = std::max({0, z.x - x, x - z.x - z.side}),
                  dy = std::max({0, z.y - y, y - z.y - z.side});
                if (dx * dx + dy * dy <= high) {
                    outside = false;
                    break;
                }
            }
            if (outside && mincross(c[0], c[1], x, y) > guard[0] &&
                mincross(c[1], c[2], x, y) > guard[1] && mincross(c[2], c[0], x, y) > guard[2]) {
                if (cnt >= 64)
                    return n;
                pos[cnt++] = {x, y};
                n += rebate;
                if (unpairable(c, x, y))
                    n += 2 * unit * 3000;
                if (score_ok(score - n, area16))
                    return n;
            }
        }
    // A good site can only partner another listed miss, or an interior
    // site already granted to a vertex. Each such extra miss pays beta+g=1.
    int good[2] = {}, num[2] = {};
    for (int i = 0; i < cnt; i++) {
        auto [x, y] = pos[i];
        int par = ((x + y) / mesh) & 1;
        num[par]++;
        bool ok = true;
        for (auto [dx, dy] : {std::pair{mesh, 0}, {-mesh, 0}, {0, mesh}, {0, -mesh}}) {
            int u = x + dx, v = y + dy;
            bool old = false;
            for (int j = 0; j < cnt; j++)
                if (pos[j] == std::pair{u, v})
                    old = true;
            if (old)
                continue;
            bool grant = false;
            for (auto a : c)
                if (granted(a, u, v))
                    grant = true;
            if (!grant || mincross(c[0], c[1], u, v) <= 0 || mincross(c[1], c[2], u, v) <= 0 ||
                mincross(c[2], c[0], u, v) <= 0)
                ok = false;
        }
        good[par] += ok;
    }
    int more = std::max(good[0] - num[1], good[1] - num[0]);
    // If perfect matching is infeasible, at least two remain.
    if (cnt == 4 && good[0] + good[1] == 4 && more == 0) {
        bool possible = false;
        for (int i = 1; i <= 3; i++)
            if (two(c, pos[0], pos[i], pos[1 + i % 3], pos[1 + (i + 1) % 3])) {
                possible = true;
                break;
            }
        if (!possible)
            more = 2;
    }
    return std::max(n, cnt * rebate + 2 * unit * 3000 * more);
}
constexpr int base = 3000;
int N, T, B, nvar;
int cost[512];
int ids[9][9][11];
int op(int a, int b, int d) { return d < 0 ? -ids[a][b][-d] : ids[a][b][d]; }
int val(int idx) { return idx < 0 ? -cost[-idx] : cost[idx]; }
int dir(int x, int y) {
    int X = std::abs(x), Y = std::abs(y);
    if (X == Y || !x || !y)
        return 0;
    return (1 + std::min(X, Y) * B / std::max(X, Y)) * ((x < 0) ^ (y < 0) ^ (X < Y) ? -1 : 1);
}
// fees[a][b][mask][d+B] bounds the transfer less the two half-penalties.
// A mask bit indicates a finest box. Direction slot 2B+1 allows any direction.
int fees[9][9][4][22];
void setup() {
    nvar = 0;
    for (int a = 0; a < T; a++)
        for (int b = a + 1; b <= T; b++)
            for (int d = 1; d <= B; d++) {
                ids[a][b][d] = ++nvar;
                ids[b][a][d] = -nvar;
            }
}
void preprocess() {
    transfer = 0;
    for (int i = 1; i <= nvar; i++)
        transfer = std::max(transfer, I(std::abs(cost[i])) * unit);
    for (int a = 0; a <= T; a++)
        for (int b = 0; b <= T; b++)
            for (int mask = 0; mask < 4; mask++) {
                int best = -999999;
                for (int d = -B; d <= B; d++) {
                    int w = -999999;
                    for (int p = a; p <= ((mask & 1) ? a : T); p++)
                        for (int q = b; q <= ((mask & 2) ? b : T); q++)
                            w = std::max(w, val(op(p, q, d)) - int(g * 17 / 180) * (p + q - a - b));
                    fees[a][b][mask][d + B] = w;
                    best = std::max(best, w);
                }
                fees[a][b][mask][2 * B + 1] = best;
            }
}
// Expand the signed determinant in the three box offsets. The change is
// bounded by the three linear terms and three products of box widths.
int orient(const std::array<Cell, 3> &c) {
    int x = c[1].x - c[0].x, y = c[1].y - c[0].y, z = c[2].x - c[0].x, t = c[2].y - c[0].y;
    I v = I(x) * t - I(y) * z;
    I e = c[0].side, f = c[1].side, h = c[2].side;
    I delta = e * (std::abs(x - z) + std::abs(y - t)) + f * (std::abs(z) + std::abs(t)) +
              h * (std::abs(x) + std::abs(y)) + e * f + e * h + f * h;
    return v > delta ? 1 : (v < -delta ? -1 : 0);
}
// Bound direction bins for every finest pair in the given parent boxes.
int flux(Cell a, Cell b, int p, int q, int orientation) {
    auto &f = fees[p][q][(a.side == 1) + 2 * (b.side == 1)];
    if (!orientation)
        return f[2 * B + 1];
    int x = b.x - a.x, y = b.y - a.y;
    if (a.side == 1 && b.side == 1)
        return f[B + orientation * dir(x, y)];
    int xl = x - a.side + 1, xh = x + b.side - 1, yl = y - a.side + 1, yh = y + b.side - 1;
    int u = std::min(std::abs(xl), std::abs(xh)), U = std::max(std::abs(xl), std::abs(xh));
    int v = std::min(std::abs(yl), std::abs(yh)), V = std::max(std::abs(yl), std::abs(yh));
    if (xl <= 0 && xh >= 0)
        u = 0;
    if (yl <= 0 && yh >= 0)
        v = 0;
    if (U < V) {
        std::swap(u, v);
        std::swap(U, V);
        orientation = -orientation;
    }
    if (!u)
        return f[2 * B + 1];
    int lowbin = 1 + B * v / U;
    if (!v || u <= V) {
        int l = !v ? 1 : std::min(lowbin, 1 + B * u / V);
        int h = u <= V ? B : 1 + B * V / u;
        int best = f[B];
        for (int i = l; i <= h; i++)
            best = std::max({best, f[B + i], f[B - i]});
        return best;
    }
    int highbin = 1 + B * V / u;
    if ((x < 0) ^ (y < 0))
        orientation = -orientation;
    int best = f[B + orientation * lowbin];
    for (int i = lowbin + 1; i <= highbin; i++)
        best = std::max(best, f[B + orientation * i]);
    return best;
}
I gain, L0, highside, lo60, hi73, far73, visits, excesses, proofs;
// A sparse table for column maxima of the single-disc profile.
// Any interval is covered by two power-of-two intervals of the same length.
std::vector<std::vector<int>> rmq;
void build_columns() {
    rmq.clear();
    rmq.emplace_back(mesh * mesh);
    for (int i = 0; i < mesh * mesh; i++)
        rmq[0][i] = phases[0][i].max_count;
    for (int step = 1; step < mesh; step *= 2) {
        rmq.emplace_back(mesh * mesh);
        auto &prev = rmq[rmq.size() - 2];
        for (int i = 0; i < mesh; i++)
            for (int j = 0; j < mesh; j++)
                rmq.back()[i * mesh + j] =
                    std::max(prev[i * mesh + j], prev[i * mesh + mod(j + step)]);
    }
}
int column(int i, int l, int r) {
    int d = std::bit_width(unsigned(std::min(mesh, r - l + 1))) - 1;
    int row = mod(i) * mesh;
    return std::max(rmq[d][row + mod(l)], rmq[d][row + mod(r - (1 << d) + 1)]);
}

I root(I x) {
    if (x <= 0)
        return 0;
    I y = std::sqrt(double(x));
    while (y * y > x)
        --y;
    while ((y + 1) * (y + 1) <= x)
        ++y;
    return y;
}
I ceildiv(I a, I b) { return a / b + (a % b > 0); }
struct Limit {
    I area, excess;
};
// For the largest angle t the upper charge has endpoints s0 and s1
// at 60 and 73 degrees. Concavity gives a chord bound on twice area.
// A possible failure is confined to the small root of Heron's inequality.
Limit budget(I s0, I s1) {
    if (s1 < far73) {
        if (s0 <= lo60)
            return {-1, -1};
        I maxs = lo60 + I((Wide(s0 - lo60) * (hi73 - lo60) + (hi73 - lo60 - s1 + s0) - 1) /
                          (hi73 - lo60 - s1 + s0));
        I D = ceildiv(maxs * mesh * mesh, gain);
        I E = L0 - 2 * root(L0 * L0 - D * D);
        return {D, E};
    }
    return {ceildiv(s1 * mesh * mesh, gain), 3 * (highside - L0)};
}
struct Edge {
    Cell a, b;
    int sign;
    int n1, n2;
    Range z;
    I common;
    I s0, s1;
    Limit bound(int n3, I extra) {
        int gap = 2 * n1 - n2 - n3;
        I v = unit * (g * n1 - k * base) + extra - common;
        s0 = v - g * 6000 * gap;
        s1 = v - g * 3400 * gap;
        return budget(s0, s1);
    }
    // On the acute range the area minus the angular charge increases
    // separately with each squared side. Test the three lower endpoints.
    bool hinges(I v, I t, Range x, Range y, int nc) {
        // x,y,z are opposite B,A,C respectively. In the near case every side is at most 1.5L.
        if (t >= far73 || 2 * unit * g * (n1 - nc) * mesh * mesh > gain * L0)
            return false;
        I X = y.l, Y = x.l, Z = z.l;
        if (std::max({X, Y, Z}) * 2 > 3 * L0)
            return true;
        I H = 4 * X * Y - square(X + Y - Z);
        if (H <= 0)
            return false;
        I D2 = root(H); // <= 2D
        auto term = [&](I a, I b, I c, int d) {
            if (!d || a == b)
                return I(0);
            if (a < b) {
                I e = a + b + 2 * root(a * b);
                I f = I(Wide(b - a) * (e - c) * 1000000 / (Wide(D2 + 1) * e));
                return -I(Wide(unit) * g * d * 2 * f * 1000000 * 1000 /
                          (Wide(3142) * (3000000000000LL + f * f)));
            }
            // theta_i-theta_j <= (a-b)/D (1-c/(2a+2b))
            return I((Wide(2) * unit * g * d * (a - b) * (2 * a + 2 * b - c) * 1000) /
                     (Wide(3) * 3141 * D2 * (2 * a + 2 * b))) +
                   1;
        };
        I val = v + term(X, Y, Z, n1 - n2) + term(X, Z, Y, n1 - nc) + term(Y, Z, X, n2 - nc);
        return score_ok(val, H);
    }

    bool inspect(Cell c, int n3, Limit lim) {
        visits++;
        Range x = side(a, c), y = side(b, c);
        x.l = std::max(x.l, L0);
        y.l = std::max(y.l, L0);
        x.h = std::min(x.h, highside);
        y.h = std::min(y.h, highside);
        if (x.l > x.h || y.l > y.h)
            return true;
        I e = z.l + x.l + y.l - 3 * L0;
        if (e > lim.excess)
            return true;

        I addition = 0;
        if (T) {
            int i = std::min(T, N - n1), j = std::min(T, N - n2), h = std::min(T, N - n3);
            addition =
                unit * (flux(a, b, i, j, sign) + flux(b, c, j, h, sign) + flux(c, a, h, i, sign));
        }
        lim = bound(n3, addition);
        if (e > lim.excess)
            return true;
        I top = std::max({I(0), z.l - x.h - y.h, x.l - y.h - z.h, y.l - z.h - x.h});
        I ub = std::min({4 * x.h * y.h, 4 * x.h * z.h, 4 * y.h * z.h}) - square(top);
        Wide num = Wide(z.l) * x.l * y.l * 10000;
        if (num > Wide(diameter * diameter) * high * ub)
            return true;
        I lb =
            std::max({48 * low * low, min_heron({z, x, y}), I(num / (diameter * diameter * high))});
        if (4 * lim.area * lim.area < lb || hinges(s0, s1, x, y, n3))
            return true;
        I minus = unit * g * (overlap(a, c) + overlap(b, c));
        if (minus) {
            lim = budget(s0 - minus, s1 - minus);
            if (e > lim.excess || 4 * lim.area * lim.area < lb)
                return true;
        }
        if (std::max({a.side, b.side, c.side}) <= mesh / 8) {
            std::array<Cell, 3> tri{a, b, c};
            if (stage == 5)
                minus += holes(tri, s1 - minus, lb);
            else if (std::max({z.h, x.h, y.h}) < 4 * low + 8 * rroot * rad &&
                     Wide(z.h) * x.h * y.h < Wide(lb) * 4 * low) {
                bool empty = Wide(z.h) * x.h * y.h < Wide(lb) * square(rroot + rad);
                if (empty || stage == 8) {
                    int w = unused(tri, empty);
                    if (w < 0)
                        return true;
                    minus += 2 * unit * g * w;
                }
            }
            lim = budget(s0 - minus, s1 - minus);
            if (e > lim.excess || 4 * lim.area * lim.area < lb)
                return true;
        }
        return hinges(s0 - minus, s1 - minus, x, y, n3);
    }
    // Maximal and second-largest counts belong to A and B. For a given
    // edge restrict the third count by its equilateral projection. Only
    // endpoints A and B can be subdivided in this test.
    bool pair() {
        ++branches;
        if (a.x >= mesh / 2 || a.y > a.x)
            return true;
        z = side(a, b);
        z.l = std::max(z.l, L0);
        z.h = std::min(z.h, highside);
        if (z.l > z.h)
            return true;
        n1 = phase(a).max_count;
        n2 = std::min(n1, phase(b).max_count);
        if (b.side == 1 && n2 != phase(b).max_count)
            return true;
        common = 0;
        auto lim = bound(n2, 0);
        if (z.l - L0 > lim.excess)
            return true;
        common = unit * g * overlap(a, b);
        if (common) {
            lim = bound(n2, 0);
            if (z.l - L0 > lim.excess)
                return true;
        }
        if (lim.excess >= L0)
            return false;
        int step = std::max(a.side, b.side), nc = n2;
        I u = 2 * a.x + a.side, v = 2 * a.y + a.side, w = 2 * b.x + b.side, t = 2 * b.y + b.side;
        I tx = I(1000000) * (u + w) + I(1732051) * sign * (v - t);
        I ty = I(1000000) * (v + t) + I(1732051) * sign * (w - u);
        for (;;) {
            if (hinges(s0, s1, {L0, L0}, {L0, L0}, nc))
                return true;
            I rad =
                2732060LL * (a.side + b.side) + 20000 + ceildiv(4000000 * lim.excess, root(3 * L0));
            auto lower = [](I x) { return int((x + 4000000LL * 50000 - 1) / 4000000 - 50000); };
            auto upper = [](I x) { return int((x + 4000000LL * 50000) / 4000000 - 50000); };
            int x0 = lower(tx - rad), x1 = upper(tx + rad), y0 = lower(ty - rad),
                y1 = upper(ty + rad);
            if (x1 - x0 + 1 >= mesh && y1 - y0 + 1 >= mesh)
                break;
            int m = 0;
            auto collect = [&](auto &&self, int x, int y, int size) -> void {
                if (x > x1 || y > y1 || x + size <= x0 || y + size <= y0 || m >= nc)
                    return;
                int val = phase({x, y, size}).max_count;
                if (val <= m)
                    return;
                if (x >= x0 && y >= y0 && x + size <= x1 + 1 && y + size <= y1 + 1) {
                    m = val;
                    return;
                }
                int h = size / 2;
                for (int i : {0, h})
                    for (int j : {0, h})
                        self(self, x + i, y + j, h);
            };
            for (int x = x0 - mod(x0); x <= x1 && m < nc; x += mesh)
                for (int y = y0 - mod(y0); y <= y1 && m < nc; y += mesh)
                    collect(collect, x, y, mesh);

            if (m >= nc && step <= mesh / 4 && x1 - x0 < 3 * mesh) {
                ++excesses;
                m = 0;
                for (int i = x0; i <= x1 && m < nc; i++) {
                    // For a whole grant column, the admissible heights form a union of intervals.
                    I a1 = distance(i, a.x, a.side, 1).l, b1 = distance(i, b.x, b.side, 1).l;
                    I a2 = distance(i, a.x, a.side, 1).h, b2 = distance(i, b.x, b.side, 1).h;
                    I h = 3 * L0 + lim.excess - z.l - a1 - b1;
                    if (h < 0)
                        continue;
                    int l = y0, r = y1;
                    I capA = std::min(h, h - std::max(I(0), L0 - b1)),
                      capB = std::min(h, h - std::max(I(0), L0 - a1));
                    if (capA < 0 || capB < 0)
                        continue;
                    l = std::max({l, int(a.y - root(capA) - 1), int(b.y - root(capB) - 1)});
                    r = std::min(
                        {r, int(a.y + a.side + root(capA)), int(b.y + b.side + root(capB))});
                    I dmin = distance(a.y, b.y, b.side, a.side).l;
                    if (2 * h < dmin)
                        continue;
                    I reach = root(2 * h - dmin);
                    l = std::max(l, int((a.y + b.y - reach - 3) / 2 - 1));
                    r = std::min(r, int((a.y + a.side + b.y + b.side + reach + 1) / 2));
                    if (l > r)
                        continue;
                    I da = L0 > a2 ? root(L0 - a2 - 1) + 1 : 0,
                      db = L0 > b2 ? root(L0 - b2 - 1) + 1 : 0;
                    auto test = [&](int p, int q) {
                        if (p > q || m >= nc)
                            return;
                        ++proofs;
                        m = std::max(m, column(i, p, q));
                    };
                    auto section = [&](int p, int q) {
                        if (!db)
                            test(p, q);
                        else {
                            test(p, std::min(q, int(b.y + b.side - db)));
                            test(std::max(p, int(b.y + db - 1)), q);
                        }
                    };
                    if (!da)
                        section(l, r);
                    else {
                        section(l, std::min(r, int(a.y + a.side - da)));
                        section(std::max(l, int(a.y + da - 1)), r);
                    }
                }
            }

            if (m >= nc)
                break;
            nc = m;
            lim = bound(nc, 0);
            if (z.l - L0 > lim.excess)
                return true;
        }
        Cell t0 = a.side >= b.side ? a : b;
        int half = t0.side / 2;
        if (!half)
            return false;
        for (int i : {0, half})
            for (int j : {0, half}) {
                Edge nxt = *this;
                (a.side >= b.side ? nxt.a : nxt.b) = {t0.x + i, t0.y + j, half};
                if (!nxt.pair())
                    return false;
            }
        return true;
    }

    // The remaining rows need joint information. Bound the discrete
    // charges using the same analytic lemma, refining only if necessary.
    bool cover(Cell c) {
        ++branches;
        if (a.x >= mesh / 2 || a.y > a.x)
            return true;
        n1 = phase(a).max_count;
        n2 = std::min(n1, phase(b).max_count);
        if (b.side == 1 && n2 != phase(b).max_count)
            return true;
        int n3 = std::min(n2, phase(c).max_count);
        if (c.side == 1 && n3 != phase(c).max_count)
            return true;
        common = 0;
        auto lim = bound(n3, 3 * transfer);
        if (lim.excess < 0)
            return true;
        z = side(a, b);
        z.l = std::max(z.l, L0);
        z.h = std::min(z.h, highside);
        if (z.l > z.h || z.l - L0 > lim.excess)
            return true;
        if (std::max(a.side, b.side) < mesh)
            common = unit * g * overlap(a, b);
        if (T)
            sign = orient({a, b, c});
        if (inspect(c, n3, lim))
            return true;
        int j = a.side >= b.side && a.side >= c.side ? 0 : (b.side >= c.side ? 1 : 2);
        Cell t = j == 0 ? a : (j == 1 ? b : c);
        int half = t.side / 2;
        if (!half)
            return false;
        for (int i : {0, half})
            for (int h : {0, half}) {
                Edge e = *this;
                Cell w = c;
                (j == 0 ? e.a : (j == 1 ? e.b : w)) = {t.x + i, t.y + h, half};
                if (!e.cover(w))
                    return false;
            }
        return true;
    }
};
bool test(int mode) {
    branches = visits = excesses = proofs = 0;
    gain = unit * pay - 324;
    L0 = 4 * low;
    highside = (4 * high * diameter * diameter + 9999) / 10000;
    lo60 = I(Wide(gain) * L0 * 8660254 / (mesh * mesh * 10000000LL));
    hi73 = I(Wide(gain) * L0 * 956 / (mesh * mesh * 1000LL));
    far73 = I(Wide(gain) * L0 * 931 / (mesh * mesh * 1000LL));
    I charge = unit * (g * N - k * base) + 3 * transfer;
    auto lim = budget(charge, charge);
    if (lim.excess < 0)
        return true;
    std::vector<Cell> near;
    Cell a{0, 0, mesh};
    for (int x = -37; x <= 37; x++)
        for (int y = -37; y <= 37; y++) {
            Cell b{x * mesh, y * mesh, mesh};
            Range z = side(a, b);
            if (z.l > highside || z.h < L0 || z.l > L0 + lim.excess)
                continue;
            if (mode == 1) {
                for (int sig : {1, -1}) {
                    Edge e{};
                    e.a = a;
                    e.b = b;
                    e.sign = sig;
                    if (!e.pair())
                        return false;
                }
            } else
                near.push_back(b);
        }
    if (mode != 1)
        for (auto b : near)
            for (auto c : near) {
                auto d = side(b, c);
                if (d.l > highside || d.h < L0 || d.l > L0 + lim.excess)
                    continue;
                Edge e{};
                e.a = a;
                e.b = b;
                if (!e.cover(c))
                    return false;
            }
    return true;
}

int main() {
    int l, h, f, mode;
    while (std::scanf("%d%d%d%d%d%d%d%d%d%d", &mode, &stage, &l, &h, &mesh, &k, &rate, &T, &B,
                      &f) == 10) {
        if ((mode != 1 && mode != 2) || stage < 5 || stage > 8 || l < 37184 || h <= l ||
            h > 100 * 4096 || mesh < 64 || mesh > 512 || (mesh & (mesh - 1)) || T < 0 || T > 8 ||
            B < 1 || B > 10 || f < 0 || f > 1400 || rate < 2100 || rate > 3000 ||
            (mode == 1 && (T || f)))
            return 2;
        if (stage == 5 ? (k != 2 || rate != 2800) : (f != 0 || k < 4 || k > 6))
            return 2;
        if (stage >= 7 && k != 4)
            return 2;
        low = I(l) * mesh * mesh / 4096;
        high = I(h) * mesh * mesh / 4096;
        rroot = root(low);
        rad = I(k == 4 ? 707 : (k == 5 ? 1000 : 1118)) * mesh / 1000;
        prepare();
        N = phase({0, 0, mesh}).max_count;
        if (N > 400 || N <= k)
            return 2;
        if (mode == 1)
            build_columns();
        setup();
        g = 3000 - f;
        pay = rate - f;
        rebate = 2 * unit * f;
        for (int i = 1; i <= nvar; i++)
            if (std::scanf("%d", &cost[i]) != 1 || std::abs(cost[i]) > 2000)
                return 2;
        preprocess();
        bool ok = test(mode);
        std::printf("%d %d %d %d %lld %lld %lld %lld\n", stage, l, ok, N, (long long)branches,
                    (long long)visits, (long long)excesses, (long long)proofs);
        std::fflush(stdout);
    }
}
