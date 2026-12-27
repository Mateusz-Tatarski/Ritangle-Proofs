# Ritangle: finite lower bounds and a two-radius construction

**23 November 2026.** Write \(P\) for the mean number of distinct integer grid sites per disc and \(P^*\) for its supremum over periodic interior-disjoint covers with at most three radii. The unrestricted lower bound from the existing family is
\[
L=\frac{30}{1-\pi/(2\sqrt3)}
=322.2330565802832913126782106700\ldots .
\]
This investigation gives sharper finite certificates, an explicit two-radius cover with mean 40, and two restrictions on attempts to exceed \(L\). Whether \(P^*>L\) remains open here.

## 1. Finite lower bounds

Let \(n=\lceil\sqrt3\,m\rceil,\ R=30m,\ H=30n,\ A=2RH\). The two columns concern the same periodic family. The fixed placement puts a large centre at the origin. The last column proves existence of a translation of the large centres within the same period cell.

| \(m\) | \(n\) | Fixed placement | Some translated placement |
|---|---:|---:|---:|
| \(10^{15}\) | 1,732,050,807,568,878 | \(P>322.23305658023924\) | \(P>322.2330565802643\) |
| \(10^{20}\) | 173,205,080,756,887,729,353 | \(P>322.23305658028329088\) | \(P>322.23305658028329113\) |

**Construction.** Put \(s=\sqrt{34}/2,\ t=(1/2,1/2)\), and \(M=\langle(6,0),(3,5)\rangle\). Place radius-\(s\) discs at \(t+M\). Their minimum spacing is \(\sqrt{34}\), by inspecting horizontal displacements for row differences 0, 1 and at least 2. They cover every grid site. Reduce its height modulo 5. At heights 0, 1, 2 and 4 one can choose a centre within \(3/2\) vertically and \(5/2\) horizontally. At height 3 the two adjacent rows of centres are \(5/2\) away vertically, and their combined horizontal positions are spaced by 3. This gives horizontal distance at most \(3/2\). The cell of \(M\) has area 30.

Put radius-\(R\) discs at the points of a translate of \(\Lambda=\langle(2R,0),(R,H)\rangle\). The minimum spacing is \(2R\), since \(H>\sqrt3 R\). Retain a microscopic disc exactly when its centre has distance at least \(R+s\) from the large centres. Add one repair disc centred on each remaining uncovered grid site. The periods belong to \(M\) and to the integer grid. In any fixed translated placement, the finitely many uncovered classes have positive clearance from both layers. One common positive repair radius below that clearance and below \(1/2\) suffices. For the fixed placement the explicit choice \(1/(4R+4)\) works: the squared distance from an uncovered site to a large centre is at least \(R^2+1\), and to a retained microscopic centre is at least \(21/2\).

**Averaging the translation.** Choose the common large-centre translation uniformly on the period torus. Let \(B\) be the area of the radius-\((R+s)\) disc projected onto this torus, taking the union where it overlaps itself. Each of the \(A/30\) microscopic centres is removed with probability \(B/A\). Fix one microscopic owner of each site before removal, breaking ties periodically. For each site, the event that the large disc covers it is contained in the event that its owner is removed, up to translations of area zero. Its probability of needing repair is at most \((B-\pi R^2)/A\). By linearity of expectation and \(B\le\pi(R+s)^2\),
\[
\mathbb{E}D\le1+\frac{A-B}{30}+B-\pi R^2
 \le 1+\frac{A-\pi R^2}{30}+\frac{29\pi}{30}(2Rs+s^2).
\]
At least one translation has \(D\) at most this bound. The proof does not specify the translation.

**A bound for the fixed placement.** Write \(E\) for the number of removed microscopic discs and \(Z\) for the number of grid classes inside the large disc. The exact identity in Section 2 gives \(D\le1+A/30+29E-Z\). The Voronoi cell of \(M\) about the origin is contained in \(|x|\le3,\ 3|x|+5|y|\le17\), by the bisectors with \((\pm6,0)\) and \((\pm3,\pm5)\). Every vertex of that hexagon is at distance at most \(17/5\) from the origin. Every removed orbit has a representative within \(R+s\) of zero, so its area-30 Voronoi tile lies inside the disc of radius \(R+s+17/5\). Also, unit squares centred at grid points inside the large disc cover the concentric disc of radius \(R-1/\sqrt2\). The two horizontal antipodes give the only duplicated class of sites from the large disc. Thus
\[
 D\le 2+\frac A{30}+
     \frac{29\pi}{30}(R+s+17/5)^2-\pi(R-1/\sqrt2)^2 .
\]
For both bounds, the verified coefficient of \(\pi\) is negative after upper rounding \(s\) and \(1/\sqrt2\). The verifier uses a lower rational bound for \(\pi\) from Machin’s identity and the alternating arctangent series, then checks the strict inequalities by rational cross multiplication.

## 2. Exact values for fully specified cells

| \(m\) | Grid sites \(A\) | Disc count \(D\) | Exact \(P\) | Decimal |
|---:|---:|---:|---:|---:|
| 72,566 | 16,417,215,734,400 | 50,985,067,329 | \(608045027200/1888335827\) | 322.0004717942578… |
| 1,000,000 | 3,117,691,800,000,000 | 9,675,788,293,464 | \(129903825000000/403157845561\) | 322.215793219246273… |
| 4,000,000 | 49,883,068,800,000,000 | 154,806,517,828,108 | \(12470767200000000/38701629457027\) | 322.228479135410162… |

A microscopic disc contains 32 sites. Exactly four are tangencies with its neighbours at displacements \((\pm3,\pm5)\). Its other 28 sites have that disc as sole owner. Let \(X\) count tangency edges from a removed disc to a retained disc, and \(I\) the edges with two removed endpoints. Then \(4E=2I+X\). Exactly \(28E+I\) sites have lost all microscopic owners. Every large-disc site belongs to this set, since large and retained microscopic discs in the fixed placement have strictly positive clearance. Indeed their centres have rational squared separation, while \((R+s)^2\) is irrational. The repair count and the total disc count are therefore
\[
 T=30E-X/2-Z,\qquad D=1+A/30+29E-X/2-Z .
\]

Index the microscopic centres by \((1/2+3j+6i,1/2+5j)\), with \(0\le j<H/5\) and \(i\) modulo \(R/3\). On each such row the removed indices form a union \(S_j\) of circular integer intervals. Compute them by testing four times the squared distance to a large centre against \(4R^2+34+\lfloor\sqrt{544R^2}\rfloor\). Only the two large-centre rows at heights 0 and \(H\) can reach these rows. Sum \(|S_j|\) for \(E\), and sum \(|S_j\mathbin{\triangle}S_{j+1}|+|S_j\mathbin{\triangle}(1+S_{j+1})|\) for \(X\), using the true horizontal offset on the extra top row. Integer horizontal chord counts in the large disc, minus one duplicated antipode, give \(Z\).

For \(m=10^6\) the exact counts are \(E=94{,}247{,}797{,}924{,}752,\ X=46{,}614{,}106,\ Z=2{,}827{,}433{,}388{,}217{,}292\). This leaves \(9{,}675{,}262{,}075{,}248\) microscopic discs and \(526{,}218{,}215\) repairs. Translating the large centres by \((3,0)\) saves exactly 145,497 discs and raises the attained value to \(1039230600000000/3225262715989=322.2157980644775\ldots\). The integer translation preserves the explicit repair radius. The interval count agrees with nine point-by-point checks on small cells, including three translated placements.

The smaller \(m=72{,}566\) cell uses \(n=125{,}688\), period vectors \((4{,}353{,}960,0)\) and \((2{,}176{,}980,3{,}770{,}640)\), and the origin placement. Here \(A-322D=24{,}054{,}462>0\). The earlier million-scale example has 189.90 times its area.

## 3. A periodic two-radius cover with \(P=40\)

Take periods \((20,0),(10,6)\) and \(t=(1/2,1/2)\). In each cell put a disc of radius \(\sqrt{34}\) at \(t\) and discs of radius \(1/\sqrt2\) at \(t\pm(7,0)\).

The minimum horizontal spacing of large centres in a row is 20. Adjacent rows give spacing at least \(\sqrt{136}=2\sqrt{34}\), and centres two or more rows apart have vertical separation at least 12. The small centres are at least 6 apart. A large and a small centre have distance at least \(\sqrt{45}>\sqrt{34}+1/\sqrt2\), as the closest horizontal offsets in the same and adjacent rows are 7 and 3.

Reduce the grid sites to \(0\le x<20,\ 0\le y<6\) by the two period translations. The large disc covers 112 distinct classes. On rows \(2,3,4,5\) it covers all twenty. On rows 0 and 1 precisely \(x=7,8,13,14\) are missing. These counts follow by reducing the sites \((2x-1)^2+(2y-1)^2\le136\). The eight missing sites form two unit squares. Each small disc covers all four corners of one square. Thus \(P=(112+4+4)/3=40\).

**A finite test at radius one half.** Take periods \((60,0),(30,60)\) and a radius-26 disc at the origin. The coordinate certificate in the accompanying archive uses 29 microscopic discs of radius \(\sqrt{34}/2\) and 310 discs of radius \(1/2\). The first two layers leave 589 grid classes. Replacing their singleton repairs with the 310 half-unit discs raises this cell from \(P=3600/619\) to \(P=180/17\). Coordinates are integers divided by 2,000. The verifier checks all 3,600 sites and every pair of discs against all relevant period translates using exact squared distances. This example checks feasibility at the threshold of the following theorem.

## 4. A uniform obstruction to adding arbitrarily large discs

**Theorem.** Fix \(\epsilon>0\) and a positive integer \(k\). In an interior-disjoint cover of the integer grid by discs of at most \(k\) sizes, if every radius is at least \(1/2+\epsilon\), the largest radius is bounded by a constant depending only on \(k,\epsilon\). Periodicity is unnecessary.

Suppose otherwise. Take a sequence with largest radius tending to infinity, and pass to a subsequence with a fixed number of distinct radii, each converging in the extended real line. Let \(r\) be the smallest of the radii that tends to infinity. All smaller radii lie in a fixed interval \([1/2+\epsilon,b]\), if there are any. Choose a disc of radius \(r\) with centre \(c=(u,v)\).

The grid row \(y=\lfloor v+r\rfloor-1\) lies \(t\in[1,2)\) below the top. Its circle intersections have horizontal coordinates \(u\pm h\), where \(h=\sqrt{2rt-t^2}\). On either side take the first two strictly exterior integer sites. Each site differs horizontally from its intersection by at most 2, so its clearance from the circle is \(O(r^{-1/2})\), by the difference of squared distances. The two pairs are separated by a distance of order \(\sqrt r\).

On each side, at least one of the pair must eventually be served by another disc of radius at least \(r\). Otherwise pass to a subsequence on which the two sites have bounded-radius owners and translate one site to the origin. The chosen radius-\(r\) disc converges locally to the lower half-plane: the boundary slope at the sites tends to zero and the clearance tends to zero. The bounded owners have convergent subsequences of centres and radii. Their limiting discs lie in the closed upper half-plane and cover two points one unit apart on its boundary. A disc can meet this line at just its point of tangency. Thus two different discs with radii \(a,b'\ge1/2+\epsilon\) are needed, but interior disjointness would require \(1+(a-b')^2\ge(a+b')^2\), or \(1\ge4ab'\), which is impossible.

For an exterior site \(z\) served by a disc of radius \(q\ge r\), write \(c'\) for its centre, \(d=|c'-c|\), \(w=(c'-c)/d\), and \(\eta=|z-c|-r\). Since \(d-q\ge r\), one has \((z-c)\cdot w\ge r\), hence
\[
 |z-(c+rw)|^2\le 2r\eta+\eta^2=O(\sqrt r).
\]
The direction \(w\) of its owner therefore determines the site to within \(O(r^{1/4})\) of \(c+rw\). A single owner cannot serve both sides. For each of two distinct owners, shrink its disc internally to radius \(r\) on the side facing \(c\). Its new centre is \(c+(d-q+r)w\), with \(d-q+r\in[2r,2r+\eta]\). The two new centres are \(O(\sqrt r)\) apart by the preceding estimate, since the distance between the two served sites is \(O(\sqrt r)\). They must instead be at least \(2r\) apart. This contradiction proves the theorem.

In particular, adding larger and larger discs while keeping the two radii of Section 3 cannot give the factor \(1/(1-\pi/(2\sqrt3))\). More generally, in any admissible sequence with largest radius tending to infinity, \(\limsup r_{\min}\le1/2\).

## 5. Which patterns with small repairs could improve 30?

**Restricted theorem.** Suppose equal principal discs form two or three translates of an integer period lattice. Allow arbitrary repair discs of radius at most \(1/2\), including a larger overall period. Then \(P\le30\). Taking a superperiod of the index-30 cover gives equality. The centres of distinct translates may have any real offsets.

Let \(j\in\{2,3\}\), \(A\) be the integer area of the principal period, and \(U\) its distinct grid classes covered by principal discs. A repair can cover at most two sites. Even if it serves both, \(P>30\) requires \(15U>14A+30j\). Write \(N(r)\) for the maximum raw count in one radius-\(r\) disc. Equal-circle packing gives \(A\ge 2\sqrt3\,j r^2\). For example, each ordinary Voronoi cell with \(n\) sides has area at least \(nr^2\tan(\pi/n)\) by moving the sides inwards to the inscribed circle and applying Jensen's inequality to the half-angles. The decreasing convex function \(x\tan(\pi/x)\) and the planar mean of at most six sides give the stated bound.

Since \(N(r)\le\pi(r+1/\sqrt2)^2\) by unit squares, \(r\ge50\) already gives \(15N(r)<14\cdot2\sqrt3\,r^2\). For \(r<50\), divide the symmetry-reduced centre phase into boxes of side \(1/64\). Sort the minimum squared distances from each box to the grid sites. Taking the coordinatewise minimum of the sorted lists yields a lower threshold for every raw count \(N\). The requirements \(U\le jN\) and \(15jN>14A+30j\) bound all remaining period areas.

Enumerate reduced integer bases \(u=(a,b),v=(c,d)\), taking \(a\ge b\ge0,\det(u,v)=A\) and \(2|u\cdot v|\le |u|^2\le |v|^2\) by symmetry and lattice reduction. If \(U_0=|u|^2,V_0=|v|^2,W_0=U_0+V_0-2|u\cdot v|\), then
\[
 r^2\le \min\left\{U_0/4,\ U_0V_0W_0/(16A^2),\ A/(2\sqrt3\,j)\right\}.
\]
The second term follows because the shortest distance between any two centre orbits is at most the covering radius of the period lattice. The plane is tiled by triangles with side squares \(U_0,V_0,W_0\) and area \(A/2\), so this covering radius is at most their circumradius. The enumeration is finite: \(3U_0^2\le4A^2\), and the reduced-basis conditions give \(|c|\le A/a+a\). Both radius endpoints are rounded outwards.

For three orbits, anchor the first centre and round the other two relative positions to a torus grid with 8, 16, 32, then 64 subdivisions along each basis vector. The worst squared distance over a displacement box is attained at a corner. Reject a pair only if even that maximum is too small for some periodic image. This reduces 16,173 cases to 501. The two-orbit case starts with 20 candidates.

Finally enclose all absolute centre phases in ordinary grid-aligned boxes of the stated side length. Allow all sites that could be covered at the upper radius endpoint. Use the lower endpoint to exclude incompatible boxes. Choose an orbit of maximum relaxed footprint count as the root, translate it by an integer vector, and exhaust the other boxes on the period torus. Count distinct residue classes in the union. Every step relaxes the actual placement constraints. The survivor counts are as follows.

| Principal orbits | Before ordinary boxes | Side \(1/4\) | Side \(1/8\) | Side \(1/16\) | Side \(1/32\) |
|---:|---:|---:|---:|---:|---:|
| 2 | 20 | 4 | 1 | 0 | — |
| 3 | 501 | 125 | 8 | 1 | 0 |

This leaves four or more independently placed principal orbits, noninteger periods and other constructions outside the restricted theorem. The new results above do not settle the optimum for arbitrary periodic arrangements.
