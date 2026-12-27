"""Regenerate or check the numerical tables in the paper. Standard library only."""
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
import argparse
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import verify as V

check = V.check


def coord(p):
    return "(" + ",".join(map(str, p)) + ")"


def num(n):
    return f"{n:,}".replace(",", r"\,")


def rows(name, data):
    body = "\n".join(" & ".join("$"+str(x)+"$" if x != "" else "" for x in row) + r" \\" for row in data)
    return "\\newcommand{\\" + name + "}{%\n" + body + "\n}\n"


def construction(balls):
    # Recover the ordered witness from only the two tables and the rules on page 2.
    E = {2: balls[7:25], 1: balls[69:]}
    def c(r):
        return 8 + (9-r)//2, 8 + (8-r)//2, 8
    def units(p, axis):
        return [tuple(v + (s if i == axis else 0) for i, v in enumerate(p)) + (1,)
                for s in (-1,1)]
    chain = [c(r)+(r,) for r in range(8,1,-1)]
    side = [tuple(r*a-(r-1)*b for a,b in zip(c(r), c(r-1)))+(1,)
            for r in range(8,2,-1)]
    inner = side + units(c(2), 2)
    small = [q for p in E[2] for q in units(p[:3], 0)]
    check(chain + E[2] + inner + small + E[1] == balls, "construction")
    check(len(E[1]) == 127 and len(E[2]) == 18, "outer sets")
    m = [min(V.distance2(p,q) for p in X for q in Y if p != q)
         for X,Y in ((balls[:1],E[2]), (balls[:1],E[1]), (E[2],E[2]),
                     (E[2],E[1]), (E[1],E[1]))]
    check(m == [101,81,16,9,4], "minimum squared distances",m)
    result = ""
    for r, name in ((2,"TwoRows"), (1,"UnitRows")):
        layers = defaultdict(list)
        for x,y,z,s in E[r]:
            check(s == r,"radius",s)
            layers[z].append((x,y))
        data = []
        for z, pairs in sorted(layers.items()):
            n = len(pairs)
            # Balance long lines rather than leave a very short final line.
            nlines = (n+10)//11
            step = (n+nlines-1)//nlines
            for j in range(0,n,step):
                data.append([z if j == 0 else "", n if j==0 else "",
                             r",\;".join(map(coord,pairs[j:j+step]))])
        result += rows(name,data)
    return result


def point_tables():
    inn, outer = [], []
    n_total = 0
    for name, b, r, cap, budget, w in V.read_fields():
        t = sum(w)
        n = V.point_check(b,r,cap,w)
        n_total += n
        if r:
            check(t//256 < V.F[r]-r**3, "strict inner bound",r)
            inn.append([r,num(n),num(t),t//256,V.F[r]-r**3])
            if r == 3:
                support = [tuple(sorted(abs(2*i+1-6) for i in p))
                           for p,v in zip(product(range(6),repeat=3),w) if v]
                check(set(w)=={0,64} and Counter(support) == {(1,1,1):8, (1,1,3):24},
                      "small point example")
                displacements = [(0,0,0),(1,0,0),(1,1,0),(1,1,1),(2,0,0)]
                hits = [sum(sum((2*x+e)**2 for x,e in zip(p,sgn)) < 16
                            for sgn in product((-1,1),repeat=3)) for p in displacements]
                check(hits == [8,8,6,4,4], "weighted point counts", hits)
        else:
            outer.append([coord(b), num(n), num(t), t//256])
    check(len(inn)==6 and len(outer)==12 and n_total==130170,"point totals")
    check(len(V.boxes())==217 and max(a[-1] for a in outer)==1604,"box bounds")
    return rows("ParentRows",inn)+rows("BoxRows",outer)


def exterior_table():
    data = []
    n_total = 0
    for path in sorted(V.DATA.glob("Case*.lean")):
        b,c,groups = V.read_groups(path)
        candidates = {p+(r,) for r in range(1,9) for p in V.centres(b,r)
                      if V.distance2(p,c) >= (r+8)**2}
        check(all(p in candidates for k,g in groups for p in g), "clique vertices")
        counts = Counter(p[3] for p in candidates)
        check(set(counts)=={1,2},"radii")
        n_total += len(candidates)
        t = sum(k for k,g in groups)
        data.append([coord(b),coord(c),num(counts[1]),counts[2],len(groups),num(t),t//60])
        if t//60 == 307:
            check(b==(16,17,18) and c==(8,8,8) and t==18460, "equality case")
            example=[(i,w) for i,(w,g) in enumerate(groups,1) if (8,8,17,1) in g]
            check(example==[(365,20),(366,10),(378,30)], "clique example")
            for (j,_),(u,v) in zip(example, [(7,7),(7,8),(8,8)]):
                square = {(x,y,17,1) for x in (u,u+1) for y in (v,v+1)}
                check(set(groups[j-1][1])==square, "square clique",j)
    check(n_total==7064 and [a[-1] for a in data]==[297,299,307,291,295],"exterior totals")
    for u in range(16,18):
        for v in range(u,18):
            for w in range(v,51-u-v):
                check(w<=17 or (v==16 and w<=19), "shorter box")
    return rows("CaseRows",data)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true",help="compare with the supplied data.tex")
    args=parser.parse_args()
    data = "% Generated by tables.py from the submitted spheres and Lean certificates.\n"
    data += construction(V.witness()) + point_tables() + exterior_table()
    target=HERE.parents[1]/"Proof"/"data.tex"
    if args.check:
        check(target.read_text(encoding="utf8")==data, "paper data differ")
        print("The construction, certificate examples and all numerical tables agree.")
    else:
        target.write_text(data,encoding="utf8")


if __name__=="__main__":
    main()
