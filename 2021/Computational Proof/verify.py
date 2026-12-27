"""Check the Ritangle 2021 construction and all upper-bound certificates.

Use Python 3.9 or newer. No third-party packages or solver are needed.
All coordinates, squared distances and payments are integers.
"""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
DATA = ROOT.parent / "Lean" / "Solution"
F = (0, 1, 10, 38, 103, 229, 446, 790, 1303)
TARGET = 1610


def check(ok, *context):
    if not ok:
        raise ValueError(context)


def distance2(a, b):
    return sum((a[i] - b[i]) ** 2 for i in range(3))


def centres(box, r):
    return product(*(range(r, n - r + 1) for n in box))


def external(a, b):
    return distance2(a, b) >= (a[3] + b[3]) ** 2


def witness():
    lines = (ROOT / "Submission.txt").read_text(encoding="ascii").splitlines()
    rows = [tuple(map(int, line.split(","))) for line in lines]
    box, (reported,), *balls = rows
    check(box == (16, 17, 18) and sum(box) <= 51, "box", box)
    check(reported == TARGET == sum(a[3] ** 3 for a in balls), "score")
    src = (DATA / "Packing.lean").read_text(encoding="utf8")
    lean = re.findall(r"⟨⟨(\d+), (\d+), (\d+)⟩, (\d+)⟩", src)
    check(balls == [tuple(map(int, t)) for t in lean], "Lean and text differ")
    for x, y, z, r in balls:
        check(r > 0 and all(r <= a <= n-r for a, n in zip((x,y,z), box)),
              "out of bounds", x, y, z, r)
    for a, b in combinations(balls, 2):
        d = distance2(a, b)
        check(d and (external(a, b) or d <= (a[3]-b[3])**2), "incompatible", a, b)
    print(f"Construction   {box}    {len(balls)} spheres    score {reported}")
    print("Counts by radius", dict(sorted(Counter(a[3] for a in balls).items())))
    return balls


def read_fields():
    src = (DATA / "Weights.lean").read_text(encoding="utf8")
    pattern = (r"def (\w+) : ℕ := 0x([0-9a-f]+)\s+theorem \1_ok : "
               r"checkField ⟨(\d+), (\d+), (\d+)⟩ (\d+) (\d+) (\d+) \1 = true")
    for name, word, x, y, z, parent, cap, budget in re.findall(pattern, src):
        box = int(x), int(y), int(z)
        # One integer weight for each unit cube, with z varying fastest.
        raw = bytes.fromhex(word)
        check(len(raw) == 4*int(x)*int(y)*int(z), "field length", name)
        weights = [int.from_bytes(raw[j:j+4], "big") for j in range(0,len(raw),4)]
        yield name, box, int(parent), int(cap), int(budget), weights[::-1]


def point_check(box, parent, cap, weights):
    u, v, w = box
    count = 0
    # The offset (i,j,k) stands for (i+1/2,j+1/2,k+1/2).
    for r in range(1, cap+1):
        offsets = [i*v*w + j*w + k for i, j, k in product(range(-r, r), repeat=3)
                   if (2*i+1)**2 + (2*j+1)**2 + (2*k+1)**2 < 4*r*r]
        for p in centres(box, r):
            if parent and distance2(p, (parent,)*3) > (parent-r)**2:
                continue
            start = (p[0]*v + p[1])*w + p[2]
            payment = sum(weights[start+t] for t in offsets)
            check(payment >= 256*F[r], "point payment", box, parent, p, r)
            count += 1
    return count


def boxes():
    return [(u, v, 51-u-v) for u in range(1, 18)
            for v in range(u, (51-u)//2+1)]


def fields():
    check(F[1] == 1, "base")
    for r in range(2, 9):
        check(F[r] == r**3+F[r-1]+1, "nesting", r)
    rooms, inner = [], []
    total = 0
    print("\nPoint weights                        cost / 256    tests")
    for name, box, parent, cap, budget, w in read_fields():
        if parent:
            check(3 <= parent <= 8 and box == (2*parent,)*3, name)
            check(cap == parent-2 and budget == F[parent]-parent**3, name)
            inner.append(parent)
        else:
            check(cap == 7 and budget == TARGET, name)
            rooms.append(box)
        check(sum(w) < 256*(budget+1), "cost", name)
        n = point_check(box, parent, cap, w)
        total += n
        print(f"{name:8}  {str(box):20} {sum(w):10}        {n:5}")
    check(sorted(inner) == list(range(3, 9)), "missing parent")
    for b in boxes():
        check(any(all(d <= t for d,t in zip(b, room)) for room in rooms),
              "uncovered box", b)
    print(f"All {len(boxes())} sorted boxes covered. Checked {total} point payments.")


def decode(i):
    return i//612+1, (i//36)%17+1, (i//2)%18+1, i%2+1


def read_groups(path):
    src = path.read_text(encoding="utf8")
    header = re.search(r"checkGroups ⟨(.*?)⟩ ⟨(.*?)⟩ groups\d+ = true", src)
    box, centre = [tuple(map(int, s.split(","))) for s in header.groups()]
    groups = [(int(n), [decode(int(i)) for i in ids.split(",")])
              for n, ids in re.findall(r"\((\d+), \[([\d, ]+)\]\)", src)]
    return box, centre, groups


def outside():
    cases = {(b, c) for b in boxes() if b[0] >= 16
             for c in product(*(range(8, n//2+1) for n in b))}
    print("\nExterior cases                   groups     cost / 60    candidates")
    for path in sorted(DATA.glob("Case*.lean")):
        b, c, groups = read_groups(path)
        cases.remove((b, c))
        paid = Counter()
        for weight, group in groups:
            check(len(group) == len(set(group)), "repeated entry")
            for a, t in combinations(group, 2):
                check(not external(a, t), "non-conflicting pair", a, t)
            for a in group:
                paid[a] += weight
        cost = sum(n for n, group in groups)
        check(F[8] + cost//60 <= TARGET, "group budget", b, c)
        n = 0
        for r in range(1, 9):
            for p in centres(b, r):
                if distance2(p, c) >= (r+8)**2:
                    check(paid[p+(r,)] >= 60*F[r], "group coverage", b, c, p, r)
                    n += 1
        print(f"{b}   {c}      {len(groups):4}      {cost:7}         {n:4}")
    check(not cases, "missing exterior cases", cases)


if __name__ == "__main__":
    witness()
    fields()
    outside()
    print("\nAll checks passed. Maximum score 1610.")
