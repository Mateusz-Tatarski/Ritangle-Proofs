"""Check the article's data against the formal proof. No third-party packages.

With --write, regenerate the two LaTeX tables and the unpacked certificate CSV.
"""
import argparse
import csv
import io
import re
import sys
from pathlib import Path
from collections import Counter

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from verify import SOLUTION, check, d2, key, verify


def unpack(d):
    s = (SOLUTION / "Leaves.lean").read_text(encoding="utf-8")
    matches = re.findall(r"def prices(\d+) : Prices :=\s+⟨0x([0-9a-f]+),\s+"
                         r"\[(.*?)\], (true|false), (\d+)⟩", s)
    check(len(matches) == 15, "Expected 15 price vectors")
    table = {}
    for n, packed, raw, flag, saving in matches:
        n = int(n)
        p = int(packed, 16)
        for i in range(61):
            table.setdefault(("vertex", str(i)), [0]*15)[n-1] = p % 2**40
            p >>= 40
        check(p == 0, "Unexpected leading digits")
        for m, z in re.findall(r"⟨(\d+),(\d+)⟩", raw):
            inside = " ".join(str(i) for i in range(61) if int(m) >> i & 1)
            table.setdefault(("cut", inside), [0]*15)[n-1] += int(z)
        check(int(saving) == d["rows"][n-1][2], "Saving mismatch")
        if int(saving):
            check((n, flag) in [(4, "false"), (12, "true")], "Reference mismatch")
    stream = io.StringIO()
    writer = csv.writer(stream, lineterminator="\n")
    writer.writerow(["kind","vertices",*(f"case_{i}" for i in range(1,16))])
    for (kind, label), values in table.items():
        writer.writerow([kind, label, *values])
    return stream.getvalue()


def article_tables(d):
    route = []
    for k in range(1,21):
        cells = []
        for j in [k,k+20,k+40]:
            x, y, c = d["stops"][j]
            cells.extend([str(j), f"({x},{y})",str(c)])
        route.append(" & ".join(cells)+r" \\")
        if k in (5,10,15):
            route.append(r"\addlinespace[2.5pt]")
    check(d["decisions"] == [(4,13),(5,10),(6,20),(8,13),(18,21),
                             (20,22),(22,24),(33,35),(45,47),(48,56)],
          "Column order changed")
    branches = []
    for (n, count, m, gap), (yes, no) in zip(d["rows"], d["cases"]):
        flags = ["+" if e in yes else "-" if e in no else r"\cdot" for e in d["decisions"]]
        values = [str(n), *flags, str(count), f"{m:,}", f"{gap:,}"]
        branches.append(" & ".join(values)+r" \\")
    return {"tour.tex": "\n".join(route)+"\n", "cases.tex": "\n".join(branches)+"\n",
            "weights.csv": unpack(d)}


def additional_checks(d):
    check(d["coef"] == {1:980,2:204,5:272,10:172,13:80,26:16,29:40},
          "Exact time mismatch")
    stops = d["stops"]
    for a, b in [(stops[1], stops[0]), (stops[-2], stops[-1])]:
        check([q for q in d["shore"] if d2(a, q) <= d2(a, b)] == [b], "Shore tie")
    by_distance = Counter()
    level = Counter()
    for a,b in zip(stops, stops[1:]):
        D,s = key(a,b)
        if 16*D <= s*s:
            by_distance[D] += 1
        else:
            level[D,s] += 1
    check(by_distance == {1:10,2:7,4:3,5:8,9:4,10:7,13:4,16:4,20:2,29:2},
          "Direct slope counts")
    check(level == {(1,1):1,(1,3):2,(2,3):1,(5,7):2,(10,6):2,(18,12):1,(26,4):1},
          "Plain crossing counts")
    check(min(row[-1] for row in d["rows"]) == 37430818, "Strict margin")
    check(len(d["graph"]) == 1824, "Edge count")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--write", action="store_true")
    args = cli.parse_args()
    data = verify()
    additional_checks(data)
    for filename, contents in article_tables(data).items():
        path = HERE/filename if filename == "weights.csv" else HERE.parents[1]/"Proof"/filename
        if args.write:
            path.write_bytes(contents.encode("utf-8"))
        check(path.read_text(encoding="utf-8") == contents, f"{filename} differs")
    print("Verified the article tables, 915 vertex prices, the cut prices, both endpoint minima,")
    print("the cost decomposition, and the strict margin in all 15 cases.")
