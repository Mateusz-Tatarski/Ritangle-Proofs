"""Check the submitted games, build the formal proof and audit the final theorem."""

from pathlib import Path
import os
import re
import subprocess
import sys

from tools import check, construct

ROOT = Path(__file__).resolve().parent
LEAN = ROOT.parent / "Lean"


def check_tables():
    """Expand the actual appendix rows, including round, colour and original board."""
    def rows(n):
        table = (ROOT.parent / "Proof" / f"draw{n}.tex").read_text(encoding="ascii")
        return [[x.strip() for x in row[:-2].split("&")]
                for row in table.splitlines() if row.endswith("\\\\")]

    def game(r, word, w, b):
        a, z = word
        return f"{r},{a}.{w:02},{z}.{b:02}"

    small = []
    for label, r, left, cross, right in rows(11):
        if label:
            a, b = map(int, label.split(","))
        small.extend(game(r, pair, a, a) for pair in left.split())
        small.append(game(r, cross, b, a))
        small.extend(game(r, pair, b, b) for pair in right.split())
    large = []
    for label, *columns in rows(12):
        b = int(label)
        for r, column in enumerate(columns, 1):
            large.extend(game(r, pair, b, b) for pair in column.split())

    entry = (ROOT / "Submission.txt").read_text(encoding="ascii").splitlines()
    assert sorted(small) == sorted(entry[3:168])
    assert sorted(large) == sorted(entry[169:])
    assert entry[3:168] == construct.game_lines(construct.eleven())
    assert entry[169:] == construct.game_lines(construct.twelve())
    print("Both constructions and all 345 appendix entries agree with Submission.txt.")


def formal():
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    env.setdefault("LEAN_NUM_THREADS", "6")
    if not (LEAN / "lean-toolchain").is_file():
        raise SystemExit("Extract the complete archive first.")
    print("Checking the Lean sources. A first build can take several minutes.", flush=True)
    try:
        if not (LEAN / ".lake" / "packages" / "mathlib").is_dir():
            subprocess.run(["lake", "exe", "cache", "get"], check=True, cwd=LEAN, env=env)
        subprocess.run(["lake", "--wfail", "--quiet", "build"], check=True,
                       cwd=LEAN, env=env)
        audit = subprocess.run(["lake", "env", "lean", "Audit.lean"], check=True,
                               cwd=LEAN, env=env, stdout=subprocess.PIPE, encoding="utf-8")
    except FileNotFoundError:
        raise SystemExit("Lake was not found. Use the Lean 4.37.0 toolchain specified in README.md.")
    print(audit.stdout, end="")
    output = " ".join(audit.stdout.split())
    if "Ritangle2023.finalQuestion : FinalQuestion 2027 16 9 7 eleven twelve" not in output:
        raise SystemExit("The statement of the final theorem did not match.")
    result = re.search(r"'Ritangle2023\.finalQuestion' depends on axioms: \[([^\]]*)\]", output)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    if result is None or {s.strip() for s in result[1].split(",")} != allowed:
        raise SystemExit("Unexpected axiom report for the final theorem.")
    print("Verified the exact optima and the rounded answer in Lean.")


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--data-only"]):
        raise SystemExit("Usage: python verify.py [--data-only]")
    check.main()
    check_tables()
    if len(sys.argv) == 1:
        formal()
