"""Check the release, the numerical certificates and, optionally, the Lean proof."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
LEAN = ROOT.parent / "Lean"


def check_files():
    files = (ROOT/"SHA256SUMS.txt").read_text(encoding="ascii").splitlines()
    for line in files:
        expected, name = line.split("  ",1)
        actual = hashlib.sha256((ROOT.parent/name).read_bytes()).hexdigest()
        if expected != actual:
            raise SystemExit("SHA-256 mismatch in " + name)
    print(f"Verified {len(files)} file hashes.",flush=True)


def run(*cmd, capture=False, cwd=ROOT):
    print("+", *map(str,cmd),flush=True)
    opts = {"stdout":subprocess.PIPE} if capture else {}
    proc = subprocess.run(cmd, cwd=cwd, check=True, **opts)
    if capture:
        text = proc.stdout.decode("utf-8")
        print(text, end="",flush=True)
        return text


def lean(cache, replay):
    os.environ.setdefault("LEAN_NUM_THREADS","3")
    with tempfile.TemporaryDirectory(prefix="ritangle-") as temp:
        lake = ["lake"]
        if cache:
            # The optional cache is a directory of already built Lake packages.
            # Refuse overrides at a different revision from the distribution.
            manifest = json.loads((LEAN/"lake-manifest.json").read_text(encoding="utf-8"))
            for pkg in manifest["packages"]:
                path = (cache / pkg["name"]).resolve()
                if not (path/pkg["configFile"]).is_file():
                    raise SystemExit(f"Missing package at {path}")
                rev = subprocess.check_output(["git","-C",str(path),"rev-parse","HEAD"],
                                              text=True).strip()
                if rev != pkg["rev"]:
                    raise SystemExit(f"Revision mismatch in {path}")
                pkg.update(type="path",dir=str(path))
            overrides = Path(temp)/"overrides.json"
            overrides.write_text(json.dumps(manifest), encoding="utf-8")
            lake.append(f"--packages={overrides}")
        else:
            run(*lake, "exe","cache","get",cwd=LEAN)
        run(*lake,"--wfail","build",cwd=LEAN)
        audit = run(*lake,"env","lean","-DwarningAsError=true","Audit.lean",capture=True,cwd=LEAN)
        expected = (LEAN/"AUDIT.txt").read_text(encoding="utf-8")
        if " ".join(expected.split()) != " ".join(audit.split()):
            raise SystemExit("Lean audit differs from AUDIT.txt. Inspect the output above.")
        print("The theorem and axiom audit match AUDIT.txt.",flush=True)
        if replay:
            run(*lake,"env","leanchecker","--fresh","--verbose","Solution",cwd=LEAN)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean",action="store_true",help="also build the Lean proof and audit it")
    parser.add_argument("--replay",action="store_true",help="build, audit and replay in a fresh Lean kernel")
    parser.add_argument("--packages",type=Path,help="reuse a matching .lake/packages directory (implies --lean)")
    args = parser.parse_args()
    check_files()
    run(sys.executable,"-B","verify.py")
    run(sys.executable,"-B","paper/tables.py","--check")
    if args.lean or args.replay or args.packages:
        lean(args.packages, args.replay)
    print("All requested checks passed.")


if __name__=="__main__":
    main()
