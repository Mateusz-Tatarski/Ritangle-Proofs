"""Replay the computational dependencies of the Ritangle global upper bound.

Run with Python 3.10+, NumPy and a C++20 compiler with __int128 support.
The paper's analytic lemmas and the correctness of its algorithms are assumed.
This is a computational replay, not a Lean proof.
"""

import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
from datetime import datetime
from fractions import Fraction as F
from math import isqrt
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
CHAIN = ROOT / "01_Proof_Chain"
SMALL_RADIUS_NOTE = ROOT / "05_Mathematical_Optimisation" / "Optimisation.tex"
CRITICAL = SMALL_RADIUS_NOTE.parent / "Critical_Radius"
CRITICAL_INPUTS = {name: CRITICAL / name for name in ("Critical_Radius.tex", "shell.py")}
CRITICAL_MARK = "PASS analytic critical radius: two-site bounds, shell, four footprints and density"
FACES = SMALL_RADIUS_NOTE.parent / "Interior_Faces"
FACE_INPUTS = {name: FACES / name for name in ("face_bound.cpp", "face_bound.py", "projection.txt")}
REDUCTION = SMALL_RADIUS_NOTE.parent / "Initial_Radius_Reduction"
REDUCTION_SOURCES = ("Analytic_Radius_Reduction.tex", "analytic.py", "chords.py",
                     "pricing.py", "interior.txt")
CHORDS = SMALL_RADIUS_NOTE.parent / "Boundary_Chains"
CHORD_SOURCES = ("Analytic_Boundary_Reduction.tex", "bridge.py", "directions.py",
                 "rows.py", "density.py", "inequalities.txt", "rates.txt")
CHORD_INPUTS = {**{name: CHORDS / name for name in CHORD_SOURCES},
                "check_estimates.py": SMALL_RADIUS_NOTE.parent / "check_estimates.py",
                "pricing.py": REDUCTION / "pricing.py"}
TRAPPED = SMALL_RADIUS_NOTE.parent / "Trapped_Discs"
TRAPPED_INPUTS = {**{name: TRAPPED / name for name in ("finish.py", "rates.txt", "crosscheck.py")},
                  "pricing.py": REDUCTION / "pricing.py"}
ARCHIVES = {
    "01": (1, "Ritangle_minimum_radius_corrected_replay.zip"),
    "02a": (2, "Ritangle_cutoff_1000.zip"),
    "02b": (2, "Ritangle_cutoff_900.zip"),
    "05": (5, "Ritangle_proof_route.zip"),
    "06": (6, "Ritangle_radius_reduction.zip"),
    "07": (7, "Ritangle_boundary_chains.zip"),
    "08": (8, "Ritangle_weighted_packing.zip"),
    "09": (9, "Ritangle_paired_faces.zip"),
    "10": (10, "Ritangle_global_optimality.zip"),
}
STAGES = {
    "01": "Corrected minimum largest-radius proof",
    "02a": "Large-radius cutoff at 1000 and three-radius corollary",
    "02b": "Revised cutoff at 900",
    "03": "Six-site smallest-radius bound (Optimisation, Section 2)",
    "05": "Small-radius exclusion with the wider real-face test",
    "06": "Analytic radius reduction, interior triangles and density bounds",
    "07": "Chord indices, density estimates and independent sweep",
    "08": "Trapped discs and final density exclusion",
}
ARCHIVED = {
    "08": "Weighted packing, residual set and independent sweep",
    "09": "Paired faces, 109 remaining boxes and independent sweep",
    "10": "Final exclusion, rounding checks and independent sweep",
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def resolve_sources(archived):
    """Verify the exact archived inputs and their nested dependencies."""
    with (ROOT / "SOURCE_MANIFEST.csv").open(encoding="utf-8-sig", newline="") as f:
        manifest = {row["destination"].replace("\\", "/"): row["sha256"].lower()
                    for row in csv.DictReader(f)}
    paths = {}
    for key, (stage, name) in ARCHIVES.items():
        if not archived and key in ("09", "10"):
            continue
        matches = list(CHAIN.glob(f"{stage:02d}_*/{name}"))
        require(len(matches) == 1, f"Missing or ambiguous source archive: {name}")
        path = matches[0]
        require(sha256(path) == manifest.get(path.relative_to(ROOT).as_posix()),
                f"Source manifest mismatch: {path}")
        with ZipFile(path) as z:
            require(z.testzip() is None, f"Corrupt archive: {path}")
        paths[key] = path

    # The reduction contains the corrected earlier proof. The four later
    # packages contain their direct predecessors; check exact source identity.
    with ZipFile(paths["01"]) as minimum, ZipFile(paths["06"]) as reduction:
        for name in ("replay.py", "collar.cpp", "boundary.cpp", "density.cpp", "rows.txt"):
            require(minimum.read(name) == reduction.read("minimum/" + name),
                    f"Corrected minimum-radius source mismatch: {name}")
    for earlier, later in (("06", "07"), ("07", "08"), ("08", "09"), ("09", "10")):
        if later not in paths:
            continue
        with ZipFile(paths[later]) as z:
            member = "previous/" + paths[earlier].name
            require(z.read(member) == paths[earlier].read_bytes(),
                    f"Nested source mismatch: {member}")
    # Check the common historical inputs even where an analytic proof now
    # supersedes a calculation. The archives themselves are never modified.
    with ZipFile(paths["02a"]) as base, ZipFile(paths["02b"]) as addendum:
        for name in ("replay.py", "shell.py", "stars.cpp", "triangles.cpp", "rows.txt"):
            require(base.read(name) == addendum.read(name),
                    f"Cutoff addendum's inherited calculation differs: {name}")
    # The wider clearance in the common real-face check suffices for both.
    with ZipFile(paths["02a"]) as base, ZipFile(paths["05"]) as branch:
        for name in ("replay.py", "rows.txt", "stars.cpp", "shell.py"):
            require(base.read(name) == branch.read(name),
                    f"Shared 02a and 05 input mismatch: {name}")
    for source in CRITICAL_INPUTS.values():
        require(source.is_file(), f"Missing critical-radius input: {source}")
    for source in FACE_INPUTS.values():
        require(source.is_file(), f"Missing interior triangle input: {source}")
    # Compare the recorded handoff data up front as well as the newly
    # generated data later.
    for earlier, later in (("07", "08"), ("08", "09"), ("09", "10")):
        if not archived:
            break
        with ZipFile(paths[earlier]) as a, ZipFile(paths[later]) as b:
            require(a.read("remaining.csv") == b.read("before.csv"),
                    f"Archived handoff mismatch: {earlier} -> {later}")
    require(SMALL_RADIUS_NOTE.is_file(),
            "The analytic six-site lemma in Optimisation.tex is missing.")
    for name in REDUCTION_SOURCES:
        require((REDUCTION / name).is_file(), f"Missing stage 06 source: {name}")
    for name, source in CHORD_INPUTS.items():
        require(source.is_file(), f"Missing stage 07 source: {name}")
    if not archived:
        for name, source in TRAPPED_INPUTS.items():
            require(source.is_file(), f"Missing trapped-disc source: {name}")
    return paths


def check_smallest_radius():
    """Check the rational estimates of Optimisation.tex, Section 2.

    This proves the needed s < 1.7 input using the analytic enlarged-disc
    triple test and switch lemma in the corrected proof chain. The unrelated
    older finite-radius spectrum and its missing companion are unnecessary.
    """
    L, b, Q, h, tau = F(75), F("1.7"), F("6.18"), F(".708"), F(".601")
    scale = 10**14

    def lower(x):
        return F(isqrt(x.numerator * scale**2 // x.denominator), scale)

    def upper(x):
        return lower(x) + F(1, scale)

    def G(a, u, v):
        require(0 <= u <= v < b <= a and v < 2*h and 2*L*v + v*v <= 2*L*b,
                "Six-site switch lemma hypotheses")
        return (2*lower(a*b / ((1+a/L)*(1+b/L))) -
                upper(u*(2*a-u)) - upper(v*(2*b-v)))

    def M(n, x):
        require(0 < x < b and 2*x < n-1, "Six-site midpoint hypotheses")
        return (F((n-1)**2, 4)+x*x)/(2*x)

    u, v, w = 1/L, 1/Q, 1/b
    d = 1/h-u-v-w
    require(h*h > F(1, 2) and h < b < Q <= L and d > 0 and
            d*d > 4*(u*v+u*w+v*w), "Enlarged-disc triple test")
    height = 1-tau+F(36, 8*L)
    require(height == F(".459") and G(b, height, height) > 1 and
            M(6, 1-tau+1/(8*L)) > Q, "Upper row of six sites")
    slope = F(".1266")
    require(slope*slope > 2*tau/L, "Chord slope bound")

    def e(j):
        return j*slope+j*j/(2*L)

    a = b
    for n, g0, m0 in zip(range(2, 7),
                         map(F, ("1.730", "1.249", "1.001", "1.233", "1.267")),
                         map(F, (".712", "1.926", "3.320", "4.767", "6.217"))):
        require(G(a, e(n-1), e(n)) > g0 > 1, f"Owner switch at site {n}")
        require(M(n, e(F(n+1, 2))) > m0, f"Radius from {n} sites")
        a = max(a, m0)
    require(a > Q, "Last owner radius exceeds forbidden threshold")
    print("PASS six-site obstruction: R >= 75 implies s < 1.7", flush=True)


def check_target():
    """Check that the downward score thresholds used in the replays are safe."""
    def arctan_bounds(q, n):
        s = sum(F((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(n))
        return s, s + F(1, (2*n+1)*q**(2*n+1))

    a, A = arctan_bounds(5, 12)
    b, B = arctan_bounds(239, 4)
    pi_lo, pi_hi = 16*a-4*B, 16*A-4*b
    root_lo, root_hi = F("1.732050807568"), F("1.732050807569")
    require(root_lo**2 < 3 < root_hi**2, "Square-root bounds")
    delta_lo, delta_hi = pi_lo/(2*root_hi), pi_hi/(2*root_lo)
    require(0 < delta_lo < delta_hi < 1 and 322 < F("322.23") < 30/(1-delta_lo),
            "Safe downward truncations of the limiting score")
    print("PASS 322 and 322.23 are strictly below the target", flush=True)


def extract(path, destination):
    """Extract known archives into empty directories without path traversal."""
    destination.mkdir()
    with ZipFile(path) as z:
        for entry in z.infolist():
            target = (destination / entry.filename).resolve()
            require(target.is_relative_to(destination.resolve()),
                    f"Unsafe archive entry: {entry.filename}")
        z.extractall(destination)


class Replay:
    def __init__(self, folder, paths, env, archived):
        self.archived = archived
        self.folder, self.paths, self.env = folder, paths, env
        self.logs = folder / "logs"
        self.logs.mkdir()
        self.data = {
            "status": "INCOMPLETE",
            "source_sha256": {path.name: sha256(path) for path in paths.values()},
            "critical_radius_sha256": {name: sha256(path) for name, path in CRITICAL_INPUTS.items()},
            "face_inputs_sha256": {name: sha256(path) for name, path in FACE_INPUTS.items()},
            "face_outputs_sha256": {},
            "small_radius_note_sha256": sha256(SMALL_RADIUS_NOTE),
            "radius_reduction_sha256": {name: sha256(REDUCTION / name)
                                        for name in REDUCTION_SOURCES},
            "chord_reduction_sha256": {name: sha256(path)
                                       for name, path in CHORD_INPUTS.items()},
            "archived_tail": archived,
            "trapped_disc_sha256": {} if archived else {
                name: sha256(path) for name, path in TRAPPED_INPUTS.items()},
            "entry_point_sha256": sha256(Path(__file__)),
            "python": sys.version,
            "jobs": int(env["JOBS"]),
            "stages": {},
        }
        self.write_receipt()

    def write_receipt(self):
        (self.folder / "receipt.json").write_text(
            json.dumps(self.data, indent=2) + "\n", encoding="utf-8")

    def preflight(self):
        import numpy
        self.data["numpy"] = numpy.__version__
        compiler = self.env["CXX"]
        version = subprocess.check_output([compiler, "--version"], env=self.env,
                                          text=True, errors="replace").splitlines()[0]
        self.data["compiler"] = version
        print(f"Python {sys.version.split()[0]}, NumPy {numpy.__version__}, {version}")
        check_target()
        # Compilation and execution check the actual C++ toolchain.
        with tempfile.TemporaryDirectory(dir=self.folder) as tmp:
            source = Path(tmp) / "probe.cpp"
            exe = Path(tmp) / ("probe.exe" if os.name == "nt" else "probe")
            source.write_text(
                "#include <bit>\n#include <cassert>\n"
                "#ifdef NDEBUG\n#error Assertions disabled\n#endif\n"
                "int main(){ __int128 x = (__int128)1 << 100;"
                "unsigned __int128 y = (unsigned __int128)x;"
                "assert(y > 0 && std::popcount(3u)==2); return 0; }\n",
                encoding="ascii")
            flags = ["-std=c++20", "-O3", "-UNDEBUG"]
            if self.env.get("CHECK_UB"):
                flags += ["-fsanitize=undefined", "-fsanitize-undefined-trap-on-error"]
            subprocess.run([compiler, *flags, str(source), "-o", str(exe)],
                           check=True, env=self.env)
            subprocess.run([str(exe)], check=True, env=self.env)
        self.write_receipt()

    def directory(self, key):
        return self.folder / key

    def prepare(self, key):
        dest = self.directory(key)
        extract(self.paths[key], dest)
        if key in ("02a", "02b", "05"):
            # Use an upward bound for the square-root factor at R=900.
            f = dest / "fourier.py"
            if f.exists() and "C*F('1.00002')/F('30')" in f.read_text(encoding="utf-8"):
                old = "    assert F('.039601') + C*F('1.00002')/F('30') < F('.1073')"
                new = """    assert F('1.000022')**2 >= 1+F('.0396')/900
    assert F('.0396')+F('.0396')**2/1800 < F('.039601')
    assert C <= F('2.028631')
    assert F('.039601') + F('2.028631')*F('1.000022')/30 < F('.1073')"""
                src = f.read_text(encoding="utf-8")
                require(src.count(old) == 1, "Unexpected Fourier comparison")
                f.write_text(src.replace(old,new),encoding="utf-8")
                self.data.setdefault("fourier_sha256", {})[key] = sha256(f)
        if key in ("02a", "02b", "05"):
            # Both archived entry points import verify_shell. Give them the
            # arithmetic companion, which also checks the index-30 example.
            for name, source in CRITICAL_INPUTS.items():
                target = dest / name
                shutil.copyfile(source, target)
                require(sha256(target) == self.data["critical_radius_sha256"][name],
                        f"Critical-radius source changed during replay: {name}")
        return dest

    def command(self, key, name, args, expected=()):
        log = self.logs / f"{key}_{name}.log"
        argv = [sys.executable, "-u", *args]
        print(f"  Running {name}: {subprocess.list2cmdline(argv)}", flush=True)
        start = time.monotonic()
        with log.open("w", encoding="utf-8", newline="\n") as f:
            with subprocess.Popen(argv, cwd=self.directory(key), env=self.env,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  text=True, encoding="utf-8", errors="replace") as proc:
                try:
                    for line in proc.stdout:
                        f.write(line)
                        f.flush()
                        print(line.rstrip("\n"), flush=True)
                    code = proc.wait()
                except BaseException:
                    proc.terminate()
                    raise
        require(code == 0, f"Child exited with {code}; see {log}")
        output = log.read_text(encoding="utf-8")
        for marker in expected:
            require(marker in output, f"Expected proof result absent ({marker}); see {log}")
        print(f"  PASS {name} ({time.monotonic()-start:.1f}s)", flush=True)

    def handoff(self, earlier, later, selected):
        # Within a full run, the predecessor MUST have been verified. In a
        # diagnostic single-stage run this input is explicitly assumed.
        if earlier in selected:
            require(self.data["stages"][earlier]["status"] == "PASS",
                    f"Predecessor {earlier} not verified")
            fresh = self.directory(earlier) / "remaining.csv"
            target = self.directory(later) / "before.csv"
            require(fresh.read_bytes() == target.read_bytes(),
                    f"Regenerated handoff mismatch: {earlier} -> {later}")
            shutil.copyfile(fresh, target)
            print(f"  Regenerated handoff {earlier} -> {later} PASS", flush=True)
        else:
            print(f"  Partial run assumes archived input from stage {earlier}.", flush=True)

    def compare_reference(self, key, output):
        with ZipFile(self.paths[key]) as z:
            require((self.directory(key) / output).read_bytes() == z.read(output),
                    f"Regenerated file mismatch: {key}/{output}")
        print(f"  Regenerated {output} matches original certificate.", flush=True)

    def copy_faces(self, dest):
        for name, source in FACE_INPUTS.items():
            target = dest / name
            shutil.copyfile(source, target)
            require(sha256(target) == self.data["face_inputs_sha256"][name],
                    f"Interior source changed during replay: {name}")

    def shared_faces(self, key):
        self.copy_faces(self.directory(key))
        self.command(key, "faces", ["face_bound.py"],
                     ["PASS half-integer centres, 13 hand-proved intervals",
                      "PASS interior triangles 789 intervals, 413 edge projections, 363 joint rows",
                      "PASS shared 02a and 05 bound, 1916 direct intervals and 789 weighted rows"])
        self.data["face_outputs_sha256"][key] = sha256(self.directory(key) / "faces_05.csv")

    def run_stage(self, key, selected):
        title = ARCHIVED[key] if self.archived and key in ARCHIVED else STAGES[key]
        print(f"\n=== {key} | {title} ===", flush=True)
        start = time.monotonic()
        self.data["stages"][key] = {"status": "RUNNING"}
        self.write_receipt()
        if key == "03":
            check_smallest_radius()
        elif key == "08" and not self.archived:
            # The enlarged rectangle uses just the radius bounds, no residual CSV.
            if "07" in selected:
                require(self.data["stages"]["07"]["status"] == "PASS",
                        "Stage 07 radius bounds not verified")
            else:
                print("  Partial run assumes the radius bounds through stage 07.", flush=True)
            dest = self.directory(key)
            dest.mkdir()
            extract(self.paths["05"], dest / "base")
            for origin, name, target in (("07", "area.py", "area.py"),
                                         ("08", "scan.py", "scan.py")):
                with ZipFile(self.paths[origin]) as archive:
                    (dest / target).write_bytes(archive.read(name))
            for name, source in TRAPPED_INPUTS.items():
                copy = dest / name
                shutil.copyfile(source, copy)
                require(sha256(copy) == self.data["trapped_disc_sha256"][name],
                        f"Stage 08 source changed during replay: {name}")
            self.copy_faces(dest)
            self.command(key, "trapped", ["finish.py"],
                         ["PASS interior triangles 99 intervals, 47 edge projections, 52 joint rows",
                          "PASS one-disc bounds, 623 thresholds, 483 ordinary intervals",
                          "PASS strict rational density comparisons 16878",
                          "PASS independent interval sweep 29 bands, 17023 cells, 0 open",
                          "PASS trapped-disc exclusion: 200 <= R < 345, 25/2 <= r^2 < 196"])
            self.command(key, "crosscheck", ["crosscheck.py"],
                         ["PASS independent evaluation", "Minimum exact slack"])
            self.data["trapped_comparisons_sha256"] = sha256(dest / "comparisons.csv")
        else:
            dest = self.prepare(key)
            run = lambda name, args, expected=(): self.command(key, name, args, expected)
            if key == "01":
                run("replay", ["replay.py"], ["PASS  P >= 322 implies R > 75"])
            elif key in ("02a", "02b"):
                run("counts", ["replay.py", "counts"], [CRITICAL_MARK, "PASS ['counts']"])
                if key == "02a":
                    self.shared_faces(key)
            elif key == "05":
                run("branch", ["verify_branch.py"], [CRITICAL_MARK, "PASS additional checks"])
                if "02a" in selected:
                    require(self.data["stages"]["02a"]["status"] == "PASS",
                            "Shared 02a and 05 estimates missing")
                    print("  Reusing verified 02a wider interior bounds.", flush=True)
                    self.data["shared_faces_from"] = "02a"
                else:
                    self.shared_faces(key)
            elif key == "06":
                # Only the one-disc and area lemmas of the original reduction
                # are needed. The translated-disc count from 08 is independent
                # of that stage's hypotheses and is regenerated from scratch.
                extract(self.paths["05"], dest / "base")
                with ZipFile(self.paths["08"]) as archive:
                    (dest / "scan.py").write_bytes(archive.read("scan.py"))
                for source in REDUCTION_SOURCES:
                    copy = dest / source
                    shutil.copyfile(REDUCTION / source, copy)
                    require(sha256(copy) == self.data["radius_reduction_sha256"][source],
                            f"Stage 06 source changed during replay: {source}")
                self.copy_faces(dest)
                run("analytic", ["analytic.py"],
                    ["PASS one-disc rates, area exclusions and Q > 0.85 where used",
                     "PASS straight rows and clearance inputs",
                     "PASS eight-arc count below r^2 = 9.5",
                     "PASS interior triangles 84 intervals, 34 edge projections, 50 joint rows",
                     "PASS analytic reduction: 110 < R < 460, s < 1, 25/2 <= r^2 < 196"])
            elif key == "07":
                (dest / "remaining.csv").unlink()
                extract(self.paths["05"], dest / "base")
                with ZipFile(self.paths["08"]) as archive:
                    (dest / "scan.py").write_bytes(archive.read("scan.py"))
                for name, source in CHORD_INPUTS.items():
                    copy = dest / name
                    shutil.copyfile(source, copy)
                    require(sha256(copy) == self.data["chord_reduction_sha256"][name],
                            f"Stage 07 source changed during replay: {name}")
                self.copy_faces(dest)
                run("analytic", ["bridge.py"],
                    ["PASS ordinary area bound above R = 345",
                     "PASS interior triangles 16 intervals, 9 edge projections, 7 joint rows",
                     "PASS density comparisons 110 200",
                     "PASS density comparisons 250 255", "PASS chord indices",
                     "PASS independent sweep for 200 <= R < 345",
                     "PASS analytic stage 07: 200 < R < 345, 1303 conservative rectangles"])
                self.compare_reference(key, "remaining.csv")
            elif key in ("08", "09"):
                self.handoff({"08": "07", "09": "08"}[key], key, selected)
                (dest / "remaining.csv").unlink()
                mark = {"08": "PASS. Candidate radii restricted.",
                        "09": "PASS. The remaining intervals are necessary conditions only."}[key]
                run("replay", ["verify.py"], [mark])
                self.compare_reference(key, "remaining.csv")
                mark = {"08": "Audit passed using saved proof counts.",
                        "09": "Matched all grid cells in all 29 R bands."}[key]
                run("audit", ["audit.py"], [mark])
                # compare.py is a worked example/diagnostic in the weighted
                # report, and does not enter the subsequent theorem.
            elif key == "10":
                self.handoff("09", key, selected)
                for output in ("replayed.txt", "comparisons.csv", "Ritangle_global_audit.csv"):
                    (dest / output).unlink()
                run("replay", ["verify.py"],
                    ["Subtraction PASS. 109 starting boxes, 0 remain.",
                     "Mixed PASS 18 cases",
                     "Boundary PASS 295 rows",
                     "Cross-products PASS 9106 row and middle-bin pairs",
                     "Coverage PASS 23 bands 186153 cells, 0 open"])
                run("summary", ["summary_table.py"],
                    ["PASS. Angular estimates, rounding and seam checked.",
                     "Rows, comparisons and minimum slack 295 9106"])
                self.compare_reference(key, "comparisons.csv")
        if key in ("06", "07") or (key == "08" and not self.archived):
            self.data["face_outputs_sha256"][key] = sha256(dest / f"faces_{key}.csv")
        self.data["stages"][key] = {
            "status": "PASS", "seconds": round(time.monotonic()-start, 3)}
        self.write_receipt()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=None,
                        help="concurrent C++ checkers (default JOBS or up to 12)")
    parser.add_argument("--runs-dir", type=Path, default=ROOT / "Verification_Runs",
                        help="parent for fresh extracted archives, logs and receipt")
    parser.add_argument("--compiler", default=os.environ.get("CXX", "g++"),
                        help="C++ compiler executable")
    parser.add_argument("--check-ub", action="store_true",
                        help="enable undefined-behaviour traps for interior triangles and archived 10")
    parser.add_argument("--archived-tail", action="store_true",
                        help="replay historical 08-10 instead of the trapped-disc argument")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--list", action="store_true", help="list the replay plan")
    modes.add_argument("--preflight-only", action="store_true",
                       help="check inputs and toolchain only; no theorem claim")
    modes.add_argument("--only", nargs="+", choices=STAGES | ARCHIVED,
                       help="run specified stages in order; other hypotheses assumed")
    args = parser.parse_args()
    require(__debug__, "Run Python without -O or -OO.")
    require(sys.version_info >= (3, 10), "Python 3.10+ required.")
    archived = args.archived_tail or bool({"09", "10"}.intersection(args.only or []))
    plan = STAGES | ARCHIVED if archived else STAGES
    if archived:
        print("Using the archived 08-10 checks for the selected stages.", flush=True)
    selected = [key for key in plan if args.only is None or key in args.only]
    if args.list:
        for key in selected:
            print(key, plan[key])
        print("Stage 04's rationality lemma and pilot exclusions are unnecessary for the\n"
              "direct contradiction P >= L*. The six-site lemma supplies stage 03.")
        return 0
    jobs = args.jobs if args.jobs is not None else int(os.getenv("JOBS", min(12, os.cpu_count() or 1)))
    require(jobs > 0, "JOBS must be positive.")
    compiler = shutil.which(args.compiler)
    require(compiler, f"C++ compiler not found: {args.compiler}")
    env = os.environ.copy()
    env.pop("PYTHONOPTIMIZE", None)
    env.pop("CHECK_UB", None)
    env.update(JOBS=str(jobs), CXX=compiler, PYTHONUNBUFFERED="1",
               PYTHONDONTWRITEBYTECODE="1", PYTHONIOENCODING="utf-8")
    if args.check_ub:
        env["CHECK_UB"] = "1"
    paths = resolve_sources(archived)
    args.runs_dir.mkdir(parents=True, exist_ok=True)
    folder = Path(tempfile.mkdtemp(prefix=datetime.now().strftime("%Y%m%d-%H%M%S-"),
                                   dir=args.runs_dir.resolve()))
    print("Replay work directory:", folder, flush=True)
    replay = Replay(folder, paths, env, archived)
    try:
        replay.preflight()
        if args.preflight_only:
            replay.data["status"] = "PREFLIGHT_ONLY"
        else:
            for key in selected:
                replay.run_stage(key, selected)
            if args.only is not None:
                replay.data["status"] = "PARTIAL_PASS"
            else:
                require(all(replay.data["stages"][k]["status"] == "PASS" for k in plan),
                        "At least one required stage is missing")
                replay.data["status"] = "FULL_PASS"
        replay.write_receipt()
    except (Exception, KeyboardInterrupt) as exc:
        replay.data["status"] = "FAILED" if not isinstance(exc, KeyboardInterrupt) else "INTERRUPTED"
        replay.data["error"] = repr(exc)
        for info in replay.data["stages"].values():
            if info["status"] == "RUNNING":
                info["status"] = replay.data["status"]
        replay.write_receipt()
        raise
    print("\n" + replay.data["status"], flush=True)
    if replay.data["status"] == "FULL_PASS":
        print("All required computational checks passed for P < 30/(1-pi/(2*sqrt(3))),")
        print("conditional on the analytic argument and the soundness of the checkers.")
    else:
        print("This run makes no complete global-optimality claim.")
    print("Receipt:", folder / "receipt.json")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"Verification failed: {exc}", file=sys.stderr, flush=True)
        sys.exit(1)
