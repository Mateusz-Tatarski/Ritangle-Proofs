"""Compile the centre certificates with bounded parallelism and per-file logs."""
import concurrent.futures
from datetime import datetime
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "GlobalOptimality" / "PackedGamma"
BUILD = ROOT / ".lake" / "build" / "lib" / "lean"
TARGET = BUILD / "GlobalOptimality" / "PackedGamma"
LOG = ROOT / ".lake" / "build" / "logs" / "packed-gamma"
TARGET.mkdir(parents=True, exist_ok=True)
LOG.mkdir(parents=True, exist_ok=True)
LEAN = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.37.0" / "bin" / "lean.exe"
ENV = os.environ.copy()
ENV["LEAN_PATH"] = os.pathsep.join(
    [str(p / ".lake" / "build" / "lib" / "lean")
     for p in (ROOT / ".lake" / "packages").iterdir() if p.is_dir()] + [str(BUILD)]
)

def report(message):
    line = datetime.now().isoformat(timespec="seconds") + " " + message
    print(line, flush=True)
    with (LOG / "progress.log").open("a", encoding="utf-8") as out:
        out.write(line + "\n")

def compile_file(path):
    output = TARGET / (path.stem + ".olean")
    log = LOG / (path.stem + ".log")
    if output.exists() and output.stat().st_mtime >= path.stat().st_mtime:
        return True
    report("start " + path.stem)
    start = time.monotonic()
    with log.open("w", encoding="utf-8") as out:
        result = subprocess.run([str(LEAN), "-j1", "-o", str(output), str(path)],
                                cwd=ROOT, env=ENV, stdout=out, stderr=subprocess.STDOUT)
        elapsed = time.monotonic() - start
        out.write(f"\nexit={result.returncode} seconds={elapsed:.2f}\n")
    report(f"finish {path.stem} exit={result.returncode} seconds={elapsed:.2f}")
    return result.returncode == 0

def main():
    workers = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    rows = sorted(SOURCE.glob("Row*.lean"), key=lambda p: (p.stem[-2:], p.stem))
    report(f"checking {len(rows)} groups, {workers} workers")
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        passed = list(pool.map(compile_file, rows))
    if not all(passed):
        report(f"failed {passed.count(False)} groups")
        return 1
    for band in sorted(SOURCE.glob("Band*.lean")):
        if not compile_file(band):
            return 1
    report("all checks passed")
    return 0

if __name__ == "__main__":
    sys.exit(main())
