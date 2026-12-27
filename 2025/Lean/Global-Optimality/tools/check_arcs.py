"""Compile the independent arithmetic proofs one file at a time."""
from pathlib import Path
import subprocess
import sys
import os
from datetime import datetime

root = Path(__file__).resolve().parents[1]
source = root / "GlobalOptimality" / "ArcChecks"
target = root / ".lake/build/lib/lean/GlobalOptimality/ArcChecks"
logs = root / ".lake/build/logs/arc-checks"
for folder in (target, logs):
    folder.mkdir(exist_ok=True, parents=True)

def log(msg):
    with (logs / "progress.log").open("a") as stream:
        print(datetime.now().isoformat(timespec="seconds"), msg, file=stream)

def compile_file(name):
    path = source / (name + ".lean")
    output = target / (name + ".olean")
    if output.exists() and output.stat().st_mtime > path.stat().st_mtime:
        return
    log("start " + name)
    with (logs / (name + ".log")).open("w") as stream:
        sub = subprocess.run([sys.argv[1], "-j", "1", "-o", str(output), str(path)],
                             cwd=root, stdout=stream, stderr=subprocess.STDOUT)
    log(f"finish {name} exit={sub.returncode}")
    if sub.returncode:
        sys.exit(sub.returncode)

for band in [75, 85, 110, 150, 200, 250, 900]:
    for first in range(0, 256, 16):
        compile_file(f"B{band}_{first:03d}")
    compile_file(f"Band{band}")
compile_file("All")
