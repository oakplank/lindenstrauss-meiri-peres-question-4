"""Compile the paper\'s Lean modules in a fresh temporary directory."""

import os
import argparse
from contextlib import redirect_stdout, nullcontext
from datetime import datetime, timezone
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
SUITES = {'lmp-full': [
    'Digits', 'LmpWords', 'LmpDimension', 'LmpSums', 'LmpAlphabet', 'LmpBlocks',
    'LmpShift', 'LmpJoin', 'LmpLevels', 'LmpExact', 'LmpHead', 'LmpRows',
    'LmpParameters', 'LmpCircle', 'LmpFamily', 'LmpQuestion',
]}

def build(modules, output):
    env = os.environ.copy()
    env["LEAN_PATH"] = str(output) + os.pathsep + env["LEAN_PATH"]
    for module in modules:
        print(f"Checking {module}", flush=True)
        source = ROOT / f"{module}.lean"
        run = subprocess.run(
            ["lean", f"--root={source.parent}", "-o", str(output / f"{module}.olean"),
             str(source)],
            env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            text=True, encoding="utf-8", errors="replace",
        )
        print(run.stdout, end="", flush=True)
        if (run.returncode or "warning:" in run.stdout or "sorryAx" in run.stdout
                or any(set(a.strip() for a in line.split("depends on axioms: [", 1)[1]
                           .removesuffix("]").split(",")) -
                       {"propext", "choice", "Classical.choice", "Quot.sound"}
                       for line in run.stdout.splitlines() if "depends on axioms: [" in line)):
            raise SystemExit(run.returncode or 1)

    if modules == SUITES["lmp-full"]:
        print("Replaying the compiled LmpQuestion module with leanchecker.", flush=True)
        replay = subprocess.run(
            ["leanchecker", "-v", "LmpQuestion"], env=env,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            text=True, encoding="utf-8", errors="replace",
        )
        print(replay.stdout, end="", flush=True)
        replay.check_returncode()


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--log", type=Path)
    parser.add_argument("--suite", choices=SUITES, default='lmp-full')
    parser.add_argument("modules", nargs="*")
    args = parser.parse_args()
    with (args.log.open("w", encoding="utf-8") if args.log else nullcontext(sys.stdout)) as log:
        with redirect_stdout(log):
            print(datetime.now(timezone.utc).isoformat())
            print(subprocess.check_output(["lean", "--version"], text=True).strip())
            if args.modules:
                build(args.modules, ROOT)
            else:
                with TemporaryDirectory(prefix="cantor-digit-proof-") as cache:
                    build(SUITES[args.suite], Path(cache))
                print("Fresh proof replay passed.")
            print(datetime.now(timezone.utc).isoformat())
