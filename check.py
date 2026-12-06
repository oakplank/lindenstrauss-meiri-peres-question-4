"""Rebuild the two Q4 declarations from the frozen sources with pinned mathlib."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys


PROOF = Path(__file__).resolve().with_name("proof")
REQUIRED = {
    "CantorTransfers.LMP.lmp_question_four",
    "CantorTransfers.LMP.lmp_uniform_sharpness",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib-project", type=Path,
                        help="reuse an existing Lake dependency cache with the same locks")
    parser.add_argument("--log", type=Path, help="save the compiler transcript")
    args = parser.parse_args()

    manifest = (PROOF / "SHA256SUMS").read_text(encoding="ascii").splitlines()
    for entry in manifest:
        digest, name = entry.split("  ", 1)
        if sha256((PROOF / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Source hash mismatch for {name}")
    project = args.mathlib_project.resolve() if args.mathlib_project else PROOF
    lock = "lake-manifest.json"
    if (project / "lean-toolchain").read_text().strip() != (PROOF / "lean-toolchain").read_text().strip():
        raise SystemExit("The Lean toolchain differs from the package lock.")
    if json.loads((project / lock).read_bytes())["packages"] != json.loads((PROOF / lock).read_bytes())["packages"]:
        raise SystemExit("The dependency revisions differ from the package lock.")
    if not args.mathlib_project:
        imports = set()
        for source in PROOF.glob("*.lean"):
            imports.update(re.findall(r"^import (Mathlib(?:\.[\w.]+)?)$", source.read_text(encoding="utf-8"), re.M))
        subprocess.run(["lake", "exe", "cache", "get", *sorted(imports)], cwd=project, check=True)

    sources = {source.stem for source in PROOF.glob("*.lean")}
    print(f"Checking {len(sources)} Lean sources in a fresh output directory.", flush=True)
    command = ["lake", "env", sys.executable, "-X", "utf8", str(PROOF / "replay-lean.py"),
               "--suite", "lmp-full"]
    run = subprocess.run(command, cwd=project, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         encoding="utf-8", errors="replace")
    if args.log:
        args.log.write_text(run.stdout, encoding="utf-8")
    print(run.stdout, end="")
    if run.returncode:
        raise SystemExit(run.returncode)
    reports = dict(re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", run.stdout, re.M))
    modules = re.findall(r"^Checking (\w+)$", run.stdout, re.M)
    if len(modules) != len(sources) or set(modules) != sources or not REQUIRED <= reports.keys():
        raise SystemExit("The replay did not cover the required modules and declarations.")
    if "Fresh proof replay passed." not in run.stdout:
        raise SystemExit("Missing completion message.")
    print(f"Question 4 verified from source. {len(reports)} distinct axiom reports.")


if __name__ == "__main__":
    main()
