"""Run in a pinned Plasma AI 'lake env' with the upstream imports built.
See README.md. Python 3.10 or newer. No external Python packages.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import shutil
import argparse

options = argparse.ArgumentParser(description="Check totient height proofs")
options.add_argument("--full", action="store_true",
                     help="Require the upstream Solution module and verify the LTS theorem")
args = options.parse_args()

here = Path(__file__).resolve().parent
env = os.environ.copy()
lean = shutil.which("lean")
if not lean:
    raise SystemExit("lean is missing from PATH")
version = subprocess.check_output([lean, "--version"], text=True)
print(version.strip(), flush=True)
if "4.35.0-rc3" not in version:
    raise SystemExit("Use Lean 4.35.0-rc3 in the pinned Plasma AI checkout")

# Keep the dependency paths meaningful even when the working directory changes.
paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
targets = [
    "WeightBase", "Bounds", "Smooth", "Moment", "Upper", "Exceptional",
    "Endpoints", "Dilation", "Variance", "Bridge", "Alpha", "PNT435", "FromRate", "Stronger",
]
if args.full:
    targets.append("BalBhatnagar")
with TemporaryDirectory(prefix="shapiro-") as tmp:
    env["LEAN_PATH"] = os.pathsep.join([tmp] + paths)
    for name in targets:
        print("Checking", name, flush=True)
        result = subprocess.run(
            [lean, "-j2", "-DautoImplicit=false", "-o", str(Path(tmp) / (name + ".olean")),
             name + ".lean"],
            cwd=here, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            text=True, encoding="utf-8", errors="replace",
        )
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        if name == "BalBhatnagar":
            standard = "[propext, Classical.choice, Quot.sound]"
            for theorem in ["Erdos408.normal_order_rate", "OMA.S_arxiv_1903_09619.main"]:
                line = f"'{theorem}' depends on axioms: {standard}"
                if line not in result.stdout.splitlines():
                    raise SystemExit("Missing or unexpected axiom report for " + theorem)
        for line in result.stdout.splitlines():
            if "depends on axioms:" in line and not line.endswith(
                "[propext, Classical.choice, Quot.sound]"
            ):
                raise SystemExit("Unexpected axiom list in " + name)
        if "sorryAx" in result.stdout or "declaration uses " + chr(96) + "sorry" in result.stdout:
            raise SystemExit("Incomplete proof in " + name)
print("Replay succeeded.")
