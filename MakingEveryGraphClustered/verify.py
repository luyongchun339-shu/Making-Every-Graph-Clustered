"""Rebuild the two project libraries, audit axioms, and run two finite examples."""
from argparse import ArgumentParser
from pathlib import Path
import os
import subprocess

ROOT = Path(__file__).resolve().parent


def check_imports():
    """Ensure the audit imports all Lean modules shipped under both proof directories."""
    sources = {p.with_suffix("").relative_to(ROOT).as_posix().replace("/", "."): p
               for name in ("Clustered", "ClusterAnalysis")
               for p in [ROOT / f"{name}.lean", *(ROOT / name).rglob("*.lean")]}
    order = []
    seen = set()
    def visit(name):
        if name in seen:
            return
        seen.add(name)
        for line in sources[name].read_text(encoding="utf-8").splitlines():
            if line.startswith("import "):
                for mod in line.split()[1:]:
                    if mod in sources:
                        visit(mod)
        order.append(name)

    visit("ClusterAnalysis")
    missing = sorted(sources.keys() - seen)
    if missing:
        raise SystemExit(f"Project modules unreachable from the audit: {missing}")
    print(f"All {len(sources)} project modules are reachable from the audit.", flush=True)
    return order


def run(*command):
    print("+ " + " ".join(command), flush=True)
    subprocess.run(command, cwd=ROOT, check=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--kernel-replay", action="store_true",
                        help="also replay each project's compiled declarations in the Lean kernel")
    args = parser.parse_args()
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    modules = check_imports()
    run("lake", "env", "lean", "--version")
    run("lake", "build")
    run("lake", "env", "lean", "Audit.lean")
    run("lake", "env", "lean", "--run", "Example.lean")
    if args.kernel_replay:
        run("lake", "env", "lean", "--run", "Replay.lean", *modules)
