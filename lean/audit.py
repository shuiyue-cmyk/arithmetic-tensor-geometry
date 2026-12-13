"""Check all Lean modules and audit all explicitly named theorems and lemmas."""
from pathlib import Path
import argparse
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
MODULES = ("Stabilizer", "Rigidity", "Catalysis", "Sectors",
           "Central", "Arc", "Robust", "Blocks", "Dyadic", "Networks", "Certificates", "Transfer")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def audit(module):
    source = ROOT / (module + ".lean")
    code = source.read_text(encoding="utf-8")
    if re.search(r"\b(sorry|admit|axiom|native_decide)\b", code):
        sys.exit(f"{module}: found an unapproved declaration or proof shortcut")
    names = re.findall(r"^(?:theorem|lemma)\s+(\w+)", code, re.M)
    checks = re.findall(r"^#print axioms (\w+)", code, re.M)
    if not names or sorted(names) != sorted(checks):
        sys.exit(f"{module}: check #print axioms coverage")
    run = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", source.name],
        cwd=ROOT, stdout=subprocess.PIPE, encoding="utf-8"
    )
    print(run.stdout, flush=True)
    run.check_returncode()
    for name in names:
        m = re.search(
            rf"'{module}\.{name}' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
            run.stdout,
        )
        if not m or (m[1] and set(re.split(r",\s*", m[1])) - ALLOWED):
            sys.exit(f"Missing or unexpected dependency report for {module}.{name}")
    print(f"{module}: verified {len(names)} declarations.", flush=True)
    return len(names)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", nargs="?", choices=MODULES, help="default: all modules")
    module = parser.parse_args().module
    if not module:
        files = {p.stem for p in ROOT.glob("*.lean")}
        if files != set(MODULES):
            sys.exit(f"Update the module list to match {sorted(files)}")
    total = sum(audit(name) for name in ((module,) if module else MODULES))
    print(f"Total: {total} verified declarations.")
