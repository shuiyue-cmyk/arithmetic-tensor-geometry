"""Re-elaborate the paper and audit every named theorem's global dependencies."""
from pathlib import Path
import subprocess
import re
import sys

source, = Path(".").glob("*.lean")
code = source.read_text(encoding="utf-8")
if re.search(r"\b(sorry|admit|axiom|native_decide)\b", code):
    sys.exit("Found an unapproved declaration or proof shortcut")
names = re.findall(r"^(?:theorem|lemma)\s+(\w+)", code, re.M)
checks = re.findall(r"^#print axioms (\w+)", code, re.M)
if not names or sorted(names) != sorted(checks):
    sys.exit(f"Check #print axioms coverage for {names}")
run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", source.name],
                     stdout=subprocess.PIPE, encoding="utf-8")
print(run.stdout)
run.check_returncode()
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in names:
    m = re.search(r"'(?:\w+\.)*" + name +
                  r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", run.stdout)
    if not m or (m[1] and set(re.split(r",\s*", m[1])) - allowed):
        sys.exit(f"Missing or unexpected dependency report for {name}")
print(f"Verified {len(names)} declarations.")

