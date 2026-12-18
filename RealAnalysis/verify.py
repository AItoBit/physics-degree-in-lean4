from pathlib import Path
import re

source = Path("RealAnalysis.lean").read_text(encoding="utf8")
if re.search(r"\b(sorry|sorryAx|axiom|admit|unsafe|native_decide)\b", source):
    raise ValueError("Disallowed declaration or proof")
expected = sorted(re.findall(r"^theorem (\w+)", source, re.M))
reports = re.findall(
    r"^'PhysicsDegree\.RealAnalysis\.(\w+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$",
    Path("audit.log").read_text(encoding="utf8"), re.M)
if not expected or sorted(n for n, _ in reports) != expected:
    raise ValueError("The audit does not match the declarations")
for name, deps in reports:
    for ax in filter(None, map(str.strip, deps.split(","))):
        if ax not in {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError((name, ax))
print(f"Verified {len(expected)} real analysis theorems")
