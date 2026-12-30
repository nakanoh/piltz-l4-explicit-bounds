"""Print each configured signature and all open inputs and both discharged zeta estimates."""
import json
from pathlib import Path
print("module\nimport Solution")
for n in json.loads(Path("comparator.json").read_text())["theorem_names"]:
    print("#check",n)
    print("#print axioms",n)
for n in "Coeffs SmallZeta ZetaFourth LargeInput HyperbolaInputs PoleBound FinitePerron ZetaSixth".split():
    print("#print Explicit."+n)
