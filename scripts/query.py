"""Print each configured signature and all open inputs and both discharged zeta estimates."""
import re
from pathlib import Path
print("module\nimport Solution")
for name in re.findall(r"^theorem (\w+)",Path("Solution.lean").read_text(),re.M):
    n = "PiltzL4." + name
    print("#check",n)
    print("#print axioms",n)
for n in "Coeffs SmallZeta ZetaFourth LargeInput HyperbolaInputs PoleBound FinitePerron ZetaSixth".split():
    print("#print Explicit."+n)
