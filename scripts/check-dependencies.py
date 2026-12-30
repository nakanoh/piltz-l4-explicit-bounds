"""Require a result for every export and reject any other kernel dependency."""
import sys
import re
import json
from pathlib import Path

names = ['PiltzL4.' + n for n in re.findall(r'^theorem (\w+)', Path('Solution.lean').read_text(), re.M)]
results = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", Path(sys.argv[1]).read_text(), re.M)
allowed = set(json.loads(Path('comparator.json').read_text())['permitted_axioms'])
if [k for k, v in results] != names or any(set(v.split(', ')) - allowed for k,v in results):
    raise SystemExit('FAIL missing result or unexpected kernel dependency')
print('PASS printed=' + str(len(names)) + ' additional_dependencies=0')
