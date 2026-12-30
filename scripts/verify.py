"""Check tracked sources, project metadata and the comparator manifest."""
from pathlib import Path
import json
import re
import subprocess
import yaml


def require(ok, what):
    if not ok:
        raise SystemExit("FAIL " + what)
    print("PASS " + what)


meta = Path("formalization.yaml")
require(meta.is_file() and not meta.is_symlink(), "regular formalization.yaml")
data = yaml.safe_load(meta.read_text())
p = data["project"]
lic = Path("LICENSE").read_text()
require(data["version"] == "v0.4", 'version == "v0.4"')
require(data["project"]["authors"] == ["Hirofumi Nakano"], 'authors == ["Hirofumi Nakano"]')
require(data["project"]["responsible_maintainers"] == ["Hirofumi Nakano"],
        'responsible_maintainers == ["Hirofumi Nakano"]')
require("なかの" not in Path("README.md").read_text(), "README excluded name count=0")
require("Copyright 2026 Hirofumi Nakano" in lic and "[yyyy]" not in lic,
        "LICENSE Copyright 2026 Hirofumi Nakano and no year placeholder")
print("metadata_5=5/5")
require(p["repository"] == data["repository"]["url"] ==
        "https://github.com/nakanoh/piltz-l4-explicit-bounds", "repository URL")
s = data["sources"][0]
require(s["commit"] == "d3dbc6f0a6e87ee69238d653b045db30ca5a6c63"
        and s["path"] == "FormalConjectures/Wikipedia/PiltzDivisorProblem.lean"
        and s["url"] == s["repository"] + "/blob/" + s["commit"] + "/" + s["path"],
        "pinned upstream path")
config = json.loads(Path("comparator.json").read_text())
f = data["formalization"]
require(config == dict(challenge_module="Challenge", solution_module="Solution",
                       theorem_names=[x["declaration"] for x in data["status"]["main_results"]],
                       permitted_axioms=["propext", "Quot.sound", "Classical.choice"]),
        "comparator keys=4 targets=9 allowed axioms=3")
def exported(filename):
    section = Path(filename).read_text().split("namespace PiltzL4\n", 1)[1]
    return ["PiltzL4." + n for n in re.findall(r"^theorem (\w+)",section,re.M)]


challenge = exported("Challenge.lean")
solution = exported("Solution.lean")
require(len(challenge) == 9 and challenge == config["theorem_names"]
        and set(challenge) <= set(solution), "compared declarations")
require(len(solution) == 19 and solution == f["unconditional_results"] + list(f["analytic_inputs"]),
        "Solution declarations=19")
require(all(dep.startswith("Mathlib.") for dep in re.findall(
    r"^(?:public )?import (.+)", Path("Challenge.lean").read_text(), re.M)), "standalone reference")
require("nakanoh" not in lic and "なかの" not in lic and "[name of copyright owner]" not in lic,
        "license attribution")
if Path(".git").exists():
    identity = "Hirofumi Nakano <548145+" + "nakanoh" + chr(64) + "users.noreply.github.com>"
    actual = subprocess.check_output(["git", "log", "--format=%an <%ae>%n%cn <%ce>"],text=True).splitlines()
    require(bool(actual) and all(line == identity for line in actual), "author and committer history")
wf = Path(".github/workflows/verify.yml").read_text()
require(all(fragment not in wf for fragment in
        ("--inadvisably-" + "no-sandbox", "||" + " true", "continue-on-error: " + "true", "SHA256SUMS"))
        and "lake comparator" in wf and "apparmor_parser -r" in wf, "workflow gates")
require(not re.search(r'allowNonModules\s*=\s*true', Path("lakefile.toml").read_text()),
        "module enforcement")
if Path(".git").exists():
    paths = [Path(v) for v in subprocess.check_output(["git","ls-files","-z"]).decode().split("\0") if v]
else:
    paths = [Path(line[66:]) for line in Path("SHA256SUMS").read_text().splitlines()]
require(all(q.is_file() and not q.is_symlink() for q in paths), "regular files only")
forbidden = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b")
files = [q for q in paths if q.suffix == ".lean"]
lines = size = 0
for q in files:
    raw = q.read_bytes()
    n = len(raw.splitlines())
    if raw.splitlines()[0] != b"module" or n > 10000 or forbidden.search(raw.decode()):
        raise SystemExit(f"FAIL {q}")
    if q.name == "Challenge.lean":
        require(n <= 1000 and len(raw) <= 102400, f"Challenge.lean lines={n} bytes={len(raw)}")
    lines += n
    size += len(raw)
print(f"modules={len(files)} lines={lines} bytes={size} forbidden_tokens=0")
leak = re.compile(rb"(?:/(?:working_dir|workspace|mnt|home|tmp|root|Users|private)/|"
                  rb"gh[pousr]_[0-9A-Za-z_]{20,}|github_pat_[A-Za-z0-9_]{20,}|"
                  rb"BEGIN [^-\n]*PRIVATE KEY|[\w.+-]+@[\w.-]+\.[a-zA-Z]{2,}\b|"
                  rb"https?://[^/ \n]*palomar[^/ \n]*/(?:[^ \n]*/)?submi\w+)")
require(all(not leak.search(q.read_bytes()) for q in paths), "local_paths_secrets_emails_private_links=0")
