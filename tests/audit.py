"""Replay the proof in the Lean kernel and audit its theorem dependencies.
Run after lake build.
"""
import os
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
os.chdir(root)
permitted = {"propext", "Classical.choice", "Quot.sound"}
expected = ["OMAStatements.S_finance_berry_two_armed_bandit",
            "OMAReductions.R_finance_berry_two_armed_bandit_R3",
            "UniformTwo", "BerryB.Quantitative", "BerryB.Minimum", "BerryB.Integral",
            "BerryB.Success", "BerryB"]
modules = sorted(p.relative_to(root).with_suffix("").as_posix().replace("/", ".")
                 for p in root.rglob("*.lean") if ".lake" not in p.parts)
if set(expected) != set(modules):
    raise SystemExit(f"Unexpected or missing Lean files: {set(expected) ^ set(modules)}")
cmd = [] if sys.argv[1:] == ["--lean-path"] else ["lake", "env"]
for m in expected:
    text = (root / (m.replace(".", "/") + ".lean")).read_text("utf-8")
    bad = re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|run_tac|elab|extern|"
                    r"implemented_by|opaque|set_option|partial|macro|initialize|run_cmd)\b", text)
    if bad:
        raise SystemExit(f"Review {bad[0]!r} in {m}")
names = ["OMA.R_finance_berry_two_armed_bandit_R3.finite_range", "BerryTwo.good",
         "BerryUniform.Physical.charge2", "BerryUniform.uniform_two",
         "BerryUniform.small_at_contact", "BerryUniform.Track.streak", "BerryUniform.quantitative",
         "BerryUniform.gap_lower", "BerryUniform.tie_iff", "BerryUniform.reversal_test",
         "BerryUniform.full_iff_late", "BerryUniform.Minimum.sufficient",
         "BerryUniform.Integral.win_strict", "BerryUniform.Integral.descent",
         "BerryUniform.Integral.clipped", "BerryUniform.Integral.price",
         "BerryUniform.Integral.shared_le", "BerryUniform.Integral.compare_all",
         "BerryUniform.Integral.sufficient"]
subprocess.run(cmd + ["leanchecker", "-v", *expected], cwd=root, check=True)
print("Kernel replay of", len(modules), "modules passed.")
query = "import BerryB\n#print OMA.S_finance_berry_two_armed_bandit.ConjectureB\n#print BerryUniform.Late\n#print BerryUniform.Integral.OneWin\n#print BerryUniform.Minimum.Local\n" + "".join(f"#check @{n}\n#print axioms {n}\n" for n in names)
p = subprocess.run(cmd + ["lean", "-j1", "--stdin"], cwd=root, input=query.encode(),
                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
out = p.stdout.decode("utf-8", "replace")
print(out)
if p.returncode:
    raise SystemExit(p.returncode)
seen = {n: {d.strip() for d in deps.split(",") if d.strip()}
        for n, deps in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", out, re.M)}
seen.update({n: set() for n in re.findall(r"^'([^']+)' does not depend on any axioms", out, re.M)})
if set(seen) != set(names) or any(d - permitted for d in seen.values()):
    raise SystemExit("Unexpected axiom or missing theorem")
print(len(names), "theorems use only", ", ".join(sorted(permitted)))
