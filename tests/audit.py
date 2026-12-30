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
            "BerryB.Base", "UniformTwo", "BerryB.Quantitative", "BerryB.Minimum", "BerryB.Integral",
            "BerryB.Success", "BerryB.ContactRatio", "BerryB.Contact",
            "BerryB.ShiftPotential", "BerryB.ShiftBudget", "BerryB.ShiftCross",
            "BerryB.ShiftHistory", "BerryB.ShiftCoupling", "BerryB.ShiftBonus",
            "BerryB.Payment", "BerryB.Critical", "BerryB.Fractional", "BerryB"]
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
         "BerryUniform.Integral.sufficient",
         "BerryUniform.Contact.adjacent_time", "BerryUniform.Contact.adjacent_zero",
         "BerryUniform.Contact.double", "BerryUniform.Contact.descent",
         "BerryUniform.Contact.inactive", "BerryUniform.Shift.initial",
         "BerryUniform.Shift.reserve", "BerryUniform.Shift.short_one",
         "BerryUniform.Shift.short_two", "BerryUniform.Shift.Pair.apart",
         "BerryUniform.Shift.dropped", "BerryUniform.Shift.compare",
         "BerryUniform.Shift.extended", "BerryUniform.Shift.coordinate",
         "BerryUniform.Shift.streak", "BerryUniform.Shift.gap_lower",
         "BerryUniform.Shift.tie_iff", "BerryUniform.Shift.payment_bound",
         "BerryUniform.Shift.payment", "BerryUniform.bonus_nonneg",
         "BerryUniform.Contact.parent", "BerryUniform.critical_step",
         "BerryUniform.full_of_critical", "BerryUniform.full_iff_critical",
         "BerryUniform.Fractional.one_eq", "BerryUniform.Fractional.every_fraction",
         "BerryUniform.Fractional.Data.tied_above", "BerryUniform.Fractional.Data.right_open",
         "BerryUniform.Fractional.every_fraction_arms"]
subprocess.run(cmd + ["leanchecker", "-v", *expected], cwd=root, check=True)
print("Kernel replay of", len(modules), "modules passed.")
query = "import BerryB\n#print OMA.S_finance_berry_two_armed_bandit.ConjectureB\n#print BerryUniform.Late\n#print BerryUniform.Integral.OneWin\n#print BerryUniform.Minimum.Local\n#print BerryUniform.Contact.Below\n#print BerryUniform.Shift.Budget\n#print BerryUniform.Shift.Drop\n#print BerryUniform.Shift.Payment\n#print BerryUniform.Critical\n#print BerryUniform.Fractional.trial\n" + "".join(f"#check @{n}\n#print axioms {n}\n" for n in names)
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
