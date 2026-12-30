"""Optional online comparison against pinned public sources. Reads data only."""
from hashlib import sha256
from pathlib import Path
import re
from urllib.request import urlopen


root = Path(__file__).resolve().parents[1]
repo = "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/"
upstream = "0da719936bfebac71be30b726121552f7dc031c0"
reduction = "314b7714337ee84a8fd99f899c45999ed5bbba4e"
name = "finance-berry-two-armed-bandit"


def fetch(rev, path, digest):
    url = repo+rev+"/"+path
    with urlopen(url, timeout=60) as f:
        data = f.read()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Digest mismatch at {url}")
    return data.decode("utf-8").replace("\r\n","\n")


def compare(path, expected):
    local = (root/path).read_text(encoding="utf-8")
    if local.strip() != expected.strip():
        raise ValueError(f"Unexpected changes in {path}")
    print(path, "matches with the documented changes.")


original = fetch(upstream, "statements/"+name+".lean",
                 "f9c83d617964940be1e7c79699baa28348f6e3317130786aac390ba0bf82a9fd")
s = original.replace("import Mathlib\n", "import Mathlib\n\n-- Edited for the standalone proof. The full conjecture is a proposition.\n", 1)
s = s.replace("theorem main : ∀", "def ConjectureB : Prop := ∀", 1)
s = s.replace(" := by\n  sorry\n", "\n", 1)
compare("OMAStatements/S_finance_berry_two_armed_bandit.lean", s)

r = fetch(upstream, "reductions/"+name+".R3.lean",
          "314ea61068925323a69408d4ea2aecc91c8ef8332b551e96bfede3c04a432e56")
r = r.split("\ntheorem main :",1)[0].rstrip()+"\n\nend OMA.R_finance_berry_two_armed_bandit_R3"
r = r.replace("-- Credit:", "-- Edited for the standalone proof. The final reduction theorem is omitted.\n-- Credit:")
compare("OMAReductions/R_finance_berry_two_armed_bandit_R3.lean", r)

s = fetch(reduction, "reductions/"+name+".R3.H2.R1.H2.R3.lean",
          "e69545fc2046bdfda9f352e0908fc0a8a502ce0756213ae6dd3c9820bdfd270b")
def body(text, identifier):
    return re.search("def "+identifier+r" : Prop :=\n(.*?)\n\n",text,re.S).group(1)
if body(s,"H3") != body((root/"BerryB.lean").read_text(encoding="utf-8"),"Late"):
    raise ValueError("The propositions H3 and Late differ")
print("Late matches the text of H3 in the pinned PR.")
if body(s,"H2") != body((root/"BerryB/Payment.lean").read_text(encoding="utf-8"),"Payment"):
    raise ValueError("The propositions H2 and Payment differ")
print("Payment matches the text of H2 in the pinned PR.")
