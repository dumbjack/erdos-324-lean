import re, sys
from pathlib import Path
text = Path(sys.argv[1]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in ("JSP000270.Round20.erdos324", "JSP000270.Round20.erdos324_target"):
    match = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", text)
    if not match:
        raise SystemExit("Missing axiom audit for " + name)
    found = {x.strip() for x in match.group(1).split(",") if x.strip()}
    if found - allowed:
        raise SystemExit(f"Unexpected axioms for {name}: {found - allowed}")
    print(f"{name}: standard axioms only: {sorted(found)}")
