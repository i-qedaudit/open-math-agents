#!/usr/bin/env python3
"""Rebuild and kernel-check the Ravsky proofs using a pinned formal-conjectures checkout.

Run python3 research/check_ravsky.py after the setup in VERIFY.md. An optional
argument gives the path to an existing formal-conjectures checkout.
"""

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
FORMAL_REV = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"
PEER = "Erdos1100.erdos_1100.variants.normal_order.R1"
MODULES = ("RavskyWindows", "RavskyRows", "RavskyMoments", "RavskyCounts", "RavskyDensity",
           "RavskyExtremes", "RavskyExceptions")
RESULTS = (
    "RavskyWindows.d_le_iff",
    "RavskyWindows.bad_iff",
    "RavskyWindows.finite_test",
    "RavskyWindows.block_of_large_factors",
    "RavskyWindows.d_ge_of_large_factors",
    "RavskyRows.progression_hits",
    "RavskyRows.row_cover",
    "RavskyRows.large_prime_row",
    "RavskyMoments.fourth_moment",
    "RavskyMoments.exceptional_bound",
    "Mass377.natMertens",
    "RavskyCounts.L_atTop",
    "RavskyCounts.primes_sparse",
    "RavskyCounts.mass_approx",
    "RavskyCounts.omega_upper",
    "RavskyCounts.count_le_large",
    "RavskyDensity.normal_order_rate",
    "RavskyDensity.normal_order",
    "RavskyExtremes.d_le_pred",
    "RavskyExtremes.one_le_d",
    "RavskyExtremes.d_eq_one_iff",
    "RavskyExtremes.pointwise_upper",
    "RavskyExceptions.bounded_witness",
    "RavskyExceptions.exceptional_large",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check_revision(checkout, expected):
    actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=checkout, text=True).strip()
    if actual != expected:
        raise SystemExit(f"{checkout} is at {actual}. This proof was checked at {expected}.")


def main():
    if len(sys.argv) > 2:
        raise SystemExit("Usage: python3 research/check_ravsky.py [formal-conjectures-directory]")
    formal = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else ROOT / ".oma/formal-conjectures"
    check_revision(formal, FORMAL_REV)
    check_revision(formal / ".lake/packages/mathlib", MATHLIB_REV)
    lake = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")
    subprocess.run([lake, "build", "+FormalConjectures.ErdosProblems.«1100»"], cwd=formal, check=True)
    query = "import json, os, shutil; print(json.dumps([os.environ['LEAN_PATH'], shutil.which('lean'), shutil.which('leanchecker')]))"
    search_path, lean, checker = json.loads(subprocess.check_output(
        [lake, "env", sys.executable, "-c", query], cwd=formal, text=True))
    sources = [
        ("statements/mse-447334.lean", "OMAStatements/S_mse_447334"),
        (f"reductions/{PEER}.lean", "OMAReductions/R_" + PEER.replace(".", "_")),
        (f"proofs/{PEER}.H4.lean", f"proofs/{PEER}.H4"),
        *((f"research/{name}.lean", name) for name in MODULES),
    ]
    with tempfile.TemporaryDirectory(prefix="ravsky-lean-") as tmp:
        output = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + search_path,
                   PATH=str(Path(lean).parent) + os.pathsep + os.environ["PATH"])
        for source, module in sources:
            filename = output / (module + ".lean")
            filename.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / source, filename)
            print(f"Compiling {source}", flush=True)
            subprocess.run([lean, "-R", tmp, "-o", filename.with_suffix(".olean"), filename],
                           cwd=formal, env=env, check=True)
        audit = output / "Audit.lean"
        audit.write_text("import RavskyExceptions\n/-! Axiom audit of the coprime approximation theorems. -/\n"
                         + "".join(f"#print axioms {name}\n" for name in RESULTS))
        rows = subprocess.check_output([lean, "--json", audit], cwd=formal, env=env, text=True)
        seen = set()
        for row in rows.splitlines():
            message = json.loads(row)
            match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", message.get("data", ""))
            if match:
                name, axioms = match.groups()
                used = set(axioms.split(", ")) if axioms else set()
                if used - ALLOWED:
                    raise SystemExit(f"{name} uses extra axioms {sorted(used - ALLOWED)}")
                seen.add(name)
                print(f"{name} uses {axioms}", flush=True)
        if seen != set(RESULTS):
            raise SystemExit(f"Missing axiom reports {sorted(set(RESULTS) - seen)}")
        for module in MODULES:
            print(f"Replaying {module}", flush=True)
            subprocess.run([checker, module], cwd=formal, env=env, check=True)


if __name__ == "__main__":
    main()
