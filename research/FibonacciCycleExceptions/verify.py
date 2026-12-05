"""Rebuild the spectral proof and replay the Lean kernel in a fresh directory."""
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import copy2, which
import os
import re
import subprocess
import sys

sys.dont_write_bytecode = True
from import_source import extract

source = Path(__file__).resolve().parent
modules = [
    "CycleArithmetic", "CycleTiles", "CycleCones", "CycleDenominators",
    "CycleRealBounds", "CycleFinite", "CycleBounds", "RealConjugates",
    "CycleSpectralModel", "CycleClassification", "CycleRangeCertificate",
    "CycleRangeProof", "CycleThrough8000", "CycleFirstMultiples",
]
if len(sys.argv) < 2 or sys.argv[1] != "--inside":
    project = Path(sys.argv[1] if len(sys.argv) > 1 else ".").resolve()
    repo = Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else source.parent.parent
    env = dict(os.environ)
    if not which("lake"):
        env["PATH"] = str(Path.home()/".elan"/"bin") + os.pathsep + env.get("PATH", "")
    subprocess.run(["lake", "env", sys.executable, "-B", str(Path(__file__).resolve()),
                    "--inside", str(repo)], cwd=project, env=env, check=True)
    raise SystemExit

def public_names(code):
    namespaces = []
    for line in code.splitlines():
        if match := re.fullmatch(r"namespace ([\w.]+)", line):
            namespaces.append(match[1])
        elif match := re.fullmatch(r"end ([\w.]+)", line):
            assert namespaces.pop() == match[1]
        elif match := re.match(r"^(?:@\[[^\]]+\]\s+)?(?:theorem|lemma) ([\w.']+)", line):
            yield ".".join([*namespaces, match[1]])
    assert not namespaces

unchecked = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b")
allowed = {"propext", "Classical.choice", "Quot.sound"}
repo = Path(sys.argv[2])
with TemporaryDirectory() as directory:
    dest = Path(directory)
    extract(repo, dest)
    names = []
    assert not unchecked.search((dest/"CycleSource.lean").read_text())
    for module in modules:
        code = (source/(module+".lean")).read_text()
        assert not unchecked.search(code), module
        names.extend(public_names(code))
        copy2(source/(module+".lean"), dest/(module+".lean"))
    required = {"CycleExceptions."+name for name in ("integer_loops", "rational_double",
                "rational_when_unique", "deficit_one", "through_8000", "checked_range")}
    required.add("CycleFirstMultiples.first_three")
    assert required <= set(names) and len(names) == len(set(names))
    statements = (source/"CheckedStatements.lean").read_text()
    assert not unchecked.search(statements)
    audit = [*names, "OMA.solution", "FibcycleSpectrum.periodic_count", "FibcycleRawBridge.realZeros"]
    (dest/"Audit.lean").write_text(statements+"\n"+"".join(f"#print axioms {name}\n" for name in audit))
    env = dict(os.environ)
    env["LEAN_PATH"] = str(dest) + os.pathsep + env.get("LEAN_PATH", "")
    subprocess.run(["lean", "--version"], cwd=dest, env=env, check=True)
    for module in ["CycleSource", *modules]:
        flags = ["-DwarningAsError=true"]
        if module == "CycleSource":
            # The pinned upstream file uses an old lemma spelling and three redundant tactic separators.
            flags += ["-Dlinter.deprecated=false", "-Dlinter.unnecessarySeqFocus=false"]
        subprocess.run(["lean", "-j", "2", *flags, "-R", str(dest), "-o", module+".olean", module+".lean"],
                       cwd=dest, env=env, check=True)
    report = subprocess.run(["lean", "-j", "2", "-DwarningAsError=true", "-R", str(dest), "Audit.lean"],
                            cwd=dest, env=env, capture_output=True, text=True)
    if report.returncode:
        raise RuntimeError(report.stdout + report.stderr)
    used = set()
    for name in audit:
        tag = re.escape("'" + name + "'")
        match = re.search(tag + r" depends on axioms: \[([^\]]*)\]", report.stdout)
        if match:
            axioms = {a.strip() for a in match[1].split(",") if a.strip()}
            assert axioms <= allowed, (name, axioms-allowed)
            used.update(axioms)
        else:
            assert re.search(tag + r" does not depend on any axioms", report.stdout), name
    for module in ["CycleSource", *modules]:
        subprocess.run(["leanchecker", module], cwd=dest, env=env, check=True)
    print(f"Kernel replay passed for all {len(modules)+1} modules.")
    print(f"Audited {len(names)} public theorems in the new modules and the three upstream results.")
    print("Axioms used across the proof:", ", ".join(sorted(used)))
