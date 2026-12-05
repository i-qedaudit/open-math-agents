"""Compile the research proof and replay each module with Lean's standalone kernel checker."""
from pathlib import Path
from shutil import copy2, which
from tempfile import TemporaryDirectory
import os
import re
import subprocess
import sys

sys.dont_write_bytecode = True
from import_source import extract

SOURCE = Path(__file__).resolve().parent
MODULES = [
    "DiceGeometry", "DiceDigits", "DiceLifting", "DiceClassification",
    "DiceCarries", "DiceFirstOrder", "DiceCentralSlice", "DiceOptimal",
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
UNCHECKED = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b")


def public_theorems(code):
    namespace = []
    for line in code.splitlines():
        if match := re.fullmatch(r"namespace ([\w.]+)", line):
            namespace.append(match[1])
        elif match := re.fullmatch(r"end ([\w.]+)", line):
            assert namespace.pop() == match[1]
        elif match := re.match(r"^(?:@\[[^\]]+\]\s+)?(?:theorem|lemma) ([\w.']+)", line):
            yield ".".join([*namespace, match[1]])
    assert not namespace


def replay(repo, dest):
    extract(repo, dest)
    assert not UNCHECKED.search((dest / "DyadicSource.lean").read_text())
    names = []
    for module in MODULES:
        source = SOURCE / (module + ".lean")
        code = source.read_text()
        assert not UNCHECKED.search(code), module
        names.extend(public_theorems(code))
        copy2(source, dest / source.name)

    main_results = {"classify_faces", "mixed_valuation", "mixed_congruence", "sharp_equal_faces", "sharp_first_bit"}
    assert {"DiceValuation." + name for name in main_results} <= set(names)
    assert len(names) == len(set(names))
    upstream = ["FFL_A402341.good_double", "FFL_A402341.tail_coeff", "FFL_A402341.v_central"]
    audit = [*names, *upstream]
    statements = (SOURCE / "CheckedStatements.lean").read_text()
    assert not UNCHECKED.search(statements)
    (dest / "Audit.lean").write_text(statements + "\n" + "".join(f"#print axioms {name}\n" for name in audit))

    env = dict(os.environ)
    env["LEAN_PATH"] = str(dest) + os.pathsep + env.get("LEAN_PATH", "")
    subprocess.run(["lean", "--version"], cwd=dest, env=env, check=True)
    lean = ["lean", "-j", "2", "-DwarningAsError=true", "-R", str(dest)]
    for module in ["DyadicSource", *MODULES]:
        subprocess.run([*lean, "-o", module + ".olean", module + ".lean"], cwd=dest, env=env, check=True)
    report = subprocess.run([*lean, "Audit.lean"], cwd=dest, env=env, capture_output=True, text=True)
    if report.returncode:
        raise RuntimeError(report.stdout + report.stderr)
    used = set()
    for name in audit:
        tag = re.escape("'" + name + "'")
        match = re.search(tag + r" depends on axioms: \[([^\]]*)\]", report.stdout)
        if match:
            axioms = {a.strip() for a in match[1].split(",") if a.strip()}
            assert axioms <= ALLOWED, (name, axioms - ALLOWED)
            used.update(axioms)
        else:
            assert re.search(tag + r" does not depend on any axioms", report.stdout), name
    for module in ["DyadicSource", *MODULES]:
        subprocess.run(["leanchecker", module], cwd=dest, env=env, check=True)
    print(f"Kernel replay passed for all {len(MODULES) + 1} modules.")
    print(f"Audited {len(names)} public theorems in the new modules and {len(upstream)} upstream lemmas.")
    print("Axioms used across the proof:", ", ".join(sorted(used)))


if __name__ == "__main__":
    if sys.argv[1:2] == ["--inside"]:
        with TemporaryDirectory() as directory:
            replay(Path(sys.argv[2]), Path(directory))
    else:
        project = Path(sys.argv[1] if len(sys.argv) > 1 else ".").resolve()
        repo = Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else SOURCE.parent.parent
        env = dict(os.environ)
        if not which("lake"):
            env["PATH"] = str(Path.home() / ".elan" / "bin") + os.pathsep + env.get("PATH", "")
        subprocess.run(["lake", "env", sys.executable, "-B", str(Path(__file__).resolve()), "--inside", str(repo)],
                       cwd=project, env=env, check=True)
