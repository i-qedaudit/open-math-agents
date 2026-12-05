"""Compile the research proof and replay each module with Lean's standalone kernel checker."""
from pathlib import Path
from hashlib import sha1
from shutil import copy2, which
from tempfile import TemporaryDirectory
import os
import re
import subprocess
import sys

sys.dont_write_bytecode = True

SOURCE = Path(__file__).resolve().parent
MODULES = [
    "CloitreSource", "LcmSteps", "LcmPrimeSteps", "LcmPowerSteps", "LcmLogGrowth",
    "LcmRecurrenceValues", "LcmExponentClasses", "LcmTailComparison", "LcmJointValues",
    "LcmRatios", "LcmExamples",
]
PNT_REV = "55270df807213fc3584523d09e0311d7dc073ff5"
MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"
SOURCE_BLOB = "22600a7581a218f62df1c7db34c067be0d5d4dfd"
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


def verify_oeis(path):
    data = path.read_bytes()
    digest = sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    assert digest == SOURCE_BLOB, (path, digest)
    original = data.decode()
    start = original.index("namespace OeisA135508")
    end = original.index("/-- Value of the sequence `a` at 0.")
    expected = original[start:end]
    copied = (SOURCE / "CloitreSource.lean").read_text()
    assert copied[copied.index("namespace OeisA135508"):] == expected + "end OeisA135508\n"


def verify_checkout(path, revision):
    current = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
    assert current == revision, (path, current)
    subprocess.run(["git", "-C", str(path), "diff", "--quiet", "HEAD", "--", "*.lean", "lean-toolchain",
                    "lake-manifest.json"], check=True)


def replay(dest):
    names = []
    for module in MODULES:
        source = SOURCE / (module + ".lean")
        code = source.read_text()
        assert not UNCHECKED.search(code), module
        names.extend(public_theorems(code))
        copy2(source, dest / source.name)

    main_results = {"recurrent_values", "recurrent_divisors", "ratio_values", "valuation_growth", "forced_iff",
                    "same_divisibility", "recurrent_pairs", "ratio_joint", "two_six_pairs", "oeis_recurrent", "oeis_twos"}
    assert {"LcmValues." + name for name in main_results} <= set(names)
    assert len(names) == len(set(names))
    upstream = ["chebyshev_asymptotic_pnt", "WeakPNT_AP", "Nat.forall_exists_prime_gt_and_modEq"]
    audit = [*names, *upstream]
    statements = (SOURCE / "CheckedStatements.lean").read_text()
    assert not UNCHECKED.search(statements)
    (dest / "Audit.lean").write_text(statements + "\n" + "".join(f"#print axioms {name}\n" for name in audit))

    env = dict(os.environ)
    env["LEAN_PATH"] = str(dest) + os.pathsep + env.get("LEAN_PATH", "")
    subprocess.run(["lean", "--version"], cwd=dest, env=env, check=True)
    lean = ["lean", "-j", "2", "-DwarningAsError=true", "-R", str(dest)]
    for module in MODULES:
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
    for module in ["PrimeNumberTheoremAnd.Wiener", "PrimeNumberTheoremAnd.Consequences", *MODULES]:
        subprocess.run(["leanchecker", module], cwd=dest, env=env, check=True)
    print(f"Kernel replay passed for all {len(MODULES)} research modules and both PNT modules.")
    print(f"Audited {len(names)} public theorems and {len(upstream)} external results.")
    print("Axioms used across the proof:", ", ".join(sorted(used)))


if __name__ == "__main__":
    if sys.argv[1:2] == ["--inside"]:
        with TemporaryDirectory() as directory:
            replay(Path(directory))
    else:
        project = Path(sys.argv[1] if len(sys.argv) > 1 else ".").resolve()
        verify_checkout(project, PNT_REV)
        verify_checkout(project / ".lake" / "packages" / "mathlib", MATHLIB_REV)
        if len(sys.argv) > 2:
            verify_oeis(Path(sys.argv[2]))
            print("The two OEIS definitions match the pinned formal-conjectures blob.", flush=True)
        env = dict(os.environ)
        if not which("lake"):
            env["PATH"] = str(Path.home() / ".elan" / "bin") + os.pathsep + env.get("PATH", "")
        subprocess.run(["lake", "env", sys.executable, "-B", str(Path(__file__).resolve()), "--inside"],
                       cwd=project, env=env, check=True)
