"""Compile the Fibonacci sieve proof, audit its axioms, and replay its kernel objects."""
from hashlib import sha1
from pathlib import Path
from shutil import copy2, which
from tempfile import TemporaryDirectory
import json
import os
import re
import subprocess
import sys


SOURCE = Path(__file__).resolve().parent
MODULES = [
    "FibClass", "FibMaximal", "SieveMean", "SieveBlocks", "FibTail",
    "FibDensity", "FibCertificate", "FibLocal", "FibMultiples", "CheckedStatements",
]
FORMAL_REV = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"
STATEMENT_BLOB = "7d8df032326cdf84ccc210c0c81922aa1d33b728"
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


def verify_checkout(path, revision, sources):
    head = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
    assert head == revision, (path, head, revision)
    subprocess.run(["git", "-C", str(path), "diff", "--quiet", "HEAD", "--", *sources], check=True)


def verify_statement(path):
    data = path.read_bytes()
    oid = sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    assert oid == STATEMENT_BLOB, (path, oid)
    for module, name in [("FibClass", "InA292794"), ("FibMultiples", "fibLcm")]:
        prefix = "def " + name + " "
        original = [s for s in data.decode().splitlines() if s.startswith(prefix)]
        copied = [s for s in (SOURCE / (module + ".lean")).read_text().splitlines() if s.startswith(prefix)]
        assert len(original) == 1 and original == copied, name
    print("The two sequence definitions match the pinned Left to Solve statement.", flush=True)


def replay(dest):
    names = []
    for module in MODULES:
        source = SOURCE / (module + ".lean")
        code = source.read_text()
        assert not UNCHECKED.search(code), module
        names.extend(public_theorems(code))
        copy2(source, dest / source.name)
    essential = {"inclusion", "maximal_iff", "survives_basis", "truncated_error", "oeis_density",
                 "finite_certificate", "decimal_bounds", "no_early_hit", "relative_counts",
                 "relative_bounds", "relative_vanishes"}
    assert {"FibSieve." + name for name in essential} <= set(names)
    assert len(names) == len(set(names))
    env = dict(os.environ)
    env["LEAN_PATH"] = str(dest) + os.pathsep + env.get("LEAN_PATH", "")
    subprocess.run(["lean", "--version"], cwd=dest, env=env, check=True)
    lean = ["lean", "-j", "2", "-DwarningAsError=true", "-R", str(dest)]
    for module in MODULES:
        subprocess.run([*lean, "-o", module + ".olean", module + ".lean"], cwd=dest, env=env, check=True)
    audit = "import CheckedStatements\n\n" + "".join(f"#print axioms {name}\n" for name in names)
    (dest / "Audit.lean").write_text(audit)
    report = subprocess.run([*lean, "Audit.lean"], cwd=dest, env=env, capture_output=True, text=True)
    if report.returncode:
        raise RuntimeError(report.stdout + report.stderr)
    used = set()
    for name in names:
        tag = re.escape("'" + name + "'")
        match = re.search(tag + r" depends on axioms: \[([^\]]*)\]", report.stdout)
        if match:
            axioms = {a.strip() for a in match[1].split(",") if a.strip()}
            assert axioms <= ALLOWED, (name, axioms - ALLOWED)
            used.update(axioms)
        else:
            assert re.search(tag + r" does not depend on any axioms", report.stdout), name
    for module in MODULES:
        subprocess.run(["leanchecker", module], cwd=dest, env=env, check=True)
    print(f"Kernel replay passed for all {len(MODULES)} modules.")
    print(f"Audited {len(names)} public theorems.")
    print("Axioms used across the proof:", ", ".join(sorted(used)))


if __name__ == "__main__":
    if sys.argv[1:2] == ["--inside"]:
        with TemporaryDirectory() as directory:
            replay(Path(directory))
    else:
        project = Path(sys.argv[1] if len(sys.argv) > 1 else ".").resolve()
        verify_checkout(project, FORMAL_REV, ["lean-toolchain", "lake-manifest.json"])
        manifest = json.loads((project / "lake-manifest.json").read_text())
        packages = {p["name"]: p["rev"] for p in manifest["packages"]}
        assert packages["mathlib"] == MATHLIB_REV
        for name, revision in packages.items():
            verify_checkout(project / manifest["packagesDir"] / name, revision,
                            ["*.lean", "lean-toolchain", "lake-manifest.json", "lakefile.toml"])
        if len(sys.argv) > 2:
            verify_statement(Path(sys.argv[2]))
        env = dict(os.environ)
        if not which("lake"):
            env["PATH"] = str(Path.home() / ".elan" / "bin") + os.pathsep + env.get("PATH", "")
        subprocess.run(["lake", "env", sys.executable, "-B", str(Path(__file__).resolve()), "--inside"],
                       cwd=project, env=env, check=True)
