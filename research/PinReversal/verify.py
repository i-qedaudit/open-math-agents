"""Rebuild the dependency closure and kernel-check the five modules proving exact cancellation."""
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import copy2, which
import os
import re
import subprocess
import sys

source = Path(__file__).resolve().parent
new = ["ReverseWalk", "ReverseBlocks", "ExactReversal", "MarkedSteps", "PinnedExact"]
if len(sys.argv)<2 or sys.argv[1]!="--inside":
    project = Path(sys.argv[1] if len(sys.argv)>1 else ".").resolve()
    tree = Path(sys.argv[2]).resolve() if len(sys.argv)>2 else source.parent/"TreeWronskian"
    base = Path(sys.argv[3]).resolve() if len(sys.argv)>3 else tree.parent/"WronskianValuation"
    env = dict(os.environ)
    if not which("lake"):
        env["PATH"] = str(Path.home()/".elan"/"bin")+os.pathsep+env.get("PATH","")
    subprocess.run(["lake","env",sys.executable,str(Path(__file__).resolve()),"--inside",str(tree),str(base)],
                   cwd=project,env=env,check=True)
    raise SystemExit

tree, base = map(Path,sys.argv[2:4])
folders = (source,tree,base)
modules = {}
def visit(name):
    if name in modules:
        return
    paths = [folder/(name+".lean") for folder in folders if (folder/(name+".lean")).is_file()]
    if len(paths)!=1:
        raise ValueError(f"Expected one source for {name}, found {paths}")
    content = paths[0].read_text()
    if re.search(r"\b(sorry|admit|axiom|native_decide)\b",content):
        raise ValueError(f"Unchecked declaration in {name}")
    for dep in re.findall(r"^import ([\w.]+)$",content,re.M):
        if dep!="Mathlib" and not dep.startswith("Mathlib."):
            visit(dep)
    modules[name] = paths[0]
visit("PinnedExact")
assert all(name in modules for name in new)
names = []
for module in new:
    content = modules[module].read_text()
    names.extend("PinnedReversal."+n for n in re.findall(r"^(?:@\[[^]\n]+\][ \t]+)?(?:theorem|lemma) (\w+)",content,re.M))
required={"reverse_balance","closed_reverse","reflect_sign","block_reflection","three_mod_four",
          "pinned_blocks","original_sum","reading_sum_zero","spider_coefficient_zero"}
assert required<={name.split(".")[-1] for name in names}
with TemporaryDirectory() as directory:
    dest=Path(directory)
    env=dict(os.environ)
    env["LEAN_PATH"]=str(dest)+os.pathsep+env.get("LEAN_PATH","")
    checked=(source/"CheckedStatements.lean").read_text()
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b",checked)
    (dest/"Audit.lean").write_text(checked+"\n"+"".join(f"#print axioms {name}\n" for name in names))
    subprocess.run(["lean","--version"],env=env,check=True)
    for name,original in modules.items():
        file=dest/(name+".lean")
        copy2(original,file)
        subprocess.run(["lean","-j","2","-DwarningAsError=true","-R",str(dest),"-o",str(dest/(name+".olean")),
                        str(file)],env=env,check=True)
    report=subprocess.run(["lean","-j","2","-DwarningAsError=true","-R",str(dest),str(dest/"Audit.lean")],
                          env=env,stdout=subprocess.PIPE,text=True)
    if report.returncode:
        raise RuntimeError(report.stdout)
    allowed={"propext","Classical.choice","Quot.sound"}
    used=set()
    for name in names:
        prefix=re.escape("'"+name+"'")
        match=re.search(prefix+r" depends on axioms: \[([^\]]*)\]",report.stdout)
        if match:
            axioms={x.strip() for x in match[1].split(",") if x.strip()}
            assert axioms<=allowed,(name,axioms-allowed)
            used.update(axioms)
        else:
            assert re.search(prefix+r" does not depend on any axioms",report.stdout),name
    for name in new:
        subprocess.run(["leanchecker",name],env=env,cwd=dest,check=True)
    print(f"Rebuilt {len(modules)} modules, replayed all {len(new)} exact-cancellation modules and audited {len(names)} public theorems.")
    print("Axioms used across the proof:",", ".join(sorted(used)))
