#!/usr/bin/env python3
"""Axiom audit for RET Lean modules.

For every constant a module declares (theorems, defs, instances, auxiliary and private
declarations included), collect the axioms it depends on and fail if any lies outside
{propext, Classical.choice, Quot.sound}. This catches `sorry` (sorryAx), `native_decide`
(Lean.ofReduceBool / Lean.trustCompiler) and any user-declared `axiom`.

Usage (from anywhere):
  python3 lean/scripts/axiom_audit.py RET.Convergence.Foo RET.Convergence.Bar
  python3 lean/scripts/axiom_audit.py --changed      # modules with uncommitted .lean changes
  python3 lean/scripts/axiom_audit.py --staged       # modules staged for commit (pre-commit hook)
  python3 lean/scripts/axiom_audit.py --build ...    # `lake build` each module first

A module's .olean must exist (use --build). The full tree is never built.
Exit status: 0 clean, 1 violation, 2 tool error.
"""
import os
import subprocess
import sys
import tempfile

LEAN_DIR = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
ALLOWED = ["propext", "Classical.choice", "Quot.sound"]

AUDIT_CMD = r'''
open Lean Elab Command in
elab "#ret_audit_axioms " m:ident : command => do
  let env ← getEnv
  let some idx := env.getModuleIdx? m.getId | throwError "module {m.getId} not loaded"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let names := env.header.moduleData[idx.toNat]!.constNames
  let mut bad : Array (Name × Array Name) := #[]
  for n in names do
    let axs ← liftCoreM <| Lean.collectAxioms n
    let off := axs.filter (fun a => !allowed.contains a)
    if !off.isEmpty then bad := bad.push (n, off)
  if bad.isEmpty then
    logInfo m!"AXIOM-AUDIT OK {m.getId}: {names.size} constants"
  else
    for (n, off) in bad do
      logError m!"AXIOM-AUDIT VIOLATION {n}: {off}"
'''


def changed_modules():
    out = subprocess.run(["git", "status", "--porcelain", "--", "lean/RET"],
                         cwd=os.path.dirname(LEAN_DIR), capture_output=True, text=True).stdout
    mods = []
    for line in out.splitlines():
        path = line[3:].strip()
        if path.endswith(".lean") and path.startswith("lean/"):
            mods.append(path[len("lean/"):-len(".lean")].replace("/", "."))
    return mods


def staged_modules():
    out = subprocess.run(["git", "diff", "--cached", "--name-only", "--diff-filter=ACMR", "--", "lean/RET"],
                         cwd=os.path.dirname(LEAN_DIR), capture_output=True, text=True).stdout
    return [p[len("lean/"):-len(".lean")].replace("/", ".")
            for p in out.split() if p.endswith(".lean") and p.startswith("lean/")]


def audit(module, build):
    if build:
        b = subprocess.run(["lake", "build", module], cwd=LEAN_DIR, capture_output=True, text=True)
        if b.returncode != 0:
            print(f"BUILD FAILED {module}\n{b.stdout[-2000:]}{b.stderr[-2000:]}")
            return 2
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
        f.write(f"import {module}\nimport Lean\n{AUDIT_CMD}\n#ret_audit_axioms {module}\n")
        tmp = f.name
    try:
        r = subprocess.run(["lake", "env", "lean", tmp], cwd=LEAN_DIR, capture_output=True, text=True)
    finally:
        os.unlink(tmp)
    text = r.stdout + r.stderr
    lines = [l for l in text.splitlines() if "AXIOM-AUDIT" in l or "error" in l]
    print("\n".join(lines) if lines else text[-2000:])
    if "AXIOM-AUDIT VIOLATION" in text:
        return 1
    if "AXIOM-AUDIT OK" not in text:
        return 2
    return 0


def main(argv):
    build = "--build" in argv
    args = [a for a in argv if not a.startswith("--")]
    if "--staged" in argv:
        mods = staged_modules()
    elif "--changed" in argv:
        mods = changed_modules()
    else:
        mods = args
    if not mods:
        print("no modules given")
        return 0
    worst = 0
    for m in mods:
        worst = max(worst, audit(m, build))
    return worst


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
