"""Audit every safe declaration from the modules just rebuilt by verify.py."""
import hashlib
from pathlib import Path
import re
import subprocess


def audit(lean, env, out, src, sources):
    # This driver lives outside the proof modules. It cannot change their content.
    names = sorted(sources)
    if not all(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", m) for m in names):
        raise ValueError("Unexpected module name")
    imports = "".join(f"import {m}\n" for m in names)
    check = r"""
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let wanted : List String := [MODULES]
  let mut count := 0
  let mut theorems := 0
  let mut seen := 0
  let mut skipped := 0
  let mut roots := #[]
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    if wanted.contains m.toString then
      seen := seen + 1
      for c in d.constants do
        -- Imported modules also store unsafe compiler specializations.
        -- They cannot serve as proofs. Traverse every safe declaration.
        if c.isUnsafe then
          skipped := skipped + 1
          continue
        if c.isAxiom then
          throwError "Local axiom {c.name}"
        if c.isTheorem then
          theorems := theorems + 1
        roots := roots.push c.name
        count := count + 1
  if seen != wanted.length || count == 0 || theorems == 0 then
    throwError "Incomplete environment"
  let (_, state) := (((roots.forM fun n => Lean.CollectAxioms.collect n)).run env).run {}
  for a in state.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError "Unexpected dependency {a}"
  logInfo m!"CLOSURE {seen} modules, {count} safe declarations, {theorems} theorem declarations, {skipped} unsafe compiler entries excluded, axioms {state.axioms}"
""".replace("MODULES", ", ".join(f'"{m}"' for m in names))
    driver = out / 'AllDeclarations.lean'
    driver.write_text(imports + check, encoding='utf-8')
    result = subprocess.run([str(lean), '-j1', '-DwarningAsError=true', driver.name],
                            cwd=out, env=env, text=True, encoding='utf-8',
                            errors='replace', stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode or f"CLOSURE {len(names)} modules" not in result.stdout:
        raise RuntimeError(f"Declaration audit failed\n{result.stdout}")
    print(result.stdout.strip())
    manifest = hashlib.sha256()
    for name in names:
        text = (src / (name + '.lean')).read_text(encoding='utf-8-sig')
        if text != sources[name]:
            raise RuntimeError(f"Changed source {name}")
        manifest.update((name + '\0' + text + '\0').encode('utf-8'))
    print('Lean source fingerprint (normalized UTF-8):', manifest.hexdigest())
