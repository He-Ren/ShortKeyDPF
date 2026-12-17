"""Clean replay. Use a local mathlib clone or the project's Lake environment."""
import argparse
import concurrent.futures as futures
import os
from pathlib import Path
import re
import subprocess
import tempfile
from audit_all import audit

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "lean"
p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--mathlib", type=Path, help="mathlib v4.19.0 with built dependencies")
p.add_argument("--lean", default="lean", help="path to Lean 4.19.0")
p.add_argument("--build", type=Path, default=ROOT / "build")
p.add_argument("-j", type=int, default=2)
args = p.parse_args()
if args.j < 1:
    p.error("use at least one worker")
args.build.mkdir(parents=True, exist_ok=True)
out = Path(tempfile.mkdtemp(prefix="replay-", dir=args.build.resolve()))
env = os.environ.copy()
env.update(TEMP=str(out), TMP=str(out), TMPDIR=str(out))
if args.mathlib:
    lib = args.mathlib.resolve()
    paths = [lib, *sorted((lib / ".lake" / "packages").glob("*"))]
    deps = [str(x / ".lake" / "build" / "lib" / "lean") for x in paths if x.is_dir()]
else:
    lib = SRC / ".lake" / "packages" / "mathlib"
    deps = os.environ.get("LEAN_PATH", "").split(os.pathsep)
    if not any("mathlib" in part for part in deps):
        p.error("provide --mathlib or run under lake env after lake exe cache get")
    deps = [str((SRC / x).resolve()) for x in deps if x and
            (SRC / x).resolve() not in (SRC.resolve(), (SRC / ".lake/build/lib/lean").resolve())]
env["LEAN_PATH"] = os.pathsep.join([str(out), *deps])
version = subprocess.check_output([args.lean, "--version"], cwd=SRC, env=env, text=True).strip()
print(version, flush=True)
if not re.search(r"\b4\.19\.0\b", version):
    raise SystemExit("This artifact pins Lean v4.19.0")
if (lib / "lean-toolchain").exists():
    if not (lib / "lean-toolchain").read_text().strip().endswith("v4.19.0"):
        raise SystemExit("Incorrect mathlib toolchain")
sources = {f.stem: f.read_text(encoding="utf-8-sig") for f in sorted(SRC.glob("*.lean"))}
deps = {m: set(re.findall(r"^import\s+(\w+)", s, re.M)) & sources.keys()
        for m, s in sources.items()}
expected = sum(len(re.findall(r"^#print axioms ", s, re.M)) for s in sources.values())
if not expected or "AuditExtended" not in sources:
    raise SystemExit("Missing audit file")
for name, s in sources.items():
    if re.search(r"\b(?:axiom|sorry|admit|sorryAx|unsafe|native_decide|implemented_by|extern|ofReduceBool|ofReduceNat|trustCompiler|run_cmd|run_tac|elab_rules|macro_rules)\b", s, re.M):
        raise SystemExit(f"Unapproved declaration in {name}")
    if (SRC / (name + ".olean")).exists():
        raise SystemExit("Unexpected object in the source directory")

def compile_module(m):
    cp = subprocess.run([args.lean, "-j1", "-DwarningAsError=true",
                         "-o", str(out / (m + ".olean")), m + ".lean"],
                        cwd=SRC, env=env, stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace")
    if cp.returncode:
        raise RuntimeError(f"Compile failure in {m}\n{cp.stdout}")
    if "sorryAx" in cp.stdout:
        raise RuntimeError(f"Incomplete proof in {m}")
    return cp.stdout.strip()

pending, running, checked = set(sources), {}, {}
with futures.ThreadPoolExecutor(max_workers=args.j) as executor:
    while pending or running:
        ready = sorted(m for m in pending if deps[m] <= checked.keys())
        for name in ready[:args.j - len(running)]:
            running[executor.submit(compile_module, name)] = name
            pending.remove(name)
        if not running:
            raise SystemExit(f"Cyclic dependencies: {pending}")
        for future in futures.wait(running, return_when=futures.FIRST_COMPLETED).done:
            name = running.pop(future)
            checked[name] = future.result()
            print(f"PASS {name}", flush=True)

report = "\n".join(checked[m] for m in sorted(checked) if checked[m])
print(report)
allowed = {"propext", "Quot.sound", "Classical.choice"}
groups = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", report)
seen = {a.strip() for g in groups for a in g.split(",") if a.strip()}
count = len(groups) + report.count("does not depend on any axioms")
if seen - allowed or count != expected:
    raise SystemExit(f"Audit mismatch ({count}/{expected}), additional axioms {seen-allowed}")
audit(args.lean, env, out, SRC, sources)
print(f"PASS {len(checked)} modules, {count} axiom reports")
print("Axioms observed:", ", ".join(sorted(seen)))
