"""Compile the PDF with pdfLaTeX. Keep intermediate files outside paper/."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"
BUILD = ROOT / "build"
BUILD.mkdir(exist_ok=True)
out = Path(tempfile.mkdtemp(prefix="paper-", dir=BUILD))
env = {**os.environ, "TEMP": str(out), "TMP": str(out), "TMPDIR": str(out),
       "TEXMFVAR": str(out / "texmf-var"), "TEXMFCONFIG": str(out / "texmf-config")}
for iteration in range(3):
    log = out / f"pass-{iteration+1}.txt"
    with log.open("wb") as output:
        cp = subprocess.run(["pdflatex", "-interaction=nonstopmode", "-halt-on-error",
                             "-file-line-error", f"-output-directory={out}", "shortkeys.tex"],
                            cwd=PAPER, env=env, stdout=output, stderr=subprocess.STDOUT)
    if cp.returncode:
        raise SystemExit(f"pdfLaTeX error, see {log}")
report = (out / "shortkeys.log").read_text(encoding="utf-8", errors="replace")
bad = re.findall(r"^.*(?:Warning:|Overfull|Missing character|undefined references).*$",
                 report, flags=re.M)
if bad:
    raise SystemExit("\n".join(bad))
shutil.copyfile(out / "shortkeys.pdf", PAPER / "shortkeys.pdf")
print("PASS three pdfLaTeX runs, no unresolved references or overfull boxes")
print(PAPER / "shortkeys.pdf")
