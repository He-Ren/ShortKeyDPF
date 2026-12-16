"""Verify the release manifest, relative documentation links and paper inputs."""
import hashlib
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
manifest = (ROOT / "reports" / "SHA256SUMS").read_text(encoding="ascii").splitlines()
seen = set()
for record in manifest:
    expected, filename = record.split("  ", 1)
    source = (ROOT / filename).resolve(strict=True)
    if not source.is_relative_to(ROOT) or filename in seen:
        raise SystemExit(f"Invalid path in manifest: {filename}")
    seen.add(filename)
    if hashlib.sha256(source.read_bytes()).hexdigest() != expected:
        raise SystemExit(f"SHA-256 mismatch: {filename}")
for doc in ("README.md", "PROOFS.md"):
    for link in re.findall(r"\]\(([^)]+)\)", (ROOT / doc).read_text(encoding="utf-8")):
        if not (link.startswith("https://") or (ROOT / link).is_file()):
            raise SystemExit(f"{doc}: broken link to {link}")
paper = (ROOT / "paper" / "shortkeys.tex").read_text(encoding="utf-8")
for stem in re.findall(r"\\input\{([^}]+)\}", paper):
    if "paper/" + stem + ".tex" not in seen:
        raise SystemExit(f"Missing TeX input {stem}")
if "paper/shortkeys.pdf" not in seen:
    raise SystemExit("Missing PDF")
print(f"PASS {len(seen)} SHA-256 digests, documentation links and TeX inputs")
