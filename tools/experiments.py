"""Run the experiments used by the manuscript. Requires Python 3.10 or later."""
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
EXPERIMENTS = ROOT / "experiments"
TESTS = ("check_cells", "check_owner_pir", "check_vector_dpf", "check_wire",
         "check_tree_hybrid", "check_nested_seeds", "check_dpf_end_to_end",
         "check_pir_row_fold", "check_extensions", "check_prefix_fss")
for name in TESTS:
    print(f"== {name}.py ==", flush=True)
    subprocess.run([sys.executable, "-B", f"{name}.py"], cwd=EXPERIMENTS,
                   env={**os.environ, "PYTHONUTF8": "1"}, check=True)
print(f"PASS {len(TESTS)} experiment programs")
