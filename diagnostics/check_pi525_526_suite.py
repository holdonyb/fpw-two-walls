"""Run local PI525/526 diagnostics. For numerical stress only, no proof grades.

Python 3.11 -I -B -W error, NumPy and SciPy. All scripts are relative to this
file and only take arithmetic inputs. Results are printed, with no writes.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
suite = [
    "check_pi525_g2_shell.py",
    "check_pi525_g2_ring.py",
    "check_pi526_g2_sparse.py",
    "check_pi526_g2_spectrum.py",
    "check_pi526_g2_array.py",
]
assert sys.version_info[:2] == (3, 11)
assert sys.flags.isolated and sys.dont_write_bytecode
assert sys.flags.optimize == 0 and "error" in sys.warnoptions
env = dict(os.environ)
for key in ("OPENBLAS", "MKL", "BLIS", "NUMEXPR", "OMP", "VECLIB_MAXIMUM"):
    env[key+"_NUM_THREADS" if key!="VECLIB_MAXIMUM" else key+"_THREADS"] = "1"
records = []
for filename in suite:
    script = root / filename
    sha = hashlib.sha256(script.read_bytes()).hexdigest()
    print(f"\n--- {filename} ({sha})", flush=True)
    run = subprocess.run([sys.executable, "-I", "-B", "-W", "error", str(script)],
                         cwd=root, stdout=subprocess.PIPE, env=env, check=True,
                         text=True, encoding="ascii")
    print(run.stdout, end="", flush=True)
    assert run.stdout.splitlines()[-1].startswith("PASS")
    assert hashlib.sha256(script.read_bytes()).hexdigest() == sha
    records.append(dict(script=filename, sha256=sha, exit_code=run.returncode,
                        stdout=run.stdout.splitlines()))
print(json.dumps(dict(python=sys.version.split()[0], diagnostic=True,
                      mathematical_review=False, cases=records), ensure_ascii=True))
