"""Run arithmetic checks separately from the Lean proof. Python 3.11."""
from pathlib import Path
import argparse
import hashlib
import os
import subprocess
import sys

ROOT = Path(__file__).resolve().parent

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--all', action='store_true', help='also run the historical PI519–524 examples')
    args = parser.parse_args()
    if sys.flags.optimize or not (sys.flags.isolated and sys.dont_write_bytecode and 'error' in sys.warnoptions):
        parser.error('run with python -I -B -W error run.py [--all], without -O')
    if sys.version_info[:2] != (3, 11):
        parser.error('use Python 3.11 with the versions in requirements.txt')
    env = os.environ.copy()
    for key in ('OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS',
                'BLIS_NUM_THREADS', 'NUMEXPR_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
        env[key] = '1'
    chosen = []
    for script in sorted(ROOT.glob('check_pi*.py')):
        n = int(script.name[8:11])
        if not 519 <= n <= 526 or (n < 525 and not args.all) or '_suite' in script.name:
            continue
        chosen.append(script)
    assert len(chosen) == (13 if args.all else 5), 'unexpected suite size'
    for script in chosen:
        digest = hashlib.sha256(script.read_bytes()).hexdigest()
        print(f'Running {script.name}  {digest}', flush=True)
        subprocess.run([sys.executable, '-I', '-B', '-W', 'error', '-X', 'utf8', str(script)],
                       env=env, cwd=ROOT, check=True)
        assert hashlib.sha256(script.read_bytes()).hexdigest() == digest
    print(f'CHECKS PASSED ({len(chosen)}). See the individual scopes. This is separate from Lean.')

if __name__ == '__main__':
    main()
