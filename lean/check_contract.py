"""Independently compile the real-plane specification, match it to FPW, and replay.

Usage after lake build FPW: python -I -B -W error -X utf8 check_contract.py
The working directory does not matter. The output is placed below lean/record.
"""
import argparse
from datetime import datetime
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
SOURCES = ROOT / 'check'
AXIOMS = '[propext, Classical.choice, Quot.sound]'


def checked(command, env, output):
    with output.open('wb') as log:
        proc = subprocess.run(command, cwd=ROOT, env=env, stdout=log, stderr=subprocess.STDOUT)
    text = output.read_text(encoding='utf-8')
    if proc.returncode:
        raise RuntimeError(f'{command[0]} exited with {proc.returncode}\n{text[-3000:]}')
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--threads', type=int, default=2, choices=range(1,65), metavar='N')
    args = parser.parse_args()
    env = dict(os.environ, LEAN_PATH='', LEAN_NUM_THREADS=str(args.threads), LEAN_ABORT_ON_PANIC='1')
    raw = subprocess.check_output(
        ['lake', 'env', sys.executable, '-I', '-B', '-X', 'utf8', '-c',
         'import json, os; print(json.dumps(os.environ["LEAN_PATH"]))'],
        cwd=ROOT, env=env, text=True, encoding='utf8')
    search = [p for p in json.loads(raw).split(os.pathsep) if p]
    base = (ROOT / '.lake/build/lib/lean').resolve()
    extra = [p for p in search if (ROOT/p).resolve() != base]
    if len(search)-len(extra) != 1 or not (base/'FPW.olean').is_file():
        raise RuntimeError('Build FPW in this project before running this check.')
    if any((ROOT/p/f).exists() for p in extra for f in ('FPW.olean','Neutral.olean','LocalMatch.olean','LayerCheck.olean')):
        raise RuntimeError('Unexpected project objects on the dependency path')
    prefix = subprocess.check_output(['lake','env','lean','--print-prefix'], cwd=ROOT, env=env,
                                     text=True, encoding='utf8').strip()
    binary = Path(prefix)/'bin'
    suffix = '.exe' if os.name == 'nt' else ''
    rec = ROOT / 'record' / ('contract-' + datetime.now().strftime('%Y%m%d%H%M%S%f'))
    rec.mkdir(parents=True, exist_ok=False)
    print('Proof check output', rec, flush=True)
    for name, printed in [
        ('Neutral', []),
        ('LocalMatch', ['TwoWallsTest.matched_local', 'TwoWallsTest.rejected_local']),
        ('LayerCheck', ['FPW.WallSolve.audit_inverse', 'FPW.WallSolve.A_ae', 'FPW.WallSolve.layer_eq'])
    ]:
        paths = [str(rec)] + ([] if name == 'Neutral' else [str(base)]) + extra
        current = dict(env, LEAN_PATH=os.pathsep.join(paths))
        compiler = [binary/('lean'+suffix), '-j'+str(args.threads), '-DautoImplicit=false',
                    '-DwarningAsError=true', '-R', SOURCES, '-o', rec/(name+'.olean'), SOURCES/(name+'.lean')]
        text = checked(compiler, current, rec/(name+'.log'))
        for theorem in printed:
            expected = f"'{theorem}' depends on axioms: {AXIOMS}"
            if expected not in text:
                raise RuntimeError(f'Missing axiom report for {theorem}')
        replay = checked([binary/('leanchecker'+suffix), '-v', name], current, rec/(name+'.kernel.log'))
        if replay.strip() != 'replaying '+name:
            raise RuntimeError(f'Missing kernel marker for {name}')
        msg = 'COMPILE_AND_REPLAY_PASS '+name
        (rec/(name+'.pass.txt')).write_text(msg+'\n', encoding='ascii')
        print(msg, flush=True)


if __name__ == '__main__':
    main()
