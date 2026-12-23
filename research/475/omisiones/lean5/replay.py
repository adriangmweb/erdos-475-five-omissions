"""Replay selected compiled declarations without loading the arithmetic plugin."""
import argparse
import json
import os
import subprocess
import time

import verify

# Each of these files contains a substantive interface, control, or reduction.
TARGETS = [
    'Fin5Checks', 'Fin5Through509', 'PentGuards', 'PentGate', 'PentRows',
    'PentSieveOK', 'PentProbe', 'PentReject', 'PentLeast', 'PentMiddle',
    'PentWords', 'PentConditional',
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--kernel',action='store_true',help='Use the kernel-only report')
    args = parser.parse_args()
    mode = 'kernel' if args.kernel else 'full'
    lean, version, env = verify.compiler()
    root = verify.BUILD
    report = root/(mode+'.json')
    receipt = json.loads(report.read_bytes())
    if receipt['lean']!=version or receipt['mode']!=mode:
        raise SystemExit('Inconsistent build receipt')
    names = TARGETS.copy()
    if not args.kernel:
        names += ['PentSweep', 'PentFive']
    files = verify.source_files()
    for name,row in receipt['modules'].items():
        obj = root/(name.replace('.','/')+'.olean')
        info = json.loads(obj.with_suffix('.checked.json').read_bytes())
        if (row['source']!=verify.digest(files[name].read_bytes()) or
                info['outputs'][0]!=verify.digest(obj.read_bytes())):
            raise SystemExit('Build changed since verification of '+name)
    if not set(names) <= receipt['modules'].keys():
        raise SystemExit('Replay module outside checked build')
    checker = lean.parent/'leanchecker-paranoid'
    if not checker.is_file():
        raise SystemExit('Use a Lean 4.37.1 distribution with leanchecker-paranoid')
    env['PATH']=str(lean.parent)+os.pathsep+env.get('PATH','')
    env['LEAN_NUM_THREADS']='1'
    started = time.monotonic()
    proc = subprocess.run([checker,'--verbose',*names],env=env,cwd=root,
                          stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (root/('replay-'+mode+'.log')).write_text(proc.stdout)
    if proc.returncode or sorted(proc.stdout.splitlines())!=sorted('replaying '+n for n in names):
        raise SystemExit('Unexpected replay result\n'+proc.stdout[:1200])
    verify.record(root/('replay-'+mode+'.json'),{
        'checker':checker.name, 'mode':mode, 'lean':version,
        'receipt_sha256':verify.digest(report.read_bytes()),
        'modules':names, 'seconds':round(time.monotonic()-started,3),
        'native_evaluation_repeated':False,
    })
    print('Replay OK for',len(names),'modules. Imported prerequisites are trusted.')
    if not args.kernel:
        print('The generated native evaluation dependency remains in scope.')


if __name__ == '__main__':
    main()
