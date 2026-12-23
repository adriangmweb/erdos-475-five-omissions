"""Rebuild and audit the Lean proof of the five-omission case.

Use --kernel to verify the complete reduction without compiler evaluation.
Use --sweep to evaluate just the finite statement with the Lean toolchain.
The default also evaluates the single closed finite proposition and checks
the final theorem. Nothing is downloaded or submitted by this program.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import time

import audit_interface

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[3]
OLD = HERE.parents[1] / 'seis/dinamica/lean'
REFERENCE = runpy.run_path(str(OLD/'verificar.py'))
BUILD = PROJECT / '.cache/lean5-review'
LIB = Path(os.environ.get('MATHLIB', PROJECT/'.cache/lean/mathlib4')).resolve()
DEFAULT_SOURCE = PROJECT/'.cache/grafos/475.lean'
if not DEFAULT_SOURCE.is_file():
    DEFAULT_SOURCE = HERE/'reference/475.lean.txt'
ORIGINAL = Path(os.environ.get('ERDOS475', DEFAULT_SOURCE)).resolve()
VERSION = REFERENCE['VERSION']
REV = REFERENCE['REV']
BASE = REFERENCE['BASE']
SWEEP = 'Graham.Pent.Meter.sweep'
EXTRA = SWEEP+'._native.native_decide.ax_1_1'
ENGINE = ['PentTuple','PentMeter','PentExterior','PentSieve','PentEngine']
NATIVE_GOALS = {SWEEP,'Erdos475.five_all','Erdos475.omit_five'}
TARGETS = {
    'Erdos475.five_of_check','Erdos475.five_outer','Graham.Pent.five_of_sweep',
    'Graham.Pent.Meter.middle', 'Graham.Pent.Meter.passes_ok',
    'Graham.Pent.Meter.no_counterexample','Graham.Pent.Meter.catalogue',
    'Graham.Pent.Meter.Checked.third','Graham.Pent.Meter.Checked.typeAt',
    'Graham.Pent.Meter.divisor_ok','Graham.Pent.Meter.finalCases_ok',
    'Graham.Pent.Meter.Guards.indispensable','Graham.Pent.Meter.Guards.rank_drop',
    'Graham.Pent.Meter.Guards.critical_planes',
    'Graham.Pent.Meter.Guards.rescued','Graham.Pent.Meter.Guards.divisor_guards',
    'Graham.Pent.Meter.blade_line','Graham.Pent.Meter.blade_span',
    'Graham.Pent.Meter.blade_vanish','Graham.Pent.Meter.sorted_hit',
    'Graham.Pent.Meter.normal_hit','Graham.Pent.raw_hit',
    'Graham.Pent.raw_hit5','Graham.Pent.raw_hit6','Graham.Pent.raw_hit7',
    'Graham.Pent.rules','Graham.Pent.solves_gate',
    'Graham.Pent.cuts1','Graham.Pent.cuts2','Graham.Pent.cuts3',
    'Graham.Fin5.upto509','Graham.Fin5.upto127','Graham.Fin5.controls',
    'Graham.omit_5','Graham.four_loose','Graham.reduce_to_zero',
    'Graham.Bridge.equivalence',
}
BANNED = re.compile(rb'\b(sorry(?:Ax)?|axiom|admit|unsafe|native_decide|run_tac|run_cmd|implemented_by|extern|ofReduceBool|ofReduceNat|initialize)\b|decide\s*\+native')
IMPORT = re.compile(rb'^import\s+([\w.]+)\s*$', re.M)
AXIOMS = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")


def digest(s):
    return hashlib.sha256(s).hexdigest()


def source_files():
    files = {'Enunciado':BUILD/'Enunciado.lean'}
    for folder in [OLD, OLD/'mathlib', HERE, *(
            HERE/x for x in ('escala','escalaFilas','exterior','finito',
                              'finito/Fin5Bank','normal','semillas'))]:
        for src in folder.glob('*.lean'):
            name = ('Fin5Bank.' if folder.name=='Fin5Bank' else '')+src.stem
            if name in files:
                raise SystemExit(f'Duplicate module {name}')
            files[name] = src
    return files


def order(files, roots):
    graph = {}
    seen = set()
    def visit(name):
        if name in graph:
            return
        if name in seen:
            raise SystemExit(f'Cyclic import {name}')
        seen.add(name)
        data = files[name].read_bytes()
        deps = [k.decode() for k in IMPORT.findall(data)]
        for dep in deps:
            if dep in files:
                visit(dep)
            elif dep!='Std' and not dep.startswith('Mathlib.'):
                raise SystemExit(f'Unknown import {dep} in {name}')
        checks = BANNED.findall(data)
        if checks != ([b'native_decide'] if name=='PentSweep' else []):
            raise SystemExit(f'Unexpected proof construct in {name}, {checks[:4]}')
        graph[name] = (deps,digest(data))
    for root in roots:
        visit(root)
    return graph


def reports(name, text):
    out = {}
    pos = 0
    for hit in AXIOMS.finditer(text):
        if text[pos:hit.start()].strip():
            raise SystemExit(f'Unexpected Lean output in {name}\n{text[pos:hit.start()][:1400]}')
        pos = hit.end()
        goal = hit[1]
        if goal in out:
            raise SystemExit(f'Duplicate report for {goal} in {name}')
        facts = set(k.strip() for k in (hit[2] or '').split(',') if k.strip())
        if goal==SWEEP and 'sweep._native.native_decide.ax_1_1' in facts:
            facts.remove('sweep._native.native_decide.ax_1_1')
            facts.add(EXTRA)
        allowed = {EXTRA} if goal in NATIVE_GOALS else set()
        if facts-BASE != allowed:
            raise SystemExit(f'Unexpected dependencies in {goal}, {facts}')
        out[goal] = sorted(facts)
    if text[pos:].strip():
        raise SystemExit(f'Unexpected Lean output in {name}\n{text[pos:][:1400]}')
    return out


def compiler(sweep_only=False):
    default = REFERENCE['LOCAL']
    lean = os.environ.get('LEAN') or (str(default) if default.is_file() else shutil.which('lean'))
    if not lean:
        raise SystemExit('Set LEAN to the Lean 4.37.1 binary')
    lean = Path(lean).resolve()
    version = subprocess.check_output([lean,'--version'],text=True).strip()
    if f'version {VERSION},' not in version:
        raise SystemExit('Wrong Lean version, expected '+VERSION)
    if sweep_only:
        return lean,version,dict(os.environ,LEAN_PATH=str(BUILD))
    head = subprocess.check_output(['git','-C',LIB,'rev-parse','HEAD'],text=True).strip()
    if head!=REV:
        raise SystemExit('Wrong mathlib commit, expected '+REV)
    paths = [BUILD,LIB/'.lake/build/lib/lean',*sorted(LIB.glob('.lake/packages/*/.lake/build/lib/lean'))]
    return lean, version, dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)))


def library(lean, env):
    ext = '.dylib' if sys.platform=='darwin' else '.so'
    dyn = BUILD/('PentEngine'+ext)
    # Only unmodified code generated by this Lean installation is linked.
    files = [BUILD/(m+'.c') for m in ENGINE]
    subprocess.run([lean.parent/'leanc','-DLEAN_EXPORTING','-O3','-shared',*files,'-o',dyn],
                   cwd=BUILD,env=env,check=True)
    return '--plugin='+str(dyn)+'=initialize_PentEngine'


def record(path, data):
    path.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode_group=parser.add_mutually_exclusive_group()
    mode_group.add_argument('--kernel',action='store_true',help='Stop at Erdos475.five_of_check')
    mode_group.add_argument('--sweep',action='store_true',help='Check the closed arithmetic proposition only')
    parser.add_argument('--resume',action='store_true',help='Reuse locally hashed build results')
    parser.add_argument('--plan',action='store_true',help='Check the inputs and list build totals only')
    args = parser.parse_args()
    BUILD.mkdir(parents=True,exist_ok=True)
    (BUILD/'Fin5Bank').mkdir(exist_ok=True)
    lean,version,env = compiler(args.sweep)
    if args.sweep:
        roots = ['PentSweep']
    else:
        REFERENCE['extraer'](ORIGINAL, BUILD/'Enunciado.lean')
        roots = ['PentGuards','Fin5Checks','PentConditional']
        if not args.kernel:
            roots.append('PentFive')
    files = source_files()
    graph = order(files, roots)
    print(version,flush=True)
    if not args.sweep:
        print(f'Mathlib {REV}, 475.lean {REFERENCE["HASH"]}',flush=True)
    print(f'{len(graph)} modules, {sum(files[n].stat().st_size for n in graph)} bytes of Lean source',flush=True)
    if args.plan:
        return
    receipt = {}
    seen = {}
    signatures = {}
    reused = []
    started = time.monotonic()
    for i,(name,(deps,sha)) in enumerate(graph.items(),1):
        path = files[name]
        obj = BUILD/(name.replace('.','/')+'.olean')
        audit = obj.with_suffix('.checked.json')
        log = obj.with_suffix('.log')
        cmd = [lean,'-j1','-s65536','-o',obj]
        inputs = [version, REV, sha, *[signatures.get(d,d) for d in deps]]
        artifacts = [obj,log]
        if name in ENGINE:
            cfile = BUILD/(name+'.c')
            cmd.extend(['-c',cfile])
            artifacts.append(cfile)
        signature = signatures[name] = digest(json.dumps(inputs).encode())
        info = {}
        if args.resume and audit.exists() and all(a.is_file() for a in artifacts):
            info = json.loads(audit.read_text())
            if (info.get('signature')!=signature or
                info.get('outputs')!=[digest(f.read_bytes()) for f in artifacts]):
                info = {}
        if info:
            reused.append(name)
        if not info:
            if name=='PentSweep':
                cmd.append(library(lean,env))
            cwd = path.parent.parent if name.startswith('Fin5Bank.') else path.parent
            cmd.append(path.relative_to(cwd))
            print(f'[{i}/{len(graph)}] {name}',end=' ',flush=True)
            begin = time.monotonic()
            with log.open('wb') as out:
                proc = subprocess.run(cmd,cwd=cwd,env=env,stdout=out,stderr=subprocess.STDOUT)
            elapsed = round(time.monotonic()-begin,3)
            print(f'{elapsed:.3f}s',flush=True)
            if proc.returncode:
                raise SystemExit(f'Failed {name}\n'+log.read_text()[:1700])
            if digest(path.read_bytes())!=sha:
                raise SystemExit(f'Source changed during compilation of {name}')
            info = {'seconds':elapsed,'signature':signature,
                    'outputs':[digest(f.read_bytes()) for f in artifacts]}
            record(audit,info)
        result = reports(name,log.read_text())
        audit_interface.validate(name,result)
        if result.keys() & seen.keys():
            duplicate = result.keys() & seen.keys()
            if any(seen[g]!=result[g] for g in duplicate):
                raise SystemExit(f'Inconsistent dependencies in {name}')
        seen.update(result)
        receipt[name] = {'seconds':info['seconds'],'source':sha,'declarations':len(result)}
    required = {SWEEP} if args.sweep else TARGETS if args.kernel else TARGETS|NATIVE_GOALS
    if missing := required - set(seen):
        raise SystemExit(f'Missing dependency reports {sorted(missing)}')
    for name in graph:
        if digest(files[name].read_bytes())!=receipt[name]['source']:
            raise SystemExit(f'Changed source {name}')
    checked = audit_interface.check(lean,env,BUILD,args.kernel,reports,sweep_only=args.sweep)
    mode = 'sweep' if args.sweep else 'kernel' if args.kernel else 'full'
    summary = {'mode':mode,'lean':version,'mathlib':None if args.sweep else REV,
               '475.lean':None if args.sweep else REFERENCE['HASH'],
               'source_modules':len(graph),'declarations':len(seen),
               'reused_count':len(reused),'reused':reused,
               'interface':checked,
               'external_evaluation':None if args.kernel else EXTRA,
               'compiled_seconds':round(sum(v['seconds'] for v in receipt.values()),3),
               'elapsed_seconds':round(time.monotonic()-started,3),
               'modules':receipt,'dependencies':dict(sorted(seen.items()))}
    record(BUILD/(mode+'.json'),summary)
    print(f'Cache reuse {len(reused)}/{len(graph)} modules, interface checked in a new Lean process')
    print(f'OK {mode}, {len(graph)} modules, {len(seen)} audited declarations',flush=True)
    if args.kernel:
        print('The finite predicate Exhausted is a premise. No native evaluation was used.')
    elif args.sweep:
        print('Only the finite proposition was checked, '+EXTRA)
    else:
        print('Erdos475.five_all includes one compiler-evaluated proposition, '+EXTRA)
    print('Audit saved in', BUILD/(mode+'.json'))


if __name__=='__main__':
    main()
