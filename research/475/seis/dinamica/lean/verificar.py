"""Compila las fuentes desde cero y comprueba los axiomas de los resultados."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[4]
VERSION = '4.37.1'
LOCAL = PROJECT / '.cache/lean' / f'lean-{VERSION}-darwin_aarch64/bin/lean'
BASE = {'propext', 'Classical.choice', 'Quot.sound'}
GOALS = {'Graham.local_step','Graham.completion','Graham.block','Graham.large_leaf',
         'Graham.all_small','Graham.leaf','Graham.lifted','Graham.unscale',
         'Graham.reduce_to_zero','Graham.arbitrary_omissions','Graham.finite_ball',
         'Graham.Mirror.cycle_simple','Graham.Mirror.symmetric','Graham.Mirror.two_merges',
         'Graham.Mirror.one_pair','Graham.Mirror.both_pairs','Graham.Mirror.three_zero',
         'Graham.Mirror.four_zero','Graham.through_four',
         'Graham.Mirror.blocks_order','Graham.Mirror.quartet_valid','Graham.Mirror.split_zero',
         'Graham.four_loose','Graham.prefixes_iff', 'Graham.Lattice.recurrence','Graham.ball_lower','Graham.effective',
         *(f'Graham.omit_{t}' for t in range(2,11))}

EXTRA = {'Erdos475.four_unpaired','Erdos475.five_with_pair','Graham.Bridge.count_unpaired',
         'Erdos475.through_four','Graham.Bridge.equivalence','Erdos475.effective','Erdos475.five','Erdos475.six'}
HASH = '84905500b5bff635e52b80313124cecf98aca4a6279230d35585fd051ec493ad'
REV = '58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf'


def extraer(original, destino):
    data = original.read_bytes()
    if sha256(data).hexdigest() != HASH:
        raise ValueError('El SHA-256 del enunciado no coincide con la versión revisada.')
    lines = data.decode().splitlines()
    imports = ['Mathlib.Data.ZMod.Basic','Mathlib.Algebra.BigOperators.Group.List.Basic',
               'Mathlib.Order.Interval.Finset.Nat','Mathlib.Data.Finset.Card']
    destino.write_text('\n'.join([*lines[:15],*(f'import {i}' for i in imports),
                                   'namespace Erdos475',*lines[39:43],'end Erdos475','']))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mathlib',action='store_true',help='Verificar también IsValidOrdering')
    args = parser.parse_args()
    lean = os.environ.get('LEAN') or (str(LOCAL) if LOCAL.is_file() else shutil.which('lean'))
    if not lean:
        raise SystemExit('Se necesita Lean 4.37.1. Indicar LEAN=/ruta/al/binario.')
    version = subprocess.check_output([lean,'--version'],text=True).strip()
    print(version,flush=True)
    if f'version {VERSION},' not in version:
        raise SystemExit('La versión no coincide con la usada para este certificado.')
    seen, done = set(), set()
    modules = {path.stem:path for path in HERE.glob('*.lean')}
    if args.mathlib:
        modules.update({path.stem:path for path in (HERE/'mathlib').glob('*.lean')})
    deps = {}
    for name,file in modules.items():
        src = file.read_text()
        if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b',src):
            raise SystemExit(f'Inspeccionar construcción no admitida en {name}.')
        deps[name] = set(re.findall(r'^import\s+(\w+)\s*$',src,re.M)) - {'Std'}
    build = PROJECT / '.cache'
    build.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=build,prefix='lean-check-') as tmp:
        paths = [tmp]
        if args.mathlib:
            lib = Path(os.environ.get('MATHLIB',build/'lean/mathlib4')).resolve()
            original = Path(os.environ.get('ERDOS475',build/'grafos/475.lean')).resolve()
            head = subprocess.check_output(['git','-C',lib,'rev-parse','HEAD'],text=True).strip()
            if head != REV:
                raise SystemExit('Se requiere Mathlib v4.37.1 en la revisión fijada.')
            paths.append(str(lib/'.lake/build/lib/lean'))
            paths.extend(str(p) for p in sorted(lib.glob('.lake/packages/*/.lake/build/lib/lean')))
            modules['Enunciado'] = Path(tmp)/'Enunciado.lean'
            extraer(original,modules['Enunciado'])
            deps['Enunciado'] = set()
            print(f'Mathlib {REV}, 475.lean SHA-256 {HASH}, líneas 40 a 43',flush=True)
        env = dict(os.environ,LEAN_PATH=os.pathsep.join(paths))
        while len(done) < len(modules):
            waiting = sorted(m for m in modules if m not in done and deps[m] <= done)
            if not waiting:
                raise SystemExit('Falta una dependencia o hay un ciclo de importaciones.')
            for name in waiting:
                result = subprocess.run([lean,'-j','1','-o',str(Path(tmp)/(name+'.olean')),modules[name].name],
                    cwd=modules[name].parent,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
                if result.returncode:
                    raise SystemExit(result.stdout)
                for line in result.stdout.splitlines():
                    if not line.strip():
                        continue
                    hit = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",line)
                    if not hit or not set(hit[2].split(', ')) <= BASE:
                        raise SystemExit(f'Salida inesperada en {name}\n{line}')
                    seen.add(hit[1])
                    print(line,flush=True)
                done.add(name)
    required = GOALS | EXTRA if args.mathlib else GOALS
    if required-seen:
        raise SystemExit(f'Faltan controles de axiomas en {required-seen}')
    print(f'{len(done)} módulos compilados. {len(seen)} declaraciones auditadas.')


if __name__ == '__main__':
    main()
