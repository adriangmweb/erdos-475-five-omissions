"""Independent, fully expanded statement and trust-boundary checks."""
import subprocess

CONDITION = 'Graham.Pent.Meter.batch Graham.Pent.Meter.finalCases Graham.Pent.Meter.family Graham.Pent.Meter.types 3694084 0 176 = true'
NATIVE = 'Graham.Pent.Meter.sweep._native.native_decide.ax_1_1'
CLAIM = """(hp : p.Prime) (A : Finset (ZMod p)) (nz : 0 ∉ A) (card : %s) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧
      ∀ m ∈ Finset.Icc 1 l.length, ∀ n ∈ Finset.Icc 1 l.length,
        (l.take m).sum = (l.take n).sum → m = n :=
  Erdos475.%s %s hp A nz card
"""
MODS = {
    'PentGuards':{'Graham.Pent.Meter.Guards.critical_planes','Graham.Pent.Meter.Guards.indispensable'},
    'PentFive':{'Erdos475.omit_five','Erdos475.five_all'},
    'PentConditional':{'Graham.Pent.five_of_sweep','Erdos475.five_of_check','Erdos475.five_outer'},
    'PentSweep':{'Graham.Pent.Meter.sweep'},
    'PentLeast':{'Graham.Pent.Meter.catalogue','Graham.Pent.Meter.no_counterexample'},
    'Fin5Through509':{'Graham.Fin5.upto509'},
    'PentRows':{'Graham.Pent.rules'},
    'PentWords':{'Graham.Pent.Meter.finalCases_ok'},
}


def validate(name, output):
    if name in MODS and not MODS[name] <= output.keys():
        raise SystemExit(f'Missing expected dependency audit in module {name}')


def check(lean, env, build, kernel, parse, sweep_only=False):
    def run(tag,source):
        filename = build/(tag+'.lean')
        filename.write_text(source)
        result = subprocess.run([lean,'-j1',filename.name],cwd=build,env=env,
                                text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (build/(tag+'.log')).write_text(result.stdout)
        if result.returncode:
            raise SystemExit('Independent interface check failed\n'+result.stdout[:1700])
        return result.stdout
    # The statement and exact finite hypothesis are written out, independently
    # of the abbrev in Enunciado and of any printed name in the main sources.
    if sweep_only:
        header = 'import PentSweep\n'
        code, names = header, set()
    else:
        header = 'import '+('PentConditional' if kernel else 'PentFive')+'\n'
        code = header + 'example {p : ℕ} (h : '+CONDITION+') '
        code += CLAIM % ('A.card = p-6','five_of_check','h')
        code += '\n#print axioms Erdos475.five_of_check\n'
        code += '\nexample {p : ℕ} (bound : p ≤ 509 ∨ 22490 ≤ p) '
        code += (CLAIM % ('A.card = p-6','five_outer','')).rstrip() + ' bound\n'
        code += '\n#print axioms Erdos475.five_outer\n'
        names = {'Erdos475.five_of_check','Erdos475.five_outer'}
    if not kernel:
        code += '\nexample : '+CONDITION+' := Graham.Pent.Meter.sweep\n'
        code += '#print axioms Graham.Pent.Meter.sweep\n'
        names.add('Graham.Pent.Meter.sweep')
        if not sweep_only:
            for goal,eq in [('five_all','A.card = p-6'),('omit_five','A.card + 6 = p')]:
                code += '\nexample {p : ℕ} '+CLAIM % (eq,goal,'')
                code += '\n#print axioms Erdos475.'+goal+'\n'
                names.add('Erdos475.'+goal)
        text = run('SweepBoundary' if sweep_only else 'NativeBoundary',header + '#print '+NATIVE+'\n')
        expected = 'axiom '+NATIVE+' : decide ('+CONDITION+') = true'
        if text.split()!=expected.split():
            raise SystemExit('Unexpected native evaluation boundary\n'+text[:1000])
    actual = parse('ExternalInterface',run('SweepInterface' if sweep_only else 'ExternalInterface',code))
    if actual.keys()!=names:
        raise SystemExit('Incomplete independent interface audit')
    return actual
