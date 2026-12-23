"""Fast mutation checks for the review tooling, independent of the large run."""
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import audit_interface as interface
import verify


class AuditTests(unittest.TestCase):
    def test_native_scope(self):
        for goal in ['Erdos475.omit_five', 'Erdos475.five_all', verify.SWEEP]:
            audit = "'%s' depends on axioms: [propext,\n  %s]\n" % (goal, verify.EXTRA)
            self.assertIn(verify.EXTRA, verify.reports('test', audit)[goal])
            with self.assertRaises(SystemExit):
                verify.reports('test', audit.replace(verify.EXTRA, 'Quot.sound'))
            with self.assertRaises(SystemExit):
                verify.reports('test', audit.replace(goal+"'", "Graham.Pent.rules'"))

    def test_reject_substitutions(self):
        short = 'sweep._native.native_decide.ax_1_1'
        example = "'%s' depends on axioms: [%s]\n" % (verify.SWEEP, short)
        self.assertEqual(verify.reports('test', example)[verify.SWEEP], [verify.EXTRA])
        for bad in [example.replace(short, 'sorryAx'), example.replace(short, short+', extra'),
                    'warning: incomplete proof\n'+example, example+example]:
            with self.assertRaises(SystemExit):
                verify.reports('test', bad)

    def test_premise_and_final_reports(self):
        with self.assertRaises(SystemExit):
            interface.validate('PentFive', {'Erdos475.five_of_check': []})
        with self.assertRaises(SystemExit):
            interface.validate('PentConditional', {'Erdos475.five_of_check': []})
        with self.assertRaises(SystemExit):
            interface.validate('PentSweep', {'Erdos475.five_all': [verify.EXTRA]})

    def test_reject_smaller_interval(self):
        bad = 'axiom '+verify.EXTRA+' : decide ('+interface.CONDITION.replace('0 176', '0 175')+') = true'
        with tempfile.TemporaryDirectory() as d, patch.object(interface.subprocess,'run') as command:
            command.return_value.returncode = 0
            command.return_value.stdout = bad
            with self.assertRaisesRegex(SystemExit, 'Unexpected native evaluation'):
                interface.check('lean',{},Path(d),False,verify.reports)

    def test_sorry_or_extra_native(self):
        with tempfile.TemporaryDirectory() as d:
            module = Path(d)/'Mock.lean'
            for tail in ('sorry', 'admit', 'native_decide', 'decide +native', 'Lean.ofReduceBool'):
                module.write_text('import Std\nexample : True := by '+tail+'\n')
                with self.assertRaises(SystemExit):
                    verify.order({'Mock':module}, ['Mock'])

    def test_original_predicate(self):
        with tempfile.TemporaryDirectory() as d:
            source = Path(d)/'original.lean'
            result = Path(d)/'copy.lean'
            data = verify.ORIGINAL.read_bytes()
            source.write_bytes(data)
            verify.REFERENCE['extraer'](source,result)
            self.assertIn(b'Finset.Icc 1 l.length', result.read_bytes())
            source.write_bytes(data.replace(b'Icc 1 l.length',b'Icc 0 l.length'))
            with self.assertRaises(ValueError):
                verify.REFERENCE['extraer'](source,result)


if __name__ == '__main__':
    unittest.main()
