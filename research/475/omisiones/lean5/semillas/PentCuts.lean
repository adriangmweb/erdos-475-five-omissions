import PentBook
import PentCutsScreen
import PentCuts10
import PentCuts20
import PentCuts30
import PentCuts22
import PentCuts33

/-!
The five grids certify 10,511 ordered pairs each, covering both
orientations and all ten slots. PentCutsScreen proves that this smaller
grid suffices for the inclusions on the full sample in PentGlobal.

To rebuild, start from the compiled PentGlobal and PentBook modules. Use
the same output directory and LEAN_PATH as for PentBook. Compile the
following suffixes in order, prefixing each with PentCuts, then compile
PentCuts itself.

    Mirror Rule Rows Screen 10 20 30 22 33

PentCutsGenerate.py regenerates the five numerical modules from
PentCutsHints.py and the local seed data. Neither Python program is
needed for kernel verification. Each batch checks an inclusion in the
union of up to four selected cuts. PentCutsRule proves that this union is
contained in the full offer. The checks include empty masks and absent
rows and use the exact positive-code convention of PentTable.
-/
namespace Graham.Pent
open CutProof

private theorem finishCuts {q : Nat} (plain : Grid baseBook q 0)
    (tile : 2 ≤ q → Grid baseBook q q) : FiniteCuts baseBook q := by
  apply reduced_full
  intro t u d r k bounds big ok
  have key : k < 10 := by unfold Allowed at ok; omega
  rcases ok.2.2.1 with h|⟨h,le,_⟩
  · subst t
    exact grid_ok plain bounds big r k key
  · subst t
    exact grid_ok (tile le) bounds big r k key

theorem cuts1 : FiniteCuts baseBook 1 := finishCuts grid10 (by intro h; omega)
theorem cuts2 : FiniteCuts baseBook 2 := finishCuts grid20 (fun _ => grid22)
theorem cuts3 : FiniteCuts baseBook 3 := finishCuts grid30 (fun _ => grid33)

#print axioms cuts1
#print axioms cuts2
#print axioms cuts3
end Graham.Pent
