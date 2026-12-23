import Fin5Small
import Fin5P37
import Fin5P41
import Fin5P43
import Fin5P47
import Fin5P53

namespace Graham.Fin5

/-- All canonical sets of five omissions, with arbitrary total, up to 53. -/
theorem upto53 {p : Nat} {C : List Int} (pr : IsPrime p) (canon : Canonical p C)
    (len : C.length = 5) (bound : p ≤ 53) : GrahamFor p C := by
  by_cases small : p ≤ 31
  · exact upto31 pr canon len small
  apply from_cover pr _ canon len
  have odd := odd_prime pr (by omega)
  have th := prime_not_mod (k:=3) pr (by decide) (by omega)
  have fi := prime_not_mod (k:=5) pr (by decide) (by omega)
  have se := prime_not_mod (k:=7) pr (by decide) (by omega)
  let good := fun n : Nat => decide (n%2 = 1 ∧ n%3 ≠ 0 ∧ n%5 ≠ 0 ∧ n%7 ≠ 0)
  have tab : ((List.range' 32 22).filter good) = [37,41,43,47,53] := by
    decide +kernel
  have h : p ∈ (List.range' 32 22).filter good :=
    List.mem_filter.mpr ⟨List.mem_range'_1.mpr (by omega),decide_eq_true ⟨odd,th,fi,se⟩⟩
  rw [tab] at h
  simp at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact covered_37
  · exact covered_41
  · exact covered_43
  · exact covered_47
  · exact covered_53

#print axioms upto53
end Graham.Fin5
