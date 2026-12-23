import Fin5P11
import Fin5P13
import Fin5P17
import Fin5P19
import Fin5P23
import Fin5P29
import Fin5P31

namespace Graham.Fin5
variable {p : Nat} {C : List Int}

theorem prime_not_mod {k : Nat} (pr : IsPrime p) (lo : 1 < k) (hi : k < p) :
    p%k ≠ 0 := by
  intro h
  have := pr.2 k (Nat.dvd_of_mod_eq_zero h)
  omega

theorem upto31 (pr : IsPrime p) (canon : Canonical p C) (len : C.length = 5)
    (bound : p ≤ 31) : GrahamFor p C := by
  by_cases small : p ≤ 7
  · exact Mirror.trivial_end canon (by omega)
  apply from_cover pr _ canon len
  have odd := odd_prime pr (by omega)
  have th := prime_not_mod (k:=3) pr (by decide) (by omega)
  have fi := prime_not_mod (k:=5) pr (by decide) (by omega)
  let good := fun n : Nat => decide (n%2 = 1 ∧ n%3 ≠ 0 ∧ n%5 ≠ 0)
  have tab : ((List.range' 8 24).filter good) = [11,13,17,19,23,29,31] := by
    decide +kernel
  have h : p ∈ (List.range' 8 24).filter good :=
    List.mem_filter.mpr ⟨List.mem_range'_1.mpr (by omega),decide_eq_true ⟨odd,th,fi⟩⟩
  rw [tab] at h
  simp at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_11
  · exact covered_13
  · exact covered_17
  · exact covered_19
  · exact covered_23
  · exact covered_29
  · exact covered_31

#print axioms upto31
end Graham.Fin5
