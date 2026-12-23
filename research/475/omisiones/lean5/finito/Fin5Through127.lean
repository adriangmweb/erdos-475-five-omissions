import Fin5Through53
import Fin5P59
import Fin5P61
import Fin5P67
import Fin5P71
import Fin5P73
import Fin5P79
import Fin5P83
import Fin5P89
import Fin5P97
import Fin5P101
import Fin5P103
import Fin5P107
import Fin5P109
import Fin5P113
import Fin5P127

namespace Graham.Fin5

/- At grid index 32 the first row has an opposite pair. The second row
needs an actual word. Reject a missing word, a pair of swapped steps giving
equal prefix sums, and a trailing nonzero tag. -/
theorem grid_controls :
    let rows₁₃ := cells 13 32 33
    rows₁₃ = [[1,2,6,7,10],[1,2,6,8,9]] ∧
    readTags 13 rows₁₃ (14*(13+14*300760036739621)) = true ∧
    readTags 13 rows₁₃ 0 = false ∧
    readTags 13 rows₁₃ (14*(13+14*300760036739609)) = false ∧
    readTags 13 rows₁₃ (14*(13+14*(300760036739621+13^13))) = false := by
  decide +kernel

/-- All canonical sets of five omissions, with arbitrary total, up to 127. -/
theorem upto127 {p : Nat} {C : List Int} (pr : IsPrime p) (canon : Canonical p C)
    (len : C.length = 5) (bound : p ≤ 127) : GrahamFor p C := by
  by_cases small : p ≤ 53
  · exact upto53 pr canon len small
  apply from_cover pr _ canon len
  have odd := odd_prime pr (by omega)
  have th := prime_not_mod (k:=3) pr (by decide) (by omega)
  have fi := prime_not_mod (k:=5) pr (by decide) (by omega)
  have se := prime_not_mod (k:=7) pr (by decide) (by omega)
  have el := prime_not_mod (k:=11) pr (by decide) (by omega)
  let good := fun n : Nat =>
    decide (n%2 = 1 ∧ n%3 ≠ 0 ∧ n%5 ≠ 0 ∧ n%7 ≠ 0 ∧ n%11 ≠ 0)
  have tab : ((List.range' 54 74).filter good) =
      [59,61,67,71,73,79,83,89,97,101,103,107,109,113,127] := by
    decide +kernel
  have h : p ∈ (List.range' 54 74).filter good :=
    List.mem_filter.mpr ⟨List.mem_range'_1.mpr (by omega),decide_eq_true ⟨odd,th,fi,se,el⟩⟩
  rw [tab] at h
  simp at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_59
  · exact covered_61
  · exact covered_67
  · exact covered_71
  · exact covered_73
  · exact covered_79
  · exact covered_83
  · exact covered_89
  · exact covered_97
  · exact covered_101
  · exact covered_103
  · exact covered_107
  · exact covered_109
  · exact covered_113
  · exact covered_127

#print axioms upto127
end Graham.Fin5
