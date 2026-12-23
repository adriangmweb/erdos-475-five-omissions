import Modulo

namespace Graham

/-- El intervalo usado por la formulación con sumas de prefijos es [1,|D|]. -/
theorem prefixes_iff (p : Nat) (D : List Int) :
    ((partials D).map (modulo p)).Nodup ↔
      ∀ m, 1 ≤ m → m ≤ D.length → ∀ n, 1 ≤ n → n ≤ D.length →
        modulo p (D.take m).sum = modulo p (D.take n).sum → m = n := by
  let S := (partials D).map (modulo p)
  have size : S.length = D.length := by simp [S,partials]
  have entry (i : Nat) (hi : i < S.length) :
      S[i] = modulo p (D.take (i+1)).sum := by
    unfold S partials at hi ⊢
    rw [List.getElem_map,List.getElem_tail,List.getElem_scanl,List.sum_eq_foldl]
  change S.Pairwise (· ≠ ·) ↔ _
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h m hm tm n hn tn eq
    have r : S[m-1]'(by omega) = S[n-1]'(by omega) := by
      rw [entry,entry,Nat.sub_add_cancel hm,Nat.sub_add_cancel hn,eq]
    by_cases sm : m<n
    · exact (h (m-1) (n-1) (by omega) (by omega) (by omega) r).elim
    by_cases sn : n<m
    · exact (h (n-1) (m-1) (by omega) (by omega) (by omega) r.symm).elim
    omega
  · intro h i j hi hj lt eq
    rw [entry,entry] at eq
    have := h (i+1) (by omega) (by omega) (j+1) (by omega) (by omega) eq
    omega

#print axioms prefixes_iff
end Graham
