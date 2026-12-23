import Asignacion
namespace Graham

theorem odds_as_range (k : Nat) : odds k = List.range' 1 k 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have eq : odds (k+1) = odds k ++ [2*k+1] := by simp [odds,List.range_succ]
    rw [eq,ih,List.range'_concat,Nat.add_comm 1]

theorem length_sum (M : List Nat) (pos : ∀ c ∈ M, 0 < c) : M.length ≤ M.sum := by
  induction M with
  | nil => exact Nat.le_refl 0
  | cons x l ih =>
    have a := pos x List.mem_cons_self
    have := ih (fun c h => pos c (List.mem_cons_of_mem _ h))
    rw [List.sum_cons,List.length_cons]
    omega

theorem entry_sum (M : List Nat) (pos : ∀ c ∈ M, 0 < c) (x : Nat) (hx : x ∈ M) :
    x + M.length ≤ M.sum + 1 := by
  induction M with
  | nil => contradiction
  | cons y l ih =>
    have a := pos y List.mem_cons_self
    have less : ∀ c ∈ l, 0 < c := fun c h => pos c (List.mem_cons_of_mem _ h)
    rw [List.sum_cons,List.length_cons]
    rcases List.mem_cons.mp hx with same | tail
    · have := length_sum l less
      omega
    · have := ih less tail
      omega

theorem fold_plan {M : List Nat} {n b : Nat} (up : M.Pairwise (· < ·))
    (pos : ∀ c ∈ M, 0 < c) (size : n = 2*M.sum+b) (hb : 0 < b) :
    ∃ es, Folds n b M es ∧ (∀ c ∈ M, ∃ t ∈ es.map Prod.snd, c+1+2*M.length ≤ t+4) := by
  let sentinel := if b ∈ M then b else 0
  have keep : ∀ x ∈ M, x+1 ≤ sentinel → sentinel ∈ M := by
    intro x h hx
    unfold sentinel at *
    split at hx <;> split <;> first | assumption | contradiction | omega
  obtain ⟨es,p⟩ := assign sentinel 1 M (by decide) (by decide) up keep
  refine ⟨es,⟨p.src,up,p.dst,?_,?_,?_⟩,p.high⟩
  · intro e he
    have ⟨mem,lo,hi⟩ := p.limits (by decide) e he
    have := pos e.1 mem
    have := entry_sum M pos e.1 mem
    omega
  · rw [odds_as_range]
    exact p.widths
  · by_cases s : b ∈ M
    · have eq : sentinel = b := by simp [sentinel,s]
      right
      rw [←eq]
      exact p.avoid
    · exact Or.inl s

/-- La semilla con todos los pliegues queda completada si b está lejos
o hay una marca al menos cinco. El complemento es una familia finita. -/
theorem folded_completion {M : List Nat} {n b : Nat} (up : M.Pairwise (· < ·))
    (pos : ∀ c ∈ M, 0 < c) (size : n = 2*M.sum+b) (hb : 0 < b)
    (large : 2*M.length+1 < b ∨ ∃ c ∈ M, 5 ≤ c) :
    ∃ es final, Folds n b M es ∧ Adds n M.length ((0,b)::es) final ∧ Cycle n final := by
  obtain ⟨es,h,high⟩ := fold_plan up pos size hb
  have room := length_sum M pos
  have remote : ∃ t, 2*M.length+1 < t ∧ (t = b ∨ t ∈ es.map Prod.snd) := by
    rcases large with e | ⟨c,m,hc⟩
    · exact ⟨b,e,Or.inl rfl⟩
    · obtain ⟨t,mt,hi⟩ := high c m
      exact ⟨t,by omega,Or.inr mt⟩
  obtain ⟨final,add,fin⟩ := h.graph size hb (by omega) remote
  exact ⟨es,final,h,add,fin⟩

#print axioms folded_completion
end Graham
