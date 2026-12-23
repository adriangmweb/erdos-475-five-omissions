import Transicion
namespace Graham

variable {s t u : Cut} {n E d e : Nat}

theorem stuck_eq (v : Valid s n E) (blocked : ¬OpenCut s) : s.L = s.R := by
  have le : ∀ j, s.L j ≤ s.R j := by
    intro j
    apply Classical.byContradiction
    intro h
    have := v.capacity j
    apply blocked
    refine ⟨j, by omega, by omega, ?_⟩
    intro tie
    have := v.ties j tie
    omega
  funext j
  have := le j
  by_cases hj : n ≤ j
  · have := v.outside j hj
    omega
  · apply Classical.byContradiction
    intro h
    have hl := total_strict (n:=n) (d:=j) (fun k _ => le k) (by omega) (by omega)
    have := v.balance
    omega

theorem stuck_tie (blocked : ¬OpenCut s) (j : Nat) (l : s.L j = 1) (r : s.R j = 1) :
    s.tied j := by
  apply Classical.byContradiction
  exact fun h => blocked ⟨j, by omega, by omega, h⟩

theorem forced (v : Valid s n E) (m : Legal s d) (tr : Advance s t d)
    (blocked : ¬OpenCut t) (j : Nat) :
    s.L j = added s d (j+2) + point d j := by
  have eq := stuck_eq (tr.valid v m) blocked
  rw [tr.left, eq, tr.right]

theorem unique_bad (v : Valid s n E)
    (m : Legal s d) (tr : Advance s t d) (blocked : ¬OpenCut t)
    (m' : Legal s e) (tr' : Advance s u e) (blocked' : ¬OpenCut u) : d = e := by
  have avoid : ∀ i j, s.L i = added s i (i+2) + point i i →
      s.L i = added s j (i+2) + point j i → i ≤ j := by
    intro i j h h'
    unfold added point at h h'
    split at h <;> split at h <;> split at h' <;> split at h' <;> omega
  exact Nat.le_antisymm
    (avoid d e (forced v m tr blocked d) (forced v m' tr' blocked' d))
    (avoid e d (forced v m' tr' blocked' e) (forced v m tr blocked e))

theorem saturation (v : Valid s n E) (m : Legal s d) (tr : Advance s t d)
    (only : ∀ j, Legal s j → j = d) (blocked : ¬OpenCut t) :
    ∀ j, 0 < added s d (j+2) → added s d j = 2 := by
  intro j hj
  have eq := stuck_eq (tr.valid v m) blocked
  have h := forced v m tr blocked j
  have cap := v.capacity j
  by_cases same : j = d
  · subst j
    have l : s.L d = 2 := by simp [point] at h; omega
    have r := m.2.1
    have nonzero : s.R d ≠ 0 := by
      intro rz
      have f := tr.left d
      simp [point] at f
      have l' : t.L (d+1) = 1 := by omega
      exact tr.isolated l rz (stuck_tie blocked (d+1) l' (by rw [←eq]; exact l'))
    simp [added, point]
    omega
  · have notLegal : ¬ Legal s j := fun h' => same (only j h')
    have r : s.R j = 2 := by
      apply Classical.byContradiction
      intro h'
      have tie : s.tied j := by
        apply Classical.byContradiction
        exact fun nt => notLegal ⟨by omega, by omega, nt⟩
      have f := tr.left j
      simp [point, same] at f
      have l := (v.ties j tie).1
      have l' : t.L (j+1) = 1 := by omega
      exact tr.untouched j same tie (stuck_tie blocked (j+1) l' (by rw [←eq]; exact l'))
    simp [added, point, same, r]

theorem sparse {S : Nat → Nat} (sat : ∀ j, 0 < S (j+2) → S j = 2)
    (i : Nat) (hi : S i < 2) (j : Nat) (hj : i < j) (par : i % 2 = j % 2) :
    S j = 0 := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have dj : j-2+2 = j := by omega
    by_cases hz : 0 < S j
    · have h := sat (j-2) (by rw [dj]; exact hz)
      by_cases small : i = j-2
      · rw [←small] at h
        omega
      · have := ih (j-2) (by omega) (by omega) (by omega)
        omega
    · omega

theorem energy_of_zero (v : Valid s n E) (eq : s.L = s.R)
    (z : total n s.R = 0) : E = 0 := by
  have hz : total n (weight s.R) = 0 := by
    apply total_zero
    intro j hj
    have h := total_elem (f:=s.R) hj
    have h' : s.R j = 0 := by omega
    simp [weight, h']
  have en := v.energy
  rw [eq] at en
  omega

theorem no_sparse_symmetry (v : Valid s (n+1) E) (big : 1 < E)
    (eq : s.L = s.R) {S : Nat → Nat} (fit : ∀ j, s.R j = S (j+1))
    (first : S 0 + S 1 = 2) (sat : ∀ j, 0 < S (j+2) → S j = 2) : False := by
  have par := v.parity
  rw [eq] at par
  have ev : S 0 < 2 → total (n+1) (oddPart s.R) = 0 := by
    intro small
    apply total_zero
    intro j _
    unfold oddPart
    split
    · rw [fit]
      exact sparse sat 0 small (j+1) (by omega) (by omega)
    · rfl
  have od : S 1 < 2 → ∀ j, 0 < j → j % 2 = 0 → s.R j = 0 := by
    intro small j hj pj
    rw [fit]
    exact sparse sat 1 small (j+1) (by omega) (by omega)
  by_cases two : S 0 = 2
  · have z : total (n+1) (evenPart s.R) = 0 := by
      apply total_zero
      intro j _
      unfold evenPart
      split
      · next h =>
          by_cases hj : j = 0
          · subst j
            rw [fit]
            change S 1 = 0
            omega
          · exact od (by omega) j (by omega) h
      · rfl
    have := total_split (n+1) s.R
    have := energy_of_zero v eq (by omega)
    omega
  have h0 := ev (by omega)
  have h1 := total_elem (f:=evenPart s.R) (n:=n+1) (d:=0) (by omega)
  have h2 : evenPart s.R 0 = S 1 := by simp [evenPart, fit]
  have z1 : S 1 = 1 := by omega
  have zero : ∀ j, 0 < j → s.R j = 0 := by
    intro j hj
    by_cases h : j % 2 = 0
    · exact od (by omega) j hj h
    · rw [fit]
      exact sparse sat 0 (by omega) (j+1) (by omega) (by omega)
  have w : total (n+1) (weight s.R) = 0 := by
    apply total_zero
    intro j _
    by_cases hj : j = 0
    · subst j
      simp [weight]
    · simp [weight, zero j (by omega)]
  have en := v.energy
  rw [eq] at en
  have := total_split (n+1) s.R
  omega

/-- De cualquier corte abierto de energía mayor que dos se elige un movimiento
que deja una continuación, para cualquier actualización admisible de caminos. -/
theorem local_step (v : Valid s n E) (big : 2 < E) (opened : OpenCut s) :
    ∃ d, Legal s d ∧ ∀ t, Advance s t d → OpenCut t := by
  obtain ⟨d,m⟩ := opened
  by_cases ok : ∀ t, Advance s t d → OpenCut t
  · exact ⟨d,m,ok⟩
  have bad : ∃ t, Advance s t d ∧ ¬OpenCut t := by
    apply Classical.byContradiction
    intro h
    exact ok (fun t step => Classical.byContradiction (fun q => h ⟨t,step,q⟩))
  obtain ⟨t,tr,blocked⟩ := bad
  have other : ∃ e, Legal s e ∧ e ≠ d := by
    apply Classical.byContradiction
    intro impossible
    have only : ∀ j, Legal s j → j = d := fun j h =>
      Classical.byContradiction (fun diff => impossible ⟨j,h,diff⟩)
    have val := tr.valid v m
    have eq := stuck_eq val blocked
    have first := tr.start
    rw [eq, tr.right] at first
    exact no_sparse_symmetry val (by omega) eq tr.right
      (by rw [Nat.add_comm]; exact first) (saturation v m tr only blocked)
  obtain ⟨e,m',ne⟩ := other
  refine ⟨e,m',?_⟩
  intro u tr'
  apply Classical.byContradiction
  exact fun q => ne (unique_bad v m' tr' q m tr blocked)

#print axioms local_step
#print axioms unique_bad
end Graham
