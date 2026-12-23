import Fin5Orbit
namespace Graham.Fin5
variable {p lo mid hi : Nat}

/-- Split evaluation into bounded batches without trusting a supplied partition. -/
def Band (p lo hi : Nat) : Prop :=
  ∀ a, lo ≤ a → a < hi → ∀ V ∈ rows p a, ∃ t, rowOK p V t = true

def batch (p lo hi : Nat) (table : List (List Nat)) : Bool :=
  (List.range' lo (hi-lo)).all fun a => verify p (rows p a) (table[a-lo]?.getD [])

theorem band_ok {table : List (List Nat)} (ok : batch p lo hi table = true) :
    Band p lo hi := by
  intro a lower upper V mem
  exact verify_mem (List.all_eq_true.mp ok a (List.mem_range'_1.mpr (by omega))) mem

theorem join (left : Band p lo mid) (right : Band p mid hi) : Band p lo hi := by
  intro a h₁ h₂
  by_cases lt : a < mid
  · exact left a h₁ lt
  · exact right a (by omega) h₂

theorem all_bands (h : Band p 2 p) : Covered p := by
  intro a ha
  have := List.mem_range'_1.mp ha
  exact h a (by omega) (by omega)

#print axioms all_bands
end Graham.Fin5
