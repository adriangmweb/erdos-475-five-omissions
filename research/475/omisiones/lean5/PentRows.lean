import PentGate
import PentCuts

namespace Graham.Pent

theorem all_cuts : ∀ q, 1 ≤ q ∧ q ≤ 3 → FiniteCuts baseBook q := by
  intro q h
  rcases (show q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl|rfl|rfl
  · exact cuts1
  · exact cuts2
  · exact cuts3

theorem rules {p : Nat} (pr : IsPrime p) (large : 3 ≤ p) : Fin5.Solves p :=
  solves_gate (odd_prime pr (by omega)) large all_cuts

#print axioms rules
end Graham.Pent
