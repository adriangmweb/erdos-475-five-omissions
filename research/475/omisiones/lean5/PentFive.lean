import PentConditional
import PentSweep

namespace Erdos475

/-- Five omissions among the nonzero elements, with no restriction
on their sum and no size threshold for the prime. -/
theorem five_all {p : ℕ} (hp : p.Prime) (A : Finset (ZMod p))
    (nz : 0 ∉ A) (card : A.card = p-6) :
    ∃ l : List (ZMod p), IsValidOrdering A l :=
  five_of_check Graham.Pent.Meter.sweep hp A nz card

/-- Equivalent cardinality statement for exactly five omissions. -/
theorem omit_five {p : ℕ} (hp : p.Prime) (A : Finset (ZMod p))
    (nz : 0 ∉ A) (card : A.card + 6 = p) :
    ∃ l : List (ZMod p), IsValidOrdering A l :=
  five_all hp A nz (by omega)

#print axioms five_all
#print axioms omit_five
end Erdos475
