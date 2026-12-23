import PentRows
import PentMiddle
import Fin5Through509

namespace Graham.Pent
open Meter
variable {p : Nat}

/-- All five-omission inputs reduce to one closed Boolean equality. -/
theorem five_of_sweep (tested : Exhausted) (pr : p.Prime) {C : List Int}
    (can : Canonical p C) (five : C.length = 5) : GrahamFor p C := by
  let : Fact p.Prime := ⟨pr⟩
  have hp := elementaryPrime p
  by_cases tiny : p ≤ 7
  · exact Mirror.trivial_end can (by omega)
  by_cases small : p ≤ 509
  · exact Fin5.upto509 hp can five small (rules hp (by omega))
  by_cases large : 22490 ≤ p
  · exact omit_5 hp can five large
  exact middle tested (by omega) (by omega) (rules hp (by omega)) can five

#print axioms five_of_sweep
end Graham.Pent

namespace Erdos475
open Graham.Bridge
variable {p : ℕ}

/-- No compiled evaluation is needed for either outer range. -/
theorem five_outer (hp : p.Prime) (A : Finset (ZMod p)) (nz : 0 ∉ A)
    (card : A.card = p-6) (range : p ≤ 509 ∨ 22490 ≤ p) :
    ∃ l : List (ZMod p), IsValidOrdering A l := by
  rcases range with small|large
  · by_cases tiny : p ≤ 5
    · exact through_four hp A nz (by omega)
    let : Fact p.Prime := ⟨hp⟩
    have pr := Graham.Pent.Meter.elementaryPrime p
    apply (equivalence A nz).mp
    exact Graham.Fin5.upto509 pr (omissions_ok A)
      (by rw [omissions_len A nz]; omega) small (Graham.Pent.rules pr (by omega))
  · exact five hp A nz card large

#print axioms five_outer

/-- The public predicate, with the finite arithmetic check factored out. -/
theorem five_of_check (tested : Graham.Pent.Meter.Exhausted) (hp : p.Prime)
    (A : Finset (ZMod p)) (nz : 0 ∉ A) (card : A.card = p-6) :
    ∃ l : List (ZMod p), IsValidOrdering A l := by
  by_cases tiny : p ≤ 5
  · exact through_four hp A nz (by omega)
  let : NeZero p := ⟨hp.ne_zero⟩
  apply (equivalence A nz).mp
  exact Graham.Pent.five_of_sweep tested hp (omissions_ok A)
    (by rw [omissions_len A nz]; omega)

#print axioms five_of_check
end Erdos475
