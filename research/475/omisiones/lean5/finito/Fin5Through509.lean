import Fin5Tables509
import Fin5TableSound

namespace Graham.Fin5

/-- Finite reduction through 509. Below 128 no geometric gate is used.
The stated premise is the construction for the three exact gate rows. -/
theorem upto509 {p : Nat} {C : List Int} (pr : IsPrime p) (canon : Canonical p C)
    (len : C.length = 5) (bound : p ≤ 509) (sol : Solves p) : GrahamFor p C := by
  by_cases small : p ≤ 127
  · exact upto127 pr canon len small
  · exact (Wide.tables509 pr (by omega) bound).complete ⟨by omega,by omega⟩ pr sol canon len

#print axioms upto509
end Graham.Fin5
