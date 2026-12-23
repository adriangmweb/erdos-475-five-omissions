import Traslado
import Omisiones
import Densos

namespace Erdos475
open Graham.Bridge
variable {p k : ℕ}

/-- k+1 omisiones entre los elementos no nulos, para cualquier k positivo. -/
theorem effective (hp : p.Prime) (A : Finset (ZMod p)) (nz : 0 ∉ A)
    (card : p = A.card + k + 2) (positive : 0 < k)
    (limit : 16^k * (Graham.fac k)^3 + 5*k*Graham.fac (2*k) < p*Graham.fac (2*k)) :
    ∃ l : List (ZMod p), IsValidOrdering A l := by
  let : NeZero p := ⟨hp.ne_zero⟩
  apply (equivalence A nz).mp
  exact Graham.effective ⟨hp.two_le,hp.eq_one_or_self_of_dvd⟩ (omissions_ok A)
    (by rw [omissions_len A nz]; omega) positive limit

theorem five (hp : p.Prime) (A : Finset (ZMod p)) (nz : 0 ∉ A)
    (card : A.card = p-6) (limit : 22490 ≤ p) :
    ∃ l : List (ZMod p), IsValidOrdering A l := by
  let : NeZero p := ⟨hp.ne_zero⟩
  apply (equivalence A nz).mp
  exact Graham.omit_5 ⟨hp.two_le,hp.eq_one_or_self_of_dvd⟩ (omissions_ok A)
    (by rw [omissions_len A nz]; omega) limit

theorem six (hp : p.Prime) (A : Finset (ZMod p)) (nz : 0 ∉ A)
    (card : A.card = p-7) (limit : 499347 ≤ p) :
    ∃ l : List (ZMod p), IsValidOrdering A l := by
  let : NeZero p := ⟨hp.ne_zero⟩
  apply (equivalence A nz).mp
  exact Graham.omit_6 ⟨hp.two_le,hp.eq_one_or_self_of_dvd⟩ (omissions_ok A)
    (by rw [omissions_len A nz]; omega) limit

/-- Faltan, como máximo, cuatro de los p-1 residuos no nulos. -/
theorem through_four (hp : p.Prime) (A : Finset (ZMod p)) (nz : 0 ∉ A)
    (card : p ≤ A.card + 5) : ∃ l : List (ZMod p), IsValidOrdering A l := by
  let : NeZero p := ⟨hp.ne_zero⟩
  apply (equivalence A nz).mp
  exact Graham.through_four ⟨hp.two_le,hp.eq_one_or_self_of_dvd⟩ (omissions_ok A)
    (by rw [omissions_len A nz]; omega)

#print axioms through_four
#print axioms effective
#print axioms five
#print axioms six
end Erdos475
