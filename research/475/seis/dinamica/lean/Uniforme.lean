import Recurrencia
import Cota

namespace Graham

def fac : Nat → Nat
 | 0 => 1
 | k+1 => (k+1) * fac k

theorem ball_lower (a b : Nat) (close : b=a ∨ b=a+1) (k : Nat) :
    fac (2*k) * (a+b+1)^k ≤ 2^k * ((fac k)^3 * ballCount k a b) := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    have step : (2*k+1)*(a+b+1)*ballCount k a b ≤ (k+1)^2 * ballCount (k+1) a b := by
      cases k with
      | zero =>
        rw [Nat.zero_add,Lattice.firstN,show ballCount 0 a b = 1 from rfl]
        simp
      | succ k =>
        rw [show 2*(k+1)+1 = 2*k+3 by omega]
        exact Lattice.lower_step k a b close
    have e : fac (2*(k+1)) = (2*(k+1))*(2*k+1)*fac (2*k) := by
      rw [show 2*(k+1) = 2*k+1+1 by omega,fac,fac,Nat.mul_assoc]
    calc
      _ = (2*(k+1)*(2*k+1)*(a+b+1)) * (fac (2*k)*(a+b+1)^k) := by
        rw [e,Nat.pow_succ]
        grind only
      _ ≤ (2*(k+1)*(2*k+1)*(a+b+1)) * (2^k * ((fac k)^3 * ballCount k a b)) :=
        Nat.mul_le_mul_left _ ih
      _ = 2^(k+1)*(k+1)*(fac k)^3 * ((2*k+1)*(a+b+1)*ballCount k a b) := by
        rw [Nat.pow_succ 2 k]
        grind only
      _ ≤ 2^(k+1)*(k+1)*(fac k)^3 * ((k+1)^2 * ballCount (k+1) a b) :=
        Nat.mul_le_mul_left _ step
      _ = _ := by rw [show fac (k+1) = (k+1)*fac k from rfl]; grind only

/-- El límite es p > 16^k (k!)^3/(2k)! + 5k, con k=t-1. -/
theorem effective {p k : Nat} {C : List Int}
    (pr : IsPrime p) (c : Canonical p C) (card : C.length = k+1)
    (positive : 0 < k)
    (limit : 16^k * (fac k)^3 + 5*k*fac (2*k) < p*fac (2*k)) : GrahamFor p C := by
  have large : 5*k < p := Nat.lt_of_mul_lt_mul_right (by
    exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) limit)
  have hp : 7 ≤ p := by
    by_cases small : k=1
    · rw [small] at limit
      change 16*1+5*2 < p*2 at limit
      omega
    · omega
  have odd := odd_prime pr (by omega)
  let H := (p-7)/8
  let a := H/2
  let b := H-a
  have eq : a+b=H := by unfold a b; omega
  have halves : b=a ∨ b=a+1 := by unfold a b; omega
  have size : 8*(a+b)+7 ≤ p := by rw [eq]; unfold H; omega
  have cover : p-5 ≤ 8*(H+1) := by unfold H; omega
  refine finite_ball pr c (by omega) (by omega) size ?_
  rw [card,Nat.add_sub_cancel]
  apply estimate hp cover limit
  rw [←eq]
  exact ball_lower a b halves k

#print axioms ball_lower
#print axioms effective
end Graham
