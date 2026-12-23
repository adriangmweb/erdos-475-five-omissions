import Recuento
namespace Graham

theorem bernoulli_nat (x k : Nat) :
    (x+5)*(x+5)^k ≤ (x+5)*x^k + 5*k*(x+5)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step := Nat.mul_le_mul_left (x+5) ih
    have le := Nat.mul_le_mul_left (5*(x+5)) (Nat.pow_le_pow_left (n:=x) (m:=x+5) (by omega) k)
    rw [Nat.pow_succ,Nat.pow_succ]
    have eq : (x+5)*((x+5)*x^k + 5*k*(x+5)^k) + 5*(x+5)*(x+5)^k =
      (x+5)*(x^k*x) + 5*(k+1)*((x+5)^k*(x+5)) + 5*(x+5)*x^k := by grind only
    rw [←Nat.mul_assoc (x+5) ((x+5)^k),Nat.mul_comm _ (x+5)]
    omega

theorem estimate {p k d e H N : Nat} (hp : 7 ≤ p) (cover : p-5 ≤ 8*(H+1))
    (limit : 16^k*d+5*k*e < p*e)
    (low : e*(H+1)^k ≤ 2^k*(d*N)) : p^k < p*N := by
  have bern := bernoulli_nat (p-5) k
  rw [Nat.sub_add_cancel (by omega)] at bern
  have small : e*(p-5)^k ≤ 16^k*d*N := by
    calc
      _ ≤ e*(8*(H+1))^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cover k)
      _ = 8^k*(e*(H+1)^k) := by rw [Nat.mul_pow]; grind only
      _ ≤ 8^k*(2^k*(d*N)) := Nat.mul_le_mul_left _ low
      _ = 16^k*d*N := by rw [←Nat.mul_assoc,←Nat.mul_pow,Nat.mul_assoc]
  have z := Nat.mul_lt_mul_of_pos_right limit (Nat.pow_pos (by omega : 0 < p) (n:=k))
  apply Classical.byContradiction
  intro fail
  have a : p*N ≤ p^k := by omega
  have less : p*e*p^k ≤ (16^k*d+5*k*e)*p^k := by
    calc
      _ = e*(p*p^k) := by grind only
      _ ≤ e*(p*(p-5)^k+5*k*p^k) := Nat.mul_le_mul_left _ bern
      _ = p*(e*(p-5)^k)+5*k*e*p^k := by grind only
      _ ≤ p*(16^k*d*N)+5*k*e*p^k := Nat.add_le_add_right (Nat.mul_le_mul_left _ small) _
      _ = 16^k*d*(p*N)+5*k*e*p^k := by grind only
      _ ≤ 16^k*d*p^k+5*k*e*p^k := Nat.add_le_add_right (Nat.mul_le_mul_left _ a) _
      _ = _ := by rw [Nat.add_mul]
  omega

theorem dense {p k d e : Nat} {C : List Int} {f : Nat → Nat → Nat}
    (pr : IsPrime p) (c : Canonical p C) (card : C.length = k+1)
    (positive : 0 < k) (high : k+3 < p) (hp : 7 ≤ p)
    (limit : 16^k*d+5*k*e < p*e)
    (poly : ∀ a b, d*ballCount k a b = f a b)
    (lo : ∀ a, e*(a+a+1)^k ≤ 2^k*f a a)
    (hi : ∀ a, e*(a+(a+1)+1)^k ≤ 2^k*f a (a+1)) : GrahamFor p C := by
  let H := (p-7)/8
  let a := H/2
  let b := H-a
  have eq : a+b=H := by unfold a b; omega
  have halves : b=a ∨ b=a+1 := by unfold a b; omega
  have odd := odd_prime pr (by omega)
  have size : 8*(a+b)+7 ≤ p := by rw [eq]; unfold H; omega
  have cover : p-5 ≤ 8*(H+1) := by unfold H; omega
  refine finite_ball pr c (by omega) (by omega) size ?_
  rw [card,Nat.add_sub_cancel]
  apply estimate hp cover limit
  rw [poly,←eq]
  rcases halves with h | h
  · rw [h]; exact lo a
  · rw [h]; exact hi a

end Graham
