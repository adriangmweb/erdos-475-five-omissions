import Desplazar

namespace Graham.Lattice

def residual (k : Nat) (a b : Int) : Int :=
  ((k:Int)+2)^2 * N (k+2) a b - (2*(k:Int)+3)*(a+b+1)*N (k+1) a b -
    (((k:Int)+1)^2 - (a-b)^2)*N k a b

theorem residual_rule (k : Nat) (a b : Int) :
    L (residual k) a b = ((k:Int)+1)*B k a b + (a-b)*A k a b - ((k:Int)+2)*C k a b := by
  have f := rule k a b
  have g := rule (k+1) a b
  simp only [A,B,C,residual,L,T] at *
  grind only

theorem recurrence (k : Nat) : ∀ a b, residual k a b = 0 := by
  apply vanish
  · intro a b bad
    simp [residual,exterior _ bad]
  · intro a b
    obtain ⟨x,y,z⟩ := identities k a b
    rw [residual_rule,x,y,z]
    simp

theorem lower_step (k a b : Nat) (close : b=a ∨ b=a+1) :
    (2*k+3)*(a+b+1)*ballCount (k+1) a b ≤ (k+2)^2 * ballCount (k+2) a b := by
  have e := recurrence k a b
  unfold residual at e
  rw [interior,interior,interior] at e
  have nn : 0 ≤ ((k:Int)+1)^2 - ((a:Int)-b)^2 := by
    rcases close with h | h <;> rw [h] <;> grind
  have last := Int.mul_nonneg nn (Int.natCast_nonneg (ballCount k a b))
  have goal : (2*(k:Int)+3)*(a+b+1)*(ballCount (k+1) a b:Int) ≤
      ((k:Int)+2)^2 * (ballCount (k+2) a b:Int) := by omega
  apply Int.ofNat_le.mp
  simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_pow]
  exact goal

#print axioms recurrence
end Graham.Lattice
