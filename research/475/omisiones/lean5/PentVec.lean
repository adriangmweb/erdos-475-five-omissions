import Modulo
import PentTuple

namespace Graham.Pent

def V5.strong (z : V5) (p : Nat) : Prop :=
  ∀ a ∈ z.toList, ∀ b ∈ z.toList, modulo p (a+b) ≠ 0

def V5.Kills (u z : V5) (p : Nat) : Prop := modulo p (u.dot z) = 0

end Graham.Pent
