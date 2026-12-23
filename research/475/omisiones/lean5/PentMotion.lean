import PentExterior
import PentVec

namespace Graham.Pent.Meter
variable {p : Nat} {z : V5}

theorem pair_perm (j : Nat) (z : V5) : (pair j z).toList.Perm z.toList := by
  apply List.perm_iff_count.mpr
  intro x
  unfold pair
  split <;> simp only [V5.toList,List.count_cons] <;> omega

theorem triple_perm (j : Nat) (z : V5) : (perm3 j z).toList.Perm z.toList := by
  apply List.perm_iff_count.mpr
  intro x
  unfold perm3
  split <;> simp only [V5.toList,List.count_cons] <;> omega

theorem dot_pair (j : Nat) (u z : V5) :
    (pair j u).dot z = u.dot (pair j z) := by
  unfold pair
  split <;> simp only [V5.dot] <;> omega

theorem dot_triple (k : Nat) (u z : V5) :
    (rp3 k u).dot z = u.dot (perm3 k z) := by
  unfold rp3
  match k with
  | 0 | 1 | 2 | 3 | 4 => simp [perm3,V5.dot] <;> omega
  | k+5 =>
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    simp [perm3,V5.dot]
    omega

theorem dot_turn (j k : Nat) (u z : V5) :
    (turn j k u).dot z = u.dot (perm3 k (pair j z)) := by
  rw [turn,dot_pair,dot_triple]

theorem turn_perm (j k : Nat) (z : V5) :
    (perm3 k (pair j z)).toList.Perm z.toList :=
  (triple_perm k _).trans (pair_perm j z)

theorem dot_comm (u z : V5) : u.dot z = z.dot u := by simp [V5.dot,Int.mul_comm]

end Graham.Pent.Meter
