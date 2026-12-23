import Corte
namespace Graham

variable {s t : Cut} {n E d : Nat}

theorem Legal.inside (v : Valid s n E) (m : Legal s d) : d < n := by
  apply Classical.byContradiction
  intro h
  have := v.outside d (by omega)
  have := m.1
  omega

theorem Legal.fits (v : Valid s n E) (m : Legal s d) : d < E := by
  have di := m.inside v
  have a := total_elem (f:=s.L) di
  have b := v.balance
  have c := v.energy
  have e := total_elem (f:=weight s.L) di
  have f : d ≤ weight s.L d := by
    have := Nat.mul_le_mul_left d m.1
    simp [weight] at this ⊢
    exact this
  have := m.1
  omega

theorem Advance.valid (tr : Advance s t d) (v : Valid s n E) (m : Legal s d) :
    Valid t (n+1) (E-1) := by
  have di := m.inside v
  have out : ∀ j, n ≤ j → added s d j = 0 := by
    intro j h
    have hne : j ≠ d := by omega
    simp [added, (v.outside j h).2, point, hne]
  have z : t.R n = 0 := by rw [tr.right, out _ (by omega)]
  have l : ∀ j, s.L j = shift t.L j + point d j := tr.left
  have r : ∀ j, added s d j = s.R j + point d j := fun _ => rfl
  have eq : shift (added s d) = t.R := funext (fun j => (tr.right j).symm)
  have massL := total_add n l
  have massR := total_add n r
  have pt := total_point di
  have av := v.balance
  have init := tr.start
  have tL := total_shift n t.L
  have tR := total_shift n (added s d)
  rw [eq, total, out n (by omega)] at tR
  constructor
  · intro j hj
    have jpos : j = j-1+1 := by omega
    have h := tr.left (j-1)
    have h1 := v.outside (j-1) (by omega)
    rw [←jpos] at h
    rw [tr.right, out _ (by omega)]
    omega
  · intro j
    constructor
    · cases j with
      | zero => omega
      | succ k =>
        have := tr.left k
        have := v.capacity k
        omega
    · rw [tr.right]
      unfold added point
      have := v.capacity (j+1)
      have := m.2.1
      split
      · next h => rw [h]; omega
      · omega
  · exact tr.ties
  · rw [tL, total, z]
    omega
  · have w1 := total_weight_add n l
    have w2 := total_weight_add n r
    have w3 := total_weight_shift n t.L
    have w4 := total_weight_shift n (added s d)
    have w5 : weight (added s d) n = 0 := by simp [weight, out n (by omega)]
    have w6 : weight t.R n = 0 := by simp [weight, z]
    have w7 : total (n+1) (weight t.R) = total n (weight t.R) := by
      rw [total, w6, Nat.add_zero]
    have w8 : total (n+1) t.R = total n t.R := by rw [total, z, Nat.add_zero]
    have w9 := total_weight_point di
    rw [eq, total, w5] at w4
    have := v.energy
    omega
  · have c1 := total_even_add n l
    have c2 := total_even_add n r
    have c3 := total_odd_shift n t.L
    have c4 := total_odd_shift n (added s d)
    have c5 : oddPart (added s d) n = 0 := by simp [oddPart, out n (by omega)]
    have c6 : evenPart t.R n = 0 := by simp [evenPart, z]
    have c7 := total_split n (added s d)
    have c8 := total_split n s.L
    have c9 := v.parity
    rw [eq, total, c5] at c4
    rw [c3, total, c6]
    have := m.fits v
    omega

end Graham
