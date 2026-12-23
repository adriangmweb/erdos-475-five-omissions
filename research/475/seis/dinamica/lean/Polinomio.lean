import Recuento
namespace Graham

/-- La capa k y los dos bordes determinan la capa k+1 por diferencias
mixtas. Se usa una escala entera para evitar divisiones en los polinomios. -/
theorem count_unique {k d : Nat} {f g : Nat → Nat → Nat}
    (prev : ∀ a b, d * ballCount k a b = f a b)
    (base : g 0 0 = (k+1)*d)
    (left : ∀ a, g (a+1) 0 = g a 0 + (k+1) * f (a+1) 0)
    (right : ∀ b, g 0 (b+1) = g 0 b + (k+1) * f 0 (b+1))
    (mixed : ∀ a b, g (a+1) (b+1) + g a b + (k+1) * f a b =
        g (a+1) b + g a (b+1) + (k+1) * f (a+1) (b+1)) :
    ∀ a b, (k+1)*d * ballCount (k+1) a b = g a b := by
  let c := (k+1)*d
  have next : ∀ a b, c * ballCount k a b = (k+1) * f a b := by
    intro a b
    rw [←prev,Nat.mul_assoc]
  intro a
  induction a with
  | zero =>
    intro b
    induction b with
    | zero => rw [count_base,Nat.mul_one,base]
    | succ b ih =>
      rw [count_right,Nat.mul_add,ih,next,right]
  | succ a outer =>
    intro b
    induction b with
    | zero => rw [count_left,Nat.mul_add,outer,next,left]
    | succ b inner =>
      have eq := congrArg (fun x => c*x) (count_corner k a b)
      change c * ballCount (k+1) (a+1) (b+1) = _
      change c * ballCount (k+1) (a+1) b = _ at inner
      have ha := outer b
      have hb := outer (b+1)
      change c * ballCount (k+1) a b = _ at ha
      change c * ballCount (k+1) a (b+1) = _ at hb
      simp only [Nat.mul_add,next,inner,ha,hb] at eq
      have := mixed a b
      omega

def area0 (_ _ : Nat) := 1
theorem area0_eq (a b : Nat) : 1 * ballCount 0 a b = area0 a b := rfl

end Graham
