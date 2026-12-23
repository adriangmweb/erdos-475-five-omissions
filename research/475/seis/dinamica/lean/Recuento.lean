import Diferencias
namespace Graham

def ballCount (k A B : Nat) := (ball k A B).length

theorem finite_ball {p A B : Nat} {C : List Int} (pr : IsPrime p) (c : Canonical p C)
    (low : 2 ≤ C.length) (high : C.length+2 < p)
    (size : 8*(A+B)+7 ≤ p) (big : p^(C.length-1) < p * ballCount (C.length-1) A B) :
    GrahamFor p C := by
  have odd := odd_prime pr (by omega)
  apply reduce_to_zero pr odd c low high
  intro D good len sum
  cases D with
  | nil => simp at len; omega
  | cons x tail =>
    rw [←len,List.length_cons,Nat.add_sub_cancel] at big
    obtain ⟨i,j,u,v,lt,top,valid1,valid2,eq⟩ :=
      collision (p:=p) (A:=A) (B:=B) tail (by omega) big
    have d := diff_size u v
    have up : upper (diffVec u v) ≤ A+B := by
      have := valid1.pos
      have := valid2.neg
      omega
    have down : lower (diffVec u v) ≤ A+B := by
      have := valid1.neg
      have := valid2.pos
      omega
    have bound := size_closed _ _ up down
    have rep := code_diff (by omega) (Nat.le_of_lt lt) valid1.dim valid2.dim eq
    refine representatives good pr (pr.coprime (a:=j-i) (by omega) (by omega))
      (extend_head rep sum) ?_ odd (by omega)
    rw [List.sum_cons]
    omega

theorem count_rule (k A B : Nat) :
    ballCount (k+1) A B =
    total (A+1) (fun i => ballCount k i B) + total B (fun j => ballCount k A j) := by
  have sums (s : Nat) (f : Nat → Nat) : ((List.range s).map f).sum = total s f := by
    induction s with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.sum_append,ih,total]
      simp
  unfold ballCount
  rw [ball,List.length_append,List.length_flatMap,List.length_flatMap]
  simp only [List.length_map]
  rw [sums,sums]

theorem count_left (k a : Nat) : ballCount (k+1) (a+1) 0 =
    ballCount (k+1) a 0 + ballCount k (a+1) 0 := by
  rw [count_rule,count_rule k a]
  simp [total]

theorem count_right (k b : Nat) : ballCount (k+1) 0 (b+1) =
    ballCount (k+1) 0 b + ballCount k 0 (b+1) := by
  rw [count_rule,count_rule k 0 b]
  simp only [total]
  omega

theorem count_corner (k a b : Nat) :
    ballCount (k+1) (a+1) (b+1) + ballCount (k+1) a b + ballCount k a b =
    ballCount (k+1) (a+1) b + ballCount (k+1) a (b+1) + ballCount k (a+1) (b+1) := by
  rw [count_rule,count_rule k a b,count_rule k (a+1) b,count_rule k a (b+1)]
  simp only [total]
  omega

theorem count_base (k : Nat) : ballCount k 0 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [count_rule]
    simp [total,ih]

#print axioms finite_ball
end Graham
