import Cajas
namespace Graham

theorem mod_add (p : Nat) (x y : Int) :
    modulo p (x+y) = modulo p (modulo p x + modulo p y) :=
  Int.add_emod _ _ _

theorem mod_sum (p : Nat) (v : List Int) : modulo p v.sum = modulo p (v.map (modulo p)).sum := by
  induction v with
  | nil => rfl
  | cons c t ih =>
    rw [List.sum_cons,List.map_cons,List.sum_cons,mod_add p c,ih]
    unfold modulo
    rw [Int.add_emod_emod]

theorem scale_sum (p a : Nat) (v : List Int) :
    scale p a v.sum = modulo p (v.map (scale p a)).sum := by
  induction v with
  | nil => simp [scale,modulo]
  | cons c t ih =>
    rw [List.sum_cons,List.map_cons,List.sum_cons,scale_add,ih]
    exact Int.add_emod_emod _ _ _

theorem mod_diff (p : Nat) (x y : Int) :
    modulo p (modulo p x - modulo p y) = modulo p (x-y) := by
  unfold modulo
  rw [Int.emod_sub_emod,Int.sub_emod_emod]

theorem scale_diff {a b : Nat} (p : Nat) (x : Int) (le : a ≤ b) :
    modulo p (scale p b x - scale p a x) = scale p (b-a) x := by
  unfold scale
  rw [mod_diff,←Int.sub_mul, Int.ofNat_sub le]

theorem norm_sum {v : List Int} {L : Nat} (bound : ∀ x ∈ v, x.natAbs < L) :
    sizeAbs v ≤ v.length*(L-1) := by
  induction v with
  | nil => simp [sizeAbs]
  | cons x t ih =>
    have := bound x List.mem_cons_self
    have := ih (fun y h => bound y (List.mem_cons_of_mem _ h))
    rw [size_add,List.length_cons,Nat.succ_mul]
    omega

theorem extend_head {x : Int} {y z : List Int} {p a : Nat}
    (tail : y.map (modulo p) = z.map (scale p a)) (sum : modulo p (x::z).sum = 0) :
    (-y.sum::y).map (modulo p) = (x::z).map (scale p a) := by
  have zero : scale p a (x::z).sum = 0 := by
    have gz : modulo p (x::z).sum = modulo p 0 := by rw [sum]; simp [modulo]
    exact (scale_eq gz a).trans (scale_zero p a)
  have reduced := (mod_sum p y).trans ((congrArg (fun l : List Int => modulo p l.sum) tail).trans
    (scale_sum p a z).symm)
  rw [List.sum_cons,scale_add,←reduced] at zero
  have h : modulo p (scale p a x + y.sum) = 0 := by
    unfold modulo at *
    rw [Int.add_emod_emod] at zero
    exact zero
  have eq : modulo p (scale p a x) = modulo p (-y.sum) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    rw [Int.sub_neg]
    exact h
  have same : modulo p (scale p a x) = scale p a x := mod_mod _ _
  rw [same] at eq
  rw [List.map_cons,List.map_cons,tail,eq]

def BoxBound (p t : Nat) : Prop :=
  2 ≤ t ∧ 48*(t-1)+7 ≤ p ∧ (8*(t-1)+1)^(t-1) < p

theorem box_zero {p : Nat} {C : List Int} (pr : IsPrime p) (odd : p%2 = 1)
    (c : Canonical p C) (sum : modulo p C.sum = 0)
    (bound : BoxBound p C.length) : GrahamFor p C := by
  cases C with
  | nil => simp [BoxBound] at bound
  | cons x l =>
    simp only [BoxBound,List.length_cons,Nat.add_sub_cancel] at bound
    have hp := pr.1
    obtain ⟨len,positive,cover,small⟩ := mesh (k:=l.length) (by omega) bound.2.1
    obtain ⟨a,b,ab,bp,h⟩ := near (C:=l) (by omega) positive cover bound.2.2
    let y := l.map (fun v => scale p b v - scale p a v)
    have rep : y.map (modulo p) = l.map (scale p (b-a)) := by
      unfold y
      rw [List.map_map]
      exact List.map_congr_left (fun u _ => scale_diff p u (by omega))
    have cop := pr.coprime (a:=b-a) (by omega) (by omega)
    have cut : sizeAbs y ≤ l.length*(len-1) := by
      have hy : ∀ v ∈ y, v.natAbs < len := by
        intro v hv
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
        exact h j hj
      have val := norm_sum hy
      rw [show y.length = l.length from List.length_map _] at val
      exact val
    have eq := extend_head rep sum
    apply representatives c pr cop eq _ odd
    · rw [size_add,Int.natAbs_neg]
      have := size_bounds y
      omega
    · rw [List.sum_cons]
      omega

#print axioms box_zero
end Graham
