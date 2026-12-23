import Parejas
namespace Graham.Mirror

variable {m : Nat} {C T B : List Int} {x y z u : Int}

theorem signed_four (v : Valid m (x::y::z::u::B)) (bal : Balanced B)
    (one : x+y=1) (minus : z+u = -1) :
    GrahamFor (2*m+1) (x::y::z::u::B) := by
  obtain ⟨a,pa⟩ := arrange one
  obtain ⟨b,pb⟩ := arrange_neg minus
  have perm : (quartet a b++B).Perm (x::y::z::u::B) := (pa.append pb).append_right B
  exact change (quartet_valid (v.perm perm) bal) perm.symm

theorem Paired.prepend (bal : Paired (2*m+1) B) (h : x+y=((2*m+1:Nat):Int)) :
    Paired (2*m+1) (x::y::B) := by
  intro w hw
  simp only [List.mem_cons] at hw ⊢
  rcases hw with e|e|e
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inr (bal _ e))

theorem reps_pair (hx : Residue (2*m+1) x) (hy : Residue (2*m+1) y)
    (z : modulo (2*m+1) (x+y) = 0) : x+y=((2*m+1:Nat):Int) := by
  unfold Residue at *
  apply close_eq (p:=2*m+1) (by omega) (by omega)
  rw [z]
  simp [modulo]

theorem loose_four (pr : IsPrime (2*m+1)) (c : Canonical (2*m+1) (x::y::z::u::B))
    (bal : Paired (2*m+1) B) (sum : modulo (2*m+1) (x+y+(z+u)) = 0) :
    GrahamFor (2*m+1) (x::y::z::u::B) := by
  by_cases zero : modulo (2*m+1) (x+y) = 0
  · have other : modulo (2*m+1) (z+u) = 0 := by
      rwa [mod_add,zero,Int.zero_add,mod_mod] at sum
    apply rigid pr c
    exact (bal.prepend (reps_pair (c.2 z (by simp)) (c.2 u (by simp)) other)).prepend
      (reps_pair (c.2 x (by simp)) (c.2 y (by simp)) zero)
  obtain ⟨k,cop,one⟩ := normalize pr zero
  have v := f_valid c cop
  simp only [List.map_cons] at v
  have paired : Canonical (2*m+1) B := right_ok (T:=[x,y,z,u]) c
  apply undo pr cop
  apply signed_four v (bal.balanced paired cop)
  · have ne : f m k x ≠ f m k y :=
      fun h => (List.nodup_cons.mp v.simple).1 (List.mem_cons.mpr (Or.inl h))
    exact pair_value (v.inside _ (by simp)) (v.inside _ (by simp)) ne
      ((f_pair m k x y).trans one)
  · have ne : f m k z ≠ f m k u := by
      have nd := (List.nodup_cons.mp (List.nodup_cons.mp v.simple).2).2
      exact fun h => (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (Or.inl h))
    exact negative_value (v.inside _ (by simp)) (v.inside _ (by simp)) ne
      ((f_pair m k z u).trans (compensate one (f_zero _ _ sum)))

theorem split_zero (pr : IsPrime (2*m+1)) (c : Canonical (2*m+1) C)
    (s : SplitFour (2*m+1) C) (zero : modulo (2*m+1) C.sum = 0) : GrahamFor (2*m+1) C := by
  obtain ⟨T,B,perm,len,bal⟩ := s
  have full := reorder c perm.symm
  have tail := right_ok full
  rw [int_sum_perm perm,List.sum_append,mod_add,bal.zero tail,Int.add_zero,mod_mod] at zero
  apply change _ perm
  match T with
  | [] => exact rigid pr full bal
  | [x] =>
    have := full.2 x (by simp)
    rw [show [x].sum=x by simp,normal (by omega)] at zero
    omega
  | [x,y] =>
    rw [show [x,y].sum=x+y by simp] at zero
    exact rigid pr full (bal.prepend (reps_pair
      (full.2 x (by simp)) (full.2 y (by simp)) zero))
  | [x,y,z] =>
    rw [show [x,y,z].sum=x+y+z by simp; omega] at zero
    exact normalized_triple pr full zero (fun k cop => bal.balanced tail cop)
  | [x,y,z,u] =>
    rw [show [x,y,z,u].sum=x+y+(z+u) by simp; omega] at zero
    exact loose_four pr full bal zero
  | _::_::_::_::_::_ => simp at len

#print axioms split_zero
end Graham.Mirror
