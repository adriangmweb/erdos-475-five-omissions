import Normalizar
namespace Graham.Mirror

variable {p m k : Nat} {C : List Int} {x y z a b : Int}

theorem compensate (one : scale p k x = 1) (zero : scale p k (x+y) = 0) :
    scale p k y = modulo p (-1) := by
  have e : scale p k ((x+y)-x) = modulo p (scale p k (x+y) - scale p k x) := by
    unfold scale
    rw [Int.mul_sub,mod_diff]
  rw [zero,one,show x+y-x=y by omega] at e
  exact e

theorem small_value (x : Int) (mem : x ∈ signs m)
    (val : modulo (2*m+1) x = modulo (2*m+1) (-1)) : x = -1 := by
  have := signs_range mem
  exact close_eq (by omega) (by omega) val

theorem pair_value (hx : x ∈ signs m) (hy : y ∈ signs m)
    (ne : x ≠ y) (one : modulo (2*m+1) (x+y) = 1) : x+y = 1 := by
  have := signs_range hx
  have := signs_range hy
  exact close_eq (p:=2*m+1) (by omega) (by omega) (one.trans (normal (by omega)).symm)

theorem negative_value (hx : x ∈ signs m) (hy : y ∈ signs m)
    (ne : x ≠ y) (one : modulo (2*m+1) (x+y) = modulo (2*m+1) (-1)) : x+y = -1 := by
  have := signs_range hx
  have := signs_range hy
  exact close_eq (by omega) (by omega) one

theorem arrange (one : x+y = 1) :
    ∃ r : Nat, [(r:Int)+1,-(r:Int)].Perm [x,y] := by
  by_cases pos : 0 < x
  · exact ⟨(-y).toNat,by rw [show ((-y).toNat:Int)+1=x by omega,show -((-y).toNat:Int)=y by omega]⟩
  · refine ⟨(-x).toNat,?_⟩
    rw [show ((-x).toNat:Int)+1=y by omega,show -((-x).toNat:Int)=x by omega]
    exact List.Perm.swap _ _ _

theorem arrange_neg (one : x+y = -1) :
    ∃ r : Nat, [-((r:Int)+1),(r:Int)].Perm [x,y] := by
  obtain ⟨r,h⟩ := arrange (x:=-x) (y:=-y) (by omega)
  have := h.map opp
  simp only [List.map_cons,List.map_nil,opp,Int.neg_neg] at this
  exact ⟨r,this⟩

theorem triple (c : Valid m (x::y::z::C)) (bal : Balanced C) (one : x+y=1) (last : z = -1) :
    GrahamFor (2*m+1) (x::y::z::C) := by
  obtain ⟨r,h⟩ := arrange one
  subst z
  have pr := h.append_right ((-1)::C)
  exact change (one_pair bal (c.perm pr)) pr.symm

theorem normalized_triple (pr : IsPrime (2*m+1)) (c : Canonical (2*m+1) (x::y::z::C))
    (sum : modulo (2*m+1) (x+y+z) = 0) (extra : ∀ k, (2*m+1).Coprime k → Balanced (C.map (f m k))) :
    GrahamFor (2*m+1) (x::y::z::C) := by
  have nz : modulo (2*m+1) (x+y) ≠ 0 := by
    intro eq
    have := c.2 z (by simp)
    rw [mod_add,eq,Int.zero_add,mod_mod,normal (by omega)] at sum
    omega
  obtain ⟨k,cop,one⟩ := normalize pr nz
  have v := f_valid c cop
  simp only [List.map_cons] at v
  have fx := v.inside (f m k x) (by simp)
  have fy := v.inside (f m k y) (by simp)
  have fz := v.inside (f m k z) (by simp)
  have diff : f m k x ≠ f m k y := by
    intro e
    exact (List.nodup_cons.mp v.simple).1 (List.mem_cons.mpr (Or.inl e))
  have a := pair_value fx fy diff ((f_pair m k x y).trans one)
  have b := small_value _ fz ((f_mod m k z).trans (compensate one (f_zero _ _ sum)))
  exact undo pr cop (triple v (extra k cop) a b)

theorem three_zero (pr : IsPrime (2*m+1)) : ZeroCase (2*m+1) 3 := by
  intro C c len zero
  match C with
  | [x,y,z] =>
    have e : [x,y,z].sum = x+y+z := by simp; omega
    rw [e] at zero
    exact normalized_triple pr c zero (by simp [Balanced])
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len

#print axioms three_zero
end Graham.Mirror
