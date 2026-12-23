import Fin5Elementary

/-! Distinct normalized rows have disjoint scaling orbits. In each of four
cases there are two consecutive degrees with equal nonzero coefficients,
allowing direct cancellation of the two scale factors. -/
namespace Graham.Fin5.Wide

variable {p r s k : Nat} {a b : ZMod p} {u v : Coeff}

private theorem next_degree {x y : ZMod p} (ua : IsUnit a) (ux : IsUnit x)
    (e : a^k*x=b^k*y) (f : a^(k+1)*x=b^(k+1)*y) : a=b := by
  apply ((ua.pow k).mul ux).mul_right_cancel
  rw [pow_succ',pow_succ',mul_assoc,mul_assoc] at f
  exact f.trans (congrArg (fun z => b*z) e.symm)

variable [NeZero p]

omit [NeZero p] in
theorem cast_eq (hr : r < p) (hs : s < p) (e : (r:ZMod p) = (s:ZMod p)) : r = s := by
  have E := congrArg ZMod.val e
  rwa [ZMod.val_natCast_of_lt hr,ZMod.val_natCast_of_lt hs] at E

private theorem eq_zero (ua : IsUnit a) (ub : IsUnit b) (hr : r < p) (hs : s < p)
    (e : a^k*r=b^k*s) : r=0 ↔ s=0 := by
  constructor
  · intro z
    apply cast_eq hs (NeZero.pos p)
    apply (ub.pow k).mul_left_cancel
    rw [←e,z];simp
  · intro z
    apply cast_eq hr (NeZero.pos p)
    apply (ua.pow k).mul_left_cancel
    rw [e,z];simp

private theorem squared {x y : Nat} (e : a^k*r=b^k*s) (l : (r*r)%p=x) (m : (s*s)%p=y) :
    a^(k*2)*x=b^(k*2)*y := by
  rw [←l,←m,cast_mod,cast_mod,Nat.cast_mul,Nat.cast_mul,
    pow_mul,pow_mul,←pow_two (r:ZMod p),←pow_two (s:ZMod p),←mul_pow,←mul_pow,e]

theorem Aligned.equal_scalars (E : Aligned p a b u v) (pr : IsPrime p)
    (ua : IsUnit a) (ub : IsUnit b) (vu : u.valid p) (vv : v.valid p)
    (nu : u.normal p) (nv : v.normal p) : a=b := by
  have H := eq_zero ua ub vu.1 vv.1 E.h
  have I := eq_zero ua ub vu.2.1 vv.2.1 E.i
  have U := unit_of_lt pr (Nat.pos_of_ne_zero nu.1) vu.2.2.2
  unfold Coeff.normal at nu nv
  by_cases z : u.h = 0
  · by_cases w : u.i = 0
    · have l : u.j=u.k := by omega
      have m : v.j=v.k := by omega
      have D := E.j
      rw [l,m] at D
      exact next_degree ua U D E.k
    · have l : (u.i*u.i)%p=u.k := by omega
      have m : (v.i*v.i)%p=v.k := by omega
      exact next_degree ua U E.k (squared E.i l m)
  · by_cases w : u.i = 0
    · have l : (u.h*u.h)%p=u.k := by omega
      have m : (v.h*v.h)%p=v.k := by omega
      exact next_degree (k:=4) ua U (squared E.h l m) E.k
    · have l : u.h=u.i := by omega
      have m : v.h=v.i := by omega
      have D := E.i
      rw [←l,←m] at D
      exact next_degree ua (unit_of_lt pr (Nat.pos_of_ne_zero z) vu.1) E.h D

theorem Aligned.unique (E : Aligned p a b u v) (pr : IsPrime p)
    (ua : IsUnit a) (ub : IsUnit b) (vu : u.valid p) (vv : v.valid p)
    (nu : u.normal p) (nv : v.normal p) : a=b ∧ u.packed=v.packed := by
  have eq := E.equal_scalars pr ua ub vu vv nu nv
  subst b
  have H := cast_eq vu.1 vv.1 ((ua.pow _).mul_left_cancel E.h)
  have I := cast_eq vu.2.1 vv.2.1 ((ua.pow _).mul_left_cancel E.i)
  have J := cast_eq vu.2.2.1 vv.2.2.1 ((ua.pow _).mul_left_cancel E.j)
  have K := cast_eq vu.2.2.2 vv.2.2.2 ((ua.pow _).mul_left_cancel E.k)
  exact ⟨rfl,by rw [Coeff.packed,Coeff.packed,H,I,J,K]⟩

theorem Aligned.special_false (E : Aligned p a b u v)
    (ua : IsUnit a) (ub : IsUnit b) (vu : u.valid p) (vv : v.valid p)
    (nu : u.normal p) (hv : v.h=0) (iv : v.i=0) (jv : v.j=0) : False := by
  have H := (eq_zero ua ub vu.1 vv.1 E.h).mpr hv
  have I := (eq_zero ua ub vu.2.1 vv.2.1 E.i).mpr iv
  have J := (eq_zero ua ub vu.2.2.1 vv.2.2.1 E.j).mpr jv
  unfold Coeff.normal at nu
  omega

#print axioms Aligned.unique
end Graham.Fin5.Wide
