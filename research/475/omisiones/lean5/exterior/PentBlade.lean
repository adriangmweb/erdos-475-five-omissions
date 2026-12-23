import PentBladeMod

namespace Graham.Pent.Meter
open BladeProof

/-- A nonzero minor witnesses rank two. A row contracted to zero
annihilates every point of the resulting plane. -/
theorem blade_vanish {p : Nat} [Fact p.Prime] {z u v : V5}
    (can : Canonical p z.toList) (zero : modulo p z.toList.sum = 0)
    (ku : u.Kills z p) (kv : v.Kills z p) {f : V5}
    (rank : ∃ t ∈ [(blade u v).ab,(blade u v).ac,(blade u v).ad,
      (blade u v).bc,(blade u v).bd,(blade u v).cd], modulo p t ≠ 0)
    (h : van (contract (blade u v) f) = true) : f.Kills z p := by
  -- Keep the common caller interface. This implication also holds at the origin.
  have _canonical := can
  obtain ⟨x,mem,nz⟩ := rank
  obtain ⟨a,b,eq⟩ := minor_entry mem
  have ne : (x : ZMod p) ≠ 0 := fun e => nz ((cast_eq_mod _).mp e)
  have e := exterior zero ku kv a b f
  rw [eq,skew _ f a,skew _ f b,zero_pair h a,zero_pair h b] at e
  apply (cast_eq_mod _).mp
  apply (nz_unit ne).mul_left_cancel
  simpa only [neg_zero,Int.cast_zero,mul_zero,sub_zero] using e

/-- If the contraction remains nonzero, its primitive vector generates
the line cut out by the third equation. -/
theorem blade_line {p : Nat} [Fact p.Prime] {z u v : V5}
    (can : Canonical p z.toList) (zero : modulo p z.toList.sum = 0)
    (ku : u.Kills z p) (kv : v.Kills z p) {f : V5}
    (kf : f.Kills z p) (nz : ¬ p ∣ content (contract (blade u v) f)) :
    Ray p z (primitive (contract (blade u v) f) (content (contract (blade u v) f))) := by
  obtain ⟨b,bd⟩ := content_entry nz
  have ne : (b.dot (contract (blade u v) f) : ZMod p) ≠ 0 :=
    fun e => bd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e)
  apply ray_linear can (q:=(b.dot z : ZMod p)*(content (contract (blade u v) f) : ZMod p)) ne
  intro t
  have kill : (f.dot z : ZMod p) = 0 := (cast_eq_mod _).mpr kf
  have e := exterior zero ku kv f b t
  rw [kill,zero_mul,sub_zero,pair_primitive t (contract (blade u v) f),
    Int.cast_mul,Int.cast_natCast,←mul_assoc] at e
  exact e

/-- If the third equation loses rank, any two columns with nonzero
pairing give the affine chart and its one point at infinity. -/
theorem blade_span {p : Nat} [Fact p.Prime] {z u v : V5}
    (can : Canonical p z.toList) (zero : modulo p z.toList.sum = 0)
    (ku : u.Kills z p) (kv : v.Kills z p) {a b : V5}
    (minor : b.dot (contract (blade u v) a) % (p:Int) ≠ 0) :
    Ray p z (contract (blade u v) a) ∨
    ∃ t ∈ List.range p, Ray p z (expand t (contract (blade u v) a) (contract (blade u v) b)) := by
  have ne : (b.dot (contract (blade u v) a) : ZMod p) ≠ 0 :=
    fun e => minor ((cast_eq_mod _).mp e)
  by_cases az : (a.dot z : ZMod p) = 0
  · left
    apply ray_linear can (q:=(b.dot z : ZMod p)) ne
    intro t
    simpa only [az,zero_mul,sub_zero] using exterior zero ku kv a b t
  · right
    let r : ZMod p := (-(a.dot z : ZMod p))⁻¹*(b.dot z : ZMod p)
    have er : -(a.dot z : ZMod p)*r=(b.dot z : ZMod p) := by
      unfold r
      rw [←mul_assoc,ZMod.mul_inv_of_unit _ (nz_unit az).neg,one_mul]
    refine ⟨r.val,List.mem_range.mpr (ZMod.val_lt r),?_⟩
    apply ray_linear can (q:=-(a.dot z : ZMod p)) ne
    intro t
    rw [pair_expand,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,
        mul_add,←mul_assoc,er,neg_mul,←sub_eq_add_neg]
    exact exterior zero ku kv a b t

#print axioms blade_vanish
#print axioms blade_line
#print axioms blade_span
end Graham.Pent.Meter

