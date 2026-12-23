import PentBladeIdentity
import PentRay

namespace Graham.Pent.Meter.BladeProof
variable {p : Nat} {z u v : V5}

theorem cast_eq_mod (x : Int) :
    (x : ZMod p) = 0 ↔ modulo p x = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨Int.emod_eq_zero_of_dvd,Int.dvd_of_emod_eq_zero⟩

theorem nz_unit [Fact p.Prime] {d : ZMod p} (ne : d ≠ 0) : IsUnit d := by
  obtain ⟨k,rfl⟩ := ZMod.natCast_zmod_surjective d
  rw [ZMod.isUnit_iff_coprime,Nat.coprime_comm,Nat.Prime.coprime_iff_not_dvd Fact.out]
  exact fun dvd => ne ((ZMod.natCast_eq_zero_iff k p).mpr dvd)

theorem ray_of_pair {s : ZMod p} (ne : s ≠ 0)
    (test : ∀ t : V5, (t.dot v : ZMod p) = s * (t.dot z : ZMod p)) : Ray p z v := by
  refine ⟨s,ne,?_⟩
  have a := test e1
  have b := test e2
  have c := test e3
  have d := test e4
  have e := test e5
  rw [dot1,dot1] at a
  rw [dot2,dot2] at b
  rw [dot3,dot3] at c
  rw [dot4th,dot4th] at d
  rw [dot5,dot5] at e
  simp only [V5.toList,List.map_cons,List.map_nil,a,b,c,d,e]

theorem ray_linear [Fact p.Prime] (can : Canonical p z.toList)
    {d q : ZMod p} (nd : d ≠ 0)
    (eq : ∀ t : V5, d * (t.dot z : ZMod p) = q * (t.dot v : ZMod p)) :
    Ray p z v := by
  have nz : (e1.dot z : ZMod p) ≠ 0 := by
    rw [dot1]
    have h := can.2 z.a (by simp [V5.toList])
    intro e
    have eq0 := (cast_eq_mod _).mp e
    rw [normal (by omega)] at eq0
    omega
  have nq : q ≠ 0 := by
    intro e
    have t := eq e1
    rw [e,zero_mul,←mul_zero d] at t
    exact nz ((nz_unit nd).mul_left_cancel t)
  let s := q⁻¹*d
  have hs : q*s=d := by rw [show s=q⁻¹*d from rfl,←mul_assoc,ZMod.mul_inv_of_unit _ (nz_unit nq),one_mul]
  have ns : s ≠ 0 := fun h => nd (by rw [←hs,h,mul_zero])
  apply ray_of_pair ns
  intro t
  apply (nz_unit nq).mul_left_cancel
  rw [←mul_assoc,hs]
  exact (eq t).symm

/-- Pair the adjugate identity against an arbitrary test row. -/
theorem exterior (zero : modulo p z.toList.sum = 0)
    (ku : u.Kills z p) (kv : v.Kills z p) (a b t : V5) :
    (b.dot (contract (blade u v) a) : ZMod p) * (t.dot z : ZMod p) =
    (b.dot z : ZMod p) * (t.dot (contract (blade u v) a) : ZMod p) -
    (a.dot z : ZMod p) * (t.dot (contract (blade u v) b) : ZMod p) := by
  have e := congrArg (fun x : Int => (x : ZMod p)) (integral_expansion u v a b t z)
  have hz : (z.toList.sum : ZMod p) = 0 := (cast_eq_mod _).mpr zero
  have hu : (u.dot z : ZMod p) = 0 := (cast_eq_mod _).mpr ku
  have hv : (v.dot z : ZMod p) = 0 := (cast_eq_mod _).mpr kv
  simpa only [Int.cast_add,Int.cast_sub,Int.cast_mul,hz,hu,hv,mul_zero,zero_mul,
    sub_zero,add_zero] using e

end Graham.Pent.Meter.BladeProof

