import PentRay
import Normalizar

namespace Graham.Pent.Meter
open Bridge
variable {p : Nat} {z v : V5} {L R : List Int}

structure Hard (p : Nat) (z : V5) : Prop where
  can : Canonical p z.toList
  zero : modulo p z.toList.sum = 0
  strong : z.strong p
  bad : ¬ GrahamFor p z.toList

theorem Hard.perm (h : Hard p z) (e : v.toList.Perm z.toList) : Hard p v where
  can := ⟨e.nodup_iff.mpr h.can.1,fun x hx => h.can.2 _ (e.mem_iff.mp hx)⟩
  zero := by rw [int_sum_perm e]; exact h.zero
  strong := fun a ha b hb => h.strong _ (e.mem_iff.mp ha) _ (e.mem_iff.mp hb)
  bad := fun ans => h.bad (Mirror.change ans e.symm)

def points (p : Nat) (L : List Int) := L.map (fun x : Int => (x : ZMod p))

structure Resists (p : Nat) (L : List Int) : Prop where
  nd : (points p L).Nodup
  strong : ∀ a ∈ points p L, ∀ b ∈ points p L, a+b ≠ 0
  bad : ¬ GrahamFor p L

theorem mod_zero {x : Int} : modulo p x = 0 ↔ (x : ZMod p) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨Int.dvd_of_emod_eq_zero,Int.emod_eq_zero_of_dvd⟩

theorem abs_div {x : Int} : p ∣ x.natAbs ↔ modulo p x = 0 := by
  rw [mod_zero,ZMod.intCast_zmod_eq_zero_iff_dvd,← Int.natAbs_dvd_natAbs]
  rfl

theorem Hard.resists [NeZero p] (h : Hard p z) : Resists p z.toList := by
  constructor
  · apply List.Nodup.of_map (rep (p:=p))
    rw [points,List.map_map,show rep ∘ (fun x : Int => (x : ZMod p)) = modulo p
      from funext rep_cast,canonical_mod h.can]
    exact h.can.1
  · intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    rw [← Int.cast_add,ne_eq,← mod_zero]
    exact h.strong x hx y hy
  · exact h.bad

theorem Resists.perm (h : Resists p L) (e : R.Perm L) : Resists p R := by
  have em : (points p R).Perm (points p L) := e.map _
  exact ⟨em.nodup_iff.mpr h.nd,fun a ha b hb => h.strong a
    (em.mem_iff.mp ha) b (em.mem_iff.mp hb),fun ans => h.bad (Mirror.change ans e.symm)⟩

theorem Resists.nz (h : Resists p L) (x : Int) (mem : x ∈ L) : (x : ZMod p) ≠ 0 := by
  have mx : (x : ZMod p) ∈ points p L := List.mem_map.mpr ⟨x,mem,rfl⟩
  intro e
  exact h.strong _ mx _ mx (by rw [e,zero_add])

theorem Resists.simple (h : Resists p L) : (L.map Int.natAbs).Nodup := by
  refine map_injective (List.Nodup.of_map _ h.nd) ?_
  intro a ha b hb e
  by_contra ne
  have es : a+b = 0 := by omega
  apply h.strong (a:ZMod p) (List.mem_map.mpr ⟨a,ha,rfl⟩)
    (b:ZMod p) (List.mem_map.mpr ⟨b,hb,rfl⟩)
  rw [← Int.cast_add,es,Int.cast_zero]

theorem Resists.regular (h : Resists p z.toList) : Meter.regular z = true := by
  have only : ∀ x ∈ z.toList, x.natAbs ≠ 0 := by
    intro x hx ex
    exact h.nz _ hx (by rw [Int.natAbs_eq_zero.mp ex,Int.cast_zero])
  have nd := h.simple
  simp [V5.toList] at nd only
  simp only [Meter.regular,valid,Bool.and_eq_true,bne_iff_ne,ne_eq,Int.natAbs_eq_zero]
  tauto

variable [Fact p.Prime]

theorem elementaryPrime (p : Nat) [Fact p.Prime] : IsPrime p :=
  ⟨(Fact.out : Nat.Prime p).two_le,(Fact.out : Nat.Prime p).eq_one_or_self_of_dvd⟩

theorem unitOfPrime {k : ZMod p} (ne : k ≠ 0) : IsUnit k := by
  have cop := (elementaryPrime p).coprime
    (Nat.pos_of_ne_zero ((ZMod.val_ne_zero k).mpr ne)) (ZMod.val_lt k)
  have := (ZMod.isUnit_iff_coprime k.val p).mpr cop.symm
  rwa [ZMod.natCast_zmod_val] at this

theorem Resists.scaleBy (h : Resists p L) {k : ZMod p} (ne : k ≠ 0)
    (eq : points p R = (points p L).map (fun a => k*a)) : Resists p R := by
  constructor
  · rw [eq]
    exact List.Nodup.map (fun _ _ h => (unitOfPrime ne).mul_left_cancel h) h.nd
  · intro a ha b hb
    rw [eq] at ha hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    rw [← mul_add]
    intro bad
    exact h.strong _ hx _ hy ((unitOfPrime ne).mul_left_cancel (bad.trans (mul_zero k).symm))
  · intro ans
    have e := congrArg (List.map rep) eq
    simp only [points,List.map_map,Function.comp_def,rep_cast] at e
    have r : R.map (modulo p) = L.map (scale p k.val) := by
      convert e using 2
      funext a
      simp only [scale,← rep_cast,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
    have s := ans.reorder (D:=L.map (scale p k.val)) (by
      rw [r,List.map_map]
      rw [show modulo p ∘ scale p k.val = scale p k.val from funext (fun x =>
        mod_mod p _)])
    have pr := elementaryPrime p
    exact h.bad (unscale s pr
      (pr.coprime (Nat.pos_of_ne_zero ((ZMod.val_ne_zero k).mpr ne)) (ZMod.val_lt k)))

theorem Resists.ray (h : Resists p z.toList) (e : Ray p z v) : Resists p v.toList := by
  obtain ⟨k,ne,eq⟩ := e
  apply h.scaleBy ne
  rwa [points,points,List.map_map]

end Graham.Pent.Meter
