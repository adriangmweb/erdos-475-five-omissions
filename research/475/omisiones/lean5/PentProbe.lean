import PentResist
import PentTrial

namespace Graham.Pent.Meter
open Bridge
variable {p : Nat} {k : Int} {z : V5} {es : Exceptions}

theorem reduce_cast [NeZero p] (x : Int) :
    ((x % (p:Int) : Int) : ZMod p) = (x : ZMod p) := by
  rw [← ZMod.val_intCast,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem center_cast [NeZero p] (x : Int) :
    (center p x : ZMod p) = (x : ZMod p) := by
  simp only [center]
  split
  · rw [Int.cast_sub,Int.cast_natCast,ZMod.natCast_self,sub_zero,reduce_cast]
  · exact reduce_cast _

theorem scalar_zero (h : (k : ZMod p) = 0) (x : Int) :
    (k*x) % (p:Int) = 0 := by
  apply mod_zero.mpr
  rw [Int.cast_mul,h,zero_mul]

theorem small_scalar {t : Nat} (lo : 0 < t) (hi : t < p) :
    ((t:Int) : ZMod p) ≠ 0 := by
  rw [ne_eq,← mod_zero,normal ⟨by omega,by omega⟩]
  omega

variable [Fact p.Prime]

theorem Resists.changeScale (h : Resists p z.toList) (ne : (k : ZMod p) ≠ 0) :
    Resists p (mulCenter p k z).toList := by
  apply h.scaleBy ne
  simp only [points,V5.toList,mulCenter,List.map_cons,List.map_nil,center_cast,Int.cast_mul]

theorem probed (s : Fin5.Solves p) (large : 509 < p) (h : Resists p z.toList)
    (ok : probes p z = true) : False := by
  unfold probes at ok
  generalize inverse p (-z.a-z.b) = t at ok
  by_cases zero : (t : ZMod p) = 0
  · have all : ∀ a : Int, center p (t*a) = 0 := by
      intro a
      simp only [center,scalar_zero zero,Int.mul_zero]
      split <;> omega
    have e : mulCenter p t z = ⟨0,0,0,0,0⟩ := by simp [mulCenter,all]
    have e0 (v : Int) : center p (v*0) = 0 := by
      simp only [Int.mul_zero,center,Int.zero_emod]
      split <;> omega
    simp only [e,Bool.or_eq_true] at ok
    rcases ok with (a|a)|a
    · simp [trial] at a
    · simp [trial,mulCenter,show center p 0 = 0 by simpa using e0 1] at a
    · simp [trial,mulCenter,show center p 0 = 0 by simpa using e0 1] at a
  have v := h.changeScale zero
  have v2 := v.changeScale (small_scalar (t:=2) (by decide) (by omega))
  have v3 := v.changeScale (small_scalar (t:=3) (by decide) (by omega))
  simp only [Bool.or_eq_true] at ok
  rcases ok with (ok|ok)|ok
  · exact v.bad (trial_ok s v.simple ok)
  · exact v2.bad (trial_ok s v2.simple ok)
  · exact v3.bad (trial_ok s v3.simple ok)

theorem light (large : 509 < p) (h : Resists p z.toList) (zero : z.toList.sum=0)
    (enough : threshold z ≤ p) : False := by
  have e : threshold z = 4*sizeAbs z.toList+7 := by
    simp [threshold,sizeAbs,V5.toList,Nat.add_assoc]
  rw [e] at enough
  apply h.bad
  apply lifted_Z (List.Nodup.of_map _ h.nd) _ zero (odd_prime (elementaryPrime p) (by omega)) enough
  intro x mem ex
  exact h.nz _ mem (by rw [ex,Int.cast_zero])

theorem low_ok (large : 509 < p) (h : Resists p z.toList)
    (ok : lowMass p z = true) : False := by
  obtain ⟨t,mem,y⟩ := List.any_eq_true.mp ok
  have b := List.mem_range'_1.mp mem
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at y
  exact light large (h.changeScale (small_scalar (t:=t) (by omega) (by omega))) y.2 y.1

theorem exceptional_ok (special : ∀ a ∈ es, GrahamFor a.1 a.2.toList)
    (h : Resists p z.toList) (ok : exceptional es p z = true) : False := by
  obtain ⟨a,_,t⟩ := List.any_eq_true.mp ok
  obtain ⟨⟨q,y⟩,mem,e⟩ := List.any_eq_true.mp t
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  obtain ⟨rfl,e⟩ := e
  have ans : GrahamFor p (z.toList.map (fun x => inverse p a*x % (p:Int))) :=
    Mirror.change (special (p,y) mem) e
  generalize inverse p a = k at ans
  by_cases zero : (k : ZMod p) = 0
  · obtain ⟨D,d,_⟩ := ans
    have occurs : (0:Int) ∈ nonzero p := by
      apply d.mem_iff.mp
      apply List.mem_append.mpr
      right
      simp [V5.toList,scalar_zero zero,modulo]
    exact (by have := mem_nonzero.mp occurs; omega)
  apply (h.scaleBy (R:=z.toList.map (fun x => k*x % (p:Int))) zero ?_).bad ans
  simp only [points,List.map_map,Function.comp_def,reduce_cast,Int.cast_mul]

theorem passes_ok (s : Fin5.Solves p) (large : 509 < p)
    (special : ∀ a ∈ es, GrahamFor a.1 a.2.toList) (h : Resists p z.toList)
    (ok : passes es p z = true) : False := by
  have a := h.changeScale (k:=1) (by simp)
  simp only [passes,Bool.or_eq_true] at ok
  rcases ok with ((ok|ok)|ok)|ok
  · obtain ⟨j,_,e⟩ := List.any_eq_true.mp ok
    exact probed s large (a.perm (pair_perm j _)) e
  · simp [a.regular] at ok
  · exact low_ok large a ok
  · exact exceptional_ok special a ok

#print axioms passes_ok
end Graham.Pent.Meter
