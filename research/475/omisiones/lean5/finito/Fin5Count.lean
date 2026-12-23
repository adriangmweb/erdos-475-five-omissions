import Fin5Segment
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Exact count of zero-sum k-subsets of the nonzero residues, for 0 ≤ k < p.
Translation identifies all k-subsets with zero-sum k-subsets and a shift.
Deleting 0 then gives a one-term recurrence, evaluated only through k=5. -/
namespace Graham.Fin5.Wide

def ways (p : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => p.descFactorial (k+1) / ((k+1).factorial*p) - ways p k

variable {p k : Nat} [NeZero p]

omit [NeZero p] in
theorem unit_of_lt (pr : IsPrime p) (pos : 0 < k) (lt : k < p) :
    IsUnit (k : ZMod p) :=
  (ZMod.isUnit_iff_coprime k p).mpr (pr.coprime pos lt).symm

theorem unit_of_nz (pr : IsPrime p) {x : ZMod p} (nz : x ≠ 0) : IsUnit x := by
  have E := unit_of_lt pr (Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero x).mp nz)) (ZMod.val_lt x)
  rwa [ZMod.natCast_zmod_val] at E

def shiftSet (S : Finset (ZMod p)) (a : ZMod p) := S.image (fun z => z+a)

omit [NeZero p] in
theorem shift_card (S : Finset (ZMod p)) (a : ZMod p) :
    (shiftSet S a).card = S.card :=
  Finset.card_image_of_injective S (fun _ _ => add_right_cancel)

omit [NeZero p] in
theorem shift_sum (S : Finset (ZMod p)) (a : ZMod p) :
    (shiftSet S a).sum id = S.sum id + (S.card : ZMod p) * a := by
  unfold shiftSet
  rw [Finset.sum_image (fun _ _ _ _ => add_right_cancel)]
  simp [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]

omit [NeZero p] in
theorem shift_neg (S : Finset (ZMod p)) (a : ZMod p) :
    shiftSet (shiftSet S a) (-a) = S := by
  simp [shiftSet,Finset.image_image,Function.comp_def]

def zeroSets (p k : Nat) [NeZero p] : Finset (Finset (ZMod p)) :=
  (Finset.univ.powersetCard k).filter (fun S => S.sum id = 0)

def nonzeroSets (p k : Nat) [NeZero p] : Finset (Finset (ZMod p)) :=
  (zeroSets p k).filter (fun S => 0 ∉ S)

theorem zero_mem {S : Finset (ZMod p)} :
    S ∈ zeroSets p k ↔ S.card=k ∧ S.sum id=0 := by
  simp [zeroSets,Finset.mem_powersetCard]

theorem nonzero_mem {S : Finset (ZMod p)} :
    S ∈ nonzeroSets p k ↔ (S.card=k ∧ S.sum id=0) ∧ 0 ∉ S := by
  rw [nonzeroSets,Finset.mem_filter,zero_mem]

theorem zero_count (pr : IsPrime p) (pos : 0 < k) (lt : k < p) :
    (zeroSets p k).card*p = p.choose k := by
  have U := unit_of_lt pr pos lt
  have E : (zeroSets p k ×ˢ (Finset.univ : Finset (ZMod p))).card =
      ((Finset.univ : Finset (ZMod p)).powersetCard k).card := by
    refine Finset.card_bij (fun z _ => shiftSet z.1 z.2) ?_ ?_ ?_
    · intro z hz
      have A := zero_mem.mp (Finset.mem_product.mp hz).1
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(shift_card _ _).trans A.1⟩
    · intro x hx y hy e
      obtain ⟨cx,sx⟩ := zero_mem.mp (Finset.mem_product.mp hx).1
      obtain ⟨cy,sy⟩ := zero_mem.mp (Finset.mem_product.mp hy).1
      have d := congrArg (fun S : Finset (ZMod p) => S.sum id) e
      rw [shift_sum,shift_sum,cx,cy,sx,sy,zero_add,zero_add] at d
      have f := U.mul_left_cancel d
      rw [f] at e
      have g := congrArg (fun S => shiftSet S (-y.2)) e
      rw [shift_neg,shift_neg] at g
      exact Prod.ext g f
    · intro S h
      have c := (Finset.mem_powersetCard.mp h).2
      let a := (k : ZMod p)⁻¹*S.sum id
      have A : (k : ZMod p) * a = S.sum id := by
        unfold a
        rw [←mul_assoc,ZMod.mul_inv_of_unit _ U,one_mul]
      have h' : shiftSet S (-a) ∈ zeroSets p k := by
        rw [zero_mem,shift_card,shift_sum,c,mul_neg,A]
        simp
      refine ⟨(shiftSet S (-a),a),Finset.mem_product.mpr ⟨h',Finset.mem_univ _⟩,?_⟩
      simpa only [neg_neg] using shift_neg S (-a)
  rwa [Finset.card_product,Finset.card_powersetCard,Finset.card_univ,ZMod.card] at E

theorem remove_zero (p k : Nat) [NeZero p] :
    (nonzeroSets p k).card + (nonzeroSets p (k+1)).card = (zeroSets p (k+1)).card := by
  have E : (nonzeroSets p k).card =
      ((zeroSets p (k+1)).filter (fun S => 0 ∈ S)).card := by
    refine Finset.card_bij (fun S _ => insert 0 S) ?_ ?_ ?_
    · intro S h
      obtain ⟨⟨c,s⟩,z⟩ := nonzero_mem.mp h
      rw [Finset.mem_filter,zero_mem,Finset.card_insert_of_notMem z,Finset.sum_insert z,c,s]
      simp
    · intro S h T g e
      have d := congrArg (fun R : Finset (ZMod p) => R.erase 0) e
      rwa [Finset.erase_insert (nonzero_mem.mp h).2,Finset.erase_insert (nonzero_mem.mp g).2] at d
    · intro S h
      obtain ⟨e,z⟩ := Finset.mem_filter.mp h
      obtain ⟨c,s⟩ := zero_mem.mp e
      refine ⟨S.erase 0,?_,Finset.insert_erase z⟩
      have g := Finset.sum_erase_add S id z
      rw [s,show id (0:ZMod p)=0 by rfl,add_zero] at g
      rw [nonzero_mem,Finset.card_erase_of_mem z,c,g]
      simp
  rw [E]
  exact Finset.card_filter_add_card_filter_not (s:=zeroSets p (k+1)) (fun S => 0 ∈ S)

theorem count_exact (pr : IsPrime p) (lt : k < p) :
    (nonzeroSets p k).card = ways p k := by
  induction k with
  | zero =>
    have E : nonzeroSets p 0 = {∅} := by
      apply Finset.ext
      intro S
      simp [nonzero_mem,Finset.card_eq_zero]
      constructor
      · exact fun h => h.1.1
      · rintro rfl; simp
    rw [E,Finset.card_singleton,ways]
  | succ k ih =>
    have e : p.descFactorial (k+1) = ((k+1).factorial*p)*(zeroSets p (k+1)).card := by
      rw [Nat.descFactorial_eq_factorial_mul_choose,←zero_count pr (by omega) lt]
      ac_rfl
    have d := Nat.div_eq_of_eq_mul_right (Nat.mul_pos (Nat.factorial_pos _) (Nat.lt_trans
      (show 0<k+1 by omega) lt)) e
    rw [ways,d,←ih (by omega),←remove_zero]
    omega

#print axioms count_exact
end Graham.Fin5.Wide
