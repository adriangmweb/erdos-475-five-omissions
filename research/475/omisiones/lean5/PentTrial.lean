import PentMotion
import Fin5Gate
import Normalizar

namespace Graham.Pent.Meter
open Fin5
variable {p q n x s g : Nat} {y : V5} {a b c d e : Int}

theorem meter_ok (ok : inBounds q n x s g = true) :
    0 < q ∧ q ≤ 3 ∧ 7 ≤ g ∧ g+7 ≤ s ∧ x ≠ q ∧ x ≠ g-q ∧ x ≠ g ∧
    (x > s ∨ x+q < s) ∧ Margin q n x s g := by
  match q with
  | 0 | 1 | 2 | 3 | _+4 => simp [inBounds,Margin] at ok ⊢ <;> omega

theorem gate_from_simple {neg : Bool} (hx : 0 < x) (ls : x+q ≤ (p-3)/2)
    (rs : s+g ≤ (p-3)/2) (ok : inBounds q ((p-3)/2) x s g = true)
    (nd : ((pattern q x s g neg).map Int.natAbs).Nodup) : Gate p q x s g neg := by
  obtain ⟨pq,hq,hg,gs,xq,xg,x0,side,m⟩ := meter_ok ok
  refine ⟨?_,?_,?_,⟨xq,xg,x0,side⟩,m⟩
  · cases neg <;> simp <;> omega
  · cases neg <;> simp <;> omega
  · cases neg <;> simp [pattern] at nd ⊢ <;> omega

theorem pair_order (h : a+b = -(q:Int)) (pos : 0 < max a b) :
    [(Int.ofNat (max a b).toNat),-(Int.ofNat (max a b).toNat)-q].Perm [a,b] := by
  have same : Int.ofNat (max a b).toNat = max a b := Int.toNat_of_nonneg (by omega)
  rcases Int.le_total a b with ab|ba
  · rw [show -(Int.ofNat (max a b).toNat)-q = a by omega,show Int.ofNat (max a b).toNat=b by omega]
    exact .swap _ _ _
  rw [show -(Int.ofNat (max a b).toNat)-q = b by omega,show Int.ofNat (max a b).toNat=a by omega]

theorem sorted_perm (c d e : Int) :
    [min (min c d) e,min (max c d) (max (min c d) e),max (max c d) e].Perm [c,d,e] := by
  have first : [min c d,max c d,e].Perm [c,d,e] := by
    rcases Int.le_total c d with h|h
    · rw [Int.min_eq_left h,Int.max_eq_right h]
    rw [Int.min_eq_right h,Int.max_eq_left h]
    exact .swap _ _ _
  apply List.Perm.trans _ first
  generalize le : min c d = l
  generalize he : max c d = r
  have lr : l ≤ r := by omega
  rcases Int.le_total e l with h|h
  · rw [Int.min_eq_right h,Int.max_eq_left h,Int.min_eq_right lr,Int.max_eq_left (show e≤r by omega)]
    exact (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
  rw [Int.min_eq_left h,Int.max_eq_right h]
  rcases Int.le_total e r with er|er
  · rw [Int.min_eq_right er,Int.max_eq_left er]
    exact (List.Perm.swap _ _ _).cons _
  rw [Int.min_eq_left er,Int.max_eq_right er]

theorem asc_ok (sum : a+b = -(q:Int)) (nd : ([a,b,c,d,e].map Int.natAbs).Nodup)
    (ok : asc p q a b c d e = true) (sol : Solves p) :
    GrahamFor p [a,b,c,d,e] := by
  simp only [asc,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨xp,sp⟩,gp⟩,eq⟩,ls⟩,rs⟩,ok⟩ := ok
  have ab := pair_order sum xp
  let x := (max a b).toNat
  have hx : 0 < x := by unfold x; omega
  by_cases sign : 0 < d
  · simp only [sign,↓reduceIte] at sp gp eq rs ok
    have pe : (pattern q x e.toNat (d-q).toNat false).Perm [a,b,c,d,e] := by
      simp only [pattern,Bool.false_eq_true,↓reduceIte,Int.one_mul,Int.neg_mul]
      rw [show (q:Int)+↑(d-(q:Int)).toNat = d by omega,
          show -((e.toNat:Int)+↑(d-(q:Int)).toNat) = c by omega,
          show (e.toNat:Int) = e by omega]
      exact ab.append ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _))
    exact Mirror.change (sol _ _ _ _ _ (gate_from_simple hx ls (by omega) ok
      ((pe.map _).nodup_iff.mpr nd))) pe.symm
  · simp only [sign,↓reduceIte] at sp gp eq rs ok
    have pe : (pattern q x (-c).toNat (q-d).toNat true).Perm [a,b,c,d,e] := by
      simp only [pattern,↓reduceIte,Int.neg_neg,Int.one_mul,Int.neg_mul]
      rw [show (q:Int)+ -↑((q:Int)-d).toNat = d by omega,
          show ((-c).toNat:Int)+↑((q:Int)-d).toNat = e by omega,
          show -((-c).toNat:Int) = c by omega]
      exact ab.append ((List.Perm.swap _ _ _).cons _)
    exact Mirror.change (sol _ _ _ _ _ (gate_from_simple hx ls (by omega) ok
      ((pe.map _).nodup_iff.mpr nd))) pe.symm

theorem trial_ok (sol : Solves p) (nd : (y.toList.map Int.natAbs).Nodup)
    (ok : trial p q y = true) : GrahamFor p y.toList := by
  have pp := ((sorted_perm y.c y.d y.e).cons y.b).cons y.a
  simp only [trial,Bool.and_eq_true,beq_iff_eq] at ok
  exact Mirror.change (asc_ok ok.1 ((pp.map _).nodup_iff.mpr nd) ok.2 sol) pp.symm

#print axioms trial_ok
end Graham.Pent.Meter
