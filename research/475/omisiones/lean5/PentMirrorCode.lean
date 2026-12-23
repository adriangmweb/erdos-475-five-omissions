import PentRules

namespace Graham.Pent

def reflectCode (n b : Nat) :=
  if b=0 then 0 else mirrorBits n (b-1)+1

variable {a b k i x u d q t : Nat} {w : Int} {f : Book}

theorem mirror_get_iff : (mirrorBits k x).testBit i = true ↔
    i < k ∧ x.testBit (k-1-i) = true := by
  refine ⟨mirror_get,?_⟩
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rintro ⟨lt,h⟩
    rw [mirrorBits,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,
      Nat.testBit_shiftRight,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      Bool.and_eq_true]
    by_cases zero : i=0
    · subst i
      exact Or.inr ⟨by simpa using h,by decide⟩
    exact Or.inl ⟨by omega,ih ⟨by omega,by rwa [show k-1-(i-1)=k+1-1-i by omega]⟩⟩

theorem flip_present : reflectCode k x ≠ 0 ↔ x≠0 := by
  unfold reflectCode
  split <;> simp_all

theorem flip_hit :
    Hit (reflectCode k x) w ↔ 0 ≤ w ∧ Hit x ((k:Int)-1-w) := by
  by_cases z : x=0
  · simp [Hit,reflectCode,z]
  by_cases le : 0 ≤ w
  · rw [Hit,flip_present,reflectCode,ite_eq_right z,Nat.add_sub_cancel,
      mirror_get_iff,Hit,show ((k:Int)-1-w).toNat = k-1-w.toNat by omega]
    rw [show w.toNat<k ↔ 0≤(k:Int)-1-w by omega]
    simp only [le,ne_eq,z,not_false_eq_true,true_and]
  · simp only [Hit,le,false_and,and_false]

theorem tag_mirror (ok : Allowed q 0 k) (guard : aligned u (flipKey q k) = true) :
    (which u (flipKey q k)).mirror q (2*u+d+1) = which (u+d) k := by
  by_cases free : k=0
  · subst k
    rfl
  by_cases head : k=1
  · subst k
    have := show 1≤u from of_decide_eq_true guard
    change Tag.first (2*u+d+1-2-(u-1))=Tag.first (u+d)
    congr 1
    omega
  by_cases two : k=2
  · subst k
    change Tag.first (2*u+d+1-2-u)=Tag.first (u+d-1)
    congr 1
    omega
  have large : 3≤flipKey q k := by
    unfold flipKey Allowed at *
    split <;> (try split) <;> (try split) <;> omega
  have h : 8≤u+flipKey q k := by
    simp only [aligned,ite_eq_right (show flipKey q k≠2 by omega),
      ite_eq_left large,decide_eq_true_eq] at guard
    exact guard
  have e : flipKey q k = 15-q-k := by
    simp only [flipKey,ite_eq_right free,ite_eq_right head,ite_eq_right two]
  simp only [which,ite_eq_right free,ite_eq_right head,ite_eq_right two,
    ite_eq_right (show flipKey q k≠0 by omega),ite_eq_right (show flipKey q k≠1 by omega),
    ite_eq_right (show flipKey q k≠2 by omega),Tag.mirror]
  unfold Allowed at ok
  congr 1
  omega

def paid (f : Book) (q t u d : Nat) (r : Bool) (k : Nat) :=
  if r then
    if t=0 then
      if aligned u (flipKey q k) then
        reflectCode (2*u+d-q) (offers f q 0 u d false (flipKey q k) 26)
      else 0
    else if k=0 then offers f q t u d false 0 26 else offers f q t u d true k 26
  else offers f q t u d false k 26

theorem ready.pay (ih : ready f q (span t u d)) (ok : Allowed q t k) (r : Bool) :
    Can q t (span t u d) (lowerEnd u d r) (otherEnd u d r)
      (which (lowerEnd u d r) k) (paid f q t u d r k) := by
  cases r
  · exact ih.all ok (by simp) 26
  simp only [paid,↓reduceIte]
  split
  · rename_i plain
    subst t
    split
    · rename_i adm
      have l := ih.all (tail:=false) ok.mirror (by simp) 26
      intro hx
      have pres := flip_present.mp hx
      have r := (l pres).reflect
      rw [reflectCode,ite_eq_right pres,Nat.add_sub_cancel]
      simp only [span,show (0:Nat)≠2 by decide,lowerEnd,otherEnd,Bool.false_eq_true,↓reduceIte,Nat.add_sub_cancel] at r ⊢
      rwa [tag_mirror ok adm] at r
    · exact .zero
  · rename_i special
    split
    · rename_i free
      subst k
      exact fun h => (ih.all (tail:=false) ok (by simp) 26 h).back rfl
    · exact ih.all ok (by unfold Allowed at ok; omega) 26

#print axioms ready.pay
end Graham.Pent
