import PentOffers

namespace Graham.Pent

/-- Only keys occurring in the three tests and their reflections
are required. -/
def Allowed (q t k : Nat) : Prop :=
  1 ≤ q ∧ q ≤ 3 ∧ (t=0 ∨ (t=q ∧ 2≤q ∧ k≠1 ∧ k≠2)) ∧ k≤9 ∧ (k≤2 ∨ 6≤q+k)

def flipKey (q k : Nat) :=
  if k=0 then 0 else if k=1 then 2 else if k=2 then 1 else 15-q-k

def ready (f : Book) (q n : Nat) : Prop :=
  ∀ t u d r k, Allowed q t k → span t u d < n →
    RowOK q t u d r k (f q t u d r k)

variable {a b c u d q t k n m l : Nat} {tail : Bool} {f : Book}

theorem Allowed.plain (h : Allowed q t k) : Allowed q 0 k := by unfold Allowed at *; omega
theorem Allowed.free (h : Allowed q t k) : Allowed q t 0 := by unfold Allowed at *; omega
theorem Allowed.mirror (h : Allowed q t k) : Allowed q 0 (flipKey q k) := by
  unfold Allowed flipKey at *
  split <;> (try split) <;> (try split) <;> omega

theorem ready.pair (ih : ready f q n)
    (ok : Allowed q t k) (sz : pairSize t a b < n) :
    Can q t (pairSize t a b) a b (which a k) (pairRead f q t a b k) := by
  unfold pairRead
  split
  · have eq : span t a (b-a)=pairSize t a b := by unfold span pairSize; split <;> omega
    have r := ih t a (b-a) false k ok (by omega)
    simp only [RowOK,lowerEnd,otherEnd,Bool.false_eq_true,↓reduceIte,
      show a+(b-a)=b by omega,eq] at r
    exact r
  · have eq : span t b (a-b)=pairSize t a b := by unfold span pairSize; split <;> omega
    have r := ih t b (a-b) true k ok (by omega)
    simp only [RowOK,lowerEnd,otherEnd,↓reduceIte,show b+(a-b)=a by omega,eq] at r
    exact r

theorem ready.left (ih : ready f q (span t u d)) (ok : Allowed q t k) (c : Nat) :
    Can q t (span t u d) u (u+d) (which u k) (cutCode f q t u d false k c) := by
  simp only [cutCode,Bool.false_eq_true,↓reduceIte]
  split
  · split
    · exact .zero
    have sz : u+c+1+pairSize t u (d-c-1)=span t u d := by
      unfold pairSize span
      split <;> omega
    have pos : 0<pairSize t u (d-c-1) := by unfold pairSize; split <;> omega
    have p := ih.pair (a:=u) (b:=c) ok.plain (by unfold pairSize; simp; omega)
    have r := ih.pair (a:=u) (b:=d-c-1) ok.free (by omega)
    change Can q 0 (u+c+1) u c (which u k) _ at p
    have w := p.front r
    rwa [sz,show d-c-1+(u+c+1)=u+d by omega] at w
  · exact .zero

theorem ready.right (ih : ready f q (span t u d)) (ok : Allowed q t k)
    (hi : k≠1 ∧ k≠2) (c : Nat) :
    Can q t (span t u d) (u+d) u (which (u+d) k) (cutCode f q t u d true k c) := by
  simp only [cutCode,↓reduceIte]
  split
  · split
    · exact .zero
    rename_i pass
    have sz : u+d-c+pairSize t c u=span t u d := by
      unfold pairSize span
      split <;> omega
    have pos : 0<pairSize t c u := by unfold pairSize; split <;> omega
    have p := ih.pair (a:=u) (b:=d-c-1) ok.free.plain (by unfold pairSize; simp; omega)
    have r := ih.pair (a:=c) (b:=u) ok (by omega)
    rw [show pairSize 0 u (d-c-1)=u+d-c by unfold pairSize; simp; omega] at p
    have turn : (which c k).both = true := by
      unfold which
      split <;> (try split) <;> (try split) <;> first | rfl | omega
    have move : (which c k).move (u+d-c)=which (u+d) k := by
      by_cases zero : k=0
      · subst k
        rfl
      have le : 8 ≤ c+k := by
        have h : aligned c k ≠ false := fun h => pass (Or.inr h)
        simp only [aligned,ite_eq_right hi.2,ite_eq_left (show 3≤k by omega)] at h
        apply Classical.byContradiction
        exact fun e => h (decide_eq_false e)
      simp only [which,ite_eq_right zero,ite_eq_right hi.1,ite_eq_right hi.2,Tag.move]
      congr 1
      omega
    have w := p.tail r turn
    rwa [sz,move,show c+(u+d-c)=u+d by omega] at w
  · exact .zero

theorem ready.all (ih : ready f q (span t u d)) (ok : Allowed q t k)
    (hi : tail=true → k≠1 ∧ k≠2) (l : Nat) :
    Can q t (span t u d) (lowerEnd u d tail) (otherEnd u d tail)
      (which (lowerEnd u d tail) k) (offers f q t u d tail k l) := by
  induction l with
  | zero => exact .zero
  | succ l il =>
    rw [offers]
    apply Can.mixCode _ il
    cases tail
    · exact ih.left ok l
    · exact ih.right ok (hi rfl) l

#print axioms ready.all
end Graham.Pent
