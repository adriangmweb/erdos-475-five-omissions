import PentFinish
import Fin5Gate

namespace Graham.Pent.Targets
open Fin5

variable {q t u d a b i j n δ k : Nat} {tail neg r : Bool} {need : Prop}

theorem finished (hq : 1 ≤ q ∧ q ≤ 3) : Finish baseBook q := by
  rcases (show q=1 ∨ q=2 ∨ q=3 by omega) with rfl|rfl|rfl
  · exact goal1
  · exact goal2
  · exact goal3

theorem select (test : FiniteCuts baseBook q) (hq : 1≤q ∧ q≤3)
    (hd : δ≤1) (want : Want q tail δ a b)
    (size : pairSize (kind q tail) a b=n)
    (ask : need → Eligible q tail δ n a i) (neg : Bool) :
    ∃ e, Shape (kind q tail) n a b e ∧ Mark q (which a (role q tail neg δ)) e ∧
       (need → Adj i (i+q) e) := by
  obtain ⟨u,d,r,ea,eb⟩ : ∃ u d r, a=lowerEnd u d r ∧ b=otherEnd u d r := by
    by_cases ab : a≤b
    · exact ⟨a,b-a,false,rfl,show b=a+(b-a) by omega⟩
    exact ⟨b,a-b,true,show a=b+(a-b) by omega,rfl⟩
  subst a b
  rw [Ends] at size
  subst n
  obtain ⟨positive,avail⟩ := (finished hq).now hq hd want neg
  have res := test.induct baseGood _ u d r _ (role_valid hq hd tail neg) positive
  by_cases doIt : need
  · obtain ⟨e,sh,mk,ad⟩ := res.2 i (avail i (ask doIt))
    exact ⟨e,sh,mk,fun _ => ad⟩
  obtain ⟨e,sh,mk⟩ := res.1
  exact ⟨e,sh,mk,fun t => (doIt t).elim⟩

theorem select_left (test : FiniteCuts baseBook q) (hq : 1≤q ∧ q≤3)
    (hd : δ≤1) (want : Want q false δ a b)
    (ask : need → Eligible q false δ (a+b+1) a i) :
    ∃ e, Block a b e ∧ Starts (a-δ) e ∧ (need → Adj i (i+q) e) := by
  obtain ⟨e,sh,mk,ad⟩ := select test hq hd want (n:=a+b+1) rfl ask false
  refine ⟨e,(show a+b+1=a+b+1 ∧ Block a b e from sh).2,?_,ad⟩
  rcases (show δ=0 ∨ δ=1 by omega) with rfl|rfl <;> exact mk

theorem select_right (test : FiniteCuts baseBook q) (hq : 1≤q ∧ q≤3)
    (hd : δ≤1) (want : Want q true δ a b)
    (size : pairSize (kind q true) a b=n)
    (ask : need → Eligible q true δ n a i) (neg : Bool) :
    ∃ f, Tile q n b a f ∧ Adj (n-(b+δ)) (n-(if neg then b+δ-q else b+δ+q)) f ∧
       (need → Adj i (i+q) f) := by
  obtain ⟨e,sh,mk,ad⟩ := select test hq hd want size ask neg
  obtain ⟨la,lb⟩ := want.enough hd
  refine ⟨e.reverse,?_,Adj.turn ?_,fun h => (ad h).turn⟩
  · rcases (show q=1 ∨ q=2 ∨ q=3 by omega) with rfl|rfl|rfl
    · obtain ⟨rfl,w⟩ := show n=a+b+1 ∧ Block a b e from sh
      exact w.tile.turn
    · exact Tile.turn sh
    · exact Tile.turn sh
  have anchor : Adj (n-(b+δ)-(if neg then 0 else q)) (n-(b+δ)-(if neg then 0 else q)+q) e := by
    have r : 2<role q true neg δ ∧ a+role q true neg δ-8=n-(b+δ)-(if neg then 0 else q) := by
      rcases (show q=1 ∨ q=2 ∨ q=3 by omega) with rfl|rfl|rfl <;>
        cases neg <;> simp [kind,role,bias,pairSize] at size ⊢ <;> omega
    simp only [which,ite_eq_right (show role q true neg δ ≠0 by omega),
      ite_eq_right (show role q true neg δ ≠1 by omega),
      ite_eq_right (show role q true neg δ ≠2 by omega),r.2] at mk
    exact mk
  have lo : a+b ≤ n+1 := by unfold pairSize at size; split at size <;> omega
  cases neg
  · simp only [Bool.false_eq_true,↓reduceIte] at anchor ⊢
    rw [show n-(b+δ)-q+q=n-(b+δ) by omega,show n-(b+δ)-q=n-(b+δ+q) by omega] at anchor
    exact anchor.swap
  · simp only [↓reduceIte,Nat.sub_zero] at anchor ⊢
    rw [show n-(b+δ-q)=n-(b+δ)+q by omega]
    exact anchor

#print axioms select_right
end Graham.Pent.Targets
