import PentBounds
import PentBook

namespace Graham.Pent.Targets

def rowTest (f : Book) (q u d : Nat) (r : Bool) (δ : Nat) :=
  verify f q u d r false false δ &&
  verify f q u d r true false δ && verify f q u d r true true δ

def lineTest (f : Book) (q u : Nat) : Nat → Bool
 | 0 => true
 | i+1 => rowTest f q u i false 0 && rowTest f q u i false 1 &&
          rowTest f q u i true 0 && rowTest f q u i true 1 &&
          lineTest f q u i

def regionTest (f : Book) (q : Nat) : Nat → Nat → Bool
 | _,0 => true
 | i,l+1 => lineTest f q i 49 && regionTest f q (i+1) l

theorem lineTest_ok {f : Book} {q u d w : Nat} (h : lineTest f q u w = true)
    (lt : d<w) (r tail neg : Bool) (δ : Nat) (hd : δ≤1) :
    verify f q u d r tail neg δ = true := by
  induction w with
  | zero => omega
  | succ w ih =>
    rw [lineTest,Bool.and_eq_true] at h
    by_cases last : d=w
    · subst d
      have z := h.1
      simp only [Bool.and_eq_true] at z
      have u1 : rowTest f q u w r δ = true := by
        rcases (show δ=0 ∨ δ=1 by omega) with rfl|rfl <;> cases r <;>
          first | exact z.1.1.1 | exact z.1.1.2 | exact z.1.2 | exact z.2
      simp only [rowTest,Bool.and_eq_true] at u1
      cases tail <;> cases neg <;> first | exact u1.1.1 | exact u1.1.2 | exact u1.2
    exact ih h.2 (by omega)

theorem region_ok {f : Book} {q i j u : Nat} (h : regionTest f q i j = true)
    (le : i≤u) (lt : u<i+j) : lineTest f q u 49 = true := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [regionTest,Bool.and_eq_true] at h
    by_cases eq : i=u
    · exact eq ▸ h.1
    exact ih h.2 (by omega) (by omega)

theorem region_full {f : Book} {q : Nat} (h : regionTest f q 0 49 = true) : Finish f q := by
  intro u d r tail neg δ lu ld l
  exact lineTest_ok (d:=d) (region_ok (u:=u) h (by omega) (by omega)) (by omega) r tail neg δ l

set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem goal1 : Finish baseBook 1 := region_full (by decide +kernel)
theorem goal2 : Finish baseBook 2 := region_full (by decide +kernel)
theorem goal3 : Finish baseBook 3 := region_full (by decide +kernel)
#print axioms goal1
#print axioms goal2
#print axioms goal3
end Graham.Pent.Targets
