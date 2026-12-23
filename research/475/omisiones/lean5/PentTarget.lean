import PentLift

namespace Graham.Pent
namespace Targets

variable {q t u d a b i j n s m z δ k : Nat} {tail neg r : Bool}

def kind (q : Nat) (tail : Bool) := if tail && q != 1 then q else 0
def bias (q : Nat) (tail : Bool) := if tail && q != 2 then 2 else 0
def role (q : Nat) (tail neg : Bool) (δ : Nat) : Nat :=
  if tail then 7 + bias q tail - δ - (if neg then 0 else q) else 1+δ

def reqG (q : Nat) := if q=1 then 12 else if q=2 then 9 else 7
def reqH (q : Nat) (tail : Bool) := if q=1 then (if tail then 13 else 11)
  else if q=2 then 9 else 7
def floorGap (q : Nat) (tail : Bool) := if q=1 then (if tail then 7 else 9)
  else if q=2 then (if tail then 15 else 13) else 8
def ceilGap (q : Nat) (tail : Bool) := if q=1 then (if tail then 9 else 7)
  else if q=2 then (if tail then 8 else 7) else (if tail then 8 else 6)

/-- The hypotheses on one block, expressed using its endpoints. -/
def Want (q : Nat) (tail : Bool) (δ a b : Nat) : Prop :=
  b%2=0 ∧ reqG q ≤ b+δ ∧ reqH q tail+δ ≤ a+bias q tail ∧
  (a+bias q tail+floorGap q tail < b+2*δ ∨ b+2*δ+ceilGap q tail < a+bias q tail)

instance (q : Nat) (tail : Bool) (δ a b : Nat) : Decidable (Want q tail δ a b) := by
  unfold Want; infer_instance

theorem limits (q : Nat) (tail : Bool) :
    7 ≤ reqG q ∧ reqG q ≤ 12 ∧ 7 ≤ reqH q tail ∧ reqH q tail ≤ 13 ∧
    floorGap q tail ≤ 15 ∧ ceilGap q tail ≤ 9 ∧ bias q tail ≤ 2 := by
  unfold reqG reqH floorGap ceilGap bias
  by_cases a : q=1 <;> by_cases b : q=2 <;> cases tail <;> simp [a,b]

theorem Want.enough (w : Want q tail δ a b) (de : δ≤1) :
    5≤a ∧ 6≤b := by
  have := limits q tail
  unfold Want at w
  omega

theorem Want.short (w : Want q tail δ (lowerEnd u d r) (otherEnd u d r)) (de : δ≤1) :
    Want q tail δ (lowerEnd (clip u) (clip d) r) (otherEnd (clip u) (clip d) r) := by
  have hu := clip_data u
  have hd := clip_data d
  have := limits q tail
  cases r <;> simp only [Want,lowerEnd,otherEnd,Bool.false_eq_true,↓reduceIte] at w ⊢ <;> omega

theorem role_valid (hq : 1≤q ∧ q≤3) (hd : δ≤1) (tail neg : Bool) :
    Allowed q (kind q tail) (role q tail neg δ) := by
  rcases (show q=1 ∨ q=2 ∨ q=3 by omega) with rfl|rfl|rfl <;>
    rcases (show δ=0 ∨ δ=1 by omega) with rfl|rfl <;>
    cases tail <;> cases neg <;> simp [Allowed,kind,role,bias]

def capLen (q : Nat) (tail : Bool) (n : Nat) :=
  if kind q tail=0 then n-1-q else n-q

def Eligible (q : Nat) (tail : Bool) (δ n a i : Nat) :=
  i < capLen q tail n ∧
  (q=1 → a-i≠δ+1 ∧ a-i≠δ+2) ∧
  (q=2 → i≠1 ∧ n-i ≠ (if tail then 4 else 5)) ∧
  (q=3 → tail=true → n-i≠5 ∧ n-i≠6)

theorem Eligible.short (hi : Eligible q tail δ (span t u d) (lowerEnd u d r) i)
    (p : ClosePoint t u d i j) (hq : 1≤q ∧ q≤3) (hd : δ≤1) :
    Eligible q tail δ (span t (clip u) (clip d)) (lowerEnd (clip u) (clip d) r) j := by
  have near : Edge (lowerEnd u d r-i) (lowerEnd (clip u) (clip d) r-j) := by
    cases r
    · exact p.one
    · exact p.two
  have left := p.start
  have right := p.stop
  unfold Edge at near left right
  obtain ⟨len,one,two,three⟩ := hi
  refine ⟨?_,?_,?_,?_⟩
  · clear one two three near left
    unfold capLen at *
    by_cases zero : kind q tail=0 <;> simp only [zero,↓reduceIte] at len ⊢ <;> omega
  · intro eq
    have := one eq
    omega
  · intro eq
    have := two eq
    cases tail <;> simp only [Bool.false_eq_true,↓reduceIte] at this ⊢ <;> omega
  · intro eq tt
    have := three eq tt
    omega

end Targets
end Graham.Pent
