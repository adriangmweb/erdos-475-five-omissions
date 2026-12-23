import PentCode
namespace Graham.Pent

/-- Two orientations of the split. c is always a short endpoint.
In the second case the marked part is the right child. -/
def cutCode (f : Book) (q t u d : Nat) (tail : Bool) (k c : Nat) : Nat :=
  if c < d then
    if tail then
      if (t=2 ∧ u+c<2) ∨ aligned c k = false then 0 else
        splice (u+d-c)
          (pairRead f q 0 u (d-c-1) 0)
          (pairRead f q t c u k)
    else
      if t=2 ∧ u+(d-c-1)<2 then 0 else
        splice (u+c+1)
          (pairRead f q 0 u c k)
          (pairRead f q t u (d-c-1) 0)
  else 0

def offers (f : Book) (q t u d : Nat) (tail : Bool) (k : Nat) : Nat → Nat
 | 0 => 0
 | l+1 => mix (cutCode f q t u d tail k l) (offers f q t u d tail k l)

def pivot (u d : Nat) (tail : Bool) (x : Int) : Int :=
  if tail then (u:Int)+d-x else x+u

variable {u d U D q t k c l : Nat} {tail : Bool} {x y : Int} {f : Book}

structure MatchCode (a b : Nat) (x y : Int) : Prop where
  avail : a≠0 ↔ b≠0
  hit : Hit a x ↔ Hit b y

theorem MatchCode.zero : MatchCode 0 0 x y := ⟨Iff.rfl,by simp [Hit]⟩

theorem MatchCode.mixAB {a b e g : Nat} (a1 : MatchCode a b x y) (a2 : MatchCode e g x y) :
    MatchCode (mix a e) (mix b g) x y := by
  constructor
  · rw [mix_present,mix_present,a1.avail,a2.avail]
  · rw [mix_hit,mix_hit,a1.hit,a2.hit]

theorem MatchCode.spliceAB {a b e g i j : Nat} (a1 : MatchCode a b x y)
    (a2 : MatchCode e g (x-i) (y-j)) :
    MatchCode (splice i a e) (splice j b g) x y := by
  constructor
  · rw [splice_present,splice_present,a1.avail,a2.avail]
  · rw [splice_hit,splice_hit,a1.avail,a2.avail,a1.hit,a2.hit]

theorem Similar.matchCode {a b A B : Nat} (h : Similar a b A B x y) :
    MatchCode (pairRead (expandRow f) q t a b k) (pairRead (expandRow f) q t A B k) x y :=
  ⟨h.present _,h.hit _⟩

theorem Frame.matchCut (h : Frame u d U D x y) (lt : c<26) :
    MatchCode (cutCode (expandRow f) q t u d tail k c)
      (cutCode (expandRow f) q t U D tail k c) (pivot u d tail x) (pivot U D tail y) := by
  unfold cutCode pivot
  simp only [h.use lt]
  by_cases cd : c<D
  · rw [ite_eq_left cd,ite_eq_left cd]
    have ud := (h.use lt).mpr cd
    have := h.left.1
    have := h.gap.1
    cases tail
    · simp only [Bool.false_eq_true,↓reduceIte]
      simp only [show (t=2 ∧ u+(d-c-1)<2) ↔ (t=2 ∧ U+(D-c-1)<2) by omega]
      split
      · exact .zero
      · exact (h.short lt).matchCode.spliceAB (h.wide lt ud).matchCode
    · simp only [↓reduceIte]
      simp only [show (t=2 ∧ u+c<2) ↔ (t=2 ∧ U+c<2) by omega]
      split
      · exact .zero
      · exact (h.wideRev lt ud).matchCode.spliceAB (h.shortRev lt ud).matchCode
  · rw [ite_eq_right cd,ite_eq_right cd]
    exact .zero

theorem Frame.matchOffers (h : Frame u d U D x y) (lt : l≤26) :
    MatchCode (offers (expandRow f) q t u d tail k l)
      (offers (expandRow f) q t U D tail k l) (pivot u d tail x) (pivot U D tail y) := by
  induction l with
  | zero => exact .zero
  | succ l ih =>
    rw [offers,offers]
    exact (h.matchCut (by omega)).mixAB (ih (by omega))

theorem Frame.matchParent (h : Frame u d U D x y) (r : Bool) :
    MatchCode (expandRow f q t u d r k) (expandRow f q t U D r k)
      (pivot u d tail x) (pivot U D tail y) := by
  refine ⟨expand_nonzero f h.left.peer h.gap.peer,expand_hit _ ?_⟩
  cases tail
  · exact h.row
  · simpa only [pivot,↓reduceIte,Int.add_zero] using h.back 0 (by omega)

#print axioms Frame.matchOffers
end Graham.Pent
