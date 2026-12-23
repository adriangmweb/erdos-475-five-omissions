import PentReflect

/-! Addressing a row by the lower endpoint, distance, orientation
and a small offset. A row is zero if absent, or its coverage mask plus one. -/
namespace Graham.Pent

abbrev Book := Nat → Nat → Nat → Nat → Bool → Nat → Nat

def span (t u d : Nat) : Nat := if t=2 then 2*u+d-1 else 2*u+d+1

def lowerEnd (u d : Nat) (rev : Bool) : Nat := if rev then u+d else u
def otherEnd (u d : Nat) (rev : Bool) : Nat := if rev then u else u+d

def which (a k : Nat) : Tag :=
  if k=0 then .free else if k=1 then .first a else if k=2 then .first (a-1)
  else .near (a+k-8)

def aligned (a k : Nat) : Bool :=
  if k=2 then decide (1 ≤ a) else if 3 ≤ k then decide (8 ≤ a+k) else true

def RowOK (q t u d : Nat) (rev : Bool) (k code : Nat) : Prop :=
  code ≠ 0 → Covers q t (span t u d) (lowerEnd u d rev) (otherEnd u d rev)
    (which (lowerEnd u d rev) k) (code-1)

def SoundBook (b : Book) : Prop := ∀ q t u d r k, RowOK q t u d r k (b q t u d r k)

end Graham.Pent
