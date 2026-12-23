import PentApply

namespace Graham.Pent

inductive Tag
 | free
 | first (i : Nat)
 | near (i : Nat)
 deriving DecidableEq, Repr

def Mark (q : Nat) (k : Tag) (e : List Nat) : Prop :=
  match k with
  | .free => True
  | .first i => Starts i e
  | .near i => Adj i (i+q) e

def Shape (t n a b : Nat) (e : List Nat) : Prop :=
  if t=0 then n=a+b+1 ∧ Block a b e else Tile t n a b e

/-- A mask contains one bit for every optional second pair. The
fixed requirement must also be achievable when the mask is empty. -/
def Covers (q t n a b : Nat) (k : Tag) (mask : Nat) : Prop :=
  (∃ e, Shape t n a b e ∧ Mark q k e) ∧
  ∀ i, mask.testBit i = true → ∃ e, Shape t n a b e ∧ Mark q k e ∧ Adj i (i+q) e

end Graham.Pent
