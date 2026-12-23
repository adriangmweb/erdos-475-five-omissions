import PentCutsRule
import PentBookData

/-! The representative pairs are exactly the pairs with minimum at most
79 and absolute difference at most 79. Only pairs with a coordinate
strictly above 46 are needed. -/
namespace Graham.Pent.CutProof

def low (u : Nat) := if u ≤ 46 then 47 else u-79
def high (u : Nat) := if u ≤ 79 then u+79 else 79

def Line (f : Book) (q t u : Nat) :=
  ValidSpan f q t u (low u) (high u + 1 - low u)

def Grid (f : Book) (q t : Nat) := BookProof.First 159 (Line f q t)

theorem grid_ok {f : Book} {q t u d : Nat} (h : Grid f q t)
    (bounds : (u≤79 ∨ d≤79) ∧ u≤d+79 ∧ d≤u+79) (big : 46<u ∨ 46<d) :
    Valid f q t u d := by
  apply h u (by omega) d
  · unfold low
    split <;> omega
  · unfold high low
    split <;> split <;> omega

end Graham.Pent.CutProof
