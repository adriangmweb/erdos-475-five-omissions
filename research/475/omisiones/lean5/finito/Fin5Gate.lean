import Modulo

namespace Graham.Fin5

/-- The extra restrictions in the three rows of puente/reduccion.md. All
interval exclusions are strict at the endpoints of the allowed components. -/
def Margin (q n x s g : Nat) : Prop :=
  let r := s+g
  let h := n-r
  (q = 1 ∧ 12 ≤ g ∧ 11 ≤ h ∧ g+13 ≤ s ∧
    (h+9 < g ∨ g+7 < h) ∧ (s+7 < 2*g ∨ 2*g+9 < s) ∧
    x ≠ g+1 ∧ x ≠ g+2 ∧ x ≠ r+1) ∨
  (q = 2 ∧ 9 ≤ g ∧ 9 ≤ h ∧ g+9 ≤ s ∧
    (h+13 < g ∨ g+7 < h) ∧ (s+15 < 2*g ∨ 2*g+8 < s) ∧
    x ≠ n-3 ∧ x ≠ s+2 ∧ x ≠ s-4) ∨
  (q = 3 ∧ 7 ≤ g ∧ 7 ≤ h ∧ g+7 ≤ s ∧
    (h+8 < g ∨ g+6 < h) ∧ (s+8 < 2*g ∨ 2*g+8 < s) ∧
    x ≠ 2)

/-- The normalized pair is x,-x-q. The sign flag is true for ε=-1.
The auxiliary magnitude g is distinct from x and x+q by the two common
exclusions. All other separations involving g follow from the margins. -/
structure Gate (p q x s g : Nat) (neg : Bool) : Prop where
  positive : 0 < x ∧ 0 < s ∧ 0 < g ∧ 0 < (if neg then g-q else g+q)
  bounds : x+q ≤ (p-3)/2 ∧ s+g ≤ (p-3)/2 ∧ g < s ∧ (if neg then g-q else g+q) < s
  distinct : [x,x+q,g,(if neg then g-q else g+q),s,s+g].Nodup
  common : x ≠ q ∧ x ≠ g-q ∧ x ≠ g ∧ (x > s ∨ x+q < s)
  margin : Margin q ((p-3)/2) x s g

def pattern (q x s g : Nat) (neg : Bool) : List Int :=
  let ε : Int := if neg then -1 else 1
  [(x:Int),-(x:Int)-q,ε*s,-ε*((s:Int)+g),(q:Int)+ε*g]

def Solves (p : Nat) : Prop :=
  ∀ (q x s g : Nat) (neg : Bool), Gate p q x s g neg → GrahamFor p (pattern q x s g neg)

end Graham.Fin5
