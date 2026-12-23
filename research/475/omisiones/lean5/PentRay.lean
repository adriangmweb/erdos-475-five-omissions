import PentVec
import PentExterior
import Traslado

namespace Graham.Pent.Meter

def Ray (p : Nat) (z v : V5) : Prop :=
  ∃ k : ZMod p, k ≠ 0 ∧
    v.toList.map (fun x : Int => (x : ZMod p)) =
    z.toList.map (fun x : Int => k * (x : ZMod p))

end Graham.Pent.Meter
