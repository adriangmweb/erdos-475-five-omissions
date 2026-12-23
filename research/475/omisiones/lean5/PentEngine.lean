import PentExterior
import PentSieve

namespace Graham.Pent.Meter

/-- All modular collapses at the third cut are tested before discarding
degenerate integral directions. The choice of basis is checked locally. -/
def collapse (c : Case) (w : Blade) (p : Nat) : Bool :=
  axes.any fun a =>
    let x := contract w a
    axes.any fun b =>
      let y := contract w b
      b.dot x % (p:Int) != 0 && passes c.es p x &&
        (List.range p).all fun t => passes c.es p (expand t x y)

/-- For an integral direction, each admissible obstruction for a fourth pair
must have a nonzero dot product and every relevant prime divisor is tested. -/
@[inline] def fourth (c : Case) (rs : List Rule) (z : V5) (j : Nat) : Bool :=
  let v := pair j z
  !(rs.any fun r => r.row.dot v == 0) &&
  rs.all fun r => eachDivisor c.s (r.row.dot v).natAbs (fun p => passes c.es p z)

def entire (c : Case) (z : V5) : Bool :=
  let b := threshold z
  z.toList.sum == 0 && pool.all fun p => b ≤ p || passes c.es p z

def line (c : Case) (rs : List Rule) (z : V5) : Bool :=
  !regular z || (threshold z ≤ 510 && z.toList.sum == 0) ||
  pairs.any (fourth c rs z) || entire c z

def third (c : Case) (rs : List Rule) (w : Blade) (v : V5) : Bool :=
  let g := content v
  eachDivisor c.s g (collapse c w) && line c rs (primitive v g)

def thirdAt (c : Case) (rs : List Rule) (w : Blade) (j k : Nat) (test : List Rule) : Bool :=
  !(test.any fun r => van (contract w (turn j k r.row))) &&
  test.all fun r => third c rs w (contract w (turn j k r.row))

def special (c : Case) (rs : List Rule) (w : Blade) : Bool :=
  pairs.any fun j =>
    (List.range 6).any fun k =>
      (List.range 3).any fun i =>
        van (contract w (turn j k (condition i))) &&
        thirdAt c rs w j k (rs.filter fun r => (options i).any (enabled r))

def rank (c : Case) (w : Blade) : Bool :=
  [w.ab,w.ac,w.ad,w.bc,w.bd,w.cd].any fun t =>
    eachDivisor c.s t.natAbs (fun _ => false)

def plane (c : Case) (low rs : List Rule) (w : Blade) : Bool :=
  rank c w &&
   (forbidden.any (fun t => van (contract w t)) ||
    pairs.any (fun j => low.any fun r => van (contract w (pair j r.row))) ||
    pairs.any (fun j => thirdAt c rs w j 0 rs) ||
    special c rs w)

def typeAt (c : Case) (family : List Rule) (i : Nat) (u : V5) : Bool :=
  let low := family.filter fun r => r.i < i
  let rs := family.filter fun r => i ≤ r.i
  pairs.any fun j =>
    (rs.all fun r => rank c (blade u (pair j r.row))) &&
    rs.all fun r => plane c low rs (blade u (pair j r.row))

def batch (es : Exceptions) (family : List Rule) (types : Array V5)
    (limit start count : Nat) : Bool :=
  let c := prep es limit
  (List.range' start count).all (fun i => typeAt c family i (types[i]?.getD default))

end Graham.Pent.Meter
