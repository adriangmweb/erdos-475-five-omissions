import PentVec

namespace Graham.Pent
namespace Raw

def A : V5 := ⟨1,0,0,0,0⟩
def B : V5 := ⟨0,1,0,0,0⟩
def C : V5 := ⟨0,0,1,0,0⟩
def D : V5 := ⟨0,0,0,1,0⟩
def E : V5 := ⟨0,0,0,0,1⟩

def axes := [A,B,C,D,E]
def pair := [A,B]
def triples : List (V5 × V5 × V5) :=
  [(C,D,E),(C,E,D),(D,C,E),(D,E,C),(E,C,D),(E,D,C)]

def add (x y : V5) (k : Int) : V5 :=
  ⟨x.a+k*y.a,x.b+k*y.b,x.c+k*y.c,x.d+k*y.d,x.e+k*y.e⟩

/-- The row q m L − t P, with P equal to minus the sum of axes A and B. -/
def row (q : Nat) (L : V5) (m t : Int) : V5 :=
  add ⟨t,t,0,0,0⟩ L (q*m)

def segment (l h : Int) : List Int :=
  (List.range (h-l+1).toNat).map (fun i : Nat => l+(i:Int))

def gMin (q : Nat) : Int := if q=1 then 12 else if q=2 then 9 else 7
def hMin (q : Nat) : Int := if q=1 then 11 else if q=2 then 9 else 7
def tMin (q : Nat) : Int := if q=1 then 13 else if q=2 then 9 else 7
def lo (q : Nat) : Int := if q=1 then -9 else if q=2 then -13 else -8
def hi (q : Nat) : Int := if q=3 then 6 else 7
def low (q : Nat) : Int := if q=1 then -7 else if q=2 then -15 else -8
def high (q : Nat) : Int := if q=1 then 9 else 8

def pairRows (q : Nat) (x : V5) :=
  row q x 1 q :: (if q=2 then [row q x 2 (-9)] else
    if q=3 then [row q x 1 (-1),row q x 1 2] else [])

def xRows (q : Nat) (e S R : V5) (ε : Int) (x : V5) :=
  (if q=1 then [-1,0,1,2] else [-(q:Int),0]).map
    (fun k => row q (add x e (-ε)) 1 (k-ε*q)) ++
  (if q=1 then [row q (add x R ε) 1 1] else
    (segment (-(q:Int)) 0 ++ (if q=2 then [-4,2] else [])).map
      (fun k => row q (add x S (-ε)) 1 k))

def subRows (q : Nat) (e S R : V5) (ε : Int) : List V5 :=
  (segment (1-(q:Int)) (gMin q-1)).map (fun g => row q e 1 (q+ε*g)) ++
  (segment (-1) (hMin q-1)).map (fun h => row q R 2 (ε*(3+2*h))) ++
  (segment (1-(q:Int)) (tMin q-1)).map (fun k => row q (add S e (-1)) 1 (-(q:Int)+ε*k)) ++
  (segment (lo q) (hi q)).map (fun k => row q (add e R (-1)) 2 (2*(q:Int)-ε*(3+2*k))) ++
  (segment (low q) (high q)).map (fun k => row q (add S e (-2)) 1 (-2*(q:Int)+ε*k)) ++
  Raw.pair.flatMap (xRows q e S R ε)

end Raw
open Raw

/-- Unnormalised obstruction rows for the pair of positions 0 and 1.
The order follows the generating loops in puente/formas.py, including repetitions. -/
def rawRows (q : Nat) : List V5 :=
  Raw.axes.flatMap (fun x => [row q x 2 (-1),row q x 2 1]) ++
  Raw.pair.flatMap (pairRows q) ++
  Raw.triples.flatMap (fun t => [(-1:Int),1].flatMap (subRows q t.1 t.2.1 t.2.2))

end Graham.Pent
