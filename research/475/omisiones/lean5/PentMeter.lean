import PentTuple

namespace Graham.Pent
namespace Meter

/-- Each of the ten choices of an unordered pair, by an involution. -/
@[inline] def pair (k : Nat) (z : V5) : V5 :=
  match k with
  | 0 => z
  | 1 => ⟨z.a,z.c,z.b,z.d,z.e⟩
  | 2 => ⟨z.a,z.d,z.c,z.b,z.e⟩
  | 3 => ⟨z.a,z.e,z.c,z.d,z.b⟩
  | 4 => ⟨z.c,z.b,z.a,z.d,z.e⟩
  | 5 => ⟨z.d,z.b,z.c,z.a,z.e⟩
  | 6 => ⟨z.e,z.b,z.c,z.d,z.a⟩
  | 7 => ⟨z.c,z.d,z.a,z.b,z.e⟩
  | 8 => ⟨z.c,z.e,z.a,z.d,z.b⟩
  | _ => ⟨z.d,z.e,z.c,z.a,z.b⟩

@[inline] def perm3 (k : Nat) (z : V5) : V5 :=
  match k with
  | 0 => z
  | 1 => ⟨z.a,z.b,z.c,z.e,z.d⟩
  | 2 => ⟨z.a,z.b,z.d,z.c,z.e⟩
  | 3 => ⟨z.a,z.b,z.e,z.d,z.c⟩
  | 4 => ⟨z.a,z.b,z.d,z.e,z.c⟩
  | _ => ⟨z.a,z.b,z.e,z.c,z.d⟩

def rp3 (k : Nat) (z : V5) : V5 :=
  perm3 (if k < 4 then k else if k = 4 then 5 else 4) z

@[inline] def valid (a b c d e : Nat) : Bool :=
  a != 0 && b != 0 && c != 0 && d != 0 && e != 0 &&
  a != b && a != c && a != d && a != e && b != c && b != d && b != e &&
  c != d && c != e && d != e

@[inline] def regular (z : V5) :=
  valid z.a.natAbs z.b.natAbs z.c.natAbs z.d.natAbs z.e.natAbs

@[inline] def center (p : Nat) (x : Int) : Int :=
  let w := x % (p:Int)
  if (p:Int) < 2*w then w-p else w

@[inline] def mulCenter (p : Nat) (k : Int) (z : V5) : V5 :=
  ⟨center p (k*z.a),center p (k*z.b),center p (k*z.c),
    center p (k*z.d),center p (k*z.e)⟩

@[inline] def inBounds (q n x s g : Nat) : Bool :=
  let r := s+g
  let h := n-r
  (x != q && x != g && x+q != g && (s < x || x+q < s) &&
   match q with
   | 1 => 12 ≤ g && 11 ≤ h && g+13 ≤ s && (h+9 < g || g+7 < h) &&
       (s+7 < 2*g || 2*g+9 < s) && x != g+1 && x != g+2 && x != r+1
   | 2 => 9 ≤ g && 9 ≤ h && g+9 ≤ s && (h+13 < g || g+7 < h) &&
       (s+15 < 2*g || 2*g+8 < s) && x != n-3 && x != s+2 && x != s-4
   | 3 => 7 ≤ g && 7 ≤ h && g+7 ≤ s && (h+8 < g || g+6 < h) &&
       (s+8 < 2*g || 2*g+8 < s) && x != 2
   | _ => false)

/-- The three coordinates after the chosen pair are in ascending order. -/
@[inline] def asc (p q : Nat) (a b c d e : Int) : Bool :=
  let n := (p-3)/2
  let x := max a b
  let s := if d > 0 then e else -c
  let g := if d > 0 then d-(q:Int) else (q:Int)-d
  let r := if d > 0 then -c else e
  decide (x > 0) && decide (s > 0) && decide (g > 0) && (r == s+g) &&
    decide (x.toNat+q ≤ n) && decide (r.toNat ≤ n) &&
    inBounds q n x.toNat s.toNat g.toNat

@[inline] def trial (p q : Nat) (y : V5) : Bool :=
  let l := min y.c y.d
  let h := max y.c y.d
  y.a+y.b == -(q:Int) &&
  asc p q y.a y.b (min l y.e) (min h (max l y.e)) (max h y.e)

def invLoop : Nat → Nat → Nat → Int → Int → Int
  | 0,_,_,_,_ => 0
  | n+1,a,b,x,y =>
    if b = 0 then x else invLoop n b (a%b) y (x - (a/b:Int)*y)

@[inline] def inverse (p : Nat) (a : Int) : Int :=
  invLoop 32 p (a % (p:Int)).toNat 0 1

@[inline] def probes (p : Nat) (w : V5) : Bool :=
  let k := inverse p (-w.a-w.b)
  let y := mulCenter p k w
  trial p 1 y || trial p 2 (mulCenter p 2 y) || trial p 3 (mulCenter p 3 y)

def pairs : List Nat := [0,1,2,3,4,5,6,7,8,9]

def threshold (v : V5) :=
  4*(v.a.natAbs+v.b.natAbs+v.c.natAbs+v.d.natAbs+v.e.natAbs)+7

def lowMass (p : Nat) (z : V5) : Bool :=
  (List.range' 1 (p-1)).any fun t =>
    let w := mulCenter p t z
    threshold w ≤ p && w.toList.sum == 0

abbrev Exceptions := List (Nat × V5)

def exceptional (es : Exceptions) (p : Nat) (z : V5) : Bool :=
  z.toList.any fun a =>
    let k := inverse p a
    let current := z.toList.map (fun x => (k*x) % (p:Int))
    es.any fun (p',w) => p == p' && decide (current.Perm w.toList)

@[inline] def passes (es : Exceptions) (p : Nat) (v : V5) : Bool :=
  let z := mulCenter p 1 v
  pairs.any (fun j => probes p (pair j z)) || !regular z || lowMass p z || exceptional es p z

end Meter
end Graham.Pent
