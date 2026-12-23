import PentMeter

namespace Graham.Pent
namespace Meter

/-- Coordinates relative to the constant row, using z₅ = −z₁−z₂−z₃−z₄. -/
@[inline] def red (x : V5) : V5 :=
  ⟨x.a-x.e,x.b-x.e,x.c-x.e,x.d-x.e,0⟩

/-- The upper triangle of a skew four-by-four matrix. -/
structure Blade where
  ab : Int
  ac : Int
  ad : Int
  bc : Int
  bd : Int
  cd : Int
deriving Repr, Inhabited

def blade (x y : V5) : Blade :=
  let u := red x
  let v := red y
  ⟨u.c*v.d-u.d*v.c, u.d*v.b-u.b*v.d, u.b*v.c-u.c*v.b,
   u.a*v.d-u.d*v.a, u.c*v.a-u.a*v.c, u.a*v.b-u.b*v.a⟩

@[inline] def contract (w : Blade) (x : V5) : V5 :=
  let u := red x
  let a := w.ab*u.b+w.ac*u.c+w.ad*u.d
  let b := w.bc*u.c+w.bd*u.d-w.ab*u.a
  let c := w.cd*u.d-w.ac*u.a-w.bc*u.b
  let d := -w.ad*u.a-w.bd*u.b-w.cd*u.c
  ⟨a,b,c,d,-(a+b+c+d)⟩

@[inline] def van (v : V5) : Bool :=
  v.a == 0 && v.b == 0 && v.c == 0 && v.d == 0 && v.e == 0

def content (v : V5) : Nat :=
  Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd v.a.natAbs v.b.natAbs) v.c.natAbs)
    v.d.natAbs) v.e.natAbs

def primitive (v : V5) (g : Nat) : V5 :=
  ⟨v.a/g, v.b/g, v.c/g, v.d/g, v.e/g⟩

def expand (t : Int) (v w : V5) : V5 :=
  ⟨t*v.a+w.a,t*v.b+w.b,t*v.c+w.c,t*v.d+w.d,t*v.e+w.e⟩

def axes : List V5 :=
  [⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,0,0,1,0⟩,⟨0,0,0,0,1⟩]

def forbidden := axes ++ pairs.flatMap fun j =>
  [pair j ⟨1,1,0,0,0⟩,pair j ⟨1,-1,0,0,0⟩]

/-- A row of the first pair and the type and scale families in which it occurs. -/
structure Rule where
  i : Nat
  flags : Nat
  row : V5
deriving Repr, Inhabited

def enabled (r : Rule) (q : Nat) : Bool := r.flags.testBit (q-1)

def condition (i : Nat) : V5 :=
  match i with
  | 0 => ⟨1,1,4,0,0⟩
  | 1 => ⟨1,1,3,-3,0⟩
  | _ => ⟨-6,-6,1,0,0⟩

def options (i : Nat) : List Nat :=
  match i with
  | 0 => [1,3]
  | 1 => [1,2]
  | _ => [2,3]

def turn (j k : Nat) (f : V5) : V5 := pair j (rp3 k f)

end Meter
end Graham.Pent
