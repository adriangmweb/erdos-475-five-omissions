import Std
/-! The wide checker stores one candidate per 40-bit digit. -/
namespace Graham.Fin5.Wide

def repeatOne (n : Nat) := (2^(40*n)-1)/(2^40-1)
def field (u v j : Nat) := (v >>> j) &&& (511*u)
def lt (u x y : Nat) := ((y+4095*u-x) >>> 12) &&& u
def ne (u x y : Nat) := (((y ^^^ x)+4095*u) >>> 12) &&& u
def eq (u x y : Nat) := u ^^^ ne u x y
def either (m a b : Nat) := b ^^^ ((a ^^^ b) &&& (m*(2^40-1)))

def part (u a b j : Nat) :=
  (a <<< j) &&& (((b >>> j) &&& u)*(2^40-1))

def product (u a b : Nat) :=
  part u a b 0 + part u a b 1 + part u a b 2 +
  part u a b 3 + part u a b 4 + part u a b 5 +
  part u a b 6 + part u a b 7 + part u a b 8

def rem (p u x : Nat) :=
  x - p * (((x * ((2^27+p-1)/p)) >>> 27) &&& (2047*u))

def mul (p u a b : Nat) := rem p u (product u a b)

def gate (p u x s g q minus : Nat) : Nat :=
  let n := ((p-3)/2)*u
  let a := eq u q u
  let b := eq u q (2*u)
  let c := eq u q (3*u)
  let zq := either minus g (g+2*q)
  let r := s+g
  let hg := lt u (n+9*a+13*b+8*c) (s+2*g) ||| lt u (s+2*g+7*a+7*b+6*c) n
  let sg := lt u (s+7*a+15*b+8*c) (2*g) ||| lt u (2*g+9*a+8*b+8*c) s
  let extra := (a &&& ne u x (g+u) &&& ne u x (g+2*u) &&& ne u x (r+u)) |||
    (b &&& ne u (x+3*u) n &&& ne u x (s+2*u) &&& ne u (x+4*u) s) |||
    (c &&& ne u x (2*u))
  let minima := lt u (11*a+8*b+6*c) g &&&
    lt u (r+10*a+8*b+6*c) n &&& lt u (g+12*a+8*b+6*c) s
  let disjoint := ne u x g &&& ne u (x+q) g &&& ne u (x+q) zq &&&
    ne u (x+2*q) zq &&& ne u x r &&& ne u (x+q) r
  extra &&& hg &&& sg &&& minima &&& disjoint &&& lt u (x+q) (n+u) &&&
    ne u x q &&& (lt u s x ||| lt u (x+q) s)

def combinations (p u m a b c d e : Nat) : Nat :=
  let A := mul p u a b
  let B := mul p u c d
  let M := rem p u (c+d)
  let Q := rem p u (M+e)
  let D := mul p u B e
  let E := rem p u (B+mul p u M e)
  let h := rem p u (m+A+E-mul p u Q Q)
  let i := rem p u (D+mul p u Q (rem p u (m+A-E)))
  let j := rem p u (m+mul p u A E-mul p u Q D)
  let k := mul p u A D
  h + (i <<< 9) + (j <<< 18) + (k <<< 27)

def scalarNormal (p u key : Nat) : Nat :=
  let a := field u key 0
  let b := field u key 9
  let c := field u key 18
  let d := field u key 27
  let z := eq u a 0
  let w := eq u b 0
  let r := either z b a
  ne u d 0 &&& ((eq u a b &&& ne u a 0) |||
    ((z ^^^ w) &&& eq u (mul p u r r) d) ||| (z &&& w &&& eq u c d))

def isPaired (u m a b c d e : Nat) :=
  eq u (a+b) m ||| eq u (a+c) m ||| eq u (a+d) m ||| eq u (a+e) m |||
  eq u (b+c) m ||| eq u (b+d) m ||| eq u (b+e) m |||
  eq u (c+d) m ||| eq u (c+e) m ||| eq u (d+e) m

def basic (u m x s g t : Nat) :=
  ne u x 0 &&& ne u s 0 &&& ne u g 0 &&& ne u t 0 &&&
  lt u x m &&& lt u s m &&& lt u g m &&& lt u t m

def accepted (p n data low high pending : Nat) : Bool :=
  let u := repeatOne n
  let x := field u data 0
  let s := field u data 9
  let g := field u data 18
  let t := field u data 27
  let q := (data >>> 36) &&& (3*u)
  let minus := (data >>> 38) &&& u
  let raw := eq u q 0
  let m := p*u
  if basic u m x s g t != u then false else
  if (gate p u x s g q minus ||| raw) != u then false else
  let X := mul p u t x
  let S := mul p u t s
  let G := mul p u t g
  let Q := mul p u t q
  let a := either raw x X
  let b := either raw s (rem p u (2*m-X-Q))
  let c := either raw g (either minus (m-S) S)
  let d := either raw t (either minus (rem p u (S+G)) (rem p u (2*m-S-G)))
  let e := either raw (rem p u (4*m-x-s-g-t))
    (either minus (rem p u (m+Q-G)) (rem p u (Q+G)))
  let ordered := lt u a b &&& lt u b c &&& lt u c d &&& lt u d e
  if raw &&& ordered != raw then false else
  if raw &&& (u ^^^ isPaired u m a b c d e) != pending then false else
  let key := combinations p u m a b c d e
  let prev := ((key <<< 40) &&& ((2^40-1)*u)) + low
  let strict := ((key+(2^37-1)*u-prev) >>> 37) &&& u
  scalarNormal p u key == u && strict == u && (key >>> (40*(n-1))) == high

end Graham.Fin5.Wide
