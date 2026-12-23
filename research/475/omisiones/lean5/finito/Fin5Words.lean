import Fin5Strict
import Fin5GateSound

namespace Graham.Fin5.Wide

structure Code where
  x : Nat
  s : Nat
  g : Nat
  t : Nat
  q : Nat
  minus : Nat

def Code.neg (c : Code) := decide (c.minus = 1)

def Code.basic (c : Code) (p : Nat) : Prop :=
  c.x ≠ 0 ∧ c.s ≠ 0 ∧ c.g ≠ 0 ∧ c.t ≠ 0 ∧
  c.x < p ∧ c.s < p ∧ c.g < p ∧ c.t < p

def Code.raw (c : Code) (p : Nat) : Five :=
  ⟨c.x,c.s,c.g,c.t,(4*p-c.x-c.s-c.g-c.t)%p⟩

def Code.scaled (c : Code) (p : Nat) : Five :=
  let X := (c.t*c.x)%p
  let S := (c.t*c.s)%p
  let G := (c.t*c.g)%p
  let Q := (c.t*c.q)%p
  ⟨X,(2*p-X-Q)%p,if c.neg then p-S else S,
   if c.neg then (S+G)%p else (2*p-S-G)%p,
   if c.neg then (p+Q-G)%p else (Q+G)%p⟩

def Code.point (c : Code) (p : Nat) : Five :=
  if c.q = 0 then c.raw p else c.scaled p

def decode (d : Nat) : Code :=
  ⟨(d >>> 0)%512,(d >>> 9)%512,(d >>> 18)%512,(d >>> 27)%512,
   (d >>> 36)%4,(d >>> 38)%2⟩

def lane (data i : Nat) : Code := decode (digit i data)

def row (p data i : Nat) : Five := (lane data i).point p

def rowKey (p data i : Nat) : Nat := (score p (row p data i)).packed

def columns (n data : Nat) : Code :=
  let u := repeatOne n
  ⟨field u data 0,field u data 9,field u data 18,field u data 27,
    (data >>> 36) &&& (3*u),(data >>> 38) &&& u⟩

def rawMask (n : Nat) (C : Code) := eq (repeatOne n) C.q 0

def values (p n : Nat) (C : Code) : Five :=
  let u := repeatOne n
  let m := p*u
  let raw := rawMask n C
  let X := mul p u C.t C.x
  let S := mul p u C.t C.s
  let G := mul p u C.t C.g
  let Q := mul p u C.t C.q
  ⟨either raw C.x X, either raw C.s (rem p u (2*m-X-Q)),
   either raw C.g (either C.minus (m-S) S),
   either raw C.t (either C.minus (rem p u (S+G)) (rem p u (2*m-S-G))),
   either raw (rem p u (4*m-C.x-C.s-C.g-C.t))
    (either C.minus (rem p u (m+Q-G)) (rem p u (Q+G)))⟩

structure CRep (n : Nat) (C : Code) (f : Nat → Code) : Prop where
  x : Rep n C.x 511 (fun i => (f i).x)
  s : Rep n C.s 511 (fun i => (f i).s)
  g : Rep n C.g 511 (fun i => (f i).g)
  t : Rep n C.t 511 (fun i => (f i).t)
  q : Rep n C.q 3 (fun i => (f i).q)
  neg : Flag n C.minus (fun i => (f i).neg)

variable {n p data : Nat} {C : Code} {f : Nat → Code}

theorem cRep (n data : Nat) : CRep n (columns n data) (lane data) :=
  ⟨fieldRep n data 0,fieldRep n data 9,fieldRep n data 18,fieldRep n data 27,
    slice n data 36 2,(bitSlice n data 38).flag.congr fun i _ =>
      ⟨fun h => decide_eq_true h,fun h => of_decide_eq_true h⟩⟩

theorem CRep.rawFlag (r : CRep n C f) : Flag n (rawMask n C) (fun i => (f i).q=0) :=
  r.q.eq (zeros n)

theorem CRep.basicFlag (r : CRep n C f) (h : Size p) :
    Flag n (basic (repeatOne n) (p*repeatOne n) C.x C.s C.g C.t)
      (fun i => (f i).basic p) := by
  have m := h.m n
  have z := zeros n
  have A := (((r.x.ne z).and (r.s.ne z)).and (r.g.ne z)).and (r.t.ne z)
  exact ((((A.and (r.x.lt m)).and (r.s.lt m)).and (r.g.lt m)).and (r.t.lt m)).congr
    fun _ _ => by simp only [Code.basic,and_assoc]

theorem CRep.passFlag (r : CRep n C f) (h : Size p) :
    Flag n (gate p (repeatOne n) C.x C.s C.g C.q C.minus ||| rawMask n C)
      (fun i => Pass p (f i).q (f i).x (f i).s (f i).g (f i).neg ∨ (f i).q=0) :=
  (gateFlag h r.x r.s r.g r.q r.neg).or r.rawFlag

set_option maxHeartbeats 1000000 in
theorem CRep.valueRep (r : CRep n C f) (h : Size p) (e : ∀ i, i<n → (f i).basic p) :
    VRep n (values p n C) (fun i => (f i).point p) := by
  have m := h.m n
  have raw := r.rawFlag
  have X := r.t.mul r.x h
  have S := r.t.mul r.s h
  have G := r.t.mul r.g h
  have Q := r.t.mul (r.q.widen (c:=511)) h
  have bound (a : Nat) := Nat.mod_lt a h.pos
  have B := (((m.left 2).sub X (fun i hi =>
    Nat.le_trans (Nat.le_of_lt (bound _)) (by omega))).sub Q (fun i hi => by
      have := bound ((f i).t*(f i).x)
      have := bound ((f i).t*(f i).q)
      omega)).rem h
  have C' := r.neg.either (m.sub S (fun _ _ => Nat.le_of_lt (bound _))) S
  have D := r.neg.either ((S.add G).rem h) ((((m.left 2).sub S
    (fun _ _ => Nat.le_trans (Nat.le_of_lt (bound _)) (by omega))).sub G (fun i hi => by
      have := bound ((f i).t*(f i).s)
      have := bound ((f i).t*(f i).g)
      omega)).rem h)
  have E := r.neg.either (((m.add Q).sub G (fun _ _ =>
    Nat.le_trans (Nat.le_of_lt (bound _)) (Nat.le_add_right _ _))).rem h) ((Q.add G).rem h)
  have L := (((((m.left 4).sub r.x (fun i hi => by have H := e _ hi;unfold Code.basic at H;omega)).sub
    r.s (fun i hi => by have H := e _ hi;unfold Code.basic at H;omega)).sub
    r.g (fun i hi => by have H := e _ hi;unfold Code.basic at H;omega)).sub
    r.t (fun i hi => by have H := e _ hi;unfold Code.basic at H;omega)).rem h
  refine ⟨(raw.either r.x X).congr ?_,(raw.either r.s B).congr ?_,
    (raw.either r.g C').congr ?_,(raw.either r.t D).congr ?_,(raw.either L E).congr ?_⟩
  all_goals
    intro i hi
    by_cases q : (f i).q = 0 <;> by_cases neg : (f i).neg = true <;>
      simp only [Code.point,Code.scaled,Code.raw,q,neg,↓reduceIte]

end Graham.Fin5.Wide
