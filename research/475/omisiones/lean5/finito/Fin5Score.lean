import Fin5WideMath

namespace Graham.Fin5.Wide

structure Five where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat

def Five.paired (v : Five) (p : Nat) : Prop :=
  v.a+v.b=p ∨ v.a+v.c=p ∨ v.a+v.d=p ∨ v.a+v.e=p ∨
  v.b+v.c=p ∨ v.b+v.d=p ∨ v.b+v.e=p ∨
  v.c+v.d=p ∨ v.c+v.e=p ∨ v.d+v.e=p

def Five.incr (v : Five) : Prop :=
  v.a < v.b ∧ v.b < v.c ∧ v.c < v.d ∧ v.d < v.e

structure Coeff where
  h : Nat
  i : Nat
  j : Nat
  k : Nat

def Coeff.valid (r : Coeff) (p : Nat) : Prop := r.h < p ∧ r.i < p ∧ r.j < p ∧ r.k < p

def Coeff.packed (r : Coeff) : Nat := r.h+r.i*512+r.j*262144+r.k*134217728

def Coeff.normal (r : Coeff) (p : Nat) : Prop :=
  r.k ≠ 0 ∧ ((r.h=r.i ∧ r.h ≠ 0) ∨ (r.h=0 ∧ r.i ≠ 0 ∧ (r.i*r.i)%p=r.k) ∨
    (r.h ≠ 0 ∧ r.i=0 ∧ (r.h*r.h)%p=r.k) ∨ (r.h=0 ∧ r.i=0 ∧ r.j=r.k))

def score (p : Nat) (v : Five) : Coeff :=
  let A := (v.a*v.b)%p
  let L := (v.c*v.d)%p
  let M := (v.c+v.d)%p
  let Q := (M+v.e)%p
  let D := (L*v.e)%p
  let E := (L+(M*v.e)%p)%p
  ⟨(p+A+E-(Q*Q)%p)%p,(D+(Q*((p+A-E)%p))%p)%p,
    (p+(A*E)%p-(Q*D)%p)%p,(A*D)%p⟩

theorem score_valid {p : Nat} (hp : 0 < p) (v : Five) : (score p v).valid p :=
  ⟨Nat.mod_lt _ hp,Nat.mod_lt _ hp,Nat.mod_lt _ hp,Nat.mod_lt _ hp⟩

variable {p n key : Nat} {L : Five} {v : Nat → Five} {F : Nat → Coeff}

structure VRep (n : Nat) (L : Five) (v : Nat → Five) : Prop where
  a : Rep n L.a 511 (fun i => (v i).a)
  b : Rep n L.b 511 (fun i => (v i).b)
  c : Rep n L.c 511 (fun i => (v i).c)
  d : Rep n L.d 511 (fun i => (v i).d)
  e : Rep n L.e 511 (fun i => (v i).e)

def ordered (n : Nat) (L : Five) : Nat :=
  let u := repeatOne n
  lt u L.a L.b &&& lt u L.b L.c &&& lt u L.c L.d &&& lt u L.d L.e

theorem VRep.orderedFlag (r : VRep n L v) :
    Flag n (ordered n L) (fun i => (v i).incr) :=
  ((((r.a.lt r.b).and (r.b.lt r.c)).and (r.c.lt r.d)).and (r.d.lt r.e)).congr
    fun _ _ => by simp only [Five.incr,and_assoc]

theorem VRep.pairedFlag (r : VRep n L v) (h : Size p) :
    Flag n (isPaired (repeatOne n) (p * repeatOne n) L.a L.b L.c L.d L.e)
      (fun i => (v i).paired p) := by
  have m := h.m n
  have A := ((((r.a.add r.b).eq m).or ((r.a.add r.c).eq m)).or
    ((r.a.add r.d).eq m)).or ((r.a.add r.e).eq m)
  have D := ((A.or ((r.b.add r.c).eq m)).or ((r.b.add r.d).eq m)).or ((r.b.add r.e).eq m)
  exact (((D.or ((r.c.add r.d).eq m)).or ((r.c.add r.e).eq m)).or
    ((r.d.add r.e).eq m)).congr fun _ _ => by simp only [Five.paired,or_assoc]

def keyOf (p n : Nat) (L : Five) : Nat :=
  combinations p (repeatOne n) (p*repeatOne n) L.a L.b L.c L.d L.e

abbrev keyMax : Nat := 68719476735

set_option maxHeartbeats 600000 in
theorem VRep.keyRep (r : VRep n L v) (h : Size p) :
    Rep n (keyOf p n L) keyMax (fun i => (score p (v i)).packed) := by
  have m := h.m n
  have A := r.a.mul r.b h
  have T := r.c.mul r.d h
  have M := (r.c.add r.d).rem h
  have Q := (M.add r.e).rem h
  have D := T.mul r.e h
  have E := (T.add (M.mul r.e h)).rem h
  have H := ((((m.add A).add E).sub (Q.mul Q h) (fun _ _ =>
    Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ h.pos))
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))).rem h)
  have I := (D.add (Q.mul (((m.add A).sub E (fun _ _ =>
    Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ h.pos)) (Nat.le_add_right _ _))).rem h) h)).rem h
  have J := (((m.add (A.mul E h)).sub (Q.mul D h) (fun _ _ =>
    Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ h.pos)) (Nat.le_add_right _ _))).rem h)
  have K := A.mul D h
  exact ((H.add (I.shl 9)).add (J.shl 18)).add (K.shl 27)

theorem unpack (r : Coeff) (h : Size p) (e : r.valid p) :
    ((r.packed >>> 0)%512 = r.h) ∧ ((r.packed >>> 9)%512 = r.i) ∧
    ((r.packed >>> 18)%512 = r.j) ∧ ((r.packed >>> 27)%512 = r.k) := by
  have := h.hi
  unfold Coeff.valid at e
  simp only [Coeff.packed,Nat.shiftRight_eq_div_pow]
  omega

private theorem normaux (a b c d p : Nat) :
    (d ≠ 0 ∧ ((a=b ∧ a ≠ 0) ∨
     (((a=0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b=0)) ∧
       ((if a=0 then b else a)*(if a=0 then b else a))%p=d) ∨ (a=0 ∧ b=0 ∧ c=d))) ↔
    (Coeff.mk a b c d).normal p := by
  by_cases e : a=0 <;> simp [e,Coeff.normal]

theorem normalFlag (h : Size p) (k : Rep n key keyMax (fun i => (F i).packed))
    (valid : ∀ i, i<n → (F i).valid p) :
    Flag n (scalarNormal p (repeatOne n) key) (fun i => (F i).normal p) := by
  have R := fun i hi => unpack (F i) h (valid i hi)
  have A := (fieldRep n key 0).congr (g:=fun i => (F i).h) fun i hi => by
    rw [k.read i hi]; exact (R i hi).1
  have B' := (fieldRep n key 9).congr (g:=fun i => (F i).i) fun i hi => by
    rw [k.read i hi]; exact (R i hi).2.1
  have C := (fieldRep n key 18).congr (g:=fun i => (F i).j) fun i hi => by
    rw [k.read i hi]; exact (R i hi).2.2.1
  have D := (fieldRep n key 27).congr (g:=fun i => (F i).k) fun i hi => by
    rw [k.read i hi]; exact (R i hi).2.2.2
  have O := zeros n
  have z := A.eq O
  have w := B'.eq O
  have r := z.either B' A
  have alt := ((A.eq B').and (A.ne O)).or ((z.xor w).and ((r.mul r h).eq D))
  apply ((D.ne O).and (alt.or ((z.and w).and (C.eq D)))).congr
  intro i _
  have E := normaux (F i).h (F i).i (F i).j (F i).k p
  by_cases z : (F i).h=0 <;> simpa only [Coeff.normal,Ne,z,↓reduceIte,and_assoc,or_assoc] using E

end Graham.Fin5.Wide
