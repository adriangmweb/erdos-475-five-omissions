import Fin5Count

/-! The four packed fields are elementary symmetric coefficients. Their
degrees distinguish scaled images even when some coefficients vanish. -/
namespace Graham.Fin5.Wide

variable {p : Nat}

def Five.vec (v : Five) (p : Nat) : List (ZMod p) := [v.a,v.b,v.c,v.d,v.e]

def elem : List (ZMod p) → Nat → ZMod p
  | _,0 => 1
  | [],_+1 => 0
  | x::xs,k+1 => x*elem xs k + elem xs (k+1)

theorem elem_perm {x y : List (ZMod p)} (h : x.Perm y) (k : Nat) :
    elem x k = elem y k := by
  induction h generalizing k with
  | nil => rfl
  | cons a _ ih =>
    cases k with
    | zero => rfl
    | succ k => rw [elem,elem,ih,ih]
  | swap a b l =>
    cases k with
    | zero => rfl
    | succ k =>
      cases k <;> simp only [elem] <;> grind
  | trans _ _ l r => exact (l k).trans (r k)

theorem elem_scale (x : List (ZMod p)) (a : ZMod p) (k : Nat) :
    elem (x.map (a*·)) k = a^k * elem x k := by
  induction x generalizing k with
  | nil => cases k <;> simp [elem]
  | cons b x ih =>
    cases k with
    | zero => simp [elem]
    | succ k =>
      rw [List.map_cons,elem,elem,ih,ih,pow_succ]
      grind

theorem cast_mod (a p : Nat) [NeZero p] : ((a%p:Nat) : ZMod p) = (a : ZMod p) := by
  have E := ZMod.natCast_zmod_val (a:ZMod p)
  rwa [ZMod.val_natCast] at E

theorem cast_diff (a b p : Nat) [NeZero p] :
    ((p+a-b%p:Nat) : ZMod p) = (a : ZMod p) - b := by
  have h := Nat.mod_lt b (NeZero.pos p)
  rw [Nat.cast_sub (by omega),cast_mod,Nat.cast_add,ZMod.natCast_self,zero_add]

private theorem elementary5 (a b c d e : ZMod p) (h : [a,b,c,d,e].sum = 0) :
    let A := a*b
    let L := c*d
    let M := c+d
    let Q := M+e
    let D := L*e
    let E := L+M*e
    A+E-Q*Q = elem [a,b,c,d,e] 2 ∧ D+Q*(A-E) = elem [a,b,c,d,e] 3 ∧
    A*E-Q*D = elem [a,b,c,d,e] 4 ∧ A*D = elem [a,b,c,d,e] 5 := by
  simp [elem] at h ⊢
  grind

theorem score_eq [NeZero p] (v : Five) (h : (v.vec p).sum = 0) :
    ((score p v).h : ZMod p) = elem (v.vec p) 2 ∧
    ((score p v).i : ZMod p) = elem (v.vec p) 3 ∧
    ((score p v).j : ZMod p) = elem (v.vec p) 4 ∧
    ((score p v).k : ZMod p) = elem (v.vec p) 5 := by
  have E := elementary5 (v.a:ZMod p) v.b v.c v.d v.e h
  simp only [score,Nat.add_assoc p,cast_mod,cast_diff,Nat.cast_add,Nat.cast_mul]
  exact E

structure Aligned (p : Nat) (a b : ZMod p) (u v : Coeff) : Prop where
  h : a^2 * u.h = b^2 * v.h
  i : a^3 * u.i = b^3 * v.i
  j : a^4 * u.j = b^4 * v.j
  k : a^5 * u.k = b^5 * v.k

theorem aligned [NeZero p] {u v : Five} {a b : ZMod p} (su : (u.vec p).sum = 0)
    (sv : (v.vec p).sum = 0) (e : ((u.vec p).map (a*·)).Perm ((v.vec p).map (b*·))) :
    Aligned p a b (score p u) (score p v) := by
  have D (k : Nat) := elem_perm e k
  simp only [elem_scale] at D
  obtain ⟨h,i,j,k⟩ := score_eq u su
  obtain ⟨h',i',j',k'⟩ := score_eq v sv
  constructor
  · rw [h,h']; exact D _
  · rw [i,i']; exact D _
  · rw [j,j']; exact D _
  · rw [k,k']; exact D _

#print axioms aligned
end Graham.Fin5.Wide
