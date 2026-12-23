import Fin5Score

namespace Graham.Fin5.Wide

def previous (n key low : Nat) : Nat :=
  ((key <<< 40) &&& ((2^40-1)*repeatOne n)) + low

def strict (n key low : Nat) : Nat :=
  ((key+(2^37-1)*repeatOne n-previous n key low) >>> 37) &&& repeatOne n

def before (low : Nat) (f : Nat → Nat) (i : Nat) : Nat :=
  if i=0 then low else f (i-1)

variable {n key low high : Nat} {f : Nat → Nat}

theorem truncated (n key : Nat) (r : Rep n key keyMax f) :
    Rep n ((key <<< 40) &&& ((2^40-1)*repeatOne n)) keyMax (before 0 f) := by
  have K := constant n (2^40-1)
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩
  · rw [dig_and,K.read i hi,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (dig_small _ _)]
    cases i with
    | zero =>
      rw [dig_base,Nat.shiftLeft_eq,Nat.mul_mod_left]
      rfl
    | succ i =>
      rw [dig_step,Nat.shiftLeft_eq,Nat.mul_div_left _ (show 0<B by decide),r.read i (by omega)]
      simp [before]
  · rw [dig_and,K.high i hi,Nat.and_zero]
  · unfold before;split
    · decide
    · exact r.small _ (by omega)

theorem prevRep (r : Rep n key keyMax f) (hn : 0 < n) (hl : low ≤ keyMax) :
    Rep n (previous n key low) keyMax (before low f) := by
  have T := truncated n key r
  have L : Rep n low keyMax (fun i => if i=0 then low else 0) := by
    have e : low < B := Nat.lt_of_le_of_lt hl (by decide)
    have z (i : Nat) : digit (i+1) low = 0 := by
      rw [dig_step,Nat.div_eq_of_lt e,dig_zero]
    refine ⟨fun i _ => ?_,fun i hi => ?_,fun i _ => ?_⟩
    · cases i <;> simp [dig_base,Nat.mod_eq_of_lt e,z]
    · cases i with
      | zero => omega
      | succ i => exact z i
    · split <;> omega
  have P := (T.add L).congr (g:=before low f) fun i _ => by
    unfold before;split <;> simp
  exact P.bound fun i hi => by
    unfold before;split
    · exact hl
    · exact r.small _ (by omega)

theorem strictFlag (r : Rep n key keyMax f) (hn : 0 < n) (hl : low ≤ keyMax) :
    Flag n (strict n key low) (fun i => before low f i < f i) := by
  have P := prevRep r hn hl
  have T := r.add (constant n (2^37-1))
  have D := T.sub P fun i hi =>
    Nat.le_trans (P.small _ hi) (Nat.le_trans (show keyMax ≤ 2^37-1 by decide)
      (Nat.le_add_left _ _))
  apply (D.test 37).congr
  intro i hi
  have := P.small i hi
  unfold keyMax at *
  omega

theorem lastEq (r : Rep n key keyMax f) (hn : 0 < n) (hh : high ≤ keyMax)
    (e : key >>> (40*(n-1)) = high) : f (n-1) = high := by
  rw [←r.read _ (by omega),dig_shift,e]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hh (by decide))

end Graham.Fin5.Wide
