import Fin5Wide

/-! Elementary digit arithmetic for bounded nonnegative 40-bit fields. -/
namespace Graham.Fin5.Wide

abbrev B : Nat := 1099511627776

def digit (i x : Nat) := x/B^i%B
variable {x y i j n b c : Nat}

theorem dig_base (x : Nat) : digit 0 x = x%B := by simp [digit]

theorem dig_step (x i : Nat) : digit (i+1) x = digit i (x/B) := by
  rw [digit,digit,Nat.pow_succ,Nat.div_div_eq_div_mul,Nat.mul_comm B]

theorem dig_zero (i : Nat) : digit i 0 = 0 := by simp [digit]

theorem dig_small (i x : Nat) : digit i x < B := Nat.mod_lt _ (by decide)

theorem dig_le (h : ∀ i, digit i x ≤ digit i y) : x ≤ y := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    by_cases zero : x = 0
    · omega
    have d := ih (x/B) (Nat.div_lt_self (by omega) (by decide)) (y:=y/B) (by
      intro i
      rw [←dig_step,←dig_step]
      exact h _)
    have m := h 0
    rw [dig_base,dig_base] at m
    unfold B at d m
    omega

theorem dig_add (h : ∀ i, digit i x + digit i y < B) (i : Nat) :
    digit i (x+y) = digit i x + digit i y := by
  induction i generalizing x y with
  | zero =>
    have e := h 0
    rw [dig_base,dig_base] at e
    rw [dig_base,dig_base,dig_base,Nat.add_mod,Nat.mod_eq_of_lt e]
  | succ i ih =>
    have e := h 0
    rw [dig_base,dig_base] at e
    have step : (x+y)/B = x/B+y/B := by unfold B at *; omega
    rw [dig_step,dig_step,dig_step,step]
    exact ih (fun j => by rw [←dig_step,←dig_step]; exact h _)

theorem dig_sub (h : ∀ i, digit i y ≤ digit i x) (i : Nat) :
    digit i (x-y) = digit i x - digit i y := by
  induction i generalizing x y with
  | zero =>
    have e := h 0
    have le := dig_le h
    rw [dig_base,dig_base] at e
    rw [dig_base,dig_base,dig_base]
    unfold B at *
    omega
  | succ i ih =>
    have e := h 0
    rw [dig_base,dig_base] at e
    have step : (x-y)/B = x/B-y/B := by unfold B at *; omega
    rw [dig_step,dig_step,dig_step,step]
    exact ih (fun j => by rw [←dig_step,←dig_step]; exact h _)

theorem dig_mul (h : ∀ i, digit i x * b < B) (i : Nat) :
    digit i (x*b) = digit i x * b := by
  induction i generalizing x with
  | zero =>
    have e := h 0
    rw [dig_base] at e
    rw [dig_base,dig_base]
    have hm : x*b = B*(x/B*b)+(x%B)*b := by
      rw [←Nat.mul_assoc,←Nat.add_mul,Nat.div_add_mod]
    rw [hm,Nat.mul_add_mod,Nat.mod_eq_of_lt e]
  | succ i ih =>
    have e := h 0
    rw [dig_base] at e
    have step : (x*b)/B = x/B*b := by
      have hm : x*b = B*(x/B*b)+(x%B)*b := by
        rw [←Nat.mul_assoc,←Nat.add_mul,Nat.div_add_mod]
      rw [hm,Nat.mul_add_div (by decide),Nat.div_eq_of_lt e,Nat.add_zero]
    rw [dig_step,dig_step,step]
    exact ih (fun j => by rw [←dig_step]; exact h _)

theorem dig_shift (i x : Nat) : digit i x = (x >>> (40*i)) % (2^40) := by
  rw [Nat.shiftRight_eq_div_pow,Nat.pow_mul]
  rfl

theorem dig_bit (i x j : Nat) :
    (digit i x).testBit j = (decide (j < 40) && x.testBit (40*i+j)) := by
  rw [dig_shift,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

theorem dig_and (i x y : Nat) :
    digit i (x &&& y) = digit i x &&& digit i y := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [dig_bit,Nat.testBit_and,Nat.testBit_and,dig_bit,dig_bit]
  cases decide (j<40) <;> simp

theorem dig_or (i x y : Nat) :
    digit i (x ||| y) = digit i x ||| digit i y := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [dig_bit,Nat.testBit_or,Nat.testBit_or,dig_bit,dig_bit]
  cases decide (j<40) <;> simp

theorem dig_xor (i x y : Nat) :
    digit i (x ^^^ y) = digit i x ^^^ digit i y := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [dig_bit,Nat.testBit_xor,Nat.testBit_xor,dig_bit,dig_bit]
  cases decide (j<40) <;> simp

theorem dig_slice {w : Nat} (fit : j+w ≤ 40) (small : digit i y < 2^w) :
    digit i ((x >>> j) &&& y) = ((digit i x >>> j) &&& digit i y) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [dig_and,Nat.testBit_and,Nat.testBit_and]
  by_cases low : k < w
  · rw [dig_bit,Nat.testBit_shiftRight,Nat.testBit_shiftRight,dig_bit,dig_bit,
      decide_eq_true (show k<40 by omega),decide_eq_true (show j+k<40 by omega)]
    rw [show j+(40*i+k) = 40*i+(j+k) by omega]
  · have z := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt low)))
    rw [z]
    simp

theorem rep_eq (n : Nat) : (B-1)*repeatOne n = B^n-1 := by
  have eq : ∃ t, B^n-1 = (B-1)*t := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨t,ht⟩ := ih
      have pos := Nat.pow_pos (n:=n) (show 0<B by decide)
      refine ⟨1+B*t,?_⟩
      rw [Nat.pow_succ]
      unfold B at *
      omega
  obtain ⟨t,ht⟩ := eq
  unfold repeatOne
  rw [Nat.pow_mul]
  change (B-1)*((B^n-1)/(B-1))=B^n-1
  rw [Nat.div_eq_of_eq_mul_right (by decide) ht]
  exact ht.symm

theorem rep_step (n : Nat) : repeatOne (n+1) = 1+B*repeatOne n := by
  have h := rep_eq n
  have e := rep_eq (n+1)
  have pos := Nat.pow_pos (n:=n) (show 0<B by decide)
  rw [Nat.pow_succ] at e
  unfold B at *
  omega

theorem rep_digit (n i : Nat) : digit i (repeatOne n) = if i < n then 1 else 0 := by
  induction n generalizing i with
  | zero =>
    have : repeatOne 0 = 0 := rfl
    simp [this,dig_zero]
  | succ n ih =>
    rw [rep_step,Nat.add_comm]
    cases i with
    | zero =>
      rw [dig_base,Nat.mul_add_mod,Nat.mod_eq_of_lt (by decide)]
      simp
    | succ i =>
      rw [dig_step,Nat.mul_add_div (by decide),Nat.div_eq_of_lt (by decide),
        Nat.add_zero,ih]
      simp
end Graham.Fin5.Wide
