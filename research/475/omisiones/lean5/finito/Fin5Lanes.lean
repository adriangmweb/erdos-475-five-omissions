import Fin5Digits

/-! A number represents a bounded function on an initial segment.
Booleans are represented by 0 or 1 in the least bit of each digit. -/
namespace Graham.Fin5.Wide

structure Rep (n v b : Nat) (f : Nat → Nat) : Prop where
  read : ∀ i, i < n → digit i v = f i
  high : ∀ i, n ≤ i → digit i v = 0
  small : ∀ i, i < n → f i ≤ b

variable {n x y z b c j a k : Nat} {f g : Nat → Nat}

theorem Rep.cap (X : Rep n x b f) (i : Nat) : digit i x ≤ b := by
  by_cases h : i < n
  · rw [X.read i h]; exact X.small i h
  · rw [X.high i (by omega)]; omega

theorem Rep.congr (X : Rep n x b f) (e : ∀ i, i < n → f i = g i) : Rep n x b g :=
  ⟨fun i h => (X.read i h).trans (e i h), X.high, fun i h => by rw [←e i h]; exact X.small i h⟩

theorem Rep.bound (X : Rep n x b f) (h : ∀ i, i < n → f i ≤ c) : Rep n x c f :=
  ⟨X.read, X.high, h⟩

theorem Rep.widen (X : Rep n x b f) (h : b ≤ c := by decide) : Rep n x c f :=
  X.bound fun i hi => Nat.le_trans (X.small i hi) h

theorem ones (n : Nat) : Rep n (repeatOne n) 1 (fun _ => 1) :=
  ⟨fun i h => by rw [rep_digit,ite_eq_left h],
    fun i h => by rw [rep_digit,ite_eq_right (Nat.not_lt.mpr h)],fun _ _ => Nat.le_refl _⟩

theorem zeros (n : Nat) : Rep n 0 0 (fun _ => 0) :=
  ⟨fun i _ => dig_zero i, fun i _ => dig_zero i,fun _ _ => Nat.le_refl _⟩

theorem Rep.add (X : Rep n x b f) (Y : Rep n y c g) (safe : b+c < B := by decide) :
    Rep n (x+y) (b+c) (fun i => f i + g i) := by
  have E := dig_add (x:=x) (y:=y) fun i =>
    Nat.lt_of_le_of_lt (Nat.add_le_add (X.cap i) (Y.cap i)) safe
  exact ⟨fun i h => by rw [E,X.read i h,Y.read i h],
    fun i h => by rw [E,X.high i h,Y.high i h],
    fun i h => Nat.add_le_add (X.small i h) (Y.small i h)⟩

theorem Rep.times (X : Rep n x b f) (k : Nat) (safe : b*k < B := by decide) :
    Rep n (x*k) (b*k) (fun i => f i * k) := by
  have E := dig_mul (x:=x) (b:=k) fun i =>
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right k (X.cap i)) safe
  exact ⟨fun i h => by rw [E,X.read i h],
    fun i h => by rw [E,X.high i h,Nat.zero_mul],
    fun i h => Nat.mul_le_mul_right k (X.small i h)⟩

theorem Rep.left (X : Rep n x b f) (k : Nat) (safe : k*b < B := by decide) :
    Rep n (k*x) (k*b) (fun i => k * f i) := by
  rw [Nat.mul_comm k x,Nat.mul_comm k b]
  exact (X.times k (by rwa [Nat.mul_comm])).congr fun i _ => Nat.mul_comm _ _

theorem constant (n k : Nat) (safe : k < B := by decide) :
    Rep n (k*repeatOne n) k (fun _ => k) := by
  simpa only [Nat.mul_one] using (ones n).left k (by rwa [Nat.mul_one])

theorem Rep.shl (X : Rep n x b f) (j : Nat) (safe : b*2^j < B := by decide) :
    Rep n (x <<< j) (b*2^j) (fun i => f i * 2^j) := by
  rw [Nat.shiftLeft_eq]; exact X.times _ safe

theorem Rep.sub (X : Rep n x b f) (Y : Rep n y c g)
    (le : ∀ i, i < n → g i ≤ f i) : Rep n (x-y) b (fun i => f i - g i) := by
  have E := dig_sub (x:=x) (y:=y) fun i => by
    by_cases h : i < n
    · rw [X.read i h,Y.read i h]; exact le _ h
    · rw [Y.high i (by omega)]; omega
  exact ⟨fun i h => by rw [E,X.read i h,Y.read i h],
    fun i h => by rw [E,X.high i h,Nat.zero_sub],
    fun i h => Nat.le_trans (Nat.sub_le _ _) (X.small i h)⟩

theorem slice (n data j w : Nat) (fit : j+w ≤ 40 := by decide) :
    Rep n ((data >>> j) &&& ((2^w-1)*repeatOne n)) (2^w-1)
      (fun i => (digit i data >>> j)%2^w) := by
  have hw : 0 < 2^w := Nat.pow_pos (by decide)
  have sw : 2^w ≤ B := Nat.pow_le_pow_right (n:=2) (by decide) (show w≤40 by omega)
  have K := constant n (2^w-1) (by omega)
  refine ⟨fun i h => ?_,fun i h => ?_,fun i h => ?_⟩
  · rw [dig_slice fit (by rw [K.read i h];omega),K.read i h,Nat.and_two_pow_sub_one_eq_mod]
  · rw [dig_and,K.high i h,Nat.and_zero]
  · have := Nat.mod_lt (digit i data >>> j) hw; omega

theorem bitSlice (n data j : Nat) (fit : j+1 ≤ 40 := by decide) :
    Rep n ((data >>> j) &&& repeatOne n) 1 (fun i => (digit i data >>> j)%2) := by
  simpa using slice n data j 1 fit

theorem fieldRep (n data j : Nat) (fit : j+9 ≤ 40 := by decide) :
    Rep n (field (repeatOne n) data j) 511 (fun i => (digit i data >>> j)%512) :=
  slice n data j 9 fit

open Classical in
noncomputable def truth (p : Prop) : Nat := if p then 1 else 0

@[simp] theorem truth_true {p : Prop} (h : p) : truth p = 1 := by simp [truth,h]
@[simp] theorem truth_false {p : Prop} (h : ¬p) : truth p = 0 := by simp [truth,h]

theorem truth_one {p : Prop} : truth p = 1 ↔ p := by
  by_cases h : p <;> simp [h]

theorem truth_le (p : Prop) : truth p ≤ 1 := by unfold truth; split <;> decide

structure Flag (n x : Nat) (P : Nat → Prop) : Prop where
  rep : Rep n x 1 (fun i => truth (P i))

variable {P Q : Nat → Prop}

theorem Flag.read (X : Flag n x P) (i : Nat) (h : i < n) :
    digit i x = 1 ↔ P i := by rw [X.rep.read i h,truth_one]

theorem Flag.of_all (X : Flag n x P) (e : x = repeatOne n) (i : Nat) (h : i < n) :
    P i := (X.read i h).mp (by rw [e,(ones n).read i h])

theorem Flag.congr (X : Flag n x P) (h : ∀ i, i<n → (P i ↔ Q i)) : Flag n x Q :=
  ⟨X.rep.congr fun i hi => congrArg truth (propext (h i hi))⟩

theorem Flag.and (X : Flag n x P) (Y : Flag n y Q) :
    Flag n (x &&& y) (fun i => P i ∧ Q i) := by
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun i _ => truth_le _⟩
  · rw [dig_and,X.rep.read i hi,Y.rep.read i hi]
    by_cases p : P i <;> by_cases q : Q i <;> simp [p,q]
  · rw [dig_and,Y.rep.high i hi,Nat.and_zero]

theorem Flag.or (X : Flag n x P) (Y : Flag n y Q) :
    Flag n (x ||| y) (fun i => P i ∨ Q i) := by
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun i _ => truth_le _⟩
  · rw [dig_or,X.rep.read i hi,Y.rep.read i hi]
    by_cases p : P i <;> by_cases q : Q i <;> simp [p,q]
  · rw [dig_or,Y.rep.high i hi,Nat.or_zero,X.rep.high i hi]

theorem Flag.xor (X : Flag n x P) (Y : Flag n y Q) :
    Flag n (x ^^^ y) (fun i => (P i ∧ ¬Q i) ∨ (¬P i ∧ Q i)) := by
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun i _ => truth_le _⟩
  · rw [dig_xor,X.rep.read i hi,Y.rep.read i hi]
    by_cases p : P i <;> by_cases q : Q i <;> simp [p,q]
  · rw [dig_xor,Y.rep.high i hi,Nat.xor_zero,X.rep.high i hi]

theorem Flag.not (X : Flag n x P) :
    Flag n (repeatOne n ^^^ x) (fun i => ¬ P i) := by
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun i _ => truth_le _⟩
  · rw [dig_xor,(ones n).read i hi,X.rep.read i hi]
    by_cases p : P i <;> simp [p]
  · rw [dig_xor,X.rep.high i hi,Nat.xor_zero,(ones n).high i hi]

theorem Rep.flag (X : Rep n x 1 f) : Flag n x (fun i => f i = 1) := by
  refine ⟨X.congr fun i hi => ?_⟩
  have := X.small _ hi
  by_cases e : f i = 1
  · rw [truth_true e,e]
  · rw [truth_false e];omega

theorem Rep.test (X : Rep n x b f) (j : Nat)
    (fit : j+1 ≤ 40 := by decide) (cap : b < 2^(j+1) := by decide) :
    Flag n ((x >>> j) &&& repeatOne n) (fun i => 2^j ≤ f i) := by
  apply (bitSlice n x j fit).flag.congr
  intro i hi
  rw [X.read i hi,Nat.shiftRight_eq_div_pow]
  rw [Nat.pow_succ] at cap
  have m := X.small i hi
  have p := Nat.pow_pos (n:=j) (show 0<2 by decide)
  have h : f i / 2^j < 2 := (Nat.div_lt_iff_lt_mul p).mpr (by omega)
  have e := Nat.le_div_iff_mul_le p (x:=1) (y:=f i)
  rw [Nat.one_mul] at e
  rw [Nat.mod_eq_of_lt h,←e]
  omega

theorem Rep.lt (X : Rep n x b f) (Y : Rep n y c g)
    (sx : b ≤ 4095 := by decide) (sy : c ≤ 4095 := by decide) :
    Flag n (lt (repeatOne n) x y) (fun i => f i < g i) := by
  have X' := X.widen sx
  have A := (Y.widen sy).add (constant n 4095)
  apply ((A.sub X' (fun i h => by have := X'.small _ h;omega)).test 12).congr
  intro i hi
  have := X'.small _ hi
  change 4096 ≤ g i + 4095 - f i ↔ _
  omega

theorem Rep.ne (X : Rep n x b f) (Y : Rep n y c g)
    (sx : b ≤ 4095 := by decide) (sy : c ≤ 4095 := by decide) :
    Flag n (ne (repeatOne n) x y) (fun i => f i ≠ g i) := by
  have bit : Rep n (y ^^^ x) 4095 (fun i => g i ^^^ f i) := by
    refine ⟨fun i hi => by rw [dig_xor,X.read i hi,Y.read i hi],
      fun i hi => by rw [dig_xor,X.high i hi,Y.high i hi,Nat.xor_zero],fun i hi => ?_⟩
    have := X.small i hi
    have := Y.small i hi
    exact Nat.le_of_lt_succ (Nat.xor_lt_two_pow (n:=12)
      (show g i < 4096 from Nat.lt_succ_of_le (Nat.le_trans (Y.small _ hi) sy))
      (show f i < 4096 from Nat.lt_succ_of_le (Nat.le_trans (X.small _ hi) sx)))
  apply ((bit.add (constant n 4095)).test 12).congr
  intro i hi
  change 4096 ≤ (g i ^^^ f i) + 4095 ↔ f i ≠ g i
  constructor
  · intro h e
    rw [e,Nat.xor_self] at h;omega
  · intro h
    have z : g i ^^^ f i ≠ 0 := by
      intro he
      apply h
      rw [←Nat.zero_xor (f i),←he,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
    omega

theorem Rep.eq (X : Rep n x b f) (Y : Rep n y c g)
    (sx : b ≤ 4095 := by decide) (sy : c ≤ 4095 := by decide) :
    Flag n (eq (repeatOne n) x y) (fun i => f i = g i) :=
  (X.ne Y sx sy).not.congr fun _ _ => Classical.not_not

open Classical in
theorem Flag.either (M : Flag n z P) (X : Rep n x b f) (Y : Rep n y b g) :
    Rep n (either z x y) b (fun i => if P i then f i else g i) := by
  have K := M.rep.times (2^40-1)
  unfold Wide.either
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩
  · have s := Nat.xor_lt_two_pow (n:=40) (X.read i hi ▸ dig_small i x : f i < 2^40)
      (Y.read i hi ▸ dig_small i y : g i < 2^40)
    rw [dig_xor,dig_and,dig_xor,X.read i hi,Y.read i hi,K.read i hi]
    by_cases e : P i
    · rw [ite_eq_left e,truth_true e,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt s,
        Nat.xor_comm (f i),←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
    · rw [ite_eq_right e,truth_false e,Nat.zero_mul,Nat.and_zero,Nat.xor_zero]
  · rw [dig_xor,dig_and,K.high i hi,Nat.and_zero,Nat.xor_zero,Y.high i hi]
  · split
    · exact X.small _ hi
    · exact Y.small _ hi

end Graham.Fin5.Wide
