import Permutacion
namespace Graham

def mass (n : Nat) (f : Nat → Nat) := total (n+1) f
def moment (n : Nat) (f : Nat → Nat) := mass n (weight f)
def ev (n : Nat) (f : Nat → Nat) := mass n (evenPart f)
def od (n : Nat) (f : Nat → Nat) := mass n (oddPart f)

variable {f g : Nat → Nat} {n i : Nat}

theorem shift_agree (zero : f (n+1) = 0) (eq : ∀ j, f (j+1) = g j) :
    mass n f = f 0 + mass n g ∧
    moment n f = moment n g + mass n g ∧
    od n f = ev n g := by
  have shiftEq : shift f = g := funext eq
  have a := total_shift (n+1) f
  have b := total_weight_shift (n+1) f
  have c := total_odd_shift (n+1) f
  rw [shiftEq,total,zero,Nat.add_zero] at a
  have z1 : weight f (n+1) = 0 := by simp [weight,zero]
  have z2 : oddPart f (n+1) = 0 := by simp [oddPart,zero]
  rw [shiftEq,total,z1,Nat.add_zero] at b
  rw [shiftEq,total,z2,Nat.add_zero] at c
  exact ⟨a,b,c⟩

structure Account (f : Board) (s : Cut) (n i : Nat) : Prop where
  size : mass n s.L + mass n f.degree = mass n s.R + 2*(i+1)
  energy : moment n s.L + moment n s.R + mass n s.R + i * mass n f.degree =
              moment n f.degree + i*(i+1)
  even : i%2 = 0 → ev n s.R + i = od n s.L + od n f.degree
  odd : i%2 = 1 → ev n s.R + od n f.degree + (i+1) = od n s.L + mass n f.degree

theorem account {f : Board} (m : Matched f n) (inside : i ≤ n)
    (out : ∀ j, n < j → f.degree j = 0) : Account f (f.cut n i) n i := by
  induction i with
  | zero =>
    let s := f.cut n 0
    have right : ∀ j, f.degree (j+1) = s.R j := by
      intro j
      simp only [s, Board.cut]
      split
      · rw [Nat.add_comm (0+1) j]
      · exact out _ (by omega)
    have ⟨sm,sw,so⟩ := shift_agree (out (n+1) (by omega)) right
    have off : ∀ j, 0 < j → s.L j = 0 := by
      intro j hj
      simp [s,Board.cut,Nat.ne_of_gt hj]
    have l0 : s.L 0 = 2 - f.degree 0 := by simp [s,Board.cut]
    have cap := m.bound 0 (Nat.zero_le n)
    have lm : mass n s.L = s.L 0 := single_mass n off
    have lw : moment n s.L = 0 := by
      unfold moment mass
      apply total_zero
      intro j _
      by_cases hj : j = 0
      · simp [hj,weight]
      · simp [weight,off j (by omega)]
    have lo : od n s.L = 0 := by
      unfold od mass
      apply total_zero
      intro j _
      by_cases hj : j = 0
      · simp [hj,oddPart]
      · simp [oddPart,off j (by omega)]
    change Account f s n 0
    constructor <;> (try simp only [Nat.zero_mul]) <;> omega
  | succ i ih =>
    let s := f.cut n i
    let t := f.cut n (i+1)
    have a : Account f s n i := ih (by omega)
    have left : ∀ j, t.L (j+1) = s.L j := by
      intro j
      simp [s,t,Board.cut]
    have right : ∀ j, s.R (j+1) = t.R j := by
      intro j
      have eq : i+1+(j+1) = i+1+1+j := by omega
      simp [s,t,Board.cut,eq]
    have zl : t.L (n+1) = 0 := by
      simp only [t,Board.cut]
      split <;> omega
    have zr : s.R (n+1) = 0 := by
      simp only [s,Board.cut]
      split <;> omega
    have init : t.L 0 + s.R 0 = 2 := by
      have := m.bound (i+1) inside
      simp [s,t,Board.cut,inside]
      omega
    have ⟨lm,lw,lo⟩ := shift_agree zl left
    have ⟨rm,rw',ro⟩ := shift_agree zr right
    have sz := a.size
    have en := a.energy
    have sl : mass n s.L = ev n s.L + od n s.L := total_split _ _
    have sr : mass n s.R = ev n s.R + od n s.R := total_split _ _
    change Account f t n (i+1)
    constructor
    · omega
    · rw [Nat.add_mul (n:=i) (m:=1),Nat.one_mul]
      have eq : (i+1)*(i+1+1) = i*(i+1)+2*(i+1) := by
        rw [Nat.mul_comm (i+1),Nat.add_mul (i+1) 1, Nat.add_mul i 1]
        omega
      rw [eq]
      omega
    · intro h
      have := a.odd (by omega)
      omega
    · intro h
      have := a.even (by omega)
      omega

/-- El criterio numérico para una semilla arbitraria (no exige que las
aristas iniciales hayan sido generadas por el movimiento ordinario). -/
theorem valid_seed {f : Board} (m : Matched f n) (inside : i ≤ n)
    (out : ∀ j, n < j → f.degree j = 0)
    (hm : mass n f.degree = 2*(i+1)) (hw : moment n f.degree = i*i+n)
    (ho : od n f.degree = i + n%2) : Valid (f.cut n i) (n+1) (n-i) := by
  let s := f.cut n i
  have a : Account f s n i := account m inside out
  change Valid s (n+1) (n-i)
  constructor
  · intro j h
    simp only [s,Board.cut]
    split <;> split <;> omega
  · intro j
    simp only [s,Board.cut]
    constructor
    · split <;> omega
    · split
      · next h => exact m.bound _ h
      · omega
  · exact cut_tied _ _ _
  · change mass n s.L = mass n s.R
    have := a.size
    omega
  · change moment n s.L + moment n s.R + mass n s.R = _
    have eq := a.energy
    rw [hm,←Nat.mul_assoc i 2,Nat.mul_comm i 2, Nat.mul_assoc 2 i, Nat.mul_add i i 1,
      Nat.mul_one] at eq
    omega
  · change ev n s.R = od n s.L + (n-i)%2
    by_cases h : i%2 = 0
    · have := a.even h
      omega
    · have := a.odd (by omega)
      omega

end Graham
