import Std

/-!
# El corte de un bosque de caminos

Las dos distribuciones son las multiplicidades de grados libres a la izquierda
y grados ocupados a la derecha. La coordenada «tied» solo registra las parejas
de extremos que cerrarían prematuramente un camino. No hay un límite fijo de
radios ni se enumeran casos por tamaño.
-/

namespace Graham

def total (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k+1 => total k f + f k

def point (d j : Nat) : Nat := if j = d then 1 else 0
def weight (f : Nat → Nat) (j : Nat) : Nat := j * f j
def evenPart (f : Nat → Nat) (j : Nat) : Nat := if j % 2 = 0 then f j else 0
def oddPart (f : Nat → Nat) (j : Nat) : Nat := if j % 2 = 1 then f j else 0
def shift (f : Nat → Nat) (j : Nat) : Nat := f (j+1)

theorem total_add {f g h : Nat → Nat} (n : Nat)
    (eq : ∀ j, f j = g j + h j) :
    total n f = total n g + total n h := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [total, ih, eq k]
    omega

theorem total_eq {f g : Nat → Nat} {n : Nat}
    (eq : ∀ j, j < n → f j = g j) : total n f = total n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [total]
    rw [ih (fun j hj => eq j (by omega)), eq k (by omega)]

theorem total_zero {f : Nat → Nat} {n : Nat}
    (eq : ∀ j, j < n → f j = 0) : total n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [total]
    rw [ih (fun j hj => eq j (by omega)), eq k (by omega)]

theorem total_mono {f g : Nat → Nat} {n : Nat}
    (le : ∀ j, j < n → f j ≤ g j) : total n f ≤ total n g := by
  induction n with
  | zero => simp [total]
  | succ k ih =>
    simp only [total]
    exact Nat.add_le_add (ih (fun j hj => le j (by omega))) (le k (by omega))

theorem total_strict {f g : Nat → Nat} {n d : Nat}
    (le : ∀ j, j < n → f j ≤ g j) (hd : d < n) (lt : f d < g d) :
    total n f < total n g := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [total]
    have prev : ∀ j, j < k → f j ≤ g j := fun j hj => le j (by omega)
    by_cases h : d = k
    · subst d
      have := total_mono prev
      omega
    · have := ih prev (by omega)
      have := le k (by omega)
      omega

theorem total_elem {f : Nat → Nat} {n d : Nat} (hd : d < n) : f d ≤ total n f := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [total]
    by_cases h : d = k
    · subst d
      omega
    · have := ih (by omega)
      omega

theorem total_shift (n : Nat) (f : Nat → Nat) :
    total (n+1) f = f 0 + total n (shift f) := by
  induction n with
  | zero => simp [total]
  | succ k ih =>
    rw [total, ih]
    conv => rhs; rhs; rw [total]
    simp [shift, Nat.add_assoc]

theorem total_split (n : Nat) (f : Nat → Nat) :
    total n f = total n (evenPart f) + total n (oddPart f) := by
  apply total_add
  intro j
  unfold evenPart oddPart
  split <;> split <;> omega

theorem total_point {n d : Nat} (hd : d < n) : total n (point d) = 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [total]
    by_cases h : d = k
    · subst d
      rw [total_zero (f:=point k) (fun j hj => by simp [point, Nat.ne_of_lt hj])]
      simp [point]
    · rw [ih (by omega)]
      simp [point, Ne.symm h]

theorem total_weight_point {n d : Nat} (hd : d < n) :
    total n (weight (point d)) = d := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [total]
    by_cases h : d = k
    · subst d
      rw [total_zero (f:=weight (point k))
        (fun j hj => by simp [weight, point, Nat.ne_of_lt hj])]
      simp [weight, point]
    · rw [ih (by omega)]
      simp [weight, point, Ne.symm h]

theorem total_weight_add {f g h : Nat → Nat} (n : Nat)
    (eq : ∀ j, f j = g j + h j) :
    total n (weight f) = total n (weight g) + total n (weight h) :=
  total_add n (fun j => by simp only [weight, eq j, Nat.mul_add])

theorem total_even_add {f g h : Nat → Nat} (n : Nat)
    (eq : ∀ j, f j = g j + h j) :
    total n (evenPart f) = total n (evenPart g) + total n (evenPart h) :=
  total_add n (fun j => by unfold evenPart; split <;> simp [eq])

theorem total_weight_shift (n : Nat) (f : Nat → Nat) :
    total (n+1) (weight f) = total n (weight (shift f)) + total n (shift f) := by
  rw [total_shift]
  have z : weight f 0 = 0 := by simp [weight]
  rw [z, Nat.zero_add]
  exact total_add n (fun j => by simp [shift, weight, Nat.add_mul])

theorem total_odd_shift (n : Nat) (f : Nat → Nat) :
    total (n+1) (oddPart f) = total n (evenPart (shift f)) := by
  rw [total_shift]
  have z : oddPart f 0 = 0 := by simp [oddPart]
  rw [z, Nat.zero_add]
  apply total_eq
  intro j _
  simp only [shift, oddPart, evenPart]
  split <;> split <;> omega

structure Cut where
  L : Nat → Nat
  R : Nat → Nat
  tied : Nat → Prop

def Legal (s : Cut) (d : Nat) : Prop := 0 < s.L d ∧ s.R d < 2 ∧ ¬ s.tied d
def OpenCut (s : Cut) : Prop := ∃ d, Legal s d

structure Valid (s : Cut) (n E : Nat) : Prop where
  outside : ∀ j, n ≤ j → s.L j = 0 ∧ s.R j = 0
  capacity : ∀ j, s.L j ≤ 2 ∧ s.R j ≤ 2
  ties : ∀ j, s.tied j → s.L j = 1 ∧ s.R j = 1
  balance : total n s.L = total n s.R
  energy : total n (weight s.L) + total n (weight s.R) + total n s.R = E
  parity : total n (evenPart s.R) = total n (oddPart s.L) + E % 2

def added (s : Cut) (d j : Nat) := s.R j + point d j

/-- El desplazamiento modifica las coordenadas y dos tipos de emparejamiento.
Si la arista no toca un camino prohibido, este pierde la simetría. Si une dos
aislados, el nuevo camino tampoco es simétrico respecto del corte siguiente. -/
structure Advance (s t : Cut) (d : Nat) : Prop where
  start : t.L 0 + added s d 0 = 2
  left : ∀ j, s.L j = t.L (j+1) + point d j
  right : ∀ j, t.R j = added s d (j+1)
  ties : ∀ j, t.tied j → t.L j = 1 ∧ t.R j = 1
  untouched : ∀ j, j ≠ d → s.tied j → ¬ t.tied (j+1)
  isolated : s.L d = 2 → s.R d = 0 → ¬ t.tied (d+1)

end Graham
