import PentRawAlgebra

namespace Graham.Pent.Raw
open Mirror

variable {m p k : Nat} {x y z u v w a b c : Int}

theorem three_lifts (eq : modulo p x = modulo p y)
    (l : -2*(p:Int) < x-y) (r : x-y < 2*(p:Int)) :
    x = y ∨ x = y+(p:Int) ∨ x = y-(p:Int) := by
  by_cases lt : x < y
  · right;right
    apply close_eq (p:=p) (by omega) (by omega)
    rw [eq,show y-(p:Int) = y+(-1)*(p:Int) by omega,modShift]
  by_cases gt : y < x
  · right;left
    apply close_eq (p:=p) (by omega) (by omega)
    rw [eq,show y+(p:Int) = y+1*(p:Int) by omega,modShift]
  exact .inl (by omega)

theorem fold3 (h : Represents m u x) (lo : -3*(m:Int) ≤ x) (hi : x ≤ 3*(m:Int)) :
    -(m:Int) ≤ u ∧ u ≤ (m:Int) ∧
    (u=x ∨ u=x+((2*m+1:Nat):Int) ∨ u=x-((2*m+1:Nat):Int)) :=
  ⟨h.1,h.2.1,three_lifts h.2.2 (by have := h.1; omega) (by have := h.2.1; omega)⟩

/-- On the first exceptional plane, the unit triple either has no wrap or
all three entries incur a correction of the same sign when tripled. -/
theorem plane5 (large : 60 ≤ m)
    (hx : -(m:Int) ≤ x ∧ x ≤ (m:Int))
    (hy : -(m:Int) ≤ y ∧ y ≤ (m:Int))
    (hz : -(m:Int) ≤ z ∧ z ≤ (m:Int))
    (one : modulo (2*m+1) (x+y+z) = 1)
    (ex : modulo (2*m+1) (4*x) = modulo (2*m+1) 1)
    (tx : Represents m a (3*x)) (ty : Represents m b (3*y)) (tz : Represents m c (3*z)) :
    x+y+z = 1 ∨ a+b+c = 3 := by
  have special := three_lifts ex (by omega) (by omega)
  rcases unit_lifts m (by omega) one with e|e|e
  · exact .inl e
  · right
    rw [tx.subtract (by omega),ty.subtract (by omega),tz.subtract (by omega)]
    omega
  · right
    have := tx.neg.subtract (by omega)
    have := ty.neg.subtract (by omega)
    have := tz.neg.subtract (by omega)
    omega

/-- On the second exceptional plane at least one of the first two
entries in a wrapped triple remains centered on doubling. -/
theorem plane6 (large : 60 ≤ m)
    (hx : -(m:Int) ≤ x ∧ x ≤ (m:Int))
    (hy : -(m:Int) ≤ y ∧ y ≤ (m:Int))
    (hz : -(m:Int) ≤ z ∧ z ≤ (m:Int))
    (one : modulo (2*m+1) (x+y+z) = 1)
    (ex : modulo (2*m+1) (3*(x-y)) = modulo (2*m+1) 1)
    (dx : Represents m u (2*x)) (dy : Represents m v (2*y)) (dz : Represents m w (2*z)) :
    x+y+z = 1 ∨ u+v+w = 2 := by
  have far : (m:Int) < 2*(x-y) ∨ (m:Int) < 2*(y-x) := by
    apply Classical.byContradiction
    intro small
    have := close_eq (by omega) (by omega) ex
    omega
  rcases unit_lifts m (by omega) one with e|e|e
  · exact .inl e
  · right
    by_cases lx : 2*x ≤ (m:Int)
    · rw [dx.exact (by omega),dy.subtract (by omega),dz.subtract (by omega)]
      omega
    · rw [dx.subtract (by omega),dy.exact (by omega),dz.subtract (by omega)]
      omega
  · right
    by_cases lx : -(m:Int) ≤ 2*x
    · have := dx.exact (by omega)
      have := dy.neg.subtract (by omega)
      have := dz.neg.subtract (by omega)
      omega
    · have := dx.neg.subtract (by omega)
      have := dy.exact (by omega)
      have := dz.neg.subtract (by omega)
      omega

/-- On the third exceptional plane x is -6, so a failed doubling of the
other two entries forces exactly opposite corrections in their triples. -/
theorem plane7 (large : 60 ≤ m)
    (hx : -(m:Int) ≤ x ∧ x ≤ (m:Int))
    (hy : -(m:Int) ≤ y ∧ y ≤ (m:Int))
    (hz : -(m:Int) ≤ z ∧ z ≤ (m:Int))
    (one : modulo (2*m+1) (x+y+z) = 1)
    (ex : modulo (2*m+1) x = modulo (2*m+1) (-6))
    (dx : Represents m u (2*x)) (dy : Represents m v (2*y)) (dz : Represents m w (2*z))
    (tx : Represents m a (3*x)) (ty : Represents m b (3*y)) (tz : Represents m c (3*z)) :
    u+v+w = 2 ∨ a+b+c = 3 := by
  have xval := close_eq (by omega) (by omega) ex
  have dxval := dx.exact (by omega)
  have txval := tx.exact (by omega)
  have total := unit_lifts m (by omega) one
  have dyval := fold3 dy (by omega) (by omega)
  have dzval := fold3 dz (by omega) (by omega)
  have tyval := fold3 ty (by omega) (by omega)
  have tzval := fold3 tz (by omega) (by omega)
  omega

/-- The extra equation is encoded as a row so that it commutes with the
normalizing scalar in exactly the same way as an obstruction row. -/
inductive Mode where
  | all
  | five
  | six
  | seven

def Mode.rule : Mode → V5
  | .all => ⟨0,0,0,0,0⟩
  | .five => ⟨1,1,4,0,0⟩
  | .six => ⟨1,1,3,-3,0⟩
  | .seven => ⟨-6,-6,1,0,0⟩

def Mode.allowed : Mode → List Nat
  | .all => [1,2,3]
  | .five => [1,3]
  | .six => [1,2]
  | .seven => [2,3]

theorem Mode.small {mode : Mode} {q : Nat} (h : q ∈ mode.allowed) :
    q=1 ∨ q=2 ∨ q=3 := by
  cases mode <;> simp [Mode.allowed] at h <;> omega

theorem pair_rhs {s : Int} (pa : modulo p s = modulo p (-1))
    (eq : modulo p (x+s) = 0) : modulo p x = modulo p 1 := by
  have eq0 : modulo p (x+s) = modulo p 0 := eq.trans (by simp [modulo])
  have t := modMinus eq0 pa
  rw [Int.add_sub_cancel,show (0:Int)-(-1)=1 by decide] at t
  exact t

theorem pair_negative {s : Int} (pa : modulo p s = modulo p (-1))
    (eq : modulo p (x-6*s) = 0) : modulo p x = modulo p (-6) := by
  have eq0 : modulo p (x-6*s) = modulo p 0 := eq.trans (by simp [modulo])
  have t := modPlus eq0 (modTimes 6 pa)
  rw [Int.sub_add_cancel,show (0:Int)+6*(-1)= -6 by decide] at t
  exact t

theorem choices (mode : Mode) (large : 60 ≤ m) (z : V5)
    (hx : -(m:Int) ≤ f m k z.c ∧ f m k z.c ≤ (m:Int))
    (hy : -(m:Int) ≤ f m k z.d ∧ f m k z.d ≤ (m:Int))
    (hz : -(m:Int) ≤ f m k z.e ∧ f m k z.e ≤ (m:Int))
    (one : modulo (2*m+1) (f m k z.c+f m k z.d+f m k z.e) = 1)
    (pa : modulo (2*m+1) (f m k z.a+f m k z.b) = modulo (2*m+1) (-1))
    (ex : modulo (2*m+1) (mode.rule.dot (scaled m k z)) = 0) :
    ∃ q ∈ mode.allowed, f m (q*k) z.c+f m (q*k) z.d+f m (q*k) z.e = (q:Int) := by
  have dx := normalized_rep m 2 k z.c
  have dy := normalized_rep m 2 k z.d
  have dz := normalized_rep m 2 k z.e
  have tx := normalized_rep m 3 k z.c
  have ty := normalized_rep m 3 k z.d
  have tz := normalized_rep m 3 k z.e
  cases mode with
  | all =>
    rcases unwrap_triple (by omega) hx hy hz one dx dy dz tx ty tz with h|h|h
    · exact ⟨1,by simp [Mode.allowed],by simpa using h⟩
    · exact ⟨2,by simp [Mode.allowed],h⟩
    · exact ⟨3,by simp [Mode.allowed],h⟩
  | five =>
    have e : modulo (2*m+1) (4*f m k z.c) = modulo (2*m+1) 1 := by
      apply pair_rhs pa
      rw [show 4*f m k z.c+(f m k z.a+f m k z.b) = Mode.five.rule.dot (scaled m k z)
          by simp [V5.dot,Mode.rule,scaled];omega]
      exact ex
    rcases plane5 large hx hy hz one e tx ty tz with h|h
    · exact ⟨1,by simp [Mode.allowed],by simpa using h⟩
    · exact ⟨3,by simp [Mode.allowed],h⟩
  | six =>
    have e : modulo (2*m+1) (3*(f m k z.c-f m k z.d)) = modulo (2*m+1) 1 := by
      apply pair_rhs pa
      rw [show 3*(f m k z.c-f m k z.d)+(f m k z.a+f m k z.b) = Mode.six.rule.dot (scaled m k z)
          by simp [V5.dot,Mode.rule,scaled];omega]
      exact ex
    rcases plane6 large hx hy hz one e dx dy dz with h|h
    · exact ⟨1,by simp [Mode.allowed],by simpa using h⟩
    · exact ⟨2,by simp [Mode.allowed],h⟩
  | seven =>
    have e : modulo (2*m+1) (f m k z.c) = modulo (2*m+1) (-6) := by
      apply pair_negative pa
      rw [show f m k z.c-6*(f m k z.a+f m k z.b) = Mode.seven.rule.dot (scaled m k z)
          by simp [V5.dot,Mode.rule,scaled];omega]
      exact ex
    rcases plane7 large hx hy hz one e dx dy dz tx ty tz with h|h
    · exact ⟨2,by simp [Mode.allowed],h⟩
    · exact ⟨3,by simp [Mode.allowed],h⟩

end Graham.Pent.Raw

