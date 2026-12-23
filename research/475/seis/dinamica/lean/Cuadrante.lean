import Recuento

namespace Graham.Lattice

/-- El exterior del cuadrante se rellena con ceros. -/
def N (k : Nat) (a b : Int) : Int :=
  if a < 0 ∨ b < 0 then 0 else ballCount k a.toNat b.toNat

theorem exterior (k : Nat) {a b : Int} (bad : a < 0 ∨ b < 0) : N k a b = 0 := by
  simp [N,bad]

theorem interior (k a b : Nat) : N k a b = (ballCount k a b : Int) := by
  simp [N]
  omega

def L (f : Int → Int → Int) (a b : Int) :=
  f a b - f (a-1) b - f a (b-1) + f (a-1) (b-1)

def T (f : Int → Int → Int) (a b : Int) :=
  f a b - f (a-1) (b-1)

theorem vanish (f : Int → Int → Int)
    (out : ∀ a b, a < 0 ∨ b < 0 → f a b = 0)
    (zero : ∀ a b, L f a b = 0) : ∀ a b, f a b = 0 := by
  have on (a b : Nat) : f a b = 0 := by
    induction a generalizing b with
    | zero =>
      induction b with
      | zero =>
        have e := zero 0 0
        unfold L at e
        rw [out (0-1) 0 (by omega),out 0 (0-1) (by omega),out (0-1) (0-1) (by omega)] at e
        simpa using e
      | succ b ih =>
        have e := zero 0 (b+1)
        unfold L at e
        rw [out (0-1) (↑b+1) (by omega),out (0-1) (↑b+1-1) (by omega)] at e
        simp_all only [Int.natCast_zero, Int.natCast_succ, Int.add_sub_cancel]
        omega
    | succ a iha =>
      induction b with
      | zero =>
        have e := zero (a+1) 0
        unfold L at e
        have := iha 0
        rw [out (↑a+1) (0-1) (by omega),out (↑a+1-1) (0-1) (by omega)] at e
        simp_all only [Int.natCast_zero, Int.natCast_succ, Int.add_sub_cancel]
        omega
      | succ b ih =>
        have e := zero (a+1) (b+1)
        unfold L at e
        have := iha (b+1)
        have := iha b
        simp_all only [Int.natCast_succ, Int.add_sub_cancel]
        omega
  intro a b
  by_cases bad : a < 0 ∨ b < 0
  · exact out a b bad
  · have := on a.toNat b.toNat
    rwa [Int.toNat_of_nonneg (by omega : a ≥ 0),Int.toNat_of_nonneg (by omega : b ≥ 0)] at this

theorem rule (k : Nat) (a b : Int) : L (N (k+1)) a b = T (N k) a b := by
  unfold L T
  by_cases bad : a < 0 ∨ b < 0
  · rw [exterior _ bad,exterior _ (a:=a-1) (b:=b) (by omega),
        exterior _ (a:=a) (b:=b-1) (by omega),exterior _ (a:=a-1) (b:=b-1) (by omega),
        exterior _ bad,exterior _ (a:=a-1) (b:=b-1) (by omega)]
    decide
  obtain ⟨i,rfl⟩ : ∃ i : Nat, a = ↑i := ⟨a.toNat,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j : Nat, b = ↑j := ⟨b.toNat,by omega⟩
  cases i <;> cases j <;> simp [N, count_base]
  · have := count_right k ‹Nat›
    omega
  · have := count_left k ‹Nat›
    omega
  · rename_i i j
    have := count_corner k i j
    omega

end Graham.Lattice
