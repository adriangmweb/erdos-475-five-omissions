import Cuadrante

namespace Graham.Lattice

def A (k : Nat) (a b : Int) : Int :=
  (a-b) * L (N k) a b - k * (N k (a-1) b - N k a (b-1))

def C (k : Nat) (a b : Int) : Int :=
  (a+b) * T (N k) a b - k * (N k (a-1) b + N k a (b-1)) -
    (a-b) * (N k (a-1) b - N k a (b-1))

def B (k : Nat) (a b : Int) : Int :=
  ((k:Int)+1) * T (N (k+1)) a b - (a+b) * T (N k) a b -
    ((k:Int)+1) * (N k a b + N k (a-1) (b-1))

theorem transA (k : Nat) (a b : Int) : L (A (k+1)) a b = T (A k) a b := by
  have f := rule k a b
  have g := rule k (a-1) b
  have h := rule k a (b-1)
  have i := rule k (a-1) (b-1)
  simp only [A,L,T,Int.natCast_succ] at *
  grind only

theorem transC (k : Nat) (a b : Int) : L (C (k+1)) a b = T (C k) a b := by
  have f := rule k a b
  have g := rule k (a-1) b
  have h := rule k a (b-1)
  have i := rule k (a-1) (b-1)
  simp only [C,L,T,Int.natCast_succ] at *
  grind only

theorem transB (k : Nat) (a b : Int) : L (B (k+1)) a b = T (B k) a b := by
  have f := rule k a b
  have g := rule k (a-1) b
  have h := rule k a (b-1)
  have i := rule k (a-1) (b-1)
  have r := rule (k+1) a b
  have s := rule (k+1) (a-1) (b-1)
  simp only [B,L,T,Int.natCast_succ] at *
  grind only

theorem firstN (a b : Nat) : ballCount 1 a b = a + b + 1 := by
  have one (n : Nat) : total n (fun _ => 1) = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [total,ih]
  rw [count_rule]
  change total (a+1) (fun _ => 1) + total b (fun _ => 1) = _
  rw [one,one]
  omega

theorem init (a b : Int) : A 0 a b = 0 ∧ B 0 a b = 0 ∧ C 0 a b = 0 := by
  have empty (x y : Nat) : ballCount 0 x y = 1 := rfl
  simp only [A,B,C,L,T,N,Nat.zero_add,firstN,empty,Int.natCast_zero,Int.natCast_one]
  split <;> split <;> split <;> split <;> simp <;> omega

theorem outside (k : Nat) (a b : Int) (bad : a < 0 ∨ b < 0) :
    A k a b = 0 ∧ B k a b = 0 ∧ C k a b = 0 := by
  have x : a-1 < 0 ∨ b < 0 := by omega
  have y : a < 0 ∨ b-1 < 0 := by omega
  have xy : a-1 < 0 ∨ b-1 < 0 := by omega
  simp [A,B,C,L,T,exterior _ x,exterior _ y,exterior _ xy,exterior _ bad]

theorem identities (k : Nat) : ∀ a b, A k a b = 0 ∧ B k a b = 0 ∧ C k a b = 0 := by
  induction k with
  | zero => exact init
  | succ k ih =>
    have i : ∀ a b, A k a b = 0 := fun a b => (ih a b).1
    have j : ∀ a b, B k a b = 0 := fun a b => (ih a b).2.1
    have h : ∀ a b, C k a b = 0 := fun a b => (ih a b).2.2
    have x := vanish (A (k+1)) (fun a b bad => (outside _ _ _ bad).1)
        (by intros; rw [transA]; simp [T,i])
    have y := vanish (B (k+1)) (fun a b bad => (outside _ _ _ bad).2.1)
        (by intros; rw [transB]; simp [T,j])
    have z := vanish (C (k+1)) (fun a b bad => (outside _ _ _ bad).2.2)
        (by intros; rw [transC]; simp [T,h])
    exact fun a b => ⟨x a b,y a b,z a b⟩

end Graham.Lattice
