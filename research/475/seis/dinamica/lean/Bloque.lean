import Completar
namespace Graham

def emptyBoard : Board := ⟨fun _ => 0, id⟩
theorem empty_rep (n : Nat) : Represents emptyBoard n [] := by
  refine ⟨⟨by simp [emptyBoard],fun _ h => h,fun _ _ => rfl,by simp [emptyBoard]⟩,
      by simp [Inside], by simp [deg,emptyBoard], fun _ _ _ _ => Iff.rfl,?_⟩
  intro color _ j hj
  exact ⟨j,⟨hj,by simp [emptyBoard]⟩,Iff.rfl⟩

def seed (a b : Nat) := emptyBoard.join a b
theorem seed_rep {a b n : Nat} (ha : a ≤ n) (hb : b ≤ n) (ne : a ≠ b) :
    Represents (seed a b) n [(a,b)] :=
  (empty_rep n).put ⟨⟨ha,by simp [emptyBoard]⟩,⟨hb,by simp [emptyBoard]⟩,ne,ne⟩

theorem single_mass {f : Nat → Nat} (n : Nat) (off : ∀ j, 0 < j → f j = 0) :
    total (n+1) f = f 0 := by
  rw [total_shift, total_zero (f:=shift f) (fun j _ => off (j+1) (by omega)), Nat.add_zero]

theorem total_odd_add {f g h : Nat → Nat} (n : Nat)
    (eq : ∀ j, f j = g j + h j) :
    total n (oddPart f) = total n (oddPart g) + total n (oddPart h) :=
  total_add n (fun j => by unfold oddPart; split <;> simp [eq])

theorem total_odd_point {n d : Nat} (hd : d < n) :
    total n (oddPart (point d)) = d % 2 := by
  by_cases od : d % 2 = 1
  · rw [od, ←total_point hd]
    apply total_eq
    intro j _
    by_cases h : j = d
    · subst j
      simp [oddPart,od]
    · simp [oddPart,point,h]
  · have even : d % 2 = 0 := by omega
    rw [even]
    apply total_zero
    intro j _
    by_cases h : j = d
    · subst j
      simp [oddPart,od]
    · simp [oddPart,point,h]

theorem seed_valid {a b n : Nat} (sum : a+b = n) (ne : a ≠ b)
    (par : a%2 = 0 ∨ b%2 = 0) : Valid ((seed a b).cut n 0) (n+1) n := by
  let f := seed a b
  let s := f.cut n 0
  have ha : a < n+1 := by omega
  have hb : b < n+1 := by omega
  have rep : Represents f n [(a,b)] := seed_rep (by omega) (by omega) ne
  have fd : ∀ j, f.degree j = point a j + point b j := by
    intro j
    simp [f,seed,emptyBoard,Board.join]
  have zero : ∀ j, n < j → f.degree j = 0 := by
    intro j hj
    have da : j ≠ a := by omega
    have db : j ≠ b := by omega
    simp [fd,point,da,db]
  have left : ∀ j, 0 < j → s.L j = 0 := by
    intro j hj
    simp [s,Board.cut,Nat.ne_of_gt hj]
  have right : s.R = shift f.degree := by
    funext j
    simp only [s,Board.cut,shift]
    split
    · next eq => rw [Nat.add_comm (0+1) j]
    · next high => rw [zero (j+1) (by omega)]
  have l0 : s.L 0 = 2 - f.degree 0 := by simp [s,Board.cut]
  have cap := rep.shape.bound 0 (Nat.zero_le n)
  have size := total_add (n+1) fd
  rw [total_point ha,total_point hb] at size
  have mass := total_shift (n+1) f.degree
  have moment := total_weight_shift (n+1) f.degree
  have odds := total_odd_shift (n+1) f.degree
  have w := total_weight_add (n+1) fd
  rw [total_weight_point ha,total_weight_point hb] at w
  have o := total_odd_add (n+1) fd
  rw [total_odd_point ha,total_odd_point hb] at o
  have z := zero (n+1) (by omega)
  have wz : weight f.degree (n+1) = 0 := by simp [weight,z]
  have oz : oddPart f.degree (n+1) = 0 := by simp [oddPart,z]
  rw [total,z,←right] at mass
  rw [total,wz,←right] at moment
  rw [total,oz,←right] at odds
  change Valid s (n+1) n
  constructor
  · intro j hj
    exact ⟨left j (by omega),by rw [right]; exact zero (j+1) (by omega)⟩
  · intro j
    constructor
    · simp only [s,Board.cut]
      split <;> omega
    · simp only [s,Board.cut]
      split
      · next h => exact rep.shape.bound _ h
      · omega
  · exact cut_tied _ _ _
  · rw [single_mass n left]
    omega
  · have e : total (n+1) (weight s.L) = 0 := by
      apply total_zero
      intro j _
      by_cases hj : 0 < j
      · simp [weight,left j hj]
      · have : j = 0 := by omega
        simp [weight,this]
    omega
  · have e : total (n+1) (oddPart s.L) = 0 := by
      apply total_zero
      intro j _
      by_cases hj : 0 < j
      · simp [oddPart,left j hj]
      · have : j = 0 := by omega
        simp [oddPart,this]
    omega

theorem seed_open {a b n : Nat} (sum : a+b = n) (ne : a ≠ b) (h : 1 < n) :
    OpenCut ((seed a b).cut n 0) := by
  have low : ∀ j, (seed a b).degree j < 2 := by
    intro j
    simp only [seed,Board.join,emptyBoard,point]
    split <;> split <;> omega
  refine ⟨0,?_,?_,?_⟩
  · change 0 < (if 0 ≤ 0 then 2 - (seed a b).degree 0 else 0)
    have := low 0
    simp
    omega
  · simp only [Board.cut]
    split
    · exact low _
    · omega
  · intro tied
    have eq := tied.2.2.2.2
    change (if 0 = a then b else if 0 = b then a else 0) = 1 at eq
    by_cases ha : 0 = a
    · rw [ite_eq_left ha] at eq
      omega
    by_cases hb : 0 = b
    · rw [ite_eq_right ha, ite_eq_left hb] at eq
      omega
    simp [ha,hb] at eq

/-- Forma gráfica de un bloque B. La arista de extremos a,b es ficticia.
Las demás aristas, una de cada suma impar, completan un ciclo conexo. -/
theorem block_graph {a b n : Nat} (sum : a+b = n) (ne : a ≠ b)
    (par : a%2 = 0 ∨ b%2 = 0) :
    ∃ final, Adds n 0 [(a,b)] final ∧ Cycle n final := by
  have valid := seed_valid sum ne par
  apply completion (f:=seed a b) (K:=n+1) (seed_rep (by omega) (by omega) ne)
  · exact valid
  · omega
  · exact seed_open sum ne

#print axioms block_graph
end Graham
