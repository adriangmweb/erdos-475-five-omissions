import Fin5Orbit

/-! Split the normalized rows at arbitrary third-coordinate boundaries.
Each interval receives one integer encoding its tags. Its geometry and the
lengths of the decoded words are determined inside Lean. -/
namespace Graham.Fin5
variable {p a b lo mid hi : Nat} {V : List Nat}

def cell (p a b : Nat) : List (List Nat) :=
  (above p b).filterMap fun c =>
    let d := p - (1+a+b+c)%p
    if c < d && d < p then some [1,a,b,c,d] else none

def cells (p lo hi : Nat) : List (List Nat) :=
  (List.range' lo (hi-lo)).flatMap fun k =>
    if k/p < k%p then cell p (k/p) (k%p) else []

def tag (p code : Nat) : Nat :=
  let r := code%(p+1)
  if r = p then (code/(p+1))%(p^p) else r

def tailCode (p code : Nat) : Nat :=
  if code%(p+1) = p then code/(p+1)/(p^p) else code/(p+1)

def readTags (p : Nat) : List (List Nat) → Nat → Bool
  | [], code => code == 0
  | v::vs, code => rowOK p v (tag p code) && readTags p vs (tailCode p code)

def Grid (p lo hi : Nat) : Prop :=
  ∀ a b, b ∈ above p a → lo ≤ p*a+b → p*a+b < hi →
    ∀ V ∈ cell p a b, ∃ t, rowOK p V t = true

theorem read_ok {vs : List (List Nat)} {code : Nat}
    (ok : readTags p vs code = true) (mem : V ∈ vs) : ∃ t, rowOK p V t = true := by
  induction vs generalizing code with
  | nil => contradiction
  | cons v vs ih =>
    rw [readTags,Bool.and_eq_true] at ok
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨_,ok.1⟩
    · exact ih ok.2 m

theorem grid_ok {code : Nat} (ok : readTags p (cells p lo hi) code = true) :
    Grid p lo hi := by
  intro a b hb bounds limit V mem
  have ab := List.mem_range'_1.mp hb
  have lt : b < p := by omega
  apply read_ok ok
  refine List.mem_flatMap.mpr ⟨p*a+b,List.mem_range'_1.mpr (by omega),?_⟩
  simp only [Nat.mul_add_div (show 0 < p by omega),Nat.div_eq_of_lt lt,
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt lt,ite_eq_left (show a < b by omega)]
  exact mem

theorem joinGrid (left : Grid p lo mid) (right : Grid p mid hi) : Grid p lo hi := by
  intro a b h l u
  by_cases lt : p*a+b < mid
  · exact left a b h l lt
  · exact right a b h (by omega) u

theorem all_grid (grid : Grid p (2*p) (p*p)) : Covered p := by
  intro a ha V mem
  obtain ⟨b,hb,m⟩ := List.mem_flatMap.mp mem
  have ar := List.mem_range'_1.mp ha
  have br := List.mem_range'_1.mp hb
  have start := Nat.mul_le_mul_left p (show 2 ≤ a by omega)
  have last := Nat.mul_le_mul_left p (show a+1 ≤ p by omega)
  rw [Nat.mul_succ] at last
  rw [Nat.mul_comm p 2] at start
  exact grid a b hb (by omega) (by omega) V m

#print axioms all_grid
end Graham.Fin5
