import PentTable
import PentSeed

/-! Joins read only shorter rows. Reflection and reversal can read the
forward row of the same length. -/
namespace Graham.Pent.BookProof

variable {q t n m u d a b i k x y z : Nat} {r : Bool} {tag : Tag} {B : Book}

def Certifies (q t n a b : Nat) (tag : Tag) (x : Nat) : Prop :=
  x ≠ 0 → Covers q t n a b tag (x-1)

theorem noneOK : Certifies q t n a b tag 0 := fun h => (h rfl).elim

def merge (x y : Nat) :=
  if x = 0 then y else if y = 0 then x else ((x-1) ||| (y-1))+1

theorem merge_ok (hx : Certifies q t n a b tag x) (hy : Certifies q t n a b tag y) :
    Certifies q t n a b tag (merge x y) := by
  unfold merge
  split
  · exact hy
  split
  · exact hx
  rename_i xx yy
  intro _
  exact (hx xx).union (hy yy)

def rank (n : Nat) (r : Bool) : Nat := n*2 + if r then 1 else 0

def Earlier (B : Book) (q n : Nat) (r : Bool) : Prop :=
  ∀ t u d s k, rank (span t u d) s < rank n r → RowOK q t u d s k (B q t u d s k)

def dim (t a b : Nat) : Nat := if t=2 then a+b-1 else a+b+1

def readPair (B : Book) (q t a b k : Nat) : Nat :=
  if a ≤ b then B q t a (b-a) false k else B q t b (a-b) true k

theorem read_ok (prev : Earlier B q n r) (short : dim t a b < n) :
    Certifies q t (dim t a b) a b (which a k) (readPair B q t a b k) := by
  unfold readPair
  split
  · rename_i h
    have eq : span t a (b-a) = dim t a b := by unfold span dim; split <;> omega
    have hp := prev t a (b-a) false k (by rw [eq]; cases r <;> simp [rank] <;> omega)
    simp only [RowOK,lowerEnd,otherEnd,eq,show a+(b-a)=b by omega,↓reduceIte,
      Bool.false_eq_true] at hp
    exact hp
  · rename_i h
    have eq : span t b (a-b) = dim t a b := by unfold span dim; split <;> omega
    have hp := prev t b (a-b) true k (by rw [eq]; cases r <;> simp [rank] <;> omega)
    simp only [RowOK,lowerEnd,otherEnd,eq,show b+(a-b)=a by omega,↓reduceIte] at hp
    exact hp

def glue (i x y : Nat) :=
  if x=0 then 0 else if y=0 then 0 else ((x-1) ||| ((y-1) <<< i))+1

theorem front_ok (h : Certifies q 0 i a b tag x) (g : Certifies q t m a d .free y) :
    Certifies q t (i+m) a (d+i) tag (glue i x y) := by
  unfold glue
  split
  · exact noneOK
  split
  · exact noneOK
  rename_i hx hy
  intro _
  exact (h hx).front (g hy)

theorem tail_ok (h : Certifies q 0 i a b .free x) (g : Certifies q t m d a tag y)
    (w : tag.both = true) :
    Certifies q t (i+m) (d+i) a (tag.move i) (glue i x y) := by
  unfold glue
  split
  · exact noneOK
  split
  · exact noneOK
  rename_i hx hy
  intro _
  exact (h hx).tail (g hy) w

def cutCore (B : Book) (q t n u d : Nat) (r : Bool) (k j h : Nat) : Nat :=
  let i := u+j+1
  let m := dim t u h
  if (i+m == n) && (h+i == u+d) && (i < n) && (m < n) then
    if r then
      if (which h k).both && decide ((which h k).move i = which (u+d) k) then
        glue i (readPair B q 0 u j 0) (readPair B q t h u k)
      else 0
    else glue i (readPair B q 0 u j k) (readPair B q t u h 0)
  else 0

theorem cut_ok (prev : Earlier B q n r) (u d k j h : Nat) :
    Certifies q t n (lowerEnd u d r) (otherEnd u d r) (which (lowerEnd u d r) k)
      (cutCore B q t n u d r k j h) := by
  unfold cutCore
  dsimp only
  split
  · rename_i test
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at test
    obtain ⟨⟨⟨len,ends⟩,hi⟩,hm⟩ := test
    have hs : dim 0 u j < n := hi
    have aux : dim t h u = dim t u h := by unfold dim; rw [Nat.add_comm h u]
    split
    · rename_i yes
      split
      · rename_i chosen
        simp only [Bool.and_eq_true,decide_eq_true_eq] at chosen
        have left := read_ok (k:=0) prev hs
        have right := read_ok (k:=k) (a:=h) (b:=u) (t:=t) prev (by rw [aux]; exact hm)
        rw [aux] at right
        have ok := tail_ok left right chosen.1
        change Certifies q t (u+j+1+dim t u h) (h+(u+j+1)) u
          ((which h k).move (u+j+1)) _ at ok
        rw [chosen.2,len,ends] at ok
        simp only [lowerEnd,otherEnd,yes,↓reduceIte]
        exact ok
      · exact noneOK
    · rename_i no
      have left := read_ok (k:=k) prev hs
      have right := read_ok (k:=0) prev hm
      have ok := front_ok left right
      change Certifies q t (u+j+1+dim t u h) u (h+(u+j+1)) (which u k) _ at ok
      rw [len,ends] at ok
      simp only [lowerEnd,otherEnd,no]
      exact ok
  · exact noneOK

end Graham.Pent.BookProof
