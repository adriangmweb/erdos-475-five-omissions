import PentGoal

/-!
A range permutation is certified by length and coverage. Coverage uses a
single natural number, since the seeds have at most 47 possible labels.
No upper bound on the number of bits is needed in the proof.
-/
namespace Graham.Pent
open Mirror

variable {a b i j n q : Nat} {e v : List Nat}

def seedBits : List Nat → Nat
 | [] => 0
 | x::xs => (1 <<< x) ||| seedBits xs

theorem seedBits_mem (v : List Nat) (i : Nat) :
    (seedBits v).testBit i = true ↔ i ∈ v := by
  induction v with
  | nil => simp [seedBits]
  | cons a t ih =>
    simp only [seedBits,Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,
      Nat.testBit_two_pow,decide_eq_true_eq,List.mem_cons,ih]
    simp only [eq_comm (a:=a) (b:=i)]

theorem seedBits_perm (length : v.length = n)
    (full : seedBits v = (1 <<< n)-1) : v.Perm (List.range n) := by
  apply List.Perm.symm
  apply perm_by_size List.nodup_range (by simp [length])
  intro x hx
  rw [←seedBits_mem,full,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact List.mem_range.mp hx

/-- Absolute index of the smaller edge in a pair, in either traversal order. -/
def seedTouch (q i : Nat) : Option Nat → Nat
 | none => 0
 | some j => if i+q == j then 1 <<< i else if j+q == i then 1 <<< j else 0

theorem seedTouch_hit (q a b i : Nat) :
    (seedTouch q a (some b)).testBit i = true ↔
      (i=a ∧ i+q=b) ∨ (i=b ∧ i+q=a) := by
  simp only [seedTouch]
  split
  · rename_i h
    rw [beq_iff_eq] at h
    rw [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq]
    omega
  split
  · rename_i h u
    rw [beq_iff_eq] at u h
    rw [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq]
    omega
  rename_i h u
  rw [beq_iff_eq] at h u
  simp only [Nat.zero_testBit,Bool.false_eq_true]
  grind only

theorem seedTouch_cons {mask : Nat}
    (prev : ∀ i, mask.testBit i = true ↔ Adj i (i+q) e) (a i : Nat) :
    ((seedTouch q a e.head?) ||| mask).testBit i = true ↔ Adj i (i+q) (a::e) := by
  rw [Nat.testBit_or,Bool.or_eq_true,prev]
  unfold Adj
  rw [run_cons (a:=a) (x:=i) (l:=e),run_cons (a:=a) (x:=i+q) (l:=e)]
  cases e with
  | nil => simp [seedTouch]
  | cons b f =>
    simp only [List.head?_cons,seedTouch_hit,List.cons.injEq,exists_and_left,exists_eq']
    grind only

/-- Counts, endpoints and bitmaps are computed in one fold. The count is
the number of edges. Empty edge lists have no first index. -/
structure SeedTrace where
  size : Nat
  labels : Nat
  indices : Nat
  first : Option Nat
  hits : Nat
  ok : Bool

def seedScan (q b : Nat) : Nat → List Nat → SeedTrace
 | a, [] => ⟨0, 1 <<< a, 0, none, 0, a == b⟩
 | a, c::v =>
   let s := seedScan q b c v
   let j := (a+c) >>> 1
   ⟨s.size+1, (1 <<< a) ||| s.labels, (1 <<< j) ||| s.indices, some j,
    seedTouch q j s.first ||| s.hits, ((a+c)%2 == 1) && s.ok⟩

theorem seedScan_ok (h : (seedScan q b a v).ok = true) :
    ∃ e, Cable a b (a::v) e ∧
      (seedScan q b a v).size = v.length ∧ e.length = v.length ∧
      (seedScan q b a v).labels = seedBits (a::v) ∧
      (seedScan q b a v).indices = seedBits e ∧
      (seedScan q b a v).first = e.head? ∧
      ∀ i, (seedScan q b a v).hits.testBit i = true ↔ Adj i (i+q) e := by
  induction v generalizing a with
  | nil =>
    simp only [seedScan,beq_iff_eq] at h
    subst b
    refine ⟨[],.one _,rfl,rfl,?_,rfl,rfl,?_⟩
    · simp [seedScan,seedBits]
    · intro i
      have empty (x y : Nat) : ¬ Run x y [] := by
        rintro ⟨u,v,h⟩
        simp at h
      simp [seedScan,Adj,empty]
  | cons c t ih =>
    simp only [seedScan,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨e,walk,size,len,labels,indices,first,hits⟩ := ih h.2
    have odd : a+c=2*((a+c) >>> 1)+1 := by
      rw [Nat.shiftRight_eq_div_pow]
      omega
    refine ⟨_,.step odd walk,?_,?_,?_,?_,?_,?_⟩
    · simp only [seedScan,List.length_cons,size]
    · simp only [List.length_cons,len]
    · simp only [seedScan,labels,seedBits]
    · simp only [seedScan,indices,seedBits]
    · simp only [seedScan,List.head?_cons]
    · intro i
      simp only [seedScan,first]
      exact seedTouch_cons hits _ _

end Graham.Pent
