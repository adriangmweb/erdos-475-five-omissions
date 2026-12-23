import PentSeedBits

/-!
Verification of one candidate vertex list. The result can be reused for
several tags. In both `near` and the mask the indices are absolute.
-/
namespace Graham.Pent
open Mirror

variable {q t n a b : Nat} {k : Tag} {mask : Nat} {V : List Nat}

/-- Summing the endpoint equations suggests this missing vertex for D.
The verifier checks the completed permutation directly, so soundness
does not depend on the derivation of the formula. -/
def seedHole (t n a b : Nat) : Nat := (3*n+1-(2*t+a+b))/2

def seedFits (q t n a b : Nat) (s : SeedTrace) : Bool :=
  if t = 0 then
    (n == a+b+1) && (s.labels == (1 <<< n)-1) && (s.indices == (1 <<< (n-1))-1)
  else
    (q == t) && ((t == 2) || (t == 3)) && (t.ble n) &&
    (((1 <<< seedHole t n a b) ||| s.labels) == (1 <<< (n+1))-1) &&
    (((1 <<< (n-t)) ||| s.indices) == (1 <<< n)-1)

structure SeedRow where
  first : Option Nat
  mask : Nat
  deriving Repr, DecidableEq

/-- Check the shape once, before imposing a tag. -/
def seedRaw (q t n a b : Nat) : List Nat → Option SeedRow
 | [] => none
 | x::v =>
   let s := seedScan q b x v
   if (x == a) && s.ok && (s.size+1 == n) && seedFits q t n a b s
   then some ⟨s.first,s.hits⟩ else none

theorem seedRaw_good {row : SeedRow} (h : seedRaw q t n a b V = some row) :
    ∃ e, Shape t n a b e ∧ row.first = e.head? ∧
      ∀ i, row.mask.testBit i = true ↔ Adj i (i+q) e := by
  cases V with
  | nil => simp [seedRaw] at h
  | cons x v =>
    simp only [seedRaw] at h
    split at h
    · rename_i cond
      simp only [Bool.and_eq_true,beq_iff_eq] at cond
      obtain ⟨⟨⟨rfl,ok⟩,count⟩,fits⟩ := cond
      cases Option.some.inj h
      obtain ⟨e,walk,size,len,labels,indices,first,hits⟩ := seedScan_ok ok
      refine ⟨e,?_,first,hits⟩
      rw [size] at count
      by_cases ht : t = 0
      · simp only [seedFits,ite_eq_left ht,Bool.and_eq_true,beq_iff_eq,labels,indices] at fits
        obtain ⟨⟨dims,vertices⟩,edges⟩ := fits
        rw [Shape,ite_eq_left ht]
        refine ⟨dims,_,walk,?_,?_⟩
        · rw [←dims]
          exact seedBits_perm count vertices
        · have de : n-1 = x+b := by omega
          rw [←de]
          exact seedBits_perm (by omega) edges
      · simp only [seedFits,ite_eq_right ht,Bool.and_eq_true,beq_iff_eq,Nat.ble_eq,
          labels,indices] at fits
        obtain ⟨⟨⟨_,bound⟩,vertices⟩,edges⟩ := fits
        have vp : (seedHole t n x b :: x::v).Perm (List.range (n+1)) :=
          seedBits_perm (by simp [count]) vertices
        rw [Shape,ite_eq_right ht]
        refine ⟨_,walk,(List.nodup_cons.mp (vp.nodup_iff.mpr List.nodup_range)).2,
          ?_,seedBits_perm (by simp [len,count]) edges,bound⟩
        intro j hj
        exact Nat.le_of_lt_succ (List.mem_range.mp (vp.mem_iff.mp (List.mem_cons_of_mem _ hj)))
    · contradiction

def seedAccept (row : SeedRow) : Tag → Bool
 | .free => true
 | .first i => row.first == some i
 | .near i => row.mask.testBit i

/-- A valid witness, even one with no optional adjacent pairs, gives
`some mask`. Failure to meet the shape or tag gives `none`. -/
def seedMask (q t n a b : Nat) (k : Tag) (V : List Nat) : Option Nat :=
  match seedRaw q t n a b V with
  | none => none
  | some row => if seedAccept row k then some row.mask else none

theorem seed_evidence (h : seedMask q t n a b k V = some mask) :
    ∃ e, Shape t n a b e ∧ Mark q k e ∧
      ∀ i, mask.testBit i = true ↔ Adj i (i+q) e := by
  unfold seedMask at h
  cases eq : seedRaw q t n a b V with
  | none => simp [eq] at h
  | some row =>
    simp only [eq] at h
    split at h
    · rename_i ok
      cases Option.some.inj h
      obtain ⟨e,sh,first,hits⟩ := seedRaw_good eq
      refine ⟨e,sh,?_,hits⟩
      cases k with
      | free => trivial
      | near i => exact (hits i).mp ok
      | first i =>
        simp only [seedAccept,beq_iff_eq,first] at ok
        cases e with
        | nil => contradiction
        | cons j v =>
          simp only [List.head?_cons,Option.some.injEq] at ok
          exact ⟨v,by rw [ok]⟩
    · contradiction

theorem seedMask_good (h : seedMask q t n a b k V = some mask) :
    Covers q t n a b k mask := by
  obtain ⟨e,sh,mk,hits⟩ := seed_evidence h
  exact ⟨⟨e,sh,mk⟩,fun i hi => ⟨e,sh,mk,(hits i).mp hi⟩⟩

/-- Reuse one verified row for any number of accepted tags. -/
theorem seedRow_good {row : SeedRow} (h : seedRaw q t n a b V = some row)
    (accept : seedAccept row k = true) : Covers q t n a b k row.mask := by
  apply seedMask_good (V := V)
  simp only [seedMask,h,accept,ite_true]

/-- Check any requested subset of the available pairs. -/
def seedCheck (q t n a b : Nat) (k : Tag) (mask : Nat) (V : List Nat) : Bool :=
  match seedMask q t n a b k V with
  | none => false
  | some actual => (mask &&& actual) == mask

theorem seed_good (h : seedCheck q t n a b k mask V = true) :
    Covers q t n a b k mask := by
  unfold seedCheck at h
  cases eq : seedMask q t n a b k V with
  | none => simp [eq] at h
  | some actual =>
    simp only [eq,beq_iff_eq] at h
    obtain ⟨exists_mark,adj⟩ := seedMask_good eq
    refine ⟨exists_mark,fun i hi => adj i ?_⟩
    have test := congrArg (fun w : Nat => w.testBit i) h
    simpa only [Nat.testBit_and,hi,Bool.true_and] using test

end Graham.Pent
