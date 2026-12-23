import PentCut

namespace Graham.Pent

def splice (s a b : Nat) :=
  if a=0 then 0 else if b=0 then 0 else ((a-1) ||| ((b-1) <<< s)) + 1

def mix (a b : Nat) :=
  if a=0 then b else if b=0 then a else ((a-1) ||| (b-1)) + 1

def IsSub (a b : Nat) : Prop := a≠0 → b≠0 ∧ ∀ x : Int, Hit a x → Hit b x
def fits (a b : Nat) : Bool := if a=0 then true else decide (b≠0) && ((a-1) &&& (b-1) == a-1)

variable {a b s q t n u d v k l x : Nat} {tag : Tag} {w : Int}

theorem bit_shift (s b : Nat) {w : Int} (pos : 0 ≤ w) :
    (b <<< s).testBit w.toNat = true ↔ 0 ≤ w-s ∧ b.testBit (w-s).toNat = true := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    show (w-s).toNat=w.toNat-s by omega]
  exact and_congr (by omega) Iff.rfl

theorem splice_present : splice s a b ≠ 0 ↔ a≠0 ∧ b≠0 := by
  unfold splice
  split <;> (try split) <;> simp_all

theorem splice_hit :
    Hit (splice s a b) w ↔ a≠0 ∧ b≠0 ∧ (Hit a w ∨ Hit b (w-s)) := by
  rw [Hit,splice_present]
  by_cases z : a=0 ∨ b=0
  · rcases z with z|z <;> simp [z]
  obtain ⟨za,zb⟩ := not_or.mp z
  rw [splice,ite_eq_right za,ite_eq_right zb,Nat.add_sub_cancel,Nat.testBit_or,Bool.or_eq_true]
  simp only [Hit,ne_eq,za,zb,not_false_eq_true,true_and]
  by_cases p : 0 ≤ w
  · rw [bit_shift s _ p]
    simp [p]
  · have ns : ¬0≤w-s := by omega
    simp only [p,ns,false_and,or_self]

theorem mix_present : mix a b ≠ 0 ↔ a≠0 ∨ b≠0 := by
  unfold mix
  split <;> (try split) <;> simp_all

theorem mix_hit : Hit (mix a b) w ↔ Hit a w ∨ Hit b w := by
  unfold mix
  split
  · rename_i h; simp [h,Hit]
  split
  · rename_i h; simp [h,Hit]
  rename_i ha hb
  simp only [Hit,Nat.add_sub_cancel,Nat.testBit_or,Bool.or_eq_true]
  grind

theorem fits_true : fits a b = true ↔ IsSub a b := by
  by_cases z : a=0
  · simp [z,fits,IsSub]
  simp only [fits,ite_eq_right z,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    IsSub]
  constructor
  · rintro ⟨ne,s⟩ _
    refine ⟨ne,fun w h => ⟨ne,h.2.1,?_⟩⟩
    have := congrArg (fun t : Nat => t.testBit w.toNat) s
    simpa only [Nat.testBit_and,h.2.2,Bool.true_and] using this
  · intro s
    obtain ⟨ne,f⟩ := s z
    refine ⟨ne,Nat.eq_of_testBit_eq (fun i => ?_)⟩
    rw [Nat.testBit_and]
    by_cases w : (a-1).testBit i = true
    · have h := (f i ⟨z,by omega,w⟩).2.2
      simpa only [w,Bool.true_and,Int.toNat_natCast] using h
    · simp [Bool.eq_false_iff.mpr w]

def Can (q t n a b : Nat) (k : Tag) (r : Nat) : Prop :=
  r ≠ 0 → Covers q t n a b k (r-1)

theorem Can.mixCode (p : Can q t n u v tag a) (r : Can q t n u v tag b) :
    Can q t n u v tag (mix a b) := by
  unfold mix
  split
  · exact r
  rename_i h
  split
  · exact p
  rename_i j
  intro _
  rw [Nat.add_sub_cancel]
  exact (p h).union (r j)

theorem Can.zero : Can q t n u v tag 0 := fun h => (h rfl).elim

theorem Can.shrink (p : Can q t n u v tag b) (h : IsSub a b) : Can q t n u v tag a := by
  intro nz
  have pos := (h nz).1
  have w := (fits_true.mpr h)
  simp only [fits,ite_eq_right nz,Bool.and_eq_true,beq_iff_eq] at w
  exact (p pos).less w.2

theorem Can.front (p : Can q 0 n u v tag a) (r : Can q t l u k .free b) :
    Can q t (n+l) u (k+n) tag (splice n a b) := by
  intro h
  obtain ⟨i,j⟩ := splice_present.mp h
  rw [splice,ite_eq_right i,ite_eq_right j,Nat.add_sub_cancel]
  exact (p i).front (r j)

theorem Can.tail (p : Can q 0 n u v .free a) (r : Can q t l k u tag b)
    (turn : tag.both = true) :
    Can q t (n+l) (k+n) u (tag.move n) (splice n a b) := by
  intro h
  obtain ⟨i,j⟩ := splice_present.mp h
  rw [splice,ite_eq_right i,ite_eq_right j,Nat.add_sub_cancel]
  exact (p i).tail (r j) turn

#print axioms Can.shrink
end Graham.Pent
