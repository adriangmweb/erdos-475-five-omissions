import PentTarget

namespace Graham.Pent.Targets
variable {q t u d a b i j n δ k : Nat} {tail neg r : Bool} {f : Book}

def deny (q : Nat) (tail : Bool) (δ n a : Nat) :=
  if q=1 then 3 <<< (a-δ-2) else
  if q=2 then 2 ||| (1 <<< (n-(if tail then 4 else 5))) else
  if tail then 3 <<< (n-6) else 0

def mask (q : Nat) (tail : Bool) (δ n a : Nat) :=
  let v := full (capLen q tail n)
  v ^^^ (v &&& deny q tail δ n a)

theorem one_bit (s i : Nat) :
    (1 <<< s : Nat).testBit i = true ↔ i=s := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  rw [show (1:Nat)=full 1 by rfl,bit_full]
  omega

theorem two_bit (s i : Nat) :
    (3 <<< s : Nat).testBit i = true ↔ i=s ∨ i=s+1 := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  rw [show (3:Nat)=full 2 by rfl,bit_full]
  omega

theorem mask_covers (hq : 1≤q ∧ q≤3) (hd : δ≤1) (ha : 5≤a) (hn : 6≤n)
    (hi : Eligible q tail δ n a i) : (mask q tail δ n a).testBit i = true := by
  obtain ⟨len,one,two,three⟩ := hi
  have off : (deny q tail δ n a).testBit i ≠ true := by
    intro hit
    unfold deny at hit
    split at hit
    · rename_i h
      rw [two_bit] at hit
      have := one h
      omega
    split at hit
    · rename_i h
      rw [Nat.testBit_or,Bool.or_eq_true,show (2:Nat)=1 <<< 1 by rfl,one_bit,one_bit] at hit
      have := two h
      cases tail <;> simp only [Bool.false_eq_true,↓reduceIte] at this hit <;> omega
    split at hit
    · rename_i tt
      have := three (by omega) tt
      rw [two_bit] at hit
      omega
    simp at hit
  have positive := (bit_full _ _).mpr len
  simp only [mask,Nat.testBit_xor,Nat.testBit_and,positive,Bool.eq_false_iff.mpr off]
  rfl

def verify (f : Book) (q u d : Nat) (r tail neg : Bool) (δ : Nat) :=
  let a := lowerEnd u d r
  let b := otherEnd u d r
  let t := kind q tail
  if Want q tail δ a b then
    fits (mask q tail δ (span t u d) a + 1) (f q t u d r (role q tail neg δ))
  else true

def Finish (f : Book) (q : Nat) : Prop :=
  ∀ u d r tail neg δ, u≤48 → d≤48 → δ≤1 → verify f q u d r tail neg δ = true

theorem Ends (u d t : Nat) (r : Bool) :
    pairSize t (lowerEnd u d r) (otherEnd u d r)=span t u d := by
  unfold lowerEnd otherEnd pairSize span
  cases r <;> simp only [Bool.false_eq_true,↓reduceIte] <;> split <;> omega

theorem Finish.now (g : Finish f q) (hq : 1≤q ∧ q≤3) (hd : δ≤1)
    (w : Want q tail δ (lowerEnd u d r) (otherEnd u d r)) (neg : Bool) :
    let b := expandRow f q (kind q tail) u d r (role q tail neg δ)
    b≠0 ∧ ∀ i, Eligible q tail δ (span (kind q tail) u d) (lowerEnd u d r) i →
       (b-1).testBit i = true := by
  have v := g (clip u) (clip d) r tail neg δ (clip_data _).2.2 (clip_data _).2.2 hd
  simp only [verify,ite_eq_left (w.short hd)] at v
  obtain ⟨yes,p⟩ := (fits_true.mp v) (Nat.succ_ne_zero _)
  simp only [expandRow,ite_eq_right yes,Nat.add_sub_cancel]
  refine ⟨Nat.succ_ne_zero _,?_⟩
  have en : 0 < u := by
    have := w.enough hd
    cases r <;> simp [lowerEnd,otherEnd] at this <;> omega
  have cw := (w.short hd).enough hd
  have big : 6 ≤ span (kind q tail) (clip u) (clip d) := by
    rw [←Ends _ _ _ r]
    unfold pairSize
    split <;> omega
  intro i hi
  have low := hi.1
  unfold capLen at low
  apply lift_point (fun _ => en) (by split at low <;> omega)
  intro j _ pt
  have h := mask_covers hq hd cw.1 big (hi.short pt hq hd)
  exact (p j ⟨Nat.succ_ne_zero _,Int.natCast_nonneg _,by rwa [Nat.add_sub_cancel,Int.toNat_natCast]⟩).2.2

#print axioms Finish.now
end Graham.Pent.Targets
