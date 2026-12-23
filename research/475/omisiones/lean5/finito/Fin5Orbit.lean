import Fin5Rows
import Fin5Packed

/-! A zero tag invokes the opposite-pair theorem. A tag strictly between 0 and p
certifies a smaller anchored image. Other tags supply explicit words in base p.
Decreasing weight, not an asserted orbit count, justifies removal of duplicates. -/
namespace Graham.Fin5
variable {p a t : Nat} {C : List Int} {V : List Nat}

def weight (C : List Int) : Nat := (C.map (fun x => 2^x.toNat)).sum

def score (V : List Nat) := (V.map (fun x => 2^x)).sum

def rowOK (p : Nat) (V : List Nat) (t : Nat) : Bool :=
  if t = 0 then V.any (fun x => V.contains (p-x))
  else if t < p then
    let D := V.map (fun x => (t*x)%p)
    D.contains 1 && decide (score D < score V)
  else packed p V t

theorem score_eq (V : List Nat) : weight (V.map Int.ofNat) = score V := by
  unfold weight score
  rw [List.map_map]
  rfl

theorem pair_ok (can : Canonical p (V.map Int.ofNat)) (len : V.length = 5)
    (pair : V.any (fun x => V.contains (p-x)) = true) :
    (Mirror.loose p (V.map Int.ofNat)).length ≤ 4 := by
  obtain ⟨x,hx,neg⟩ := List.any_eq_true.mp pair
  have present : Int.ofNat x ∈ V.map Int.ofNat := List.mem_map.mpr ⟨x,hx,rfl⟩
  have lt : (x:Int) < p := (can.2 _ present).2
  have opp : (p:Int) - Int.ofNat x ∈ V.map Int.ofNat :=
    List.mem_map.mpr ⟨_,List.contains_iff_mem.mp neg,Int.natCast_sub (by omega)⟩
  have nd : (Mirror.loose p (V.map Int.ofNat)).Nodup := List.Pairwise.filter _ can.1
  have sub : Mirror.loose p (V.map Int.ofNat) ⊆ (V.map Int.ofNat).erase (Int.ofNat x) := by
    intro y hy
    obtain ⟨m,n⟩ := (Mirror.loose_mem _ _ _).mp hy
    exact can.1.mem_erase_iff.mpr ⟨fun e => n (e.symm ▸ opp),m⟩
  have h := nd.length_le_of_subset sub
  rw [List.length_erase_of_mem present,List.length_map,len] at h
  exact h

theorem down_ok (down : (V.map (fun x => (t*x)%p)).contains 1 = true ∧
    score (V.map (fun x => (t*x)%p)) < score V) :
    1 ∈ (V.map Int.ofNat).map (scale p t) ∧
    weight ((V.map Int.ofNat).map (scale p t)) < weight (V.map Int.ofNat) := by
  have eq : (V.map (fun x => (t*x)%p)).map Int.ofNat =
      (V.map Int.ofNat).map (scale p t) := by
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro x _
    exact (Int.natCast_emod (t*x) p).trans (congrArg (fun z : Int => z % (p:Int))
      (Int.natCast_mul t x))
  rw [←eq,score_eq,score_eq]
  exact ⟨List.mem_map.mpr ⟨1,List.contains_iff_mem.mp down.1,rfl⟩,down.2⟩

def verify (p : Nat) : List (List Nat) → List Nat → Bool
  | [], [] => true
  | V::vs, t::ts => rowOK p V t && verify p vs ts
  | _, _ => false

def Covered (p : Nat) : Prop :=
  ∀ a ∈ above p 1, ∀ V ∈ rows p a, ∃ t, rowOK p V t = true

theorem verify_mem {vs : List (List Nat)} {ts : List Nat} (ok : verify p vs ts = true)
    (mem : V ∈ vs) : ∃ t, rowOK p V t = true := by
  induction vs generalizing ts with
  | nil => contradiction
  | cons v vs ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      rw [verify,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp mem with rfl | m
      · exact ⟨_,ok.1⟩
      · exact ih ok.2 m

theorem scaled_sum {k : Nat} (h : modulo p C.sum = 0) :
    modulo p (C.map (scale p k)).sum = 0 := by
  rw [←scale_sum]
  have z : modulo p C.sum = modulo p 0 := by simp [h,show modulo p 0 = 0 by simp [modulo]]
  exact (scale_eq z k).trans (scale_zero p k)

theorem anchored (pr : IsPrime p) (cover : Covered p)
    (canonical : Canonical p C) (len : C.length = 5)
    (zero : modulo p C.sum = 0) (anchor : 1 ∈ C) : GrahamFor p C := by
  by_cases small : p ≤ 7
  · exact Mirror.trivial_end canonical (by omega)
  generalize he : weight C = n
  induction n using Nat.strongRecOn generalizing C with
  | ind n ih =>
    obtain ⟨a,ha,V,mem,perm⟩ := arranged canonical len zero anchor
    have can := Mirror.reorder canonical perm
    have vlen : V.length = 5 := by simpa using perm.length_eq.trans len
    obtain ⟨t,check⟩ := cover a ha V mem
    apply GrahamFor.congr _ perm
    unfold rowOK at check
    split at check
    · exact four_loose pr can (pair_ok can vlen check)
    · rename_i nz
      split at check
      · rename_i lt
        simp only [Bool.and_eq_true,decide_eq_true_eq] at check
        have check := down_ok check
        have co := pr.coprime (a:=t) (by omega) lt
        have eq : weight (V.map Int.ofNat) = n := (sum_perm (perm.map _)).trans he
        rw [eq] at check
        apply unscale _ pr co
        apply ih _ check.2 (can.scaled (by omega) co) _ _ check.1 rfl
        · rw [List.length_map,perm.length_eq,len]
        · apply scaled_sum
          rw [int_sum_perm perm,zero]
      · exact packed_ok (by omega) can vlen check

theorem zero_case (pr : IsPrime p) (cover : Covered p) : ZeroCase p 5 := by
  intro C canon len zero
  have hp := pr.1
  have some_x : ∃ x, x ∈ C := by
    cases C with
    | nil => contradiction
    | cons x _ => exact ⟨x,List.mem_cons_self⟩
  obtain ⟨x,mem⟩ := some_x
  have bounds := canon.2 x mem
  have nz : modulo p x ≠ 0 := by rw [normal (by omega)]; omega
  obtain ⟨k,co,one⟩ := Mirror.normalize pr nz
  apply unscale _ pr co
  exact anchored pr cover (canon.scaled (by omega) co) (by simpa using len)
    (scaled_sum zero) (List.mem_map.mpr ⟨x,mem,one⟩)

theorem from_cover (pr : IsPrime p) (cover : Covered p) (canon : Canonical p C)
    (len : C.length = 5) : GrahamFor p C := by
  by_cases small : p ≤ 7
  · exact Mirror.trivial_end canon (by omega)
  apply reduce_to_zero pr (odd_prime pr (by omega)) canon (by omega) (by omega)
  rw [len]
  exact zero_case pr cover

#print axioms from_cover
end Graham.Fin5
