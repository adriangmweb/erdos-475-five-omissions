import Fin5Word

/-! Mark all steps in the lower p bits and all nonempty prefixes in the
upper p bits. Complete the latter with six supplied residues. Coverage of both
strips forces permutations because their lengths are already known. -/
namespace Graham.Fin5
variable {p n t m s i o : Nat} {C W : List Nat}

def side (o : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => 2^(o+x) ||| side o xs

def mark (p : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0,_,_,m => m
  | n+1,t,s,m =>
    let x := t%p
    let u := s+x
    mark p n (t/p) u (m ||| (2^x) ||| (2^(p+u%p)))

def packed (p : Nat) (C : List Nat) (t : Nat) : Bool :=
  let pad := decode p 6 (t / p^(p-6))
  mark p (p-6) t 0 (1 ||| side 0 C ||| side p pad) == 2^(2*p)-1

theorem side_mem (h : (side o C).testBit i = true) : ∃ x ∈ C, o+x=i := by
  induction C with
  | nil => simp [side] at h
  | cons x xs ih =>
    rw [side,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at h
    rcases h with e|tail
    · exact ⟨_,List.mem_cons_self,e⟩
    obtain ⟨v,hv,e⟩ := ih tail
    exact ⟨v,List.mem_cons_of_mem _ hv,e⟩

theorem mark_mem (h : (mark p n t s m).testBit i = true) :
    m.testBit i = true ∨ i ∈ decode p n t ∨
    ∃ x ∈ prefixes p s (decode p n t), p+x=i := by
  induction n generalizing t s m with
  | zero => exact Or.inl h
  | succ n ih =>
    rw [mark] at h
    obtain prev|tail|⟨x,hx,e⟩ := ih h
    · simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at prev
      rcases prev with (old|step)|visit
      · exact Or.inl old
      · exact Or.inr (Or.inl (by rw [decode,List.mem_cons]; exact Or.inl step.symm))
      · rw [decode,prefixes]
        exact Or.inr (Or.inr ⟨_,List.mem_cons_self,visit⟩)
    · rw [decode]
      exact Or.inr (Or.inl (List.mem_cons_of_mem _ tail))
    · rw [decode,prefixes]
      exact Or.inr (Or.inr ⟨x,List.mem_cons_of_mem _ hx,e⟩)

theorem covered_bit (ok : packed p C t = true) (lo : 0 < i) (hi : i < 2*p) :
    i ∈ decode p (p-6) t ++ C ∨
    ∃ x ∈ prefixes p 0 (decode p (p-6) t) ++ decode p 6 (t / p^(p-6)), p+x=i := by
  simp only [packed,beq_iff_eq] at ok
  have b := congrArg (fun z : Nat => z.testBit i) ok
  simp only [Nat.testBit_two_pow_sub_one,decide_eq_true hi] at b
  obtain prev|step|⟨x,hx,e⟩ := mark_mem b
  · simp only [Nat.testBit_or,Bool.or_eq_true] at prev
    rcases prev with (one|omitted)|extra
    · rw [show (1:Nat)=2^0 by rfl, Nat.testBit_two_pow,decide_eq_true_eq] at one
      omega
    · obtain ⟨x,hx,e⟩ := side_mem omitted
      rw [Nat.zero_add] at e
      exact Or.inl (List.mem_append.mpr (Or.inr (e ▸ hx)))
    · obtain ⟨x,hx,e⟩ := side_mem extra
      exact Or.inr ⟨x,List.mem_append.mpr (Or.inr hx),e⟩
  · exact Or.inl (List.mem_append.mpr (Or.inl step))
  · exact Or.inr ⟨x,List.mem_append.mpr (Or.inl hx),e⟩

theorem decode_len (p n t : Nat) : (decode p n t).length = n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [decode,List.length_cons,ih]

theorem prefix_len (p s : Nat) (W : List Nat) : (prefixes p s W).length = W.length := by
  induction W generalizing s with
  | nil => rfl
  | cons x xs ih => rw [prefixes,List.length_cons,List.length_cons,ih]

theorem packed_ok (bound : 6 ≤ p) (can : Canonical p (C.map Int.ofNat))
    (len : C.length = 5) (ok : packed p C t = true) : GrahamFor p (C.map Int.ofNat) := by
  let W := decode p (p-6) t
  let pad := decode p 6 (t / p^(p-6))
  have steps : (List.range' 1 (p-1)).Perm (W ++ C) := by
    refine perm_by_size (List.nodup_range' _) ?_ ?_
    · rw [List.length_range',List.length_append,decode_len,len]
      omega
    intro x hx
    have := List.mem_range'_1.mp hx
    rcases covered_bit (i:=x) ok (by omega) (by omega) with used|⟨y,_,e⟩
    · exact used
    · omega
  have visits : (List.range p).Perm (prefixes p 0 W ++ pad) := by
    refine perm_by_size List.nodup_range ?_ ?_
    · rw [List.length_range,List.length_append,prefix_len,decode_len,decode_len]
      omega
    intro x hx
    have := List.mem_range.mp hx
    rcases covered_bit (i:=p+x) ok (by omega) (by omega) with used|⟨y,hy,e⟩
    · have h := steps.mem_iff.mpr used
      have := List.mem_range'_1.mp h
      omega
    · rwa [Nat.add_left_cancel e] at hy
  refine ⟨W.map Int.ofNat,?_,?_⟩
  · rw [canonical_mod can,←List.map_append]
    exact steps.symm.map _
  · unfold partials
    have eq := prefixes_ok p 0 W
    simp only [Int.natCast_zero] at eq
    rw [List.map_tail,eq,List.tail_cons]
    have nd := (List.nodup_append.mp (visits.nodup_iff.mp List.nodup_range)).1
    exact map_injective nd (fun _ _ _ _ e => Int.ofNat_inj.mp e)

#print axioms packed_ok
end Graham.Fin5
