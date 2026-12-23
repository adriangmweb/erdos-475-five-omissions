import PentSieve
import Escala

namespace Graham.Pent.Meter
variable {p d n : Nat} {s : Sieve}

theorem mem_pool (pr : IsPrime p) (lo : 509 < p) (hi : p < 22490) : p ∈ pool := by
  refine List.mem_filter.mpr ⟨List.mem_range'_1.mpr (by omega),?_⟩
  unfold probable
  simp only [Bool.not_eq_true',Bool.eq_false_iff]
  intro bad
  obtain ⟨i,hi,div⟩ := List.any_eq_true.mp bad
  have := List.mem_range'_1.mp hi
  have := pr.2 i (Nat.dvd_of_mod_eq_zero (eq_of_beq div))
  omega

private def write (p : Nat) (w : Sieve) (i : Nat) := w.modify (p*i) (p :: ·)

private theorem writes_size (k : Nat) (L : List Nat) (w : Sieve) :
    (L.foldl (write k) w).size = w.size := by
  induction L generalizing w with
  | nil => rfl
  | cons h t ih => rw [List.foldl_cons,ih,write,Array.size_modify]

private theorem writes_keep (k : Nat) (L : List Nat) (h : p ∈ s[d]?.getD []) :
    p ∈ (L.foldl (write k) s)[d]?.getD [] := by
  induction L generalizing s with
  | nil => exact h
  | cons i t ih =>
    rw [List.foldl_cons]
    apply ih
    rw [write,Array.getElem?_modify]
    split
    · cases e : s[d]? <;> simp [e] at h ⊢
      exact Or.inr h
    · exact h

theorem mark_size (k : Nat) (w : Sieve) : (mark k w).size = w.size :=
  writes_size _ _ _

theorem mark_hit (pos : 0 < p) (hd : 0 < d) (bd : d < s.size) (div : p ∣ d) :
    p ∈ (mark p s)[d]?.getD [] := by
  have mem : d/p ∈ List.range' 1 ((s.size-1)/p) := by
    refine List.mem_range'_1.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd div) pos,?_⟩
    have := Nat.div_le_div_right (c:=p) (show d ≤ s.size-1 by omega)
    omega
  obtain ⟨l,r,h⟩ := List.mem_iff_append.mp mem
  change p ∈ ((List.range' 1 ((s.size-1)/p)).foldl (write p) s)[d]?.getD []
  rw [h,List.foldl_append,List.foldl_cons]
  apply writes_keep
  have lt : d < (l.foldl (write p) s).size := by rwa [writes_size]
  simp [write,Array.getElem?_modify,Nat.mul_div_cancel' div,Array.getElem?_eq_getElem lt]

private theorem marks_size (L : List Nat) (w : Sieve) :
    (L.foldl (fun u k => mark k u) w).size = w.size := by
  induction L generalizing w with
  | nil => rfl
  | cons h t ih => rw [List.foldl_cons,ih,mark_size]

private theorem marks_keep (L : List Nat) (h : p ∈ s[d]?.getD []) :
    p ∈ (L.foldl (fun u k => mark k u) s)[d]?.getD [] := by
  induction L generalizing s with
  | nil => exact h
  | cons i t ih => exact ih (s:=mark i s) (writes_keep i _ h)

theorem sieve_hit (hp : p ∈ pool) (hd : 0 < d) (bd : d < (sieve n).size)
    (div : p ∣ d) : p ∈ (sieve n)[d]?.getD [] := by
  have pos := (List.mem_range'_1.mp (List.mem_filter.mp hp).1).1
  obtain ⟨l,r,h⟩ := List.mem_iff_append.mp hp
  unfold sieve at *
  rw [h,List.foldl_append,List.foldl_cons]
  apply marks_keep
  apply mark_hit (by omega) hd _ div
  rwa [marks_size,←marks_size pool]

theorem divisor_ok (hp : p ∈ pool) {F : Nat → Bool}
    (checked : eachDivisor (sieve n) d F = true) (div : p ∣ d) : F p = true := by
  simp only [eachDivisor,Bool.and_eq_true,decide_eq_true_eq] at checked
  exact List.all_eq_true.mp checked.2 _ (sieve_hit hp checked.1.1 checked.1.2 div)

#print axioms divisor_ok
end Graham.Pent.Meter
