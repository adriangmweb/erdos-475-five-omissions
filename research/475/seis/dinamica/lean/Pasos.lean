import Cortas
namespace Graham

def signs (m : Nat) : List Int :=
  (List.range' 1 m).map Int.ofNat ++ (List.range' 1 m).map negStep
def axis (n : Nat) := (odds n).map negStep ++ (List.range' 1 n).map bigStep
def opp (x : Int) := -x
def gaps (M N : List Nat) := M.map Int.ofNat ++ N.map negStep
def double (x : Int) := 2*x

theorem map_injective {α β : Type} {s : List α} (d : s.Nodup) {f : α → β}
    (inj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) : (s.map f).Nodup := by
  induction s with
  | nil => simp
  | cons a t ih =>
    obtain ⟨avoid,du⟩ := List.nodup_cons.mp d
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih du (fun x hx y hy => inj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    intro mem
    obtain ⟨j,hj,h⟩ := List.mem_map.mp mem
    have := inj j (List.mem_cons_of_mem _ hj) a List.mem_cons_self h
    exact avoid (this ▸ hj)

theorem perm_by_size {α : Type} [BEq α] [LawfulBEq α] {s t : List α} (simple : s.Nodup)
    (len : s.length = t.length) (subset : ∀ x ∈ s, x ∈ t) : s.Perm t := by
  induction s generalizing t with
  | nil =>
    have : t = [] := List.eq_nil_of_length_eq_zero len.symm
    rw [this]
  | cons a l ih =>
    have hit := subset a List.mem_cons_self
    have ⟨skip,nod⟩ := List.nodup_cons.mp simple
    have short : l.length = (t.erase a).length := by
      rw [List.length_erase_of_mem hit,←len,List.length_cons]
      omega
    have sub : ∀ x ∈ l, x ∈ t.erase a := by
      intro x hx
      have ne : x ≠ a := fun e => skip (e ▸ hx)
      exact (List.mem_erase_of_ne ne).mpr (subset x (List.mem_cons_of_mem _ hx))
    exact ((ih nod short sub).cons a).trans (List.perm_cons_erase hit).symm

theorem restore {M : List Nat} {n : Nat} (simple : M.Nodup)
    (bounds : ∀ c ∈ M, 0 < c ∧ c ≤ n) :
    (steps n M ++ M.map bigStep).Perm (axis n) := by
  let k := List.range' 1 n
  let omitted := k.filter (fun x => !ordinary M x)
  have matchMem : ∀ x, x ∈ M ↔ x ∈ omitted := by
    intro x
    unfold omitted k
    rw [List.mem_filter,List.mem_range'_1]
    constructor
    · intro mx
      have := bounds x mx
      exact ⟨by omega,by simp [ordinary,mx]⟩
    · rintro ⟨r,h⟩
      have ne : x ≠ 0 := by omega
      simpa [ordinary,ne] using h
  have nod : omitted.Nodup := List.Pairwise.filter _ (List.nodup_range' _)
  have perm : M.Perm omitted := by
    rw [List.perm_iff_count]
    intro x
    by_cases h : x ∈ M
    · rw [nodup_count simple h,nodup_count nod ((matchMem x).mp h)]
    · rw [List.count_eq_zero_of_not_mem h,List.count_eq_zero_of_not_mem (mt (matchMem x).mpr h)]
  have split := List.filter_append_perm (ordinary M) k
  have all := (((List.Perm.refl _).append perm).trans split).map bigStep
  have eq : List.range (n+1) = 0 :: k := by
    rw [List.range_eq_range',List.range'_succ]
  unfold steps axis evens
  rw [eq,List.filter_cons]
  rw [List.map_append] at all
  have no : ordinary M 0 = false := by simp [ordinary]
  rw [no]
  simp only [Bool.false_eq_true,↓reduceIte,List.append_assoc]
  exact all.append_left _

theorem axis_succ (n : Nat) :
    (axis (n+1)).Perm (axis n ++ [-(2*(n:Int)+1),2*(n:Int)+2]) := by
  have eq : odds (n+1) = odds n ++ [2*n+1] := by simp [odds,List.range_succ]
  unfold axis
  rw [eq,List.range'_concat,List.map_append,List.map_append,List.perm_iff_count]
  intro j
  have a : negStep (2*n+1) = -(2*(n:Int)+1) := by simp [negStep]
  have b : bigStep (1+1*n) = 2*(n:Int)+2 := by simp [bigStep]; omega
  simp only [List.count_append,List.map_cons,List.map_nil,a,b]
  rw [show [-(2*(n:Int)+1),2*(n:Int)+2] = [-(2*(n:Int)+1)] ++ [2*(n:Int)+2] from rfl,
    List.count_append]
  omega

theorem signs_succ (m : Nat) :
    (signs (m+1)).Perm (signs m ++ [(m:Int)+1,-((m:Int)+1)]) := by
  unfold signs
  rw [List.range'_concat,List.map_append,List.map_append,List.perm_iff_count]
  intro j
  have a : Int.ofNat (1+1*m) = (m:Int)+1 := by change ((1+1*m:Nat):Int) = _; omega
  have b : negStep (1+1*m) = -((m:Int)+1) := by unfold negStep; omega
  simp only [List.count_append,List.map_cons,List.map_nil,a,b]
  rw [show [(m:Int)+1,-((m:Int)+1)] = [(m:Int)+1] ++ [-((m:Int)+1)] from rfl,List.count_append]
  omega

theorem axis_even (n : Nat) : (axis n ++ (axis n).map opp).Perm (signs (2*n)) := by
  induction n with
  | zero => exact List.Perm.refl []
  | succ n ih =>
    rw [Nat.mul_add,Nat.mul_one]
    have a := (axis_succ n).append ((axis_succ n).map opp)
    have b := (signs_succ (2*n+1)).trans ((signs_succ (2*n)).append_right _)
    refine a.trans (List.Perm.trans ?_ b.symm)
    rw [List.map_append,List.perm_iff_count]
    intro j
    have ct := List.perm_iff_count.mp ih j
    have eq : ((2*n+1:Nat):Int)+1 = 2*(n:Int)+2 := by omega
    simp only [List.count_append,List.map_cons,List.map_nil,List.count_cons,List.count_nil,
      eq,show ((2*n:Nat):Int) = 2*(n:Int) by omega,opp,Int.neg_neg] at ct ⊢
    omega

end Graham
