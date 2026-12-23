import PentPlane
import PentRaw
import PentNormal

namespace Graham.Pent.Meter
variable {p n count : Nat} {z : V5} {es : Exceptions} {famil : List Rule} {ts : Array V5}

structure Catalogue (p : Nat) (famil : List Rule) (ts : Array V5) (count : Nat) : Prop where
  normal : ∀ {q : Nat} {z u : V5}, Hard p z → q ∈ [1,2,3] → u ∈ rawRows q → u.Kills z p →
    ∃ r ∈ famil, enabled r q = true ∧ r.row.Kills z p
  sorted : ∀ {z : V5} {r : Rule}, Hard p z → r ∈ famil → r.row.Kills z p →
    r.i < count ∧ ∃ v : V5, v.toList.Perm z.toList ∧ (ts[r.i]?.getD default).Kills v p

def occupied (p : Nat) (ts : Array V5) (count i : Nat) : Prop :=
  i < count ∧ ∃ z, Hard p z ∧ (ts[i]?.getD default).Kills z p

theorem Catalogue.occupies (t : Catalogue p famil ts count) {r : Rule}
    (h : Hard p z) (m : r ∈ famil) (e : r.row.Kills z p) : occupied p ts count r.i := by
  obtain ⟨le,v,pr,k⟩ := t.sorted h m e
  exact ⟨le,v,h.perm pr,k⟩

theorem first_nat {P : Nat → Prop} (exists_one : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, P j → i ≤ j := by
  obtain ⟨i,hi⟩ := exists_one
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases prior : ∃ j, j < i ∧ P j
    · obtain ⟨j,lt,h⟩ := prior
      exact ih j lt h
    · exact ⟨i,hi,fun j hj => Nat.le_of_not_gt (fun lt => prior ⟨j,lt,hj⟩)⟩

variable [Fact p.Prime]

theorem catalogue (big : 509 < p) : Catalogue p family types 176 :=
  ⟨fun h a b e => normal_hit big h a b e, fun h m e => sorted_hit big h m e⟩

theorem Catalogue.hit (t : Catalogue p famil ts count) (c : Checked p es) (h : Hard p z) :
    ∃ r ∈ famil, r.row.Kills z p := by
  obtain ⟨q,m,u,v,k⟩ := raw_hit (elementaryPrime p) c.large h.can h.zero h.strong c.sol h.bad
  obtain ⟨r,a,_,b⟩ := t.normal h m v k
  exact ⟨r,a,b⟩

theorem Checked.narrow (c : Checked p es) (h : Hard p z) {i : Nat}
    (ex : (condition i).Kills z p) : ∃ q ∈ options i, ∃ u ∈ rawRows q, u.Kills z p := by
  have pr := elementaryPrime p
  match i with
  | 0 =>
    apply raw_hit5 pr c.large h.can h.zero h.strong c.sol h.bad
    rwa [show 4*z.c+z.a+z.b = (condition 0).dot z by simp [V5.dot,condition]; omega]
  | 1 =>
    apply raw_hit6 pr c.large h.can h.zero h.strong c.sol h.bad
    rwa [show 3*(z.c-z.d)+z.a+z.b = (condition 1).dot z by simp [V5.dot,condition]; omega]
  | i+2 =>
    apply raw_hit7 pr c.large h.can h.zero h.strong c.sol h.bad
    rwa [show z.c-6*(z.a+z.b) = (condition (i+2)).dot z by simp [V5.dot,condition]; omega]

theorem Catalogue.least (t : Catalogue p famil ts count) (c : Checked p es) (h : Hard p z)
    {i : Nat} (least : ∀ j, occupied p ts count j → i ≤ j) :
    Requirements p z (earlier famil i) (current famil i) := by
  constructor
  · intro j _
    have w := h.perm (pair_perm j _)
    obtain ⟨r,m,e⟩ := t.hit c w
    exact ⟨r,List.mem_filter.mpr ⟨m,decide_eq_true (least r.i (t.occupies w m e))⟩,e⟩
  · intro j _ r m e
    obtain ⟨rmem,small⟩ := List.mem_filter.mp m
    exact Nat.not_lt_of_le (least r.i
      (t.occupies (h.perm (pair_perm j _)) rmem e)) (of_decide_eq_true small)
  · intro j k a ex
    have w := h.perm (turn_perm j k _)
    rw [V5.Kills,dot_turn] at ex
    obtain ⟨q,qm,u,m,e⟩ := c.narrow w (i:=a) ex
    have q0 : q ∈ [1,2,3] := by
      unfold options at qm
      split at qm <;> simp at qm ⊢ <;> omega
    obtain ⟨r,rr,flag,kill⟩ := t.normal w q0 m e
    refine ⟨r,List.mem_filter.mpr ⟨rr,decide_eq_true (least _ (t.occupies w rr kill))⟩,
      List.any_eq_true.mpr ⟨q,qm,flag⟩,?_⟩
    rwa [V5.Kills,dot_turn]

theorem no_counterexample (t : Catalogue p famil ts count) (c : Checked p es)
    (ok : batch es famil ts n 0 count = true) (h : Hard p z) : False := by
  obtain ⟨r,m,e⟩ := t.hit c h
  obtain ⟨i,⟨lt,w,d,k⟩,least⟩ := first_nat
    (P:=occupied p ts count) ⟨r.i,t.occupies h m e⟩
  have mem : i ∈ List.range' 0 count := List.mem_range'_1.mpr (by omega)
  exact c.typeAt d (t.least c d least) k (n:=n) (List.all_eq_true.mp ok i mem)

#print axioms no_counterexample
#print axioms catalogue
end Graham.Pent.Meter
