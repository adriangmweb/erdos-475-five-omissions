import Enunciado
import Prefijos
import Uniforme

namespace Graham.Bridge
open Erdos475
variable {p : ℕ} [NeZero p] {x : ℤ}

def rep (z : ZMod p) : ℤ := z.val

theorem rep_inj : Function.Injective (rep (p:=p)) := by
  intro u v e
  apply ZMod.val_injective p
  exact Int.ofNat_inj.mp e

theorem rep_cast (i : ℤ) : rep (i : ZMod p) = modulo p i :=
  ZMod.val_intCast i

theorem cast_rep (z : ZMod p) : (rep z : ZMod p) = z := by
  unfold rep
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

theorem back (h : x ∈ nonzero p) : rep (x : ZMod p) = x := by
  have r := mem_nonzero.mp h
  rw [rep_cast,normal (by omega)]

theorem rep_mem (z : ZMod p) : rep z ∈ nonzero p ↔ z ≠ 0 := by
  rw [mem_nonzero,ne_eq,← ZMod.val_eq_zero]
  have lt := ZMod.val_lt z
  unfold rep
  omega

theorem rep_map (z : ZMod p) (l : List (ZMod p)) : rep z ∈ l.map rep ↔ z ∈ l := by
  constructor
  · intro h
    obtain ⟨y,mem,e⟩ := List.mem_map.mp h
    exact rep_inj e ▸ mem
  · exact fun h => List.mem_map.mpr ⟨z,h,rfl⟩

noncomputable def omissions (A : Finset (ZMod p)) : List ℤ :=
  (insert 0 A)ᶜ.toList.map rep

theorem omissions_mem (A : Finset (ZMod p)) (z : ZMod p) :
    rep z ∈ omissions A ↔ z ≠ 0 ∧ z ∉ A := by
  rw [omissions, rep_map, Finset.mem_toList, Finset.mem_compl, Finset.mem_insert, not_or]

theorem omissions_ok (A : Finset (ZMod p)) : Canonical p (omissions A) := by
  refine ⟨List.Nodup.map rep_inj (Finset.nodup_toList _),?_⟩
  intro x hx
  obtain ⟨z,h,rfl⟩ := List.mem_map.mp hx
  apply mem_nonzero.mp
  apply (rep_mem z).mpr
  rw [Finset.mem_toList,Finset.mem_compl,Finset.mem_insert,not_or] at h
  exact h.1

theorem omissions_len (A : Finset (ZMod p)) (nz : 0 ∉ A) :
    (omissions A).length = p - (A.card+1) := by
  rw [omissions,List.length_map,Finset.length_toList,Finset.card_compl,
      ZMod.card,Finset.card_insert_of_notMem nz]

theorem exact_steps (A : Finset (ZMod p)) (nz : 0 ∉ A) (l : List (ZMod p)) :
    (l.map rep ++ omissions A).Perm (nonzero p) ↔ l.Nodup ∧ l.toFinset = A := by
  constructor
  · intro h
    have nd := h.nodup_iff.mpr (nonzero_simple p)
    refine ⟨List.Nodup.of_map rep nd.of_append_left, Finset.ext fun z => ?_⟩
    rw [List.mem_toFinset,←rep_map z]
    have mem := h.mem_iff (a:=rep z)
    rw [List.mem_append,rep_mem,omissions_mem] at mem
    constructor
    · intro hz
      have n := mem.mp (Or.inl hz)
      by_contra absent
      exact nd.disjoint hz ((omissions_mem A z).mpr ⟨n,absent⟩)
    · intro hz
      have n : z ≠ 0 := fun h => nz (h ▸ hz)
      exact (mem.mpr n).resolve_right (fun k => k.2 hz)
  · rintro ⟨nd,rfl⟩
    have present (z : ZMod p) (mem : z ∈ l) : z ≠ 0 :=
      fun h => nz (List.mem_toFinset.mpr (h ▸ mem))
    have no_dup : (l.map rep ++ omissions l.toFinset).Nodup := by
      refine List.nodup_append.mpr ⟨List.Nodup.map rep_inj nd,(omissions_ok _).1,?_⟩
      intro x hx y hy e
      subst y
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      exact ((omissions_mem _ _).mp hy).2 (List.mem_toFinset.mpr hz)
    apply (List.perm_ext_iff_of_nodup no_dup (nonzero_simple p)).mpr
    intro x
    rw [List.mem_append]
    constructor
    · rintro (hx|hx)
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
        exact (rep_mem z).mpr (present z hz)
      · exact mem_nonzero.mpr ((omissions_ok _).2 x hx)
    · intro hx
      have n := (rep_mem (x : ZMod p)).mp (by rwa [back hx])
      rw [←back hx,rep_map,omissions_mem,List.mem_toFinset]
      by_cases h : (x : ZMod p) ∈ l
      · exact Or.inl h
      · exact Or.inr ⟨n,h⟩

theorem sum_rep (l : List (ZMod p)) :
    ((l.map rep).sum : ZMod p) = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons,List.sum_cons,Int.cast_add,ih,cast_rep,List.sum_cons]

theorem prefix_rep (l : List (ZMod p)) (m : ℕ) :
    modulo p ((l.map rep).take m).sum = rep (l.take m).sum := by
  rw [←List.map_take,←rep_cast,sum_rep]

theorem exact_prefixes (l : List (ZMod p)) :
    ((partials (l.map rep)).map (modulo p)).Nodup ↔
      ∀ m ∈ Finset.Icc 1 l.length, ∀ n ∈ Finset.Icc 1 l.length,
          (l.take m).sum = (l.take n).sum → m = n := by
  rw [prefixes_iff,List.length_map]
  simp only [prefix_rep,rep_inj.eq_iff,Finset.mem_Icc,and_imp]

theorem equivalence (A : Finset (ZMod p)) (nz : 0 ∉ A) :
    GrahamFor p (omissions A) ↔ ∃ l, IsValidOrdering A l := by
  unfold GrahamFor
  rw [canonical_mod (omissions_ok _)]
  constructor
  · rintro ⟨D,perm,sums⟩
    let l := D.map (fun x : ℤ => (x : ZMod p))
    have inv : l.map rep = D := by
      unfold l
      rw [List.map_map]
      refine Eq.trans (List.map_congr_left (g:=id) ?_) (List.map_id D)
      intro x hx
      exact back (perm.mem_iff.mp (List.mem_append.mpr (Or.inl hx)))
    have args := (exact_steps A nz l).mp (by rwa [inv])
    exact ⟨l,args.1,args.2,(exact_prefixes l).mp (by rwa [inv])⟩
  · rintro ⟨l,nd,eq,sums⟩
    exact ⟨l.map rep,(exact_steps A nz l).mpr ⟨nd,eq⟩,(exact_prefixes l).mpr sums⟩

#print axioms equivalence
end Graham.Bridge
