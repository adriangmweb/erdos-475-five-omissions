import Centrado
namespace Graham.Mirror

structure Valid (m : Nat) (C : List Int) : Prop where
  simple : C.Nodup
  inside : ∀ x ∈ C, x ∈ signs m

def Balanced (C : List Int) := ∀ x ∈ C, -x ∈ C

variable {m h : Nat} {C : List Int} {t : List Nat}

theorem leftovers (bal : Balanced C) (x : Int) :
    x ∈ signed (descend m C) ↔ x ∈ signs m ∧ x ∉ C := by
  rw [signed_mem,signs_mem]
  constructor
  · rintro ⟨a,ma,e|e⟩ <;> obtain ⟨pos,top,out⟩ := (descend_mem _ _ _).mp ma
    · exact ⟨by omega,by rwa [e]⟩
    · refine ⟨by omega,fun xin => out ?_⟩
      have := bal _ xin
      rwa [e,Int.neg_neg] at this
  · rintro ⟨⟨lo,hi,nz⟩,out⟩
    by_cases pos : 0 < x
    · refine ⟨x.toNat,(descend_mem _ _ _).mpr ⟨by omega,by omega,?_⟩,Or.inl (by omega)⟩
      rwa [show (x.toNat:Int)=x by omega]
    · refine ⟨(-x).toNat,(descend_mem _ _ _).mpr ⟨by omega,by omega,?_⟩,Or.inr (by omega)⟩
      intro hx
      have := bal _ hx
      exact out (by rwa [show -(((-x).toNat:Int))=x by omega] at this)

theorem signed_all (c : Valid m C) (bal : Balanced C) :
    (signed (descend m C) ++ C).Perm (signs m) := by
  have simple : (signed (descend m C) ++ C).Nodup := by
    refine List.nodup_append.mpr ⟨signed_simple _ _ (descend_down _ _),c.simple,?_⟩
    intro x hx y hy e
    exact ((leftovers bal x).mp hx).2 (e ▸ hy)
  rw [List.perm_ext_iff_of_nodup simple (signs_simple m)]
  intro x
  rw [List.mem_append,leftovers bal]
  by_cases hit : x ∈ C
  · exact iff_of_true (Or.inr hit) (c.inside x hit)
  · simp [hit]

theorem cycle_good (c : Valid m C) (bal : Balanced C) (e : descend m C = h::t) :
    Good m C (cycle h t) := by
  have all := signed_all c bal
  have down := descend_down m C
  rw [e] at all down
  have high := down.2 h List.mem_cons_self
  have ⟨up,tail⟩ := List.pairwise_cons.mp down.1
  have d : Down h t := ⟨tail,fun a ma => ⟨(down.2 a (List.mem_cons_of_mem _ ma)).1,up a ma⟩⟩
  exact ⟨((cycle_perm h t).append_right C).trans all,cycle_simple d high.1 (by omega)⟩

theorem symmetric (c : Valid m C) (bal : Balanced C) : GrahamFor (2*m+1) C := by
  cases e : descend m C with
  | cons h t => exact (cycle_good c bal e).graham
  | nil =>
    have h := signed_all c bal
    rw [e] at h
    exact (Good.graham (D:=[]) ⟨h,List.nodup_nil⟩)

#print axioms symmetric
end Graham.Mirror
