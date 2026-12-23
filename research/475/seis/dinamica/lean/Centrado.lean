import Simetria
import Prefijos

namespace Graham.Mirror

structure Good (m : Nat) (C D : List Int) : Prop where
  cover : (D++C).Perm (signs m)
  simple : ((partials D).map (modulo (2*m+1))).Nodup

theorem signs_all (m : Nat) : ((signs m).map (modulo (2*m+1))).Perm (nonzero (2*m+1)) := by
  apply perm_by_size
  · apply map_injective (signs_simple m)
    intro x hx y hy e
    have := signs_range hx
    have := signs_range hy
    exact close_eq (by omega) (by omega) e
  · simp [signs,nonzero]
    omega
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    have r := signs_range hz
    obtain ⟨lo,hi⟩ := mod_range (p:=2*m+1) (by omega) z
    have nz : modulo (2*m+1) z ≠ 0 := by
      intro e
      have eq : modulo (2*m+1) z = modulo (2*m+1) 0 := by rw [e]; simp [modulo]
      exact r.2.2 (close_eq (by omega) (by omega) eq)
    exact mem_nonzero.mpr (by omega)

theorem Good.graham {m : Nat} {C D : List Int} (g : Good m C D) :
    GrahamFor (2*m+1) C := by
  have full := (g.cover.map (modulo (2*m+1))).trans (signs_all m)
  rw [List.map_append] at full
  refine ⟨_,full,?_⟩
  rw [prefixes_iff,List.length_map]
  intro i hi bi j hj bj eq
  rw [←List.map_take,←List.map_take,←mod_sum,←mod_sum] at eq
  exact (prefixes_iff _ _).mp g.simple i hi bi j hj bj eq

def descend (m : Nat) (C : List Int) :=
  (List.range' 1 m).reverse.filter (fun a : Nat => decide ((a:Int) ∉ C))

theorem descend_mem (m : Nat) (C : List Int) (a : Nat) :
    a ∈ descend m C ↔ 0 < a ∧ a ≤ m ∧ (a:Int) ∉ C := by
  rw [descend,List.mem_filter,List.mem_reverse,List.mem_range'_1,decide_eq_true_eq]
  grind only

theorem descend_down (m : Nat) (C : List Int) : Down (m+1) (descend m C) := by
  constructor
  · apply List.Pairwise.filter
    rw [List.pairwise_reverse]
    exact List.pairwise_lt_range'
  · intro x hx
    have := (descend_mem _ _ _).mp hx
    omega

theorem signed_mem (l : List Nat) (x : Int) :
    x ∈ signed l ↔ ∃ a ∈ l, x = (a:Int) ∨ x = -(a:Int) := by
  rw [signed,List.mem_append,List.mem_map,List.mem_map]
  constructor
  · rintro (⟨a,h,e⟩|⟨a,h,e⟩)
    · exact ⟨a,h,Or.inl e.symm⟩
    · exact ⟨a,h,Or.inr e.symm⟩
  · rintro ⟨a,h,e|e⟩
    · exact Or.inl ⟨a,h,e.symm⟩
    · exact Or.inr ⟨a,h,e.symm⟩

theorem signs_mem (m : Nat) (x : Int) :
    x ∈ signs m ↔ -(m:Int) ≤ x ∧ x ≤ (m:Int) ∧ x ≠ 0 := by
  refine ⟨signs_range,?_⟩
  intro h
  apply (signed_mem _ _).mpr
  by_cases pos : 0 < x
  · exact ⟨x.toNat,List.mem_range'_1.mpr (by omega),Or.inl (by omega)⟩
  · exact ⟨(-x).toNat,List.mem_range'_1.mpr (by omega),Or.inr (by omega)⟩

theorem signed_simple (m : Nat) (l : List Nat) (d : Down m l) :
    (signed l).Nodup := by
  have nd : l.Nodup := d.1.imp (fun h => by omega)
  rw [signed,List.nodup_append]
  refine ⟨map_injective nd ?_,map_injective nd ?_,?_⟩
  · intro a _ b _ eq
    exact Int.ofNat_inj.mp eq
  · intro a _ b _ eq
    unfold negStep at eq
    omega
  · intro x hx y hy
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp hy
    have := d.2 a ma
    change (a:Int) ≠ -(b:Int)
    omega

end Graham.Mirror
