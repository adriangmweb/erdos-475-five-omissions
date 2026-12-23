import Contraer
namespace Graham.Mirror

variable {m a b : Nat} {C D : List Int}

theorem Good.negate (g : Good m C D) : Good m (C.map opp) (D.map opp) := by
  constructor
  · have eq := g.cover.map opp
    rw [List.map_append] at eq
    refine eq.trans ?_
    apply perm_by_size
    · apply map_injective (signs_simple m)
      intro x _ y _ e
      unfold opp at e
      omega
    · exact List.length_map _
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      have := signs_range hx
      rw [signs_mem]
      unfold opp
      omega
  · rw [ps_flip,List.map_map]
    have h := g.simple
    rw [List.Nodup,List.pairwise_map] at h ⊢
    apply h.imp
    intro x y ne eq
    change modulo _ (-x) = modulo _ (-y) at eq
    apply ne
    rw [show x = 0 - -x by omega,show y = 0 - -y by omega,←mod_diff,←mod_diff _ _ (-y),eq]

theorem create (c : Valid m C) (bal : Balanced C) (top : a+1 ∈ descend m C)
    (low : a ∈ descend m C) :
    ∃ h t, descend m C = h::t ∧ a+1 ≤ h ∧ Good m C (cycle h t) ∧
        Touch ((a:Int)+1) (-(a:Int)) (cycle h t) := by
  have up := (descend_down m C).1
  cases e : descend m C with
  | nil => rw [e] at top; contradiction
  | cons h t =>
    rw [e] at up top low
    refine ⟨h,t,rfl,?_,cycle_good c bal e,positive_pair up top low⟩
    rcases List.mem_cons.mp top with same | mem
    · omega
    · have := (List.pairwise_cons.mp up).1 _ mem
      omega

/-- Se pueden excluir también parejas opuestas adicionales. -/
theorem one_pair (bal : Balanced C)
    (c : Valid m (((a:Int)+1)::(-(a:Int))::(-1)::C)) :
    GrahamFor (2*m+1) (((a:Int)+1)::(-(a:Int))::(-1)::C) := by
  obtain ⟨u,t⟩ := List.nodup_cons.mp c.simple
  obtain ⟨v,t⟩ := List.nodup_cons.mp t
  obtain ⟨w,t⟩ := List.nodup_cons.mp t
  have high := signs_range (c.inside _ List.mem_cons_self)
  have low := signs_range (c.inside (-(a:Int)) (by simp))
  have large : 2 ≤ a := by
    have ne : -(a:Int) ≠ -1 := fun e => v (List.mem_cons.mpr (Or.inl e))
    omega
  have no_top : (a:Int)+1 ∉ C := fun h => u (by simp [h])
  have no_bot : (a:Int) ∉ C := fun h => v (List.mem_cons.mpr (Or.inr (bal _ h)))
  have no_one : 1 ∉ C := fun h => w (bal _ h)
  have base : Valid m (1::(-1)::C) := by
    refine ⟨by simp [w,t,no_one],?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with e | e
    · rw [signs_mem]; omega
    · exact c.inside _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e))
  have keep : Balanced (1::(-1)::C) := by
    intro x hx
    simp only [List.mem_cons] at hx ⊢
    rcases hx with e|e|e
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (bal _ e))
  have near (x : Nat) (hx : x = a ∨ x = a+1) : x ∈ descend m (1::(-1)::C) := by
    rw [descend_mem]
    refine ⟨by omega,by omega,?_⟩
    simp only [List.mem_cons]
    rintro (e|e|e)
    · omega
    · omega
    · rcases hx with rfl | rfl
      · contradiction
      · exact no_top (by simpa using e)
  obtain ⟨h,r,_,_,g,contact⟩ := create base keep (near (a+1) (Or.inr rfl)) (near a (Or.inl rfl))
  have eq : (a:Int)+1 + -(a:Int) = 1 := by omega
  rw [←eq] at g
  obtain ⟨_,result,_⟩ := g.merge contact
  rw [eq] at result
  exact result.graham

end Graham.Mirror
