import Desplazados
namespace Graham.Mirror

variable {a b m : Nat} {C : List Int}

theorem even_sum (c : C.Nodup) (bal : Balanced C) : C.sum = 0 := by
  have neg : (C.map opp).Perm C := by
    refine perm_by_size (map_injective c ?_) (List.length_map _) ?_
    · intro x _ y _ e
      unfold opp at e
      omega
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact bal _ hy
  have := int_sum_perm neg
  rw [sum_flip] at this
  omega

theorem signs_sum (m : Nat) : (signs m).sum = 0 := by
  apply even_sum (signs_simple m)
  intro x hx
  have := signs_range hx
  rw [signs_mem]
  omega

theorem quartet_valid (v : Valid m (quartet a b++C)) (bal : Balanced C) :
    GrahamFor (2*m+1) (quartet a b++C) := by
  obtain ⟨nd,tail,dis⟩ := List.nodup_append.mp v.simple
  have sub : Valid m C := ⟨tail,fun x hx => v.inside x (List.mem_append.mpr (Or.inr hx))⟩
  have aa := signs_range (v.inside ((a:Int)+1) (by simp [quartet]))
  have bb := signs_range (v.inside (-((b:Int)+1)) (by simp [quartet]))
  have ra := signs_range (v.inside (-(a:Int)) (by simp [quartet]))
  have rb := signs_range (v.inside (b:Int) (by simp [quartet]))
  by_cases same : a=b
  · apply symmetric v
    intro w hw
    rw [List.mem_append] at hw ⊢
    rcases hw with h | h
    · left; simp [quartet] at h ⊢; omega
    · exact Or.inr (bal _ h)
  have sep : a+1 < b ∨ b+1 < a := by
    simp [quartet] at nd
    omega
  have clear (x : Nat) (hx : x=a ∨ x=a+1 ∨ x=b ∨ x=b+1) : (x:Int) ∉ C := by
    intro hit
    have d1 := dis _ (show (a:Int)+1 ∈ quartet a b by simp [quartet]) _ hit
    have d2 := dis _ (show (b:Int) ∈ quartet a b by simp [quartet]) _ hit
    have d3 := dis _ (show -(a:Int) ∈ quartet a b by simp [quartet]) _ (bal _ hit)
    have d4 := dis _ (show -((b:Int)+1) ∈ quartet a b by simp [quartet]) _ (bal _ hit)
    omega
  let l := descend m (quartet a b++C)
  have select (x : Nat) : x ∈ l ↔ x ∈ descend m C ∧ x ≠ a+1 ∧ x ≠ b := by
    unfold l
    rw [descend_mem,descend_mem]
    simp only [List.mem_append,quartet,List.mem_cons,List.not_mem_nil,or_false]
    by_cases h : (x:Int) ∈ C <;> simp [h] <;> omega
  have avoid (x : Nat) (hx : x ∈ l) := ((select x).mp hx).2
  have down : Down (m+1) l := descend_down _ _
  have ok := displaced_blocks (a:=a) (b:=b) (by omega) (by omega) (by omega) sep down avoid
  have simple : l.Nodup := down.1.imp (fun h => by omega)
  have inc (x : Nat) (h : x=a ∨ x=a+1 ∨ x=b ∨ x=b+1) : x ∈ descend m C :=
    (descend_mem _ _ _).mpr ⟨by omega,by omega,clear x h⟩
  have ha := (select a).mpr ⟨inc _ (by omega),by omega⟩
  have hb := (select (b+1)).mpr ⟨inc _ (by omega),by omega⟩
  have left : (l++[a+1,b]).Nodup := by
    refine List.nodup_append.mpr ⟨simple,by simp; omega,?_⟩
    intro x hx y hy
    have := avoid _ hx
    simp at hy
    omega
  have right : (descend m C).Nodup := (descend_down _ _).1.imp (fun h => by omega)
  have pr : (l++[a+1,b]).Perm (descend m C) := by
    rw [List.perm_ext_iff_of_nodup left right]
    intro x
    rw [List.mem_append,select]
    have ta := inc (a+1) (by omega)
    have tb := inc b (by omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    grind only
  have perm := shifted_columns ha hb (by omega) simple pr bal sub
  apply blocks_order ok perm
  have eq := int_sum_perm perm
  rw [List.sum_append,List.sum_append,even_sum tail bal,signs_sum] at eq
  have nilsum : (quartet a b).sum = 0 := by simp [quartet]; omega
  omega

#print axioms quartet_valid
end Graham.Mirror
