import Pendulo
namespace Graham.Mirror

def mate (a b x : Nat) := if x=a then a+1 else if x=b+1 then b else x

variable {a b m : Nat} {C : List Int} {l : List Nat}

theorem displaced (nd : l.Nodup) (ha : a ∈ l) (hb : b+1 ∈ l) (diff : a ≠ b+1) :
    (l.map (mate a b) ++ [a,b+1]).Perm (l++[a+1,b]) := by
  let t := (l.erase a).erase (b+1)
  have p : l.Perm (a::(b+1)::t) :=
    (List.perm_cons_erase ha).trans ((List.perm_cons_erase
      ((List.mem_erase_of_ne diff.symm).mpr hb)).cons a)
  have simple := p.nodup_iff.mp nd
  obtain ⟨avoid,rest⟩ := List.nodup_cons.mp simple
  have avoid' := (List.nodup_cons.mp rest).1
  have eq : t.map (mate a b) = t := by
    refine Eq.trans (List.map_congr_left (g:=id) ?_) (List.map_id _)
    intro x hx
    have e : x ≠ a := fun e => avoid (List.mem_cons_of_mem _ (e ▸ hx))
    have d : x ≠ b+1 := fun e => avoid' (e ▸ hx)
    simp [mate,e,d]
  refine ((p.map _).append_right _).trans (List.Perm.trans ?_ (p.append_right _).symm)
  rw [List.map_cons,List.map_cons,eq,show mate a b a = a+1 by simp [mate],
    show mate a b (b+1) = b by simp [mate,diff.symm],List.perm_iff_count]
  intro j
  simp only [List.count_append,List.count_cons,List.count_nil]
  omega

theorem displaced_blocks (la : 0 < a) (lb : 0 < b) (hi : a < m)
    (sep : a+1 < b ∨ b+1 < a) (down : Down (m+1) l)
    (avoid : ∀ x ∈ l, x ≠ a+1 ∧ x ≠ b) : Blocks (m+1) id (mate a b) l := by
  constructor
  · intro x hx
    have := down.2 _ hx
    simp only [id_eq,mate]
    split <;> first | omega | split <;> omega
  · apply List.Pairwise.imp_of_mem _ down.1
    intro x y hx hy le
    have := avoid _ hx
    have := avoid _ hy
    simp only [id_eq,mate]
    split <;> split <;> first | omega | split <;> first | omega | split <;> omega

theorem shifted_columns (ha : a ∈ l) (hb : b+1 ∈ l) (diff : a ≠ b+1) (nd : l.Nodup)
    (pr : (l++[a+1,b]).Perm (descend m C)) (bal : Balanced C) (ok : Valid m C) :
    (columns id (mate a b) l ++ (quartet a b++C)).Perm (signs m) := by
  have neg := ((displaced nd ha hb diff).trans pr).map negStep
  have both := ((pr.map (fun x : Nat => (x:Int))).append neg).append_right C
  refine List.Perm.trans ?_ (both.trans (signed_all ok bal))
  rw [List.map_append,List.map_append,List.map_map,List.perm_iff_count]
  intro i
  simp only [columns,id_eq,quartet,Function.comp_def,negStep,Int.natCast_succ,
    List.map_cons,List.map_nil,List.count_append,List.count_cons,List.count_nil]
  omega

end Graham.Mirror
