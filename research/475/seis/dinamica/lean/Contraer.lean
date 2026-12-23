import Adyacencia
namespace Graham.Mirror

variable {p m : Nat} {C D : List Int} {x y a b : Int}

theorem shorten (l t : List Int) (x y : Int) :
    (partials (l++(x+y)::t)).Sublist (partials (l++x::y::t)) := by
  rw [ps_append,ps_append]
  apply List.Sublist.append_left
  apply List.Sublist.map
  rw [ps_cons,ps_cons,ps_cons,List.map_cons,List.map_map]
  have e : translate x ∘ translate y = translate (x+y) :=
    funext (fun z => (Int.add_assoc x y z).symm)
  rw [e]
  exact List.Sublist.cons _ (List.Sublist.refl _)

theorem preserve (l t : List Int) (u : a ≠ x) (v : a ≠ y) (w : b ≠ x)
    (r : Run a b (l++x::y::t)) : Run a b (l++(x+y)::t) := by
  induction l with
  | nil =>
    have inner := (run_cons.mp r).resolve_left (fun h => u h.1)
    exact ((run_cons.mp inner).resolve_left (fun h => v h.1)).cons _
  | cons z l ih =>
    rcases run_cons.mp r with ⟨eq,s,e⟩ | inner
    · cases l with
      | nil => exact (w (List.cons.inj e).1.symm).elim
      | cons c l =>
        have q := (List.cons.inj e).1
        subst c
        exact run_cons.mpr (Or.inl ⟨eq,l++(x+y)::t,rfl⟩)
    · exact (ih inner).cons _

def Survives (x y : Int) (D E : List Int) :=
  ∀ a b, a ≠ x → a ≠ y → b ≠ x → b ≠ y → Touch a b D → Touch a b E

theorem merge_run (r : Run x y D) :
    ∃ E, (E++[x,y]).Perm (D++[x+y]) ∧ (partials E).Sublist (partials D) ∧ Survives x y D E := by
  obtain ⟨l,t,rfl⟩ := r
  refine ⟨l++(x+y)::t,?_,shorten _ _ _ _,?_⟩
  · rw [List.perm_iff_count]
    intro i
    simp only [List.count_append,List.count_cons,List.count_nil]
    omega
  · intro a b ax ay bx by' pair
    rcases pair with e | e
    · exact Or.inl (preserve _ _ ax ay bx e)
    · exact Or.inr (preserve _ _ bx by' ax e)

theorem merge (r : Touch x y D) :
    ∃ E, (E++[x,y]).Perm (D++[x+y]) ∧ (partials E).Sublist (partials D) ∧ Survives x y D E := by
  rcases r with h | h
  · exact merge_run h
  · obtain ⟨E,pr,sub,other⟩ := merge_run h
    rw [Int.add_comm y] at pr
    exact ⟨E,((List.Perm.swap _ _ []).append_left E).trans pr,sub,
      fun a b ax ay bx by' => other a b ay ax by' bx⟩

theorem Good.merge (g : Good m ((x+y)::C) D) (r : Touch x y D) :
    ∃ E, Good m (x::y::C) E ∧ Survives x y D E := by
  obtain ⟨E,pr,sub,other⟩ := Mirror.merge r
  have pr' := pr.append_right C
  rw [List.append_assoc,List.append_assoc] at pr'
  exact ⟨E,⟨pr'.trans g.cover,List.Nodup.sublist (sub.map _) g.simple⟩,other⟩

theorem Good.change {V : List Int} (g : Good m C D) (pr : V.Perm C) : Good m V D :=
  ⟨(pr.append_left D).trans g.cover,g.simple⟩

theorem two_merges (g : Good m [x+y,a+b] D)
    (r : Touch x y D) (s : Touch a b D) (diff : a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y) :
    ∃ E, Good m [x,y,a,b] E := by
  obtain ⟨E,g',live⟩ := g.merge r
  have next := live a b diff.1 diff.2.1 diff.2.2.1 diff.2.2.2 s
  have sw : Good m [a+b,x,y] E := g'.change (List.perm_append_comm (l₁:=[a+b]) (l₂:=[x,y]))
  obtain ⟨F,z,_⟩ := sw.merge next
  exact ⟨_,z.change (List.perm_append_comm (l₁:=[x,y]) (l₂:=[a,b]))⟩

#print axioms two_merges
end Graham.Mirror
