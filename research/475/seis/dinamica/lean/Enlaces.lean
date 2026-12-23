import Radios
namespace Graham

def canon (e : Nat × Nat) := (min e.1 e.2, max e.1 e.2)
def links (w : List Nat) := along canon w
def jump (es : Edges) (e : Nat × Nat) := if e ∈ es then width e else label e

theorem canon_cases {x y : Nat} : canon (x,y) = (x,y) ∨ canon (x,y) = (y,x) := by
  by_cases h : x ≤ y
  · exact Or.inl (by simp [canon,Nat.min_eq_left h,Nat.max_eq_right h])
  · have u : y ≤ x := by omega
    exact Or.inr (by simp [canon,Nat.min_eq_right u,Nat.max_eq_left u])

theorem link_endpoints {x y : Nat} {w : List Nat} (h : canon (x,y) ∈ links w) :
    x ∈ w ∧ y ∈ w := by
  induction w with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => contradiction
    | cons b tail =>
      change canon (x,y) ∈ canon (a,b) :: links (b::tail) at h
      rcases List.mem_cons.mp h with eq | inside
      · rcases canon_cases (x:=x) (y:=y) with p | p <;>
          rcases canon_cases (x:=a) (y:=b) with q | q
        all_goals rw [p,q] at eq
        all_goals simp only [Prod.mk.injEq] at eq
        all_goals simp [eq.1,eq.2]
      · have ⟨l,r⟩ := ih inside
        exact ⟨List.mem_cons_of_mem _ l,List.mem_cons_of_mem _ r⟩

theorem links_distinct {w : List Nat} (h : w.Nodup) : (links w).Nodup := by
  induction w with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    cases t with
    | nil => exact List.Pairwise.nil
    | cons b tail =>
      obtain ⟨ha,ht⟩ := List.nodup_cons.mp h
      exact List.nodup_cons.mpr ⟨fun i => ha (link_endpoints (x:=a) (y:=b) i).1,ih ht⟩

theorem Cycle.perm {n : Nat} {edges final : Edges}
    (c : Cycle n edges) (perm : edges.Perm final) : Cycle n final := by
  refine ⟨fun e h => c.inside e (perm.mem_iff.mpr h),?_,?_⟩
  · intro j hj
    rw [←perm_deg perm,c.degrees j hj]
  · intro color ok
    exact c.connected color (fun e he => ok e (perm.mem_iff.mp he))

variable {M w : List Nat} {n b : Nat} {es : Edges}

theorem Folds.same (h : Folds n b M es) (e : Nat × Nat) (he : e ∈ es) :
    canon e = e := by
  have le := Nat.le_of_lt (h.inside e he).2.1
  simp [canon,Nat.min_eq_left le,Nat.max_eq_right le]

theorem Folds.radial (h : Folds n b M es) {final : Edges}
    (add : Adds n M.length ((0,b)::es) final) (cyc : Cycle n final) :
    ∃ w, w.Perm (List.range (n+1)) ∧ w.head? = some 0 ∧ w.getLast? = some b ∧
        (∀ e ∈ es, e ∈ links w) ∧ ((links w).map (jump es)).Perm (odds n) := by
  obtain ⟨more,eq,counts⟩ := add.extra
  subst final
  have perm : (more ++ ((0,b)::es)).Perm ((more ++ es) ++ [(0,b)]) := by
    rw [List.append_assoc]
    exact (List.perm_append_comm (l₁:=[(0,b)]) (l₂:=es)).append_left more
  have sym : ∀ x y, canon (x,y) = canon (y,x) := by
    intro x y
    simp [canon,Nat.min_comm,Nat.max_comm]
  obtain ⟨w,range,first,last,s⟩ := path_of_labels canon sym (cyc.perm perm)
  have simple := links_distinct (range.nodup_iff.mpr List.nodup_range)
  have fixed : es.map canon = es := by
    simpa using List.map_congr_left (f:=canon) (g:=id) h.same
  change (links w).Perm _ at s
  rw [List.map_append,fixed] at s
  have disjoint := (List.nodup_append.mp (s.nodup_iff.mp simple)).2.2
  have free : ∀ e ∈ more, canon e ∉ es := by
    intro e he hm
    exact disjoint _ (List.mem_map.mpr ⟨e,he,rfl⟩) _ hm rfl
  have unm : (more.map canon).map (jump es) = more.map label := by
    rw [List.map_map]
    apply List.map_congr_left
    intro e he
    have le : label (canon e) = label e := by
      obtain ⟨x,y⟩ := e
      rcases canon_cases (x:=x) (y:=y) with a | a
      · rw [a]
      · rw [a]
        exact Nat.add_comm _ _
    simp [jump,free e he,le]
  have marked : es.map (jump es) = es.map width :=
    List.map_congr_left (fun e he => by simp [jump,he])
  have all := s.map (jump es)
  rw [List.map_append,unm,marked] at all
  refine ⟨w,range,first,last,?_,?_⟩
  · intro e he
    exact s.mem_iff.mpr (List.mem_append.mpr (Or.inr he))
  · exact (all.trans List.perm_append_comm).trans
      ((h.widths.append_right _).trans counts)

end Graham
