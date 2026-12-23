import Recorrido
namespace Graham

def along {α : Type} (paint : Nat × Nat → α) (w : List Nat) :=
  w.zipWith (fun x y => paint (x,y)) w.tail

theorem walk {α : Type} (paint : Nat × Nat → α) (sym : ∀ x y, paint (x,y) = paint (y,x)) {a b n : Nat} {live : Nat → Bool} {edges : Edges}
    (p : Pending n a b live edges) :
    ∃ tail, (a::tail).getLast? = some b ∧ (a::tail).Nodup ∧
        (∀ j, j ∈ (a::tail) ↔ j ≤ n ∧ live j = true) ∧
        (along paint (a::tail)).Perm (edges.map paint) := by
  by_cases h : a = b
  · subst b
    obtain ⟨eq,all⟩ := p.stop
    refine ⟨[],rfl,by simp,?_,by rw [eq]; exact List.Perm.refl _⟩
    intro j
    simp only [List.mem_singleton]
    exact ⟨fun e => by rw [e]; exact ⟨p.start,p.alive⟩,fun e => all j e.1 e.2⟩
  obtain ⟨e,y,tail,perm,used,diff,yn⟩ := p.take h
  have q := p.reduce h perm used diff yn
  obtain ⟨ws,last,unique,mem,ss⟩ := walk paint sym q
  refine ⟨y::ws,?_,?_,?_,?_⟩
  · rw [List.getLast?_cons_cons,last]
  · rw [List.nodup_cons]
    refine ⟨?_,unique⟩
    rw [mem a]
    simp [dropLive]
  · intro j
    rw [List.mem_cons,mem]
    by_cases hj : j = a
    · subst j
      simp [p.start,p.alive]
    · simp [dropLive,hj]
  · have eq : paint e = paint (a,y) := by
      rcases used with rfl | rfl
      · rfl
      · exact sym _ _
    have c := ss.cons (paint (a,y))
    have mapped := perm.map paint
    rw [List.map_cons,eq] at mapped
    exact c.trans mapped.symm
termination_by edges.length
decreasing_by
  have hlen := perm.length_eq
  rw [List.length_cons] at hlen
  omega

theorem nodup_count {w : List Nat} (h : w.Nodup) {j : Nat} (m : j ∈ w) : w.count j = 1 := by
  induction w with
  | nil => simp at m
  | cons a t ih =>
    have ⟨ne,sub⟩ := List.nodup_cons.mp h
    by_cases same : j = a
    · subst j
      simp [List.count_eq_zero_of_not_mem ne]
    · have member := (List.mem_cons.mp m).resolve_left same
      simp [Ne.symm same,ih sub member]

theorem range_perm {w : List Nat} {n : Nat} (h : w.Nodup)
    (mem : ∀ j, j ∈ w ↔ j ≤ n) : w.Perm (List.range (n+1)) := by
  rw [List.perm_iff_count]
  intro j
  have eq : j ∈ w ↔ j ∈ List.range (n+1) := (mem j).trans (by rw [List.mem_range]; omega)
  by_cases e : j ∈ w
  · rw [nodup_count h e,nodup_count List.nodup_range (eq.mp e)]
  · rw [List.count_eq_zero_of_not_mem e,List.count_eq_zero_of_not_mem (mt eq.mpr e)]

theorem path_of_labels {α : Type} (paint : Nat × Nat → α)
    (sym : ∀ x y, paint (x,y) = paint (y,x)) {a b n : Nat} {edges : Edges}
    (cycle : Cycle n (edges ++ [(a,b)])) :
    ∃ w, w.Perm (List.range (n+1)) ∧ w.head? = some a ∧ w.getLast? = some b ∧
       (along paint w).Perm (edges.map paint) := by
  have perm : (edges ++ [(a,b)]).Perm ((a,b)::edges) := List.perm_append_comm
  have pair := cycle.inside (a,b) (by simp)
  have p : Pending n a b (fun _ => true) edges := by
    refine ⟨fun e h => cycle.inside e (by simp [h]),?_,pair.1,pair.2.1,?_⟩
    · intro j hj
      have degs := cycle.degrees j hj
      rw [perm_deg perm,deg] at degs
      exact degs
    · intro c ok agree j hj _
      have whole : Respects (edges ++ [(a,b)]) c := by
        intro e h
        rcases List.mem_append.mp h with h | h
        · exact ok e h
        · rw [List.mem_singleton] at h
          subst e
          exact agree
      exact cycle.connected c whole j a hj pair.1
  obtain ⟨w,last,dup,mem,ss⟩ := walk paint sym p
  exact ⟨a::w,range_perm dup (by simpa using mem),rfl,last,ss⟩

theorem path_of_cycle {a b n : Nat} {edges : Edges}
    (cycle : Cycle n (edges ++ [(a,b)])) :
    ∃ w, w.Perm (List.range (n+1)) ∧ w.head? = some a ∧ w.getLast? = some b ∧
       (sums w).Perm (edges.map label) :=
  path_of_labels label (fun _ _ => Nat.add_comm _ _) cycle

/-- Se elimina la arista ficticia. El resultado sí es una lista, con todas
las etiquetas una vez y todas las sumas impares consecutivas una vez. -/
theorem block {a b n : Nat} (sum : a+b = n) (ne : a ≠ b)
    (par : a%2 = 0 ∨ b%2 = 0) :
    ∃ w, w.Perm (List.range (n+1)) ∧ w.head? = some a ∧ w.getLast? = some b ∧
       (sums w).Perm (odds n) := by
  obtain ⟨edges,add,fin⟩ := block_graph sum ne par
  obtain ⟨extra,h,counts⟩ := add.extra
  subst edges
  obtain ⟨w,perm,first,last,s⟩ := path_of_cycle fin
  exact ⟨w,perm,first,last,s.trans counts⟩

#print axioms path_of_cycle
#print axioms block
end Graham
