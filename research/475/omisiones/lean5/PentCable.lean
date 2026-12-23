import PentLabels

/-! A cable records the vertices before converting them to a graceful
permutation. The entry k on an edge means that its endpoints sum to
2k+1. Reversing the vertex order reverses the list of indices. -/
namespace Graham.Pent

inductive Cable : Nat → Nat → List Nat → List Nat → Prop
 | one (a : Nat) : Cable a a [a] []
 | step {a b c i : Nat} {t e : List Nat}
   (eq : a+b=2*i+1) (rest : Cable b c t e) : Cable a c (a::t) (i::e)

variable {a b c d i j n m : Nat} {v u e f : List Nat}

theorem Cable.left (s : Cable a b v e) : ∃ t, v = a::t := by
  cases s <;> exact ⟨_,rfl⟩

theorem Cable.cat (l : Cable a b v e) (cross : b+c=2*i+1) (r : Cable c d u f) :
    Cable a d (v++u) (e++i::f) := by
  induction l with
  | one x => exact .step cross r
  | step eq _ ih => exact .step eq (ih cross)

theorem Cable.turn (l : Cable a b v e) : Cable b a v.reverse e.reverse := by
  induction l with
  | one x => exact .one x
  | step eq _ ih =>
    rw [List.reverse_cons,List.reverse_cons]
    exact ih.cat (by omega) (.one _)

theorem Cable.offset (l : Cable a b v e) (w : Nat) :
    Cable (a+w) (b+w) (v.map (·+w)) (e.map (·+w)) := by
  induction l with
  | one x => exact .one _
  | step eq _ ih => exact .step (by dsimp; omega) ih

theorem Cable.reflect (l : Cable a b v e) (nv : ∀ x ∈ v, x ≤ n) :
    Cable (n-a) (n-b) (v.map (n-·)) (e.map (n-1-·)) := by
  induction l with
  | one x => exact .one _
  | @step a b c i t e eq rest ih =>
    obtain ⟨tail,ht⟩ := rest.left
    have := nv a List.mem_cons_self
    have hb := nv b (List.mem_cons_of_mem _ (by rw [ht]; exact List.mem_cons_self))
    exact .step (by dsimp; omega) (ih (fun x hx => nv _ (List.mem_cons_of_mem _ hx)))

theorem Cable.chain (l : Cable a b (a::v) e) (nv : ∀ x ∈ a::v, x < m) :
    Chain m a v (e.map (fun i => m-1-i)) := by
  induction v generalizing a e with
  | nil =>
    cases l with
    | one => exact .nil _
    | step eq rest => obtain ⟨_,h⟩ := rest.left; contradiction
  | cons c t ih =>
    cases l with
    | @step _ d _ _ _ _ eq rest =>
      obtain ⟨tail,ht⟩ := rest.left
      obtain ⟨rfl,_⟩ := List.cons.inj ht
      have := nv a List.mem_cons_self
      have := nv c (List.mem_cons_of_mem _ List.mem_cons_self)
      exact .link (by dsimp; omega) (ih rest (fun x hx => nv _ (List.mem_cons_of_mem _ hx)))

theorem Cable.narrow (l : Cable a b v e) (nd : v.Nodup) (nv : ∀ x ∈ v, x < m) :
    Narrow m (e.map (fun i => m-1-i)) := by
  obtain ⟨t,rfl⟩ := l.left
  exact (l.chain nv).narrow nd nv


/-- B(j,k) of the proof notes. -/
def Block (j k : Nat) (e : List Nat) := ∃ v, Cable j k v e ∧
  v.Perm (List.range (j+k+1)) ∧ e.Perm (List.range (j+k))

theorem Block.turn (s : Block a b e) : Block b a e.reverse := by
  obtain ⟨v,h,p,t⟩ := s
  refine ⟨v.reverse,h.turn,?_,?_⟩ <;> rw [Nat.add_comm b a]
  · exact (List.reverse_perm _).trans p
  · exact (List.reverse_perm _).trans t

theorem move_range (s n : Nat) :
    (List.range n).map (·+s) = List.range' s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,ih,List.range'_concat]
    simp [Nat.add_comm]

theorem join_range (k n : Nat) : List.range k ++ List.range' k n = List.range (k+n) := by
  simp only [List.range_eq_range']
  simpa using List.range'_append (s:=0) (m:=k) (n:=n) (step:=1)

/-- Joining two blocks with common initial parameter. -/
theorem Block.join (s : Block a b e) (t : Block a c f) :
    Block a (a+b+c+1) (e ++ (a+b) :: f.map (·+(a+b+1))) := by
  obtain ⟨v,le,lv,lt⟩ := s
  obtain ⟨u,re,rv,rt⟩ := t
  refine ⟨v++u.map (·+(a+b+1)),?_,?_,?_⟩
  · have h := le.cat (i:=a+b) (by omega : b+(a+(a+b+1)) = _) (re.offset (a+b+1))
    rwa [show c+(a+b+1)=a+b+c+1 by omega] at h
  · have h := lv.append (rv.map (·+(a+b+1)))
    rwa [move_range,join_range,show a+b+1+(a+c+1)=a+(a+b+c+1)+1 by omega] at h
  · have h := lt.append ((rt.map (·+(a+b+1))).cons (a+b))
    rw [move_range] at h
    rw [show a+(a+b+c+1)=a+b+((a+c)+1) by omega,←join_range,List.range'_succ]
    simpa using h

end Graham.Pent
