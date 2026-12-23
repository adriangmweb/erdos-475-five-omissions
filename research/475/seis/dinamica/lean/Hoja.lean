import Signos
namespace Graham

def differences (path : List Int) : List Int := path.zipWith (fun x y => y-x) path.tail
def negStep (x : Nat) : Int := -(x:Int)
def bigStep (x : Nat) : Int := 2*(x:Int)
def evens (M w : List Nat) := (w.filter (ordinary M)).map bigStep
def steps (n : Nat) (M : List Nat) :=
  (odds n).map negStep ++ evens M (List.range (n+1))

structure IsLeaf (n b : Nat) (M : List Nat) (path : List Int) : Prop where
  start : path.head? = some 0
  finish : path.getLast? = some (b:Int)
  simple : path.Nodup
  inside : ∀ t ∈ path, -(n:Int) ≤ t ∧ t ≤ (n:Int)
  moves : (differences path).Perm (steps n M)

variable {M xs w : List Nat} {n b x y : Nat} {es : Edges} {u : Int}

theorem part_shape (hx : u ∈ part M es x y) : u.natAbs = x := by
  unfold part signAt at hx
  split at hx
  · simp at hx
    rcases hx with rfl | rfl <;> simp
  · split at hx <;> simp at hx <;> rw [hx] <;> simp

theorem part_simple (M : List Nat) (es : Edges) (x y : Nat) : (part M es x y).Nodup := by
  unfold part
  split
  · next h =>
      simp [ordinary] at h
      simp
      omega
  · simp

theorem expand_shape (a : u ∈ expand M es w) : u.natAbs ∈ w := by
  induction w with
  | nil => contradiction
  | cons x xs ih =>
    rw [expand,List.mem_append] at a
    rcases a with h | h
    · exact List.mem_cons.mpr (Or.inl (part_shape h))
    · exact List.mem_cons_of_mem _ (ih h)

theorem expand_simple (M : List Nat) (es : Edges) (dup : w.Nodup) : (expand M es w).Nodup := by
  induction w with
  | nil => simp [expand]
  | cons x xs ih =>
    obtain ⟨avoid,d⟩ := List.nodup_cons.mp dup
    rw [expand,List.nodup_append]
    refine ⟨part_simple _ _ _ _,ih d,?_⟩
    intro a ha b hb eq
    subst b
    have := expand_shape hb
    rw [part_shape ha] at this
    exact avoid this

theorem Folds.last (h : Folds n b M es) (t : w.getLast? = some b) :
    (expand M es w).getLast? = some (b:Int) := by
  induction w with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil =>
      have eq : x = b := by simpa using t
      subst x
      have no : (b,b) ∉ es := by
        intro hit
        exact (Nat.lt_irrefl b) (h.inside _ hit).2.1
      simp [expand,part,signAt,no]
      split <;> rfl
    | cons y ys =>
      rw [List.getLast?_cons_cons] at t
      rw [expand,List.getLast?_append,ih t]
      rfl

theorem Folds.diff_pair (h : Folds n b M es) (u : (x::y::xs).Nodup)
    (cov : Covered es (x::y::xs)) :
    differences (expand M es (x::y::xs)) =
     evens M [x] ++ negStep (jump es (canon (x,y))) :: differences (expand M es (y::xs)) := by
  obtain ⟨tp,first⟩ := List.head?_eq_some_iff.mp (h.first u cov)
  rw [expand,List.headD_cons,first]
  have changeSign := h.link_step x y
  by_cases ordinaryHere : ordinary M x = true
  · have off : x ∉ M := by
      simp [ordinary] at ordinaryHere
      exact ordinaryHere.2
    have sign : signAt es x y = (x:Int) := by simp [signAt,h.unmarked off y]
    rw [sign] at changeSign
    simp [part,ordinaryHere,differences,evens,bigStep,negStep]
    omega
  · simp [part,ordinaryHere,differences,evens,negStep,changeSign]

theorem Folds.diff (h : Folds n b M es) (u : w.Nodup) (cov : Covered es w) :
    (differences (expand M es w)).Perm
      ((((links w).map (jump es)).map negStep) ++ evens M w) := by
  induction w with
  | nil => exact List.Perm.refl []
  | cons x xs ih =>
    cases xs with
    | nil =>
      have l : links [x] = [] := rfl
      rw [l]
      by_cases reg : ordinary M x = true
      · simp [expand,part,reg,differences,evens,bigStep]
        omega
      · simp [expand,part,reg,differences,evens]
    | cons y ys =>
      have p := ih (List.nodup_cons.mp u).2 (tail_covered cov u)
      rw [h.diff_pair u cov]
      have ln : links (x::y::ys) = canon (x,y) :: links (y::ys) := rfl
      have en : evens M (x::y::ys) = evens M [x] ++ evens M (y::ys) := by
        unfold evens
        rw [←List.map_append,←List.filter_append]
        rfl
      rw [ln,en,List.map_cons,List.map_cons,List.cons_append]
      have ap := (p.cons (negStep (jump es (canon (x,y))))).append_left (evens M [x])
      refine ap.trans ?_
      rw [←List.cons_append,←List.cons_append,←List.append_assoc,←List.append_assoc]
      exact List.perm_append_comm.append_right _

theorem Folds.leaf (h : Folds n b M es) {final : Edges}
    (add : Adds n M.length ((0,b)::es) final) (cyc : Cycle n final) :
    ∃ path, IsLeaf n b M path := by
  obtain ⟨w,range,first,last,full,p⟩ := h.radial add cyc
  have dup := range.nodup_iff.mpr List.nodup_range
  refine ⟨expand M es w,?_,h.last last,expand_simple M es dup,?_,?_⟩
  · obtain ⟨t,eq⟩ := List.head?_eq_some_iff.mp first
    rw [eq]
    simp [expand,part,ordinary,signAt]
  · intro j hj
    have low := List.mem_range.mp (range.mem_iff.mp (expand_shape hj))
    omega
  · have q := (range.filter (ordinary M)).map bigStep
    exact (h.diff dup (fun e he _ => full e he)).trans ((p.map negStep).append q)

theorem large_leaf {M : List Nat} {n b : Nat} (up : M.Pairwise (· < ·))
    (pos : ∀ c ∈ M, 0 < c) (size : n = 2*M.sum+b) (hb : 0 < b)
    (large : 2*M.length+1 < b ∨ ∃ c ∈ M, 5 ≤ c) :
    ∃ path, IsLeaf n b M path := by
  obtain ⟨es,fin,h,a,c⟩ := folded_completion up pos size hb large
  exact h.leaf a c

#print axioms large_leaf
end Graham
