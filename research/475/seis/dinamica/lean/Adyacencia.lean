import Opuestos
namespace Graham.Mirror

/-- El orden de los pasos dentro de la pareja se conserva salvo inversión. -/
def Run {α : Type} (x y : α) (l : List α) := ∃ u v, l = u ++ x :: y :: v
def Touch (x y : Int) (D : List Int) := Run x y D ∨ Run y x D

variable {α β : Type} {x y : α} {l : List α}

theorem Run.cons (r : Run x y l) (a : α) : Run x y (a::l) := by
  obtain ⟨u,v,rfl⟩ := r
  exact ⟨a::u,v,rfl⟩

theorem Run.left (r : Run x y l) (t : List α) : Run x y (l++t) := by
  obtain ⟨u,v,rfl⟩ := r
  exact ⟨u,v++t,by simp⟩

theorem Run.right (r : Run x y l) (t : List α) : Run x y (t++l) := by
  obtain ⟨u,v,rfl⟩ := r
  exact ⟨t++u,v,by simp⟩

theorem Run.map (r : Run x y l) (f : α → β) : Run (f x) (f y) (l.map f) := by
  obtain ⟨u,v,rfl⟩ := r
  exact ⟨u.map f,v.map f,by simp⟩

theorem Run.reverse (r : Run x y l) : Run y x l.reverse := by
  obtain ⟨u,v,rfl⟩ := r
  exact ⟨v.reverse,u.reverse,by simp⟩

theorem run_cons {a : α} : Run x y (a::l) ↔
    (x = a ∧ ∃ t, l = y::t) ∨ Run x y l := by
  constructor
  · rintro ⟨u,v,e⟩
    cases u with
    | nil =>
      have ⟨r,s⟩ := List.cons.inj e
      exact Or.inl ⟨r.symm,v,s⟩
    | cons b w => exact Or.inr ⟨w,v,(List.cons.inj e).2⟩
  · rintro (⟨rfl,t,rfl⟩|r)
    · exact ⟨[],t,rfl⟩
    · exact r.cons _

theorem consecutive {a : Nat} {s : List Nat} (d : s.Pairwise (· > ·))
    (top : a+1 ∈ s) (low : a ∈ s) : Run (a+1) a s := by
  induction s with
  | nil => contradiction
  | cons h t ih =>
    obtain ⟨high,tail⟩ := List.pairwise_cons.mp d
    rcases List.mem_cons.mp top with same | mem
    · have inner := (List.mem_cons.mp low).resolve_left (by omega)
      cases t with
      | nil => contradiction
      | cons b u =>
        have hb := high b List.mem_cons_self
        have eq : a = b := by
          rcases List.mem_cons.mp inner with e | e
          · exact e
          · have := (List.pairwise_cons.mp tail).1 a e
            omega
        exact run_cons.mpr (Or.inl ⟨same,u,by rw [eq]⟩)
    · have := high _ mem
      exact (ih tail mem ((List.mem_cons.mp low).resolve_left (by omega))).cons _

theorem stagger {a b : Nat} {s : List Nat} (r : Run a b s) :
    Run (a:Int) (-(b:Int)) (zig s) ∨ Run (-(a:Int)) (b:Int) (zig s) := by
  induction s with
  | nil =>
    obtain ⟨u,v,h⟩ := r
    simp at h
  | cons h t ih =>
    rcases run_cons.mp r with ⟨rfl,w,rfl⟩ | inner
    · exact Or.inl ⟨[],_,rfl⟩
    · rw [zig]
      rcases ih inner with left | right
      · have := (left.map opp).cons (h:Int)
        rw [show opp (-(b:Int)) = (b:Int) from Int.neg_neg _] at this
        exact Or.inr this
      · have := (right.map opp).cons (h:Int)
        rw [show opp (-(a:Int)) = (a:Int) from Int.neg_neg _] at this
        exact Or.inl this

theorem inside {a b h : Nat} {s : List Nat} (r : Run a b s) :
    Touch (a:Int) (-(b:Int)) (cycle h s) ∧ Touch (-(a:Int)) (b:Int) (cycle h s) := by
  rw [cycle,zig]
  rcases stagger r with left | right
  · have := (left.map opp).cons (h:Int)
    rw [show opp (-(b:Int)) = (b:Int) from Int.neg_neg _] at this
    exact ⟨Or.inr ((left.reverse.cons _).right _),Or.inl (this.left _)⟩
  · have := (right.map opp).cons (h:Int)
    rw [show opp (-(a:Int)) = (a:Int) from Int.neg_neg _] at this
    exact ⟨Or.inl (this.left _),Or.inr ((right.reverse.cons _).right _)⟩

theorem positive_pair {a h : Nat} {s : List Nat} (d : (h::s).Pairwise (· > ·))
    (top : a+1 ∈ h::s) (low : a ∈ h::s) :
    Touch ((a:Int)+1) (-(a:Int)) (cycle h s) := by
  rw [← Int.natCast_succ]
  rcases run_cons.mp (consecutive d top low) with ⟨e,t,rfl⟩ | r
  · subst h
    unfold cycle
    left
    apply Run.left
    exact ⟨[],((zig t).map opp).map opp,rfl⟩
  · exact (inside r).1

theorem negative_pair {a h : Nat} {s : List Nat} (d : (h::s).Pairwise (· > ·))
    (top : a+1 ∈ h::s) (low : a ∈ h::s) (small : a+1 < h) :
    Touch (-((a:Int)+1)) (a:Int) (cycle h s) := by
  rw [← Int.natCast_succ]
  exact (inside ((run_cons.mp (consecutive d top low)).resolve_left
    (fun e => (Nat.ne_of_lt small) e.1))).2

end Graham.Mirror
