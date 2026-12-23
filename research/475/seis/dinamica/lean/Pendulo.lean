import Densos

namespace Graham.Mirror

/-- De cada pareja se elige una magnitud, alternando la columna. -/
def choose : (Nat → Nat) → (Nat → Nat) → List Nat → List Nat
 | _, _, [] => []
 | g, j, x::t => g x :: choose j g t

def columns (g j : Nat → Nat) (l : List Nat) : List Int :=
  l.map (fun x => (g x:Int)) ++ l.map (fun x => -(j x:Int))

theorem choose_perm (g j : Nat → Nat) (l : List Nat) :
    (zig (choose g j l) ++ (zig (choose j g l)).map opp).Perm (columns g j l) := by
  induction l with
  | nil => exact List.Perm.refl []
  | cons x t ih =>
    rw [choose,choose,zig,zig,List.map_cons,flip]
    have same := List.perm_append_comm.trans ih
    rw [columns,List.map_cons,List.map_cons,List.cons_append]
    apply List.Perm.cons
    exact (List.perm_middle.trans (same.cons _)).trans List.perm_middle.symm

def Blocks (m : Nat) (g j : Nat → Nat) (l : List Nat) :=
  (∀ x ∈ l, 0 < g x ∧ g x < m ∧ 0 < j x ∧ j x < m) ∧
  l.Pairwise (fun x y => g x > g y ∧ g x > j y ∧ j x > g y ∧ j x > j y)

theorem flip_blocks {m : Nat} {g j : Nat → Nat} {l : List Nat} (ok : Blocks m g j l) :
    Blocks m j g l := by
  refine ⟨?_,ok.2.imp ?_⟩
  · intro x hx
    have := ok.1 _ hx
    omega
  · intro x y h
    omega

theorem smaller {m x : Nat} {g j : Nat → Nat} {l : List Nat} (ok : Blocks m g j (x::l)) :
    Blocks (g x) g j l := by
  obtain ⟨high,tail⟩ := List.pairwise_cons.mp ok.2
  refine ⟨?_,tail⟩
  intro y hy
  have := ok.1 y (List.mem_cons_of_mem _ hy)
  have := high y hy
  omega

theorem choose_down {m : Nat} {g j : Nat → Nat} {l : List Nat} (ok : Blocks m g j l) :
    Down m (choose g j l) := by
  induction l generalizing m g j with
  | nil => simp [Down,choose]
  | cons x l ih =>
    have hi := ok.1 x List.mem_cons_self
    have next := ih (flip_blocks (smaller ok))
    rw [choose]
    refine ⟨List.pairwise_cons.mpr ⟨fun y hy => (next.2 _ hy).2,next.1⟩,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with same | mem
    · omega
    · have := next.2 _ mem
      omega

theorem blocks_order {m : Nat} {g j : Nat → Nat} {l : List Nat} {C : List Int}
    (ok : Blocks (m+1) g j l) (perm : (columns g j l ++ C).Perm (signs m))
    (zero : (columns g j l).sum = 0) : GrahamFor (2*m+1) C := by
  cases l with
  | nil => exact (Good.graham (D:=[]) ⟨perm,List.nodup_nil⟩)
  | cons x t =>
    let D := zig (choose g j (x::t)) ++ (-(j x:Int)) :: (zig (choose g j t)).reverse
    have p : D.Perm (columns g j (x::t)) := by
      apply List.Perm.trans _ (choose_perm _ _ _)
      conv => rhs; rhs; rw [choose,zig,List.map_cons,flip]
      exact ((List.reverse_perm (zig (choose g j t))).cons _).append_left _
    have hi := ok.1 x List.mem_cons_self
    have back := choose_down (flip_blocks (smaller (flip_blocks ok)))
    have qs : D.sum = 0 := (int_sum_perm p).trans zero
    exact (Good.graham (D:=D) ⟨(p.append_right _).trans perm,
        walk_simple (choose_down ok) back hi.2.2.1 (by omega) qs⟩)

#print axioms blocks_order
end Graham.Mirror
