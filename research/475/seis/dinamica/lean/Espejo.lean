import General

namespace Graham.Mirror

/-- El recorrido por las magnitudes decrecientes alterna los signos. -/
def zig : List Nat → List Int
 | [] => []
 | a :: l => (a:Int) :: (zig l).map opp

def signed (l : List Nat) := l.map Int.ofNat ++ l.map negStep

def cycle (h : Nat) (l : List Nat) :=
  zig (h::l) ++ (-(h:Int)) :: (zig l).reverse

def Down (h : Nat) (l : List Nat) : Prop :=
  l.Pairwise (· > ·) ∧ ∀ x ∈ l, 0 < x ∧ x < h

theorem flip (D : List Int) : (D.map opp).map opp = D := by
  rw [List.map_map,show opp ∘ opp = id from funext (fun z => Int.neg_neg z),List.map_id]

theorem zig_perm (l : List Nat) : (zig l ++ (zig l).map opp).Perm (signed l) := by
  induction l with
  | nil => exact List.Perm.refl []
  | cons a t ih =>
    rw [zig,List.map_cons,flip]
    have same := List.perm_append_comm.trans ih
    rw [signed,List.map_cons,List.map_cons,List.cons_append]
    apply List.Perm.cons
    exact (List.perm_middle.trans (same.cons _)).trans List.perm_middle.symm

theorem cycle_perm (h : Nat) (l : List Nat) : (cycle h l).Perm (signed (h::l)) := by
  apply List.Perm.trans _ (zig_perm _)
  rw [cycle,zig,List.map_cons,flip]
  exact ((List.reverse_perm (zig l)).cons _).append_left _

theorem ps_flip (D : List Int) :
    partials (D.map opp) = (partials D).map opp := by
  induction D with
  | nil => rfl
  | cons x t ih =>
    rw [List.map_cons,ps_cons,ih,ps_cons,List.map_cons,List.map_map,List.map_map]
    congr 2
    exact funext (fun y => by simp [opp,translate]; omega)

theorem sum_flip (D : List Int) : (D.map opp).sum = -D.sum := by
  induction D with
  | nil => decide
  | cons x t ih =>
    rw [List.map_cons,List.sum_cons,List.sum_cons,ih]
    unfold opp
    omega

theorem zig_simple (h : Nat) (l : List Nat) (down : Down h l) :
    (partials (zig l)).Nodup ∧ ∀ x ∈ partials (zig l), 0 < x ∧ x < (h:Int) := by
  induction l generalizing h with
  | nil => simp [zig,show partials [] = [] from rfl]
  | cons a t ih =>
    obtain ⟨less,tail⟩ := List.pairwise_cons.mp down.1
    have bound := down.2 a (by simp)
    obtain ⟨simple,range⟩ := ih a ⟨tail,fun x hx =>
      ⟨(down.2 x (List.mem_cons_of_mem _ hx)).1,less x hx⟩⟩
    rw [zig,ps_cons,ps_flip,List.map_map]
    constructor
    · rw [List.nodup_cons]
      constructor
      · intro hx
        obtain ⟨x,xt,eq⟩ := List.mem_map.mp hx
        have := range x xt
        change (a:Int) + -x = a at eq
        omega
      · apply map_injective simple
        intro x _ y _ eq
        change (a:Int) + -x = (a:Int) + -y at eq
        omega
    · intro x hx
      rcases List.mem_cons.mp hx with same | mem
      · omega
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
        have := range y hy
        simp only [Function.comp_apply,translate,opp]
        omega

end Graham.Mirror
