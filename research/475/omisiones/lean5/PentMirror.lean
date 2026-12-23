import PentMerge

/-! Any simple alternating walk fitting in a strip of width m-1
gives a cycle by reflecting a second copy, with bridges of size m. -/
namespace Graham.Pent
open Mirror

def points (l : List Nat) := (0:Int) :: partials (zig l)
def Narrow (m : Nat) (l : List Nat) : Prop :=
  (points l).Nodup ∧ ∀ x ∈ points l, ∀ y ∈ points l, x-y < (m:Int)

variable {m q a b : Nat} {l : List Nat}

theorem reflected (m : Nat) (l : List Nat) :
    partials (cycle m l) = (points l).map (fun x => (m:Int)-x) ++ (points l).reverse.map opp := by
  have eq : (zig (m::l) ++ (-(m:Int)) :: (zig l).reverse).sum = 0 := by
    rw [List.sum_append,List.sum_cons,List.sum_reverse,zig,List.sum_cons,sum_flip]
    omega
  rw [cycle,walk_ps eq,zig,ps_cons,ps_flip,List.map_map,points,List.map_cons,Int.sub_zero]
  rfl

theorem reflected_simple (h : Narrow m l) :
    ((partials (cycle m l)).map (modulo (2*m+1))).Nodup := by
  have bound := h.2
  rw [reflected]
  apply map_injective
  · rw [List.nodup_append]
    refine ⟨map_injective h.1 ?_,map_injective ((List.reverse_perm _).nodup_iff.mpr h.1) ?_,?_⟩
    · intro x _ y _ ha; omega
    · intro x _ y _ ha; unfold opp at ha; omega
    · intro x hx y hy e
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
      have := bound u hu v (List.mem_reverse.mp hv)
      unfold opp at e
      omega
  · intro x hx y hy eq
    have offset (z : Int) (mem : z ∈ (points l).map (fun w => (m:Int)-w) ++
          (points l).reverse.map opp) :
        ∃ w ∈ points l, z = (m:Int)-w ∨ z = -w := by
      rcases List.mem_append.mp mem with left | right
      · obtain ⟨u,h,rfl⟩ := List.mem_map.mp left
        exact ⟨u,h,Or.inl rfl⟩
      · obtain ⟨u,h,rfl⟩ := List.mem_map.mp right
        exact ⟨u,List.mem_reverse.mp h,Or.inr rfl⟩
    obtain ⟨u,hu,eu⟩ := offset x hx
    obtain ⟨v,hv,ev⟩ := offset y hy
    have := bound u hu v hv
    have := bound v hv u hu
    exact close_eq (by omega) (by omega) eq

theorem reflected_good (h : Narrow m l)
    (all : (q::m::l).Perm (List.range' 1 m)) :
    Good m [-(q:Int),q] (cycle m l) := by
  refine ⟨?_,reflected_simple h⟩
  apply List.Perm.trans ((cycle_perm m l).append_right _)
  apply List.Perm.trans _ ((all.map Int.ofNat).append (all.map negStep))
  rw [signed,List.perm_iff_count]
  intro j
  simp only [List.map_cons,List.count_append,List.count_cons,List.count_nil,negStep,Int.ofNat_eq_natCast]
  omega

def Adj (a b : Nat) (l : List Nat) := Run a b l ∨ Run b a l

theorem reflect_touch (m : Nat) (adj : Adj a b l) : Touch (a:Int) (-(b:Int)) (cycle m l) := by
  rcases adj with left|right
  · exact (inside left).1
  · exact Or.symm (inside right).2

theorem both_signs (m : Nat) {x y : Int} (adj : Adj x.natAbs y.natAbs l)
    (mixed : (0 < x ∧ y < 0) ∨ (x < 0 ∧ 0 < y)) :
    Touch x y (cycle m l) := by
  rcases mixed with h|h
  · have := reflect_touch m adj
    rwa [show (x.natAbs:Int) = x by omega,show -(y.natAbs:Int) = y by omega] at this
  · have := reflect_touch m (a:=y.natAbs) (b:=x.natAbs) (l:=l) (Or.symm adj)
    rw [show (y.natAbs:Int) = y by omega,show -(x.natAbs:Int) = x by omega] at this
    exact Or.symm this

#print axioms reflected_good
end Graham.Pent
