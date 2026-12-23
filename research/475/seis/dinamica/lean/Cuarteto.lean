import Unidad
namespace Graham.Mirror

variable {m a b : Nat}

def quartet (a b : Nat) : List Int := [(a:Int)+1,-(a:Int),-((b:Int)+1),(b:Int)]

theorem order_pair (la : 2 ≤ a) (lb : 2 ≤ b) (hi : a < m) (large : b+1 < a) :
    ∃ D, Good m (quartet a b) D := by
  have base : Valid m [1,-1] := by
    refine ⟨by decide,?_⟩
    intro x hx
    rw [signs_mem]
    simp at hx
    omega
  have bal : Balanced [1,-1] := by
    intro x hx
    simp at hx ⊢
    omega
  have all (x : Nat) (min : 2 ≤ x) (max : x ≤ m) : x ∈ descend m [1,-1] := by
    rw [descend_mem]
    simp
    omega
  obtain ⟨h,t,e,le,g,touch⟩ :=
    create base bal (all (a+1) (by omega) hi) (all a la (by omega))
  have down := (descend_down m [1,-1]).1
  have t1 := all (b+1) (by omega) (by omega)
  have t2 := all b lb (by omega)
  rw [e] at down t1 t2
  have neg := negative_pair down t1 t2 (by omega)
  have adj : Good m [(a:Int)+1 + -(a:Int), -((b:Int)+1) + (b:Int)] (cycle h t) := by
    rw [show (a:Int)+1 + -(a:Int) = 1 by omega,show -((b:Int)+1) + b = -1 by omega]
    exact g
  refine two_merges adj touch neg ?_
  omega

theorem swap_quartet (a b : Nat) :
    (quartet a b).Perm ((quartet b a).map opp) := by
  simp only [quartet,List.map_cons,List.map_nil,opp,Int.neg_neg]
  exact List.perm_append_comm (l₁:=[(a:Int)+1,-(a:Int)]) (l₂:=[-((b:Int)+1),(b:Int)])

theorem both_pairs (la : 2 ≤ a) (lb : 2 ≤ b) (hi : a < m) (hj : b < m) (sep : a+1 < b ∨ b+1 < a) :
    GrahamFor (2*m+1) (quartet a b) := by
  by_cases small : b < a
  · obtain ⟨D,g⟩ := order_pair la lb hi (by omega)
    exact g.graham
  · obtain ⟨D,g⟩ := order_pair lb la hj (by omega)
    exact (g.negate.change (swap_quartet _ _)).graham

#print axioms one_pair
#print axioms both_pairs
end Graham.Mirror
