import Cuatro
namespace Graham.Mirror

variable {p m : Nat} {C : List Int} {x : Int}

theorem trivial_end (c : Canonical p C) (tiny : p ≤ C.length+2) :
    GrahamFor p C := by
  let D := (nonzero p).filter (fun a => decide (a ∉ C))
  have mem (a : Int) : a ∈ D ↔ a ∈ nonzero p ∧ a ∉ C := by simp [D]
  have ok : (D++C).Nodup := by
    refine List.nodup_append.mpr ⟨List.Pairwise.filter _ (nonzero_simple _),c.1,?_⟩
    intro x hx y hy e
    exact ((mem _).mp hx).2 (e ▸ hy)
  have full : (D++C).Perm (nonzero p) := by
    rw [List.perm_ext_iff_of_nodup ok (nonzero_simple _)]
    intro a
    rw [List.mem_append,mem]
    by_cases inside : a ∈ C
    · exact iff_of_true (Or.inr inside) (mem_nonzero.mpr (c.2 a inside))
    · simp [inside]
  have len := full.length_eq
  rw [List.length_append,nonzero,List.length_map,List.length_range'] at len
  refine ⟨D,by rwa [canonical_mod c],?_⟩
  generalize D = E at len ⊢
  cases E with
  | nil => exact List.nodup_nil
  | cons a t =>
    rw [List.length_cons] at len
    have := List.eq_nil_of_length_eq_zero (l:=t) (by omega)
    rw [this,ps_cons]
    simp [show partials [] = [] from rfl]

theorem none_missing (m : Nat) : GrahamFor (2*m+1) [] :=
  symmetric ⟨List.nodup_nil,by simp⟩ (by simp [Balanced])

theorem one_missing (m : Nat) (c : Canonical (2*m+1) [x]) :
    GrahamFor (2*m+1) [x] := by
  obtain ⟨D,pr,simple⟩ := none_missing m
  rw [List.map_nil,List.append_nil] at pr
  have full : modulo (2*m+1) D.sum = 0 := by
    rw [int_sum_perm pr,sum_nonzero (by omega)]
  have hit := pr.mem_iff.mpr (mem_nonzero.mpr (c.2 x List.mem_cons_self))
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hit
  rw [show u++x::v=u++[x]++v by simp] at full simple pr
  have turn := rotate full simple
  have perm := List.perm_append_comm.trans pr
  rw [←List.append_assoc] at turn perm
  refine ⟨v++u,by rwa [canonical_mod c],?_⟩
  rw [ps_append,List.map_append] at turn
  exact (List.nodup_append.mp turn).1

theorem two_zero (pr : IsPrime (2*m+1)) : ZeroCase (2*m+1) 2 := by
  intro C c len zero
  match C with
  | [x,y] =>
    rw [show [x,y].sum=x+y by simp] at zero
    have cop := pr.coprime (a:=1) (by decide) pr.1
    have g := f_valid c cop
    simp only [List.map_cons,List.map_nil] at g
    apply undo pr cop
    apply symmetric g
    have e : f m 1 x = -(f m 1 y) := pair_zero (g.inside _ (by simp)) (g.inside _ (by simp))
      ((f_pair m 1 x y).trans (f_zero _ _ zero))
    intro w hw
    simp at hw ⊢
    omega
  | [] | [_] | _::_::_::_ => simp at len

end Graham.Mirror

namespace Graham
open Mirror

/-- El complemento de como máximo cuatro omisiones, sin umbral para el primo. -/
theorem through_four {p : Nat} {C : List Int} (pr : IsPrime p) (c : Canonical p C)
    (small : C.length ≤ 4) : GrahamFor p C := by
  by_cases tiny : p ≤ C.length+2
  · exact trivial_end c tiny
  have odd := odd_prime pr (by omega)
  obtain ⟨m,rfl⟩ : ∃ m, p = 2*m+1 := ⟨p/2,by omega⟩
  by_cases low : 2 ≤ C.length
  · apply reduce_to_zero pr odd c low (by omega)
    rcases (show C.length = 2 ∨ C.length = 3 ∨ C.length = 4 by omega) with h|h|h
    · rw [h]; exact two_zero pr
    · rw [h]; exact three_zero pr
    · rw [h]; exact four_zero pr (by omega)
  cases C with
  | nil => exact none_missing m
  | cons x t =>
    rw [List.length_cons] at low
    have := List.eq_nil_of_length_eq_zero (l:=t) (by omega)
    subst t
    exact one_missing m c

#print axioms through_four
end Graham
