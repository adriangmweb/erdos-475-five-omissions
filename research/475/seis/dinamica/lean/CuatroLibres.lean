import Sustituir
namespace Graham.Mirror

variable {m : Nat} {C : List Int}

theorem split_unit (pr : IsPrime (2*m+1)) (c : Canonical (2*m+1) C)
    (s : SplitFour (2*m+1) C) (one : modulo (2*m+1) C.sum = 1)
    (low : 2 ≤ C.length) (high : C.length+2 < 2*m+1) : GrahamFor (2*m+1) C := by
  let p := 2*m+1
  have odd : p%2 = 1 := by unfold p; omega
  have len := (loose_small c).mp s
  by_cases few : (loose p C).length ≤ 2
  · obtain ⟨x,hx,gt,out⟩ := missing_pred pr c one low high
    apply picked odd c one x hx gt out
    intro d _ zero
    exact split_zero pr d ((loose_small d).mpr (Nat.le_trans (after c d)
      (Nat.add_le_add_right few 2))) zero
  obtain ⟨B,perm,sym⟩ := loose_parts (2*m+1) C
  have full := reorder c perm.symm
  have bound := perm.length_eq
  rw [List.length_append] at bound
  rw [int_sum_perm perm,List.sum_append,mod_add,sym.zero (right_ok full),
    Int.add_zero,mod_mod] at one
  have ones : modulo p C.sum = 1 := by
    unfold p
    rw [int_sum_perm perm,List.sum_append,mod_add,sym.zero (right_ok full),
      Int.add_zero,mod_mod]
    exact one
  unfold p at few
  obtain ⟨x,inside,gt,out⟩ := missing_pred pr (left_ok full) one (by omega) (by omega)
  obtain ⟨hx,neg⟩ := (loose_mem _ _ _).mp inside
  by_cases hit : x-1 ∈ C
  · have right : (p:Int)-(x-1) ∈ C := by
      by_cases exists_neg : (p:Int)-(x-1) ∈ C
      · exact exists_neg
      · exact (out ((loose_mem _ _ _).mpr ⟨hit,exists_neg⟩)).elim
    have := c.2 x hx
    have big : 1 < (p:Int)-(x-1) := by unfold p; omega
    apply picked odd c ones _ right big (by
      rwa [show (p:Int)-(x-1)-1=(p:Int)-x by omega])
    intro d _ zero
    exact split_zero pr d ((loose_small d).mpr
      (Nat.le_trans (replace_partner c inside hit rfl d) len)) zero
  · apply picked odd c ones _ hx gt hit
    intro d _ zero
    exact split_zero pr d ((loose_small d).mpr
      (Nat.le_trans (replace_loose c inside d) len)) zero

theorem solve_split (pr : IsPrime (2*m+1)) (c : Canonical (2*m+1) C)
    (s : SplitFour (2*m+1) C) (low : 2 ≤ C.length) (high : C.length+2 < 2*m+1) :
    GrahamFor (2*m+1) C := by
  by_cases z : modulo (2*m+1) C.sum = 0
  · exact split_zero pr c s z
  obtain ⟨k,cop,one⟩ := normalize pr z
  rw [scale_sum] at one
  exact unscale (split_unit pr (c.scaled (by omega) cop) (s.scaled c cop) one
      (by simpa using low) (by simpa using high)) pr cop

end Graham.Mirror

namespace Graham
open Mirror

/-- Se admiten arbitrariamente muchas parejas opuestas y hasta cuatro
omisiones adicionales sin pareja, incluida la suma no nula. -/
theorem four_loose {p : Nat} {C : List Int} (pr : IsPrime p) (c : Canonical p C)
    (few : (loose p C).length ≤ 4) : GrahamFor p C := by
  by_cases small : C.length ≤ 4
  · exact through_four pr c small
  by_cases tiny : p ≤ C.length+2
  · exact trivial_end c tiny
  have odd := odd_prime pr (by omega)
  obtain ⟨m,rfl⟩ : ∃ m, p = 2*m+1 := ⟨p/2,by omega⟩
  exact solve_split pr c ((loose_small c).mpr few) (by omega) (by omega)

#print axioms four_loose
end Graham
