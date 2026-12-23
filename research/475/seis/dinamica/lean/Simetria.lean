import Espejo
namespace Graham.Mirror

theorem reversed (D : List Int) :
    (0::partials D.reverse).map (translate (-D.sum)) =
    (0::partials D).reverse.map opp := by
  induction D with
  | nil => decide
  | cons x t ih =>
    have cat : 0::partials (x::t) = 0::(0::partials t).map (translate x) := by
      simp [ps_cons,translate]
    have endcat : 0::partials (x::t).reverse = (0::partials t.reverse)++[t.sum+x] := by
      rw [List.reverse_cons,ps_append,List.cons_append,List.sum_reverse]
      simp [ps_cons,show partials [] = [] from rfl,translate]
    have comp : translate (-(x+t.sum)) = translate (-x) ∘ translate (-t.sum) :=
      funext (fun z => by simp [translate]; omega)
    rw [endcat,List.sum_cons,List.map_append,comp,←List.map_map,ih,List.map_map,cat]
    conv => rhs; rw [List.reverse_cons,←List.map_reverse,List.map_append,List.map_map]
    have eq : translate (-x) ∘ opp = opp ∘ translate x :=
      funext (fun z => by simp [opp,translate]; omega)
    rw [eq]
    congr 1
    simp [translate,opp]
    omega

theorem walk_ps {P Q : List Int} {d : Int} (sum : (P++d::Q.reverse).sum=0) :
    partials (P++d::Q.reverse) = partials P ++ (0::partials Q).reverse.map opp := by
  rw [List.sum_append,List.sum_cons,List.sum_reverse] at sum
  have add : translate P.sum ∘ translate d = translate (-Q.sum) :=
    funext (fun z => by simp [translate]; omega)
  rw [ps_append,←reversed,ps_cons,List.map_cons,List.map_map,add,List.map_cons]
  congr 2
  simp [translate]
  omega

/-- Se admiten listas decrecientes diferentes en la ida y la vuelta. -/
theorem walk_simple {h m : Nat} {u l : List Nat} {d : Int}
    (full : Down (m+1) u) (down : Down h l) (pos : 0 < h) (le : h ≤ m)
    (sum : (zig u++d::(zig l).reverse).sum=0) :
    ((partials (zig u++d::(zig l).reverse)).map (modulo (2*m+1))).Nodup := by
  obtain ⟨left,height⟩ := zig_simple _ _ full
  obtain ⟨inner,low⟩ := zig_simple _ _ down
  have start : (0::partials (zig l)).Nodup := by
    rw [List.nodup_cons]
    exact ⟨fun h => (Int.lt_irrefl _) (low 0 h).1,inner⟩
  have right : ((0::partials (zig l)).reverse.map opp).Nodup := by
    apply map_injective ((List.reverse_perm _).nodup_iff.mpr start)
    intro x _ y _ e
    unfold opp at e
    omega
  have range (x : Int) (hx : x ∈ (0::partials (zig l)).reverse.map opp) :
      -(m:Int) < x ∧ x ≤ 0 := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    unfold opp
    rcases List.mem_cons.mp (List.mem_reverse.mp hy) with eq | mem
    · omega
    · have := low y mem
      omega
  rw [walk_ps sum]
  apply map_injective
  · rw [List.nodup_append]
    refine ⟨left,right,?_⟩
    intro x hx y hy
    have := height x hx
    have := range y hy
    omega
  · intro x hx y hy eq
    have bounds (z : Int) (hz : z ∈ partials (zig u) ++
        (0::partials (zig l)).reverse.map opp) : -(m:Int) < z ∧ z ≤ (m:Int) := by
      rcases List.mem_append.mp hz with a | b
      · have := height z a
        omega
      · have := range z b
        omega
    have := bounds x hx
    have := bounds y hy
    exact close_eq (by omega) (by omega) eq

theorem cycle_simple {h m : Nat} {l : List Nat} (down : Down h l)
    (pos : 0 < h) (le : h ≤ m) :
    ((partials (cycle h l)).map (modulo (2*m+1))).Nodup := by
  have full : Down (m+1) (h::l) := by
    refine ⟨List.pairwise_cons.mpr ⟨fun x hx => (down.2 x hx).2,down.1⟩,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with same | mem
    · omega
    · have := down.2 x mem
      omega
  unfold cycle
  apply walk_simple full down pos le
  rw [List.sum_append,List.sum_cons,List.sum_reverse,zig,List.sum_cons,sum_flip]
  omega

#print axioms cycle_simple
end Graham.Mirror
