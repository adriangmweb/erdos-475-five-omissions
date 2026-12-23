import Emparejar
namespace Graham.Mirror

variable {m p k : Nat} {C : List Int} {x y z u : Int}

theorem safe (cop : (2*m+1).Coprime k) (clean : ¬Arrow (2*m+1) x y) :
    f m k x + (f m k x + f m k y) ≠ 0 := by
  intro eq
  have bal : scale (2*m+1) k (2*x+y) = scale (2*m+1) k 0 := by
    rw [show 2*x+y=x+(x+y) by omega,scale_add,←f_mod _ _ x,←f_pair,
        ←mod_add,eq,scale_zero]
    simp [modulo]
  have e := scale_cancel cop bal
  rw [show modulo (2*m+1) 0 = 0 by simp [modulo]] at e
  exact clean (Int.dvd_of_emod_eq_zero e)

theorem clean_pair (cop : (2*m+1).Coprime k) (clean : ¬Bad (2*m+1) x y)
    (w : Int) (mem : w ∈ [f m k x,f m k y]) :
    w + (f m k x + f m k y) ≠ 0 := by
  simp at mem
  rcases mem with e|e
  · rw [e]
    exact safe cop (fun h => clean (Or.inl h))
  · rw [e,Int.add_comm (f m k x)]
    exact safe cop (fun h => clean (Or.inr h))

theorem four_unit (cop : (2*m+1).Coprime k) (v : Valid m ([x,y,z,u].map (f m k)))
    (first : ¬Bad (2*m+1) x y) (second : ¬Bad (2*m+1) z u)
    (one : f m k x + f m k y = 1) (minus : f m k z + f m k u = -1) :
    GrahamFor (2*m+1) ([x,y,z,u].map (f m k)) := by
  obtain ⟨a,pa⟩ := arrange one
  obtain ⟨b,pb⟩ := arrange_neg minus
  have perm : (quartet a b).Perm ([x,y,z,u].map (f m k)) := pa.append pb
  have d := v.perm perm
  have aa := signs_range (d.inside ((a:Int)+1) (by simp [quartet]))
  have bb := signs_range (d.inside (-((b:Int)+1)) (by simp [quartet]))
  have ra := signs_range (d.inside (-(a:Int)) (by simp [quartet]))
  have rb := signs_range (d.inside (b:Int) (by simp [quartet]))
  have xa := clean_pair cop first (-(a:Int)) (pa.mem_iff.mp (by simp))
  have xb := clean_pair cop second (b:Int) (pb.mem_iff.mp (by simp))
  by_cases same : a=b
  · have sym : Balanced (quartet a b) := by
      intro w hw
      simp [quartet] at hw ⊢
      omega
    exact change (symmetric d sym) perm.symm
  have sep : a+1 < b ∨ b+1 < a := by
    have nd := d.simple
    simp [quartet] at nd
    omega
  exact change (both_pairs (a:=a) (b:=b) (by omega) (by omega) (by omega) (by omega) sep) perm.symm

theorem balanced_four (v : Valid m [x,y,z,u]) (eq : x = -y) (eq' : z = -u) :
    GrahamFor (2*m+1) [x,y,z,u] := by
  apply symmetric v
  intro w hw
  simp at hw ⊢
  omega

theorem four_parts (pr : IsPrime (2*m+1)) (c : Canonical (2*m+1) [x,y,z,u])
    (sum : modulo (2*m+1) [x,y,z,u].sum = 0)
    (clean : ¬Bad (2*m+1) x y ∧ ¬Bad (2*m+1) z u) :
    GrahamFor (2*m+1) [x,y,z,u] := by
  rw [show [x,y,z,u].sum=x+y+(z+u) by simp; omega] at sum
  by_cases zero : modulo (2*m+1) (x+y) = 0
  · have other : modulo (2*m+1) (z+u) = 0 := by
      rwa [mod_add,zero,Int.zero_add,mod_mod] at sum
    have cop := pr.coprime (a:=1) (by decide) pr.1
    have g := f_valid c cop
    simp only [List.map_cons,List.map_nil] at g
    apply undo pr cop
    apply balanced_four g
    · exact pair_zero (g.inside _ (by simp)) (g.inside _ (by simp))
        ((f_pair m 1 x y).trans (f_zero _ _ zero))
    · exact pair_zero (g.inside _ (by simp)) (g.inside _ (by simp))
        ((f_pair m 1 z u).trans (f_zero _ _ other))
  obtain ⟨k,cop,one⟩ := normalize pr zero
  have v := f_valid c cop
  apply undo pr cop
  refine four_unit cop v clean.1 clean.2 ?_ ?_ <;>
    simp only [List.map_cons,List.map_nil] at v
  · have ne : f m k x ≠ f m k y :=
      fun h => (List.nodup_cons.mp v.simple).1 (List.mem_cons.mpr (Or.inl h))
    exact pair_value (v.inside _ (by simp)) (v.inside _ (by simp)) ne
      ((f_pair m k x y).trans one)
  · have ne : f m k z ≠ f m k u := by
      have nd := (List.nodup_cons.mp (List.nodup_cons.mp v.simple).2).2
      exact fun h => (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (Or.inl h))
    exact negative_value (v.inside _ (by simp)) (v.inside _ (by simp)) ne
      ((f_pair m k z u).trans (compensate one (f_zero _ _ sum)))

theorem four_zero (pr : IsPrime (2*m+1)) (large : 3 < 2*m+1) : ZeroCase (2*m+1) 4 := by
  intro C c len zero
  match C with
  | [x,y,z,u] =>
    rcases matching pr large c with h|h|h
    · exact four_parts pr c zero h
    · have perm : [x,z,y,u].Perm [x,y,z,u] := (List.Perm.swap _ _ _).cons _
      exact change (four_parts pr (reorder c perm) (by rwa [int_sum_perm perm]) h) perm.symm
    · have perm : [x,u,y,z].Perm [x,y,z,u] :=
        (List.perm_append_comm (l₁:=[u]) (l₂:=[y,z])).cons _
      exact change (four_parts pr (reorder c perm) (by rwa [int_sum_perm perm]) h) perm.symm
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at len

#print axioms four_zero
end Graham.Mirror
