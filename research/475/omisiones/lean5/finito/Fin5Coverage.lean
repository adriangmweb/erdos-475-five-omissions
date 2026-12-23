import Fin5Images

namespace Graham.Fin5.Wide
open Graham.Bridge

variable {p n low high bonus : Nat} {C : List Int}

private theorem certified_zero [NeZero p] (e : solved p = nonzeroSets p 5) : ZeroCase p 5 := by
  classical
  intro C canon len zero
  have E : (residues p C).map rep = C := by
    rw [residue_reps]
    exact List.map_congr_left (g:=id) (fun x hx =>
      normal (by have := canon.2 x hx;simp only [id_eq];omega)) |>.trans (List.map_id _)
  have simple : (residues p C).Nodup := List.Nodup.of_map rep (by rw [E];exact canon.1)
  have sum : (residues p C).sum=0 := by
    apply rep_inj
    rw [←sum_rep,E,rep_cast,zero]
    simp [rep]
  have nz : 0 ∉ residues p C := by
    intro h
    have d := (rep_map 0 (residues p C)).mpr h
    rw [E] at d
    have b := canon.2 _ d
    simp [rep] at b
  have H : (residues p C).toFinset ∈ solved p := by
    rw [e,nonzero_mem,List.toFinset_card_of_nodup simple,List.sum_toFinset id simple,
      List.map_id,sum,List.mem_toFinset]
    exact ⟨⟨by simpa [residues],rfl⟩,nz⟩
  obtain ⟨x,g,eq⟩ := (Finset.mem_filter.mp H).2
  have P : x.Perm (residues p C) := by
    apply (List.perm_ext_iff_of_nodup g.nodup simple).mpr
    intro a
    rw [←List.mem_toFinset,←List.mem_toFinset (l:=residues p C),eq]
  rw [←E]
  exact g.answer.congr (P.map rep)

/-- A finite certificate only needs the geometric gate theorem and exact
arithmetic. The normalized rows and optional extra orbit exhaust all
zero-sum five-element subsets, then the existing reduction applies. -/
theorem finish (h : Size p) (pr : IsPrime p) (gates : Solves p)
    (seg : Segment p n low high) (ex : Special p bonus)
    (cover : ways p 5 ≤ n*(p-1)+bonus) (canon : Canonical p C) (len : C.length=5) :
    GrahamFor p C := by
  classical
  let _ : NeZero p := ⟨Nat.ne_of_gt h.pos⟩
  have large := h.lo
  have total : (nonzeroSets p 5).card ≤ (solved p).card := by
    rw [count_exact pr (by omega)]
    exact Nat.le_trans cover (solved_lower pr gates (seg h pr) ex)
  have eq : solved p = nonzeroSets p 5 :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) total
  apply reduce_to_zero pr (odd_prime pr (by omega)) canon (by omega) (by omega)
  rw [len]
  exact certified_zero eq

#print axioms finish
end Graham.Fin5.Wide
