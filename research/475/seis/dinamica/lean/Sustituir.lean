import Resto
namespace Graham.Mirror

variable {p m : Nat} {C : List Int} {x y : Int}

theorem loose_mem (p : Nat) (C : List Int) (x : Int) :
    x ∈ loose p C ↔ x ∈ C ∧ (p:Int)-x ∉ C := by simp [loose]

theorem loose_parts (p : Nat) (C : List Int) :
    ∃ B, C.Perm (loose p C++B) ∧ Paired p B := by
  let test := fun x => decide ((p:Int) - x ∉ C)
  let B := C.filter (fun x => !test x)
  refine ⟨B,(List.filter_append_perm test C).symm,?_⟩
  have mem (x : Int) : x ∈ B ↔ x ∈ C ∧ (p:Int)-x ∈ C := by simp [B,test]
  intro x hx
  obtain ⟨h,n⟩ := (mem x).mp hx
  exact (mem _).mpr ⟨n,by rwa [show (p:Int)-((p:Int)-x)=x by omega]⟩

theorem loose_small (c : Canonical p C) :
    SplitFour p C ↔ (loose p C).length ≤ 4 := by
  constructor
  · rintro ⟨T,B,perm,len,sym⟩
    have nd : (loose p C).Nodup := List.Pairwise.filter _ c.1
    refine Nat.le_trans (nd.length_le_of_subset (l₂:=T) ?_) len
    intro x hx
    obtain ⟨inside,neg⟩ := (loose_mem _ _ _).mp hx
    have e := List.mem_append.mp (perm.mem_iff.mp inside)
    exact e.resolve_right (fun b => neg (perm.mem_iff.mpr (List.mem_append.mpr (Or.inr (sym _ b)))))
  · intro len
    obtain ⟨B,perm,sym⟩ := loose_parts p C
    exact ⟨_,_,perm,len,sym⟩

theorem after (c : Canonical p C) (d : Canonical p ((x-1)::C.erase x)) :
    (loose p ((x-1)::C.erase x)).length ≤ (loose p C).length + 2 := by
  have nd : (loose p ((x-1)::C.erase x)).Nodup := List.Pairwise.filter _ d.1
  let l := (x-1)::((p:Int)-x)::loose p C
  have sub : loose p ((x-1)::C.erase x) ⊆ l := by
    intro w hw
    obtain ⟨mem,absent⟩ := (loose_mem _ _ _).mp hw
    rcases List.mem_cons.mp mem with e|e
    · exact List.mem_cons.mpr (Or.inl e)
    · apply List.mem_cons_of_mem
      by_cases eq : w = (p:Int)-x
      · exact List.mem_cons.mpr (Or.inl eq)
      · refine List.mem_cons_of_mem _ ((loose_mem _ _ _).mpr ⟨List.mem_of_mem_erase e,?_⟩)
        intro neg
        exact absent (List.mem_cons_of_mem _ (c.1.mem_erase_iff.mpr ⟨by omega,neg⟩))
  exact nd.length_le_of_subset sub

theorem replace_loose (c : Canonical p C) (inside : x ∈ loose p C)
    (d : Canonical p ((x-1)::C.erase x)) :
    (loose p ((x-1)::C.erase x)).length ≤ (loose p C).length := by
  have nd : (loose p ((x-1)::C.erase x)).Nodup := List.Pairwise.filter _ d.1
  have sub : loose p ((x-1)::C.erase x) ⊆ (x-1)::(loose p C).erase x := by
    intro w hw
    obtain ⟨mem,absent⟩ := (loose_mem _ _ _).mp hw
    rcases List.mem_cons.mp mem with e|e
    · exact List.mem_cons.mpr (Or.inl e)
    · obtain ⟨ne,orig⟩ := c.1.mem_erase_iff.mp e
      refine List.mem_cons_of_mem _ ((List.mem_erase_of_ne ne).mpr ((loose_mem _ _ _).mpr ⟨orig,?_⟩))
      intro neg
      have n : (p:Int)-w ≠ x := by
        intro q
        exact ((loose_mem _ _ _).mp inside).2 (by rwa [show (p:Int)-x=w by omega])
      exact absent (List.mem_cons_of_mem _ (c.1.mem_erase_iff.mpr ⟨n,neg⟩))
  have bound := nd.length_le_of_subset sub
  rw [List.length_cons,List.length_erase_of_mem inside] at bound
  have := List.length_pos_of_mem inside
  omega

/-- El predecesor x−1 está en una pareja. Se cambia su opuesto y se
forma en su lugar la pareja de x. -/
theorem replace_partner (c : Canonical p C) (inside : x ∈ loose p C)
    (prev : x-1 ∈ C) (link : y = (p:Int) - (x-1)) (d : Canonical p ((y-1)::C.erase y)) :
    (loose p ((y-1)::C.erase y)).length ≤ (loose p C).length := by
  have nd : (loose p ((y-1)::C.erase y)).Nodup := List.Pairwise.filter _ d.1
  obtain ⟨a,b⟩ := (loose_mem _ _ _).mp inside
  have sub : loose p ((y-1)::C.erase y) ⊆ (x-1)::(loose p C).erase x := by
    intro w hw
    obtain ⟨mem,absent⟩ := (loose_mem _ _ _).mp hw
    have nx : w ≠ x := fun e => absent (List.mem_cons.mpr (Or.inl (by omega)))
    have n : x ≠ y := by
      intro q
      have code : (p:Int)-x = x-1 := by omega
      exact b (by rw [code]; exact prev)
    rcases List.mem_cons.mp mem with e|e
    · exact (absent (List.mem_cons_of_mem _ (c.1.mem_erase_iff.mpr ⟨by omega,by
        rwa [show (p:Int)-w=x by omega]⟩))).elim
    by_cases q : w=x-1
    · exact List.mem_cons.mpr (Or.inl q)
    · refine List.mem_cons_of_mem _ ((List.mem_erase_of_ne nx).mpr ((loose_mem _ _ _).mpr
          ⟨List.mem_of_mem_erase e,?_⟩))
      intro neg
      exact absent (List.mem_cons_of_mem _ (c.1.mem_erase_iff.mpr ⟨by omega,neg⟩))
  have bound := nd.length_le_of_subset sub
  rw [List.length_cons,List.length_erase_of_mem inside] at bound
  have := List.length_pos_of_mem inside
  omega

end Graham.Mirror
