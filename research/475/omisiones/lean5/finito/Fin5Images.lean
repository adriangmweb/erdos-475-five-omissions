import Fin5Bridge

namespace Graham.Fin5.Wide

variable {p n low high bonus : Nat} [NeZero p] {v w : Five} {a b : ZMod p}

def scalars (p : Nat) [NeZero p] : Finset (ZMod p) := Finset.univ.erase 0

theorem scalar_nz (h : a ∈ scalars p) : a ≠ 0 := (Finset.mem_erase.mp h).1

theorem scalars_card : (scalars p).card = p-1 := by
  rw [scalars,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,ZMod.card]

def dilate (v : Five) (a : ZMod p) : Finset (ZMod p) := ((v.vec p).map (a*·)).toFinset

def orbit (p : Nat) [NeZero p] (v : Five) : Finset (Finset (ZMod p)) :=
  (scalars p).image (dilate v)

open Classical in
noncomputable def solved (p : Nat) [NeZero p] : Finset (Finset (ZMod p)) :=
  (nonzeroSets p 5).filter (fun S => ∃ x : List (ZMod p), Good x ∧ x.toFinset=S)

theorem solved_dilate (pr : IsPrime p) (g : Good (v.vec p)) (ha : a ∈ scalars p) :
    dilate v a ∈ solved p := by
  classical
  have E := g.scaled a pr (scalar_nz ha)
  exact Finset.mem_filter.mpr ⟨E.finite,_,E,rfl⟩

theorem solved_orbit (pr : IsPrime p) (g : Good (v.vec p)) : orbit p v ⊆ solved p := by
  intro X hx
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  exact solved_dilate pr g ha

theorem dilate_eq (pr : IsPrime p) (g : Good (v.vec p)) (f : Good (w.vec p))
    (ha : a ∈ scalars p) (hb : b ∈ scalars p) (eq : dilate v a = dilate w b) :
    Aligned p a b (score p v) (score p w) :=
  aligned g.zero f.zero ((g.scaled a pr (scalar_nz ha)).perm (f.scaled b pr (scalar_nz hb)) eq)

/-- Each scale sends one fixed nonzero residue to a different residue in
its image. Thus at most five scales can have any given image. -/
theorem orbit_bound (pr : IsPrime p) (g : Good (v.vec p)) : (p-1)/5 ≤ (orbit p v).card := by
  classical
  let sets := orbit p v
  let pairs : Finset (Sigma (fun _ : Finset (ZMod p) => ZMod p)) := sets.sigma (fun S => S)
  have size : pairs.card = sets.card * 5 := by
    unfold pairs
    rw [Finset.card_sigma]
    apply Finset.sum_const_nat
    intro S h
    have d := solved_orbit pr g h
    exact (nonzero_mem.mp (Finset.mem_filter.mp d).1).1.1
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil (v.vec p)
    (fun e => by have d := g.len;rw [e] at d;contradiction)
  have U := unit_of_nz pr (show z≠0 by rintro rfl;exact g.nz hz)
  have lower : (scalars p).card ≤ pairs.card := by
    apply Finset.card_le_card_of_injOn (fun a => ⟨dilate v a,a*z⟩)
    · intro a ha
      exact Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨a,ha,rfl⟩,
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,hz,rfl⟩)⟩
    · intro a ha b hb e
      exact U.mul_right_cancel (eq_of_heq (Sigma.mk.inj e).2)
  rw [size,scalars_card,Nat.mul_comm] at lower
  exact Nat.div_le_of_le_mul lower

theorem span_images (pr : IsPrime p) (gates : Solves p) (sp : Span p n low high) :
    ∃ S : Finset (Finset (ZMod p)), S ⊆ solved p ∧ S.card=n*(p-1) ∧
      ∀ w : Five, Good (w.vec p) → (score p w).h=0 → (score p w).i=0 → (score p w).j=0 →
        Disjoint S (orbit p w) := by
  obtain ⟨u,F,L⟩ := sp
  have ok (i : Nat) (hi : i<n) : Good ((u i).vec p) := (F i hi).1.good pr gates
  let dom := Finset.range n ×ˢ scalars p
  let act (x : Nat × ZMod p) := dilate (u x.1) x.2
  have split {x : Nat × ZMod p} (h : x ∈ dom) : x.1<n ∧ x.2 ∈ scalars p := by
    rw [show dom=Finset.range n ×ˢ scalars p from rfl,Finset.mem_product,Finset.mem_range] at h
    exact h
  have R := fun v : Five => score_valid (NeZero.pos p) v
  refine ⟨dom.image act,?_,?_,?_⟩
  · intro X hX
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨hx,ha⟩ := split hx
    exact solved_dilate pr (ok _ hx) ha
  · have inj : Set.InjOn act ↑dom := by
      intro x hx y hy e
      obtain ⟨ix,ha⟩ := split hx
      obtain ⟨iy,hb⟩ := split hy
      have A := dilate_eq pr (ok _ ix) (ok _ iy) ha hb e
      obtain ⟨a,K⟩ := A.unique pr (unit_of_nz pr (scalar_nz ha)) (unit_of_nz pr (scalar_nz hb))
        (R _) (R _) (F _ ix).2.1 (F _ iy).2.1
      refine Prod.ext ?_ a
      change key p (u x.1) = key p (u y.1) at K
      rcases Nat.lt_trichotomy x.1 y.1 with h|h|h
      · exact False.elim (Nat.ne_of_lt (L _ _ h iy) K)
      · exact h
      · exact False.elim (Nat.ne_of_lt (L _ _ h ix) K.symm)
    rw [Finset.card_image_of_injOn inj]
    unfold dom
    rw [Finset.card_product,Finset.card_range,scalars_card]
  · intro w G H I J
    apply Finset.disjoint_left.mpr
    intro X hX hY
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨ix,ha⟩ := split hx
    obtain ⟨b,hb,e⟩ := Finset.mem_image.mp hY
    have A := dilate_eq pr (ok _ ix) G ha hb e.symm
    exact A.special_false (unit_of_nz pr (scalar_nz ha)) (unit_of_nz pr (scalar_nz hb))
      (R _) (R _) (F _ ix).2.1 H I J

theorem solved_lower (pr : IsPrime p) (gates : Solves p) (sp : Span p n low high)
    (ex : Special p bonus) : n*(p-1)+bonus ≤ (solved p).card := by
  obtain ⟨S,sub,card,dis⟩ := span_images pr gates sp
  rcases ex with rfl|⟨rfl,c,hc,g,H,I,J⟩
  · rw [←card,Nat.add_zero]
    exact Finset.card_le_card sub
  · have G := raw_good c hc g
    have E := Finset.card_le_card (Finset.union_subset sub (solved_orbit pr G))
    rw [Finset.card_union_of_disjoint (dis _ G H I J),card] at E
    exact Nat.le_trans (Nat.add_le_add_left (orbit_bound pr G) _) E

#print axioms solved_lower
end Graham.Fin5.Wide
