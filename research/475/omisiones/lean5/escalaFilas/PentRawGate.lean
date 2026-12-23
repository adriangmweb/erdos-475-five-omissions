import PentRawBounds

namespace Graham.Pent.Raw
open Mirror

variable {m q k x s g : Nat} {y z : V5} {ε u : Int}

theorem gate_margin (hq : q=1 ∨ q=2 ∨ q=3)
    (bounds : Bounds m q x s g ((m:Int)-1-((s:Int)+g))) :
    Fin5.Margin q ((2*m+1-3)/2) x s g := by
  obtain ⟨a,b,c,h,j,_,_,_,_,first,second,third⟩ := bounds
  unfold Fin5.Margin
  rcases hq with rfl|rfl|rfl
  · have := first rfl
    simp [gMin,hMin,tMin,lo,hi,low,high] at a b c h j
    left;omega
  · have := second rfl
    simp [gMin,hMin,tMin,lo,hi,low,high] at a b c h j
    right;left;omega
  · have := third rfl
    simp [gMin,hMin,tMin,lo,hi,low,high] at a b c h j
    right;right;omega

theorem pattern_abs (n : Bool) (bound : q ≤ g) :
    (Fin5.pattern q x s g n).map Int.natAbs =
    [x,x+q,s,s+g,(if n then g-q else g+q)] := by
  cases n <;> simp [Fin5.pattern] <;> omega

theorem insert_aux {a b k e c d : Nat} (nd : [a,b,c,d,e].Nodup)
    (ak : a ≠ k) (bk : b ≠ k) (ek : e ≠ k) (ck : c ≠ k) (dk : d ≠ k) :
    [a,b,k,e,c,d].Nodup := by
  have move : [a,b,e,c,d].Perm [a,b,c,d,e] :=
    (((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)).cons _).cons _
  have ext : [k,a,b,e,c,d].Nodup :=
    List.nodup_cons.mpr ⟨by simp;omega,move.nodup_iff.mpr nd⟩
  have perm : [k,a,b,e,c,d].Perm [a,b,k,e,c,d] :=
    (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
  exact perm.nodup_iff.mp ext

theorem gate_of_bounds (hq : q=1 ∨ q=2 ∨ q=3)
    (bounds : Bounds m q x s g ((m:Int)-1-((s:Int)+g)))
    (pos : 0 < x) (hiX : x+q < m) (neg : Bool)
    (dist : ((Fin5.pattern q x s g neg).map Int.natAbs).Nodup) :
    Fin5.Gate (2*m+1) q x s g neg := by
  have margin := gate_margin hq bounds
  have lowG : 7 ≤ g := by
    have := bounds.lowerG
    unfold gMin at this
    split at this
    · omega
    · split at this <;> omega
  have lowT : g+7 ≤ s := by
    have := bounds.lowerT
    unfold tMin at this
    split at this
    · omega
    · split at this <;> omega
  have lowH : s+g+1 ≤ m := by
    have := bounds.lowerH
    unfold hMin at this
    split at this
    · omega
    · split at this <;> omega
  have small : 0 < (if neg then g-q else g+q) ∧ (if neg then g-q else g+q) < s ∧
      (if neg then g-q else g+q) ≠ g := by split <;> omega
  rw [pattern_abs neg (by omega)] at dist
  have apart : x > s ∨ x+q < s := by
    by_cases one : q=1
    · have a := (List.nodup_cons.mp dist).1
      have b := (List.nodup_cons.mp (List.nodup_cons.mp dist).2).1
      simp only [List.mem_cons,List.not_mem_nil,or_false] at a b
      omega
    · have := bounds.split one
      omega
  have nq := bounds.notQ
  have ng := bounds.gap
  have nx := bounds.leftGap
  exact ⟨by omega,by omega,insert_aux dist (by omega) (by omega) small.2.2 (by omega) (by omega),
    by omega,margin⟩

theorem finish_shape (hq : q=1 ∨ q=2 ∨ q=3)
    (av : Avoid (2*m+1) q y) (nd : (y.toList.map Int.natAbs).Nodup)
    (shape : PairShape m q y.a y.b y.c y.d y.e x s u ε)
    (sol : Fin5.Solves (2*m+1)) : GrahamFor (2*m+1) y.toList := by
  obtain ⟨X,ax,xe⟩ := pair_val (y:=y) (x:Int) (shape.pair.mem_iff.mp List.mem_cons_self)
  obtain ⟨I,J,K,axs,ie,je,ke⟩ := triple_val (y:=y) shape.triple
  have he : -1 ≤ (m:Int)-1-((s:Int)+u) := by have := shape.last; omega
  have b := bounds_of_avoid av shape.sign axs ax ie je ke xe shape.gap he shape.other_gap rfl
  have nn : 0 ≤ u := by
    have := b.lowerG
    unfold gMin at this
    split at this
    · omega
    · split at this <;> omega
  obtain ⟨g,eg⟩ : ∃ t : Nat, u = (t:Int) := ⟨u.toNat,by omega⟩
  subst u
  let neg := decide (ε = -1)
  have ep : (if neg then (-1:Int) else 1) = ε := by
    unfold neg
    rcases shape.sign with h|h <;> simp [h]
  have perm : (Fin5.pattern q x s g neg).Perm y.toList := by
    unfold Fin5.pattern
    rw [ep]
    exact shape.pair.append shape.triple
  have gate := gate_of_bounds hq b shape.positive shape.pair_bound neg
    ((perm.map Int.natAbs).nodup_iff.mpr nd)
  exact change (sol q x s g neg gate) perm.symm

/-- At every classified scale, failure forces a generated row before normalization. -/
theorem hit_at (pr : IsPrime (2*m+1)) (c : Canonical (2*m+1) z.toList)
    (good : z.strong (2*m+1)) (sol : Fin5.Solves (2*m+1))
    (bad : ¬ GrahamFor (2*m+1) z.toList)
    (hq : q=1 ∨ q=2 ∨ q=3) (cop : (2*m+1).Coprime k)
    (tr : f m k z.c + f m k z.d + f m k z.e = (q:Int))
    (pa : modulo (2*m+1) (f m k z.a + f m k z.b) = modulo (2*m+1) (-(q:Int))) :
    ∃ r ∈ rawRows q, r.Kills z (2*m+1) := by
  apply Classical.byContradiction
  intro miss
  have av := avoidance (z:=z) cop pa miss
  have nd := scaled_distinct c cop good
  let y := scaled m k z
  have cl := classify_triple (a:=y.a) (b:=y.b) (x:=y.c) (y:=y.d) (z:=y.e)
    hq (f_valid c cop) pa tr
  rcases cl with ⟨u,mem,bd⟩|⟨rfl,special⟩|⟨x,s,g,ε,shape⟩
  · exact no_border av u mem bd
  · exact no_small_pair av (special.mem_iff.mp List.mem_cons_self)
  · exact bad (undo pr cop (finish_shape hq av nd shape sol))

#print axioms hit_at
end Graham.Pent.Raw

