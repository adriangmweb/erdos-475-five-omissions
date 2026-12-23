import PentCable

namespace Graham.Pent
open Mirror

def Admissible (j k : Nat) := (j = k → j=0) ∧ (j%2 = 0 ∨ k%2 = 0)
variable {a b k n q m : Nat} {e : List Nat}

theorem ascending (k : Nat) : Block 0 k (List.range k) := by
  induction k with
  | zero => exact ⟨[0],.one 0,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨v,h,r,s⟩ := ih
    simp only [Nat.zero_add] at r s
    have chain := h.cat (i:=k) (by omega : k+(k+1)=_) (.one (k+1))
    have vl := r.append_right [k+1]
    rw [←List.range_succ] at vl chain
    refine ⟨_,chain,?_,?_⟩ <;> simp only [Nat.zero_add]
    · exact vl
    · exact List.Perm.refl _

theorem falling (k : Nat) : Block k 0 (List.range k).reverse := (ascending k).turn

private theorem smaller_free
    (prev : ∀ t < n, ∀ j k, j+k=t → Admissible j k → ∃ e, Block j k e)
    (len : a+b=n) (ok : Admissible a b) (le : a ≤ b) : ∃ e, Block a b e := by
  by_cases zero : a=0
  · subst a
    exact ⟨_,ascending b⟩
  unfold Admissible at ok
  have large : a<b := by omega
  by_cases collision : b=2*a+1
  · obtain ⟨u,hu⟩ := prev (a+1) (by omega) a 1 rfl (by unfold Admissible; omega)
    obtain ⟨w,hw⟩ := prev (a+(a-1)) (by omega) a (a-1) rfl (by unfold Admissible; omega)
    have h := hu.join hw
    rw [show a+1+(a-1)+1=b by omega] at h
    exact ⟨_,h⟩
  · obtain ⟨w,hw⟩ := prev (a+(b-a-1)) (by omega) a (b-a-1) rfl (by unfold Admissible; omega)
    have h := (falling a).join hw
    rw [show a+0+(b-a-1)+1=b by omega] at h
    exact ⟨_,h⟩

theorem free (ok : Admissible a b) : ∃ e, Block a b e := by
  suffices h : ∀ n j k, j+k=n → Admissible j k → ∃ e, Block j k e from h _ a b rfl ok
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro j k len good
    by_cases small : j ≤ k
    · exact smaller_free ih len good small
    · have flipped : Admissible k j := by unfold Admissible at *; omega
      obtain ⟨w,hw⟩ := smaller_free ih (show k+j=t by omega) flipped (by omega)
      exact ⟨_,hw.turn⟩

theorem Block.reflect (s : Block a b e) :
    Block b a (e.map (a+b-1-·)) := by
  obtain ⟨v,c,vp,ep⟩ := s
  have nv : ∀ x ∈ v, x ≤ a+b := by
    intro x h
    have := List.mem_range.mp (vp.mem_iff.mp h)
    omega
  have aux (n : Nat) : ((List.range n).map (n-1-·)).Perm (List.range n) := by
    apply perm_by_size
    · apply map_injective List.nodup_range
      intro x hx y hy eq
      simp only [List.mem_range] at hx hy; omega
    · simp
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      rw [List.mem_range] at hy ⊢
      omega
  have r := c.reflect nv
  rw [show a+b-a=b by omega,show a+b-b=a by omega] at r
  refine ⟨_,r,?_,?_⟩ <;> rw [Nat.add_comm b a]
  · exact (vp.map _).trans (aux (a+b+1))
  · exact (ep.map _).trans (aux (a+b))

#print axioms free
end Graham.Pent
