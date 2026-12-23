import Fin5Gate
import Fin5WideMath

namespace Graham.Fin5.Wide

def Pass (p q x s g : Nat) (neg : Bool) : Prop :=
  let n := (p-3)/2
  let a := truth (q=1)
  let b := truth (q=2)
  let c := truth (q=3)
  let zq := if neg then g else g+2*q
  let r := s+g
  let hg := n+9*a+13*b+8*c < s+2*g ∨ s+2*g+7*a+7*b+6*c < n
  let sg := s+7*a+15*b+8*c < 2*g ∨ 2*g+9*a+8*b+8*c < s
  let extra := (q=1 ∧ x ≠ g+1 ∧ x ≠ g+2 ∧ x ≠ r+1) ∨
    (q=2 ∧ x+3 ≠ n ∧ x ≠ s+2 ∧ x+4 ≠ s) ∨
    (q=3 ∧ x ≠ 2)
  let minima := 11*a+8*b+6*c < g ∧ r+10*a+8*b+6*c < n ∧ g+12*a+8*b+6*c < s
  let disjoint := x ≠ g ∧ x+q ≠ g ∧ x+q ≠ zq ∧
    x+2*q ≠ zq ∧ x ≠ r ∧ x+q ≠ r
  extra ∧ hg ∧ sg ∧ minima ∧ disjoint ∧ x+q < n+1 ∧
    x ≠ q ∧ (s < x ∨ x+q < s)

variable {p n x s g t q minus : Nat}

theorem pass_margin {neg : Bool} (h : Pass p q x s g neg) : Margin q ((p-3)/2) x s g := by
  unfold Pass at h
  dsimp only at h
  obtain ⟨e,hg,sg,m,_⟩ := h
  unfold Margin
  dsimp only
  rcases e with ⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩
  · left
    simp [truth] at hg sg m
    omega
  · right; left
    simp [truth] at hg sg m
    omega
  · right; right
    simp [truth] at hg sg m
    omega

theorem pass_gate {neg : Bool} (pos : 0 < x) (h : Pass p q x s g neg) : Gate p q x s g neg := by
  have m := pass_margin h
  have b : 0 < q ∧ q < g ∧ g+q < s ∧ s+g ≤ (p-3)/2 := by
    unfold Margin at m
    dsimp only at m
    omega
  unfold Pass at h
  dsimp only at h
  obtain ⟨_,_,_,_,d,hi,xd,xs⟩ := h
  refine ⟨?_,?_,?_,?_,m⟩
  · cases neg <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega
  · cases neg <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega
  · cases neg <;> simp at d ⊢ <;> omega
  · omega

set_option maxHeartbeats 1800000 in
theorem gateFlag (h : Size p) {X S G Q : Nat → Nat} {N : Nat → Bool}
    (rx : Rep n x 511 X) (rs : Rep n s 511 S) (rg : Rep n g 511 G)
    (rq : Rep n q 3 Q) (rn : Flag n minus (fun i => N i)) :
    Flag n (gate p (repeatOne n) x s g q minus)
      (fun i => Pass p (Q i) (X i) (S i) (G i) (N i)) := by
  have u := ones n
  have N0 := (constant n ((p-3)/2) (by have := h.hi;unfold B;omega)).widen
    (c:=255) (by have := h.hi;omega)
  have a := rq.eq u
  have b := rq.eq (constant n 2)
  have c := rq.eq (constant n 3)
  have zq := rn.either (rg.widen (c:=511+2*3)) (rg.add (rq.left 2))
  have r := rs.add rg
  have g2 := rg.left 2
  have sg2 := rs.add g2
  have hg := ((((N0.add (a.rep.left 9)).add (b.rep.left 13)).add
    (c.rep.left 8)).lt sg2).or
    ((((sg2.add (a.rep.left 7)).add (b.rep.left 7)).add (c.rep.left 6)).lt N0)
  have sg := ((((rs.add (a.rep.left 7)).add (b.rep.left 15)).add (c.rep.left 8)).lt g2).or
    ((((g2.add (a.rep.left 9)).add (b.rep.left 8)).add (c.rep.left 8)).lt rs)
  have extra := ((((a.and (rx.ne (rg.add u))).and
    (rx.ne (rg.add (constant n 2)))).and (rx.ne (r.add u))).or
    (((b.and ((rx.add (constant n 3)).ne N0)).and
    (rx.ne (rs.add (constant n 2)))).and ((rx.add (constant n 4)).ne rs))).or
    (c.and (rx.ne (constant n 2)))
  have minima := (((((a.rep.left 11).add (b.rep.left 8)).add (c.rep.left 6)).lt rg).and
    ((((r.add (a.rep.left 10)).add (b.rep.left 8)).add (c.rep.left 6)).lt N0)).and
    ((((rg.add (a.rep.left 12)).add (b.rep.left 8)).add (c.rep.left 6)).lt rs)
  have xq := rx.add rq
  have disjoint := (((((rx.ne rg).and (xq.ne rg)).and (xq.ne zq)).and
    ((rx.add (rq.left 2)).ne zq)).and (rx.ne r)).and (xq.ne r)
  have H := ((((((extra.and hg).and sg).and minima).and disjoint).and
    (xq.lt (N0.add u))).and (rx.ne rq)).and ((rs.lt rx).or (xq.lt rs))
  apply H.congr
  intro i _
  by_cases e : N i = true <;> simp only [Pass,and_assoc,or_assoc,e,↓reduceIte]

end Graham.Fin5.Wide
