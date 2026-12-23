import PentSelect

namespace Graham.Pent
open Fin5 Targets
variable {q p n x s g δ a b c : Nat} {neg : Bool}

theorem left_want (m : Margin q n x s g) (delta : δ=g%2) (ha : a=n-(s+g)+δ)
    (hb : b=g-δ) :
    Want q false δ a b := by
  simp only [Margin] at m
  rcases m with m|m|m <;> obtain ⟨rfl,m⟩ := m <;>
    simp [Want,bias,reqG,reqH,floorGap,ceilGap] <;> omega

theorem right_want (m : Margin q n x s g) (delta : δ=g%2)
    (hc : c=s-g+δ-bias q true) (hb : b=g-δ) :
    Want q true δ c b ∧ pairSize (kind q true) c b=s-1 := by
  simp only [Margin] at m
  rcases m with m|m|m <;> obtain ⟨rfl,m⟩ := m <;>
    simp [Want,bias,reqG,reqH,floorGap,ceilGap,pairSize,kind] at hc ⊢ <;> omega

theorem left_ask (m : Margin q n x s g) (delta : δ=g%2) (ha : a=n-(s+g)+δ)
    (hb : b=g-δ) (lt : s<x) (hi : x+q≤n) (neq : x≠s+g) :
    Eligible q false δ (a+b+1) a (n-(x+q)) := by
  simp only [Margin] at m
  rcases m with m|m|m <;> obtain ⟨rfl,m⟩ := m <;>
    simp [Eligible,capLen,kind] <;> omega

theorem right_ask (m : Margin q n x s g) (delta : δ=g%2)
    (hc : c=s-g+δ-bias q true) (lt : x+q<s) (pos : 0<x) (ne : x≠q) :
    Eligible q true δ (s-1) c (s-1-(x+q)) := by
  simp only [Margin] at m
  rcases m with m|m|m <;> obtain ⟨rfl,m⟩ := m <;>
    simp [Eligible,bias,capLen,kind] at hc ⊢ <;> omega

theorem layout_supply (test : FiniteCuts baseBook q) (m : Margin q n x s g)
    (l : Layout q n x s g (if neg then g-q else g+q))
    (no : x≠q) (which : x>s ∨ x+q<s) :
    Supply q n x s g (if neg then g-q else g+q) := by
  let δ := g%2
  let a := n-(s+g)+δ
  let b := g-δ
  let c := s-g+δ-bias q true
  have de : δ=g%2 := rfl
  have hd : δ≤1 := by omega
  have ha : a=n-(s+g)+δ := rfl
  have hb : b=g-δ := rfl
  have hc : c=s-g+δ-bias q true := rfl
  have hq : 1≤q ∧ q≤3 := by unfold Margin at m; omega
  have pos := l.positive
  have bd := l.bounds
  have nx : x≠s+g := fun h =>
    (List.nodup_cons.mp l.distinct).1 (by rw [h]; simp)
  have pl := left_want m de ha hb
  obtain ⟨pr,sz⟩ := right_want m de hc hb
  obtain ⟨e,front,head,le⟩ := select_left test hq hd pl
    (fun h => left_ask m de ha hb h bd.1 nx)
  obtain ⟨f,back,r,re⟩ := select_right test hq hd pr sz
    (fun h => right_ask m de hc h pos.1 no) neg
  have sum : b+δ=g := by omega
  rw [sum] at r
  rw [show a-δ=n-(s+g) by omega] at head
  refine ⟨a,b,c,e,f,front,back,by omega,head,r,?_⟩
  rcases which with hi|low
  · have step := (le hi).swap
    rw [show n-(x+q)+q=n-x by omega] at step
    exact Or.inl step
  · have step := (re low).swap
    rw [show s-1-(x+q)+q=s-1-x by omega] at step
    exact Or.inr ⟨low,step⟩

theorem solves_gate (odd : p%2=1) (big : 3≤p)
    (tested : ∀ q, 1≤q ∧ q≤3 → FiniteCuts baseBook q) : Solves p := by
  intro q x s g neg h
  let n := (p-3)/2
  have eq : p=2*(n+1)+1 := by unfold n; omega
  have hq : 1≤q ∧ q≤3 := by have m := h.margin; unfold Margin at m; omega
  have d : Layout q n x s g (if neg then g-q else g+q) :=
    ⟨h.positive,h.bounds,h.distinct⟩
  have a := layout_supply (tested q hq) h.margin d h.common.1 h.common.2.2.2
  rw [eq]
  cases neg
  · simpa only [pattern,Bool.false_eq_true,↓reduceIte,Int.one_mul,Int.neg_mul,
      Int.natCast_add,Int.neg_add,Int.sub_eq_add_neg,Int.add_comm (q:Int) (g:Int)] using
      Supply.plus a d
  · simpa only [pattern,↓reduceIte,Int.neg_neg,Int.one_mul,Int.neg_mul,Int.natCast_add,
      Int.sub_eq_add_neg] using Supply.minus a d

#print axioms solves_gate
end Graham.Pent
