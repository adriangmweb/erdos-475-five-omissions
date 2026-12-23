import PentGlobal

namespace Graham.Pent
variable {t u d n h i s b j z a k v w : Nat}

/-- Queries inside a widened region only see the first and last
nineteen indices. -/
def Edge (n m : Nat) := n=m ∨ (19≤n ∧ 19≤m)

theorem Edge.self (n : Nat) : Edge n n := Or.inl rfl
theorem Edge.add {m l : Nat} (x : Edge n m) (y : Edge k l) : Edge (n+k) (m+l) := by
  unfold Edge at *
  omega

theorem clip_data (u : Nat) : (u=clip u ∨ (47≤u ∧ 47≤clip u)) ∧ u%2=(clip u)%2 ∧ clip u ≤ 48 := by
  unfold clip
  split <;> omega
theorem clip_edge (u : Nat) : Edge u (clip u) := by
  have := clip_data u
  unfold Edge
  omega
theorem side_edge (t u : Nat) : Edge (side t u) (side t (clip u)) := by
  have := clip_data u
  unfold side Edge
  split <;> omega

theorem wing_lift (width : n≤u+1 ∧ u≤n+1 ∧ h≤clip u+1 ∧ clip u≤h+1)
    (tie : u=clip u → n=h) (lt : i<n)
    (all : ∀ j, j<h → Edge i j → Edge (n-i) (h-j) → b.testBit (s+j) = true) :
    (wing b s (clip u) h n).testBit i = true := by
  have := clip_data u
  unfold wing
  split
  · have eq := tie (by omega)
    rw [bit_field]
    subst h
    exact ⟨lt,all _ lt (.self _) (.self _)⟩
  rw [bit_stretch (by omega)]
  by_cases left : i<19
  · exact Or.inl ⟨left,all i (by omega) (.self _) (Or.inr (by omega))⟩
  by_cases right : n-19≤i
  · refine Or.inr (Or.inr ⟨right,lt,?_⟩)
    rw [show s+h-19+(i-(n-19))=s+(h-(n-i)) by omega]
    exact all _ (by omega) (Or.inr (by omega)) (Or.inl (by omega))
  refine Or.inr (Or.inl ⟨by omega,by omega,Nat.eq_of_testBit_eq ?_⟩)
  intro k
  apply Bool.eq_iff_iff.mpr
  rw [bit_field,bit_full]
  refine ⟨And.left,fun hk => ⟨hk,?_⟩⟩
  rw [Nat.add_assoc]
  exact all _ (by omega) (Or.inr (by omega)) (Or.inr (by omega))

theorem spanSum (en : t = 2 → 0<u) : span t u d = u+d+side t u := by
  unfold span side
  split <;> omega

structure ClosePoint (t u d i j : Nat) : Prop where
  start : Edge i j
  one : Edge (u-i) (clip u-j)
  two : Edge (u+d-i) (clip u+clip d-j)
  stop : Edge (span t u d-i) (span t (clip u) (clip d)-j)

theorem lift_point (en : t=2 → 0<u) (lt : i<span t u d)
    (all : ∀ j, j<span t (clip u) (clip d) → ClosePoint t u d i j → b.testBit j = true) :
    (extend t u d b).testBit i = true := by
  have ce : t=2 → 0<clip u := by have := clip_data u; omega
  have e := spanSum (d:=d) en
  have z := spanSum (d:=clip d) ce
  simp only [extend,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq]
  by_cases l : i<u
  · refine Or.inl (Or.inl (wing_lift (by omega) (fun h => h) l ?_))
    intro j js start one
    have two := one.add (clip_edge d)
    rw [show u-i+d=u+d-i by omega,show clip u-j+clip d=clip u+clip d-j by omega] at two
    have stop := two.add (side_edge t u)
    rw [show u+d-i+side t u=span t u d-i by omega,
        show clip u+clip d-j+side t (clip u)=span t (clip u) (clip d)-j by omega] at stop
    rw [Nat.zero_add]
    exact all j (by omega) ⟨start,one,two,stop⟩
  by_cases m : i<u+d
  · refine Or.inl (Or.inr ⟨by omega,wing_lift (by omega) (fun h => h) (by omega) ?_⟩)
    intro j js s1 s2
    have start := (clip_edge u).add s1
    rw [show u+(i-u)=i by omega] at start
    rw [show d-(i-u)=u+d-i by omega,show clip d-j=clip u+clip d-(clip u+j) by omega] at s2
    have stop := s2.add (side_edge t u)
    rw [show u+d-i+side t u=span t u d-i by omega,
        show clip u+clip d-(clip u+j)+side t (clip u)=span t (clip u) (clip d)-(clip u+j) by omega] at stop
    exact all _ (by omega) ⟨start,Or.inl (by omega),s2,stop⟩
  refine Or.inr ⟨by omega,wing_lift ?_ (fun h => by rw [←h]) (by omega) ?_⟩
  · unfold side; split <;> omega
  intro j js s1 s2
  have start := ((clip_edge u).add (clip_edge d)).add s1
  rw [show u+d+(i-(u+d))=i by omega] at start
  rw [show side t u-(i-(u+d))=span t u d-i by omega,
      show side t (clip u)-j=span t (clip u) (clip d)-(clip u+clip d+j) by omega] at s2
  exact all _ (by omega) ⟨start,Or.inl (by omega),Or.inl (by omega),s2⟩

#print axioms lift_point
end Graham.Pent
