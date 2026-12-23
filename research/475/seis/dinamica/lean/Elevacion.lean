import Modulo
namespace Graham

theorem scan (m : Nat) (x : Int) (tail : List Int) (base : Int)
    (start : modulo (2*m+1) base = half m x) :
    (((differences (x::tail)).map (half m)).scanl (· + ·) base).map (modulo (2*m+1)) =
      (x::tail).map (half m) := by
  induction tail generalizing x base with
  | nil =>
    change [modulo (2*m+1) base] = [half m x]
    rw [start]
  | cons y ys ih =>
    change ((((y-x) :: differences (y::ys)).map (half m)).scanl (· + ·) base).map _ = _
    rw [List.map_cons,List.scanl_cons,List.map_cons,List.map_cons,start]
    rw [ih y _ (half_step m x y base start)]

theorem scan_closed {whole : List Int} {m : Nat} (first : whole.head? = some 0)
    (simple : (whole.map (half m)).Nodup) :
    ((partials ((differences (whole ++ [0])).map (half m))).map (modulo (2*m+1))).Nodup := by
  obtain ⟨t,eq⟩ := List.head?_eq_some_iff.mp first
  subst whole
  have full := scan m 0 (t++[0]) 0 (by simp [modulo,half_zero])
  have tail := congrArg List.tail full
  rw [←List.map_tail,List.map_cons,List.tail_cons,List.map_append] at tail
  have perm : (t.map (half m) ++ [0].map (half m)).Perm ((0::t).map (half m)) :=
    List.perm_append_comm
  change (((((differences (0::(t++[0]))).map (half m)).scanl (· + ·) 0).tail).map _).Nodup
  rw [tail]
  exact perm.nodup_iff.mpr simple

theorem halves_simple {m a b s t : Nat} {M N : List Nat} {P Q : List Int}
    (size : a+b+1 = m) (l : IsLeaf a s M P) (r : IsLeaf b t N Q) :
    ((joined m P Q).map (half m)).Nodup := by
  have bound : ∀ y ∈ moved m Q, (m:Int)-b ≤ y ∧ y ≤ (m:Int)+b := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have := r.inside x (List.mem_reverse.mp hx)
    omega
  have both : ∀ x ∈ joined m P Q, -(a:Int) ≤ x ∧ x ≤ (m:Int)+b := by
    intro x h
    rcases List.mem_append.mp h with left | right
    · have := l.inside x left
      omega
    · have := bound x right
      omega
  have dup : (joined m P Q).Nodup := by
    rw [joined,List.nodup_append]
    refine ⟨l.simple,map_injective ((List.reverse_perm Q).nodup_iff.mpr r.simple) ?_,?_⟩
    · intro x _ y _ e
      omega
    · intro x hx y hy
      have := l.inside x hx
      have := bound y hy
      omega
  apply map_injective dup
  intro x hx y hy e
  have := both x hx
  have := both y hy
  exact half_inj (by omega) (by omega) e

theorem glue {m a b : Nat} {M N : List Nat} {P Q : List Int}
    (left : IsLeaf a (a-2*M.sum) M P) (right : IsLeaf b (b-2*N.sum) N Q)
    (size : a+b+1 = m) (gap : b ≤ a ∧ a ≤ b+1)
    (d1 : M.Nodup) (d2 : N.Nodup) (p1 : ∀ c ∈ M, 0 < c ∧ c ≤ a)
    (p2 : ∀ c ∈ N, 0 < c ∧ c ≤ b) (same : M.sum = N.sum) (space : 2*M.sum ≤ b) :
    GrahamFor (2*m+1) (gaps M N) := by
  have l := diff_closed left right same space gap.1 m
  have q := restore_all left right size gap d1 d2 p1 p2
  have cov := half_covers ((l.append_right _).trans q)
  have first : (joined m P Q).head? = some 0 := by
    rw [joined,List.head?_append,left.start]
    rfl
  exact ⟨_,cov,scan_closed first (halves_simple size left right)⟩

theorem lifted {p : Nat} {M N : List Nat}
    (up : M.Pairwise (· < ·)) (down : N.Pairwise (· < ·))
    (pos : ∀ c ∈ M, 0 < c) (neg : ∀ c ∈ N, 0 < c)
    (same : M.sum = N.sum) (odd : p%2 = 1) (large : 8*M.sum+7 ≤ p) :
    GrahamFor p (gaps M N) := by
  let m := p/2
  let a := m/2
  let b := (m-1)/2
  have size : a+b+1 = m := by unfold a b m; omega
  have gap : b ≤ a ∧ a ≤ b+1 := by unfold a b; omega
  have room : 2*M.sum < b := by unfold b m; omega
  obtain ⟨P,left⟩ := leaf (n:=a) (b:=a-2*M.sum) up pos (by omega) (by omega)
  obtain ⟨Q,right⟩ := leaf (n:=b) (b:=b-2*N.sum) down neg (by omega) (by omega)
  have p1 : ∀ c ∈ M, 0 < c ∧ c ≤ a := by
    intro c h
    have := entry_sum M pos c h
    have := pos c h
    omega
  have p2 : ∀ c ∈ N, 0 < c ∧ c ≤ b := by
    intro c h
    have := entry_sum N neg c h
    have := neg c h
    omega
  have result := glue left right size gap (ascending_nodup _ up) (ascending_nodup _ down)
      p1 p2 same (by omega)
  rw [show 2*m+1=p by unfold m; omega] at result
  exact result

#print axioms lifted
end Graham
