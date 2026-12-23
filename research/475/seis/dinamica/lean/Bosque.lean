import Corte

/-! Un bosque se resume por el grado y el otro extremo de cada camino.
Los vértices aislados se emparejan consigo mismos. No se consulta la pareja
de un vértice de grado dos. -/
namespace Graham

structure Board where
  degree : Nat → Nat
  mate : Nat → Nat

def Board.Free (f : Board) (n j : Nat) : Prop := j ≤ n ∧ f.degree j < 2

structure Matched (f : Board) (n : Nat) : Prop where
  bound : ∀ j, j ≤ n → f.degree j ≤ 2
  free : ∀ j, f.Free n j → f.Free n (f.mate j)
  back : ∀ j, f.Free n j → f.mate (f.mate j) = j
  fixed : ∀ j, f.Free n j → (f.mate j = j ↔ f.degree j = 0)

structure Separate (f : Board) (n x y : Nat) : Prop where
  left : f.Free n x
  right : f.Free n y
  diff : x ≠ y
  apart : f.mate x ≠ y

def Board.join (f : Board) (x y : Nat) : Board where
  degree j := f.degree j + point x j + point y j
  mate j := if j = f.mate x then f.mate y else
            if j = f.mate y then f.mate x else f.mate j

variable {f : Board} {n x y : Nat}

theorem Separate.swap (a : Separate f n x y) (m : Matched f n) : Separate f n y x := by
  refine ⟨a.right,a.left,Ne.symm a.diff,?_⟩
  intro h
  have b := m.back y a.right
  rw [h] at b
  exact a.apart b

theorem Separate.ends (a : Separate f n x y) (m : Matched f n) :
    f.mate x ≠ f.mate y := by
  intro h
  have h1 := m.back x a.left
  have h2 := m.back y a.right
  rw [h] at h1
  exact a.diff (h1.symm.trans h2)

theorem Separate.commute (a : Separate f n x y) (m : Matched f n) :
    f.join x y = f.join y x := by
  unfold Board.join
  congr 1
  · funext j
    omega
  · funext j
    have := a.ends m
    by_cases h : j = f.mate x
    · subst j
      simp [this]
    · simp [h]

theorem Separate.endpoint (a : Separate f n x y) (m : Matched f n) :
    (f.join x y).Free n (f.mate x) ∧ (f.join x y).degree (f.mate x) = 1 ∧
      (f.join x y).mate (f.mate x) = f.mate y := by
  have h := m.free x a.left
  have e : (f.join x y).degree (f.mate x) = 1 := by
    simp only [Board.join, point]
    rw [ite_eq_right a.apart]
    by_cases u : f.mate x = x
    · rw [ite_eq_left u, u, (m.fixed x a.left).mp u]
    · have h' : f.degree (f.mate x) ≠ 0 := by
        intro z
        have g := (m.fixed (f.mate x) h).mpr z
        rw [m.back x a.left] at g
        exact u g.symm
      rw [ite_eq_right u]
      have := h.2
      omega
  exact ⟨⟨h.1,by omega⟩,e,by simp [Board.join]⟩

theorem Separate.unaffected (a : Separate f n x y) (m : Matched f n)
    (j : Nat) (hj : (f.join x y).Free n j) (p : j ≠ f.mate x) :
    j ≠ x := by
  intro hx
  subst j
  have hh := hj.2
  simp [Board.join, point, a.diff] at hh
  exact p ((m.fixed x a.left).mpr (by omega)).symm

theorem Separate.other (a : Separate f n x y) (m : Matched f n)
    (j : Nat) (u : f.Free n j) (hx : j ≠ x) (hy : j ≠ y) :
    (f.join x y).Free n j ∧ (f.join x y).degree j = f.degree j ∧
        f.mate j ≠ f.mate x ∧ f.mate j ≠ f.mate y := by
  have deg : (f.join x y).degree j = f.degree j := by simp [Board.join,point,hx,hy]
  refine ⟨⟨u.1,by rw [deg]; exact u.2⟩,deg,?_,?_⟩
  · intro h
    have b := m.back j u
    rw [h,m.back x a.left] at b
    exact hx b.symm
  · intro h
    have b := m.back j u
    rw [h,m.back y a.right] at b
    exact hy b.symm

theorem Separate.updated (a : Separate f n x y) (m : Matched f n)
    (j : Nat) (hj : (f.join x y).Free n j) :
    (f.join x y).Free n ((f.join x y).mate j) ∧
      (f.join x y).mate ((f.join x y).mate j) = j ∧
      ((f.join x y).mate j = j ↔ (f.join x y).degree j = 0) := by
  have left := a.endpoint m
  have right := (a.swap m).endpoint m
  rw [←a.commute m] at right
  have diff := a.ends m
  by_cases p : j = f.mate x
  · subst j
    rw [left.2.2, left.2.1, right.2.2]
    exact ⟨right.1,rfl,by simp [Ne.symm diff]⟩
  by_cases q : j = f.mate y
  · subst j
    rw [right.2.2, right.2.1, left.2.2]
    exact ⟨left.1,rfl,by simp [diff]⟩
  have hx := a.unaffected m j hj p
  have hy := (a.swap m).unaffected m j (by rw [←a.commute m]; exact hj) q
  have deg : (f.join x y).degree j = f.degree j := by simp [Board.join,point,hx,hy]
  have u : f.Free n j := ⟨hj.1,by rw [←deg]; exact hj.2⟩
  have w := a.other m j u hx hy
  have t1 : (f.join x y).mate j = f.mate j := by simp [Board.join,p,q]
  have t2 : (f.join x y).mate (f.mate j) = j := by
    simp [Board.join, w.2.2.1,w.2.2.2,m.back j u]
  rw [t1,deg]
  exact ⟨(a.other m (f.mate j) (m.free j u) (fun h => p (by
    have b := m.back j u; rw [h] at b; exact b.symm))
    (fun h => q (by have b := m.back j u; rw [h] at b; exact b.symm))).1,t2,m.fixed j u⟩

theorem Matched.addEdge (m : Matched f n) (a : Separate f n x y) :
    Matched (f.join x y) n := by
  refine ⟨?_,fun j u => (a.updated m j u).1,fun j u => (a.updated m j u).2.1,
      fun j u => (a.updated m j u).2.2⟩
  intro j hj
  have := m.bound j hj
  by_cases h : j = x
  · subst j
    have := a.left.2
    simp [Board.join, point, a.diff]
    omega
  by_cases h' : j = y
  · subst j
    have := a.right.2
    simp [Board.join,point,Ne.symm a.diff]
    omega
  simp [Board.join,point,h,h',this]

end Graham
