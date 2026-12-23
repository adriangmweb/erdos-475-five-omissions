import Tablero
namespace Graham

abbrev Edges := List (Nat × Nat)

def deg (j : Nat) (edges : Edges) : Nat :=
  match edges with
  | [] => 0
  | (x,y) :: tail => deg j tail + point x j + point y j

def Inside (n : Nat) (edges : Edges) : Prop :=
  ∀ e ∈ edges, e.1 ≤ n ∧ e.2 ≤ n ∧ e.1 ≠ e.2

def Respects (edges : Edges) (color : Nat → Prop) : Prop :=
  ∀ e ∈ edges, color e.1 ↔ color e.2

def Connected (n : Nat) (edges : Edges) : Prop :=
  ∀ color : Nat → Prop, Respects edges color →
      ∀ x y, x ≤ n → y ≤ n → (color x ↔ color y)

/-- Un multigrafo no dirigido conexo, sin lazos, sobre todas las etiquetas
de 0 a n, de grado dos en cada una. Para n = 1 se admiten aristas paralelas. -/
structure Cycle (n : Nat) (edges : Edges) : Prop where
  inside : Inside n edges
  degrees : ∀ j, j ≤ n → deg j edges = 2
  connected : Connected n edges

/-- El color es una función constante en cada componente del grafo.
Los extremos enlazados tienen el mismo color. En cada componente hay al
menos un extremo libre. -/
structure Represents (f : Board) (n : Nat) (edges : Edges) : Prop where
  shape : Matched f n
  inside : Inside n edges
  degrees : ∀ j, j ≤ n → deg j edges = f.degree j
  same : ∀ color, Respects edges color → ∀ j, f.Free n j → (color j ↔ color (f.mate j))
  cover : ∀ color, Respects edges color → ∀ j, j ≤ n →
      ∃ k, f.Free n k ∧ (color j ↔ color k)

variable {f : Board} {n i K x y : Nat} {edges : Edges} {color : Nat → Prop}

theorem Respects.old (s : Respects ((x,y)::edges) color) : Respects edges color :=
  fun e h => s e (List.mem_cons_of_mem _ h)

theorem Respects.edge (s : Respects ((x,y)::edges) color) : color x ↔ color y :=
  s (x,y) List.mem_cons_self

theorem Inside.put (ins : Inside n edges) (hx : x ≤ n) (hy : y ≤ n) (h : x ≠ y) :
    Inside n ((x,y)::edges) := by
  intro e he
  cases List.mem_cons.mp he with
  | inl hp =>
    subst e
    exact ⟨hx,hy,h⟩
  | inr ho => exact ins e ho

theorem Represents.put (r : Represents f n edges) (a : Separate f n x y) :
    Represents (f.join x y) n ((x,y)::edges) := by
  have m := r.shape
  have p := a.endpoint m
  have q := (a.swap m).endpoint m
  rw [←a.commute m] at q
  refine ⟨m.addEdge a, r.inside.put a.left.1 a.right.1 a.diff,?_,?_,?_⟩
  · intro j hj
    simp [deg,Board.join,r.degrees j hj]
  · intro c s j hj
    have link := ((r.same c s.old x a.left).symm.trans s.edge).trans (r.same c s.old y a.right)
    by_cases h : j = f.mate x
    · subst j
      rw [p.2.2]
      exact link
    by_cases h' : j = f.mate y
    · subst j
      rw [q.2.2]
      exact link.symm
    have g : f.Free n j := by
      have hh := hj.2
      simp only [Board.join] at hh
      exact ⟨hj.1,by omega⟩
    have mate : (f.join x y).mate j = f.mate j := by simp [Board.join,h,h']
    rw [mate]
    exact r.same c s.old j g
  · intro c s j hj
    obtain ⟨k,hk,h⟩ := r.cover c s.old j hj
    by_cases hx : k = x
    · subst k
      exact ⟨f.mate x,p.1,h.trans (r.same c s.old x a.left)⟩
    by_cases hy : k = y
    · subst k
      exact ⟨f.mate y,q.1,h.trans (r.same c s.old y a.right)⟩
    exact ⟨k,(a.other m k hk hx hy).1,h⟩

theorem Represents.close (r : Represents f n edges) (hx : x ≤ n) (hy : y ≤ n) (h : x ≠ y)
    (dx : f.degree x = 1) (dy : f.degree y = 1)
    (full : ∀ j, j ≤ n → j ≠ x → j ≠ y → f.degree j = 2) :
    Cycle n ((x,y)::edges) := by
  refine ⟨r.inside.put hx hy h,?_,?_⟩
  · intro j hj
    rw [deg,r.degrees j hj]
    by_cases p : j = x
    · subst j
      simp [point,h,dx]
    by_cases q : j = y
    · subst j
      simp [point,Ne.symm h,dy]
    simp [point,p,q,full j hj p q]
  · intro c agree a b ha hb
    have any : ∀ l, l ≤ n → (c l ↔ c x) := by
      intro l hl
      obtain ⟨k,hk,e⟩ := r.cover c agree.old l hl
      by_cases p : k = x
      · rw [p] at e
        exact e
      by_cases q : k = y
      · rw [q] at e
        exact e.trans agree.edge.symm
      have := full k hk.1 p q
      have := hk.2
      omega
    exact (any a ha).trans (any b hb).symm

end Graham
