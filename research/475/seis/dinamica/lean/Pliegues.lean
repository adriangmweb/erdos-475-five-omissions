import Momentos
namespace Graham

def width (e : Nat × Nat) := e.2-e.1

/-- Aristas iniciales con paso de diferencia, en orden creciente de origen.
Las anchuras y la suma de las marcas se controlan por separado. -/
structure Folds (n b : Nat) (M : List Nat) (es : Edges) : Prop where
  src : es.map Prod.fst = M
  sorted : M.Pairwise (· < ·)
  dst : (es.map Prod.snd).Nodup
  inside : ∀ e ∈ es, 0 < e.1 ∧ e.1 < e.2 ∧ e.2 ≤ n
  widths : (es.map width).Perm (odds M.length)
  safe : b ∉ M ∨ b ∉ es.map Prod.snd

variable {n b j : Nat} {M : List Nat} {es : Edges} {f : Board}

theorem deg_cols (j : Nat) (es : Edges) :
    deg j es = (es.map Prod.fst).count j + (es.map Prod.snd).count j := by
  induction es with
  | nil => simp [deg]
  | cons e l ih =>
    obtain ⟨x,y⟩ := e
    simp only [deg,ih,List.map_cons,List.count_cons,point]
    simp only [beq_iff_eq]
    split <;> split <;> split <;> split <;> omega

theorem count_le_one (u : List Nat) (h : u.Nodup) (j : Nat) : u.count j ≤ 1 := by
  by_cases m : j ∈ u
  · rw [nodup_count h m]
    exact Nat.le_refl _
  · rw [List.count_eq_zero_of_not_mem m]
    omega

theorem ascending_nodup (u : List Nat) (h : u.Pairwise (· < ·)) : u.Nodup :=
  List.Pairwise.imp (fun {_ _} x => Nat.ne_of_lt x) h

theorem increasing_forest (n : Nat) (es : Edges)
    (u : (es.map Prod.fst).Pairwise (· < ·)) (v : (es.map Prod.snd).Nodup)
    (g : ∀ e ∈ es, 0 < e.1 ∧ e.1 < e.2 ∧ e.2 ≤ n) :
    ∃ f, Represents f n es := by
  induction es with
  | nil => exact ⟨emptyBoard,empty_rep n⟩
  | cons e l ih =>
    obtain ⟨x,y⟩ := e
    have ⟨_,lt,hr⟩ := g (x,y) List.mem_cons_self
    change x < y at lt
    change y ≤ n at hr
    have hl : x ≤ n := by omega
    simp only [List.map_cons,List.pairwise_cons] at u
    simp only [List.map_cons,List.nodup_cons] at v
    have g' : ∀ e ∈ l, 0 < e.1 ∧ e.1 < e.2 ∧ e.2 ≤ n :=
      fun z h => g z (List.mem_cons_of_mem _ h)
    obtain ⟨f,r⟩ := ih u.2 v.2 g'
    have low : x ∉ l.map Prod.fst := fun h => (Nat.lt_irrefl x) (u.1 x h)
    have low' : x ∉ l.map Prod.snd := by
      intro hx
      obtain ⟨z,hz,eq⟩ := List.mem_map.mp hx
      have lc := u.1 z.1 (List.mem_map.mpr ⟨z,hz,rfl⟩)
      have := (g' z hz).2.1
      omega
    have zx : f.degree x = 0 := by
      rw [←r.degrees x hl,deg_cols,List.count_eq_zero_of_not_mem low,
        List.count_eq_zero_of_not_mem low']
    have fx : f.Free n x := ⟨hl,by omega⟩
    have fy : f.Free n y := by
      refine ⟨hr,?_⟩
      rw [←r.degrees y hr,deg_cols,List.count_eq_zero_of_not_mem v.1]
      have := count_le_one _ (ascending_nodup _ u.2) y
      omega
    have mx := (r.shape.fixed x fx).mpr zx
    exact ⟨f.join x y,r.put ⟨fx,fy,by omega,by omega⟩⟩

theorem Folds.rep (h : Folds n b M es) (hb : 0 < b) (hi : b ≤ n) :
    ∃ f, Represents f n ((0,b)::es) := by
  have up : (es.map Prod.fst).Pairwise (· < ·) := h.src.symm ▸ h.sorted
  obtain ⟨f,r⟩ := increasing_forest n es up h.dst h.inside
  have z : f.degree 0 = 0 := by
    rw [←r.degrees 0 (Nat.zero_le n)]
    apply Classical.byContradiction
    intro nz
    obtain ⟨e,he,eq⟩ := positive_end (j:=0) (edges:=es) (by omega)
    have := h.inside e he
    omega
  have fx : f.Free n 0 := ⟨Nat.zero_le n,by omega⟩
  have fy : f.Free n b := by
    refine ⟨hi,?_⟩
    rw [←r.degrees b hi,deg_cols,h.src]
    rcases h.safe with s | s
    · rw [List.count_eq_zero_of_not_mem s]
      have := count_le_one _ h.dst b
      omega
    · rw [List.count_eq_zero_of_not_mem s]
      have := count_le_one _ (ascending_nodup _ h.sorted) b
      omega
  have mx := (r.shape.fixed 0 fx).mpr z
  exact ⟨f.join 0 b,r.put ⟨fx,fy,by omega,by omega⟩⟩

theorem degree_out (h : Inside n es) (j : Nat) (gt : n < j) : deg j es = 0 := by
  apply Classical.byContradiction
  intro nz
  obtain ⟨e,he,eq⟩ := positive_end (j:=j) (edges:=es) (by omega)
  have := h e he
  omega

def degBoard (f : Board) (es : Edges) : Board := ⟨fun j => deg j es,f.mate⟩

theorem Represents.normalize (r : Represents f n es) : Represents (degBoard f es) n es := by
  have same : ∀ j, (degBoard f es).Free n j ↔ f.Free n j := by
    intro j
    by_cases hj : j ≤ n
    · simp [Board.Free,degBoard,r.degrees j hj,hj]
    · simp [Board.Free,hj]
  have m : Matched (degBoard f es) n := by
    refine ⟨?_,?_,?_,?_⟩
    · intro j hj
      rw [show (degBoard f es).degree j = f.degree j from r.degrees j hj]
      exact r.shape.bound j hj
    · intro j h
      exact (same _).mpr (r.shape.free j ((same j).mp h))
    · intro j h
      exact r.shape.back j ((same j).mp h)
    · intro j h
      rw [show (degBoard f es).degree j = f.degree j from r.degrees j h.1]
      exact r.shape.fixed j ((same j).mp h)
  refine ⟨m,r.inside,fun _ _ => rfl,?_,?_⟩
  · intro c s j hj
    exact r.same c s j ((same j).mp hj)
  · intro c s j hj
    obtain ⟨k,hk,eq⟩ := r.cover c s j hj
    exact ⟨k,(same k).mpr hk,eq⟩

end Graham
