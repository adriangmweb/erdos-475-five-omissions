import Pliegues
namespace Graham

def dv (es : Edges) : Nat → Nat := fun j => deg j es

theorem deg_totals {es : Edges} {n : Nat} (h : Inside n es) :
    mass n (dv es) = 2*es.length ∧ moment n (dv es) = (es.map label).sum ∧
        od n (dv es) = (es.map (fun e => e.1%2 + e.2%2)).sum := by
  induction es with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero,List.map_nil,List.sum_nil]
    exact ⟨total_zero (fun _ _ => rfl),total_zero (fun _ _ => by simp [weight,dv,deg]),
      total_zero (fun _ _ => by simp [oddPart,dv,deg])⟩
  | cons e l ih =>
    obtain ⟨x,y⟩ := e
    have hh := h (x,y) List.mem_cons_self
    have hx : x < n+1 := Nat.lt_succ_of_le hh.1
    have hy : y < n+1 := Nat.lt_succ_of_le hh.2.1
    have ⟨a,b,c⟩ := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    let g := fun j => dv l j + point x j
    have e1 : ∀ j, g j = dv l j + point x j := fun _ => rfl
    have e2 : ∀ j, dv ((x,y)::l) j = g j + point y j := fun _ => rfl
    unfold od moment mass at *
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    rw [total_add _ e2,total_add _ e1,total_weight_add _ e2,total_weight_add _ e1,
      total_odd_add _ e2,total_odd_add _ e1,total_point hx,total_point hy,
      total_weight_point hx,total_weight_point hy,total_odd_point hx,total_odd_point hy]
    simp only [label] at *
    omega

theorem sum_perm {u v : List Nat} (h : u.Perm v) : u.sum = v.sum := by
  induction h with
  | nil => rfl
  | cons e _ ih => simp [ih]
  | swap e f _ => simp only [List.sum_cons]; omega
  | trans _ _ ih ih' => exact ih.trans ih'

theorem odds_sum (k : Nat) : (odds k).sum = k*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have eq : odds (k+1) = odds k ++ [2*k+1] := by simp [odds,List.range_succ]
    rw [eq,List.sum_append,ih,Nat.add_mul,Nat.mul_add]
    simp
    omega

theorem odd_width {k w : Nat} (h : w ∈ odds k) : w%2 = 1 ∧ w < 2*k := by
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp h
  have := List.mem_range.mp hi
  omega

variable {n b : Nat} {M : List Nat} {es : Edges} {f : Board}

theorem adjusted_total (es : Edges) (h : ∀ e ∈ es, e.1 < e.2) :
    (es.map label).sum = (es.map width).sum + 2*(es.map Prod.fst).sum := by
  induction es with
  | nil => rfl
  | cons e l ih =>
    have t := h e List.mem_cons_self
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,List.sum_cons,label,width]
    omega

theorem adjusted_odd (es : Edges) (h : ∀ e ∈ es, e.1 < e.2 ∧ width e%2 = 1) :
    (es.map (fun e => e.1%2 + e.2%2)).sum = es.length := by
  induction es with
  | nil => rfl
  | cons e l ih =>
    have ⟨lt,odd⟩ := h e List.mem_cons_self
    unfold width at odd
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem Folds.valid (h : Folds n b M es) (r : Represents f n ((0,b)::es))
    (size : n = 2*M.sum+b) (room : M.length ≤ n) :
    Valid ((degBoard f ((0,b)::es)).cut n M.length) (n+1) (n-M.length) := by
  have length : es.length = M.length := by rw [←h.src,List.length_map]
  have lt : ∀ e ∈ es, e.1 < e.2 := fun e he => (h.inside e he).2.1
  have par : ∀ e ∈ es, e.1 < e.2 ∧ width e%2 = 1 := by
    intro e he
    have member := h.widths.mem_iff.mp (List.mem_map.mpr ⟨e,he,rfl⟩)
    exact ⟨lt e he,(odd_width member).1⟩
  have ⟨a,w,o⟩ := deg_totals r.inside
  rw [List.length_cons,length] at a
  rw [List.map_cons,List.sum_cons, adjusted_total es lt, sum_perm h.widths, odds_sum,h.src] at w
  rw [List.map_cons,List.sum_cons,adjusted_odd es par,length] at o
  have l0 : label (0,b) = b := by simp [label]
  rw [l0] at w
  apply valid_seed r.normalize.shape room (degree_out r.inside)
  · exact a
  · change moment n (dv ((0,b)::es)) = _
    omega
  · change od n (dv ((0,b)::es)) = _
    omega

theorem remote_open {i K t : Nat} (v : Valid (f.cut n i) K (n-i))
    (high : 2*i+1 < t) (fit : t ≤ n) (used : 0 < f.degree t) : OpenCut (f.cut n i) := by
  apply Classical.byContradiction
  intro closed
  have h := congrFun (stuck_eq v closed) (t-(i+1))
  have lo : ¬ t-(i+1) ≤ i := by omega
  have eq : i+1+(t-(i+1)) = t := by omega
  simp [Board.cut,lo,eq,fit] at h
  omega

theorem Folds.graph (h : Folds n b M es) (size : n = 2*M.sum+b) (hb : 0 < b)
    (room : M.length < n) (remote : ∃ t, 2*M.length+1 < t ∧ (t = b ∨ t ∈ es.map Prod.snd)) :
    ∃ final, Adds n M.length ((0,b)::es) final ∧ Cycle n final := by
  obtain ⟨f,r⟩ := h.rep hb (by omega)
  have val := h.valid r size (by omega)
  apply completion r.normalize val room
  intro _
  obtain ⟨t,gt,mem⟩ := remote
  have present : t ∈ (((0,b)::es).map Prod.snd) := List.mem_cons.mpr mem
  have pos := List.count_pos_iff.mpr present
  have deg : 0 < deg t ((0,b)::es) := by rw [deg_cols]; omega
  have fit : t ≤ n := by
    obtain ⟨e,he,eq⟩ := List.mem_map.mp present
    rw [←eq]
    exact (r.inside e he).2.1
  exact remote_open val gt fit deg

#print axioms Folds.graph
end Graham
