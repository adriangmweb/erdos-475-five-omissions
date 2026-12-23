import Grafo
namespace Graham

variable {f : Board} {n i K : Nat} {s : Cut} {edges : Edges}

theorem mass_positive (v : Valid s K 1) : 0 < total K s.R := by
  apply Classical.byContradiction
  intro h
  have b := v.balance
  have zero : ∀ a, total K a = 0 → total K (weight a) = 0 := by
    intro a ha
    apply total_zero
    intro j hj
    have := total_elem (f:=a) hj
    have za : a j = 0 := by omega
    simp [weight,za]
  have z1 := zero s.R (by omega)
  have z2 := zero s.L (by omega)
  have := v.energy
  omega

theorem unit_shape (a : Nat → Nat) (mass : total K a = 1)
    (w : total K (weight a) = 0) (out : ∀ j, K ≤ j → a j = 0) :
    a 0 = 1 ∧ ∀ j, 0 < j → a j = 0 := by
  have zero : ∀ j, 0 < j → a j = 0 := by
    intro j hj
    by_cases h : j < K
    · have h' := total_elem (f:=weight a) h
      have e : weight a j = 0 := by omega
      have hpos : a j ≤ weight a j := by
        have q := Nat.mul_le_mul_right (a j) hj
        simpa [weight] using q
      omega
    · exact out j (by omega)
  refine ⟨?_,zero⟩
  cases K with
  | zero => simp [total] at mass
  | succ k =>
    rw [total_shift, total_zero (f:=shift a) (fun j _ => zero (j+1) (by omega))] at mass
    omega

theorem unit_profiles (v : Valid s K 1) :
    (s.L 0 = 1 ∧ ∀ j, 0 < j → s.L j = 0) ∧ (s.R 0 = 1 ∧ ∀ j, 0 < j → s.R j = 0) := by
  have p := mass_positive v
  have b := v.balance
  have e := v.energy
  exact ⟨unit_shape (K:=K) s.L (by omega) (by omega) (fun j h => (v.outside j h).1),
    unit_shape (K:=K) s.R (by omega) (by omega) (fun j h => (v.outside j h).2)⟩

theorem close_last (r : Represents f n edges) (v : Valid (f.cut n i) K 1)
    (last : i+1 = n) : Cycle n ((i,n)::edges) := by
  obtain ⟨⟨l0,l⟩,r0,_⟩ := unit_profiles v
  simp [Board.cut,last] at l0 r0
  have cap := r.shape.bound i (by omega)
  refine r.close (by omega) (by omega) (by omega) (by omega) r0 ?_
  intro j hj hji hjn
  have zero := l (i-j) (by omega)
  have eq : i-(i-j) = j := by omega
  simp [Board.cut,eq] at zero
  have := r.shape.bound j hj
  omega

/-- Se añaden en orden exactamente las aristas con sumas 2i+1, 2i+3, ...,
2n-1. El primer argumento es el índice de la próxima suma. -/
inductive Adds (n : Nat) : Nat → Edges → Edges → Prop
  | done (edges : Edges) : Adds n n edges edges
  | step {i x y : Nat} {edges final : Edges}
      (earlier : i < n) (sum : x + y = 2*i+1)
      (rest : Adds n (i+1) ((x,y)::edges) final) : Adds n i edges final

theorem completion {f : Board} {n i K : Nat} {edges : Edges} (r : Represents f n edges)
    (v : Valid (f.cut n i) K (n-i)) (before : i < n)
    (openWhenNeeded : 1 < n-i → OpenCut (f.cut n i)) :
    ∃ final, Adds n i edges final ∧ Cycle n final := by
  by_cases last : i+1 = n
  · have one : n-i = 1 := by omega
    rw [one] at v
    refine ⟨(i,n)::edges,Adds.step (x:=i) (y:=n) before (by omega) ?_,close_last r v last⟩
    rw [last]
    exact Adds.done _
  have openNow := openWhenNeeded (by omega)
  have choose : ∃ d, Legal (f.cut n i) d ∧
      (2 < n-i → ∀ t, Advance (f.cut n i) t d → OpenCut t) := by
    by_cases h : 2 < n-i
    · obtain ⟨d,m,t⟩ := local_step v h openNow
      exact ⟨d,m,fun _ => t⟩
    · obtain ⟨d,m⟩ := openNow
      exact ⟨d,m,fun p => False.elim (h p)⟩
  obtain ⟨d,m,next⟩ := choose
  have sep := cut_separate r.shape v m
  have adv := cut_advance r.shape v m
  have val := adv.valid v m
  have eq : n-i-1 = n-(i+1) := by omega
  rw [eq] at val
  have hx := (cut_bounds v m).1
  obtain ⟨final,add,fin⟩ := completion (r.put sep) val (by omega)
      (fun h => next (by omega) _ adv)
  exact ⟨final,Adds.step (x:=i-d) (y:=i+1+d) before (by omega) add,fin⟩
termination_by n-i
decreasing_by omega

#print axioms completion
end Graham
