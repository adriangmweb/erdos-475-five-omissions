import PentReject

namespace Graham.Pent.Meter
variable {p n : Nat} {u v z f : V5} {es : Exceptions} {rs low : List Rule}

/-- A point at the least obstruction type cannot lie on a lower row.
The last clause retains the stronger information for three exceptional planes. -/
structure Requirements (p : Nat) (z : V5) (low rs : List Rule) : Prop where
  ordinary : everything p z rs
  minimal : ∀ j ∈ pairs, ∀ r ∈ low, ¬ r.row.Kills (pair j z) p
  exceptional : ∀ j k i, (turn j k (condition i)).Kills z p →
    ∃ r ∈ rs, (options i).any (enabled r) = true ∧ (turn j k r.row).Kills z p

theorem rank_ok {w : Blade} (pm : p ∈ pool) (r : rank (prep es n) w = true) :
    ∃ t ∈ [w.ab,w.ac,w.ad,w.bc,w.bd,w.cd], modulo p t ≠ 0 := by
  obtain ⟨t,mt,ok⟩ := List.any_eq_true.mp r
  refine ⟨t,mt,fun e => ?_⟩
  have bad := divisor_case pm (F:=fun _ => false) (d:=t.natAbs) (n:=n) (es:=es) ok
    (abs_div.mpr e)
  contradiction

variable [Fact p.Prime]

theorem Checked.plane (c : Checked p es) (h : Hard p z) (r : Requirements p z low rs)
    (hu : u.Kills z p) (hv : v.Kills z p)
    (ok : Meter.plane (prep es n) low rs (blade u v) = true) : False := by
  simp only [Meter.plane,Bool.and_eq_true,Bool.or_eq_true] at ok
  have rk := rank_ok c.pool_mem ok.1
  have vanish (t : V5) (zero : van (contract (blade u v) t) = true) : t.Kills z p :=
    blade_vanish h.can h.zero hu hv rk zero
  rcases ok.2 with ((bad|less)|next)|ex
  · obtain ⟨t,m,e⟩ := List.any_eq_true.mp bad
    exact h.noForbidden m (vanish t e)
  · obtain ⟨j,m,e⟩ := List.any_eq_true.mp less
    obtain ⟨a,ma,ea⟩ := List.any_eq_true.mp e
    have e' := vanish _ ea
    rw [V5.Kills,dot_pair] at e'
    exact r.minimal j m a ma e'
  · obtain ⟨j,m,e⟩ := List.any_eq_true.mp next
    obtain ⟨a,ma,ea⟩ := r.ordinary j m
    have test := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp e).2 a ma
    have kill : (turn j 0 a.row).Kills z p := by
      rw [V5.Kills,dot_turn]
      exact ea
    exact c.third h r.ordinary hu hv kill test
  obtain ⟨j,_,e⟩ := List.any_eq_true.mp ex
  obtain ⟨k,_,e⟩ := List.any_eq_true.mp e
  obtain ⟨i,_,e⟩ := List.any_eq_true.mp e
  simp only [Bool.and_eq_true,thirdAt] at e
  obtain ⟨a,ma,flag,kill⟩ := r.exceptional j k i (vanish _ e.1)
  have test := List.all_eq_true.mp e.2.2 a (List.mem_filter.mpr ⟨ma,flag⟩)
  exact c.third h r.ordinary hu hv kill test

def earlier (famil : List Rule) (i : Nat) := famil.filter fun r => r.i < i
def current (famil : List Rule) (i : Nat) := famil.filter fun r => i ≤ r.i

theorem Checked.typeAt {famil : List Rule} {i : Nat}
    (c : Checked p es) (h : Hard p z)
    (r : Requirements p z (earlier famil i) (current famil i)) (hu : u.Kills z p)
    (ok : Meter.typeAt (prep es n) famil i u = true) : False := by
  obtain ⟨j,m,e⟩ := List.any_eq_true.mp ok
  obtain ⟨a,ma,eq⟩ := r.ordinary j m
  have kill : (pair j a.row).Kills z p := by rwa [V5.Kills,dot_pair]
  have sp := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp e).2 a ma
  exact c.plane h r hu kill sp

#print axioms Checked.typeAt
end Graham.Pent.Meter
