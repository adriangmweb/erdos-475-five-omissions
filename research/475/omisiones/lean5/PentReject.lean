import PentProbe
import PentEngine
import PentBlade
import PentSieveOK

namespace Graham.Pent.Meter
variable {p n : Nat} {u v z f : V5} {es : Exceptions} {rs : List Rule}

/-- A forbidden row would force a missing nonzero coordinate, a duplicate
or a pair of opposites. -/
theorem Hard.noForbidden (h : Hard p z) (m : f ∈ forbidden) : ¬ f.Kills z p := by
  have axis : ∀ a ∈ z.toList, modulo p a ≠ 0 := by
    intro a ha
    have e := h.can.2 a ha
    rw [normal (by omega)]
    omega
  rcases List.mem_append.mp m with f0 | f1
  · simp [axes] at f0
    rcases f0 with rfl|rfl|rfl|rfl|rfl <;>
      simp only [V5.Kills,V5.dot,Int.one_mul,Int.zero_mul,Int.add_zero,Int.zero_add] <;>
      exact axis _ (by simp [V5.toList])
  obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp f1
  have step : ∀ w : V5, Hard p w →
      modulo p (w.a+w.b) ≠ 0 ∧ modulo p (w.a-w.b) ≠ 0 := by
    intro w hw
    refine ⟨hw.strong _ (by simp [V5.toList]) _ (by simp [V5.toList]),?_⟩
    intro e
    have a := hw.can.2 w.a (by simp [V5.toList])
    have b := hw.can.2 w.b (by simp [V5.toList])
    have r : w.a = w.b :=
      (normal (p:=p) (x:=w.a) (by omega)).symm.trans
        ((Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr e).trans (normal (by omega)))
    exact (List.nodup_cons.mp hw.can.1).1 (by simp [r])
  have no := step _ (h.perm (pair_perm j z))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · rw [V5.Kills,dot_pair]
    simpa [V5.dot] using no.1
  · rw [V5.Kills,dot_pair]
    simpa [V5.dot,sub_eq_add_neg] using no.2

theorem ray_kill (h : Ray p z v) (e : f.Kills z p) : f.Kills v p := by
  obtain ⟨k,_,eq⟩ := h
  simp only [V5.toList,List.map_cons,List.map_nil,List.cons.injEq,and_true] at eq
  have key : (f.dot v : ZMod p) = k * (f.dot z : ZMod p) := by
    obtain ⟨a,b,c,d,e⟩ := eq
    simp only [V5.dot,Int.cast_add,Int.cast_mul,a,b,c,d,e,mul_add]
    rw [mul_left_comm (f.a:ZMod p) k, mul_left_comm (f.b:ZMod p) k, mul_left_comm (f.c:ZMod p) k,
      mul_left_comm (f.d:ZMod p) k,mul_left_comm (f.e:ZMod p) k]
  apply mod_zero.mpr
  rw [key,mod_zero.mp e,mul_zero]

structure Checked (p : Nat) (es : Exceptions) : Prop where
  large : 509 < p
  pool_mem : p ∈ pool
  sol : Fin5.Solves p
  special : ∀ a ∈ es, GrahamFor a.1 a.2.toList

def everything (p : Nat) (z : V5) (rs : List Rule) :=
  ∀ j ∈ pairs, ∃ r ∈ rs, r.row.Kills (pair j z) p

theorem divisor_case {F : Nat → Bool} {d : Nat} (hp : p ∈ pool)
    (checked : eachDivisor (prep es n).s d F = true) (div : p ∣ d) : F p = true := by
  apply divisor_ok (n:=n+1) (d:=d) hp _ div
  simp only [prep] at checked
  exact checked

variable [Fact p.Prime]

theorem Checked.collapse (c : Checked p es) (h : Hard p z) (hu : u.Kills z p)
    (hv : v.Kills z p) (ok : Meter.collapse (prep es n) (blade u v) p = true) : False := by
  obtain ⟨a,_,t⟩ := List.any_eq_true.mp ok
  obtain ⟨b,_,e⟩ := List.any_eq_true.mp t
  simp only [Bool.and_eq_true,bne_iff_ne] at e
  rcases blade_span h.can h.zero hu hv (a:=a) (b:=b) e.1.1 with ray | ⟨t,mt,ray⟩
  · exact passes_ok c.sol c.large c.special (h.resists.ray ray) e.1.2
  · exact passes_ok c.sol c.large c.special (h.resists.ray ray)
      (List.all_eq_true.mp e.2 t mt)

theorem Checked.fourth (c : Checked p es) (h : Hard p z)
    (all : everything p z rs) (r : Ray p z v) {j : Nat} (mem : j ∈ pairs)
    (ok : Meter.fourth (prep es n) rs v j = true) : False := by
  obtain ⟨f,m,eq⟩ := all j mem
  have dot : (pair j f.row).Kills z p := by rwa [V5.Kills,dot_pair]
  have div : p ∣ (f.row.dot (pair j v)).natAbs := by
    rw [abs_div,← dot_pair]
    exact ray_kill r dot
  have tt := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp ok).2 f m
  have E := divisor_case c.pool_mem (n:=n) (es:=es) (F:=fun b => passes (prep es n).es b v) (d:=(f.row.dot (pair j v)).natAbs) tt div
  exact passes_ok c.sol c.large c.special (h.resists.ray r) E

theorem Checked.line (c : Checked p es) (h : Hard p z) (all : everything p z rs)
    (r : Ray p z v) (ok : Meter.line (prep es n) rs v = true) : False := by
  have hr := h.resists.ray r
  simp only [Meter.line,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq] at ok
  rcases ok with ((bad|small)|four)|ent
  · simp [hr.regular] at bad
  · exact light c.large hr small.2 (by have := c.large; omega)
  · obtain ⟨j,m,e⟩ := List.any_eq_true.mp four
    exact c.fourth h all r m e
  · simp only [entire,Bool.and_eq_true,beq_iff_eq] at ent
    have t := List.all_eq_true.mp ent.2 p c.pool_mem
    simp only [Bool.or_eq_true,decide_eq_true_eq] at t
    rcases t with enough|ans
    · exact light c.large hr ent.1 enough
    · exact passes_ok c.sol c.large c.special hr ans

theorem Checked.third (c : Checked p es) (h : Hard p z) (all : everything p z rs)
    (hu : u.Kills z p) (hv : v.Kills z p) (hf : f.Kills z p)
    (ok : Meter.third (prep es n) rs (blade u v) (contract (blade u v) f) = true) : False := by
  simp only [Meter.third,Bool.and_eq_true] at ok
  by_cases div : p ∣ content (contract (blade u v) f)
  · exact c.collapse h hu hv (n:=n) (divisor_case c.pool_mem (n:=n) (es:=es)
      (F:=Meter.collapse (prep es n) (blade u v)) (d:=content (contract (blade u v) f)) ok.1 div)
  · exact c.line h all (blade_line h.can h.zero hu hv hf div) ok.2

#print axioms Checked.third
end Graham.Pent.Meter
