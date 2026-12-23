import PentRawGate
import PentRawSpecial
import General

namespace Graham.Pent
open Mirror

namespace Raw

theorem hit_odd {m : Nat} {z : V5} (mode : Mode) (pr : IsPrime (2*m+1))
    (large : 60 ≤ m) (c : Canonical (2*m+1) z.toList)
    (zero : modulo (2*m+1) z.toList.sum = 0)
    (good : z.strong (2*m+1)) (sol : Fin5.Solves (2*m+1))
    (bad : ¬ GrahamFor (2*m+1) z.toList)
    (ex : modulo (2*m+1) (mode.rule.dot z) = 0) :
    ∃ q ∈ mode.allowed, ∃ u ∈ rawRows q, u.Kills z (2*m+1) := by
  have nz := good z.a (by simp [V5.toList]) z.b (by simp [V5.toList])
  have total : modulo (2*m+1) ((z.c+z.d+z.e)+(z.a+z.b)) = 0 := by
    rw [show (z.c+z.d+z.e)+(z.a+z.b) = z.toList.sum
        by simp only [V5.toList,List.sum_cons,List.sum_nil];omega]
    exact zero
  have tn : modulo (2*m+1) (z.c+z.d+z.e) ≠ 0 := by
    intro eq
    rw [mod_add,eq,Int.zero_add,mod_mod] at total
    exact nz total
  obtain ⟨t,cop,one⟩ := normalize pr tn
  have pa := compensate one (f_zero m t total)
  have tr : modulo (2*m+1) (f m t z.c+f m t z.d+f m t z.e) = 1 := by
    rw [mod_add,f_pair,f_mod,←scale_add,one]
  have v := f_valid c cop
  have bound (u : Int) (mem : u ∈ z.toList) :
      -(m:Int) ≤ f m t u ∧ f m t u ≤ (m:Int) := by
    have r := signs_range (v.inside _ (List.mem_map.mpr ⟨u,mem,rfl⟩))
    exact ⟨r.1,r.2.1⟩
  have rule : modulo (2*m+1) (mode.rule.dot (scaled m t z)) = 0 := by
    rw [scaled_dot]
    exact f_zero m t ex
  obtain ⟨q,hq,triple⟩ := choices mode large z (bound z.c (by simp [V5.toList]))
    (bound z.d (by simp [V5.toList])) (bound z.e (by simp [V5.toList])) tr
    ((f_pair m t _ _).trans pa) rule
  have small := Mode.small hq
  have cp := (pr.coprime (a:=q) (by omega) (by omega)).mul_right cop
  refine ⟨q,hq,hit_at pr c good sol bad small cp triple ?_⟩
  rw [f_pair,normalized_mul,pa,scale_eq (mod_mod _ _) q]
  simp [scale]

theorem hit {p : Nat} {z : V5} (mode : Mode) (pr : IsPrime p) (large : 509 < p)
    (c : Canonical p z.toList) (zero : modulo p z.toList.sum = 0)
    (good : z.strong p) (sol : Fin5.Solves p) (bad : ¬ GrahamFor p z.toList)
    (ex : modulo p (mode.rule.dot z) = 0) :
    ∃ q ∈ mode.allowed, ∃ u ∈ rawRows q, u.Kills z p := by
  have odd := odd_prime pr (by omega)
  obtain ⟨m,eq⟩ : ∃ m : Nat, p = 2*m+1 := ⟨p/2,by omega⟩
  subst p
  exact hit_odd mode pr (by omega) c zero good sol bad ex

end Raw

/-- At least one of the raw obstruction rows for the first two positions
vanishes on a counterexample. -/
theorem raw_hit {p : Nat} {z : V5} (pr : IsPrime p) (large : 509 < p)
    (c : Canonical p z.toList) (zero : modulo p z.toList.sum = 0)
    (good : z.strong p) (sol : Fin5.Solves p) (bad : ¬ GrahamFor p z.toList) :
    ∃ q ∈ [1,2,3], ∃ u ∈ rawRows q, u.Kills z p :=
  Raw.hit .all pr large c zero good sol bad (by simp [Raw.Mode.rule,V5.dot,modulo])

theorem raw_hit5 {p : Nat} {z : V5} (pr : IsPrime p) (large : 509 < p)
    (c : Canonical p z.toList) (zero : modulo p z.toList.sum = 0)
    (good : z.strong p) (sol : Fin5.Solves p) (bad : ¬ GrahamFor p z.toList)
    (ex : modulo p (4*z.c+z.a+z.b) = 0) :
    ∃ q ∈ [1,3], ∃ u ∈ rawRows q, u.Kills z p := by
  apply Raw.hit .five pr large c zero good sol bad
  rw [show Raw.Mode.five.rule.dot z = 4*z.c+z.a+z.b by simp [Raw.Mode.rule,V5.dot];omega]
  exact ex

theorem raw_hit6 {p : Nat} {z : V5} (pr : IsPrime p) (large : 509 < p)
    (c : Canonical p z.toList) (zero : modulo p z.toList.sum = 0)
    (good : z.strong p) (sol : Fin5.Solves p) (bad : ¬ GrahamFor p z.toList)
    (ex : modulo p (3*(z.c-z.d)+z.a+z.b) = 0) :
    ∃ q ∈ [1,2], ∃ u ∈ rawRows q, u.Kills z p := by
  apply Raw.hit .six pr large c zero good sol bad
  rw [show Raw.Mode.six.rule.dot z = 3*(z.c-z.d)+z.a+z.b by simp [Raw.Mode.rule,V5.dot];omega]
  exact ex

theorem raw_hit7 {p : Nat} {z : V5} (pr : IsPrime p) (large : 509 < p)
    (c : Canonical p z.toList) (zero : modulo p z.toList.sum = 0)
    (good : z.strong p) (sol : Fin5.Solves p) (bad : ¬ GrahamFor p z.toList)
    (ex : modulo p (z.c-6*(z.a+z.b)) = 0) :
    ∃ q ∈ [2,3], ∃ u ∈ rawRows q, u.Kills z p := by
  apply Raw.hit .seven pr large c zero good sol bad
  rw [show Raw.Mode.seven.rule.dot z = z.c-6*(z.a+z.b) by simp [Raw.Mode.rule,V5.dot];omega]
  exact ex

#print axioms raw_hit
#print axioms raw_hit5
#print axioms raw_hit6
#print axioms raw_hit7
end Graham.Pent
