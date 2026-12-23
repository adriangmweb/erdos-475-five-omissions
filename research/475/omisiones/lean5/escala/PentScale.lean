import Ternas

namespace Graham.Pent
open Mirror

variable {m p k : Nat} {a b x y z : Int}

/-- The centered representative of an arbitrary integer, with the representative
as the first argument so that it can also be supplied by a prior dilation. -/
def Represents (m : Nat) (u v : Int) : Prop :=
  -(m:Int) ≤ u ∧ u ≤ (m:Int) ∧ modulo (2*m+1) u = modulo (2*m+1) v

theorem Represents.exact (h : Represents m a x) (bounds : -(m:Int) ≤ x ∧ x ≤ (m:Int)) :
    a = x := by
  obtain ⟨le,hi,e⟩ := h
  exact close_eq (by omega) (by omega) e

theorem Represents.subtract (h : Represents m a x)
    (bounds : (m:Int) < x ∧ x ≤ 3*(m:Int)+1) :
    a = x - ((2*m+1:Nat):Int) := by
  obtain ⟨le,hi,e⟩ := h
  apply close_eq (p:=2*m+1) (by omega) (by omega)
  rw [e]
  unfold modulo
  rw [Int.sub_emod,Int.emod_self,Int.sub_zero,Int.emod_emod]

theorem Represents.neg (h : Represents m a x) : Represents m (-a) (-x) := by
  obtain ⟨le,hi,e⟩ := h
  refine ⟨by omega,by omega,?_⟩
  have t := mod_diff (2*m+1) 0 a
  rw [e,mod_diff] at t
  simpa only [Int.zero_sub] using t.symm

theorem normalized_mul (p q k : Nat) (x : Int) :
    scale p (q*k) x = scale p q (scale p k x) := by
  rw [scale_mult,scale,Int.natCast_mul]

theorem normalized_rep (m q k : Nat) (x : Int) :
    Represents m (f m (q*k) x) ((q:Int)*f m k x) := by
  have bound : -(m:Int) ≤ f m (q*k) x ∧ f m (q*k) x ≤ (m:Int) := by
    have := mod_range (p:=2*m+1) (by omega) (((q*k:Nat):Int)*x)
    unfold f centered scale
    split <;> omega
  refine ⟨bound.1,bound.2,?_⟩
  rw [f_mod,normalized_mul,←f_mod m k x]
  exact scale_eq (mod_mod _ _) q

/-- If the sum is p+1 or p-1, either all three triple with exactly one
correction each, or two double with one correction and the third with none. -/
theorem high_triple {u v w s t l e : Int} (pos : 0 < m)
    (hx : x ≤ (m:Int)) (hy : y ≤ (m:Int)) (hz : z ≤ (m:Int))
    (small : -1 ≤ e ∧ e ≤ 1) (sum : x+y+z = ((2*m+1:Nat):Int)+e)
    (dx : Represents m u (2*x)) (dy : Represents m v (2*y)) (dz : Represents m w (2*z))
    (tx : Represents m s (3*x)) (ty : Represents m t (3*y)) (tz : Represents m l (3*z)) :
    u+v+w = 2*e ∨ s+t+l = 3*e := by
  by_cases ix : 3*x ≤ (m:Int)
  · left
    rw [dx.exact (by omega),dy.subtract (by omega),dz.subtract (by omega)]
    omega
  by_cases iy : 3*y ≤ (m:Int)
  · left
    rw [dx.subtract (by omega),dy.exact (by omega),dz.subtract (by omega)]
    omega
  by_cases iz : 3*z ≤ (m:Int)
  · left
    rw [dx.subtract (by omega),dy.subtract (by omega),dz.exact (by omega)]
    omega
  right
  rw [tx.subtract (by omega),ty.subtract (by omega),tz.subtract (by omega)]
  omega

theorem unit_lifts (m : Nat) (h : -3*(m:Int) ≤ x ∧ x ≤ 3*(m:Int))
    (e : modulo (2*m+1) x = 1) :
    x = 1 ∨ x = ((2*m+1:Nat):Int)+1 ∨ x = 1-((2*m+1:Nat):Int) := by
  have pos : 0 < m := by
    have := (mod_range (p:=2*m+1) (by omega) x).2
    omega
  have e1 := e.trans (normal (p:=2*m+1) (x:=1) (by omega)).symm
  by_cases big : x > 2*(m:Int)+1
  · right; left
    apply close_eq (p:=2*m+1) (by omega) (by omega)
    rw [e1]
    unfold modulo
    rw [Int.add_emod,Int.emod_self,Int.zero_add,Int.emod_emod]
  by_cases low : x ≤ -2*(m:Int)
  · right; right
    apply close_eq (p:=2*m+1) (by omega) (by omega)
    rw [e1]
    unfold modulo
    rw [Int.sub_emod,Int.emod_self,Int.sub_zero,Int.emod_emod]
  left
  exact close_eq (by omega) (by omega) e1

theorem unwrap_triple {u v w s t l : Int} (pos : 0 < m)
    (hx : -(m:Int) ≤ x ∧ x ≤ (m:Int))
    (hy : -(m:Int) ≤ y ∧ y ≤ (m:Int))
    (hz : -(m:Int) ≤ z ∧ z ≤ (m:Int))
    (one : modulo (2*m+1) (x+y+z) = 1)
    (dx : Represents m u (2*x)) (dy : Represents m v (2*y)) (dz : Represents m w (2*z))
    (tx : Represents m s (3*x)) (ty : Represents m t (3*y)) (tz : Represents m l (3*z)) :
    x+y+z = 1 ∨ u+v+w = 2 ∨ s+t+l = 3 := by
  rcases unit_lifts m (by omega) one with e|e|e
  · exact Or.inl e
  · exact Or.inr (high_triple pos hx.2 hy.2 hz.2 (by omega) e dx dy dz tx ty tz)
  · have dx' := dx.neg
    have dy' := dy.neg
    have dz' := dz.neg
    have tx' := tx.neg
    have ty' := ty.neg
    have tz' := tz.neg
    simp only [←Int.mul_neg] at dx' dy' dz' tx' ty' tz'
    have h := high_triple (e:=-1) pos (by omega) (by omega) (by omega) (by omega)
      (by omega) dx' dy' dz' tx' ty' tz'
    omega

/-- An arbitrary selected pair is the first two entries after permutation. -/
theorem scale_triple (pr : IsPrime (2*m+1)) (large : 60 ≤ m)
    (c : Canonical (2*m+1) [a,b,x,y,z])
    (zero : modulo (2*m+1) [a,b,x,y,z].sum = 0)
    (nz : modulo (2*m+1) (a+b) ≠ 0) :
    ∃ (q k : Nat), (q=1 ∨ q=2 ∨ q=3) ∧ (2*m+1).Coprime k ∧
      f m k x + f m k y + f m k z = (q:Int) ∧
      modulo (2*m+1) (f m k a + f m k b) = modulo (2*m+1) (-(q:Int)) := by
  have total : modulo (2*m+1) ((x+y+z)+(a+b)) = 0 := by
    rw [show (x+y+z)+(a+b) = [a,b,x,y,z].sum by simp only [List.sum_cons,List.sum_nil]; omega]
    exact zero
  have tn : modulo (2*m+1) (x+y+z) ≠ 0 := by
    intro bad
    rw [mod_add,bad,Int.zero_add,mod_mod] at total
    exact nz total
  obtain ⟨t,cop,one⟩ := normalize pr tn
  have pair := compensate one (f_zero m t total)
  have tr : modulo (2*m+1) (f m t x+f m t y+f m t z) = 1 := by
    rw [mod_add,f_pair,f_mod,←scale_add,one]
  have v := f_valid c cop
  have bound (u : Int) (mem : u ∈ [a,b,x,y,z]) :
      -(m:Int) ≤ f m t u ∧ f m t u ≤ (m:Int) := by
    have r := signs_range (v.inside _ (List.mem_map.mpr ⟨u,mem,rfl⟩))
    exact ⟨r.1,r.2.1⟩
  have val := unwrap_triple (by omega) (bound x (by simp)) (bound y (by simp)) (bound z (by simp)) tr
    (normalized_rep m 2 t x) (normalized_rep m 2 t y) (normalized_rep m 2 t z)
    (normalized_rep m 3 t x) (normalized_rep m 3 t y) (normalized_rep m 3 t z)
  have choose : ∃ q : Nat, (q=1 ∨ q=2 ∨ q=3) ∧
      f m (q*t) x+f m (q*t) y+f m (q*t) z = (q:Int) := by
    rcases val with e|e|e
    · exact ⟨1,by omega,by simpa using e⟩
    · exact ⟨2,by omega,e⟩
    · exact ⟨3,by omega,e⟩
  obtain ⟨q,hq,sum⟩ := choose
  refine ⟨q,q*t,hq,(pr.coprime (a:=q) (by omega) (by omega)).mul_right cop,sum,?_⟩
  rw [f_pair,normalized_mul,pair,scale_eq (mod_mod _ _) q]
  simp [scale]

#print axioms scale_triple
end Graham.Pent
