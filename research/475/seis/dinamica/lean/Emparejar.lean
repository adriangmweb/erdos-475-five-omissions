import Ternas
namespace Graham.Mirror

/-- Se excluyen únicamente las aristas del grafo x → -2x. -/
def Arrow (p : Nat) (x y : Int) := (p:Int) ∣ 2*x+y
def Bad (p : Nat) (x y : Int) := Arrow p x y ∨ Arrow p y x
def Residue (p : Nat) (x : Int) := 0 < x ∧ x < (p:Int)

variable {p : Nat} {x y z u : Int}

theorem Bad.rev (b : Bad p x y) : Bad p y x := b.symm

theorem Arrow.out (a : Arrow p x y) (b : Arrow p x z)
    (hy : Residue p y) (hz : Residue p z) : y = z := by
  have d : (p:Int) ∣ y-z := by rw [show y-z=(2*x+y)-(2*x+z) by omega]; exact Int.dvd_sub a b
  have e : modulo p y = modulo p z :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd d)
  unfold Residue at *
  exact close_eq (by omega) (by omega) e

theorem Arrow.into (a : Arrow p y x) (b : Arrow p z x)
    (pr : IsPrime p) (large : 3 < p) (hy : Residue p y) (hz : Residue p z) : y = z := by
  have d : (p:Int) ∣ 2*y-2*z := by
    rw [show 2*y-2*z=(2*y+x)-(2*z+x) by omega]
    exact Int.dvd_sub a b
  have e : scale p 2 y = scale p 2 z :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd d)
  unfold Residue at *
  exact close_eq (by omega) (by omega) (scale_cancel (pr.coprime (by decide) (by omega)) e)

theorem Arrow.no_triangle (a : Arrow p x y) (b : Arrow p y z) (c : Arrow p z x)
    (pr : IsPrime p) (large : 3 < p) (hx : Residue p x) : False := by
  have d : (p:Int) ∣ 9*x := by
    rw [show 9*x=4*(2*x+y)-2*(2*y+z)+(2*z+x) by omega]
    exact Int.dvd_add (Int.dvd_sub (Int.dvd_mul_of_dvd_right a)
      (Int.dvd_mul_of_dvd_right b)) c
  have co := pr.coprime (a:=3) (by decide) (by omega)
  have e : scale p 3 (scale p 3 x) = 0 := by
    rw [scale_mult]
    exact Int.emod_eq_zero_of_dvd d
  have := scale_nonzero (by omega) co (scale_nonzero (by omega) co hx)
  omega

theorem no_star (pr : IsPrime p) (large : 3 < p)
    (hy : Residue p y) (hz : Residue p z) (hu : Residue p u)
    (yz : y ≠ z) (yu : y ≠ u) (zu : z ≠ u)
    (a : Bad p x y) (b : Bad p x z) (c : Bad p x u) : False := by
  rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c
  · exact yz (a.out b hy hz)
  · exact yz (a.out b hy hz)
  · exact yu (a.out c hy hu)
  · exact zu (b.into c pr large hz hu)
  · exact zu (b.out c hz hu)
  · exact yu (a.into c pr large hy hu)
  · exact yz (a.into b pr large hy hz)
  · exact yz (a.into b pr large hy hz)

theorem no_triad (pr : IsPrime p) (large : 3 < p)
    (hx : Residue p x) (hy : Residue p y) (hz : Residue p z)
    (_xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a : Bad p x y) (b : Bad p y z) (c : Bad p x z) : False := by
  rcases a with a | a
  · have d := b.resolve_right (fun r => xz (a.into r pr large hx hz))
    have e := c.resolve_left (fun r => yz (a.out r hy hz))
    exact a.no_triangle d e pr large hx
  · have d := b.resolve_left (fun r => xz (a.out r hx hz))
    have e := c.resolve_right (fun r => yz (a.into r pr large hy hz))
    exact a.no_triangle e d pr large hy

theorem matching (pr : IsPrime p) (large : 3 < p) (good : Canonical p [x,y,z,u]) :
    (¬Bad p x y ∧ ¬Bad p z u) ∨ (¬Bad p x z ∧ ¬Bad p y u) ∨
    (¬Bad p x u ∧ ¬Bad p y z) := by
  have d := good.1
  simp at d
  have ax : Residue p x := good.2 x (by simp)
  have ay : Residue p y := good.2 y (by simp)
  have az : Residue p z := good.2 z (by simp)
  have au : Residue p u := good.2 u (by simp)
  have s1 := no_star (x:=x) pr large ay az au (by grind) (by grind) (by grind)
  have s2 := no_star (x:=y) pr large ax az au (by grind) (by grind) (by grind)
  have s3 := no_star (x:=z) pr large ax ay au (by grind) (by grind) (by grind)
  have s4 := no_star (x:=u) pr large ax ay az (by grind) (by grind) (by grind)
  have t1 := no_triad pr large ax ay az (by grind) (by grind) (by grind)
  have t2 := no_triad pr large ax ay au (by grind) (by grind) (by grind)
  have t3 := no_triad pr large ax az au (by grind) (by grind) (by grind)
  have t4 := no_triad pr large ay az au (by grind) (by grind) (by grind)
  grind only [→ Bad.rev]

end Graham.Mirror
