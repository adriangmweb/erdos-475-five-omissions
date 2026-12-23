import Elevacion
namespace Graham

/-- Primalidad elemental, sin depender de Mathlib. -/
def IsPrime (p : Nat) := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p
def scale (p a : Nat) (x : Int) := modulo p ((a:Int)*x)
def Canonical (p : Nat) (C : List Int) : Prop :=
  C.Nodup ∧ ∀ x ∈ C, 0 < x ∧ x < (p:Int)

variable {a b p : Nat} {x y : Int} {C D : List Int}

theorem mem_nonzero : x ∈ nonzero p ↔ 0 < x ∧ x < (p:Int) := by
  constructor
  · intro h
    obtain ⟨j,hj,e⟩ := List.mem_map.mp h
    have := List.mem_range'_1.mp hj
    change (j:Int) = x at e
    omega
  · intro h
    refine List.mem_map.mpr ⟨x.toNat,List.mem_range'_1.mpr (by omega),?_⟩
    exact Int.toNat_of_nonneg (by omega)

theorem nonzero_simple (p : Nat) : (nonzero p).Nodup :=
  map_injective (List.nodup_range' _) (fun _ _ _ _ e => Int.ofNat_inj.mp e)

theorem normal (h : 0 ≤ x ∧ x < (p:Int)) : modulo p x = x :=
  Int.emod_eq_of_lt h.1 h.2

theorem mod_range (pos : 0 < p) (x : Int) : 0 ≤ modulo p x ∧ modulo p x < (p:Int) :=
  ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩

theorem mod_mod (p : Nat) (x : Int) : modulo p (modulo p x) = modulo p x :=
  Int.emod_emod _ _

theorem canonical_mod (c : Canonical p C) : C.map (modulo p) = C := by
  have h : ∀ x ∈ C, modulo p x = id x := fun x hx =>
    normal ⟨Int.le_of_lt (c.2 x hx).1,(c.2 x hx).2⟩
  simpa using List.map_congr_left h

theorem IsPrime.coprime (prime : IsPrime p) (ha : 0 < a) (lt : a < p) :
    p.Coprime a := by
  rcases prime.2 _ (Nat.gcd_dvd_left p a) with h | h
  · exact h
  · have := Nat.le_of_dvd ha (Nat.gcd_dvd_right p a)
    omega

theorem scale_eq (h : modulo p x = modulo p y) (a : Nat) : scale p a x = scale p a y := by
  unfold scale modulo
  rw [Int.mul_emod,Int.mul_emod (a:Int) y,show x % (p:Int) = y % p from h]

theorem scale_cancel (co : p.Coprime a) (e : scale p a x = scale p a y) :
    modulo p x = modulo p y := by
  have h := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e)
  rw [←Int.mul_sub,←Int.dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast,Int.natCast_dvd_natCast] at h
  have z := co.dvd_of_dvd_mul_left h
  have d : (p:Int) ∣ x-y := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr z)
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd d)

theorem scale_mult (p a b : Nat) (x : Int) :
    scale p a (scale p b x) = modulo p (((a:Int)*b)*x) := by
  unfold scale modulo
  rw [Int.mul_emod (a:Int) _ _,Int.emod_emod,←Int.mul_emod,←Int.mul_assoc]

theorem scale_mul_one (e : scale p a b = 1) (x : Int) :
    scale p a (scale p b x) = modulo p x := by
  have eq : ((a:Int)*b) % (p:Int) = 1 := e
  rw [scale_mult]
  unfold modulo
  rw [Int.mul_emod,eq,Int.one_mul,Int.emod_emod]

theorem scale_comm (p a b : Nat) : scale p a b = scale p b a := by
  unfold scale
  rw [Int.mul_comm]

theorem scale_zero (p a : Nat) : scale p a 0 = 0 := by simp [scale,modulo]

theorem scale_nonzero (pos : 0 < p) (co : p.Coprime a) (h : 0 < x ∧ x < (p:Int)) :
    0 < scale p a x ∧ scale p a x < (p:Int) := by
  have nz : scale p a x ≠ 0 := by
    intro e
    rw [←scale_zero p a] at e
    have eq := scale_cancel co e
    rw [normal (x:=x) (by omega),normal (x:=0) (by omega)] at eq
    omega
  have g : 0 ≤ scale p a x ∧ scale p a x < (p:Int) := mod_range pos _
  omega

theorem Canonical.scaled (c : Canonical p C) (pos : 0 < p) (co : p.Coprime a) :
    Canonical p (C.map (scale p a)) := by
  constructor
  · refine map_injective c.1 ?_
    intro x hx y hy e
    have := c.2 x hx
    have := c.2 y hy
    have eq := scale_cancel co e
    rw [normal (x:=x) (by omega),normal (x:=y) (by omega)] at eq
    exact eq
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact scale_nonzero pos co (c.2 y hy)

theorem scale_all (pos : 0 < p) (co : p.Coprime a) :
    ((nonzero p).map (scale p a)).Perm (nonzero p) := by
  have c : Canonical p (nonzero p) := ⟨nonzero_simple _,fun _ h => mem_nonzero.mp h⟩
  have d := c.scaled pos co
  exact perm_by_size d.1 (List.length_map _ ) (fun x hx => mem_nonzero.mpr (d.2 x hx))

theorem inverse (prime : IsPrime p) (co : p.Coprime a) :
    ∃ b, 0 < b ∧ b < p ∧ scale p a b = 1 := by
  have hp := prime.1
  have h := (scale_all (by omega) co).mem_iff.mpr (mem_nonzero (p:=p) (x:=1) |>.mpr (by omega))
  obtain ⟨x,hx,e⟩ := List.mem_map.mp h
  have r := mem_nonzero.mp hx
  exact ⟨x.toNat,by omega,by omega,by rw [Int.toNat_of_nonneg (by omega)]; exact e⟩

theorem scale_add (p a : Nat) (x y : Int) :
    scale p a (x+y) = modulo p (scale p a x + scale p a y) := by
  unfold scale modulo
  rw [Int.mul_add,Int.add_emod]

theorem scan_scale (p a : Nat) (D : List Int) (x y : Int) (h : modulo p y = scale p a x) :
    (((D.map (scale p a)).scanl (· + ·) y).map (modulo p)) =
      (D.scanl (· + ·) x).map (scale p a) := by
  induction D generalizing x y with
  | nil => exact congrArg (fun z => [z]) h
  | cons d t ih =>
    rw [List.map_cons,List.scanl_cons,List.scanl_cons,List.map_cons,List.map_cons,h]
    have step : modulo p (y+scale p a d) = scale p a (x+d) := by
      rw [scale_add,←h]
      exact (Int.emod_add_emod _ _ _).symm
    rw [ih _ _ step]

theorem GrahamFor.scaled (g : GrahamFor p C) (pos : 0 < p) (co : p.Coprime a) :
    GrahamFor p (C.map (scale p a)) := by
  obtain ⟨D,perm,dup⟩ := g
  have q := (perm.map (scale p a)).trans (scale_all pos co)
  rw [List.map_append,List.map_map] at q
  have eq : scale p a ∘ modulo p = modulo p ∘ scale p a := by
    funext j
    simp only [Function.comp_apply, show modulo p (scale p a j) = scale p a j from mod_mod p _]
    exact scale_eq (mod_mod p j) a
  rw [eq,←List.map_map] at q
  have sp := congrArg List.tail (scan_scale p a D 0 0 (by simp [modulo,scale_zero]))
  rw [←List.map_tail,←List.map_tail] at sp
  refine ⟨D.map (scale p a),q,?_⟩
  unfold partials at *
  rw [sp]
  generalize D.scanl (· + ·) 0 = W at *
  have inject : ∀ (l : List Int), (l.map (modulo p)).Nodup → (l.map (scale p a)).Nodup := by
    intro l
    induction l with
    | nil => simp
    | cons x t ih =>
      rw [List.map_cons,List.nodup_cons,List.map_cons,List.nodup_cons]
      rintro ⟨skip,tail⟩
      refine ⟨?_,ih tail⟩
      intro hx
      obtain ⟨j,m,e⟩ := List.mem_map.mp hx
      exact skip (List.mem_map.mpr ⟨j,m,scale_cancel co e⟩)
  exact inject _ dup

theorem unscale (g : GrahamFor p (C.map (scale p a))) (prime : IsPrime p)
    (co : p.Coprime a) : GrahamFor p C := by
  obtain ⟨b,hb,hp,e⟩ := inverse prime co
  rw [scale_comm] at e
  have q := g.scaled (by omega) (prime.coprime hb hp)
  rw [List.map_map,show scale p b ∘ scale p a = modulo p from funext (scale_mul_one e)] at q
  unfold GrahamFor at q
  rw [List.map_map,show modulo p ∘ modulo p = modulo p from funext (mod_mod p)] at q
  exact q

#print axioms unscale
end Graham
