import Union
namespace Graham

def modulo (p : Nat) (x : Int) := x % (p:Int)
def half (m : Nat) (x : Int) := modulo (2*m+1) (((m:Int)+1)*x)
def nonzero (p : Nat) := (List.range' 1 (p-1)).map Int.ofNat
def partials (l : List Int) := (l.scanl (· + ·) 0).tail

/-- La lista de pasos y la de omisiones, ya en residuos, forman entre
ambas una permutación exacta de 1,...,p-1. Se comprueban las sumas
parciales no vacías, permitiendo una de valor cero. -/
def GrahamFor (p : Nat) (C : List Int) : Prop :=
  ∃ D : List Int, (D ++ C.map (modulo p)).Perm (nonzero p) ∧
                   ((partials D).map (modulo p)).Nodup

theorem half_twice (m : Nat) (x : Int) :
    half m (double x) = modulo (2*m+1) x := by
  have coeff : ((m:Int)+1)*2 = ((2*m+1:Nat):Int)+1 := by omega
  unfold half modulo double
  rw [←Int.mul_assoc,coeff,Int.add_mul,Int.one_mul,Int.mul_add_emod_self_left]

theorem twice_half (m : Nat) (x : Int) :
    modulo (2*m+1) (2*half m x) = modulo (2*m+1) x := by
  have eq := half_twice m x
  unfold half modulo double at *
  rw [Int.mul_emod, Int.emod_emod, ←Int.mul_emod,
    ←Int.mul_assoc,Int.mul_comm 2 ((m:Int)+1),Int.mul_assoc]
  exact eq

theorem close_eq {x y : Int} {p : Nat} (h : x-y < (p:Int)) (h' : y-x < (p:Int))
    (eq : modulo p x = modulo p y) : x = y := by
  by_cases le : y ≤ x
  · have z := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq
    rw [Int.emod_eq_of_lt (by omega) h] at z
    omega
  · have z := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq.symm
    rw [Int.emod_eq_of_lt (by omega) h'] at z
    omega

theorem half_inj {x y : Int} {m : Nat} (h : x-y ≤ 2*(m:Int)) (h' : y-x ≤ 2*(m:Int))
    (eq : half m x = half m y) : x = y := by
  apply close_eq (p:=2*m+1) (by omega) (by omega)
  rw [←twice_half,←twice_half m y,eq]

theorem half_add (m : Nat) (x y : Int) :
    half m (x+y) = modulo (2*m+1) (half m x + half m y) := by
  unfold half modulo
  rw [Int.mul_add,Int.add_emod]

theorem half_zero (m : Nat) : half m 0 = 0 := by simp [half,modulo]

theorem half_step (m : Nat) (x y : Int) (a : Int) (base : modulo (2*m+1) a = half m x) :
    modulo (2*m+1) (a+half m (y-x)) = half m y := by
  have step := half_add m x (y-x)
  rw [show x+(y-x)=y by omega,←base] at step
  rw [step]
  unfold modulo
  rw [Int.emod_add_emod]

theorem signs_simple (m : Nat) : (signs m).Nodup := by
  rw [signs,List.nodup_append]
  refine ⟨map_injective (List.nodup_range' _) ?_,map_injective (List.nodup_range' _) ?_,?_⟩
  · intro x _ y _ h
    exact Int.ofNat_inj.mp h
  · intro x _ y _ h
    unfold negStep at h
    omega
  · intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    have := List.mem_range'_1.mp hx
    unfold negStep
    change (x:Int) ≠ -(y:Int)
    omega

theorem signs_range {x : Int} {m : Nat} (h : x ∈ signs m) :
    -(m:Int) ≤ x ∧ x ≤ (m:Int) ∧ x ≠ 0 := by
  rcases List.mem_append.mp h with left | right
  · obtain ⟨j,hj,e⟩ := List.mem_map.mp left
    have := List.mem_range'_1.mp hj
    change (j:Int) = x at e
    omega
  · obtain ⟨j,hj,e⟩ := List.mem_map.mp right
    have := List.mem_range'_1.mp hj
    unfold negStep at e
    omega

theorem half_all (m : Nat) : ((signs m).map (half m)).Perm (nonzero (2*m+1)) := by
  apply perm_by_size
  · apply map_injective (signs_simple m)
    intro x hx y hy e
    have := signs_range hx
    have := signs_range hy
    exact half_inj (by omega) (by omega) e
  · simp [signs,nonzero]
    omega
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    have g := signs_range hz
    have lo : 0 ≤ half m z := Int.emod_nonneg _ (by omega)
    have hi : half m z < ((2*m+1:Nat):Int) := Int.emod_lt_of_pos _ (by omega)
    have nz : half m z ≠ 0 := by
      intro q
      rw [←half_zero m] at q
      exact g.2.2 (half_inj (by omega) (by omega) q)
    refine List.mem_map.mpr ⟨(half m z).toNat,List.mem_range'_1.mpr (by omega),?_⟩
    exact Int.toNat_of_nonneg lo

theorem half_covers {m : Nat} {C L : List Int}
    (h : (L ++ C.map double).Perm (signs m)) :
    (L.map (half m) ++ C.map (modulo (2*m+1))).Perm (nonzero (2*m+1)) := by
  have q := (h.map (half m)).trans (half_all m)
  rw [List.map_append,List.map_map] at q
  have eq : half m ∘ double = modulo (2*m+1) := funext (half_twice m)
  rw [eq] at q
  exact q

end Graham
