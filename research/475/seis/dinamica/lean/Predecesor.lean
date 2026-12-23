import Girar
namespace Graham

def initial (t : Nat) := (List.range' 1 t).map Int.ofNat

theorem mem_initial {x : Int} {t : Nat} : x ∈ initial t ↔ 0 < x ∧ x ≤ (t:Int) := by
  constructor
  · intro h
    obtain ⟨i,hi,e⟩ := List.mem_map.mp h
    change (i:Int) = x at e
    have := List.mem_range'_1.mp hi
    omega
  · intro h
    exact List.mem_map.mpr ⟨x.toNat,List.mem_range'_1.mpr (by omega),Int.toNat_of_nonneg (by omega)⟩

theorem initial_simple (t : Nat) : (initial t).Nodup :=
  map_injective (List.nodup_range' _) (fun _ _ _ _ h => Int.ofNat_inj.mp h)

theorem initial_sum (t : Nat) : 2*(initial t).sum = (t:Int)*((t:Int)+1) := by
  induction t with
  | zero => rfl
  | succ k ih =>
    have eq : initial (k+1) = initial k ++ [((k:Int)+1)] := by
      unfold initial
      rw [List.range'_concat,List.map_append,List.map_cons,List.map_nil]
      have h : Int.ofNat (1+1*k) = (k:Int)+1 := by change ((1+1*k:Nat):Int) = _; omega
      rw [h]
    rw [eq,List.sum_append,List.sum_singleton,Int.natCast_add,Int.natCast_one,
      Int.add_mul,Int.one_mul,Int.mul_add (k:Int) ((k:Int)+1),Int.mul_one]
    omega

theorem sum_nonzero {p : Nat} (odd : p%2 = 1) : modulo p (nonzero p).sum = 0 := by
  have ep : (p:Int) = 2*((p/2:Nat):Int)+1 := by omega
  have h := initial_sum (p-1)
  have he : (((p-1:Nat):Int)+1)=(p:Int) := by omega
  rw [he,show ((p-1:Nat):Int)=2*((p/2:Nat):Int) by omega,Int.mul_assoc] at h
  have eq : (nonzero p).sum = ((p/2:Nat):Int)*p := by
    change (initial (p-1)).sum = _
    omega
  rw [eq]
  exact Int.emod_eq_zero_of_dvd ⟨_,Int.mul_comm _ _⟩

variable {p t : Nat} {C : List Int}

theorem predecessors (c : Canonical p C)
    (down : ∀ x ∈ C, 1 < x → x-1 ∈ C) : C.Perm (initial C.length) := by
  have segment : ∀ k : Nat, (k:Int) ∈ C → initial k ⊆ C := by
    intro k
    induction k with
    | zero =>
      intro _ x hx
      have := mem_initial.mp hx
      omega
    | succ k ih =>
      intro h x hx
      have := mem_initial.mp hx
      by_cases last : x = ((k+1:Nat):Int)
      · rw [last]
        exact h
      · have d := down _ h (by omega)
        rw [show ((k+1:Nat):Int)-1 = (k:Int) by omega] at d
        exact ih d (mem_initial.mpr (by omega))
  apply perm_by_size c.1 (by simp [initial])
  intro x hx
  have pos := c.2 x hx
  have hit : (x.toNat:Int) ∈ C := by rw [Int.toNat_of_nonneg (by omega)]; exact hx
  have count := (initial_simple x.toNat).length_le_of_subset (segment _ hit)
  simp [initial] at count
  exact mem_initial.mpr (by omega)

theorem initial_excluded (pr : IsPrime p) (low : 2 ≤ t) (high : t+2 < p)
    (eq : modulo p (initial t).sum = 1) : False := by
  have h : (p:Int) ∣ (initial t).sum-1 := by
    have e : modulo p (initial t).sum = modulo p 1 := by
      rw [eq,normal (x:=1) (by omega)]
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e)
  have doubled : (p:Int) ∣ 2*((initial t).sum-1) := Int.dvd_mul_of_dvd_right h
  have product : 2*((initial t).sum-1) = (((t-1)*(t+2):Nat):Int) := by
    have sum := initial_sum t
    rw [Int.mul_add] at sum
    rw [Int.natCast_mul,show ((t-1:Nat):Int) = (t:Int)-1 by omega,
      show ((t+2:Nat):Int)=(t:Int)+2 by omega,Int.sub_mul,Int.mul_add,Int.one_mul]
    omega
  rw [product,Int.natCast_dvd_natCast] at doubled
  have cop := pr.coprime (a:=t-1) (by omega) (by omega)
  have := Nat.le_of_dvd (by omega : 0 < t+2) (cop.dvd_of_dvd_mul_left doubled)
  omega

theorem missing_pred (pr : IsPrime p) (c : Canonical p C)
    (one : modulo p C.sum = 1) (low : 2 ≤ C.length) (high : C.length+2 < p) :
    ∃ x ∈ C, 1 < x ∧ x-1 ∉ C := by
  apply Classical.byContradiction
  intro absent
  have down : ∀ x ∈ C, 1 < x → x-1 ∈ C := by
    intro x h g
    apply Classical.byContradiction
    exact fun u => absent ⟨x,h,g,u⟩
  rw [int_sum_perm (predecessors c down)] at one
  exact initial_excluded pr low high one

end Graham
