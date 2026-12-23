import Representantes
namespace Graham

def cell (p L a : Nat) (x : Int) := (scale p a x).toNat / L
def box (p L B a : Nat) : List Int → Nat
  | [] => 0
  | x::xs => cell p L a x + B * box p L B a xs

variable {p a b L B k : Nat} {C : List Int}

theorem cell_small (pos : 0 < p) (len : 0 < L) (cover : p ≤ B*L) (a : Nat) (x : Int) :
    cell p L a x < B := by
  have g : scale p a x < (p:Int) := (mod_range pos _).2
  exact (Nat.div_lt_iff_lt_mul len).mpr (by omega)

theorem box_small (pos : 0 < p) (len : 0 < L) (cover : p ≤ B*L) (a : Nat) (v : List Int) :
    box p L B a v < B^v.length := by
  induction v with
  | nil => simp [box]
  | cons x l ih =>
    have h := cell_small pos len cover a x
    have le := Nat.mul_le_mul_left B ih
    rw [Nat.mul_succ] at le
    rw [box,List.length_cons,Nat.pow_succ,Nat.mul_comm _ B]
    omega

theorem box_close (pos : 0 < p) (len : 0 < L) (cover : p ≤ B*L)
    (matchBox : box p L B a C = box p L B b C) :
    ∀ x ∈ C, (scale p b x - scale p a x).natAbs < L := by
  induction C with
  | nil => simp
  | cons c tail ih =>
    have h := cell_small pos len cover a c
    have g := cell_small pos len cover b c
    rw [box,box] at matchBox
    have eq := congrArg (· % B) matchBox
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt g] at eq
    have next : box p L B a tail = box p L B b tail := by
      have u : B * box p L B a tail = B * box p L B b tail := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) u
    intro x hx
    rcases List.mem_cons.mp hx with same | member
    · subst x
      have pa := Nat.mod_add_div (scale p a c).toNat L
      have pb := Nat.mod_add_div (scale p b c).toNat L
      have ga := Nat.mod_lt (scale p a c).toNat len
      have gb := Nat.mod_lt (scale p b c).toNat len
      have la : 0 ≤ scale p a c := (mod_range pos _).1
      have lb : 0 ≤ scale p b c := (mod_range pos _).1
      unfold cell at eq
      rw [eq] at pa
      omega
    · exact ih next x member

theorem pigeon (f : Nat → Nat) (bounded : ∀ a, a < p → f a < k) (lt : k < p) :
    ∃ a b, a < b ∧ b < p ∧ f a = f b := by
  apply Classical.byContradiction
  intro absent
  have distinct : ((List.range p).map f).Nodup := by
    apply map_injective List.nodup_range
    intro x hx y hy e
    have sx := List.mem_range.mp hx
    have sy := List.mem_range.mp hy
    have a : ¬ x < y := fun h => absent ⟨x,y,h,sy,e⟩
    have b : ¬ y < x := fun h => absent ⟨y,x,h,sx,e.symm⟩
    omega
  have subset : (List.range p).map f ⊆ List.range k := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (bounded z (List.mem_range.mp hz))
  have h := distinct.length_le_of_subset subset
  simp at h
  omega

theorem near (pos : 0 < p) (len : 0 < L) (cover : p ≤ B*L)
    (lt : B^C.length < p) :
    ∃ a b, a < b ∧ b < p ∧ ∀ x ∈ C, (scale p b x - scale p a x).natAbs < L := by
  obtain ⟨u,v,l,h,e⟩ := pigeon (p:=p) (fun j => box p L B j C)
    (fun j _ => box_small pos len cover j C) lt
  exact ⟨u,v,l,h,box_close pos len cover e⟩

theorem mesh (hk : 0 < k) (big : 48*k+7 ≤ p) :
    ∃ L, 0 < L ∧ p ≤ (8*k+1)*L ∧ 8*(k*(L-1))+7 ≤ p := by
  let d := (p-7)/(8*k)
  have lower : 6 ≤ d := by
    have h : 0 < 8*k := by omega
    apply Nat.le_div_iff_mul_le h |>.mpr
    omega
  have a : 8*k*d ≤ p-7 := Nat.mul_div_le _ _
  have b : p-7 < 8*k*(d+1) := Nat.lt_mul_div_succ _ (by omega)
  refine ⟨d+1,by omega,?_,?_⟩
  · rw [Nat.add_mul (8*k) 1,Nat.one_mul]
    omega
  · rw [Nat.add_sub_cancel,←Nat.mul_assoc]
    omega

#print axioms near
end Graham
