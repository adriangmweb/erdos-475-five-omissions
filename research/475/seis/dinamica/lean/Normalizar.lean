import Cuarteto
namespace Graham.Mirror

variable {p m k : Nat} {C D : List Int} {x y : Int}

theorem change (g : GrahamFor p C) (pr : D.Perm C) : GrahamFor p D := by
  obtain ⟨E,h,s⟩ := g
  exact ⟨E,((pr.map _).append_left E).trans h,s⟩

theorem Valid.perm (c : Valid m C) (pr : D.Perm C) : Valid m D :=
  ⟨pr.nodup_iff.mpr c.simple,fun x hx => c.inside x (pr.mem_iff.mp hx)⟩

theorem reorder (c : Canonical p C) (pr : D.Perm C) : Canonical p D :=
  ⟨pr.nodup_iff.mpr c.1,fun x hx => c.2 x (pr.mem_iff.mp hx)⟩

theorem normalize (pr : IsPrime p) (nz : modulo p x ≠ 0) :
    ∃ k, p.Coprime k ∧ scale p k x = 1 := by
  have hp := pr.1
  have range := mod_range (p:=p) (by omega) x
  let a := (modulo p x).toNat
  have eq : (a:Int) = modulo p x := Int.toNat_of_nonneg range.1
  have cop := pr.coprime (a:=a) (by omega) (by omega)
  obtain ⟨b,hb,lt,e⟩ := inverse pr cop
  rw [scale_comm,eq] at e
  exact ⟨b,pr.coprime hb lt,(scale_eq (mod_mod p x) b).symm.trans e⟩

def centered (m : Nat) (x : Int) := if x ≤ (m:Int) then x else x - ((2*m+1:Nat):Int)

theorem centered_mod (m : Nat) (x : Int) :
    modulo (2*m+1) (centered m x) = modulo (2*m+1) x := by
  unfold centered modulo
  split
  · rfl
  · rw [Int.sub_emod,Int.emod_self,Int.sub_zero,Int.emod_emod]

theorem centered_valid (c : Canonical (2*m+1) C) : Valid m (C.map (centered m)) := by
  constructor
  · apply map_injective c.1
    intro x hx y hy same
    have := c.2 x hx
    have := c.2 y hy
    unfold centered at same
    split at same <;> split at same <;> omega
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hj
    have := c.2 x hx
    rw [signs_mem]
    unfold centered
    split <;> omega

def f (m k : Nat) (x : Int) := centered m (scale (2*m+1) k x)

theorem f_valid (c : Canonical (2*m+1) C) (cop : (2*m+1).Coprime k) :
    Valid m (C.map (f m k)) := by
  have u := centered_valid (c.scaled (by omega) cop)
  rw [List.map_map] at u
  exact u

theorem f_mod (m k : Nat) (x : Int) : modulo (2*m+1) (f m k x) = scale (2*m+1) k x := by
  rw [f,centered_mod]
  exact mod_mod _ _

theorem f_pair (m k : Nat) (x y : Int) :
    modulo (2*m+1) (f m k x + f m k y) = scale (2*m+1) k (x+y) := by
  rw [mod_add,f_mod,f_mod,scale_add]

theorem f_zero (m k : Nat) (h : modulo (2*m+1) x = 0) : scale (2*m+1) k x = 0 := by
  have e : modulo (2*m+1) x = modulo (2*m+1) 0 := by rw [h]; simp [modulo]
  rw [scale_eq e,scale_zero]

theorem undo (pr : IsPrime (2*m+1)) (cop : (2*m+1).Coprime k)
    (g : GrahamFor (2*m+1) (C.map (f m k))) : GrahamFor (2*m+1) C := by
  apply unscale _ pr cop
  obtain ⟨D,same,d⟩ := g
  have eq : modulo (2*m+1) ∘ f m k = modulo (2*m+1) ∘ scale (2*m+1) k := by
    funext x
    rw [Function.comp_apply,f_mod,Function.comp_apply]
    exact (mod_mod _ _).symm
  rw [List.map_map,eq,←List.map_map] at same
  exact ⟨D,same,d⟩

theorem pair_zero (hx : x ∈ signs m) (hy : y ∈ signs m)
    (zero : modulo (2*m+1) (x+y) = 0) : x = -y := by
  have := signs_range hx
  have := signs_range hy
  have eq : modulo (2*m+1) (x+y) = modulo (2*m+1) 0 := by rw [zero]; simp [modulo]
  have := close_eq (by omega) (by omega) eq
  omega

end Graham.Mirror
