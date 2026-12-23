import Predecesor
namespace Graham

def ZeroCase (p t : Nat) : Prop :=
  ∀ C : List Int, Canonical p C → C.length = t → modulo p C.sum = 0 → GrahamFor p C

variable {p t : Nat} {C : List Int}

/-- El residuo que se sustituye puede elegirse para mantener las parejas. -/
theorem picked (odd : p%2 = 1) (c : Canonical p C) (one : modulo p C.sum = 1)
    (x : Int) (inC : x ∈ C) (large : 1 < x) (absent : x-1 ∉ C)
    (zero : Canonical p ((x-1)::C.erase x) → ((x-1)::C.erase x).length = C.length →
      modulo p ((x-1)::C.erase x).sum = 0 → GrahamFor p ((x-1)::C.erase x)) :
    GrahamFor p C := by
  let L := C.erase x
  have perm : C.Perm (x::L) := List.perm_cons_erase inC
  have nod := List.nodup_cons.mp (perm.nodup_iff.mp c.1)
  have miss : x-1 ∉ L := fun e => absent (perm.mem_iff.mpr (List.mem_cons_of_mem _ e))
  have small := c.2 x inC
  have valid : Canonical p ((x-1)::L) := by
    refine ⟨List.nodup_cons.mpr ⟨miss,nod.2⟩,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with same | tail
    · omega
    · exact c.2 y (perm.mem_iff.mpr (List.mem_cons_of_mem _ tail))
  have sum : modulo p ((x-1)::L).sum = 0 := by
    have eq : ((x-1)::L).sum = C.sum-1 := by rw [int_sum_perm perm,List.sum_cons,List.sum_cons]; omega
    rw [eq,←mod_diff,one,normal (x:=1) (by omega)]
    simp [modulo]
  obtain ⟨D,same,simple⟩ := zero valid perm.length_eq.symm sum
  rw [canonical_mod valid] at same
  have inside : x ∈ D := by
    have h := same.mem_iff.mpr (mem_nonzero.mpr small)
    rw [List.mem_append,List.mem_cons] at h
    have := nod.1
    have bad : ¬(x = x-1 ∨ x ∈ L) := by
      intro dis
      rcases dis with a | a
      · omega
      · contradiction
    exact h.resolve_right bad
  have close : modulo p D.sum = 0 := by
    have eq := congrArg (modulo p) (int_sum_perm same)
    rw [List.sum_append,mod_add,sum,Int.add_zero,mod_mod,sum_nonzero odd] at eq
    exact eq
  obtain ⟨u,v,rep⟩ := List.mem_iff_append.mp inside
  subst D
  have turned := rotate close simple
  rw [List.cons_append] at turned
  refine ⟨(x-1)::(v++u),?_,switch_first (x-1) turned⟩
  rw [canonical_mod c]
  exact (perm.append_left _).trans (swap_steps same)

theorem unit_case (pr : IsPrime p) (odd : p%2 = 1) (c : Canonical p C)
    (one : modulo p C.sum = 1) (low : 2 ≤ C.length) (high : C.length+2 < p)
    (zero : ZeroCase p C.length) : GrahamFor p C := by
  obtain ⟨x,inC,large,absent⟩ := missing_pred pr c one low high
  exact picked odd c one x inC large absent (zero _)

theorem reduce_to_zero (pr : IsPrime p) (odd : p%2 = 1) (c : Canonical p C)
    (low : 2 ≤ C.length) (high : C.length+2 < p) (zero : ZeroCase p C.length) :
    GrahamFor p C := by
  by_cases z : modulo p C.sum = 0
  · exact zero C c rfl z
  have hp := pr.1
  have range := mod_range (p:=p) (by omega) C.sum
  let a := (modulo p C.sum).toNat
  have eq : (a:Int) = modulo p C.sum := Int.toNat_of_nonneg range.1
  have cop := pr.coprime (a:=a) (by omega) (by omega)
  obtain ⟨b,hb,lt,e⟩ := inverse pr cop
  rw [scale_comm,eq] at e
  have x : scale p b C.sum = 1 := (scale_eq (mod_mod p C.sum) b).symm.trans e
  rw [scale_sum] at x
  have valid := c.scaled (by omega) (pr.coprime hb lt)
  apply unscale _ pr (pr.coprime hb lt)
  apply unit_case pr odd valid x
  · simpa using low
  · simpa using high
  · simpa using zero

theorem odd_prime (pr : IsPrime p) (h : 2 < p) : p%2 = 1 := by
  by_cases e : p%2 = 0
  · have := pr.2 2 (Nat.dvd_of_mod_eq_zero e)
    omega
  · omega

/-- Para cualquier número de omisiones t ≥ 2 se tiene una cota explícita.
El exponente usa t-1 al reservar para el final la coordenada de cierre. -/
theorem arbitrary_omissions (pr : IsPrime p) (c : Canonical p C)
    (bound : BoxBound p C.length) : GrahamFor p C := by
  have low := bound.1
  have size := bound.2.1
  have odd := odd_prime pr (by omega)
  apply reduce_to_zero pr odd c low (by omega)
  intro v vc len sum
  exact box_zero pr odd vc sum (by rw [len]; exact bound)

#print axioms reduce_to_zero
#print axioms arbitrary_omissions
end Graham
