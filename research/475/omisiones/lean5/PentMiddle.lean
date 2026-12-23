import PentLeast
import PentWords
import CuatroLibres
import Omisiones
import Erdos

namespace Graham.Pent.Meter
open Mirror
variable {p : Nat} {C : List Int}

theorem distinct_five {L : List Int} (five : L.length = 5) : ∃ z : V5, L = z.toList := by
  cases L with | nil => simp at five | cons a L =>
  cases L with | nil => simp at five | cons b L =>
  cases L with | nil => simp at five | cons c L =>
  cases L with | nil => simp at five | cons d L =>
  cases L with | nil => simp at five | cons e L =>
  have : L = [] := List.length_eq_zero_iff.mp (by simpa using five)
  exact ⟨⟨a,b,c,d,e⟩,by rw [this];rfl⟩

theorem bad_strong {z : V5} (pr : IsPrime p) (h : Canonical p z.toList)
    (bad : ¬ GrahamFor p z.toList) : z.strong p := by
  intro a ha b hb e
  have x := h.2 a ha
  have y := h.2 b hb
  have opp : (p:Int)-a=b := by
    have eq : a+b = (p:Int) := close_eq (p:=p) (by omega) (by omega)
      (by rw [e];simp [modulo])
    omega
  apply bad
  apply four_loose pr h
  have nd : (loose p z.toList).Nodup := List.Pairwise.filter _ h.1
  have le : loose p z.toList ⊆ z.toList.erase a := by
    intro w hw
    obtain ⟨m,n⟩ := (loose_mem _ _ _).mp hw
    apply h.1.mem_erase_iff.mpr
    refine ⟨fun eq => ?_,m⟩
    exact n (by rw [eq,opp]; exact hb)
  have := nd.length_le_of_subset le
  rwa [List.length_erase_of_mem ha,show z.toList.length = 5 from rfl] at this

/-- This proposition contains only explicit integer computations. -/
def Exhausted : Prop := batch finalCases family types 3694084 0 176 = true

variable [Fact p.Prime]

theorem middle_zero (done : Exhausted) (lo : 509 < p) (hi : p < 22490)
    (s : Fin5.Solves p) : ZeroCase p 5 := by
  intro L can len zero
  obtain ⟨z,rfl⟩ := distinct_five len
  by_contra fail
  have h : Hard p z := ⟨can,zero,bad_strong (elementaryPrime p) can fail,fail⟩
  have c : Checked p finalCases := ⟨lo,mem_pool (elementaryPrime p) lo hi,s,finalCases_ok⟩
  exact no_counterexample (catalogue lo) c (n:=3694084) done h

theorem middle (done : Exhausted) (lo : 509 < p) (hi : p < 22490)
    (s : Fin5.Solves p) (can : Canonical p C) (five : C.length = 5) : GrahamFor p C := by
  have pr := elementaryPrime p
  apply reduce_to_zero pr (odd_prime pr (by omega)) can (by omega) (by omega)
  rw [five]
  exact middle_zero done lo hi s

#print axioms middle_zero
#print axioms middle
end Graham.Pent.Meter
