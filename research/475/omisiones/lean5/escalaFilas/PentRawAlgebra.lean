import PentRawDefs
import PentScaleShape
import Fin5Gate

namespace Graham.Pent.Raw
open Mirror

variable {p m q k : Nat} {z y L : V5} {a b c d t : Int}

def scaled (m k : Nat) (z : V5) : V5 :=
  ⟨f m k z.a, f m k z.b, f m k z.c, f m k z.d, f m k z.e⟩

theorem scaled_list : (scaled m k z).toList = z.toList.map (f m k) := rfl

theorem dot_add (x y z : V5) (k : Int) :
    (add x y k).dot z = x.dot z + k*y.dot z := by
  simp only [add,V5.dot]
  grind only

theorem dot_row (q : Nat) (L z : V5) (b t : Int) :
    (row q L b t).dot z = t*(z.a+z.b)+(q:Int)*(b*L.dot z) := by
  rw [row,dot_add]
  simp only [V5.dot]
  grind only

theorem modPlus (h : modulo p a = modulo p b) (g : modulo p c = modulo p d) :
    modulo p (a+c) = modulo p (b+d) := by
  rw [mod_add,h,g,mod_add p b d]

theorem modTimes (t : Int) (h : modulo p a = modulo p b) :
    modulo p (t*a) = modulo p (t*b) := by
  unfold modulo at *
  rw [Int.mul_emod,Int.mul_emod t b,h]

theorem modMinus (h : modulo p a = modulo p b) (g : modulo p c = modulo p d) :
    modulo p (a-c) = modulo p (b-d) := by
  rw [←mod_diff p a c,h,g,mod_diff p b d]

theorem modShift (p : Nat) (x r : Int) :
    modulo p (x+r*(p:Int)) = modulo p x := by
  simp [modulo]

theorem scaled_dot (L z : V5) (m k : Nat) :
    modulo (2*m+1) (L.dot (scaled m k z)) =
    scale (2*m+1) k (L.dot z) := by
  have one (u x : Int) : modulo (2*m+1) (u*f m k x) =
      modulo (2*m+1) ((k:Int)*(u*x)) := by
    rw [show (k:Int)*(u*x) = u*((k:Int)*x) by grind only]
    exact modTimes u (f_mod m k x)
  simp only [scaled,V5.dot,scale,Int.mul_add]
  exact modPlus (modPlus (modPlus (modPlus (one _ _) (one _ _)) (one _ _))
    (one _ _)) (one _ _)

def Avoid (p q : Nat) (y : V5) : Prop :=
  ∀ (L : V5) (b t : Int), row q L b t ∈ rawRows q →
    modulo p (b*L.dot y) ≠ modulo p t

theorem avoidance (cop : (2*m+1).Coprime k)
    (pairEq : modulo (2*m+1) (f m k z.a + f m k z.b) =
      modulo (2*m+1) (-(q:Int)))
    (miss : ¬∃ r ∈ rawRows q, r.Kills z (2*m+1)) :
    Avoid (2*m+1) q (scaled m k z) := by
  intro L b t mem eq
  apply miss
  refine ⟨row q L b t,mem,?_⟩
  unfold V5.Kills
  have h : modulo (2*m+1) ((row q L b t).dot (scaled m k z)) = modulo (2*m+1) 0 := by
    rw [dot_row]
    refine (modPlus (modTimes t pairEq) (modTimes (q:Int) eq)).trans ?_
    congr 1
    grind only
  rw [scaled_dot] at h
  exact (scale_cancel (y:=0) cop (h.trans (by simp [modulo,scale]))).trans (by simp [modulo])

theorem scaled_distinct (c : Canonical (2*m+1) z.toList)
    (cop : (2*m+1).Coprime k) (good : z.strong (2*m+1)) :
    ((scaled m k z).toList.map Int.natAbs).Nodup := by
  rw [scaled_list]
  apply map_injective (f_valid c cop).simple
  intro x hx y hy same
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
  by_cases e : f m k u = f m k v
  · exact e
  have eq : f m k u + f m k v = 0 := by omega
  have pp := f_pair m k u v
  rw [eq] at pp
  exact (good u hu v hv ((scale_cancel (y:=0) cop (pp.symm.trans (by simp [modulo,scale]))).trans
    (by simp [modulo]))).elim

theorem segment_mem {l h x : Int} (a : l ≤ x) (b : x ≤ h) :
    x ∈ segment l h := by
  apply List.mem_map.mpr
  exact ⟨(x-l).toNat,List.mem_range.mpr (by omega),by omega⟩

theorem axis_val (x : Int) (h : x ∈ y.toList) :
    ∃ L ∈ axes, L.dot y = x := by
  simp only [V5.toList,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ⟨A,by simp [axes],by simp [A,V5.dot]⟩
  · exact ⟨B,by simp [axes],by simp [B,V5.dot]⟩
  · exact ⟨C,by simp [axes],by simp [C,V5.dot]⟩
  · exact ⟨D,by simp [axes],by simp [D,V5.dot]⟩
  · exact ⟨E,by simp [axes],by simp [E,V5.dot]⟩

theorem pair_val (x : Int) (h : x ∈ [y.a,y.b]) :
    ∃ L ∈ pair, L.dot y = x := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact ⟨A,by simp [pair],by simp [A,V5.dot]⟩
  · exact ⟨B,by simp [pair],by simp [B,V5.dot]⟩

theorem triple_val {S R e : Int} (h : [S,R,e].Perm [y.c,y.d,y.e]) :
    ∃ I J K, (I,J,K) ∈ triples ∧ I.dot y = e ∧ J.dot y = S ∧ K.dot y = R := by
  have aux {a b c : Int} (t : [R,e].Perm [b,c]) (eq : S=a) :
      (S=a ∧ R=b ∧ e=c) ∨ (S=a ∧ R=c ∧ e=b) := by
    have mem := t.mem_iff.mp (List.mem_cons_self (a:=R) (l:=[e]))
    have st := int_sum_perm t
    simp only [List.mem_cons,List.not_mem_nil,or_false,List.sum_cons,List.sum_nil] at mem st
    omega
  have mem := h.mem_iff.mp (List.mem_cons_self (a:=S) (l:=[R,e]))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  have cases :
      ((S=y.c ∧ R=y.d ∧ e=y.e) ∨ (S=y.c ∧ R=y.e ∧ e=y.d)) ∨
      ((S=y.d ∧ R=y.c ∧ e=y.e) ∨ (S=y.d ∧ R=y.e ∧ e=y.c)) ∨
      ((S=y.e ∧ R=y.c ∧ e=y.d) ∨ (S=y.e ∧ R=y.d ∧ e=y.c)) := by
    rcases mem with a|a|a
    · left; apply aux _ a
      rw [a] at h
      exact List.Perm.cons_inv h
    · right; left; apply aux _ a
      rw [a] at h
      exact List.Perm.cons_inv (h.trans (List.Perm.swap _ _ _))
    · right; right; apply aux _ a
      rw [a] at h
      exact List.Perm.cons_inv (h.trans (((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _)))
  rcases cases with (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)|(⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)|(⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
  · exact ⟨E,C,D,by simp [triples],by simp [C,D,E,V5.dot]⟩
  · exact ⟨D,C,E,by simp [triples],by simp [C,D,E,V5.dot]⟩
  · exact ⟨E,D,C,by simp [triples],by simp [C,D,E,V5.dot]⟩
  · exact ⟨C,D,E,by simp [triples],by simp [C,D,E,V5.dot]⟩
  · exact ⟨D,E,C,by simp [triples],by simp [C,D,E,V5.dot]⟩
  · exact ⟨C,E,D,by simp [triples],by simp [C,D,E,V5.dot]⟩

end Graham.Pent.Raw
