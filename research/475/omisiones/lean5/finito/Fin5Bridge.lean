import Fin5Align
import Traslado

/-! Relate the checked words to the residue-list formulation used by the
counting proof and to the existing GrahamFor interface. -/
namespace Graham.Fin5.Wide
open Graham.Bridge

variable {p : Nat} [NeZero p] {x y : List (ZMod p)} {C : List Int}

def residues (p : Nat) (L : List Int) : List (ZMod p) := L.map (fun z : Int => (z:ZMod p))

structure Good (x : List (ZMod p)) : Prop where
  len : x.length=5
  zero : x.sum=0
  answer : GrahamFor p (x.map rep)

theorem residue_reps (p : Nat) [NeZero p] (C : List Int) :
    (residues p C).map rep = C.map (modulo p) := by
  simp only [residues,List.map_map,Function.comp_def,rep_cast]

theorem good_residues (g : GrahamFor p C) (l : C.length=5) (z : (residues p C).sum = 0) :
    Good (residues p C) := by
  refine ⟨by simpa [residues],z,?_⟩
  rw [residue_reps]
  obtain ⟨D,d,u⟩ := g
  refine ⟨D,?_,u⟩
  simpa only [List.map_map,Function.comp_def,modulo,Int.emod_emod] using! d

omit [NeZero p] in
theorem Good.nodup (g : Good x) : x.Nodup := by
  obtain ⟨D,d,_⟩ := g.answer
  exact List.Nodup.of_map rep (List.Nodup.of_map (modulo p)
    ((d.nodup_iff.mpr (nonzero_simple p)).of_append_right))

omit [NeZero p] in
theorem Good.nz (g : Good x) : 0 ∉ x := by
  obtain ⟨D,d,_⟩ := g.answer
  intro zero
  have E := mem_nonzero.mp (d.mem_iff.mp
    (List.mem_append.mpr (Or.inr (List.mem_map.mpr
      ⟨rep 0,List.mem_map.mpr ⟨0,zero,rfl⟩,rfl⟩))))
  simp [rep,modulo] at E

theorem Good.finite (g : Good x) : x.toFinset ∈ nonzeroSets p 5 := by
  rw [nonzero_mem,List.toFinset_card_of_nodup g.nodup,List.sum_toFinset id g.nodup]
  simpa [g.len,g.zero] using g.nz

omit [NeZero p] in
theorem Good.perm (g : Good x) (h : Good y) (e : x.toFinset=y.toFinset) : x.Perm y := by
  apply (List.perm_ext_iff_of_nodup g.nodup h.nodup).mpr
  intro a
  rw [←List.mem_toFinset,←List.mem_toFinset (l:=y),e]

theorem Good.scaled (g : Good x) (a : ZMod p) (pr : IsPrime p) (nz : a ≠ 0) :
    Good (x.map (a*·)) := by
  have E : (x.map (a*·)).map rep = (x.map rep).map (scale p a.val) := by
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply,scale,←rep_cast,Int.cast_mul,Int.cast_natCast,
      ZMod.natCast_zmod_val,cast_rep]
  have sum (y : List (ZMod p)) : (y.map (a*·)).sum = a*y.sum := by
    induction y with
    | nil => simp
    | cons b l ih => simp [ih,mul_add]
  refine ⟨by simp [g.len],by rw [sum,g.zero,mul_zero],?_⟩
  rw [E]
  exact g.answer.scaled (NeZero.pos p)
    (pr.coprime (Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero a).mp nz)) (ZMod.val_lt a))

omit [NeZero p] in
theorem Five.residues_eq (v : Five) : residues p v.ints = v.vec p := by
  simp only [residues,Five.ints,Five.list,Five.vec,List.map_cons,List.map_nil,
    Int.ofNat_eq_natCast,Int.cast_natCast]

theorem raw_zero (c : Code) (h : c.basic p) : ((c.raw p).vec p).sum=0 := by
  unfold Code.basic at h
  simp only [Code.raw,Five.vec,List.sum_cons,List.sum_nil,cast_mod]
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega),
    Nat.cast_sub (by omega),Nat.cast_mul,ZMod.natCast_self]
  grind

theorem raw_good (c : Code) (h : c.basic p) (g : GrahamFor p (c.raw p).ints) :
    Good ((c.raw p).vec p) := by
  rw [←Five.residues_eq]
  exact good_residues g rfl (by rw [Five.residues_eq];exact raw_zero c h)

omit [NeZero p] in
theorem pattern_zero (q x s g : Nat) (neg : Bool) :
    (residues p (pattern q x s g neg)).sum=0 := by
  cases neg <;> simp [residues,pattern] <;> grind

theorem scaled_eq (c : Code) :
    (c.scaled p).vec p =
      (residues p (pattern c.q c.x c.s c.g c.neg)).map ((c.t:ZMod p)*·) := by
  have x := Nat.mod_lt (c.t*c.x) (NeZero.pos p)
  have q := Nat.mod_lt (c.t*c.q) (NeZero.pos p)
  have s := Nat.mod_lt (c.t*c.s) (NeZero.pos p)
  have g := Nat.mod_lt (c.t*c.g) (NeZero.pos p)
  have b : ((2*p-(c.t*c.x)%p-(c.t*c.q)%p:Nat) : ZMod p) =
      -(c.t:ZMod p)*c.x-c.t*c.q := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_mul,ZMod.natCast_self,
      cast_mod,cast_mod,Nat.cast_mul,Nat.cast_mul]
    grind
  have d : ((2*p-(c.t*c.s)%p-(c.t*c.g)%p:Nat) : ZMod p) =
      -(c.t:ZMod p)*c.s-c.t*c.g := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_mul,ZMod.natCast_self,
      cast_mod,cast_mod,Nat.cast_mul,Nat.cast_mul]
    grind
  have e : ((p-(c.t*c.s)%p:Nat):ZMod p) = -(c.t:ZMod p)*c.s := by
    rw [Nat.cast_sub (by omega),ZMod.natCast_self,cast_mod,Nat.cast_mul]
    grind
  cases z : c.neg <;>
    simp only [Five.vec,Code.scaled,z,pattern,residues,List.map_cons,List.map_nil,
      Bool.false_eq_true,↓reduceIte,cast_mod,cast_diff,b,d,e,Nat.cast_mul,Nat.cast_add,
      Int.cast_neg,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_one,Int.cast_natCast] <;>
    congr 1 <;> grind

theorem Admissible.good {v : Five} (A : Admissible p v) (pr : IsPrime p) (solve : Solves p) :
    Good (v.vec p) := by
  obtain ⟨c,h,rfl,raw,gate⟩ := A
  by_cases z : c.q=0
  · have E := raw z
    rw [Code.point,ite_eq_left z] at E ⊢
    exact raw_good c h E
  · rw [Code.point,ite_eq_right z,scaled_eq]
    have G := good_residues (solve _ _ _ _ _ (gate z)) rfl (pattern_zero _ _ _ _ _)
    have lt : c.t < p := h.2.2.2.2.2.2.2
    exact G.scaled _ pr (fun e => h.2.2.2.1
      (cast_eq lt (NeZero.pos p) (by rwa [Nat.cast_zero])))

#print axioms Admissible.good
end Graham.Fin5.Wide
