import Bola
namespace Graham

def digit (p i : Nat) (c x : Int) := (modulo p (x+(i:Int)*c)).toNat

def code (p i : Nat) : List Int → List Int → Nat
  | c::cs, x::xs => digit p i c x + p * code p i cs xs
  | _, _ => 0

variable {p i j A B k : Nat} {C U V : List Int}

theorem digit_bound (pos : 0 < p) (i : Nat) (c x : Int) :
    digit p i c x < p := by
  have := mod_range pos (x+(i:Int)*c)
  unfold digit
  omega

theorem code_bound (pos : 0 < p) (i : Nat) (C U : List Int) : code p i C U < p^C.length := by
  induction C generalizing U with
  | nil => cases U <;> simp [code]
  | cons c t ih =>
    cases U with
    | nil =>
      change 0 < _
      exact Nat.pow_pos pos
    | cons x l =>
      have h := digit_bound pos i c x
      have g := Nat.mul_le_mul_left p (ih l)
      rw [Nat.mul_succ] at g
      rw [code,List.length_cons,Nat.pow_succ,Nat.mul_comm _ p]
      omega

theorem code_parts {x y c : Int} (pos : 0 < p)
    (eq : code p i (c::C) (x::U) = code p j (c::C) (y::V)) :
    modulo p (x+(i:Int)*c) = modulo p (y+(j:Int)*c) ∧ code p i C U = code p j C V := by
  rw [code,code] at eq
  have top := congrArg (· % p) eq
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (digit_bound pos i c x),
    Nat.mod_eq_of_lt (digit_bound pos j c y)] at top
  constructor
  · have := mod_range pos (x+(i:Int)*c)
    have := mod_range pos (y+(j:Int)*c)
    unfold digit at top
    omega
  · exact Nat.eq_of_mul_eq_mul_left pos (by omega)

theorem code_diff (pos : 0 < p) (le : i ≤ j)
    (ulen : U.length = C.length) (vlen : V.length = C.length)
    (eq : code p i C U = code p j C V) :
    (diffVec U V).map (modulo p) = C.map (scale p (j-i)) := by
  induction C generalizing U V with
  | nil =>
    simp at ulen vlen
    subst U V
    rfl
  | cons c t ih =>
    cases U with
    | nil => contradiction
    | cons x xs =>
      cases V with
      | nil => contradiction
      | cons y ys =>
        obtain ⟨head,tail⟩ := code_parts pos eq
        simp only [List.length_cons,Nat.succ.injEq] at ulen vlen
        change modulo p (x-y)::(diffVec xs ys).map (modulo p) = _
        rw [ih ulen vlen tail,List.map_cons]
        congr 1
        apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
        have rel := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp head
        rw [Int.ofNat_sub le,Int.sub_mul]
        rw [show x-y-((j:Int)*c-(i:Int)*c) = (x+(i:Int)*c)-(y+(j:Int)*c) by omega]
        exact rel

theorem small_unique (space : A+B < p)
    (u : ∀ x ∈ U, x.toNat ≤ A ∧ (-x).toNat ≤ B)
    (v : ∀ x ∈ V, x.toNat ≤ A ∧ (-x).toNat ≤ B)
    (len : U.length = V.length) (zero : ∀ x ∈ diffVec U V, modulo p x = 0) : U = V := by
  induction U generalizing V with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons x t ih =>
    cases V with
    | nil => contradiction
    | cons y l =>
      have xh := u x List.mem_cons_self
      have yh := v y List.mem_cons_self
      have eq := zero (x-y) List.mem_cons_self
      have h : modulo p x = modulo p y := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr eq
      have e := close_eq (by omega) (by omega) h
      rw [e]
      have h1 : t.length = l.length := Nat.succ.inj len
      congr 1
      exact ih (fun z hz => u z (List.mem_cons_of_mem _ hz))
        (fun z hz => v z (List.mem_cons_of_mem _ hz)) h1
        (fun z hz => zero z (List.mem_cons_of_mem _ hz))

theorem code_injective (space : A+B < p) (u : Fits C.length A B U) (v : Fits C.length A B V)
    (eq : code p i C U = code p i C V) : U = V := by
  have h := code_diff (by omega) (Nat.le_refl i) u.dim v.dim eq
  apply small_unique space _ _ (u.dim.trans v.dim.symm)
  · intro x hx
    have mem := List.mem_map_of_mem (f:=modulo p) hx
    rw [h] at mem
    obtain ⟨c,_,e⟩ := List.mem_map.mp mem
    rw [←e]
    simp [scale,modulo]
  · intro x hx
    have := local_bounds hx
    have := u.pos
    have := u.neg
    omega
  · intro x hx
    have := local_bounds hx
    have := v.pos
    have := v.neg
    omega

def domainPairs (p k A B : Nat) :=
   (List.range p).flatMap (fun i => (ball k A B).map (fun v => (i,v)))

theorem domainPairs_size (p k A B : Nat) :
    (domainPairs p k A B).length = p * (ball k A B).length := by
  induction p with
  | zero => simp [domainPairs]
  | succ p ih =>
    unfold domainPairs at *
    rw [List.range_succ,List.flatMap_append,List.length_append,ih,Nat.succ_mul]
    simp

theorem domainPairs_simple (p k A B : Nat) : (domainPairs p k A B).Nodup := by
  rw [domainPairs,List.Nodup,List.pairwise_flatMap]
  constructor
  · intro i _
    exact map_injective (ball_simple k A B) (fun _ _ _ _ e => (Prod.mk.inj e).2)
  · apply List.Pairwise.imp _ List.nodup_range
    intro i j ne x hx y hy eq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact ne (Prod.mk.inj eq).1

theorem in_domainPairs {q : Nat × List Int} (m : q ∈ domainPairs p k A B) :
    q.1 < p ∧ Fits k A B q.2 := by
  obtain ⟨i,hi,mm⟩ := List.mem_flatMap.mp m
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mm
  exact ⟨List.mem_range.mp hi,ball_fits hv⟩

/-- Al traducir cada punto por los p múltiplos de C, hay más pares que
vectores posibles. La diferencia de dos puntos testigo queda sobre la recta. -/
theorem collision (C : List Int) (space : A+B < p)
    (big : p^C.length < p * (ball C.length A B).length) :
    ∃ i j U V, i < j ∧ j < p ∧ Fits C.length A B U ∧ Fits C.length A B V ∧
        code p i C U = code p j C V := by
  apply Classical.byContradiction
  intro absent
  let f := fun q : Nat × List Int => code p q.1 C q.2
  have simple : ((domainPairs p C.length A B).map f).Nodup := by
    apply map_injective (domainPairs_simple _ _ _ _)
    intro x hx y hy eq
    obtain ⟨a,u⟩ := in_domainPairs hx
    obtain ⟨b,v⟩ := in_domainPairs hy
    have e : x.1 = y.1 := by
      have ng : ¬ x.1 < y.1 := fun l => absent ⟨_,_,_,_,l,b,u,v,eq⟩
      have nl : ¬ y.1 < x.1 := fun l => absent ⟨_,_,_,_,l,a,v,u,eq.symm⟩
      omega
    unfold f at eq
    rw [e] at eq
    exact Prod.ext e (code_injective space u v eq)
  have subset : (domainPairs p C.length A B).map f ⊆ List.range (p^C.length) := by
    intro i hi
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (code_bound (by omega) _ _ _)
  have limit := simple.length_le_of_subset subset
  rw [List.length_map,List.length_range,domainPairs_size] at limit
  omega

end Graham
