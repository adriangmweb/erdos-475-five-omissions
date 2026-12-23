import Escala
namespace Graham

def sizeAbs (v : List Int) := (v.map Int.natAbs).sum

theorem size_add (x : Int) (l : List Int) :
    sizeAbs (x::l) = x.natAbs + sizeAbs l := by simp [sizeAbs]

theorem size_bounds (l : List Int) :
    l.sum.natAbs ≤ sizeAbs l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    rw [size_add,List.sum_cons]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

theorem int_sum_perm {u v : List Int} (h : u.Perm v) : u.sum = v.sum := by
  induction h with
  | nil => rfl
  | cons e _ ih => simp [ih]
  | swap e f _ => simp only [List.sum_cons]; omega
  | trans _ _ ih ih' => exact ih.trans ih'

theorem split_signs (v : List Int) (nz : ∀ x ∈ v, x ≠ 0) :
    ∃ M N, (gaps M N).Perm v ∧ (∀ c ∈ M, 0 < c) ∧ (∀ c ∈ N, 0 < c) ∧
      v.sum = (M.sum:Int) - N.sum ∧ sizeAbs v = M.sum + N.sum := by
  induction v with
  | nil => exact ⟨[],[],List.Perm.refl _,by simp,by simp,rfl,rfl⟩
  | cons x l ih =>
    obtain ⟨M,N,h,pos,neg,s,t⟩ := ih (fun y hy => nz y (List.mem_cons_of_mem _ hy))
    have z := nz x List.mem_cons_self
    by_cases plus : 0 < x
    · refine ⟨x.toNat::M,N,?_,?_,neg,?_,?_⟩
      · have e : Int.ofNat x.toNat = x := Int.toNat_of_nonneg (by omega)
        rw [gaps,List.map_cons,e,List.cons_append]
        exact h.cons x
      · intro c hc
        rcases List.mem_cons.mp hc with he | he
        · omega
        · exact pos c he
      · rw [List.sum_cons,List.sum_cons]
        omega
      · rw [size_add,List.sum_cons]
        omega
    · refine ⟨M,(-x).toNat::N,?_,pos,?_,?_,?_⟩
      · have e : negStep (-x).toNat = x := by unfold negStep; omega
        rw [gaps,List.map_cons,e]
        exact List.perm_middle.trans (h.cons x)
      · intro c hc
        rcases List.mem_cons.mp hc with he | he
        · omega
        · exact neg c he
      · rw [List.sum_cons,List.sum_cons]
        omega
      · rw [size_add,List.sum_cons]
        omega

theorem from_map {α β : Type} {v : List α} {f : α → β} (simple : (v.map f).Nodup) :
    v.Nodup := by
  have p : List.Pairwise (· ≠ ·) (v.map f) := simple
  exact List.Pairwise.imp (fun {_ _} ne eq => ne (congrArg f eq)) (List.pairwise_map.mp p)

theorem sorted {M : List Nat} (d : M.Nodup) :
    ∃ P : List Nat, P.Perm M ∧ P.Pairwise (· < ·) := by
  let le := fun (x y : Nat) => decide (x ≤ y)
  have p := List.mergeSort_perm M le
  have h := List.pairwise_mergeSort (le:=le) (by simp [le]; omega) (by simp [le]; omega) M
  refine ⟨_,p,?_⟩
  have ne : List.Pairwise (· ≠ ·) (M.mergeSort le) := p.nodup_iff.mpr d
  apply List.Pairwise.imp _ (h.and ne)
  intro x y g
  simp [le] at g
  omega

variable {p a : Nat} {C D Z : List Int}

theorem GrahamFor.reorder (g : GrahamFor p C) (h : (C.map (modulo p)).Perm (D.map (modulo p))) :
    GrahamFor p D := by
  obtain ⟨l,perm,dup⟩ := g
  exact ⟨l,(h.symm.append_left l).trans perm,dup⟩

theorem GrahamFor.congr (g : GrahamFor p C) (h : C.Perm D) : GrahamFor p D :=
  g.reorder (h.map _)

theorem lifted_unsorted {M N : List Nat}
    (nodup : (gaps M N).Nodup) (pos : ∀ c ∈ M, 0 < c) (neg : ∀ c ∈ N, 0 < c)
    (same : M.sum = N.sum) (odd : p%2 = 1) (large : 8*M.sum+7 ≤ p) :
    GrahamFor p (gaps M N) := by
  obtain ⟨u,v,_⟩ := List.nodup_append.mp nodup
  obtain ⟨P,mp,up⟩ := sorted (from_map u)
  obtain ⟨Q,nq,down⟩ := sorted (from_map v)
  have pos' : ∀ c ∈ P, 0 < c := fun c h => pos _ (mp.mem_iff.mp h)
  have neg' : ∀ c ∈ Q, 0 < c := fun c h => neg _ (nq.mem_iff.mp h)
  have e := (sum_perm mp).trans (same.trans (sum_perm nq).symm)
  exact (lifted up down pos' neg' e odd (by rw [sum_perm mp]; exact large)).congr
    ((mp.map _).append (nq.map _))

theorem lifted_Z (dup : Z.Nodup) (nz : ∀ x ∈ Z, x ≠ 0)
    (sum : Z.sum = 0) (odd : p%2 = 1) (large : 4*sizeAbs Z+7 ≤ p) : GrahamFor p Z := by
  obtain ⟨M,N,perm,pos,neg,s,t⟩ := split_signs Z nz
  have eq : M.sum = N.sum := by omega
  exact (lifted_unsorted (perm.nodup_iff.mpr dup) pos neg eq odd (by omega)).congr perm

theorem representatives (c : Canonical p C) (prime : IsPrime p) (cop : p.Coprime a)
    (eq : Z.map (modulo p) = C.map (scale p a))
    (sum : Z.sum = 0) (odd : p%2 = 1) (large : 4*sizeAbs Z+7 ≤ p) : GrahamFor p C := by
  have g : Canonical p (Z.map (modulo p)) := by rw [eq]; exact c.scaled (by omega) cop
  have nz : ∀ x ∈ Z, x ≠ 0 := by
    intro x h z
    subst x
    have := (g.2 _ (List.mem_map_of_mem h)).1
    simp [modulo] at this
  have sol := lifted_Z (from_map g.1) nz sum odd large
  apply unscale (a:=a) _ prime cop
  apply sol.reorder
  rw [←eq,List.map_map,show modulo p ∘ modulo p = modulo p from funext (mod_mod p)]

end Graham
