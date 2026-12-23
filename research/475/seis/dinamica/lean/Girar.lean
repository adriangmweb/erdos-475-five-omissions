import SumaCero
namespace Graham

def translate (b x : Int) := b+x
theorem scan_plus (a b : Int) (xs : List Int) :
    xs.scanl (· + ·) (b+a) = (xs.scanl (· + ·) a).map (translate b) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x t ih =>
    rw [List.scanl_cons,List.scanl_cons,List.map_cons,Int.add_assoc,ih]
    rfl

theorem ps_cons (x : Int) (l : List Int) :
    partials (x::l) = x :: (partials l).map (translate x) := by
  have eq := scan_plus 0 x l
  rw [Int.add_zero] at eq
  have start : l.scanl (· + ·) 0 = 0::partials l := by
    cases l <;> simp [partials,List.scanl_cons]
  rw [start,List.map_cons] at eq
  unfold partials
  rw [List.scanl_cons,List.tail_cons,Int.zero_add,eq]
  simp [translate,partials]

theorem ps_append (u v : List Int) :
    partials (u++v) = partials u ++ (partials v).map (translate u.sum) := by
  induction u with
  | nil =>
    have zero : translate 0 = id := funext (fun z => Int.zero_add z)
    simp [zero,show partials [] = [] from rfl]
  | cons x t ih =>
    have comp : translate x ∘ translate t.sum = translate (x+t.sum) :=
      funext (fun j => (Int.add_assoc _ _ _).symm)
    rw [List.cons_append,ps_cons,ih,List.map_append,List.map_map,comp,ps_cons,
      List.sum_cons,List.cons_append]

variable {p : Nat} {C U V : List Int} {x y : Int}

theorem shift_simple (h : (C.map (modulo p)).Nodup) (b : Int) :
    (C.map (modulo p ∘ translate b)).Nodup := by
  induction C with
  | nil => simp
  | cons x t ih =>
    rw [List.map_cons,List.nodup_cons] at h ⊢
    refine ⟨?_,ih h.2⟩
    intro m
    obtain ⟨y,hy,e⟩ := List.mem_map.mp m
    have d := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e
    change (b+y-(b+x)) % (p:Int) = 0 at d
    rw [show b+y-(b+x)=y-x by omega] at d
    exact h.1 (List.mem_map.mpr ⟨y,hy,Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr d⟩)

theorem rotate (sum : modulo p (U++V).sum = 0)
    (h : ((partials (U++V)).map (modulo p)).Nodup) :
    ((partials (V++U)).map (modulo p)).Nodup := by
  have r := shift_simple h V.sum
  have cancel : (modulo p ∘ translate V.sum) ∘ translate U.sum = modulo p := by
    funext j
    simp only [Function.comp_apply,translate]
    rw [show V.sum+(U.sum+j) = (U++V).sum+j by rw [List.sum_append]; omega]
    unfold modulo at *
    rw [←Int.emod_add_emod,sum,Int.zero_add]
  rw [ps_append,List.map_append,List.map_map,cancel] at r
  rw [ps_append,List.map_append,List.map_map]
  exact List.perm_append_comm.nodup_iff.mp r

theorem switch_first (y : Int)
    (h : ((partials (x::V)).map (modulo p)).Nodup) :
    ((partials (y::V)).map (modulo p)).Nodup := by
  have r := shift_simple h (y-x)
  have cancel : (modulo p ∘ translate (y-x)) ∘ translate x = modulo p ∘ translate y := by
    funext j
    simp only [Function.comp_apply,translate]
    rw [show y-x+(x+j)=y+j by omega]
  have first : (modulo p ∘ translate (y-x)) x = modulo p y := by
    change modulo p (y-x+x) = _
    rw [Int.sub_add_cancel]
  rw [ps_cons,List.map_cons,List.map_map,first,cancel] at r
  rw [ps_cons,List.map_cons,List.map_map]
  exact r

theorem swap_steps {U V L : List Int} {x y : Int}
    (pr : ((U++x::V)++y::L).Perm (nonzero p)) :
    ((y::(V++U))++x::L).Perm (nonzero p) := by
  refine List.Perm.trans ?_ pr
  rw [List.perm_iff_count]
  intro j
  simp only [List.count_append,List.count_cons]
  omega

end Graham
