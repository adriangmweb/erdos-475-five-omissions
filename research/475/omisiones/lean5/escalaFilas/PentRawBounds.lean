import PentRawAlgebra

namespace Graham.Pent.Raw

variable {p m q : Nat} {y L W I J K X : V5} {ε x s g h b t : Int}

theorem memPair (ax : X ∈ pair) (r : W ∈ pairRows q X) : W ∈ rawRows q :=
  List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
    (List.mem_flatMap.mpr ⟨X,ax,r⟩))))

theorem memSub (axs : (I,J,K) ∈ triples) (sg : ε = 1 ∨ ε = -1)
    (r : W ∈ subRows q I J K ε) : W ∈ rawRows q :=
  List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨(I,J,K),axs,
    List.mem_flatMap.mpr ⟨ε,by simp; omega,r⟩⟩))

theorem memX (axs : (I,J,K) ∈ triples) (sg : ε = 1 ∨ ε = -1)
    (ax : X ∈ pair) (r : W ∈ xRows q I J K ε X) : W ∈ rawRows q :=
  memSub axs sg (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨X,ax,r⟩)))

theorem Avoid.shift (av : Avoid p q y) (r : row q L b t ∈ rawRows q)
    (k : Int) (e : b*L.dot y = t+k*(p:Int)) : False :=
  av L b t r (by rw [e,modShift])

theorem Avoid.exact (av : Avoid p q y) (r : row q L b t ∈ rawRows q)
    (e : b*L.dot y = t) : False :=
  av L b t r (by rw [e])

theorem no_border (av : Avoid (2*m+1) q y) (x : Int) (mem : x ∈ y.toList)
    (border : x.natAbs=m) : False := by
  obtain ⟨L,h,e⟩ := axis_val _ mem
  have axis (t : Int) (tval : t = -1 ∨ t = 1) : row q L 2 t ∈ rawRows q := by
    refine List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
      (List.mem_flatMap.mpr ⟨L,h,?_⟩))))
    rcases tval with rfl|rfl <;> simp
  by_cases pos : 0 ≤ x
  · exact av.shift (axis (-1) (.inl rfl)) 1 (by omega)
  · exact av.shift (axis 1 (.inr rfl)) (-1) (by omega)

theorem no_small_pair (av : Avoid p 3 y) (mem : (-1:Int) ∈ [y.a,y.b]) : False := by
  obtain ⟨X,ax,val⟩ := pair_val _ mem
  have r : row 3 X 1 (-1) ∈ pairRows 3 X := by simp [pairRows]
  exact av.exact (memPair ax r) (by omega)

structure Bounds (m q : Nat) (x s g h : Int) : Prop where
  lowerG : gMin q ≤ g
  lowerH : hMin q ≤ h
  lowerT : tMin q ≤ s-g
  apartH : h-g < lo q ∨ hi q < h-g
  apartS : s-2*g < low q ∨ high q < s-2*g
  notQ : x ≠ (q:Int)
  leftGap : x ≠ g-q
  gap : x ≠ g
  split : q ≠ 1 → (s < x ∨ x+(q:Int) < s)
  first : q = 1 → (x ≠ g+1 ∧ x ≠ g+2 ∧ x ≠ s+g+1)
  second : q = 2 → (x ≠ (m:Int)-4 ∧ x ≠ s+2 ∧ x ≠ s-4)
  third : q = 3 → x ≠ 2

def GapKs (q : Nat) := if q=1 then [(-1:Int),0,1,2] else [-(q:Int),0]
def MiddleKs (q : Nat) := segment (-(q:Int)) 0 ++ (if q=2 then [(-4:Int),2] else [])

theorem bounds_of_avoid (av : Avoid (2*m+1) q y)
    (sg : ε = 1 ∨ ε = -1) (axs : (I,J,K) ∈ triples) (ax : X ∈ pair)
    (ie : I.dot y = (q:Int)+ε*g) (je : J.dot y = ε*s)
    (ke : K.dot y = -ε*(s+g)) (xe : X.dot y = x)
    (g0 : 1-(q:Int) ≤ g) (h0 : -1 ≤ h) (t0 : 1-(q:Int) ≤ s-g)
    (he : h = (m:Int)-1-(s+g)) : Bounds m q x s g h := by
  have sub {W : V5} (r : W ∈ subRows q I J K ε) : W ∈ rawRows q := memSub axs sg r
  have xr {W : V5} (r : W ∈ xRows q I J K ε X) : W ∈ rawRows q := memX axs sg ax r
  have notG (u : Int) (mem : u ∈ GapKs q) : x ≠ g+u := by
    intro eq
    have r : row q (add X I (-ε)) 1 (u-ε*q) ∈ xRows q I J K ε X :=
      List.mem_append.mpr (.inl (List.mem_map.mpr ⟨u,mem,rfl⟩))
    apply av.exact (xr r)
    rw [dot_add,xe,ie]
    rcases sg with rfl|rfl <;> simp only [Int.one_mul,Int.neg_mul,Int.neg_neg] <;> omega
  have notS (ne : q ≠ 1) (u : Int) (mem : u ∈ MiddleKs q) : x ≠ s+u := by
    intro eq
    have r : row q (add X J (-ε)) 1 u ∈ xRows q I J K ε X := by
      unfold xRows
      rw [ite_eq_right ne,ite_eq_right ne]
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨u,mem,rfl⟩))
    apply av.exact (xr r)
    rw [dot_add,xe,je]
    rcases sg with rfl|rfl <;> simp only [Int.one_mul,Int.neg_mul,Int.neg_neg] <;> omega
  constructor
  · apply Int.le_of_not_gt
    intro ng
    have r : row q I 1 (q+ε*g) ∈ subRows q I J K ε := by
      simp only [subRows,List.mem_append]
      exact .inl (.inl (.inl (.inl (.inl (List.mem_map.mpr
        ⟨g,segment_mem g0 (by omega),rfl⟩)))))
    exact av.exact (sub r) (by rw [Int.one_mul,ie])
  · apply Int.le_of_not_gt
    intro nh
    have r : row q K 2 (ε*(3+2*h)) ∈ subRows q I J K ε := by
      simp only [subRows,List.mem_append]
      exact .inl (.inl (.inl (.inl (.inr (List.mem_map.mpr
        ⟨h,segment_mem h0 (by omega),rfl⟩)))))
    apply av.shift (sub r) (-ε)
    rw [ke,he]
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one]
    grind only
  · apply Int.le_of_not_gt
    intro nt
    have r : row q (add J I (-1)) 1 (-(q:Int)+ε*(s-g)) ∈ subRows q I J K ε := by
      simp only [subRows,List.mem_append]
      exact .inl (.inl (.inl (.inr (List.mem_map.mpr
        ⟨s-g,segment_mem t0 (by omega),rfl⟩))))
    apply av.exact (sub r)
    rw [dot_add,je,ie]
    grind only
  · apply Classical.byContradiction
    intro miss
    have r : row q (add I K (-1)) 2 (2*(q:Int)-ε*(3+2*(h-g))) ∈ subRows q I J K ε := by
      simp only [subRows,List.mem_append]
      exact .inl (.inl (.inr (List.mem_map.mpr
        ⟨h-g,segment_mem (by omega) (by omega),rfl⟩)))
    apply av.shift (sub r) ε
    rw [dot_add,ie,ke,he]
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one]
    grind only
  · apply Classical.byContradiction
    intro miss
    have r : row q (add J I (-2)) 1 (-2*(q:Int)+ε*(s-2*g)) ∈ subRows q I J K ε := by
      simp only [subRows,List.mem_append]
      exact .inl (.inr (List.mem_map.mpr ⟨s-2*g,segment_mem (by omega) (by omega),rfl⟩))
    apply av.exact (sub r)
    rw [dot_add,je,ie]
    grind only
  · intro eq
    exact av.exact (memPair ax (show row q X 1 q ∈ pairRows q X from List.mem_cons_self)) (by omega)
  · have := notG (-(q:Int)) (by unfold GapKs; split <;> simp <;> omega)
    omega
  · have := notG 0 (by unfold GapKs; split <;> simp)
    omega
  · intro neq
    apply Classical.byContradiction
    intro miss
    have mem : x-s ∈ MiddleKs q := List.mem_append.mpr (.inl (segment_mem (by omega) (by omega)))
    exact notS neq _ mem (by omega)
  · intro eq
    subst q
    refine ⟨notG 1 (by simp [GapKs]), notG 2 (by simp [GapKs]),?_⟩
    intro e
    have r : row 1 (add X K ε) 1 1 ∈ xRows 1 I J K ε X := by simp [xRows]
    apply av.exact (xr r)
    rw [dot_add,xe,ke]
    rcases sg with rfl|rfl <;> simp only [Int.neg_mul,Int.one_mul,Int.neg_neg] <;> omega
  · intro eq
    subst q
    have a := notS (by decide) 2 (by simp [MiddleKs])
    have b := notS (by decide) (-4) (by simp [MiddleKs])
    refine ⟨?_,a,by omega⟩
    intro eq
    have r : row 2 X 2 (-9) ∈ pairRows 2 X := by simp [pairRows]
    exact av.shift (memPair ax r) 1 (by omega)
  · intro eq
    subst q
    intro eq
    have r : row 3 X 1 2 ∈ pairRows 3 X := by simp [pairRows]
    exact av.exact (memPair ax r) (by omega)

end Graham.Pent.Raw
