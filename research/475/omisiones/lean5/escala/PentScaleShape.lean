import PentScale

namespace Graham.Pent
open Mirror

variable {m q : Nat} {a b x y z : Int}

/-- The two pair entries come first. The triple is ordered S, R, e to make
S+R the auxiliary step of the three contractions. The signed gap g may
be as low as 1-q at this stage. -/
structure PairShape (m q : Nat) (a b x y z : Int) (u s : Nat) (g ε : Int) : Prop where
  sign : ε = 1 ∨ ε = -1
  pair : [(u:Int),-(u:Int)-q].Perm [a,b]
  triple : [ε*s,-ε*((s:Int)+g),(q:Int)+ε*g].Perm [x,y,z]
  positive : 0 < u
  pair_bound : u+q < m
  middle : 0 < s ∧ s < m
  last : 0 < (s:Int)+g ∧ (s:Int)+g < (m:Int)
  least : 0 < ε*(q:Int)+g ∧ ε*(q:Int)+g < (s:Int)
  gap : 1-(q:Int) ≤ g
  other_gap : 1-(q:Int) ≤ (s:Int)-g

theorem ordered_three (x y z : Int) :
    ∃ l v h, l ≤ v ∧ v ≤ h ∧ [l,v,h].Perm [x,y,z] := by
  have rotate : [z,x,y].Perm [x,y,z] :=
    (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
  by_cases xy : x ≤ y
  · by_cases yz : y ≤ z
    · exact ⟨x,y,z,xy,yz,.refl _⟩
    by_cases xz : x ≤ z
    · exact ⟨x,z,y,xz,by omega,(List.Perm.swap _ _ _).cons _⟩
    exact ⟨z,x,y,by omega,xy,rotate⟩
  by_cases xz : x ≤ z
  · exact ⟨y,x,z,by omega,xz,List.Perm.swap _ _ _⟩
  by_cases yz : y ≤ z
  · exact ⟨y,z,x,yz,by omega,((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _)⟩
  exact ⟨z,y,x,by omega,by omega,((List.Perm.swap _ _ _).cons _).trans rotate⟩

theorem interior_pair (hq : q=1 ∨ q=2 ∨ q=3)
    (ha : a.natAbs < m) (hb : b.natAbs < m) (ab : a ≠ b)
    (eq : modulo (2*m+1) (a+b) = modulo (2*m+1) (-(q:Int))) :
    a+b = -(q:Int) :=
  close_eq (by omega) (by omega) eq

theorem pair_shape (hq : q=1 ∨ q=2 ∨ q=3) (v : Mirror.Valid m [a,b,x,y,z])
    (small : ∀ j ∈ [a,b,x,y,z], j.natAbs < m)
    (mixed : (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b))
    (pair : modulo (2*m+1) (a+b) = modulo (2*m+1) (-(q:Int)))
    (triple : x+y+z = (q:Int)) :
    ∃ u s g ε, PairShape m q a b x y z u s g ε := by
  have ha := small a (by simp)
  have hb := small b (by simp)
  have ab : a ≠ b := fun e => (List.nodup_cons.mp v.simple).1 (by simp [e])
  have sum := interior_pair hq ha hb ab pair
  have pa : ∃ u : Nat, 0 < u ∧ u+q < m ∧ [(u:Int),-(u:Int)-q].Perm [a,b] := by
    rcases mixed with ab|ab
    · refine ⟨a.toNat,by omega,by omega,?_⟩
      rw [show -(a.toNat:Int)-q = b by omega,show (a.toNat:Int) = a by omega]
    · refine ⟨b.toNat,by omega,by omega,?_⟩
      rw [show -(b.toNat:Int)-q = a by omega,show (b.toNat:Int) = b by omega]
      exact List.Perm.swap _ _ _
  obtain ⟨u,positive,bound,perm⟩ := pa
  obtain ⟨l,d,h,ld,dh,t⟩ := ordered_three x y z
  have eq := int_sum_perm t
  simp only [List.sum_cons,List.sum_nil] at eq
  have tv := v.perm ((t.cons b).cons a)
  have dup : [l,d,h].Nodup := (List.nodup_cons.mp (List.nodup_cons.mp tv.simple).2).2
  have ld' : l ≠ d := fun e => (List.nodup_cons.mp dup).1 (by simp [e])
  have dh' : d ≠ h := fun e => (List.nodup_cons.mp (List.nodup_cons.mp dup).2).1 (by simp [e])
  have z0 := (signs_range (tv.inside d (by simp))).2.2
  have lv := small l (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (t.mem_iff.mp (by simp))))
  have hv := small h (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (t.mem_iff.mp (by simp))))
  have qbound : 1 ≤ q ∧ q ≤ 3 := by omega
  clear mixed hq pair sum ha hb ab
  have total : l+d+h = (q:Int) := by omega
  have limits : -(m:Int) < l ∧ h < (m:Int) := by omega
  clear eq lv hv triple
  have extrema : l < 0 ∧ 0 < h := by
    have := (signs_range (tv.inside l (by simp))).2.2
    have := (signs_range (tv.inside h (by simp))).2.2
    omega
  clear qbound
  by_cases sign : 0 < d
  · refine ⟨u,h.toNat,d-q,1,Or.inl rfl,perm,?_,positive,bound,by omega,by omega,?_,by omega,by omega⟩
    · simp only [Int.one_mul,Int.neg_mul]
      rw [show (h.toNat:Int) = h by omega, show -(h+(d-q)) = l by omega,
          show (q:Int)+(d-q) = d by omega]
      exact ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)).trans t
    · simp only [Int.one_mul]
      omega
  · refine ⟨u,(-l).toNat,(q:Int)-d,-1,Or.inr rfl,perm,?_,positive,bound,by omega,by omega,?_,by omega,by omega⟩
    · simp only [Int.neg_neg,Int.one_mul,Int.neg_mul]
      rw [show ((-l).toNat:Int) = -l by omega, Int.neg_neg,
          show -l+((q:Int)-d) = h by omega,show (q:Int)+ -((q:Int)-d) = d by omega]
      exact ((List.Perm.swap _ _ _).cons _).trans t
    · simp only [Int.neg_mul,Int.one_mul]
      omega

/-- Under the hypotheses of the scale lemma, each chosen representative
is either on the boundary, in the exceptional negative pair, or in the shape
used to read the finite list of linear obstructions. -/
theorem classify_triple (hq : q=1 ∨ q=2 ∨ q=3) (v : Mirror.Valid m [a,b,x,y,z])
    (pair : modulo (2*m+1) (a+b) = modulo (2*m+1) (-(q:Int)))
    (triple : x+y+z = (q:Int)) :
    (∃ j ∈ [a,b,x,y,z], j.natAbs = m) ∨
    (q=3 ∧ [(-1:Int),-2].Perm [a,b]) ∨
    ∃ u s g ε, PairShape m q a b x y z u s g ε := by
  by_cases border : ∃ j ∈ [a,b,x,y,z], j.natAbs = m
  · exact Or.inl border
  have small : ∀ j ∈ [a,b,x,y,z], j.natAbs < m := by
    intro j hj
    have ne : j.natAbs ≠ m := fun e => border ⟨j,hj,e⟩
    have := signs_range (v.inside j hj)
    omega
  by_cases mixed : (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b)
  · exact Or.inr (Or.inr (pair_shape hq v small mixed pair triple))
  have an := (signs_range (v.inside a (by simp))).2.2
  have bn := (signs_range (v.inside b (by simp))).2.2
  have ab : a ≠ b := fun e => (List.nodup_cons.mp v.simple).1 (by simp [e])
  have sum := interior_pair hq (small a (by simp)) (small b (by simp)) ab pair
  refine Or.inr (Or.inl ⟨by omega,?_⟩)
  by_cases one : a = -1
  · rw [show b = -2 by omega,one]
  rw [show a = -2 by omega,show b = -1 by omega]
  exact List.Perm.swap _ _ _

/-- Compose the normalization and the three exhaustive arithmetic cases.
No hypothesis about the absence of opposite pairs elsewhere is needed. -/
theorem scale_classified (pr : IsPrime (2*m+1)) (large : 60 ≤ m)
    (c : Canonical (2*m+1) [a,b,x,y,z])
    (zero : modulo (2*m+1) [a,b,x,y,z].sum = 0)
    (nz : modulo (2*m+1) (a+b) ≠ 0) :
    ∃ (q k : Nat), (q=1 ∨ q=2 ∨ q=3) ∧ (2*m+1).Coprime k ∧
      f m k x + f m k y + f m k z = (q:Int) ∧
      modulo (2*m+1) (f m k a + f m k b) = modulo (2*m+1) (-(q:Int)) ∧
      ((∃ j ∈ [a,b,x,y,z].map (f m k), j.natAbs = m) ∨
       (q=3 ∧ [(-1:Int),-2].Perm [f m k a,f m k b]) ∨
       ∃ u s g ε, PairShape m q (f m k a) (f m k b) (f m k x) (f m k y) (f m k z) u s g ε) := by
  obtain ⟨q,k,hq,cop,tr,pa⟩ := scale_triple pr large c zero nz
  refine ⟨q,k,hq,cop,tr,pa,?_⟩
  exact classify_triple hq (f_valid c cop) pa tr

#print axioms pair_shape
#print axioms classify_triple
#print axioms scale_classified
end Graham.Pent
