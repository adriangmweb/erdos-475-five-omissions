import Pasos
namespace Graham

def bridges (m a b : Nat) : List Int := [(m:Int)+b-a,-(m:Int)]

theorem axes (m a b : Nat) (size : a+b+1 = m) (gap : b ≤ a ∧ a ≤ b+1) :
    (axis a ++ (axis b).map opp ++ bridges m a b).Perm (signs m) := by
  by_cases same : a = b
  · subst a
    have e : m = 2*b+1 := by omega
    rw [e]
    have eq : bridges (2*b+1) b b = [((2*b:Nat):Int)+1,-(((2*b:Nat):Int)+1)] := by
      unfold bridges
      congr 1 <;> first | omega | congr 1 <;> omega
    rw [eq]
    exact ((axis_even b).append_right _).trans (signs_succ _).symm
  have e : a = b+1 := by omega
  subst a
  have em : m = 2*b+2 := by omega
  rw [em]
  have left := ((axis_succ b).append_right ((axis b).map opp)).append_right (bridges (2*b+2) (b+1) b)
  have right := (signs_succ (2*b+1)).trans ((signs_succ (2*b)).append_right _)
  refine left.trans (List.Perm.trans ?_ right.symm)
  have eq : bridges (2*b+2) (b+1) b = [2*(b:Int)+1,-(2*(b:Int)+2)] := by
    unfold bridges
    congr 1 <;> first | omega | congr 1 <;> omega
  rw [eq,List.perm_iff_count]
  intro j
  have ct := List.perm_iff_count.mp (axis_even b) j
  simp only [List.count_append,List.count_cons,List.count_nil,
    show ((2*b+1:Nat):Int)+1 = 2*(b:Int)+2 by omega,
    show ((2*b:Nat):Int) = 2*(b:Int) by omega] at ct ⊢
  omega

variable {M N : List Nat} {n a b m : Nat} {P Q : List Int}

theorem IsLeaf.restore (p : IsLeaf n a M P) (dup : M.Nodup)
    (bounds : ∀ c ∈ M, 0 < c ∧ c ≤ n) :
    (differences P ++ M.map bigStep).Perm (axis n) :=
  (p.moves.append_right _).trans (Graham.restore dup bounds)

theorem restore_all (left : IsLeaf a (a-2*M.sum) M P)
    (right : IsLeaf b (b-2*N.sum) N Q)
    (size : a+b+1 = m) (gap : b ≤ a ∧ a ≤ b+1)
    (d1 : M.Nodup) (d2 : N.Nodup) (p1 : ∀ c ∈ M, 0 < c ∧ c ≤ a)
    (p2 : ∀ c ∈ N, 0 < c ∧ c ≤ b) :
    (differences P ++ (differences Q).map opp ++ bridges m a b ++
       (gaps M N).map double).Perm (signs m) := by
  have full := ((left.restore d1 p1).append ((right.restore d2 p2).map opp)).append_right (bridges m a b)
  have g : (gaps M N).map double = M.map bigStep ++ (N.map bigStep).map opp := by
    unfold gaps
    rw [List.map_append,List.map_map,List.map_map,List.map_map]
    congr 1
    apply List.map_congr_left
    intro c _
    simp [double,negStep,bigStep,opp]
    omega
  rw [List.map_append] at full
  refine List.Perm.trans ?_ (full.trans (axes m a b size gap))
  rw [g,List.perm_iff_count]
  intro j
  simp only [List.count_append]
  omega

/-- El segundo camino se recorre en sentido contrario y se desplaza por m. -/
def moved (m : Nat) (Q : List Int) := Q.reverse.map (fun x => (m:Int)+x)
def joined (m : Nat) (P Q : List Int) := P ++ moved m Q
def closed (m : Nat) (P Q : List Int) := joined m P Q ++ [0]

theorem diff_append {x y : Int} (p : P.getLast? = some x) (q : Q.head? = some y) :
    differences (P++Q) = differences P ++ (y-x)::differences Q := by
  induction P with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil =>
      have eq : a = x := by simpa using p
      subst a
      obtain ⟨ys,e⟩ := List.head?_eq_some_iff.mp q
      subst Q
      rfl
    | cons b l =>
      have h := ih (by rwa [List.getLast?_cons_cons] at p)
      change (b-a) :: differences ((b::l)++Q) =
        (b-a) :: (differences (b::l) ++ (y-x)::differences Q)
      rw [h]

theorem diff_moved (m : Nat) (q : List Int) :
    differences (moved m q) = ((differences q).map opp).reverse := by
  induction q with
  | nil => rfl
  | cons x t ih =>
    cases t with
    | nil => rfl
    | cons y l =>
      have last : (moved m (y::l)).getLast? = some ((m:Int)+y) := by
        simp [moved,List.getLast?_append]
      have eq : moved m (x::y::l) = moved m (y::l) ++ [(m:Int)+x] := by simp [moved]
      rw [eq,diff_append last (y:=(m:Int)+x) (by rfl),ih]
      change _ ++ [(m:Int)+x-((m:Int)+y)] =
        (opp (y-x) :: (differences (y::l)).map opp).reverse
      rw [List.reverse_cons]
      have e : (m:Int)+x-((m:Int)+y) = opp (y-x) := by unfold opp; omega
      rw [e]

theorem diff_closed (left : IsLeaf a (a-2*M.sum) M P)
    (right : IsLeaf b (b-2*N.sum) N Q)
    (same : M.sum = N.sum) (space : 2*M.sum ≤ b) (le : b ≤ a) (m : Nat) :
    (differences (closed m P Q)).Perm
      (differences P ++ (differences Q).map opp ++ bridges m a b) := by
  have first : (moved m Q).head? = some ((m:Int)+((b-2*N.sum:Nat):Int)) := by
    obtain ⟨l,h⟩ := List.getLast?_eq_some_iff.mp right.finish
    rw [h]
    simp [moved]
  have final : (joined m P Q).getLast? = some (m:Int) := by
    obtain ⟨l,h⟩ := List.head?_eq_some_iff.mp right.start
    rw [h]
    simp [joined,moved,List.getLast?_append]
  have eq : (m:Int)+((b-2*N.sum:Nat):Int)-((a-2*M.sum:Nat):Int) = (m:Int)+b-a := by omega
  unfold closed
  rw [diff_append final (y:=0) (by rfl)]
  unfold joined
  rw [diff_append left.finish first,eq,diff_moved]
  change ((differences P ++ ((m:Int)+b-a)::((differences Q).map opp).reverse) ++ [0-(m:Int)]).Perm _
  rw [Int.zero_sub]
  have perm := ((List.reverse_perm ((differences Q).map opp)).append_right [-(m:Int)]).cons ((m:Int)+b-a)
  unfold bridges
  rw [List.append_assoc,List.cons_append,List.append_assoc]
  exact (perm.trans List.perm_middle.symm).append_left _

end Graham
