import Fin5Residual

/-! A segment can be proved with Std alone. It records exactly the information
that will be consumed by the finite-set counting argument. -/
namespace Graham.Fin5.Wide

def Admissible (p : Nat) (v : Five) : Prop :=
  ∃ c : Code, c.basic p ∧ v = c.point p ∧
   (c.q=0 → GrahamFor p v.ints) ∧ (c.q ≠ 0 → Gate p c.q c.x c.s c.g c.neg)

def key (p : Nat) (v : Five) := (score p v).packed

def Span (p n low high : Nat) : Prop :=
  ∃ v : Nat → Five,
    (∀ i, i<n → Admissible p (v i) ∧ (score p (v i)).normal p ∧
      low < key p (v i) ∧ key p (v i) ≤ high) ∧
    ∀ i j, i<j → j<n → key p (v i) < key p (v j)

def Segment (p n low high : Nat) : Prop :=
  Size p → IsPrime p → Span p n low high

variable {p n m data low mid high : Nat} {ts : List (Nat × Nat)}

theorem orders {f : Nat → Nat} (h : ∀ i, i<n → before low f i < f i) :
    (∀ i j, i<j → j<n → f i < f j) ∧ (∀ i, i<n → low < f i) := by
  have E (j : Nat) (hj : j+1<n) : f j < f (j+1) := by simpa [before] using h (j+1) hj
  have lt (i j : Nat) (ij : i<j) (hj : j<n) : f i < f j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases z : i=j
      · exact z ▸ E j hj
      · exact Nat.lt_trans (ih (by omega) (by omega)) (E j hj)
  refine ⟨lt,fun i hi => ?_⟩
  have L : low < f 0 := by simpa [before] using h 0 (by omega)
  cases i with
  | zero => exact L
  | succ i => exact Nat.lt_trans L (lt _ _ (by omega) hi)

theorem certify (data : Nat) (ts : List (Nat × Nat))
    (ok : accepted p n data low high (fallback p data ts) = true)
    (hn : 0 < n := by decide) (hl : low ≤ keyMax := by decide)
    (hh : high ≤ keyMax := by decide) : Segment p n low high := by
  intro h pr
  have R := accepted_sound h hn hl hh ok
  have O := orders R.increasing
  refine ⟨row p data,fun i hi => ?_,O.1⟩
  refine ⟨⟨lane data i,R.basic _ hi,rfl,R.raw_ok h pr hi,R.pass _ hi⟩,R.normal _ hi,
    O.2 _ hi,?_⟩
  change rowKey p data i ≤ high
  rw [←R.last]
  by_cases e : i=n-1
  · rw [e];exact Nat.le_refl _
  · exact Nat.le_of_lt (O.1 _ _ (by omega) (by omega))

theorem join (A : Segment p n low mid) (D : Segment p m mid high)
    (b : low ≤ mid := by decide) (c : mid ≤ high := by decide) :
    Segment p (n+m) low high := by
  intro h pr
  obtain ⟨v,V,L⟩ := A h pr
  obtain ⟨w,W,R⟩ := D h pr
  refine ⟨fun i => if i<n then v i else w (i-n),fun i hi => ?_,fun i j ij hj => ?_⟩
  all_goals dsimp only
  · by_cases e : i<n
    · rw [ite_eq_left e]
      obtain ⟨a,d,f,g⟩ := V i e
      exact ⟨a,d,f,Nat.le_trans g c⟩
    · rw [ite_eq_right e]
      obtain ⟨a,d,f,g⟩ := W (i-n) (by omega)
      exact ⟨a,d,Nat.lt_of_le_of_lt b f,g⟩
  · by_cases e : j<n
    · rw [ite_eq_left e,ite_eq_left (show i<n by omega)]
      exact L _ _ ij e
    · rw [ite_eq_right e]
      by_cases d : i<n
      · rw [ite_eq_left d]
        exact Nat.lt_of_le_of_lt (V i d).2.2.2 (W (j-n) (by omega)).2.2.1
      · rw [ite_eq_right d]
        exact R _ _ (by omega) (by omega)

/-- An optional class disjoint from all ordinary normalized rows. Its orbit
will be proved to contain at least (p-1)/5 different five-element sets. -/
def Special (p bonus : Nat) : Prop :=
  bonus=0 ∨ (bonus=(p-1)/5 ∧
    ∃ c : Code, c.basic p ∧ GrahamFor p (c.raw p).ints ∧
      (score p (c.raw p)).h=0 ∧ (score p (c.raw p)).i=0 ∧ (score p (c.raw p)).j=0)

def specialOK (p d t : Nat) : Bool :=
  let c := decode d
  let v := c.raw p
  let k := score p v
  c.x != 0 && c.x < p && c.s < p && c.g < p && c.t < p &&
  v.a < v.b && v.b < v.c && v.c < v.d && v.d < v.e &&
  k.h == 0 && k.i == 0 && k.j == 0 && packed p v.list t

theorem special {d t : Nat} (h : Size p) (e : specialOK p d t = true) :
    Special p ((p-1)/5) := by
  let c := decode d
  simp only [specialOK,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_iff,and_assoc] at e
  obtain ⟨x,xp,sp,gp,tp,ab,bc,cd,de,a,b,j,k⟩ := e
  have e1 : (c.raw p).incr := ⟨ab,bc,cd,de⟩
  have e2 : 0 < (c.raw p).a := Nat.pos_of_ne_zero x
  have can := Five.canonical e1 e2 (show (c.raw p).e < p from Nat.mod_lt _ h.pos)
  refine Or.inr ⟨rfl,c,?_,packed_ok (Nat.le_trans (by decide) h.lo) can rfl k,a,b,j⟩
  refine ⟨x,?_,?_,?_,xp,sp,gp,tp⟩
  all_goals unfold Five.incr Code.raw at e1;dsimp only at e1;unfold Code.raw at e2;dsimp only at e2;omega

#print axioms certify
#print axioms join
#print axioms special
end Graham.Fin5.Wide
