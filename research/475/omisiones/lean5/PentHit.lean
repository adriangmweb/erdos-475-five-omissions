import PentGrow
namespace Graham.Pent

variable {b n i j u d U D q t a k : Nat} {x y : Int} {r : Bool}

theorem Same.nonneg (s : Same 24 x y) : (0≤x ↔ 0≤y) := by
  unfold Same at *
  omega

structure NearRow (u d U D : Nat) (x y : Int) : Prop where
  low : Peer u U
  gap : Peer d D
  start : Same 24 x y
  one : Same 24 (x-u) (y-U)
  two : Same 24 (x-u-d) (y-U-D)
  stop : Same 24 (x-u-d-u) (y-U-D-U)

theorem shift_hit {s h c C l L : Nat}
    (p : Peer c C) (ends : c≤l+1 ∧ l≤c+1 ∧ C≤L+1 ∧ L≤C+1)
    (len : (l:Int)-c=(L:Int)-C)
    (start : Same 24 ((i:Int)-u) ((j:Int)-U))
    (stop : Same 24 ((i:Int)-u-c) ((j:Int)-U-C)) :
    ((wing b s (clip c) h l <<< u).testBit i = true ↔
     (wing b s (clip C) h L <<< U).testBit j = true) := by
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  have pos := start.nonneg
  by_cases le : u≤i
  · have le' : U≤j := by omega
    rw [and_iff_right le,and_iff_right le']
    apply wing_hit p ends len
    · rwa [Int.ofNat_sub le,Int.ofNat_sub le']
    · rwa [Int.ofNat_sub le,Int.ofNat_sub le']
  · simp only [show ¬i≥u by omega,show ¬j≥U by omega,false_and]

theorem extend_hit (r : NearRow u d U D i j) :
    (extend t u d b).testBit i = true ↔ (extend t U D b).testBit j = true := by
  simp only [extend,Nat.testBit_or,Bool.or_eq_true]
  have l := r.low
  have g := r.gap
  have lc := l.relate.1
  have gc := g.relate.1
  apply or_congr
  · apply or_congr
    · rw [show wing b 0 (clip U) (clip U) U=wing b 0 (clip U) (clip u) U by rw [lc]]
      exact wing_hit l (by omega) (by omega) r.start r.one
    rw [show wing b (clip U) (clip D) (clip D) D=wing b (clip u) (clip D) (clip d) D by rw [lc,gc]]
    exact shift_hit g (by omega) (by omega) r.one r.two
  rw [show wing b (clip U+clip D) (clip U) (side t (clip U)) (side t U)=
    wing b (clip u+clip d) (clip U) (side t (clip u)) (side t U) by rw [lc,gc]]
  apply shift_hit l
  · unfold side; split <;> omega
  · have := l.relate
    unfold side; split <;> omega
  · rw [show (i:Int)-(u+d:Nat)=i-(u:Int)-d by omega,
      show (j:Int)-(U+D:Nat)=j-(U:Int)-D by omega]
    exact r.two
  · rw [show (i:Int)-(u+d:Nat)=i-(u:Int)-d by omega,
      show (j:Int)-(U+D:Nat)=j-(U:Int)-D by omega]
    exact r.stop

theorem clip_small (h : u ≤ 46) : clip u=u := ite_eq_left h

theorem extend_small (lu : u ≤ 46) (ld : d ≤ 46)
    (h : (extend t u d b).testBit i = true) : b.testBit i = true := by
  simp only [extend,clip_small lu,clip_small ld,wing,ite_eq_left lu,ite_eq_left ld,Nat.testBit_or,
    Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,bit_field] at h
  rcases h with (⟨_,h⟩|⟨l,_,h⟩)|⟨l,_,h⟩
  · simpa using h
  · rwa [show u+(i-u)=i by omega] at h
  · rwa [show u+d+(i-(u+d))=i by omega] at h

theorem expand_small {bk : Book} (h : SoundBook bk) (lu : u≤46) (ld : d≤46) :
    RowOK q t u d r k (expandRow bk q t u d r k) := by
  unfold expandRow RowOK
  simp only [clip_small lu,clip_small ld]
  split
  · exact fun nz => (nz rfl).elim
  rename_i nz
  intro _
  have cov := h q t u d r k nz
  refine ⟨cov.1,fun i hi => cov.2 i ?_⟩
  rw [Nat.add_sub_cancel] at hi
  exact extend_small lu ld hi

def Hit (w : Nat) (x : Int) : Prop :=
  w ≠ 0 ∧ 0 ≤ x ∧ (w-1).testBit x.toNat = true

theorem Hit.congr {c C : Nat} (hh : c=C) {x y : Int} (e : x=y) : Hit c x ↔ Hit C y := by
  rw [hh,e]

theorem expand_hit (bk : Book) (h : NearRow u d U D x y) :
    Hit (expandRow bk q t u d r k) x ↔ Hit (expandRow bk q t U D r k) y := by
  simp only [expandRow]
  rw [h.low.relate.1,h.gap.relate.1]
  split
  · simp [Hit]
  have pos := h.start.nonneg
  by_cases lx : 0≤x
  · have ly := pos.mp lx
    simp only [Hit,Nat.add_sub_cancel,Nat.succ_ne_zero,ne_eq,not_false_eq_true,
      true_and,lx,ly]
    exact extend_hit (by rwa [Int.toNat_of_nonneg lx,Int.toNat_of_nonneg ly])
  · simp only [Hit,lx,mt pos.mpr lx,false_and,and_false]

theorem expand_nonzero (bk : Book) (h : Peer u U) (s : Peer d D) :
    expandRow bk q t u d r k ≠ 0 ↔ expandRow bk q t U D r k ≠ 0 := by
  simp only [expandRow,h.relate.1,s.relate.1]
  split <;> simp

#print axioms expand_hit
end Graham.Pent
