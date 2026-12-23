import PentHit

namespace Graham.Pent
variable {a b A B u d U D i j t k q : Nat} {x y : Int}

def pairRead (f : Book) (q t a b k : Nat) :=
  if a ≤ b then f q t a (b-a) false k else f q t b (a-b) true k

def pairSize (t a b : Nat) := if t=2 then a+b-1 else a+b+1

structure Like (a b A B : Nat) : Prop where
  l : Peer a A
  r : Peer b B
  order : Same 47 ((a:Int)-b) ((A:Int)-B)
  parity : a%2=A%2 ∧ b%2=B%2

structure Similar (a b A B : Nat) (x y : Int) : Prop extends Like a b A B where
  p0 : Same 24 x y
  p1 : Same 24 (x-a) (y-A)
  p2 : Same 24 (x-b) (y-B)
  p3 : Same 24 (x-a-b) (y-A-B)

theorem Like.le (h : Like a b A B) : a ≤ b ↔ A ≤ B := by
  have z := h.order
  unfold Same at z
  omega

theorem Like.flip (h : Like a b A B) : Like b a B A := by
  refine ⟨h.r,h.l,?_,h.parity.symm⟩
  have := h.order
  unfold Same at *
  omega

theorem Like.diff (h : Like a b A B) : Peer (b-a) (B-A) := by
  have z := h.order
  have t := h.parity
  unfold Same at z
  unfold Peer clip
  split <;> split <;> omega

theorem Similar.flip (h : Similar a b A B x y) : Similar b a B A x y := by
  refine ⟨h.toLike.flip,h.p0,h.p2,h.p1,?_⟩
  rw [show x-b-a=x-a-b by omega,show y-B-A=y-A-B by omega]
  exact h.p3

theorem Similar.near (h : Similar a b A B x y) (le : a≤b) :
    NearRow a (b-a) A (B-A) x y := by
  have le' := h.le.mp le
  refine ⟨h.l,h.diff,h.p0,h.p1,?_,?_⟩
  · rw [show x-a-(b-a:Nat)=x-b by omega,show y-A-(B-A:Nat)=y-B by omega]
    exact h.p2
  · rw [show x-a-(b-a:Nat)-a=x-a-b by omega,show y-A-(B-A:Nat)-A=y-A-B by omega]
    exact h.p3

theorem Similar.hit (f : Book) (h : Similar a b A B x y) :
    Hit (pairRead (expandRow f) q t a b k) x ↔ Hit (pairRead (expandRow f) q t A B k) y := by
  unfold pairRead
  by_cases le : a≤b
  · rw [ite_eq_left le,ite_eq_left (h.le.mp le)]
    exact expand_hit f (h.near le)
  · rw [ite_eq_right le,ite_eq_right (mt h.le.mpr le)]
    exact expand_hit f (h.flip.near (by omega))

theorem Like.present (f : Book) (h : Like a b A B) :
    pairRead (expandRow f) q t a b k ≠ 0 ↔ pairRead (expandRow f) q t A B k ≠ 0 := by
  unfold pairRead
  by_cases le : a≤b
  · rw [ite_eq_left le,ite_eq_left (h.le.mp le)]
    exact expand_nonzero f h.l h.diff
  · rw [ite_eq_right le,ite_eq_right (mt h.le.mpr le)]
    exact expand_nonzero f h.r h.flip.diff

theorem Like.aligned (h : Like a b A B) (k : Nat) : aligned a k = aligned A k := by
  have := h.l.relate
  unfold Graham.Pent.aligned
  split <;> (try split) <;> simp only [decide_eq_decide] <;> first | rfl | omega

theorem Frame.row (h : Frame u d U D x y) :
    NearRow u d U D (x+u) (y+U) := by
  refine ⟨h.left.peer,h.gap.peer,?_,?_,?_,?_⟩
  · simpa using h.far.offset (z:=0) (by omega)
  · simpa using h.mid.offset (z:=0) (by omega)
  · simpa using h.second.offset (z:=0) (by omega)
  · rw [show x+u-u-d-u=x-u-d by omega,show y+U-U-D-U=y-U-D by omega]
    simpa using h.endpt.offset (z:=0) (by omega)

theorem Frame.back (h : Frame u d U D x y) (e : Int) (small : -4 ≤ e ∧ e ≤ 4) :
    NearRow u d U D ((u:Int)+d-x+e) ((U:Int)+D-y+e) := by
  refine ⟨h.left.peer,h.gap.peer,?_,?_,?_,?_⟩
  · rw [show (u:Int)+d-x+e= -(x-u-d)+e by omega,show (U:Int)+D-y+e= -(y-U-D)+e by omega]
    exact h.endpt.minus.offset (by omega)
  · rw [show (u:Int)+d-x+e-u= -(x-d)+e by omega,show (U:Int)+D-y+e-U= -(y-D)+e by omega]
    exact h.second.minus.offset (by omega)
  · rw [show (u:Int)+d-x+e-u-d= -x+e by omega,show (U:Int)+D-y+e-U-D= -y+e by omega]
    exact h.mid.minus.offset (by omega)
  · rw [show (u:Int)+d-x+e-u-d-u= -(x+u)+e by omega,show (U:Int)+D-y+e-U-D-U= -(y+U)+e by omega]
    exact h.far.minus.offset (by omega)

#print axioms Similar.hit
end Graham.Pent
