import PentPairs

namespace Graham.Pent
variable {a b A B u d U D c t k q : Nat} {x y : Int}

theorem Similar.rev (h : Similar a b A B x y) :
    Similar a b A B ((a:Int)+b-x) ((A:Int)+B-y) := by
  refine ⟨h.toLike,?_,?_,?_,?_⟩
  · rw [show (a:Int)+b-x= -(x-a-b) by omega,
        show (A:Int)+B-y= -(y-A-B) by omega]
    exact h.p3.minus
  · rw [show (a:Int)+b-x-a= -(x-b) by omega,
        show (A:Int)+B-y-A= -(y-B) by omega]
    exact h.p2.minus
  · rw [show (a:Int)+b-x-b= -(x-a) by omega,
        show (A:Int)+B-y-B= -(y-A) by omega]
    exact h.p1.minus
  · rw [show (a:Int)+b-x-a-b= -x by omega,
        show (A:Int)+B-y-A-B= -y by omega]
    exact h.p0.minus

theorem Frame.short (h : Frame u d U D x y) (small : c<26) :
    Similar u c U c (x+u) (y+U) := by
  have l := h.left
  have := l.1
  refine ⟨⟨l.peer,rfl,?_,l.2,rfl⟩,h.row.start,h.row.one,?_,?_⟩
  · unfold Same
    omega
  · rw [show x+u-c=x+u+ -(c:Int) by omega,
        show y+U-c=y+U+ -(c:Int) by omega]
    exact h.far.offset (by omega)
  · rw [show x+u-u-c=x+ -(c:Int) by omega,
        show y+U-U-c=y+ -(c:Int) by omega]
    exact h.mid.offset (by omega)

theorem Frame.use (h : Frame u d U D x y) (small : c<26) : c<d ↔ c<D := by
  have := h.gap.1
  omega

theorem Frame.wide (h : Frame u d U D x y) (small : c<26) (cd : c<d) :
    Similar u (d-c-1) U (D-c-1) (x+u-(u+c+1:Nat)) (y+U-(U+c+1:Nat)) := by
  have cD := (h.use small).mp cd
  have r := h.gap
  have z := h.diff
  have ord : Same 47 ((u:Int)-(d-c-1:Nat)) ((U:Int)-(D-c-1:Nat)) := by
    unfold Same at *
    omega
  have even := r.2
  have ll := r.1
  have matchw : Peer (d-c-1) (D-c-1) := by
    unfold Peer clip
    split <;> split <;> omega
  refine ⟨⟨h.left.peer,matchw,ord,h.left.2,by omega⟩,?_,?_,?_,?_⟩
  · rw [show x+u-(u+c+1:Nat)=x+(-1-(c:Int)) by omega,
        show y+U-(U+c+1:Nat)=y+(-1-(c:Int)) by omega]
    exact h.mid.offset (by omega)
  · rw [show x+u-(u+c+1:Nat)-u=x-u+(-1-(c:Int)) by omega,
        show y+U-(U+c+1:Nat)-U=y-U+(-1-(c:Int)) by omega]
    exact h.first.offset (by omega)
  · rw [show x+u-(u+c+1:Nat)-(d-c-1:Nat)=x-d by omega,
        show y+U-(U+c+1:Nat)-(D-c-1:Nat)=y-D by omega]
    simpa using h.second.offset (z:=0) (by omega)
  · rw [show x+u-(u+c+1:Nat)-u-(d-c-1:Nat)=x-u-d by omega,
        show y+U-(U+c+1:Nat)-U-(D-c-1:Nat)=y-U-D by omega]
    simpa using h.endpt.offset (z:=0) (by omega)

theorem Frame.shortRev (h : Frame u d U D x y) (small : c<26) (cd : c<d) :
    Similar c u c U ((u:Int)+d-x-(u+d-c:Nat)) ((U:Int)+D-y-(U+D-c:Nat)) := by
  have cD := (h.use small).mp cd
  have t := (h.short small).rev.flip
  rwa [show (u:Int)+c-(x+u)=(u:Int)+d-x-(u+d-c:Nat) by omega,
        show (U:Int)+c-(y+U)=(U:Int)+D-y-(U+D-c:Nat) by omega] at t

theorem Frame.wideRev (h : Frame u d U D x y) (small : c<26) (cd : c<d) :
    Similar u (d-c-1) U (D-c-1) ((u:Int)+d-x) ((U:Int)+D-y) := by
  have cD := (h.use small).mp cd
  have t := (h.wide small cd).rev
  rwa [show (u:Int)+(d-c-1:Nat)-(x+u-(u+c+1:Nat))=(u:Int)+d-x by omega,
        show (U:Int)+(D-c-1:Nat)-(y+U-(U+c+1:Nat))=(U:Int)+D-y by omega] at t

#print axioms Frame.wideRev
end Graham.Pent
