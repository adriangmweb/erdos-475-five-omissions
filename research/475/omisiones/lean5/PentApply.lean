import PentTile

namespace Graham.Pent
open Mirror

/-- Two blocks. The variable z is |q + εg|, the third step of
the triple. A target that crosses the join is deliberately excluded. -/
def Supply (q n x s g z : Nat) : Prop :=
  ∃ (a b c : Nat) (e f : List Nat), Block a b e ∧ Tile q (s-1) b c f ∧
   n=a+b+1+(s-1) ∧ Starts (n-(s+g)) e ∧
   Adj (s-1-g) (s-1-z) f ∧
   (Adj (n-x) (n-(x+q)) e ∨ (x+q<s ∧ Adj (s-1-x) (s-1-(x+q)) f))

structure Layout (q n x s g z : Nat) : Prop where
  positive : 0 < x ∧ 0 < s ∧ 0 < g ∧ 0 < z
  bounds : x+q ≤ n ∧ s+g ≤ n ∧ g < s ∧ z < s
  distinct : [x,x+q,g,z,s,s+g].Nodup

variable {q n x g s z : Nat} {S R G Z : Int}

theorem Supply.solve (t : Supply q n x s g z)
    (l : Layout q n x s g z)
    (A : S.natAbs=s) (B : R.natAbs=s+g) (F : Z.natAbs=z)
    (E : (S+R).natAbs=g) (sum : S+R+Z=(q:Int))
    (mixed : (0<S ∧ R<0) ∨ (S<0 ∧ 0<R))
    (pair : (0<S+R ∧ Z<0) ∨ (S+R<0 ∧ 0<Z)) :
    GrahamFor (2*(n+1)+1) [(x:Int),-(x:Int)-q,S,R,Z] := by
  obtain ⟨px,ps,pg,pz⟩ := l.positive
  obtain ⟨bx,br,bg,bz⟩ := l.bounds
  have xa : (x:Int).natAbs=x := by omega
  have xb : (-(x:Int)-q).natAbs=x+q := by omega
  have no : [(x:Int),-(x:Int)-q,S+R,Z,S,R].Nodup := by
    have d : ([(x:Int),-(x:Int)-q,S+R,Z,S,R].map Int.natAbs).Nodup := by
      simpa only [List.map_cons,List.map_nil,A,B,E,F,xa,xb] using l.distinct
    exact d.of_map Int.natAbs (fun _ _ h eq => h (congrArg Int.natAbs eq))
  obtain ⟨a,b,c,e,f,front,back,len,head,anchor,ask⟩ := t
  obtain ⟨w,route,h1,h3,h2⟩ := joined_route (g:=g) front back len ps head anchor ask (by omega)
  rw [show s-1-z+(a+b+1)=n-z by omega] at h2
  apply route.solve (by omega) sum _ _ _ (by omega) pair mixed no (by omega)
  · rwa [xa,xb]
  · rwa [E,F]
  · rw [A,B]; exact h3.swap

theorem Supply.plus (t : Supply q n x s g (g+q)) (ok : Layout q n x s g (g+q)) :
    GrahamFor (2*(n+1)+1) [(x:Int),-(x:Int)-q,s,-(s:Int)-g,(g:Int)+q] := by
  have := ok.positive
  exact t.solve ok (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem Supply.minus (t : Supply q n x s g (g-q)) (ok : Layout q n x s g (g-q)) :
    GrahamFor (2*(n+1)+1) [(x:Int),-(x:Int)-q,-(s:Int),(s:Int)+g,(q:Int)-g] := by
  have := ok.positive
  exact t.solve ok (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

#print axioms Supply.plus
#print axioms Supply.minus
end Graham.Pent
