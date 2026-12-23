import PentTable

/-! Finite reduction for the two-block recursion. In a row with
endpoints u and u+d we use distances from the smaller endpoint,
or distances from the larger endpoint with the sign reversed. -/
namespace Graham.Pent

def Same (w : Nat) (x y : Int) : Prop :=
  x=y ∨ ((w:Int) ≤ x ∧ (w:Int) ≤ y) ∨ (x ≤ -(w:Int) ∧ y ≤ -(w:Int))

def Long (u v : Nat) : Prop := (u=v ∨ (108 ≤ u ∧ 108 ≤ v)) ∧ u%2=v%2

def cap (a : Nat) := if a<108 then a else 108+a%2

variable {x y z p r : Int} {u d U D a b A B w : Nat}

theorem Long.compact (u : Nat) : Long u (cap u) ∧ cap u ≤ 109 := by
  unfold Long cap
  split <;> omega

theorem Long.sum (l : Long u U) (t : Long d D) : Long (u+d) (U+D) := by
  unfold Long at *
  omega

theorem Same.pos (s : Same 52 x y) (m : Long u U) (xx : 0 ≤ x) :
    Same 52 (x+u) (y+U) := by
  unfold Same at *
  have := m.1
  omega

theorem Same.neg (s : Same 52 x y) (m : Long u U) (xx : x ≤ 0) :
    Same 52 (x-u) (y-U) := by
  unfold Same at *
  have := m.1
  omega

theorem Same.offset (s : Same 52 x y) (h : -28 ≤ z ∧ z ≤ 28) :
    Same 24 (x+z) (y+z) := by
  unfold Same at *
  omega

theorem Same.minus (s : Same w x y) : Same w (-x) (-y) := by
  unfold Same at *
  omega

theorem interval (m : Long u U) (x : Int) :
    ∃ y : Int, Same 52 x y ∧ Same 52 (x-u) (y-U) := by
  rcases m.1 with h|h
  · subst U
    exact ⟨x,Or.inl rfl,Or.inl rfl⟩
  by_cases small : x≤52
  · exact ⟨x, Or.inl rfl, Or.inr (Or.inr (by omega))⟩
  by_cases medium : x≤(u:Int)-52
  · exact ⟨52, Or.inr (Or.inl (by omega)), Or.inr (Or.inr (by omega))⟩
  · exact ⟨x-u+U, Or.inr (Or.inl (by omega)), Or.inl (by omega)⟩

theorem four_points (l : Long a A) (m : Long b B) (x : Int) :
    ∃ y : Int, Same 52 x y ∧ Same 52 (x-a) (y-A) ∧
    Same 52 (x-(a+b:Nat)) (y-(A+B:Nat)) ∧
    Same 52 (x-(a+(a+b):Nat)) (y-(A+(A+B):Nat)) := by
  by_cases h : x≤a
  · obtain ⟨y,s,t⟩ := interval l x
    have r := t.neg m (by omega)
    have z := r.neg l (by omega)
    rw [show x-a-b=x-(a+b:Nat) by omega,show y-A-B=y-(A+B:Nat) by omega] at r
    rw [show x-a-b-a=x-(a+(a+b):Nat) by omega,show y-A-B-A=y-(A+(A+B):Nat) by omega] at z
    exact ⟨y,s,t,r,z⟩
  by_cases h' : x≤(a+b:Nat)
  · obtain ⟨y,s,t⟩ := interval m (x-a)
    have r := s.pos l (by omega)
    have z := t.neg l (by omega)
    rw [show x-a+a=x by omega] at r
    rw [show x-a-b=x-(a+b:Nat) by omega,show y-B=y+A-(A+B:Nat) by omega] at t
    rw [show x-a-b-a=x-(a+(a+b):Nat) by omega,show y-B-A=y+A-(A+(A+B):Nat) by omega] at z
    exact ⟨y+A,r,by rwa [show y+A-A=y by omega],t,z⟩
  obtain ⟨y,s,t⟩ := interval l (x-(a+b:Nat))
  have r := s.pos (l.sum m) (by omega)
  have z := s.pos m (by omega)
  rw [show x-(a+b:Nat)+(a+b:Nat)=x by omega] at r
  rw [show x-(a+b:Nat)+b=x-a by omega,show y+B=y+(A+B:Nat)-A by omega] at z
  rw [show x-(a+b:Nat)-a=x-(a+(a+b):Nat) by omega,
      show y-A=y+(A+B:Nat)-(A+(A+B):Nat) by omega] at t
  exact ⟨y+(A+B:Nat),r,z,by rwa [show y+(A+B:Nat)-(A+B:Nat)=y by omega],t⟩
structure Frame (u d U D : Nat) (x y : Int) : Prop where
  left : Long u U
  gap : Long d D
  diff : Same 108 ((u:Int)-d) ((U:Int)-D)
  far : Same 52 (x+u) (y+U)
  mid : Same 52 x y
  first : Same 52 (x-u) (y-U)
  second : Same 52 (x-d) (y-D)
  endpt : Same 52 (x-u-d) (y-U-D)

theorem frame_lt (l : Long a A) (m : Long b B) (x : Int) :
    ∃ y, Frame a (a+b) A (A+B) x y ∧ Frame (a+b) a (A+B) A x y := by
  have r := l.sum m
  have ha : Same 108 ((a:Int)-(a+b:Nat)) ((A:Int)-(A+B:Nat)) := by
    have := m.1
    unfold Same
    omega
  have hb : Same 108 (((a+b:Nat):Int)-a) (((A+B:Nat):Int)-A) := by
    have := m.1
    unfold Same
    omega
  suffices z : ∃ y, Same 52 x y ∧ Same 52 (x-a) (y-A) ∧
      Same 52 (x-(a+b:Nat)) (y-(A+B:Nat)) ∧
      Same 52 (x-a-(a+b:Nat)) (y-A-(A+B:Nat)) ∧
      Same 52 (x+a) (y+A) ∧ Same 52 (x+(a+b:Nat)) (y+(A+B:Nat)) by
    obtain ⟨y,s,t,u,v,q,w⟩ := z
    refine ⟨y,⟨l,r,ha,q,s,t,u,v⟩,⟨r,l,hb,w,s,u,t,?_⟩⟩
    rwa [show x-(a+b:Nat)-a=x-a-(a+b:Nat) by omega,show y-(A+B:Nat)-A=y-A-(A+B:Nat) by omega]
  by_cases neg : x<0
  · obtain ⟨y,s,t,u,_⟩ := four_points l m (-x)
    have s' : Same 52 x (-y) := by simpa using s.minus
    have t' := s'.neg l (by omega)
    refine ⟨-y,s',t',s'.neg r (by omega),t'.neg r (by omega),?_,?_⟩
    · have h := t.minus
      rwa [show -(-x-a)=x+a by omega,show -(y-A)= -y+A by omega] at h
    · have h := u.minus
      rwa [show -(-x-(a+b:Nat))=x+(a+b:Nat) by omega,show -(y-(A+B:Nat))= -y+(A+B:Nat) by omega] at h
  obtain ⟨y,s,t,u,v⟩ := four_points l m x
  refine ⟨y,s,t,u,?_,s.pos l (by omega),s.pos r (by omega)⟩
  rwa [show x-a-(a+b:Nat)=x-(a+(a+b):Nat) by omega,show y-A-(A+B:Nat)=y-(A+(A+B):Nat) by omega]

def Sample (u d : Nat) : Prop :=
  ∃ a b, a≤109 ∧ b≤109 ∧ ((u=a ∧ d=a+b) ∨ (u=a+b ∧ d=a))

theorem sample_frame (u d : Nat) (x : Int) : ∃ U D y, Sample U D ∧ Frame u d U D x y := by
  by_cases le : u≤d
  · obtain ⟨l,hl⟩ := Long.compact u
    obtain ⟨m,hm⟩ := Long.compact (d-u)
    obtain ⟨y,s,_⟩ := frame_lt l m x
    rw [show u+(d-u)=d by omega] at s
    exact ⟨_,_,y,⟨_,_,hl,hm,Or.inl ⟨rfl,rfl⟩⟩,s⟩
  obtain ⟨l,hl⟩ := Long.compact d
  obtain ⟨m,hm⟩ := Long.compact (u-d)
  obtain ⟨y,_,s⟩ := frame_lt l m x
  rw [show d+(u-d)=u by omega] at s
  exact ⟨_,_,y,⟨_,_,hl,hm,Or.inr ⟨rfl,rfl⟩⟩,s⟩

#print axioms sample_frame
end Graham.Pent
