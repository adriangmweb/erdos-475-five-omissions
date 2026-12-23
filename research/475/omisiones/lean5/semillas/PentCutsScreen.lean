import PentGlobal

/-!
A smaller grid for the same inclusion. The split positions are displaced by
an integer in [-26,0], and reversal displaces them by at most four further
units in the other direction. Translating the common coordinate by eleven
lets a radius of 39 suffice, since 24 + 15 = 39. The proof follows the
interval argument of PentFrame, using 78 as the threshold. Only this
module uses the smaller grid. The exported conclusions retain Sample.
-/
namespace Graham.Pent.CutProof

def Close (u v : Nat) : Prop := (u=v ∨ (78 ≤ u ∧ 78 ≤ v)) ∧ u%2=v%2

def curb (a : Nat) := if a<78 then a else 78+a%2

variable {x y z p r : Int} {u d U D a b A B w : Nat}

theorem Close.compact (u : Nat) : Close u (curb u) ∧ curb u ≤ 79 := by
  unfold Close curb
  split <;> omega

theorem Close.sum (l : Close u U) (t : Close d D) : Close (u+d) (U+D) := by
  unfold Close at *
  omega

theorem ahead (s : Same 39 x y) (m : Close u U) (xx : 0 ≤ x) :
    Same 39 (x+u) (y+U) := by
  unfold Same at *
  have := m.1
  omega

theorem behind (s : Same 39 x y) (m : Close u U) (xx : x ≤ 0) :
    Same 39 (x-u) (y-U) := by
  unfold Same at *
  have := m.1
  omega

theorem shortInterval (m : Close u U) (x : Int) :
    ∃ y : Int, Same 39 x y ∧ Same 39 (x-u) (y-U) := by
  rcases m.1 with h|h
  · subst U
    exact ⟨x,Or.inl rfl,Or.inl rfl⟩
  by_cases small : x≤39
  · exact ⟨x, Or.inl rfl, Or.inr (Or.inr (by omega))⟩
  by_cases medium : x≤(u:Int)-39
  · exact ⟨39, Or.inr (Or.inl (by omega)), Or.inr (Or.inr (by omega))⟩
  · exact ⟨x-u+U, Or.inr (Or.inl (by omega)), Or.inl (by omega)⟩

theorem centeredPoints (l : Close a A) (m : Close b B) (x : Int) :
    ∃ y : Int, Same 39 x y ∧ Same 39 (x-a) (y-A) ∧
    Same 39 (x-(a+b:Nat)) (y-(A+B:Nat)) ∧
    Same 39 (x-(a+(a+b):Nat)) (y-(A+(A+B):Nat)) := by
  by_cases h : x≤a
  · obtain ⟨y,s,t⟩ := shortInterval l x
    have r := behind t m (by omega)
    have z := behind r l (by omega)
    rw [show x-a-b=x-(a+b:Nat) by omega,show y-A-B=y-(A+B:Nat) by omega] at r
    rw [show x-a-b-a=x-(a+(a+b):Nat) by omega,show y-A-B-A=y-(A+(A+B):Nat) by omega] at z
    exact ⟨y,s,t,r,z⟩
  by_cases h' : x≤(a+b:Nat)
  · obtain ⟨y,s,t⟩ := shortInterval m (x-a)
    have r := ahead s l (by omega)
    have z := behind t l (by omega)
    rw [show x-a+a=x by omega] at r
    rw [show x-a-b=x-(a+b:Nat) by omega,show y-B=y+A-(A+B:Nat) by omega] at t
    rw [show x-a-b-a=x-(a+(a+b):Nat) by omega,show y-B-A=y+A-(A+(A+B):Nat) by omega] at z
    exact ⟨y+A,r,by rwa [show y+A-A=y by omega],t,z⟩
  obtain ⟨y,s,t⟩ := shortInterval l (x-(a+b:Nat))
  have r := ahead s (l.sum m) (by omega)
  have z := ahead s m (by omega)
  rw [show x-(a+b:Nat)+(a+b:Nat)=x by omega] at r
  rw [show x-(a+b:Nat)+b=x-a by omega,show y+B=y+(A+B:Nat)-A by omega] at z
  rw [show x-(a+b:Nat)-a=x-(a+(a+b):Nat) by omega,
      show y-A=y+(A+B:Nat)-(A+(A+B):Nat) by omega] at t
  exact ⟨y+(A+B:Nat),r,z,by rwa [show y+(A+B:Nat)-(A+B:Nat)=y by omega],t⟩

structure Middle (u d U D : Nat) (x y : Int) : Prop where
  left : Close u U
  gap : Close d D
  diff : Same 78 ((u:Int)-d) ((U:Int)-D)
  far : Same 39 (x+u) (y+U)
  mid : Same 39 x y
  first : Same 39 (x-u) (y-U)
  second : Same 39 (x-d) (y-D)
  endpt : Same 39 (x-u-d) (y-U-D)

theorem middlePair (l : Close a A) (m : Close b B) (x : Int) :
    ∃ y, Middle a (a+b) A (A+B) x y ∧ Middle (a+b) a (A+B) A x y := by
  have r := l.sum m
  have ha : Same 78 ((a:Int)-(a+b:Nat)) ((A:Int)-(A+B:Nat)) := by
    have := m.1
    unfold Same
    omega
  have hb : Same 78 (((a+b:Nat):Int)-a) (((A+B:Nat):Int)-A) := by
    have := m.1
    unfold Same
    omega
  suffices z : ∃ y, Same 39 x y ∧ Same 39 (x-a) (y-A) ∧
      Same 39 (x-(a+b:Nat)) (y-(A+B:Nat)) ∧
      Same 39 (x-a-(a+b:Nat)) (y-A-(A+B:Nat)) ∧
      Same 39 (x+a) (y+A) ∧ Same 39 (x+(a+b:Nat)) (y+(A+B:Nat)) by
    obtain ⟨y,s,t,u,v,q,w⟩ := z
    refine ⟨y,⟨l,r,ha,q,s,t,u,v⟩,⟨r,l,hb,w,s,u,t,?_⟩⟩
    rwa [show x-(a+b:Nat)-a=x-a-(a+b:Nat) by omega,show y-(A+B:Nat)-A=y-A-(A+B:Nat) by omega]
  by_cases neg : x<0
  · obtain ⟨y,s,t,u,_⟩ := centeredPoints l m (-x)
    have s' : Same 39 x (-y) := by simpa using s.minus
    have t' := behind s' l (by omega)
    refine ⟨-y,s',t',behind s' r (by omega),behind t' r (by omega),?_,?_⟩
    · have h := t.minus
      rwa [show -(-x-a)=x+a by omega,show -(y-A)= -y+A by omega] at h
    · have h := u.minus
      rwa [show -(-x-(a+b:Nat))=x+(a+b:Nat) by omega,show -(y-(A+B:Nat))= -y+(A+B:Nat) by omega] at h
  obtain ⟨y,s,t,u,v⟩ := centeredPoints l m x
  refine ⟨y,s,t,u,?_,ahead s l (by omega),ahead s r (by omega)⟩
  rwa [show x-a-(a+b:Nat)=x-(a+(a+b):Nat) by omega,show y-A-(A+B:Nat)=y-(A+(A+B):Nat) by omega]


theorem Close.peer (p : Close u U) : Peer u U := by
  unfold Peer clip
  unfold Close at p
  split <;> split <;> omega

def Window (x y : Int) := Same 39 (x-11) (y-11)

theorem Window.offset (s : Window x y) (h : -26 ≤ z ∧ z ≤ 4) :
    Same 24 (x+z) (y+z) := by
  unfold Window Same at *
  omega

theorem Window.reverse (s : Window x y) (h : -4 ≤ z ∧ z ≤ 4) :
    Same 24 (-x+z) (-y+z) := by
  unfold Window Same at *
  omega

structure Screen (u d U D : Nat) (x y : Int) : Prop where
  left : Close u U
  gap : Close d D
  diff : Same 78 ((u:Int)-d) ((U:Int)-D)
  far : Window (x+u) (y+U)
  mid : Window x y
  first : Window (x-u) (y-U)
  second : Window (x-d) (y-D)
  endpt : Window (x-u-d) (y-U-D)


theorem shifted (m : Middle u d U D (x-11) y) : Screen u d U D x (y+11) := by
  refine ⟨m.left,m.gap,m.diff,?_,?_,?_,?_,?_⟩ <;> unfold Window
  · rw [show x+u-11=x-11+u by omega,show y+11+U-11=y+U by omega]
    exact m.far
  · rw [show y+11-11=y by omega]
    exact m.mid
  · rw [show x-u-11=x-11-u by omega,show y+11-U-11=y-U by omega]
    exact m.first
  · rw [show x-d-11=x-11-d by omega,show y+11-D-11=y-D by omega]
    exact m.second
  · rw [show x-u-d-11=x-11-u-d by omega,show y+11-U-D-11=y-U-D by omega]
    exact m.endpt

def Bounds (u d : Nat) : Prop := (u≤79 ∨ d≤79) ∧ u≤d+79 ∧ d≤u+79

theorem squeeze (u d : Nat) (x : Int) : ∃ U D y, Bounds U D ∧ Screen u d U D x y := by
  by_cases le : u≤d
  · obtain ⟨l,hl⟩ := Close.compact u
    obtain ⟨m,hm⟩ := Close.compact (d-u)
    obtain ⟨y,s,_⟩ := middlePair l m (x-11)
    rw [show u+(d-u)=d by omega] at s
    exact ⟨_,_,_,by unfold Bounds; omega,shifted s⟩
  obtain ⟨l,hl⟩ := Close.compact d
  obtain ⟨m,hm⟩ := Close.compact (u-d)
  obtain ⟨y,_,s⟩ := middlePair l m (x-11)
  rw [show d+(u-d)=u by omega] at s
  exact ⟨_,_,_,by unfold Bounds; omega,shifted s⟩

variable {c t k q : Nat} {tail : Bool} {f : Book} {l : Nat}

theorem Screen.row (h : Screen u d U D x y) :
    NearRow u d U D (x+u) (y+U) := by
  refine ⟨h.left.peer,h.gap.peer,?_,?_,?_,?_⟩
  · simpa using h.far.offset (z:=0) (by omega)
  · simpa using h.mid.offset (z:=0) (by omega)
  · simpa using h.second.offset (z:=0) (by omega)
  · rw [show x+u-u-d-u=x-u-d by omega,show y+U-U-D-U=y-U-D by omega]
    simpa using h.endpt.offset (z:=0) (by omega)

theorem Screen.back (h : Screen u d U D x y) (e : Int) (small : -4 ≤ e ∧ e ≤ 4) :
    NearRow u d U D ((u:Int)+d-x+e) ((U:Int)+D-y+e) := by
  refine ⟨h.left.peer,h.gap.peer,?_,?_,?_,?_⟩
  · rw [show (u:Int)+d-x+e= -(x-u-d)+e by omega,show (U:Int)+D-y+e= -(y-U-D)+e by omega]
    exact h.endpt.reverse small
  · rw [show (u:Int)+d-x+e-u= -(x-d)+e by omega,show (U:Int)+D-y+e-U= -(y-D)+e by omega]
    exact h.second.reverse small
  · rw [show (u:Int)+d-x+e-u-d= -x+e by omega,show (U:Int)+D-y+e-U-D= -y+e by omega]
    exact h.mid.reverse small
  · rw [show (u:Int)+d-x+e-u-d-u= -(x+u)+e by omega,show (U:Int)+D-y+e-U-D-U= -(y+U)+e by omega]
    exact h.far.reverse small

theorem Screen.short (h : Screen u d U D x y) (small : c<26) :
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

theorem Screen.use (h : Screen u d U D x y) (small : c<26) : c<d ↔ c<D := by
  have := h.gap.1
  omega

theorem Screen.wide (h : Screen u d U D x y) (small : c<26) (cd : c<d) :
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

theorem Screen.shortRev (h : Screen u d U D x y) (small : c<26) (cd : c<d) :
    Similar c u c U ((u:Int)+d-x-(u+d-c:Nat)) ((U:Int)+D-y-(U+D-c:Nat)) := by
  have cD := (h.use small).mp cd
  have t := (h.short small).rev.flip
  rwa [show (u:Int)+c-(x+u)=(u:Int)+d-x-(u+d-c:Nat) by omega,
        show (U:Int)+c-(y+U)=(U:Int)+D-y-(U+D-c:Nat) by omega] at t

theorem Screen.wideRev (h : Screen u d U D x y) (small : c<26) (cd : c<d) :
    Similar u (d-c-1) U (D-c-1) ((u:Int)+d-x) ((U:Int)+D-y) := by
  have cD := (h.use small).mp cd
  have t := (h.wide small cd).rev
  rwa [show (u:Int)+(d-c-1:Nat)-(x+u-(u+c+1:Nat))=(u:Int)+d-x by omega,
        show (U:Int)+(D-c-1:Nat)-(y+U-(U+c+1:Nat))=(U:Int)+D-y by omega] at t

theorem Screen.matchCut (h : Screen u d U D x y) (lt : c<26) :
    MatchCode (cutCode (expandRow f) q t u d tail k c)
      (cutCode (expandRow f) q t U D tail k c) (pivot u d tail x) (pivot U D tail y) := by
  unfold cutCode pivot
  simp only [h.use lt]
  by_cases cd : c<D
  · rw [ite_eq_left cd,ite_eq_left cd]
    have ud := (h.use lt).mpr cd
    have := h.left.1
    have := h.gap.1
    cases tail
    · simp only [Bool.false_eq_true,↓reduceIte]
      simp only [show (t=2 ∧ u+(d-c-1)<2) ↔ (t=2 ∧ U+(D-c-1)<2) by omega]
      split
      · exact .zero
      · exact (h.short lt).matchCode.spliceAB (h.wide lt ud).matchCode
    · simp only [↓reduceIte]
      simp only [show (t=2 ∧ u+c<2) ↔ (t=2 ∧ U+c<2) by omega]
      split
      · exact .zero
      · exact (h.wideRev lt ud).matchCode.spliceAB (h.shortRev lt ud).matchCode
  · rw [ite_eq_right cd,ite_eq_right cd]
    exact .zero

theorem Screen.matchOffers (h : Screen u d U D x y) (lt : l≤26) :
    MatchCode (offers (expandRow f) q t u d tail k l)
      (offers (expandRow f) q t U D tail k l) (pivot u d tail x) (pivot U D tail y) := by
  induction l with
  | zero => exact .zero
  | succ l ih =>
    rw [offers,offers]
    exact (h.matchCut (by omega)).mixAB (ih (by omega))

theorem Screen.large (h : Screen u d U D x y) (big : 46<u ∨ 46<d) :
    46<U ∨ 46<D := by
  have := h.left.1
  have := h.gap.1
  omega

theorem Screen.request (h : Screen u d U D x y) (ok : Allowed q t k) (r : Bool) :
    MatchCode (expandRow f q t u d r k) (expandRow f q t U D r k)
      (coord q t u d r k x) (coord q t U D r k y) := by
  refine ⟨expand_nonzero f h.left.peer h.gap.peer,expand_hit _ ?_⟩
  unfold Allowed at ok
  unfold coord
  split
  · split
    · exact h.back _ (by omega)
    split
    · exact h.row
    · simpa only [Int.add_zero] using h.back 0 (by omega)
  · exact h.row

theorem Screen.payment (h : Screen u d U D x y) (ok : Allowed q t k) (big : 46<u ∨ 46<d) (r : Bool) :
    MatchCode (paid (expandRow f) q t u d r k) (paid (expandRow f) q t U D r k)
      (coord q t u d r k x) (coord q t U D r k y) := by
  have big' := h.large big
  unfold coord paid
  split
  · split
    · have eq : aligned u (flipKey q k)=aligned U (flipKey q k) := by
        have := h.left.1
        unfold aligned
        split <;> (try split) <;> simp only [decide_eq_decide] <;> first | rfl | omega
      simp only [eq]
      split
      · have m := h.matchOffers (f:=f) (t:=0) (k:=flipKey q k) (tail:=false) (q:=q)
          (l:=26) (by decide)
        constructor
        · rw [flip_present,flip_present,m.avail]
        · unfold Allowed at ok
          rw [flip_hit,flip_hit,
            show ((2*u+d-q:Nat):Int)-1-(u+d-x+(-1-(q:Int)))=x+u by omega,
            show ((2*U+D-q:Nat):Int)-1-(U+D-y+(-1-(q:Int)))=y+U by omega]
          exact and_congr (h.back (-1-(q:Int)) (by omega)).start.nonneg m.hit
      · exact .zero
    split
    · exact h.matchOffers (tail:=false) (by decide)
    · exact h.matchOffers (tail:=true) (by decide)
  · exact h.matchOffers (tail:=false) (by decide)


def Reduced (f : Book) (q : Nat) :=
  ∀ t u d r k, Bounds u d → 46<u ∨ 46<d → Allowed q t k →
    fits (expandRow f q t u d r k) (paid (expandRow f) q t u d r k) = true

theorem reduced_full (test : Reduced f q) : FiniteCuts f q := by
  intro t u d r k _ big ok
  apply fits_true.mpr
  intro nz
  constructor
  · obtain ⟨U,D,y,sample,frame⟩ := squeeze u d 0
    have m := frame.request (f:=f) ok r
    have sub := fits_true.mp (test t U D r k sample (frame.large big) ok)
    exact (frame.payment ok big r).avail.mpr (sub (m.avail.mp nz)).1
  intro z hz
  obtain ⟨x,rfl⟩ := coord_surj q t u d r k z
  obtain ⟨U,D,y,sample,frame⟩ := squeeze u d x
  have m := frame.request (f:=f) ok r
  have sub := fits_true.mp (test t U D r k sample (frame.large big) ok)
  exact (frame.payment ok big r).hit.mpr ((sub (m.avail.mp nz)).2 _ (m.hit.mp hz))

end Graham.Pent.CutProof
