import PentGoal
namespace Graham.Pent

variable {q t n m a b c i j mask x y : Nat} {tag key : Tag} {e f : List Nat}

def Tag.move (l : Nat) : Tag → Tag
  | .free => .free
  | .near i => .near (i+l)
  | .first i => .first (i+l)

def Tag.both : Tag → Bool
  | .first _ => false
  | _ => true

theorem Shape.back (s : Shape t n a b e) : Shape t n b a e.reverse := by
  by_cases z : t=0
  · simp only [Shape,z,↓reduceIte] at s ⊢
    exact ⟨by omega,s.2.turn⟩
  · simp only [Shape,z,↓reduceIte] at s ⊢
    exact s.turn

theorem Shape.glue (s : Shape 0 n a b e) (r : Shape t m a c f) :
    Shape t (n+m) a (c+n) (e ++ (a+b)::f.map (·+n)) := by
  obtain ⟨rfl,h⟩ := show n=a+b+1 ∧ Block a b e from s
  by_cases z : t=0
  · simp only [Shape,z,↓reduceIte] at r ⊢
    exact ⟨by omega,by rw [show c+(a+b+1)=a+b+c+1 by omega]; exact h.join r.2⟩
  · simp only [Shape,z,↓reduceIte] at r ⊢
    exact h.tileJoin r

theorem Mark.turn (h : Mark q tag e) (u : tag.both = true) : Mark q tag e.reverse := by
  cases tag with
  | free => trivial
  | near i => exact Adj.turn h
  | first i => contradiction

theorem Mark.keep (h : Mark q tag e) (f : List Nat) : Mark q tag (e++f) := by
  cases tag with
  | free => trivial
  | first i =>
    obtain ⟨w,rfl⟩ := show Starts i e from h
    exact ⟨w++f,rfl⟩
  | near i => exact Adj.left h _

theorem Mark.move (h : Mark q tag f) (u : tag.both = true) (l : Nat) (e : List Nat) :
    Mark q (tag.move l) (e++f.map (·+l)) := by
  cases tag with
  | free => trivial
  | first i => contradiction
  | near i =>
    change Adj (i+l) (i+l+q) _
    rw [show i+l+q=i+q+l by omega]
    exact ((Adj.map h (·+l)).right e)

theorem Covers.back (s : Covers q t n a b tag mask) (w : tag.both = true) :
    Covers q t n b a tag mask := by
  obtain ⟨⟨e,h,r⟩,s⟩ := s
  refine ⟨⟨_,h.back,r.turn w⟩,?_⟩
  intro i hi
  obtain ⟨f,hh,v,d⟩ := s i hi
  exact ⟨_,hh.back,v.turn w,d.turn⟩

theorem Covers.weak (s : Covers q t n a b tag mask) :
    Covers q t n a b .free mask := by
  obtain ⟨⟨e,h,_⟩,s⟩ := s
  refine ⟨⟨_,h,trivial⟩,?_⟩
  intro i hi
  obtain ⟨f,hh,_,d⟩ := s i hi
  exact ⟨_,hh,trivial,d⟩

theorem Covers.union (s : Covers q t n a b tag x) (r : Covers q t n a b tag y) :
    Covers q t n a b tag (x ||| y) := by
  refine ⟨s.1,?_⟩
  intro i hi
  rw [Nat.testBit_or,Bool.or_eq_true] at hi
  exact Or.elim hi (s.2 i) (r.2 i)

theorem Covers.less (s : Covers q t n a b tag x) (u : y &&& x = y) :
    Covers q t n a b tag y := by
  refine ⟨s.1,fun i hi => s.2 i ?_⟩
  have h := congrArg (fun z : Nat => z.testBit i) u
  change (y &&& x).testBit i = y.testBit i at h
  simpa only [Nat.testBit_and,hi,Bool.true_and] using h

theorem Covers.glue (s : Covers q 0 n a b tag x) (r : Covers q t m a c key y)
    (link : ∀ l w, Mark q tag l → Mark q key w →
      Mark q k (l++(a+b)::w.map (·+n))) :
    Covers q t (n+m) a (c+n) k (x ||| (y <<< n)) := by
  obtain ⟨⟨l,h,u⟩,s⟩ := s
  obtain ⟨⟨w,f,v⟩,r⟩ := r
  refine ⟨⟨_,h.glue f,link l w u v⟩,?_⟩
  intro i hi
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hi
  rcases hi with left|⟨le,right⟩
  · obtain ⟨z,tz,mz,adj⟩ := s i left
    exact ⟨_,tz.glue f,link z w mz v,adj.left _⟩
  · obtain ⟨z,tz,mz,adj⟩ := r _ right
    have d := adj.map (·+n)
    rw [show i-n+q+n=i+q by omega,show i-n+n=i by omega] at d
    exact ⟨_,h.glue tz,link l z u mz,(d.right [a+b]).right l⟩

theorem Covers.front (s : Covers q 0 n a b tag x) (r : Covers q t m a c .free y) :
    Covers q t (n+m) a (c+n) tag (x ||| (y <<< n)) :=
  s.glue r (fun _ _ h _ => h.keep _)

theorem Covers.tail (s : Covers q 0 n a b .free x) (r : Covers q t m c a key y)
    (w : key.both = true) :
    Covers q t (n+m) (c+n) a (key.move n) (x ||| (y <<< n)) := by
  have u : Covers q t (n+m) a (c+n) (key.move n) (x ||| (y <<< n)) := by
    apply s.glue (r.back w)
    intro l z _ h
    rw [←List.singleton_append (x:=a+b),←List.append_assoc]
    exact h.move w n _
  exact u.back (by cases key <;> exact w)

#print axioms Covers.front
#print axioms Covers.tail
end Graham.Pent
