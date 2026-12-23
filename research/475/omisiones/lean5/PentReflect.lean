import PentMasks

namespace Graham.Pent
open Mirror

def mirrorBits : Nat → Nat → Nat
 | 0, _ => 0
 | k+1, x => (mirrorBits k x <<< 1) ||| ((x >>> k) &&& 1)

variable {a b k i j x n q : Nat} {e : List Nat} {tag : Tag}

theorem mirror_get (h : (mirrorBits k x).testBit i = true) :
    i < k ∧ x.testBit (k-1-i) = true := by
  induction k generalizing i with
  | zero => simp [mirrorBits] at h
  | succ k ih =>
    rw [mirrorBits,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,
      Nat.testBit_shiftRight,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      Bool.and_eq_true] at h
    rcases h with ⟨le,t⟩|⟨t,z⟩
    · obtain ⟨b,v⟩ := ih t
      exact ⟨by omega,by rwa [show k+1-1-i = k-1-(i-1) by omega]⟩
    · rw [show (1:Nat)=2^1-1 by rfl,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at z
      exact ⟨by omega,by rwa [show k+1-1-i = k+i by omega]⟩

def Tag.mirror (q n : Nat) : Tag → Tag
  | .free => .free
  | .first i => .first (n-2-i)
  | .near i => .near (n-2-q-i)

theorem Adj.member (adj : Adj i j e) : i ∈ e ∧ j ∈ e := by
  rcases adj with ⟨u,v,rfl⟩|⟨u,v,rfl⟩ <;> simp

theorem Mark.mirror (h : Mark q tag e) (ei : e.Perm (List.range (a+b))) :
    Mark q (tag.mirror q (a+b+1)) (e.map (a+b-1-·)) := by
  cases tag with
  | free => trivial
  | first i =>
    obtain ⟨u,rfl⟩ := show Starts i e from h
    exact ⟨_,by rw [List.map_cons,show a+b+1-2-i=a+b-1-i by omega]⟩
  | near i =>
    have j : Adj i (i+q) e := h
    have d := List.mem_range.mp (ei.mem_iff.mp j.member.2)
    change Adj (a+b+1-2-q-i) (a+b+1-2-q-i+q) _
    rw [show a+b+1-2-q-i+q=a+b-1-i by omega,
        show a+b+1-2-q-i=a+b-1-(i+q) by omega]
    exact (j.map (a+b-1-·)).swap

theorem mirror_shape (h : Shape 0 n a b e) (m : Mark q tag e) :
    Shape 0 n b a (e.map (a+b-1-·)) ∧ Mark q (tag.mirror q n) (e.map (a+b-1-·)) := by
  obtain ⟨rfl,s⟩ := show n=a+b+1 ∧ Block a b e from h
  have t := s.reflect
  obtain ⟨_,_,_,ei⟩ := s
  exact ⟨show a+b+1=b+a+1 ∧ Block _ _ _ from ⟨by omega,t⟩,m.mirror ei⟩

theorem Covers.reflect (s : Covers q 0 n a b tag x) :
    Covers q 0 n b a (tag.mirror q n) (mirrorBits (n-1-q) x) := by
  obtain ⟨⟨e,h,m⟩,s⟩ := s
  refine ⟨⟨_,mirror_shape h m⟩,?_⟩
  intro i hi
  obtain ⟨lt,u⟩ := mirror_get hi
  obtain ⟨l,t,r,v⟩ := s _ u
  have sz := (show n=a+b+1 ∧ Block a b e from h).1
  have d := (v.map (a+b-1-·)).swap
  rw [show a+b-1-(n-1-q-1-i+q)=i by omega,show a+b-1-(n-1-q-1-i)=i+q by omega] at d
  exact ⟨_,(mirror_shape t r).1,(mirror_shape t r).2,d⟩

#print axioms Covers.reflect
end Graham.Pent
