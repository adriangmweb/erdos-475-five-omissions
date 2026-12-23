import PentBridge

/-! The right block may miss a single arbitrary vertex. Its edge
indices, together with the missing one N-q, cover exactly [0,N).
The bare existence statement below can therefore accommodate more
witnesses than any prescribed formula for its final vertex. -/

namespace Graham.Pent
open Mirror

variable {a b c d n m q i h v k : Nat} {e f l : List Nat}

def Tile (q n a b : Nat) (e : List Nat) :=
  ∃ v, Cable a b v e ∧ v.Nodup ∧ (∀ x ∈ v, x ≤ n) ∧ ((n-q)::e).Perm (List.range n) ∧ q ≤ n

theorem Tile.route (t : Tile q n a b e) : Route n q e := by
  obtain ⟨v,p,u,r,s,k⟩ := t
  exact ⟨⟨a,b,v,p,u,r⟩,s,k⟩

theorem Tile.turn (t : Tile q n a b e) : Tile q n b a e.reverse := by
  obtain ⟨v,p,u,r,s,k⟩ := t
  refine ⟨_,p.turn,(List.reverse_perm _).nodup_iff.mpr u,?_,?_,k⟩
  · intro j hj
    exact r _ (List.mem_reverse.mp hj)
  · exact ((List.reverse_perm _).cons _).trans s

theorem Block.tile (h : Block a b e) : Tile 1 (a+b+1) a b e := by
  obtain ⟨v,cl,vl,el⟩ := h
  refine ⟨v,cl,vl.nodup_iff.mpr List.nodup_range,?_,?_,by omega⟩
  · intro j hj
    exact Nat.le_of_lt (List.mem_range.mp (vl.mem_iff.mp hj))
  · rw [List.range_succ,Nat.add_sub_cancel]
    exact (el.cons _).trans (List.perm_append_comm (l₁:=[a+b]))

/-- The connecting edge has index a+b. -/
theorem Block.tileJoin (s : Block a b e) (t : Tile q n a c f) :
    Tile q (a+b+1+n) a (c+(a+b+1)) (e ++ (a+b) :: f.map (·+(a+b+1))) := by
  obtain ⟨u,left,lu,le⟩ := s
  obtain ⟨w,right,rw',range,rf,lt⟩ := t
  have join := left.cat (i:=a+b) (by omega : b+(a+(a+b+1)) = _) (right.offset (a+b+1))
  refine ⟨_,join,?_,?_,?_,by omega⟩
  · rw [List.nodup_append]
    refine ⟨lu.nodup_iff.mpr List.nodup_range,map_injective rw' ?_,?_⟩
    · intro x _ y _ eq; omega
    · intro x hx y hy eq
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
      have := List.mem_range.mp (lu.mem_iff.mp hx)
      omega
  · intro x hx
    rcases List.mem_append.mp hx with l|r
    · have := List.mem_range.mp (lu.mem_iff.mp l)
      omega
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp r
      have := range z hz
      omega
  · have l := le.append_right [a+b]
    rw [←List.range_succ] at l
    have r := rf.map (·+(a+b+1))
    rw [List.map_cons,move_range,show n-q+(a+b+1)=a+b+1+n-q by omega] at r
    have z := l.append r
    rw [join_range] at z
    apply List.Perm.trans _ z
    simpa only [List.append_assoc,List.singleton_append] using
      (List.perm_middle (a:=a+b+1+n-q) (l₁:=e++[a+b]) (l₂:=f.map (·+(a+b+1)))).symm

def Starts (i : Nat) (l : List Nat) := ∃ t, l=i::t

theorem Starts.run (s : Starts h e) (u : Nat) (f : List Nat) :
    Adj h u (e.reverse ++ u::f) := by
  obtain ⟨t,rfl⟩ := s
  exact Or.inl ⟨t.reverse,f,by simp⟩

theorem joined_route
    {g s x : Nat} (front : Block a b e) (back : Tile q (s-1) b c f)
    (len : n=a+b+1+(s-1)) (pos : 1 ≤ s) (head : Starts h e)
    (anchor : Adj i k f)
    (ask : Adj (n-x) (n-(x+q)) e ∨
       (x+q<s ∧ Adj (s-1-x) (s-1-(x+q)) f))
    (ix : n-g=i+(a+b+1)) :
    ∃ l, Route n q l ∧ Adj (n-x) (n-(x+q)) l ∧ Adj h (n-s) l ∧ Adj (n-g) (k+(a+b+1)) l := by
  have full := (front.turn.tileJoin back).route
  rw [Nat.add_comm b a,←len] at full
  refine ⟨_,full,?_,?_,?_⟩
  · rcases ask with left|⟨lt,right⟩
    · exact left.turn.left _
    · have w := right.map (·+(a+b+1))
      rw [show s-1-x+(a+b+1)=n-x by omega,show s-1-(x+q)+(a+b+1)=n-(x+q) by omega] at w
      exact (w.right [a+b]).right e.reverse
  · rw [show n-s=a+b by omega]
    exact head.run _ _
  · rw [ix]
    exact ((anchor.map (·+(a+b+1))).right [a+b]).right e.reverse

#print axioms Block.tileJoin
#print axioms joined_route
end Graham.Pent
