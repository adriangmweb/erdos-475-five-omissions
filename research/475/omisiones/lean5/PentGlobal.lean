import PentMirrorCode

namespace Graham.Pent
variable {q t u d U D k : Nat} {f : Book} {x y : Int}

def coord (q t u d : Nat) (r : Bool) (k : Nat) (x : Int) :=
  if r then
    if t=0 then (u:Int)+d-x+(-1-(q:Int))
    else if k=0 then x+u else (u:Int)+d-x
  else x+u

theorem coord_surj (q t u d : Nat) (r : Bool) (k : Nat) (z : Int) :
    ∃ x, coord q t u d r k x = z := by
  by_cases rev : r=true
  · by_cases plain : t=0
    · exact ⟨(u:Int)+d-1-q-z,by simp [coord,rev,plain]; omega⟩
    by_cases free : k=0
    · exact ⟨z-u,by simp [coord,rev,plain,free]⟩
    · exact ⟨(u:Int)+d-z,by simp [coord,rev,plain,free]; omega⟩
  · exact ⟨z-u,by simp [coord,rev]⟩

theorem Frame.large (h : Frame u d U D x y) (big : 46<u ∨ 46<d) :
    46<U ∨ 46<D := by
  have := h.left.1
  have := h.gap.1
  omega

theorem Frame.request (h : Frame u d U D x y) (ok : Allowed q t k) (r : Bool) :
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

theorem Frame.payment (h : Frame u d U D x y) (ok : Allowed q t k) (big : 46<u ∨ 46<d) (r : Bool) :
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

/-- A finite family of inclusions of bit sets. -/
def FiniteCuts (f : Book) (q : Nat) :=
  ∀ t u d r k, Sample u d → 46<u ∨ 46<d → Allowed q t k →
    fits (expandRow f q t u d r k) (paid (expandRow f) q t u d r k) = true

theorem FiniteCuts.extend (test : FiniteCuts f q)
    (ok : Allowed q t k) (big : 46<u ∨ 46<d) (r : Bool) :
    IsSub (expandRow f q t u d r k) (paid (expandRow f) q t u d r k) := by
  intro nz
  constructor
  · obtain ⟨U,D,y,sample,frame⟩ := sample_frame u d 0
    have m := frame.request (f:=f) ok r
    have sub := fits_true.mp (test t U D r k sample (frame.large big) ok)
    exact (frame.payment ok big r).avail.mpr (sub (m.avail.mp nz)).1
  intro z hz
  obtain ⟨x,rfl⟩ := coord_surj q t u d r k z
  obtain ⟨U,D,y,sample,frame⟩ := sample_frame u d x
  have m := frame.request (f:=f) ok r
  have sub := fits_true.mp (test t U D r k sample (frame.large big) ok)
  exact (frame.payment ok big r).hit.mpr ((sub (m.avail.mp nz)).2 _ (m.hit.mp hz))

theorem FiniteCuts.induct (test : FiniteCuts f q) (base : SoundBook f)
    (t u d : Nat) (r : Bool) (k : Nat) (ok : Allowed q t k) :
    RowOK q t u d r k (expandRow f q t u d r k) := by
  suffices z : ∀ n : Nat, ready (expandRow f) q n from
    z (span t u d+1) t u d r k ok (by omega)
  intro n
  induction n with
  | zero => intro t u d r k _ bad; omega
  | succ n ih =>
    intro T a b R K valid lt
    by_cases big : 46<a ∨ 46<b
    · have x : ready (expandRow f) q (span T a b) := by
        intro T' a' b' R' K' ok' l
        exact ih T' a' b' R' K' ok' (by omega)
      exact (x.pay valid R).shrink (test.extend valid big R)
    exact expand_small base (by omega) (by omega)

#print axioms FiniteCuts.induct
end Graham.Pent
