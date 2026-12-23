import PentCutsMirror

/-! A hint selects up to four of the twenty-six allowed cuts per tag.
We only need inclusion in the full offer. -/
namespace Graham.Pent.CutProof

variable {q t u d n k w x y z c : Nat} {tail : Bool} {f : Book}

theorem trans (p : IsSub x y) (r : IsSub y z) : IsSub x z := by
  intro nz
  have a := p nz
  have b := r a.1
  exact ⟨b.1,fun i h => b.2 i (a.2 i h)⟩

theorem left : IsSub x (mix x y) :=
  fun hx => ⟨mix_present.mpr (.inl hx), fun _ h => mix_hit.mpr (.inl h)⟩
theorem right : IsSub y (mix x y) :=
  fun hy => ⟨mix_present.mpr (.inr hy), fun _ h => mix_hit.mpr (.inr h)⟩

theorem join (a : IsSub x z) (b : IsSub y z) : IsSub (mix x y) z := by
  intro nz
  have any := mix_present.mp nz
  refine ⟨any.elim (fun h => (a h).1) (fun h => (b h).1),?_⟩
  intro i h
  rcases mix_hit.mp h with l|r
  · exact (a l.1).2 i l
  · exact (b r.1).2 i r

theorem zero : IsSub 0 x := fun nz => (nz rfl).elim

theorem one (lt : c<n) :
    IsSub (cutCode f q t u d tail k c) (offers f q t u d tail k n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [offers]
    by_cases h : c=n
    · subst c
      exact left
    exact trans (ih (by omega)) right

def pick (f : Book) (q t u d : Nat) (tail : Bool) (k : Nat) : Nat → Nat → Nat
 | 0,_ => 0
 | l+1,w =>
   if w=0 then 0 else
   let c := (w &&& 31)-1
   let child := if c<26 then cutCode f q t u d tail k c else 0
   mix child (pick f q t u d tail k l (w >>> 5))

theorem pick_sub : IsSub (pick f q t u d tail k n w) (offers f q t u d tail k 26) := by
  induction n generalizing w with
  | zero => exact zero
  | succ n ih =>
    rw [pick]
    split
    · exact zero
    apply join _ ih
    split
    · exact one (by assumption)
    · exact zero

def chosen (f : Book) (q t u d : Nat) (tail : Bool) (k w : Nat) :=
  let slot := if tail then k+10 else k
  pick f q t u d tail k 4 ((w >>> (20*slot)) &&& 1048575)

def payment (f : Book) (q t u d : Nat) (r : Bool) (k w : Nat) :=
  if r then
    if t=0 then
      if aligned u (flipKey q k) then
        fast (2*u+d-q) (chosen f q 0 u d false (flipKey q k) w)
      else 0
    else if k=0 then chosen f q t u d false 0 w else chosen f q t u d true k w
  else chosen f q t u d false k w

theorem payment_sub (r : Bool) :
    IsSub (payment f q t u d r k w) (paid f q t u d r k) := by
  unfold payment paid
  split
  · split
    · split
      · exact fast_sub pick_sub
      · exact zero
    split <;> exact pick_sub
  · exact pick_sub

def check (f : Book) (q t u d w : Nat) : Bool :=
  let g := expandRow f
  allBelow (fun k =>
    fits (g q t u d false k) (payment g q t u d false k w) &&
    fits (g q t u d true k) (payment g q t u d true k w)) 10

def Valid (f : Book) (q t u d : Nat) : Prop :=
  ∀ r k, k<10 → fits (expandRow f q t u d r k) (paid (expandRow f) q t u d r k) = true

theorem check_ok (h : check f q t u d w = true) : Valid f q t u d := by
  intro r k hk
  have both := Bool.and_eq_true _ _ ▸ all_ok h k hk
  cases r
  · exact fits_true.mpr (trans (fits_true.mp both.1) (payment_sub _))
  · exact fits_true.mpr (trans (fits_true.mp both.2) (payment_sub _))

def batch (f : Book) (q t u start : Nat) : Nat → List Nat → Bool
 | 0,_ => true
 | _+1,[] => false
 | l+1,w::ws => check f q t u (start+l) w && batch f q t u start l ws

def ValidSpan (f : Book) (q t u start len : Nat) : Prop :=
  ∀ d, start ≤ d → d < start+len → Valid f q t u d

theorem batch_ok {start len : Nat} (hints : List Nat)
    (h : batch f q t u start len hints = true) : ValidSpan f q t u start len := by
  induction len generalizing hints with
  | zero => intro d lo hi; omega
  | succ l ih =>
    cases hints with
    | nil => contradiction
    | cons w ws =>
      rw [batch,Bool.and_eq_true] at h
      intro d lo hi
      by_cases last : d = start+l
      · subst d
        exact check_ok h.1
      · exact ih ws h.2 d lo (by omega)

theorem span_join {start len more : Nat} (h : ValidSpan f q t u start len)
    (p : ValidSpan f q t u (start+len) more) : ValidSpan f q t u start (len+more) := by
  intro d lo hi
  by_cases cut : d<start+len
  · exact h d lo cut
  · exact p d (by omega) (by omega)

end Graham.Pent.CutProof
