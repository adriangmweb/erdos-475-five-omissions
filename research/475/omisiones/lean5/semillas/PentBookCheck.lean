import PentRule

namespace Graham.Pent.BookProof

variable {q t n u d start len : Nat} {B : Book} {T : Nat → Nat}

def domain (q t u d k : Nat) : Prop :=
  1 ≤ q ∧ q ≤ 3 ∧ (t=0 ∨ t=q ∧ 2≤q) ∧ u<49 ∧ d<49 ∧ k<10

instance (q t u d k : Nat) : Decidable (domain q t u d k) := by
  unfold domain
  infer_instance

/-- Each word holds seven distances. A distance has twenty fields of 144
bits, one for each orientation and tag. Out-of-domain lookups return zero. -/
def bookOf (T : Nat → Nat) : Book := fun q t u d r k =>
  if domain q t u d k then
    let family := if t=0 then q-1 else q+1
    let w := T ((family*49+u)*7+d/7)
    let off := (d%7*20+(if r then 10 else 0)+k)*144
    (w >>> off) &&& ((1 <<< 144)-1)
  else 0

def stepOK (B : Book) (q t u d : Nat) (r : Bool) (k : Nat) : Prop :=
  Earlier B q (span t u d) r → RowOK q t u d r k (B q t u d r k)

def runKeys (B : Book) (q t u d : Nat) (r : Bool) (w : Nat) (ws : List Nat) : Nat → Bool
 | 0 => true
 | k+1 => fits (B q t u d r k) (derive B q t u d r k w ws) && runKeys B q t u d r w ws k

theorem runKeys_ok {w : Nat} {ws : List Nat} {r : Bool}
    (h : runKeys B q t u d r w ws n = true) :
    ∀ k, k<n → stepOK B q t u d r k := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [runKeys,Bool.and_eq_true] at h
    intro k hk
    by_cases eq : k=n
    · subst k
      exact fun prev => fits_ok h.1 (derive_ok prev _ _ _)
    · exact ih h.2 k (by omega)

abbrev Hint := Nat × List Nat

def runCells (B : Book) (q t u : Nat) : Nat → Nat → List Hint → Bool
 | _,0,_ => true
 | _,_+1,[] => false
 | d,l+1,(w,ws)::s =>
   runKeys B q t u d false w ws 10 && runKeys B q t u d true w ws 10 &&
   runCells B q t u (d+1) l s

def ValidCells (B : Book) (q t u start len : Nat) : Prop :=
  ∀ d, start ≤ d → d < start+len → ∀ r k, k<10 → stepOK B q t u d r k

theorem run_ok (hints : List Hint) (h : runCells B q t u start len hints = true) :
    ValidCells B q t u start len := by
  induction len generalizing hints start with
  | zero => intro d h1 h2; omega
  | succ l ih =>
    cases hints with
    | nil => contradiction
    | cons hint tail =>
      obtain ⟨w,ws⟩ := hint
      simp only [runCells,Bool.and_eq_true] at h
      intro d lo hi r k hk
      by_cases eq : d=start
      · subst d
        cases r
        · exact runKeys_ok h.1.1 k hk
        · exact runKeys_ok h.1.2 k hk
      · exact ih tail h.2 d (by omega) (by omega) r k hk

theorem cells_join {m : Nat} (a : ValidCells B q t u start len)
    (b : ValidCells B q t u (start+len) m) : ValidCells B q t u start (len+m) := by
  intro d lo hi
  by_cases e : d<start+len
  · exact a d lo e
  · exact b d (by omega) (by omega)

def First (n : Nat) (P : Nat → Prop) : Prop := ∀ i, i<n → P i

theorem first0 {P : Nat → Prop} : First 0 P := by intro i hi; omega

theorem more {P : Nat → Prop} (prev : First n P) (next : P n) : First (n+1) P := by
  intro i hi
  by_cases eq : i = n
  · exact eq ▸ next
  · exact prev _ (by omega)

def Family (B : Book) (q t : Nat) : Prop :=
  First 49 (fun u => ValidCells B q t u 0 49)

theorem table_sound (h1 : Family (bookOf T) 1 0) (h2 : Family (bookOf T) 2 0)
    (h3 : Family (bookOf T) 3 0) (h4 : Family (bookOf T) 2 2) (h5 : Family (bookOf T) 3 3) :
    SoundBook (bookOf T) := by
  have one (q t u d : Nat) (r : Bool) (k : Nat) : stepOK (bookOf T) q t u d r k := by
    by_cases val : domain q t u d k
    · unfold domain at val
      have family : Family (bookOf T) q t := by
        have : (q=1 ∧ t=0) ∨ (q=2 ∧ t=0) ∨ (q=3 ∧ t=0) ∨
            (q=2 ∧ t=2) ∨ (q=3 ∧ t=3) := by omega
        rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact h1
        · exact h2
        · exact h3
        · exact h4
        · exact h5
      exact family u (by omega) d (by omega) (by omega) r k (by omega)
    · intro _
      rw [bookOf,ite_eq_right val]
      exact noneOK
  intro q
  suffices hh : ∀ l t u d r k, rank (span t u d) r = l →
      RowOK q t u d r k (bookOf T q t u d r k) from fun t u d r k => hh _ _ _ _ _ _ rfl
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro t u d r k eq
    apply one q t u d r k
    intro s a b v j smaller
    exact ih _ (by rw [←eq]; exact smaller) s a b v j rfl

end Graham.Pent.BookProof
