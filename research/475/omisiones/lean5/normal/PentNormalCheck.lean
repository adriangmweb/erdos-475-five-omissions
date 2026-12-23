import PentRawDefs
import PentFamily

namespace Graham.Pent.Meter.Normal

/-- An affine identity modulo the constant row. The integer scalar is
checked directly, even for witnesses that refer to forbidden forms. -/
def aff (u v : V5) (k : Int) : Bool :=
  k != 0 && k.natAbs ≤ 509 &&
    u.a-u.e == k*(v.a-v.e) && u.b-u.e == k*(v.b-v.e) &&
    u.c-u.e == k*(v.c-v.e) && u.d-u.e == k*(v.d-v.e)

/-- A tag consists of an index and three low bits for the signed multiplier.
Indices 0 through 24 refer to the forbidden list, then come the family rows. -/
def verifyRaw (q : Nat) (u : V5) (tag : Nat) : Bool :=
  let i := tag/8
  let k := ((tag%8:Nat):Int)-4
  if i < 25 then
    match forbidden[i]? with
    | none => false
    | some v => aff u v k
  else
    match family[i-25]? with
    | none => false
    | some r => enabled r q && aff u r.row k

def swap (flip : Bool) (x : V5) : V5 :=
  if flip then ⟨x.b,x.a,x.c,x.d,x.e⟩ else x

def sortRow (tag : Nat) (t : V5) : V5 :=
  turn (tag/24) (tag/4%6) (swap (tag/2%2 == 1) t)

def verifyType (r : Rule) (tag : Nat) : Bool :=
  r.i < 176 && aff r.row (sortRow tag (types[r.i]?.getD default))
    (if tag%2 == 0 then 1 else -1)

/-- The check traverses the actual list with exactly one witness per row. -/
def check {α : Type} (ok : α → Nat → Bool) : List α → List Nat → Bool
  | [], [] => true
  | x::xs, t::ts => ok x t && check ok xs ts
  | _, _ => false

theorem checked {α : Type} {ok : α → Nat → Bool} {xs : List α} {ts : List Nat} {x : α}
    (h : check ok xs ts = true) (mem : x ∈ xs) : ∃ t, ok x t = true := by
  induction xs generalizing ts with
  | nil => simp at mem
  | cons y ys ih =>
    cases ts with
    | nil => simp [check] at h
    | cons t ts =>
      rw [check,Bool.and_eq_true] at h
      rcases List.mem_cons.mp mem with rfl|rest
      · exact ⟨t,h.1⟩
      · exact ih h.2 rest

end Graham.Pent.Meter.Normal

