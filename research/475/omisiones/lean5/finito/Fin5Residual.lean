import Fin5Sound
import Fin5Orbit

/-! The exact fallbacks are checked by the existing packed witness verifier.
Untrusted witness indices only contribute a bit when their order passes. -/
namespace Graham.Fin5.Wide

def Five.list (v : Five) : List Nat := [v.a,v.b,v.c,v.d,v.e]

def Five.ints (v : Five) : List Int := v.list.map Int.ofNat

def fallback (p data : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i,t)::ts =>
    (if packed p ((lane data i).raw p).list t then 2^(40*i) else 0) ||| fallback p data ts

variable {p n data low high pending i : Nat} {ts : List (Nat × Nat)} {v : Five}

theorem bitWitness (e : (fallback p data ts).testBit (40*i) = true) :
    ∃ t, packed p ((lane data i).raw p).list t = true := by
  induction ts with
  | nil => simp [fallback] at e
  | cons pair ts ih =>
    obtain ⟨j,t⟩ := pair
    rw [fallback,Nat.testBit_or,Bool.or_eq_true] at e
    rcases e with e|e
    · split at e
      · rename_i h
        rw [Nat.testBit_two_pow] at e
        have eq := of_decide_eq_true e
        have j0 : j=i := by omega
        exact ⟨t,j0 ▸ h⟩
      · simp at e
    · exact ih e

theorem fallback_ok (e : digit i (fallback p data ts) = 1) :
    ∃ t, packed p ((lane data i).raw p).list t = true := by
  have E := congrArg (fun x : Nat => x.testBit 0) e
  simp only [dig_bit,Nat.add_zero] at E
  exact bitWitness E

theorem Five.canonical (h : v.incr) (lo : 0 < v.a) (hi : v.e < p) :
    Canonical p v.ints := by
  unfold Five.incr at h
  constructor
  · simp [Five.ints,Five.list]
    omega
  · intro x hx
    simp [Five.ints,Five.list] at hx
    omega

private theorem pairAny {L : List Nat} {a b p : Nat} (ha : a ∈ L) (hb : b ∈ L) (e : a+b=p) :
    L.any (fun x => L.contains (p-x)) = true := by
  exact List.any_eq_true.mpr ⟨a,ha,List.contains_iff_mem.mpr
    (by change p-a ∈ L;rw [show p-a=b by omega];exact hb)⟩

theorem Five.pair_ok (h : v.paired p) (pr : IsPrime p) (can : Canonical p v.ints) :
    GrahamFor p v.ints := by
  apply four_loose pr can
  apply Fin5.pair_ok (V:=v.list) can rfl
  rcases h with e|e|e|e|e|e|e|e|e|e <;> exact pairAny (by simp [list]) (by simp [list]) e

theorem Certified.raw_ok (cert : Certified p n data low high (fallback p data ts))
    (h : Size p) (pr : IsPrime p) (hi : i<n) (q : (lane data i).q=0) :
    GrahamFor p (row p data i).ints := by
  have e : row p data i = (lane data i).raw p := by simp only [row,Code.point,q,↓reduceIte]
  have can : Canonical p (row p data i).ints := by
    apply Five.canonical (cert.incr i hi q)
    · rw [e];exact Nat.pos_of_ne_zero (cert.basic i hi).1
    · rw [e];exact Nat.mod_lt _ h.pos
  rcases cert.cover i hi q with pair|w
  · exact Five.pair_ok pair pr can
  · obtain ⟨t,T⟩ := fallback_ok w
    rw [←e] at T
    exact packed_ok (Nat.le_trans (by decide) h.lo) can rfl T

end Graham.Fin5.Wide
