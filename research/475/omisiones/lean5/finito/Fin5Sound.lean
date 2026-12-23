import Fin5Words

/-! A successful kernel reduction of the wide checker certifies each
individual row and the strictly increasing order of their packed keys. -/
namespace Graham.Fin5.Wide

def Checks (p n data low high pending : Nat) : Prop :=
  let u := repeatOne n
  let C := columns n data
  let raw := rawMask n C
  let V := values p n C
  let key := keyOf p n V
  basic u (p*u) C.x C.s C.g C.t = u ∧
  gate p u C.x C.s C.g C.q C.minus ||| raw = u ∧
  raw &&& ordered n V = raw ∧
  raw &&& (u ^^^ isPaired u (p*u) V.a V.b V.c V.d V.e) = pending ∧
  scalarNormal p u key = u ∧ strict n key low = u ∧ key >>> (40*(n-1)) = high

private theorem early (a b : Nat) (c : Bool) :
    (if a != b then false else c) = true ↔ a=b ∧ c=true := by
  by_cases e : a=b <;> simp [e]

variable {p n data low high pending : Nat}

set_option maxHeartbeats 800000 in
theorem earlyChecks (e : accepted p n data low high pending = true) :
    Checks p n data low high pending := by
  simp only [accepted,early,Bool.and_eq_true,beq_iff_eq,and_assoc] at e
  exact e

structure Certified (p n data low high pending : Nat) : Prop where
  basic : ∀ i, i<n → (lane data i).basic p
  pass : ∀ i, i<n → (lane data i).q ≠ 0 →
    Gate p (lane data i).q (lane data i).x (lane data i).s (lane data i).g (lane data i).neg
  incr : ∀ i, i<n → (lane data i).q = 0 → (row p data i).incr
  cover : ∀ i, i<n → (lane data i).q = 0 →
    (row p data i).paired p ∨ digit i pending = 1
  normal : ∀ i, i<n → (score p (row p data i)).normal p
  increasing : ∀ i, i<n → before low (rowKey p data) i < rowKey p data i
  last : rowKey p data (n-1) = high

set_option maxHeartbeats 800000 in
theorem accepted_sound (h : Size p) (hn : 0 < n) (hl : low ≤ keyMax) (hh : high ≤ keyMax)
    (e : accepted p n data low high pending = true) :
    Certified p n data low high pending := by
  have E := earlyChecks e
  unfold Checks at E
  dsimp only at E
  obtain ⟨b,g,o,w,s,t,l⟩ := E
  have r := cRep n data
  have B := (r.basicFlag h).of_all b
  have V := r.valueRep h B
  have K := V.keyRep h
  have R := r.rawFlag
  refine ⟨B,?_,?_,?_,(normalFlag h K (fun i _ => score_valid h.pos _)).of_all s,
    (strictFlag K hn hl).of_all t,lastEq K hn hh l⟩
  · intro i hi nz
    have X := (B i hi).1
    exact pass_gate (Nat.pos_of_ne_zero X) (((r.passFlag h).of_all g i hi).resolve_right nz)
  · intro i hi z
    exact ((((R.and V.orderedFlag).read i hi).mp
      (by rw [o];exact (R.read _ hi).mpr z))).2
  · intro i hi z
    by_cases q : (row p data i).paired p
    · exact Or.inl q
    · exact Or.inr (by rw [←w];exact ((R.and (V.pairedFlag h).not).read i hi).mpr ⟨z,q⟩)

#print axioms accepted_sound

end Graham.Fin5.Wide
