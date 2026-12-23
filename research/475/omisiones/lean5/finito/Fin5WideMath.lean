import Fin5Lanes

namespace Graham.Fin5.Wide

variable {p n x y b c : Nat} {f g : Nat → Nat}

structure Size (p : Nat) : Prop where
  lo : 128 ≤ p
  hi : p ≤ 511

theorem Size.pos (h : Size p) : 0 < p := Nat.lt_of_lt_of_le (by decide) h.lo
theorem Size.m (h : Size p) (n : Nat) :
    Rep n (p * repeatOne n) 511 (fun _ => p) :=
  (constant n p (Nat.lt_of_le_of_lt h.hi (by decide))).widen h.hi

theorem Rep.part (X : Rep n x 511 f) (Y : Rep n y 511 g) (j : Nat) (fit : j ≤ 8 := by decide) :
    Rep n (part (repeatOne n) x y j) (511*2^j)
      (fun i => f i * (2^j * ((g i >>> j)%2))) := by
  have K := (bitSlice n y j (by omega)).times (2^40-1)
  have A := X.shl j (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (n:=2) (by decide) fit)) (by decide))
  unfold Wide.part
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩
  · have s : f i * 2^j < 2^40 := by rw [←A.read i hi]; exact dig_small _ _
    rw [dig_and,A.read i hi,K.read i hi,Y.read i hi]
    have h := Nat.mod_lt (g i >>> j) (show 0<2 by decide)
    rcases (show (g i >>> j)%2 = 0 ∨ (g i >>> j)%2 = 1 by omega) with z|z
    · rw [z,Nat.zero_mul,Nat.and_zero,Nat.mul_zero,Nat.mul_zero]
    · rw [z,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt s,Nat.mul_one]
  · rw [dig_and,K.high i hi,Nat.and_zero]
  · apply Nat.mul_le_mul (X.small _ hi)
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ
      (Nat.mod_lt _ (show 0<2 by decide)))) (by simp only [Nat.mul_one,Nat.le_refl])

private theorem expand9 (a : Nat) (h : a ≤ 511) :
    2^0*((a >>> 0)%2) + 2^1*((a >>> 1)%2) + 2^2*((a >>> 2)%2) +
    2^3*((a >>> 3)%2) + 2^4*((a >>> 4)%2) + 2^5*((a >>> 5)%2) +
    2^6*((a >>> 6)%2) + 2^7*((a >>> 7)%2) + 2^8*((a >>> 8)%2) = a := by
  simp only [Nat.shiftRight_eq_div_pow]
  omega

theorem Rep.product (X : Rep n x 511 f) (Y : Rep n y 511 g) :
    Rep n (product (repeatOne n) x y) 261121 (fun i => f i * g i) := by
  have T := ((((((((X.part Y 0).add (X.part Y 1)).add (X.part Y 2)).add
    (X.part Y 3)).add (X.part Y 4)).add (X.part Y 5)).add (X.part Y 6)).add
    (X.part Y 7)).add (X.part Y 8)
  apply T.congr
  intro i hi
  simp only [←Nat.mul_add,expand9 _ (Y.small i hi)]

private theorem recip_bound (h : Size p) : (2^27+p-1)/p ≤ 1048576 := by
  rw [Nat.div_le_iff_le_mul h.pos]
  have := h.lo
  omega

private theorem recip (h : Size p) (a : Nat) (small : a ≤ 262143) :
    ((a * ((2^27+p-1)/p)) >>> 27)%2048 = a/p := by
  let k := (2^27+p-1)/p
  have lp : 2^27 ≤ p*k := by
    have e := Nat.div_add_mod (2^27+p-1) p
    have f := Nat.mod_lt (2^27+p-1) h.pos
    unfold k
    omega
  have up : p*k ≤ 2^27 + p :=
    Nat.le_trans (Nat.mul_div_le _ _) (Nat.sub_le _ _)
  have am : a*p < 2^27 := Nat.lt_of_le_of_lt (Nat.mul_le_mul small h.hi) (by decide)
  have e : a*k / 2^27 = a/p := by
    apply Nat.div_eq_of_lt_le
    · calc
        a/p * 2^27 ≤ a/p * (p*k) := Nat.mul_le_mul_left _ lp
        _ = a/p*p*k := (Nat.mul_assoc _ _ _).symm
        _ ≤ a*k := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    · apply Nat.lt_of_mul_lt_mul_left (a:=p)
      calc
        p*(a*k) = a*(p*k) := by ac_rfl
        _ ≤ a*(2^27+p) := Nat.mul_le_mul_left _ up
        _ < (a+1)*2^27 := by rw [Nat.mul_add,Nat.add_mul,Nat.one_mul];omega
        _ ≤ ((a/p+1)*p)*2^27 :=
          Nat.mul_le_mul_right _ ((Nat.div_lt_iff_lt_mul h.pos).mp (Nat.lt_succ_self _))
        _ = p*((a/p+1)*2^27) := by ac_rfl
  rw [Nat.shiftRight_eq_div_pow,e,Nat.mod_eq_of_lt]
  rw [Nat.div_lt_iff_lt_mul h.pos]
  have := h.lo
  omega

theorem Rep.rem (X : Rep n x b f) (h : Size p) (small : b ≤ 262143 := by decide) :
    Rep n (rem p (repeatOne n) x) 511 (fun i => f i % p) := by
  let k := (2^27+p-1)/p
  have T := (X.widen small).times k (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (recip_bound h)) (by decide))
  have D : Rep n (((x*k) >>> 27) &&& (2047*repeatOne n)) 2047 (fun i => f i / p) := by
    apply (slice n (x*k) 27 11).congr
    intro i hi
    rw [T.read i hi]
    exact recip h (f i) ((X.widen small).small _ hi)
  have R := X.sub (D.left p (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h.hi)
    (by decide))) (fun _ _ => Nat.mul_div_le _ _)
  have E := R.congr (g:=fun i => f i % p) (fun _ _ => Nat.mod_eq_sub_mul_div.symm)
  exact E.bound fun _ _ => Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ h.pos)) h.hi

theorem Rep.mul (X : Rep n x 511 f) (Y : Rep n y 511 g) (h : Size p) :
    Rep n (mul p (repeatOne n) x y) 511 (fun i => (f i * g i) % p) :=
  (X.product Y).rem h

end Graham.Fin5.Wide
