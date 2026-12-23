import PentNormalCheck
import PentMotion
import PentResist

namespace Graham.Pent.Meter.Normal

variable {p : Nat} {u v z : V5} {k : Int}

theorem aff_dot (ok : aff u v k = true) :
    u.dot z = k*v.dot z + (u.e-k*v.e)*z.toList.sum := by
  simp only [aff,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨_,_⟩,a⟩,b⟩,c⟩,d⟩ := ok
  rw [Int.mul_sub] at a b c d
  have ha : u.a = k*v.a + (u.e-k*v.e) := by omega
  have hb : u.b = k*v.b + (u.e-k*v.e) := by omega
  have hc : u.c = k*v.c + (u.e-k*v.e) := by omega
  have hd : u.d = k*v.d + (u.e-k*v.e) := by omega
  simp only [V5.dot,V5.toList,List.sum_cons,List.sum_nil,ha,hb,hc,hd]
  grind only

theorem swap_perm (b : Bool) (z : V5) : (swap b z).toList.Perm z.toList := by
  cases b
  · exact .refl _
  · exact List.Perm.swap _ _ _

theorem swap_dot (b : Bool) (u z : V5) : (swap b u).dot z = u.dot (swap b z) := by
  cases b <;> simp [swap,V5.dot]
  omega

theorem sort_action (t : Nat) (u z : V5) :
    ∃ v : V5, v.toList.Perm z.toList ∧ (sortRow t u).dot z = u.dot v := by
  let b := t/2%2 == 1
  let v := perm3 (t/4%6) (pair (t/24) z)
  refine ⟨swap b v,(swap_perm b v).trans (turn_perm _ _ _),?_⟩
  rw [sortRow,dot_turn,swap_dot]

variable [Fact p.Prime]

theorem aff_hit (big : 509 < p) (h : Hard p z) (ok : aff u v k = true)
    (e : u.Kills z p) : v.Kills z p := by
  have eq := aff_dot (z:=z) ok
  simp only [aff,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨nz,bd⟩,_⟩,_⟩,_⟩,_⟩ := ok
  have small : ¬ p ∣ k.natAbs := by
    intro dvd
    have := Nat.le_of_dvd (show 0 < k.natAbs by omega) dvd
    omega
  have unk : IsUnit (k : ZMod p) :=
    unitOfPrime fun eq0 => small (abs_div.mpr (mod_zero.mpr eq0))
  have hz := mod_zero.mp h.zero
  have eu : (u.dot z : ZMod p) = 0 := mod_zero.mp e
  rw [eq,Int.cast_add,Int.cast_mul,Int.cast_mul,hz,mul_zero,add_zero] at eu
  exact mod_zero.mpr (unk.mul_left_cancel (eu.trans (mul_zero _).symm))

theorem not_axis (h : Hard p z) (mem : u ∈ axes) : ¬u.Kills z p := by
  intro e
  have nz := h.resists.nz (u.dot z)
  apply nz _ (mod_zero.mp e)
  simp only [axes,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl <;> simp [V5.toList,V5.dot]

omit [Fact p.Prime] in
theorem not_plus (h : Hard p z) : ¬ (V5.mk 1 1 0 0 0).Kills z p := by
  intro e
  exact h.strong z.a (by simp [V5.toList]) z.b (by simp [V5.toList])
    (by simpa [V5.Kills,V5.dot] using e)

theorem not_minus (h : Hard p z) : ¬ (V5.mk 1 (-1) 0 0 0).Kills z p := by
  intro e
  have diff : modulo p (z.a-z.b) = 0 := by
    simpa [V5.Kills,V5.dot,sub_eq_add_neg] using e
  have eq := mod_zero.mp diff
  rw [Int.cast_sub,sub_eq_zero] at eq
  have nd := h.resists.nd
  simp only [points,V5.toList,List.map_cons,List.map_nil] at nd
  exact (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl eq))

theorem forbidden_ne (h : Hard p z) (mem : u ∈ forbidden) : ¬u.Kills z p := by
  rcases List.mem_append.mp mem with ax|pairmem
  · exact not_axis h ax
  obtain ⟨j,_,alt⟩ := List.mem_flatMap.mp pairmem
  have hh := h.perm (pair_perm j z)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at alt
  rcases alt with rfl|rfl
  · unfold V5.Kills
    rw [dot_pair]
    exact not_plus hh
  · unfold V5.Kills
    rw [dot_pair]
    exact not_minus hh

theorem verifyRaw_sound {q t : Nat} (big : 509 < p) (h : Hard p z)
    (valid : verifyRaw q u t = true) (kill : u.Kills z p) :
    ∃ r ∈ family, enabled r q = true ∧ r.row.Kills z p := by
  simp only [verifyRaw] at valid
  split at valid
  · split at valid
    · contradiction
    · rename_i v got
      exact (forbidden_ne h (List.mem_of_getElem? got) (aff_hit big h valid kill)).elim
  · split at valid
    · contradiction
    · rename_i r got
      rw [Bool.and_eq_true] at valid
      exact ⟨r,List.mem_of_getElem? got,valid.1,aff_hit big h valid.2 kill⟩

theorem verifyType_sound {r : Rule} {t : Nat} (big : 509 < p) (h : Hard p z)
    (valid : verifyType r t = true) (kill : r.row.Kills z p) :
    r.i < 176 ∧ ∃ v : V5, v.toList.Perm z.toList ∧ (types[r.i]?.getD default).Kills v p := by
  simp only [verifyType,Bool.and_eq_true,decide_eq_true_eq] at valid
  have row := aff_hit big h valid.2 kill
  obtain ⟨v,perm,e⟩ := sort_action t (types[r.i]?.getD default) z
  unfold V5.Kills at row
  rw [e] at row
  exact ⟨valid.1,v,perm,row⟩

end Graham.Pent.Meter.Normal

