import PentExterior

namespace Graham.Pent.Meter.BladeProof

/-- Pairing on the first four coordinates. -/
def dot4 (u z : V5) : Int := u.a*z.a + u.b*z.b + u.c*z.c + u.d*z.d

def head4 (x : V5) : V5 := ⟨x.a,x.b,x.c,x.d,0⟩

/-- Signed four-dimensional determinant, with the sign convention of blade. -/
def det4 (u v a b : V5) : Int :=
  dot4 b (contract (blade (head4 u) (head4 v)) (head4 a))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem expansion4 (u v a b t z : V5) :
    det4 u v a b * dot4 t z =
    dot4 b z * det4 u v a t - dot4 a z * det4 u v b t +
    dot4 v z * det4 a b u t - dot4 u z * det4 a b v t := by
  simp only [det4,dot4,contract,blade,red,head4,Int.sub_zero]
  grind only

theorem dot4_red (t z : V5) :
    dot4 (red t) z = t.dot z - t.e*z.toList.sum := by
  simp only [dot4,red,V5.dot,V5.toList,List.sum_cons,List.sum_nil]
  grind only

theorem contract_sum (w : Blade) (a : V5) : (contract w a).toList.sum = 0 := by
  simp only [V5.toList,contract,List.sum_cons,List.sum_nil]
  omega

theorem det4_red (u v a b : V5) :
    det4 (red u) (red v) (red a) (red b) = b.dot (contract (blade u v) a) := by
  have br : blade (head4 (red u)) (head4 (red v)) = blade u v := by
    simp [blade,head4,red]
  have cr : contract (blade u v) (head4 (red a)) = contract (blade u v) a := by
    simp [contract,head4,red]
  rw [det4,br,cr,dot4_red,contract_sum,Int.mul_zero,Int.sub_zero]

theorem skew (w : Blade) (a b : V5) :
    a.dot (contract w b) = -(b.dot (contract w a)) := by
  simp only [V5.dot,contract,red]
  grind only

theorem integral_expansion (u v a b t z : V5) :
    b.dot (contract (blade u v) a) * (t.dot z-t.e*z.toList.sum) =
    (b.dot z-b.e*z.toList.sum)*t.dot (contract (blade u v) a) -
    (a.dot z-a.e*z.toList.sum)*t.dot (contract (blade u v) b) +
    (v.dot z-v.e*z.toList.sum)*t.dot (contract (blade a b) u) -
    (u.dot z-u.e*z.toList.sum)*t.dot (contract (blade a b) v) := by
  simpa only [det4_red,dot4_red] using expansion4 (red u) (red v) (red a) (red b) (red t) z

theorem pair_expand (a x y : V5) (k : Int) :
    a.dot (expand k x y) = k*a.dot x + a.dot y := by
  simp only [expand,V5.dot]
  grind only

theorem pair_primitive (a x : V5) :
    a.dot x = (content x:Int)*a.dot (primitive x (content x)) := by
  have hh : content x ∣ content x := Nat.dvd_refl _
  have aux {i : Int} (h : content x ∣ i.natAbs) :
      (content x:Int) * (i/(content x:Int)) = i :=
    Int.mul_ediv_cancel' (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))
  have hs : content x ∣ Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd x.a.natAbs x.b.natAbs)
      x.c.natAbs) x.d.natAbs) x.e.natAbs := hh
  simp only [Nat.dvd_gcd_iff] at hs
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩ := hs
  have ha' := aux ha
  have hb' := aux hb
  have hc' := aux hc
  have hd' := aux hd
  have he' := aux he
  simp only [primitive,V5.dot]
  grind only


def e1 : V5 := ⟨1,0,0,0,0⟩
def e2 : V5 := ⟨0,1,0,0,0⟩
def e3 : V5 := ⟨0,0,1,0,0⟩
def e4 : V5 := ⟨0,0,0,1,0⟩
def e5 : V5 := ⟨0,0,0,0,1⟩

theorem dot1 (z : V5) : e1.dot z = z.a := by simp [V5.dot,e1]
theorem dot2 (z : V5) : e2.dot z = z.b := by simp [V5.dot,e2]
theorem dot3 (z : V5) : e3.dot z = z.c := by simp [V5.dot,e3]
theorem dot4th (z : V5) : e4.dot z = z.d := by simp [V5.dot,e4]
theorem dot5 (z : V5) : e5.dot z = z.e := by simp [V5.dot,e5]

theorem minor_entry {w : Blade} {x : Int} (h : x ∈ [w.ab,w.ac,w.ad,w.bc,w.bd,w.cd]) :
    ∃ a b : V5, b.dot (contract w a) = x := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨e2,e1,by simp [dot1,contract,red,e2]⟩
  · exact ⟨e3,e1,by simp [dot1,contract,red,e3]⟩
  · exact ⟨e4,e1,by simp [dot1,contract,red,e4]⟩
  · exact ⟨e3,e2,by simp [dot2,contract,red,e3]⟩
  · exact ⟨e4,e2,by simp [dot2,contract,red,e4]⟩
  · exact ⟨e4,e3,by simp [dot3,contract,red,e4]⟩

theorem content_entry {v : V5} {p : Nat} (nz : ¬ p ∣ content v) :
    ∃ a : V5, ¬ (p:Int) ∣ a.dot v := by
  apply Classical.byContradiction
  intro no
  have all (x : V5) : p ∣ (x.dot v).natAbs := by
    apply Int.natCast_dvd_natCast.mp
    apply Int.dvd_natAbs.mpr
    exact Classical.byContradiction fun h => no ⟨x,h⟩
  apply nz
  simp only [content,Nat.dvd_gcd_iff]
  exact ⟨⟨⟨⟨by simpa only [dot1] using all e1,by simpa only [dot2] using all e2⟩,
    by simpa only [dot3] using all e3⟩,by simpa only [dot4th] using all e4⟩,
    by simpa only [dot5] using all e5⟩

theorem zero_pair {x : V5} (h : van x = true) (t : V5) : t.dot x = 0 := by
  simp [van] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩ := h
  simp [V5.dot,ha,hb,hc,hd,he]

end Graham.Pent.Meter.BladeProof

