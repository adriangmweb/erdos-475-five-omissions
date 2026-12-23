import PentRaw
import PentNormalData
import PentNormalSound

namespace Graham.Pent.Meter
open Normal

/-- Every surviving obstruction from a selected scale is represented by
an enabled normalized rule. -/
theorem normal_hit {p q : Nat} [Fact p.Prime] {z u : V5}
    (big : 509 < p) (h : Hard p z) (hq : q ∈ [1,2,3])
    (hu : u ∈ rawRows q) (e : u.Kills z p) :
    ∃ r ∈ family, enabled r q = true ∧ r.row.Kills z p := by
  have tags : ∃ t, verifyRaw q u t = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact checked rawTags1_checked hu
    · exact checked rawTags2_checked hu
    · exact checked rawTags3_checked hu
  obtain ⟨t,valid⟩ := tags
  exact verifyRaw_sound big h valid e

/-- Transport the normalized equation to its ordered type by permuting
the underlying point, with the type index bounded by the certified table. -/
theorem sorted_hit {p : Nat} [Fact p.Prime] {z : V5} {r : Rule}
    (big : 509 < p) (h : Hard p z) (hr : r ∈ family) (e : r.row.Kills z p) :
    r.i < 176 ∧ ∃ v : V5, v.toList.Perm z.toList ∧ (types[r.i]?.getD default).Kills v p := by
  obtain ⟨t,valid⟩ := checked typeTags_checked hr
  exact verifyType_sound big h valid e

#print axioms normal_hit
#print axioms sorted_hit
end Graham.Pent.Meter

