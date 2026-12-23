import PentFamily

namespace Graham.Pent.Meter

/- This is the only theorem proved by compiler evaluation. Its exact
closed proposition is kept separate from the kernel-checked reduction. -/
set_option maxHeartbeats 0 in
theorem sweep : batch finalCases family types 3694084 0 176 = true := by
  native_decide

#print axioms sweep
end Graham.Pent.Meter
