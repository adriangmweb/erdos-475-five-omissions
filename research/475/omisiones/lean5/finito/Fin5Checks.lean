import Fin5Bands

namespace Graham.Fin5
/-! At 13, the correct word is [4,5,7,3,12,10,11]. Its nonempty prefixes
are [4,9,3,6,5,2,0]. Swapping its first two entries repeats 5. The other
mutations duplicate a step or a padding residue, fake a pair or a strict
descent, or delete an entire nonempty row of the coverage table. -/
theorem controls :
    let V := [1,2,6,8,9]
    rowOK 13 V 300760036739621 = true ∧
    rowOK 13 V 300760036739609 = false ∧
    rowOK 13 V 300760036739622 = false ∧
    rowOK 13 V 277461951617140 = false ∧
    rowOK 13 V 0 = false ∧
    rowOK 13 V 1 = false ∧
    batch 13 2 3 [[]] = false := by
  decide +kernel

#print axioms controls
end Graham.Fin5
