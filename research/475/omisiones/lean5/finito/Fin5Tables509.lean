import Fin5Through127
import Fin5Book
import Fin5Data251
import Fin5Bank.Fin5T131
import Fin5Bank.Fin5T137
import Fin5Bank.Fin5T139
import Fin5Bank.Fin5T149
import Fin5Bank.Fin5T151
import Fin5Bank.Fin5T157
import Fin5Bank.Fin5T163
import Fin5Bank.Fin5T167
import Fin5Bank.Fin5T173
import Fin5Bank.Fin5T179
import Fin5Bank.Fin5T181
import Fin5Bank.Fin5T191
import Fin5Bank.Fin5T193
import Fin5Bank.Fin5T197
import Fin5Bank.Fin5T199
import Fin5Bank.Fin5T211
import Fin5Bank.Fin5T223
import Fin5Bank.Fin5T227
import Fin5Bank.Fin5T229
import Fin5Bank.Fin5T233
import Fin5Bank.Fin5T239
import Fin5Bank.Fin5T241
import Fin5Bank.Fin5T257
import Fin5Bank.Fin5T263
import Fin5Bank.Fin5T269
import Fin5Bank.Fin5T271
import Fin5Bank.Fin5T277
import Fin5Bank.Fin5T281
import Fin5Bank.Fin5T283
import Fin5Bank.Fin5T293
import Fin5Bank.Fin5T307
import Fin5Bank.Fin5T311
import Fin5Bank.Fin5T313
import Fin5Bank.Fin5T317
import Fin5Bank.Fin5T331
import Fin5Bank.Fin5T337
import Fin5Bank.Fin5T347
import Fin5Bank.Fin5T349
import Fin5Bank.Fin5T353
import Fin5Bank.Fin5T359
import Fin5Bank.Fin5T367
import Fin5Bank.Fin5T373
import Fin5Bank.Fin5T379
import Fin5Bank.Fin5T383
import Fin5Bank.Fin5T389
import Fin5Bank.Fin5T397
import Fin5Bank.Fin5T401
import Fin5Bank.Fin5T409
import Fin5Bank.Fin5T419
import Fin5Bank.Fin5T421
import Fin5Bank.Fin5T431
import Fin5Bank.Fin5T433
import Fin5Bank.Fin5T439
import Fin5Bank.Fin5T443
import Fin5Bank.Fin5T449
import Fin5Bank.Fin5T457
import Fin5Bank.Fin5T461
import Fin5Bank.Fin5T463
import Fin5Bank.Fin5T467
import Fin5Bank.Fin5T479
import Fin5Bank.Fin5T487
import Fin5Bank.Fin5T491
import Fin5Bank.Fin5T499
import Fin5Bank.Fin5T503
import Fin5Bank.Fin5T509

/-! The kernel checks the filter and all its surviving table references. -/
namespace Graham.Fin5.Wide
theorem table_251 : Table 251 := extendedTable segment251 (fun _ => extra251)

set_option maxHeartbeats 3000000 in
theorem tables509 {p : Nat} (pr : IsPrime p) (lo : 127 < p) (hi : p ≤ 509) : Table p := by
  have odd := odd_prime pr (by omega)
  have h3 := prime_not_mod (k:=3) pr (by decide) (by omega)
  have h5 := prime_not_mod (k:=5) pr (by decide) (by omega)
  have h7 := prime_not_mod (k:=7) pr (by decide) (by omega)
  have h11 := prime_not_mod (k:=11) pr (by decide) (by omega)
  have h13 := prime_not_mod (k:=13) pr (by decide) (by omega)
  have h17 := prime_not_mod (k:=17) pr (by decide) (by omega)
  have h19 := prime_not_mod (k:=19) pr (by decide) (by omega)
  let test := fun n : Nat => decide (n%2 = 1 ∧ n%3 ≠ 0 ∧ n%5 ≠ 0 ∧ n%7 ≠ 0 ∧ n%11 ≠ 0 ∧ n%13 ≠ 0 ∧ n%17 ≠ 0 ∧ n%19 ≠ 0)
  have tab : ((List.range' 128 382).filter test) =
      [131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509] := by decide +kernel
  have h : p ∈ (List.range' 128 382).filter test :=
    List.mem_filter.mpr ⟨List.mem_range'_1.mpr (by omega),decide_eq_true ⟨odd,h3,h5,h7,h11,h13,h17,h19⟩⟩
  rw [tab] at h
  simp at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact table_131
  · exact table_137
  · exact table_139
  · exact table_149
  · exact table_151
  · exact table_157
  · exact table_163
  · exact table_167
  · exact table_173
  · exact table_179
  · exact table_181
  · exact table_191
  · exact table_193
  · exact table_197
  · exact table_199
  · exact table_211
  · exact table_223
  · exact table_227
  · exact table_229
  · exact table_233
  · exact table_239
  · exact table_241
  · exact table_251
  · exact table_257
  · exact table_263
  · exact table_269
  · exact table_271
  · exact table_277
  · exact table_281
  · exact table_283
  · exact table_293
  · exact table_307
  · exact table_311
  · exact table_313
  · exact table_317
  · exact table_331
  · exact table_337
  · exact table_347
  · exact table_349
  · exact table_353
  · exact table_359
  · exact table_367
  · exact table_373
  · exact table_379
  · exact table_383
  · exact table_389
  · exact table_397
  · exact table_401
  · exact table_409
  · exact table_419
  · exact table_421
  · exact table_431
  · exact table_433
  · exact table_439
  · exact table_443
  · exact table_449
  · exact table_457
  · exact table_461
  · exact table_463
  · exact table_467
  · exact table_479
  · exact table_487
  · exact table_491
  · exact table_499
  · exact table_503
  · exact table_509

#print axioms tables509
end Graham.Fin5.Wide
