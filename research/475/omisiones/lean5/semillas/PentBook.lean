import PentBook10
import PentBook20
import PentBook30
import PentBook22
import PentBook33

namespace Graham.Pent
open BookProof

theorem baseGood : SoundBook baseBook :=
  table_sound (T := baseWords) family10 family20 family30 family22 family33

#print axioms baseGood
end Graham.Pent
