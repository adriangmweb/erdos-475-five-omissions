import Polinomio
namespace Graham
set_option maxHeartbeats 1200000

def area1 (a b : Nat) : Nat :=
  1 +
  a + b

theorem area1_eq : ∀ a b, 1 * ballCount 1 a b = area1 a b := by
  apply count_unique area0_eq
  · rfl
  · intro a; unfold area1 area0; grind only
  · intro b; unfold area1 area0; grind only
  · intro a b; unfold area1 area0; grind only

theorem lower1_0 (a : Nat) : 2 * (a+a+1)^1 ≤ 2 * area1 a a := by
  have eq : 2 * area1 a a = 2 * (a+a+1)^1 + (0) := by
    unfold area1; grind only
  rw [eq]
  exact Nat.le_add_right _ _

theorem lower1_1 (a : Nat) : 2 * (a+(a+1)+1)^1 ≤ 2 * area1 a (a+1) := by
  have eq : 2 * area1 a (a+1) = 2 * (a+(a+1)+1)^1 + (0) := by
    unfold area1; grind only
  rw [eq]
  exact Nat.le_add_right _ _

def area2 (a b : Nat) : Nat :=
  2 +
  3*a + 3*b +
  a^2 + 4*a*b + b^2

theorem area2_eq : ∀ a b, 2 * ballCount 2 a b = area2 a b := by
  apply count_unique area1_eq
  · rfl
  · intro a; unfold area2 area1; grind only
  · intro b; unfold area2 area1; grind only
  · intro a b; unfold area2 area1; grind only

theorem lower2_0 (a : Nat) : 6 * (a+a+1)^2 ≤ 4 * area2 a a := by
  have eq : 4 * area2 a a = 6 * (a+a+1)^2 + (2) := by
    unfold area2; grind only
  rw [eq]
  exact Nat.le_add_right _ _

theorem lower2_1 (a : Nat) : 6 * (a+(a+1)+1)^2 ≤ 4 * area2 a (a+1) := by
  have eq : 4 * area2 a (a+1) = 6 * (a+(a+1)+1)^2 + (0) := by
    unfold area2; grind only
  rw [eq]
  exact Nat.le_add_right _ _

def area3 (a b : Nat) : Nat :=
  6 +
  11*a + 11*b +
  6*a^2 + 18*a*b + 6*b^2 +
  a^3 + 9*a^2*b + 9*a*b^2 + b^3

theorem area3_eq : ∀ a b, 6 * ballCount 3 a b = area3 a b := by
  apply count_unique area2_eq
  · rfl
  · intro a; unfold area3 area2; grind only
  · intro b; unfold area3 area2; grind only
  · intro a b; unfold area3 area2; grind only

theorem lower3_0 (a : Nat) : 20 * (a+a+1)^3 ≤ 8 * area3 a a := by
  have eq : 8 * area3 a a = 20 * (a+a+1)^3 + (28 + 56*a) := by
    unfold area3; grind only
  rw [eq]
  exact Nat.le_add_right _ _

theorem lower3_1 (a : Nat) : 20 * (a+(a+1)+1)^3 ≤ 8 * area3 a (a+1) := by
  have eq : 8 * area3 a (a+1) = 20 * (a+(a+1)+1)^3 + (32 + 32*a) := by
    unfold area3; grind only
  rw [eq]
  exact Nat.le_add_right _ _

def area4 (a b : Nat) : Nat :=
  24 +
  50*a + 50*b +
  35*a^2 + 100*a*b + 35*b^2 +
  10*a^3 + 60*a^2*b + 60*a*b^2 + 10*b^3 +
  a^4 + 16*a^3*b + 36*a^2*b^2 + 16*a*b^3 + b^4

theorem area4_eq : ∀ a b, 24 * ballCount 4 a b = area4 a b := by
  apply count_unique area3_eq
  · rfl
  · intro a; unfold area4 area3; grind only
  · intro b; unfold area4 area3; grind only
  · intro a b; unfold area4 area3; grind only

theorem lower4_0 (a : Nat) : 70 * (a+a+1)^4 ≤ 16 * area4 a a := by
  have eq : 16 * area4 a a = 70 * (a+a+1)^4 + (314 + 1040*a + 1040*a^2) := by
    unfold area4; grind only
  rw [eq]
  exact Nat.le_add_right _ _

theorem lower4_1 (a : Nat) : 70 * (a+(a+1)+1)^4 ≤ 16 * area4 a (a+1) := by
  have eq : 16 * area4 a (a+1) = 70 * (a+(a+1)+1)^4 + (800 + 1600*a + 800*a^2) := by
    unfold area4; grind only
  rw [eq]
  exact Nat.le_add_right _ _

def area5 (a b : Nat) : Nat :=
  120 +
  274*a + 274*b +
  225*a^2 + 600*a*b + 225*b^2 +
  85*a^3 + 475*a^2*b + 475*a*b^2 + 85*b^3 +
  15*a^4 + 150*a^3*b + 300*a^2*b^2 + 150*a*b^3 + 15*b^4 +
  a^5 + 25*a^4*b + 100*a^3*b^2 + 100*a^2*b^3 + 25*a*b^4 + b^5

theorem area5_eq : ∀ a b, 120 * ballCount 5 a b = area5 a b := by
  apply count_unique area4_eq
  · rfl
  · intro a; unfold area5 area4; grind only
  · intro b; unfold area5 area4; grind only
  · intro a b; unfold area5 area4; grind only

theorem lower5_0 (a : Nat) : 252 * (a+a+1)^5 ≤ 32 * area5 a a := by
  have eq : 32 * area5 a a = 252 * (a+a+1)^5 + (3588 + 15016*a + 23520*a^2 + 15680*a^3) := by
    unfold area5; grind only
  rw [eq]
  exact Nat.le_add_right _ _

theorem lower5_1 (a : Nat) : 252 * (a+(a+1)+1)^5 ≤ 32 * area5 a (a+1) := by
  have eq : 32 * area5 a (a+1) = 252 * (a+(a+1)+1)^5 + (14976 + 41856*a + 40320*a^2 + 13440*a^3) := by
    unfold area5; grind only
  rw [eq]
  exact Nat.le_add_right _ _

def area6 (a b : Nat) : Nat :=
  720 +
  1764*a + 1764*b +
  1624*a^2 + 4228*a*b + 1624*b^2 +
  735*a^3 + 3675*a^2*b + 3675*a*b^2 + 735*b^3 +
  175*a^4 + 1610*a^3*b + 3150*a^2*b^2 + 1610*a*b^3 + 175*b^4 +
  21*a^5 + 315*a^4*b + 1050*a^3*b^2 + 1050*a^2*b^3 + 315*a*b^4 + 21*b^5 +
  a^6 + 36*a^5*b + 225*a^4*b^2 + 400*a^3*b^3 + 225*a^2*b^4 + 36*a*b^5 + b^6

theorem area6_eq : ∀ a b, 720 * ballCount 6 a b = area6 a b := by
  apply count_unique area5_eq
  · rfl
  · intro a; unfold area6 area5; grind only
  · intro b; unfold area6 area5; grind only
  · intro a b; unfold area6 area5; grind only

theorem lower6_0 (a : Nat) : 924 * (a+a+1)^6 ≤ 64 * area6 a a := by
  have eq : 64 * area6 a a = 924 * (a+a+1)^6 + (45156 + 214704*a + 423024*a^2 + 416640*a^3 + 208320*a^4) := by
    unfold area6; grind only
  rw [eq]
  exact Nat.le_add_right _ _

theorem lower6_1 (a : Nat) : 924 * (a+(a+1)+1)^6 ≤ 64 * area6 a (a+1) := by
  have eq : 64 * area6 a (a+1) = 924 * (a+(a+1)+1)^6 + (263424 + 903168*a + 1204224*a^2 + 752640*a^3 + 188160*a^4) := by
    unfold area6; grind only
  rw [eq]
  exact Nat.le_add_right _ _

def area7 (a b : Nat) : Nat :=
  5040 +
  13068*a + 13068*b +
  13132*a^2 + 33124*a*b + 13132*b^2 +
  6769*a^3 + 32585*a^2*b + 32585*a*b^2 + 6769*b^3 +
  1960*a^4 + 15680*a^3*b + 29400*a^2*b^2 + 15680*a*b^3 + 1960*b^4 +
  322*a^5 + 4410*a^4*b + 14210*a^3*b^2 + 14210*a^2*b^3 + 4410*a*b^4 + 322*b^5 +
  28*a^6 + 588*a^5*b + 2940*a^4*b^2 + 4900*a^3*b^3 + 2940*a^2*b^4 + 588*a*b^5 + 28*b^6 +
  a^7 + 49*a^6*b + 441*a^5*b^2 + 1225*a^4*b^3 + 1225*a^3*b^4 + 441*a^2*b^5 + 49*a*b^6 + b^7

theorem area7_eq : ∀ a b, 5040 * ballCount 7 a b = area7 a b := by
  apply count_unique area6_eq
  · rfl
  · intro a; unfold area7 area6; grind only
  · intro b; unfold area7 area6; grind only
  · intro a b; unfold area7 area6; grind only

theorem lower7_0 (a : Nat) : 3432 * (a+a+1)^7 ≤ 128 * area7 a a := by
  have eq : 128 * area7 a a = 3432 * (a+a+1)^7 + (641688 + 3297360*a + 7313376*a^2 + 9113664*a^3 + 6357120*a^4 + 2542848*a^5) := by
    unfold area7; grind only
  rw [eq]
  exact Nat.le_add_right _ _

theorem lower7_1 (a : Nat) : 3432 * (a+(a+1)+1)^7 ≤ 128 * area7 a (a+1) := by
  have eq : 128 * area7 a (a+1) = 3432 * (a+(a+1)+1)^7 + (4721664 + 18527232*a + 30170112*a^2 + 25826304*a^3 + 11827200*a^4 + 2365440*a^5) := by
    unfold area7; grind only
  rw [eq]
  exact Nat.le_add_right _ _

def area8 (a b : Nat) : Nat :=
  40320 +
  109584*a + 109584*b +
  118124*a^2 + 293648*a*b + 118124*b^2 +
  67284*a^3 + 306936*a^2*b + 306936*a*b^2 + 67284*b^3 +
  22449*a^4 + 171360*a^3*b + 316932*a^2*b^2 + 171360*a*b^3 + 22449*b^4 +
  4536*a^5 + 52920*a^4*b + 158760*a^3*b^2 + 158760*a^2*b^3 + 52920*a*b^4 + 4536*b^5 +
  546*a^6 + 10416*a^5*b + 49980*a^4*b^2 + 82320*a^3*b^3 + 49980*a^2*b^4 + 10416*a*b^5 + 546*b^6 +
  36*a^7 + 1008*a^6*b + 7056*a^5*b^2 + 17640*a^4*b^3 + 17640*a^3*b^4 + 7056*a^2*b^5 + 1008*a*b^6 + 36*b^7 +
  a^8 + 64*a^7*b + 784*a^6*b^2 + 3136*a^5*b^3 + 4900*a^4*b^4 + 3136*a^3*b^5 + 784*a^2*b^6 + 64*a*b^7 + b^8

theorem area8_eq : ∀ a b, 40320 * ballCount 8 a b = area8 a b := by
  apply count_unique area7_eq
  · rfl
  · intro a; unfold area8 area7; grind only
  · intro b; unfold area8 area7; grind only
  · intro a b; unfold area8 area7; grind only

theorem lower8_0 (a : Nat) : 12870 * (a+a+1)^8 ≤ 256 * area8 a a := by
  have eq : 256 * area8 a a = 12870 * (a+a+1)^8 + (10309050 + 55901088*a + 134211936*a^2 + 185834880*a^3 + 165950400*a^4 + 87639552*a^5 + 29213184*a^6) := by
    unfold area8; grind only
  rw [eq]
  exact Nat.le_add_right _ _

theorem lower8_1 (a : Nat) : 12870 * (a+(a+1)+1)^8 ≤ 256 * area8 a (a+1) := by
  have eq : 256 * area8 a (a+1) = 12870 * (a+(a+1)+1)^8 + (89602560 + 385708032*a + 716562432*a^2 + 745113600*a^3 + 463034880*a^4 + 166053888*a^5 + 27675648*a^6) := by
    unfold area8; grind only
  rw [eq]
  exact Nat.le_add_right _ _

def area9 (a b : Nat) : Nat :=
  362880 +
  1026576*a + 1026576*b +
  1172700*a^2 + 2862000*a*b + 1172700*b^2 +
  723680*a^3 + 3222900*a^2*b + 3222900*a*b^2 + 723680*b^3 +
  269325*a^4 + 1916460*a^3*b + 3466260*a^2*b^2 + 1916460*a*b^3 + 269325*b^4 +
  63273*a^5 + 699993*a^4*b + 2053548*a^3*b^2 + 2053548*a^2*b^3 + 699993*a*b^4 + 63273*b^5 +
  9450*a^6 + 151200*a^5*b + 661500*a^4*b^2 + 1058400*a^3*b^3 + 661500*a^2*b^4 + 151200*a*b^5 + 9450*b^6 +
  870*a^7 + 22050*a^6*b + 147420*a^5*b^2 + 361620*a^4*b^3 + 361620*a^3*b^4 + 147420*a^2*b^5 + 22050*a*b^6 + 870*b^7 +
  45*a^8 + 1620*a^7*b + 15120*a^6*b^2 + 52920*a^5*b^3 + 79380*a^4*b^4 + 52920*a^3*b^5 + 15120*a^2*b^6 + 1620*a*b^7 + 45*b^8 +
  a^9 + 81*a^8*b + 1296*a^7*b^2 + 7056*a^6*b^3 + 15876*a^5*b^4 + 15876*a^4*b^5 + 7056*a^3*b^6 + 1296*a^2*b^7 + 81*a*b^8 + b^9

theorem area9_eq : ∀ a b, 362880 * ballCount 9 a b = area9 a b := by
  apply count_unique area8_eq
  · rfl
  · intro a; unfold area9 area8; grind only
  · intro b; unfold area9 area8; grind only
  · intro a b; unfold area9 area8; grind only

theorem lower9_0 (a : Nat) : 48620 * (a+a+1)^9 ≤ 512 * area9 a a := by
  have eq : 512 * area9 a a = 48620 * (a+a+1)^9 + (185745940 + 1050338664*a + 2659187520*a^2 + 4008625280*a^3 + 3914951040*a^4 + 2688381696*a^5 + 1122401280*a^6 + 320686080*a^7) := by
    unfold area9; grind only
  rw [eq]
  exact Nat.le_add_right _ _

theorem lower9_1 (a : Nat) : 48620 * (a+(a+1)+1)^9 ≤ 512 * area9 a (a+1) := by
  have eq : 512 * area9 a (a+1) = 48620 * (a+(a+1)+1)^9 + (1833052160 + 8430151680*a + 17152819200*a^2 + 20272947200*a^3 + 15221606400*a^4 + 7349422080*a^5 + 2152550400*a^6 + 307507200*a^7) := by
    unfold area9; grind only
  rw [eq]
  exact Nat.le_add_right _ _

end Graham
