import Cota
import Areas
namespace Graham

variable {p : Nat} {C : List Int}

theorem omit_2 (pr : IsPrime p) (c : Canonical p C) (card : C.length = 2)
    (large : 14 ≤ p) : GrahamFor p C := by
  apply dense (k:=1) (d:=1) (e:=2) pr c card
    (by decide) (by omega) (by omega) _ area1_eq lower1_0 lower1_1
  omega

theorem omit_3 (pr : IsPrime p) (c : Canonical p C) (card : C.length = 3)
    (large : 96 ≤ p) : GrahamFor p C := by
  apply dense (k:=2) (d:=2) (e:=6) pr c card
    (by decide) (by omega) (by omega) _ area2_eq lower2_0 lower2_1
  omega

theorem omit_4 (pr : IsPrime p) (c : Canonical p C) (card : C.length = 4)
    (large : 1244 ≤ p) : GrahamFor p C := by
  apply dense (k:=3) (d:=6) (e:=20) pr c card
    (by decide) (by omega) (by omega) _ area3_eq lower3_0 lower3_1
  omega

theorem omit_5 (pr : IsPrime p) (c : Canonical p C) (card : C.length = 5)
    (large : 22490 ≤ p) : GrahamFor p C := by
  apply dense (k:=4) (d:=24) (e:=70) pr c card
    (by decide) (by omega) (by omega) _ area4_eq lower4_0 lower4_1
  omega

theorem omit_6 (pr : IsPrime p) (c : Canonical p C) (card : C.length = 6)
    (large : 499347 ≤ p) : GrahamFor p C := by
  apply dense (k:=5) (d:=120) (e:=252) pr c card
    (by decide) (by omega) (by omega) _ area5_eq lower5_0 lower5_1
  omega

theorem omit_7 (pr : IsPrime p) (c : Canonical p C) (card : C.length = 7)
    (large : 13073186 ≤ p) : GrahamFor p C := by
  apply dense (k:=6) (d:=720) (e:=924) pr c card
    (by decide) (by omega) (by omega) _ area6_eq lower6_0 lower6_1
  omega

theorem omit_8 (pr : IsPrime p) (c : Canonical p C) (card : C.length = 8)
    (large : 394205950 ≤ p) : GrahamFor p C := by
  apply dense (k:=7) (d:=5040) (e:=3432) pr c card
    (by decide) (by omega) (by omega) _ area7_eq lower7_0 lower7_1
  omega

theorem omit_9 (pr : IsPrime p) (c : Canonical p C) (card : C.length = 9)
    (large : 13455561919 ≤ p) : GrahamFor p C := by
  apply dense (k:=8) (d:=40320) (e:=12870) pr c card
    (by decide) (by omega) (by omega) _ area8_eq lower8_0 lower8_1
  omega

theorem omit_10 (pr : IsPrime p) (c : Canonical p C) (card : C.length = 10)
    (large : 512894358704 ≤ p) : GrahamFor p C := by
  apply dense (k:=9) (d:=362880) (e:=48620) pr c card
    (by decide) (by omega) (by omega) _ area9_eq lower9_0 lower9_1
  omega

#print axioms omit_2
#print axioms omit_3
#print axioms omit_4
#print axioms omit_5
#print axioms omit_6
#print axioms omit_7
#print axioms omit_8
#print axioms omit_9
#print axioms omit_10
end Graham
