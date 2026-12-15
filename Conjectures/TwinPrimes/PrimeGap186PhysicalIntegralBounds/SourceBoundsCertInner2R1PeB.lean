import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2MomCert

namespace PrimeGap186

private def r1cb (a da b db : ℤ) : CBox2 := cbw 10000000000 a da b db

private def r1G_32 : List (List CBox2) := symMat66 (
  [r1cb (-479416) 2 1986413 2, r1cb (-6064) 2 3284 2, r1cb (-429) 2 19 2, r1cb (-37) 2 (-17) 2, r1cb (-4) 2 (-3) 2, r1cb (-1) 2 (-1) 2, r1cb (-43) 2 (-23) 2, r1cb (-4) 2 (-3) 2, r1cb (-1) 2 (-1) 2, r1cb (-1) 2 (-1) 2, r1cb (-1) 2 (-1) 2, r1cb (-43) 2 (-23) 2, r1cb (-4) 2 (-3) 2, r1cb (-1) 2 (-1) 2, r1cb (-1) 2 0 2] ++
  [r1cb 0 2 0 2, r1cb (-1) 2 (-1) 2, r1cb (-1) 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb (-1) 2 (-1) 2, r1cb (-1) 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb (-1) 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_33 : List (List CBox2) := symMat66 (
  [r1cb (-955238) 2 580734 2, r1cb (-3015) 2 (-1119) 2, r1cb (-96) 2 (-151) 2, r1cb 2 2 (-19) 2, r1cb 1 2 (-2) 2, r1cb 0 2 0 2, r1cb 3 2 (-23) 2, r1cb 1 2 (-2) 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 3 2 (-23) 2, r1cb 1 2 (-2) 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_34 : List (List CBox2) := symMat66 (
  [r1cb (-604666) 2 (-127389) 2, r1cb (-656) 2 (-1279) 2, r1cb 26 2 (-56) 2, r1cb 8 2 (-2) 2, r1cb 1 2 0 2, r1cb 0 2 0 2, r1cb 9 2 (-3) 2, r1cb 1 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 9 2 (-3) 2, r1cb 1 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_35 : List (List CBox2) := symMat66 (
  [r1cb (-207158) 2 (-279884) 2, r1cb 68 2 (-648) 2, r1cb 12 2 0 2, r1cb 1 2 4 2, r1cb 0 2 1 2, r1cb 0 2 0 2, r1cb 2 2 4 2, r1cb 0 2 1 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 2 2 4 2, r1cb 0 2 1 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_36 : List (List CBox2) := symMat66 (
  [r1cb 14126 2 (-200370) 2, r1cb 180 2 (-297) 2, r1cb (-5) 2 (-4) 2, r1cb (-2) 2 1 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb (-1) 2 1 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb (-1) 2 1 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_37 : List (List CBox2) := symMat66 (
  [r1cb 82330 2 (-85183) 2, r1cb 191 2 (-118) 2, r1cb 1 2 (-10) 2, r1cb (-1) 2 (-1) 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb (-1) 2 (-1) 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb (-1) 2 (-1) 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_38 : List (List CBox2) := symMat66 (
  [r1cb 70716 2 (-7679) 2, r1cb 156 2 6 2, r1cb 8 2 (-5) 2, r1cb 0 2 (-1) 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 (-1) 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 (-1) 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_39 : List (List CBox2) := symMat66 (
  [r1cb 36082 2 23897 2, r1cb 82 2 70 2, r1cb 7 2 2 2, r1cb 1 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_40 : List (List CBox2) := symMat66 (
  [r1cb 7678 2 25449 2, r1cb 12 2 72 2, r1cb 2 2 4 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_41 : List (List CBox2) := symMat66 (
  [r1cb (-6394) 2 15141 2, r1cb (-26) 2 41 2, r1cb (-1) 2 3 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_42 : List (List CBox2) := symMat66 (
  [r1cb (-9058) 2 4703 2, r1cb (-31) 2 9 2, r1cb (-2) 2 1 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_43 : List (List CBox2) := symMat66 (
  [r1cb (-6208) 2 (-1341) 2, r1cb (-18) 2 (-9) 2, r1cb (-1) 2 (-1) 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_44 : List (List CBox2) := symMat66 (
  [r1cb (-2446) 2 (-3104) 2, r1cb (-5) 2 (-12) 2, r1cb 0 2 (-1) 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_45 : List (List CBox2) := symMat66 (
  [r1cb 51 2 (-2451) 2, r1cb 3 2 (-8) 2, r1cb 0 2 (-1) 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_46 : List (List CBox2) := symMat66 (
  [r1cb 980 2 (-1154) 2, r1cb 5 2 (-2) 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_47 : List (List CBox2) := symMat66 (
  [r1cb 912 2 (-177) 2, r1cb 3 2 1 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_48 : List (List CBox2) := symMat66 (
  [r1cb 505 2 257 2, r1cb 1 2 2 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_49 : List (List CBox2) := symMat66 (
  [r1cb 151 2 309 2, r1cb 0 2 1 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_50 : List (List CBox2) := symMat66 (
  [r1cb (-35) 2 206 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_51 : List (List CBox2) := symMat66 (
  [r1cb (-90) 2 92 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_52 : List (List CBox2) := symMat66 (
  [r1cb (-78) 2 17 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_53 : List (List CBox2) := symMat66 (
  [r1cb (-48) 2 (-18) 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_54 : List (List CBox2) := symMat66 (
  [r1cb (-20) 2 (-27) 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_55 : List (List CBox2) := symMat66 (
  [r1cb (-1) 2 (-22) 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_56 : List (List CBox2) := symMat66 (
  [r1cb 7 2 (-13) 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_57 : List (List CBox2) := symMat66 (
  [r1cb 9 2 (-4) 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_58 : List (List CBox2) := symMat66 (
  [r1cb 6 2 1 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_59 : List (List CBox2) := symMat66 (
  [r1cb 3 2 3 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_60 : List (List CBox2) := symMat66 (
  [r1cb 1 2 3 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_61 : List (List CBox2) := symMat66 (
  [r1cb (-1) 2 2 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_62 : List (List CBox2) := symMat66 (
  [r1cb (-1) 2 1 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])
private def r1G_63 : List (List CBox2) := symMat66 (
  [r1cb (-1) 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2] ++
  [r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2, r1cb 0 2 0 2])

private def r1FreqGB_0 : List (ℕ × List (List CBox2)) := [(32, r1G_32), (33, r1G_33), (34, r1G_34), (35, r1G_35), (36, r1G_36), (37, r1G_37), (38, r1G_38), (39, r1G_39), (40, r1G_40), (41, r1G_41), (42, r1G_42), (43, r1G_43), (44, r1G_44), (45, r1G_45), (46, r1G_46)]
private def r1FreqGB_1 : List (ℕ × List (List CBox2)) := [(47, r1G_47), (48, r1G_48), (49, r1G_49), (50, r1G_50), (51, r1G_51), (52, r1G_52), (53, r1G_53), (54, r1G_54), (55, r1G_55), (56, r1G_56), (57, r1G_57), (58, r1G_58), (59, r1G_59), (60, r1G_60), (61, r1G_61)]
private def r1FreqGB_2 : List (ℕ × List (List CBox2)) := [(62, r1G_62), (63, r1G_63)]
def r1FreqGB : List (ℕ × List (List CBox2)) := r1FreqGB_0 ++ r1FreqGB_1 ++ r1FreqGB_2

end PrimeGap186
