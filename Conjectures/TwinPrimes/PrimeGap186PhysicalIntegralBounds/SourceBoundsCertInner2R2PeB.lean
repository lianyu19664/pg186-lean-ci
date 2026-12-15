import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2MomCert

namespace PrimeGap186

private def r2cb (a da b db : ℤ) : CBox2 := cbw 10000000000 a da b db

private def r2G_32 : List (List CBox2) := symMat66 (
  [r2cb (-113911) 2 71840 2, r2cb (-1760) 2 621 2, r2cb (-220) 2 66 2, r2cb (-29) 2 7 2, r2cb (-4) 2 1 2, r2cb (-1) 2 0 2, r2cb (-29) 2 5 2, r2cb (-4) 2 1 2, r2cb (-1) 2 0 2, r2cb (-1) 2 0 2, r2cb (-1) 2 0 2, r2cb (-29) 2 5 2, r2cb (-4) 2 1 2, r2cb (-1) 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb (-1) 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb (-1) 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_33 : List (List CBox2) := symMat66 (
  [r2cb (-58565) 2 (-42898) 2, r2cb (-622) 2 (-799) 2, r2cb (-69) 2 (-105) 2, r2cb (-7) 2 (-14) 2, r2cb (-1) 2 (-2) 2, r2cb 0 2 0 2, r2cb (-7) 2 (-15) 2, r2cb (-1) 2 (-2) 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb (-7) 2 (-15) 2, r2cb (-1) 2 (-2) 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_34 : List (List CBox2) := symMat66 (
  [r2cb 9118 2 (-37371) 2, r2cb 291 2 (-444) 2, r2cb 43 2 (-51) 2, r2cb 7 2 (-6) 2, r2cb 1 2 (-1) 2, r2cb 0 2 0 2, r2cb 7 2 (-5) 2, r2cb 1 2 (-1) 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 7 2 (-5) 2, r2cb 1 2 (-1) 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_35 : List (List CBox2) := symMat66 (
  [r2cb 19729 2 (-3594) 2, r2cb 261 2 60 2, r2cb 31 2 13 2, r2cb 4 2 2 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 3 2 3 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 3 2 3 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_36 : List (List CBox2) := symMat66 (
  [r2cb 6132 2 8326 2, r2cb 21 2 129 2, r2cb (-1) 2 16 2, r2cb (-1) 2 2 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb (-1) 2 2 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb (-1) 2 2 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_37 : List (List CBox2) := symMat66 (
  [r2cb (-2266) 2 4810 2, r2cb (-51) 2 35 2, r2cb (-7) 2 2 2, r2cb (-1) 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb (-1) 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb (-1) 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_38 : List (List CBox2) := symMat66 (
  [r2cb (-2741) 2 276 2, r2cb (-25) 2 (-13) 2, r2cb (-2) 2 (-2) 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_39 : List (List CBox2) := symMat66 (
  [r2cb (-923) 2 (-1126) 2, r2cb (-1) 2 (-13) 2, r2cb 0 2 (-1) 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_40 : List (List CBox2) := symMat66 (
  [r2cb 202 2 (-771) 2, r2cb 4 2 (-4) 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_41 : List (List CBox2) := symMat66 (
  [r2cb 424 2 (-178) 2, r2cb 3 2 (-1) 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_42 : List (List CBox2) := symMat66 (
  [r2cb 244 2 138 2, r2cb 2 2 1 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_43 : List (List CBox2) := symMat66 (
  [r2cb 21 2 177 2, r2cb 0 2 1 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_44 : List (List CBox2) := symMat66 (
  [r2cb (-87) 2 77 2, r2cb (-1) 2 1 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_45 : List (List CBox2) := symMat66 (
  [r2cb (-74) 2 (-20) 2, r2cb (-1) 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_46 : List (List CBox2) := symMat66 (
  [r2cb (-15) 2 (-48) 2, r2cb 0 2 (-1) 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_47 : List (List CBox2) := symMat66 (
  [r2cb 21 2 (-25) 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_48 : List (List CBox2) := symMat66 (
  [r2cb 21 2 3 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_49 : List (List CBox2) := symMat66 (
  [r2cb 5 2 13 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_50 : List (List CBox2) := symMat66 (
  [r2cb (-5) 2 7 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_51 : List (List CBox2) := symMat66 (
  [r2cb (-6) 2 (-1) 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_52 : List (List CBox2) := symMat66 (
  [r2cb (-1) 2 (-3) 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_53 : List (List CBox2) := symMat66 (
  [r2cb 1 2 (-2) 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_54 : List (List CBox2) := symMat66 (
  [r2cb 1 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_55 : List (List CBox2) := symMat66 (
  [r2cb 0 2 1 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_56 : List (List CBox2) := symMat66 (
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_57 : List (List CBox2) := symMat66 (
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_58 : List (List CBox2) := symMat66 (
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_59 : List (List CBox2) := symMat66 (
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_60 : List (List CBox2) := symMat66 (
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_61 : List (List CBox2) := symMat66 (
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_62 : List (List CBox2) := symMat66 (
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])
private def r2G_63 : List (List CBox2) := symMat66 (
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2] ++
  [r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2, r2cb 0 2 0 2])

private def r2FreqGB_0 : List (ℕ × List (List CBox2)) := [(32, r2G_32), (33, r2G_33), (34, r2G_34), (35, r2G_35), (36, r2G_36), (37, r2G_37), (38, r2G_38), (39, r2G_39), (40, r2G_40), (41, r2G_41), (42, r2G_42), (43, r2G_43), (44, r2G_44), (45, r2G_45), (46, r2G_46)]
private def r2FreqGB_1 : List (ℕ × List (List CBox2)) := [(47, r2G_47), (48, r2G_48), (49, r2G_49), (50, r2G_50), (51, r2G_51), (52, r2G_52), (53, r2G_53), (54, r2G_54), (55, r2G_55), (56, r2G_56), (57, r2G_57), (58, r2G_58), (59, r2G_59), (60, r2G_60), (61, r2G_61)]
private def r2FreqGB_2 : List (ℕ × List (List CBox2)) := [(62, r2G_62), (63, r2G_63)]
def r2FreqGB : List (ℕ × List (List CBox2)) := r2FreqGB_0 ++ r2FreqGB_1 ++ r2FreqGB_2

end PrimeGap186
