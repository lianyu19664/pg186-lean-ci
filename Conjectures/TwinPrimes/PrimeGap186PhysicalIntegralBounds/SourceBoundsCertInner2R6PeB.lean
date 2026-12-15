import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2MomCert

namespace PrimeGap186

private def r6cb (a da b db : ℤ) : CBox2 := cbw 100000000 a da b db

private def r6G_32 : List (List CBox2) := symMat66 (
  [r6cb 1243 2 (-10349) 2, r6cb 185 2 (-3142) 2, r6cb (-39) 2 (-1571) 2, r6cb (-71) 2 (-887) 2, r6cb (-59) 2 (-546) 2, r6cb (-40) 2 (-357) 2, r6cb 4 2 (-1093) 2, r6cb (-34) 2 (-615) 2, r6cb (-31) 2 (-383) 2, r6cb (-32) 2 (-378) 2, r6cb (-10) 2 (-436) 2, r6cb 4 2 (-1093) 2, r6cb (-34) 2 (-615) 2, r6cb (-31) 2 (-383) 2, r6cb (-20) 2 (-254) 2] ++
  [r6cb (-9) 2 (-176) 2, r6cb (-10) 2 (-436) 2, r6cb (-12) 2 (-272) 2, r6cb (-6) 2 (-183) 2, r6cb (-7) 2 (-182) 2, r6cb 0 2 (-198) 2, r6cb (-32) 2 (-378) 2, r6cb (-21) 2 (-251) 2, r6cb (-10) 2 (-174) 2, r6cb (-2) 2 (-125) 2, r6cb (-12) 2 (-272) 2, r6cb (-7) 2 (-182) 2, r6cb (-1) 2 (-128) 2, r6cb (-1) 2 (-128) 2, r6cb 2 2 (-134) 2] ++
  [r6cb (-10) 2 (-174) 2, r6cb (-2) 2 (-125) 2, r6cb 4 2 (-92) 2, r6cb (-6) 2 (-183) 2, r6cb (-1) 2 (-128) 2, r6cb 4 2 (-93) 2, r6cb 4 2 (-93) 2, r6cb 6 2 (-96) 2, r6cb 4 2 (-92) 2, r6cb 7 2 (-69) 2, r6cb 0 2 (-129) 2, r6cb 4 2 (-93) 2, r6cb 8 2 (-70) 2, r6cb 7 2 (-70) 2, r6cb 8 2 (-71) 2] ++
  [r6cb 9 2 (-53) 2, r6cb 5 2 (-94) 2, r6cb 8 2 (-70) 2, r6cb 10 2 (-53) 2, r6cb 10 2 (-53) 2, r6cb 10 2 (-54) 2, r6cb 0 2 (-198) 2, r6cb 2 2 (-134) 2, r6cb 6 2 (-96) 2, r6cb 5 2 (-95) 2, r6cb 8 2 (-100) 2, r6cb 5 2 (-95) 2, r6cb 8 2 (-71) 2, r6cb 8 2 (-70) 2, r6cb 9 2 (-72) 2] ++
  [r6cb 10 2 (-53) 2, r6cb 10 2 (-53) 2, r6cb 10 2 (-54) 2, r6cb 10 2 (-53) 2, r6cb 10 2 (-54) 2, r6cb 11 2 (-55) 2])
private def r6G_33 : List (List CBox2) := symMat66 (
  [r6cb (-4258) 2 (-3155) 2, r6cb (-1326) 2 (-866) 2, r6cb (-684) 2 (-371) 2, r6cb (-389) 2 (-185) 2, r6cb (-236) 2 (-104) 2, r6cb (-148) 2 (-65) 2, r6cb (-462) 2 (-269) 2, r6cb (-260) 2 (-132) 2, r6cb (-157) 2 (-75) 2, r6cb (-155) 2 (-74) 2, r6cb (-175) 2 (-98) 2, r6cb (-462) 2 (-269) 2, r6cb (-260) 2 (-132) 2, r6cb (-157) 2 (-75) 2, r6cb (-98) 2 (-48) 2] ++
  [r6cb (-62) 2 (-34) 2, r6cb (-175) 2 (-98) 2, r6cb (-104) 2 (-56) 2, r6cb (-64) 2 (-37) 2, r6cb (-64) 2 (-36) 2, r6cb (-69) 2 (-43) 2, r6cb (-155) 2 (-74) 2, r6cb (-97) 2 (-47) 2, r6cb (-61) 2 (-33) 2, r6cb (-39) 2 (-24) 2, r6cb (-104) 2 (-56) 2, r6cb (-64) 2 (-36) 2, r6cb (-40) 2 (-26) 2, r6cb (-39) 2 (-25) 2, r6cb (-42) 2 (-28) 2] ++
  [r6cb (-61) 2 (-32) 2, r6cb (-38) 2 (-24) 2, r6cb (-24) 2 (-19) 2, r6cb (-64) 2 (-37) 2, r6cb (-40) 2 (-26) 2, r6cb (-24) 2 (-19) 2, r6cb (-24) 2 (-19) 2, r6cb (-25) 2 (-20) 2, r6cb (-24) 2 (-19) 2, r6cb (-14) 2 (-15) 2, r6cb (-40) 2 (-26) 2, r6cb (-24) 2 (-19) 2, r6cb (-14) 2 (-15) 2, r6cb (-14) 2 (-15) 2, r6cb (-14) 2 (-16) 2] ++
  [r6cb (-7) 2 (-12) 2, r6cb (-24) 2 (-20) 2, r6cb (-14) 2 (-15) 2, r6cb (-7) 2 (-12) 2, r6cb (-7) 2 (-12) 2, r6cb (-7) 2 (-12) 2, r6cb (-69) 2 (-43) 2, r6cb (-42) 2 (-28) 2, r6cb (-25) 2 (-20) 2, r6cb (-25) 2 (-20) 2, r6cb (-26) 2 (-22) 2, r6cb (-25) 2 (-20) 2, r6cb (-14) 2 (-16) 2, r6cb (-14) 2 (-15) 2, r6cb (-15) 2 (-16) 2] ++
  [r6cb (-7) 2 (-12) 2, r6cb (-7) 2 (-12) 2, r6cb (-7) 2 (-13) 2, r6cb (-7) 2 (-12) 2, r6cb (-7) 2 (-13) 2, r6cb (-8) 2 (-13) 2])
private def r6G_34 : List (List CBox2) := symMat66 (
  [r6cb (-2474) 2 1157 2, r6cb (-710) 2 398 2, r6cb (-327) 2 230 2, r6cb (-169) 2 141 2, r6cb (-95) 2 91 2, r6cb (-56) 2 60 2, r6cb (-226) 2 153 2, r6cb (-114) 2 95 2, r6cb (-63) 2 62 2, r6cb (-62) 2 61 2, r6cb (-78) 2 64 2, r6cb (-226) 2 153 2, r6cb (-114) 2 95 2, r6cb (-63) 2 62 2, r6cb (-37) 2 41 2] ++
  [r6cb (-22) 2 28 2, r6cb (-78) 2 64 2, r6cb (-42) 2 42 2, r6cb (-24) 2 28 2, r6cb (-23) 2 28 2, r6cb (-28) 2 29 2, r6cb (-62) 2 61 2, r6cb (-36) 2 41 2, r6cb (-21) 2 28 2, r6cb (-12) 2 19 2, r6cb (-42) 2 42 2, r6cb (-23) 2 28 2, r6cb (-13) 2 19 2, r6cb (-13) 2 19 2, r6cb (-15) 2 19 2] ++
  [r6cb (-21) 2 27 2, r6cb (-12) 2 19 2, r6cb (-7) 2 13 2, r6cb (-24) 2 28 2, r6cb (-13) 2 19 2, r6cb (-7) 2 13 2, r6cb (-7) 2 13 2, r6cb (-8) 2 13 2, r6cb (-7) 2 13 2, r6cb (-3) 2 9 2, r6cb (-13) 2 19 2, r6cb (-7) 2 13 2, r6cb (-3) 2 9 2, r6cb (-3) 2 9 2, r6cb (-3) 2 9 2] ++
  [r6cb (-1) 2 6 2, r6cb (-7) 2 13 2, r6cb (-3) 2 9 2, r6cb (-1) 2 6 2, r6cb (-1) 2 6 2, r6cb (-1) 2 6 2, r6cb (-28) 2 29 2, r6cb (-15) 2 19 2, r6cb (-8) 2 13 2, r6cb (-8) 2 13 2, r6cb (-9) 2 13 2, r6cb (-8) 2 13 2, r6cb (-3) 2 9 2, r6cb (-3) 2 9 2, r6cb (-4) 2 9 2] ++
  [r6cb (-1) 2 6 2, r6cb (-1) 2 6 2, r6cb (-1) 2 6 2, r6cb (-1) 2 6 2, r6cb (-1) 2 6 2, r6cb (-1) 2 6 2])
private def r6G_35 : List (List CBox2) := symMat66 (
  [r6cb (-68) 2 1435 2, r6cb 15 2 435 2, r6cb 31 2 216 2, r6cb 29 2 121 2, r6cb 23 2 74 2, r6cb 18 2 48 2, r6cb 20 2 150 2, r6cb 20 2 84 2, r6cb 17 2 51 2, r6cb 17 2 51 2, r6cb 15 2 59 2, r6cb 20 2 150 2, r6cb 20 2 84 2, r6cb 17 2 51 2, r6cb 14 2 34 2] ++
  [r6cb 11 2 23 2, r6cb 15 2 59 2, r6cb 13 2 36 2, r6cb 11 2 24 2, r6cb 11 2 24 2, r6cb 10 2 26 2, r6cb 17 2 51 2, r6cb 14 2 33 2, r6cb 11 2 23 2, r6cb 9 2 16 2, r6cb 13 2 36 2, r6cb 11 2 24 2, r6cb 9 2 16 2, r6cb 9 2 16 2, r6cb 8 2 17 2] ++
  [r6cb 11 2 22 2, r6cb 9 2 16 2, r6cb 7 2 11 2, r6cb 11 2 24 2, r6cb 9 2 16 2, r6cb 7 2 12 2, r6cb 7 2 11 2, r6cb 7 2 12 2, r6cb 7 2 11 2, r6cb 6 2 8 2, r6cb 9 2 16 2, r6cb 7 2 12 2, r6cb 6 2 8 2, r6cb 6 2 8 2, r6cb 6 2 9 2] ++
  [r6cb 5 2 6 2, r6cb 7 2 12 2, r6cb 6 2 8 2, r6cb 5 2 6 2, r6cb 5 2 6 2, r6cb 5 2 6 2, r6cb 10 2 26 2, r6cb 8 2 17 2, r6cb 7 2 12 2, r6cb 7 2 12 2, r6cb 7 2 12 2, r6cb 7 2 12 2, r6cb 6 2 8 2, r6cb 6 2 8 2, r6cb 6 2 9 2] ++
  [r6cb 5 2 6 2, r6cb 5 2 6 2, r6cb 5 2 6 2, r6cb 5 2 6 2, r6cb 5 2 6 2, r6cb 5 2 6 2])
private def r6G_36 : List (List CBox2) := symMat66 (
  [r6cb 658 2 387 2, r6cb 210 2 105 2, r6cb 111 2 44 2, r6cb 66 2 21 2, r6cb 42 2 12 2, r6cb 28 2 8 2, r6cb 77 2 32 2, r6cb 46 2 16 2, r6cb 29 2 9 2, r6cb 29 2 9 2, r6cb 32 2 12 2, r6cb 77 2 32 2, r6cb 46 2 16 2, r6cb 29 2 9 2, r6cb 20 2 6 2] ++
  [r6cb 14 2 4 2, r6cb 32 2 12 2, r6cb 21 2 7 2, r6cb 15 2 5 2, r6cb 15 2 5 2, r6cb 15 2 5 2, r6cb 29 2 9 2, r6cb 20 2 6 2, r6cb 14 2 4 2, r6cb 10 2 3 2, r6cb 21 2 7 2, r6cb 15 2 5 2, r6cb 11 2 3 2, r6cb 11 2 3 2, r6cb 11 2 4 2] ++
  [r6cb 14 2 4 2, r6cb 10 2 3 2, r6cb 8 2 3 2, r6cb 15 2 5 2, r6cb 11 2 3 2, r6cb 8 2 3 2, r6cb 8 2 3 2, r6cb 8 2 3 2, r6cb 8 2 3 2, r6cb 6 2 2 2, r6cb 11 2 3 2, r6cb 8 2 3 2, r6cb 6 2 2 2, r6cb 6 2 2 2, r6cb 6 2 2 2] ++
  [r6cb 5 2 2 2, r6cb 8 2 3 2, r6cb 6 2 2 2, r6cb 5 2 2 2, r6cb 5 2 2 2, r6cb 5 2 2 2, r6cb 15 2 5 2, r6cb 11 2 4 2, r6cb 8 2 3 2, r6cb 8 2 3 2, r6cb 8 2 3 2, r6cb 8 2 3 2, r6cb 6 2 2 2, r6cb 6 2 2 2, r6cb 6 2 2 2] ++
  [r6cb 5 2 2 2, r6cb 5 2 2 2, r6cb 5 2 2 2, r6cb 5 2 2 2, r6cb 5 2 2 2, r6cb 5 2 2 2])
private def r6G_37 : List (List CBox2) := symMat66 (
  [r6cb 342 2 (-216) 2, r6cb 100 2 (-71) 2, r6cb 47 2 (-39) 2, r6cb 26 2 (-23) 2, r6cb 16 2 (-14) 2, r6cb 10 2 (-9) 2, r6cb 34 2 (-26) 2, r6cb 18 2 (-15) 2, r6cb 11 2 (-9) 2, r6cb 11 2 (-9) 2, r6cb 13 2 (-10) 2, r6cb 34 2 (-26) 2, r6cb 18 2 (-15) 2, r6cb 11 2 (-9) 2, r6cb 7 2 (-6) 2] ++
  [r6cb 5 2 (-4) 2, r6cb 13 2 (-10) 2, r6cb 8 2 (-6) 2, r6cb 6 2 (-4) 2, r6cb 6 2 (-4) 2, r6cb 6 2 (-4) 2, r6cb 11 2 (-9) 2, r6cb 7 2 (-6) 2, r6cb 5 2 (-4) 2, r6cb 4 2 (-2) 2, r6cb 8 2 (-6) 2, r6cb 6 2 (-4) 2, r6cb 4 2 (-2) 2, r6cb 4 2 (-2) 2, r6cb 4 2 (-2) 2] ++
  [r6cb 5 2 (-4) 2, r6cb 4 2 (-2) 2, r6cb 3 2 (-1) 2, r6cb 6 2 (-4) 2, r6cb 4 2 (-2) 2, r6cb 3 2 (-1) 2, r6cb 3 2 (-1) 2, r6cb 3 2 (-1) 2, r6cb 3 2 (-1) 2, r6cb 2 2 (-1) 2, r6cb 4 2 (-2) 2, r6cb 3 2 (-1) 2, r6cb 2 2 (-1) 2, r6cb 2 2 (-1) 2, r6cb 2 2 (-1) 2] ++
  [r6cb 2 2 0 2, r6cb 3 2 (-1) 2, r6cb 2 2 (-1) 2, r6cb 2 2 0 2, r6cb 2 2 0 2, r6cb 2 2 0 2, r6cb 6 2 (-4) 2, r6cb 4 2 (-2) 2, r6cb 3 2 (-1) 2, r6cb 3 2 (-1) 2, r6cb 3 2 (-1) 2, r6cb 3 2 (-1) 2, r6cb 2 2 (-1) 2, r6cb 2 2 (-1) 2, r6cb 2 2 (-1) 2] ++
  [r6cb 2 2 0 2, r6cb 2 2 0 2, r6cb 2 2 0 2, r6cb 2 2 0 2, r6cb 2 2 0 2, r6cb 2 2 0 2])
private def r6G_38 : List (List CBox2) := symMat66 (
  [r6cb (-24) 2 (-214) 2, r6cb (-12) 2 (-63) 2, r6cb (-8) 2 (-30) 2, r6cb (-6) 2 (-16) 2, r6cb (-4) 2 (-9) 2, r6cb (-2) 2 (-6) 2, r6cb (-5) 2 (-21) 2, r6cb (-4) 2 (-11) 2, r6cb (-2) 2 (-6) 2, r6cb (-2) 2 (-6) 2, r6cb (-2) 2 (-7) 2, r6cb (-5) 2 (-21) 2, r6cb (-4) 2 (-11) 2, r6cb (-2) 2 (-6) 2, r6cb (-2) 2 (-4) 2] ++
  [r6cb (-1) 2 (-2) 2, r6cb (-2) 2 (-7) 2, r6cb (-2) 2 (-4) 2, r6cb (-1) 2 (-2) 2, r6cb (-1) 2 (-2) 2, r6cb (-1) 2 (-3) 2, r6cb (-2) 2 (-6) 2, r6cb (-2) 2 (-4) 2, r6cb (-1) 2 (-2) 2, r6cb (-1) 2 (-1) 2, r6cb (-2) 2 (-4) 2, r6cb (-1) 2 (-2) 2, r6cb (-1) 2 (-1) 2, r6cb (-1) 2 (-1) 2, r6cb (-1) 2 (-1) 2] ++
  [r6cb (-1) 2 (-2) 2, r6cb (-1) 2 (-1) 2, r6cb 0 2 (-1) 2, r6cb (-1) 2 (-2) 2, r6cb (-1) 2 (-1) 2, r6cb 0 2 (-1) 2, r6cb 0 2 (-1) 2, r6cb 0 2 (-1) 2, r6cb 0 2 (-1) 2, r6cb 0 2 0 2, r6cb (-1) 2 (-1) 2, r6cb 0 2 (-1) 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 (-1) 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb (-1) 2 (-3) 2, r6cb (-1) 2 (-1) 2, r6cb 0 2 (-1) 2, r6cb 0 2 (-1) 2, r6cb 0 2 (-1) 2, r6cb 0 2 (-1) 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2])
private def r6G_39 : List (List CBox2) := symMat66 (
  [r6cb (-111) 2 (-37) 2, r6cb (-34) 2 (-8) 2, r6cb (-18) 2 (-2) 2, r6cb (-10) 2 0 2, r6cb (-6) 2 0 2, r6cb (-4) 2 1 2, r6cb (-12) 2 (-1) 2, r6cb (-7) 2 0 2, r6cb (-4) 2 0 2, r6cb (-4) 2 0 2, r6cb (-5) 2 0 2, r6cb (-12) 2 (-1) 2, r6cb (-7) 2 0 2, r6cb (-4) 2 0 2, r6cb (-3) 2 1 2] ++
  [r6cb (-2) 2 1 2, r6cb (-5) 2 0 2, r6cb (-3) 2 0 2, r6cb (-2) 2 1 2, r6cb (-2) 2 1 2, r6cb (-2) 2 0 2, r6cb (-4) 2 0 2, r6cb (-3) 2 1 2, r6cb (-2) 2 1 2, r6cb (-1) 2 1 2, r6cb (-3) 2 0 2, r6cb (-2) 2 1 2, r6cb (-1) 2 1 2, r6cb (-1) 2 1 2, r6cb (-1) 2 1 2] ++
  [r6cb (-2) 2 1 2, r6cb (-1) 2 1 2, r6cb (-1) 2 1 2, r6cb (-2) 2 1 2, r6cb (-1) 2 1 2, r6cb (-1) 2 1 2, r6cb (-1) 2 1 2, r6cb (-1) 2 0 2, r6cb (-1) 2 1 2, r6cb (-1) 2 0 2, r6cb (-1) 2 1 2, r6cb (-1) 2 1 2, r6cb (-1) 2 0 2, r6cb (-1) 2 0 2, r6cb (-1) 2 0 2] ++
  [r6cb 0 2 0 2, r6cb (-1) 2 1 2, r6cb (-1) 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb (-2) 2 0 2, r6cb (-1) 2 1 2, r6cb (-1) 2 0 2, r6cb (-1) 2 0 2, r6cb (-1) 2 0 2, r6cb (-1) 2 0 2, r6cb (-1) 2 0 2, r6cb (-1) 2 0 2, r6cb (-1) 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2])
private def r6G_40 : List (List CBox2) := symMat66 (
  [r6cb (-45) 2 47 2, r6cb (-13) 2 16 2, r6cb (-6) 2 9 2, r6cb (-3) 2 5 2, r6cb (-2) 2 4 2, r6cb (-1) 2 2 2, r6cb (-4) 2 6 2, r6cb (-2) 2 4 2, r6cb (-1) 2 3 2, r6cb (-1) 2 3 2, r6cb (-1) 2 3 2, r6cb (-4) 2 6 2, r6cb (-2) 2 4 2, r6cb (-1) 2 3 2, r6cb (-1) 2 2 2] ++
  [r6cb (-1) 2 1 2, r6cb (-1) 2 3 2, r6cb (-1) 2 2 2, r6cb (-1) 2 1 2, r6cb (-1) 2 1 2, r6cb (-1) 2 1 2, r6cb (-1) 2 3 2, r6cb (-1) 2 2 2, r6cb (-1) 2 1 2, r6cb 0 2 1 2, r6cb (-1) 2 2 2, r6cb (-1) 2 1 2, r6cb 0 2 1 2, r6cb 0 2 1 2, r6cb 0 2 1 2] ++
  [r6cb (-1) 2 1 2, r6cb 0 2 1 2, r6cb 0 2 1 2, r6cb (-1) 2 1 2, r6cb 0 2 1 2, r6cb 0 2 1 2, r6cb 0 2 1 2, r6cb 0 2 1 2, r6cb 0 2 1 2, r6cb 0 2 1 2, r6cb 0 2 1 2, r6cb 0 2 1 2, r6cb 0 2 1 2, r6cb 0 2 1 2, r6cb 0 2 1 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 1 2, r6cb 0 2 1 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb (-1) 2 1 2, r6cb 0 2 1 2, r6cb 0 2 1 2, r6cb 0 2 1 2, r6cb 0 2 1 2, r6cb 0 2 1 2, r6cb 0 2 1 2, r6cb 0 2 1 2, r6cb 0 2 1 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 1 2, r6cb 0 2 0 2, r6cb 0 2 1 2, r6cb 0 2 1 2])
private def r6G_41 : List (List CBox2) := symMat66 (
  [r6cb 13 2 33 2, r6cb 5 2 10 2, r6cb 3 2 5 2, r6cb 2 2 3 2, r6cb 1 2 2 2, r6cb 1 2 1 2, r6cb 2 2 4 2, r6cb 1 2 2 2, r6cb 1 2 1 2, r6cb 1 2 1 2, r6cb 1 2 1 2, r6cb 2 2 4 2, r6cb 1 2 2 2, r6cb 1 2 1 2, r6cb 0 2 1 2] ++
  [r6cb 0 2 1 2, r6cb 1 2 1 2, r6cb 0 2 1 2, r6cb 0 2 1 2, r6cb 0 2 1 2, r6cb 0 2 1 2, r6cb 1 2 1 2, r6cb 0 2 1 2, r6cb 0 2 1 2, r6cb 0 2 0 2, r6cb 0 2 1 2, r6cb 0 2 1 2, r6cb 0 2 1 2, r6cb 0 2 1 2, r6cb 0 2 1 2] ++
  [r6cb 0 2 1 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 1 2, r6cb 0 2 1 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 1 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 1 2, r6cb 0 2 1 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2])
private def r6G_42 : List (List CBox2) := symMat66 (
  [r6cb 20 2 1 2, r6cb 6 2 0 2, r6cb 3 2 0 2, r6cb 2 2 0 2, r6cb 1 2 0 2, r6cb 1 2 0 2, r6cb 2 2 0 2, r6cb 1 2 0 2, r6cb 1 2 0 2, r6cb 1 2 0 2, r6cb 1 2 0 2, r6cb 2 2 0 2, r6cb 1 2 0 2, r6cb 1 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 1 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 1 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2])
private def r6G_43 : List (List CBox2) := symMat66 (
  [r6cb 5 2 (-10) 2, r6cb 1 2 (-3) 2, r6cb 0 2 (-2) 2, r6cb 0 2 (-1) 2, r6cb 0 2 (-1) 2, r6cb 0 2 0 2, r6cb 0 2 (-1) 2, r6cb 0 2 (-1) 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 (-1) 2, r6cb 0 2 (-1) 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2])
private def r6G_44 : List (List CBox2) := symMat66 (
  [r6cb (-4) 2 (-5) 2, r6cb (-1) 2 (-1) 2, r6cb (-1) 2 (-1) 2, r6cb (-1) 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb (-1) 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb (-1) 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2])
private def r6G_45 : List (List CBox2) := symMat66 (
  [r6cb (-3) 2 1 2, r6cb (-1) 2 0 2, r6cb (-1) 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2])
private def r6G_46 : List (List CBox2) := symMat66 (
  [r6cb 0 2 2 2, r6cb 0 2 1 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2])
private def r6G_47 : List (List CBox2) := symMat66 (
  [r6cb 1 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2])
private def r6G_48 : List (List CBox2) := symMat66 (
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2])
private def r6G_49 : List (List CBox2) := symMat66 (
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2])
private def r6G_50 : List (List CBox2) := symMat66 (
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2])
private def r6G_51 : List (List CBox2) := symMat66 (
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2])
private def r6G_52 : List (List CBox2) := symMat66 (
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2])
private def r6G_53 : List (List CBox2) := symMat66 (
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2])
private def r6G_54 : List (List CBox2) := symMat66 (
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2])
private def r6G_55 : List (List CBox2) := symMat66 (
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2])
private def r6G_56 : List (List CBox2) := symMat66 (
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2])
private def r6G_57 : List (List CBox2) := symMat66 (
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2])
private def r6G_58 : List (List CBox2) := symMat66 (
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2])
private def r6G_59 : List (List CBox2) := symMat66 (
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2])
private def r6G_60 : List (List CBox2) := symMat66 (
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2])
private def r6G_61 : List (List CBox2) := symMat66 (
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2])
private def r6G_62 : List (List CBox2) := symMat66 (
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2])
private def r6G_63 : List (List CBox2) := symMat66 (
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2] ++
  [r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2, r6cb 0 2 0 2])

private def r6FreqGB_0 : List (ℕ × List (List CBox2)) := [(32, r6G_32), (33, r6G_33), (34, r6G_34), (35, r6G_35), (36, r6G_36), (37, r6G_37), (38, r6G_38), (39, r6G_39), (40, r6G_40), (41, r6G_41), (42, r6G_42), (43, r6G_43), (44, r6G_44), (45, r6G_45), (46, r6G_46)]
private def r6FreqGB_1 : List (ℕ × List (List CBox2)) := [(47, r6G_47), (48, r6G_48), (49, r6G_49), (50, r6G_50), (51, r6G_51), (52, r6G_52), (53, r6G_53), (54, r6G_54), (55, r6G_55), (56, r6G_56), (57, r6G_57), (58, r6G_58), (59, r6G_59), (60, r6G_60), (61, r6G_61)]
private def r6FreqGB_2 : List (ℕ × List (List CBox2)) := [(62, r6G_62), (63, r6G_63)]
def r6FreqGB : List (ℕ × List (List CBox2)) := r6FreqGB_0 ++ r6FreqGB_1 ++ r6FreqGB_2

end PrimeGap186
