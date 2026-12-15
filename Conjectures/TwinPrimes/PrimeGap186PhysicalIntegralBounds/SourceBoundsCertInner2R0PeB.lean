import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2MomCert

namespace PrimeGap186

private def r0cb (a da b db : ℤ) : CBox2 := cbw 10000000000 a da b db

private def r0G_32 : List (List CBox2) := symMat66 (
  [r0cb (-457134809) 2 (-769373493) 2, r0cb 965090 2 (-1265171) 2, r0cb 49477 2 (-17721) 2, r0cb 2644 2 110 2, r0cb 203 2 (-150) 2, r0cb 77 2 (-123) 2, r0cb 4629 2 762 2, r0cb 242 2 (-106) 2, r0cb 78 2 (-120) 2, r0cb 77 2 (-121) 2, r0cb 80 2 (-113) 2, r0cb 4629 2 762 2, r0cb 242 2 (-106) 2, r0cb 78 2 (-120) 2, r0cb 64 2 (-73) 2] ++
  [r0cb 57 2 (-45) 2, r0cb 80 2 (-113) 2, r0cb 64 2 (-73) 2, r0cb 57 2 (-45) 2, r0cb 57 2 (-45) 2, r0cb 58 2 (-45) 2, r0cb 77 2 (-121) 2, r0cb 64 2 (-73) 2, r0cb 57 2 (-45) 2, r0cb 52 2 (-31) 2, r0cb 64 2 (-73) 2, r0cb 57 2 (-45) 2, r0cb 52 2 (-31) 2, r0cb 52 2 (-31) 2, r0cb 52 2 (-31) 2] ++
  [r0cb 57 2 (-45) 2, r0cb 52 2 (-31) 2, r0cb 47 2 (-23) 2, r0cb 57 2 (-45) 2, r0cb 52 2 (-31) 2, r0cb 47 2 (-23) 2, r0cb 47 2 (-23) 2, r0cb 47 2 (-23) 2, r0cb 47 2 (-23) 2, r0cb 43 2 (-19) 2, r0cb 52 2 (-31) 2, r0cb 47 2 (-23) 2, r0cb 43 2 (-18) 2, r0cb 43 2 (-19) 2, r0cb 44 2 (-18) 2] ++
  [r0cb 40 2 (-16) 2, r0cb 47 2 (-23) 2, r0cb 43 2 (-18) 2, r0cb 40 2 (-16) 2, r0cb 40 2 (-16) 2, r0cb 40 2 (-16) 2, r0cb 58 2 (-45) 2, r0cb 52 2 (-31) 2, r0cb 47 2 (-23) 2, r0cb 47 2 (-23) 2, r0cb 48 2 (-23) 2, r0cb 47 2 (-23) 2, r0cb 44 2 (-18) 2, r0cb 43 2 (-18) 2, r0cb 44 2 (-18) 2] ++
  [r0cb 40 2 (-16) 2, r0cb 40 2 (-16) 2, r0cb 40 2 (-16) 2, r0cb 40 2 (-16) 2, r0cb 40 2 (-16) 2, r0cb 40 2 (-15) 2])
private def r0G_33 : List (List CBox2) := symMat66 (
  [r0cb 75247778 2 (-524922190) 2, r0cb 849261 2 (-133029) 2, r0cb 23500 2 13994 2, r0cb 468 2 1460 2, r0cb (-50) 2 174 2, r0cb (-8) 2 49 2, r0cb 876 2 2451 2, r0cb (-57) 2 203 2, r0cb (-9) 2 50 2, r0cb (-8) 2 50 2, r0cb (-13) 2 52 2, r0cb 876 2 2451 2, r0cb (-57) 2 203 2, r0cb (-9) 2 50 2, r0cb 14 2 23 2] ++
  [r0cb 22 2 13 2, r0cb (-13) 2 52 2, r0cb 13 2 23 2, r0cb 22 2 13 2, r0cb 22 2 13 2, r0cb 22 2 13 2, r0cb (-8) 2 50 2, r0cb 14 2 23 2, r0cb 22 2 13 2, r0cb 26 2 8 2, r0cb 13 2 23 2, r0cb 22 2 13 2, r0cb 25 2 8 2, r0cb 26 2 8 2, r0cb 25 2 8 2] ++
  [r0cb 22 2 13 2, r0cb 26 2 8 2, r0cb 26 2 6 2, r0cb 22 2 13 2, r0cb 25 2 8 2, r0cb 26 2 6 2, r0cb 26 2 6 2, r0cb 26 2 6 2, r0cb 26 2 6 2, r0cb 25 2 5 2, r0cb 25 2 8 2, r0cb 26 2 6 2, r0cb 25 2 5 2, r0cb 25 2 5 2, r0cb 25 2 5 2] ++
  [r0cb 24 2 4 2, r0cb 26 2 6 2, r0cb 25 2 5 2, r0cb 24 2 4 2, r0cb 24 2 4 2, r0cb 24 2 4 2, r0cb 22 2 13 2, r0cb 25 2 8 2, r0cb 26 2 6 2, r0cb 26 2 6 2, r0cb 26 2 6 2, r0cb 26 2 6 2, r0cb 25 2 5 2, r0cb 25 2 5 2, r0cb 25 2 5 2] ++
  [r0cb 24 2 4 2, r0cb 24 2 4 2, r0cb 24 2 4 2, r0cb 24 2 4 2, r0cb 24 2 4 2, r0cb 24 2 4 2])
private def r0G_34 : List (List CBox2) := symMat66 (
  [r0cb 222640870 2 (-221834924) 2, r0cb 387527 2 244158 2, r0cb 3560 2 13637 2, r0cb (-154) 2 678 2, r0cb 52 2 37 2, r0cb 49 2 12 2, r0cb (-369) 2 1170 2, r0cb 39 2 44 2, r0cb 48 2 12 2, r0cb 49 2 12 2, r0cb 47 2 12 2, r0cb (-369) 2 1170 2, r0cb 39 2 44 2, r0cb 48 2 12 2, r0cb 33 2 12 2] ++
  [r0cb 24 2 11 2, r0cb 47 2 12 2, r0cb 33 2 12 2, r0cb 24 2 11 2, r0cb 24 2 11 2, r0cb 24 2 11 2, r0cb 49 2 12 2, r0cb 33 2 12 2, r0cb 24 2 11 2, r0cb 19 2 10 2, r0cb 33 2 12 2, r0cb 24 2 11 2, r0cb 19 2 10 2, r0cb 19 2 10 2, r0cb 19 2 11 2] ++
  [r0cb 24 2 11 2, r0cb 19 2 10 2, r0cb 16 2 10 2, r0cb 24 2 11 2, r0cb 19 2 10 2, r0cb 16 2 10 2, r0cb 16 2 10 2, r0cb 16 2 10 2, r0cb 16 2 10 2, r0cb 14 2 9 2, r0cb 19 2 11 2, r0cb 16 2 10 2, r0cb 14 2 9 2, r0cb 14 2 9 2, r0cb 14 2 9 2] ++
  [r0cb 12 2 8 2, r0cb 16 2 10 2, r0cb 14 2 9 2, r0cb 12 2 8 2, r0cb 12 2 8 2, r0cb 12 2 8 2, r0cb 24 2 11 2, r0cb 19 2 11 2, r0cb 16 2 10 2, r0cb 16 2 10 2, r0cb 16 2 10 2, r0cb 16 2 10 2, r0cb 14 2 9 2, r0cb 14 2 9 2, r0cb 14 2 9 2] ++
  [r0cb 12 2 8 2, r0cb 12 2 8 2, r0cb 12 2 8 2, r0cb 12 2 8 2, r0cb 12 2 8 2, r0cb 12 2 8 2])
private def r0G_35 : List (List CBox2) := symMat66 (
  [r0cb 184513381 2 (-31755679) 2, r0cb 78452 2 226688 2, r0cb (-3838) 2 5854 2, r0cb (-430) 2 76 2, r0cb (-47) 2 (-15) 2, r0cb (-9) 2 (-1) 2, r0cb (-670) 2 179 2, r0cb (-53) 2 (-18) 2, r0cb (-9) 2 (-1) 2, r0cb (-9) 2 (-1) 2, r0cb (-9) 2 (-2) 2, r0cb (-670) 2 179 2, r0cb (-53) 2 (-18) 2, r0cb (-9) 2 (-1) 2, r0cb 0 2 5 2] ++
  [r0cb 3 2 7 2, r0cb (-9) 2 (-2) 2, r0cb 0 2 5 2, r0cb 3 2 7 2, r0cb 3 2 7 2, r0cb 3 2 7 2, r0cb (-9) 2 (-1) 2, r0cb 0 2 5 2, r0cb 3 2 7 2, r0cb 4 2 8 2, r0cb 0 2 5 2, r0cb 3 2 7 2, r0cb 4 2 8 2, r0cb 4 2 8 2, r0cb 4 2 8 2] ++
  [r0cb 3 2 7 2, r0cb 4 2 8 2, r0cb 4 2 8 2, r0cb 3 2 7 2, r0cb 4 2 8 2, r0cb 4 2 8 2, r0cb 4 2 8 2, r0cb 4 2 8 2, r0cb 4 2 8 2, r0cb 4 2 8 2, r0cb 4 2 8 2, r0cb 4 2 8 2, r0cb 4 2 8 2, r0cb 4 2 8 2, r0cb 4 2 8 2] ++
  [r0cb 4 2 7 2, r0cb 4 2 8 2, r0cb 4 2 8 2, r0cb 4 2 7 2, r0cb 4 2 7 2, r0cb 4 2 7 2, r0cb 3 2 7 2, r0cb 4 2 8 2, r0cb 4 2 8 2, r0cb 4 2 8 2, r0cb 4 2 8 2, r0cb 4 2 8 2, r0cb 4 2 8 2, r0cb 4 2 8 2, r0cb 4 2 8 2] ++
  [r0cb 4 2 7 2, r0cb 4 2 7 2, r0cb 4 2 7 2, r0cb 4 2 7 2, r0cb 4 2 7 2, r0cb 4 2 7 2])
private def r0G_36 : List (List CBox2) := symMat66 (
  [r0cb 103048419 2 45287639 2, r0cb (-35843) 2 119890 2, r0cb (-3259) 2 894 2, r0cb (-154) 2 (-56) 2, r0cb 2 2 17 2, r0cb 4 2 17 2, r0cb (-275) 2 (-90) 2, r0cb 1 2 14 2, r0cb 4 2 17 2, r0cb 4 2 17 2, r0cb 4 2 16 2, r0cb (-275) 2 (-90) 2, r0cb 1 2 14 2, r0cb 4 2 17 2, r0cb 2 2 12 2] ++
  [r0cb 2 2 9 2, r0cb 4 2 16 2, r0cb 2 2 12 2, r0cb 2 2 9 2, r0cb 2 2 9 2, r0cb 2 2 9 2, r0cb 4 2 17 2, r0cb 3 2 12 2, r0cb 2 2 9 2, r0cb 1 2 7 2, r0cb 2 2 12 2, r0cb 2 2 9 2, r0cb 1 2 7 2, r0cb 1 2 7 2, r0cb 1 2 7 2] ++
  [r0cb 2 2 9 2, r0cb 1 2 7 2, r0cb 1 2 6 2, r0cb 2 2 9 2, r0cb 1 2 7 2, r0cb 1 2 6 2, r0cb 1 2 6 2, r0cb 1 2 6 2, r0cb 1 2 6 2, r0cb 1 2 6 2, r0cb 1 2 7 2, r0cb 1 2 6 2, r0cb 1 2 6 2, r0cb 1 2 6 2, r0cb 1 2 6 2] ++
  [r0cb 1 2 5 2, r0cb 1 2 6 2, r0cb 1 2 6 2, r0cb 1 2 5 2, r0cb 1 2 5 2, r0cb 1 2 5 2, r0cb 2 2 9 2, r0cb 1 2 7 2, r0cb 1 2 6 2, r0cb 1 2 6 2, r0cb 1 2 6 2, r0cb 1 2 6 2, r0cb 1 2 6 2, r0cb 1 2 6 2, r0cb 1 2 6 2] ++
  [r0cb 1 2 5 2, r0cb 1 2 5 2, r0cb 1 2 5 2, r0cb 1 2 5 2, r0cb 1 2 5 2, r0cb 1 2 5 2])
private def r0G_37 : List (List CBox2) := symMat66 (
  [r0cb 38522678 2 56635780 2, r0cb (-49385) 2 41921 2, r0cb (-1363) 2 (-848) 2, r0cb (-14) 2 (-122) 2, r0cb 4 2 (-13) 2, r0cb 1 2 (-1) 2, r0cb (-52) 2 (-168) 2, r0cb 5 2 (-14) 2, r0cb 1 2 (-1) 2, r0cb 1 2 (-1) 2, r0cb 1 2 (-1) 2, r0cb (-52) 2 (-168) 2, r0cb 5 2 (-14) 2, r0cb 1 2 (-1) 2, r0cb 0 2 2 2] ++
  [r0cb 0 2 3 2, r0cb 1 2 (-1) 2, r0cb 0 2 2 2, r0cb 0 2 3 2, r0cb 0 2 3 2, r0cb 0 2 3 2, r0cb 1 2 (-1) 2, r0cb 0 2 2 2, r0cb 0 2 3 2, r0cb (-1) 2 3 2, r0cb 0 2 2 2, r0cb 0 2 3 2, r0cb (-1) 2 3 2, r0cb (-1) 2 3 2, r0cb (-1) 2 3 2] ++
  [r0cb 0 2 3 2, r0cb (-1) 2 3 2, r0cb (-1) 2 3 2, r0cb 0 2 3 2, r0cb (-1) 2 3 2, r0cb (-1) 2 3 2, r0cb (-1) 2 3 2, r0cb (-1) 2 3 2, r0cb (-1) 2 3 2, r0cb (-1) 2 3 2, r0cb (-1) 2 3 2, r0cb (-1) 2 3 2, r0cb (-1) 2 3 2, r0cb (-1) 2 3 2, r0cb (-1) 2 3 2] ++
  [r0cb (-1) 2 3 2, r0cb (-1) 2 3 2, r0cb (-1) 2 3 2, r0cb (-1) 2 3 2, r0cb (-1) 2 3 2, r0cb (-1) 2 3 2, r0cb 0 2 3 2, r0cb (-1) 2 3 2, r0cb (-1) 2 3 2, r0cb (-1) 2 3 2, r0cb (-1) 2 3 2, r0cb (-1) 2 3 2, r0cb (-1) 2 3 2, r0cb (-1) 2 3 2, r0cb (-1) 2 3 2] ++
  [r0cb (-1) 2 3 2, r0cb (-1) 2 3 2, r0cb (-1) 2 3 2, r0cb (-1) 2 3 2, r0cb (-1) 2 3 2, r0cb (-1) 2 3 2])
private def r0G_38 : List (List CBox2) := symMat66 (
  [r0cb 2498052 2 42193505 2, r0cb (-33278) 2 6254 2, r0cb (-210) 2 (-672) 2, r0cb 20 2 (-32) 2, r0cb (-4) 2 5 2, r0cb (-4) 2 4 2, r0cb 14 2 (-60) 2, r0cb (-3) 2 5 2, r0cb (-4) 2 5 2, r0cb (-4) 2 5 2, r0cb (-4) 2 5 2, r0cb 14 2 (-60) 2, r0cb (-3) 2 5 2, r0cb (-4) 2 5 2, r0cb (-3) 2 3 2] ++
  [r0cb (-2) 2 2 2, r0cb (-4) 2 5 2, r0cb (-3) 2 3 2, r0cb (-2) 2 2 2, r0cb (-2) 2 2 2, r0cb (-2) 2 2 2, r0cb (-4) 2 5 2, r0cb (-3) 2 3 2, r0cb (-2) 2 2 2, r0cb (-1) 2 2 2, r0cb (-3) 2 3 2, r0cb (-2) 2 2 2, r0cb (-1) 2 2 2, r0cb (-1) 2 2 2, r0cb (-1) 2 2 2] ++
  [r0cb (-2) 2 2 2, r0cb (-1) 2 2 2, r0cb (-1) 2 2 2, r0cb (-2) 2 2 2, r0cb (-1) 2 2 2, r0cb (-1) 2 2 2, r0cb (-1) 2 2 2, r0cb (-1) 2 2 2, r0cb (-1) 2 2 2, r0cb (-1) 2 2 2, r0cb (-1) 2 2 2, r0cb (-1) 2 2 2, r0cb (-1) 2 2 2, r0cb (-1) 2 2 2, r0cb (-1) 2 2 2] ++
  [r0cb (-1) 2 1 2, r0cb (-1) 2 2 2, r0cb (-1) 2 2 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-2) 2 2 2, r0cb (-1) 2 2 2, r0cb (-1) 2 2 2, r0cb (-1) 2 2 2, r0cb (-1) 2 2 2, r0cb (-1) 2 2 2, r0cb (-1) 2 2 2, r0cb (-1) 2 2 2, r0cb (-1) 2 2 2] ++
  [r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2])
private def r0G_39 : List (List CBox2) := symMat66 (
  [r0cb (-11784107) 2 23704249 2, r0cb (-17145) 2 (-4911) 2, r0cb 190 2 (-263) 2, r0cb 37 2 (-5) 2, r0cb 5 2 1 2, r0cb 1 2 1 2, r0cb 40 2 (-19) 2, r0cb 5 2 1 2, r0cb 1 2 1 2, r0cb 1 2 1 2, r0cb 1 2 1 2, r0cb 40 2 (-19) 2, r0cb 5 2 1 2, r0cb 1 2 1 2, r0cb 0 2 1 2] ++
  [r0cb (-1) 2 1 2, r0cb 1 2 1 2, r0cb 0 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb 1 2 1 2, r0cb 0 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb 0 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2] ++
  [r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2] ++
  [r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2] ++
  [r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2, r0cb (-1) 2 1 2])
private def r0G_40 : List (List CBox2) := symMat66 (
  [r0cb (-13857919) 2 9549536 2, r0cb (-7559) 2 (-6135) 2, r0cb 127 2 (-1) 2, r0cb 7 2 8 2, r0cb (-3) 2 0 2, r0cb (-2) 2 0 2, r0cb 12 2 2 2, r0cb (-3) 2 0 2, r0cb (-2) 2 0 2, r0cb (-2) 2 0 2, r0cb (-2) 2 0 2, r0cb 12 2 2 2, r0cb (-3) 2 0 2, r0cb (-2) 2 0 2, r0cb (-1) 2 0 2] ++
  [r0cb (-1) 2 0 2, r0cb (-2) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-2) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2] ++
  [r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2] ++
  [r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2] ++
  [r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2, r0cb (-1) 2 0 2])
private def r0G_41 : List (List CBox2) := symMat66 (
  [r0cb (-10792894) 2 1180998 2, r0cb (-2812) 2 (-4741) 2, r0cb 32 2 77 2, r0cb 3 2 12 2, r0cb 0 2 2 2, r0cb 0 2 1 2, r0cb 7 2 10 2, r0cb 0 2 2 2, r0cb 0 2 1 2, r0cb 0 2 1 2, r0cb 0 2 1 2, r0cb 7 2 10 2, r0cb 0 2 2 2, r0cb 0 2 1 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 1 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 1 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2])
private def r0G_42 : List (List CBox2) := symMat66 (
  [r0cb (-6607283) 2 (-2609003) 2, r0cb (-727) 2 (-3273) 2, r0cb (-38) 2 42 2, r0cb (-4) 2 3 2, r0cb (-1) 2 (-1) 2, r0cb 0 2 (-1) 2, r0cb (-1) 2 2 2, r0cb (-1) 2 (-1) 2, r0cb 0 2 (-1) 2, r0cb 0 2 (-1) 2, r0cb 0 2 (-1) 2, r0cb (-1) 2 2 2, r0cb (-1) 2 (-1) 2, r0cb 0 2 (-1) 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 (-1) 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 (-1) 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2])
private def r0G_43 : List (List CBox2) := symMat66 (
  [r0cb (-3095408) 2 (-3550360) 2, r0cb 186 2 (-2148) 2, r0cb (-51) 2 6 2, r0cb (-4) 2 2 2, r0cb (-1) 2 1 2, r0cb 0 2 0 2, r0cb (-2) 2 3 2, r0cb (-1) 2 1 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb (-2) 2 3 2, r0cb (-1) 2 1 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2])
private def r0G_44 : List (List CBox2) := symMat66 (
  [r0cb (-767245) 2 (-3068322) 2, r0cb 585 2 (-1364) 2, r0cb (-32) 2 (-25) 2, r0cb (-2) 2 (-2) 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb (-1) 2 (-1) 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb (-1) 2 (-1) 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2])
private def r0G_45 : List (List CBox2) := symMat66 (
  [r0cb 474788 2 (-2095715) 2, r0cb 714 2 (-777) 2, r0cb (-12) 2 (-31) 2, r0cb (-2) 2 (-1) 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb (-1) 2 (-1) 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb (-1) 2 (-1) 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2])
private def r0G_46 : List (List CBox2) := symMat66 (
  [r0cb 936985 2 (-1140395) 2, r0cb 696 2 (-345) 2, r0cb 7 2 (-25) 2, r0cb 0 2 (-1) 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 (-1) 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 (-1) 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2])
private def r0G_47 : List (List CBox2) := symMat66 (
  [r0cb 935126 2 (-417196) 2, r0cb 577 2 (-43) 2, r0cb 14 2 (-15) 2, r0cb 0 2 (-1) 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 (-1) 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 (-1) 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2])
private def r0G_48 : List (List CBox2) := symMat66 (
  [r0cb 716179 2 30981 2, r0cb 413 2 145 2, r0cb 15 2 (-4) 2, r0cb 1 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2])
private def r0G_49 : List (List CBox2) := symMat66 (
  [r0cb 442337 2 245431 2, r0cb 240 2 229 2, r0cb 11 2 3 2, r0cb 1 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2])
private def r0G_50 : List (List CBox2) := symMat66 (
  [r0cb 202819 2 296746 2, r0cb 90 2 237 2, r0cb 6 2 7 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2])
private def r0G_51 : List (List CBox2) := symMat66 (
  [r0cb 34011 2 254574 2, r0cb (-17) 2 193 2, r0cb 2 2 7 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2])
private def r0G_52 : List (List CBox2) := symMat66 (
  [r0cb (-60874) 2 173983 2, r0cb (-79) 2 125 2, r0cb (-2) 2 5 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2])
private def r0G_53 : List (List CBox2) := symMat66 (
  [r0cb (-96005) 2 91583 2, r0cb (-97) 2 57 2, r0cb (-3) 2 3 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2])
private def r0G_54 : List (List CBox2) := symMat66 (
  [r0cb (-91769) 2 27005 2, r0cb (-86) 2 3 2, r0cb (-3) 2 1 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2])
private def r0G_55 : List (List CBox2) := symMat66 (
  [r0cb (-67704) 2 (-13206) 2, r0cb (-58) 2 (-29) 2, r0cb (-2) 2 (-1) 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2])
private def r0G_56 : List (List CBox2) := symMat66 (
  [r0cb (-38800) 2 (-31023) 2, r0cb (-28) 2 (-41) 2, r0cb (-1) 2 (-1) 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2])
private def r0G_57 : List (List CBox2) := symMat66 (
  [r0cb (-14289) 2 (-32696) 2, r0cb (-3) 2 (-37) 2, r0cb 0 2 (-1) 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2])
private def r0G_58 : List (List CBox2) := symMat66 (
  [r0cb 1890 2 (-25457) 2, r0cb 12 2 (-24) 2, r0cb 0 2 (-1) 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2])
private def r0G_59 : List (List CBox2) := symMat66 (
  [r0cb 9667 2 (-15384) 2, r0cb 17 2 (-11) 2, r0cb 1 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2])
private def r0G_60 : List (List CBox2) := symMat66 (
  [r0cb 11132 2 (-6421) 2, r0cb 14 2 (-1) 2, r0cb 1 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2])
private def r0G_61 : List (List CBox2) := symMat66 (
  [r0cb 9020 2 (-346) 2, r0cb 9 2 5 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2])
private def r0G_62 : List (List CBox2) := symMat66 (
  [r0cb 5684 2 2699 2, r0cb 4 2 6 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2])
private def r0G_63 : List (List CBox2) := symMat66 (
  [r0cb 2638 2 3462 2, r0cb 0 2 5 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2] ++
  [r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2, r0cb 0 2 0 2])

private def r0FreqGB_0 : List (ℕ × List (List CBox2)) := [(32, r0G_32), (33, r0G_33), (34, r0G_34), (35, r0G_35), (36, r0G_36), (37, r0G_37), (38, r0G_38), (39, r0G_39), (40, r0G_40), (41, r0G_41), (42, r0G_42), (43, r0G_43), (44, r0G_44), (45, r0G_45), (46, r0G_46)]
private def r0FreqGB_1 : List (ℕ × List (List CBox2)) := [(47, r0G_47), (48, r0G_48), (49, r0G_49), (50, r0G_50), (51, r0G_51), (52, r0G_52), (53, r0G_53), (54, r0G_54), (55, r0G_55), (56, r0G_56), (57, r0G_57), (58, r0G_58), (59, r0G_59), (60, r0G_60), (61, r0G_61)]
private def r0FreqGB_2 : List (ℕ × List (List CBox2)) := [(62, r0G_62), (63, r0G_63)]
def r0FreqGB : List (ℕ × List (List CBox2)) := r0FreqGB_0 ++ r0FreqGB_1 ++ r0FreqGB_2

end PrimeGap186
