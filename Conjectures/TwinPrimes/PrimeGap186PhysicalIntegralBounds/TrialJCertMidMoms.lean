import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertMidMomsData
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertMidMomsA
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertMidMomsB

namespace PrimeGap186

section TrialJCertMidMoms

private lemma common35P0Moms_ok_24 : common35P0Moms.getD 24 [] = commonBlockMomsCompute 24 18 := by decide +kernel
private lemma common35P0Moms_ok_25 : common35P0Moms.getD 25 [] = commonBlockMomsCompute 25 18 := by decide +kernel
private lemma common35P0Moms_ok_26 : common35P0Moms.getD 26 [] = commonBlockMomsCompute 26 18 := by decide +kernel
private lemma common35P0Moms_ok_27 : common35P0Moms.getD 27 [] = commonBlockMomsCompute 27 18 := by decide +kernel
private lemma common35P0Moms_ok_28 : common35P0Moms.getD 28 [] = commonBlockMomsCompute 28 18 := by decide +kernel
private lemma common35P0Moms_ok_29 : common35P0Moms.getD 29 [] = commonBlockMomsCompute 29 18 := by decide +kernel
private lemma common35P0Moms_ok_30 : common35P0Moms.getD 30 [] = commonBlockMomsCompute 30 18 := by decide +kernel
private lemma common35P0Moms_ok_31 : common35P0Moms.getD 31 [] = commonBlockMomsCompute 31 18 := by decide +kernel
private lemma common35P0Moms_ok_32 : common35P0Moms.getD 32 [] = commonBlockMomsCompute 32 18 := by decide +kernel
private lemma common35P0Moms_ok_33 : common35P0Moms.getD 33 [] = commonBlockMomsCompute 33 18 := by decide +kernel
private lemma common35P0Moms_ok_34 : common35P0Moms.getD 34 [] = commonBlockMomsCompute 34 18 := by decide +kernel

lemma common35P0Moms_eq (idx : ℕ) (hidx : idx < 35) :
    common35P0Moms.getD idx [] = commonBlockMomsCompute idx 18 := by
  match idx with
  | 0 => exact common35P0Moms_ok_0
  | 1 => exact common35P0Moms_ok_1
  | 2 => exact common35P0Moms_ok_2
  | 3 => exact common35P0Moms_ok_3
  | 4 => exact common35P0Moms_ok_4
  | 5 => exact common35P0Moms_ok_5
  | 6 => exact common35P0Moms_ok_6
  | 7 => exact common35P0Moms_ok_7
  | 8 => exact common35P0Moms_ok_8
  | 9 => exact common35P0Moms_ok_9
  | 10 => exact common35P0Moms_ok_10
  | 11 => exact common35P0Moms_ok_11
  | 12 => exact common35P0Moms_ok_12
  | 13 => exact common35P0Moms_ok_13
  | 14 => exact common35P0Moms_ok_14
  | 15 => exact common35P0Moms_ok_15
  | 16 => exact common35P0Moms_ok_16
  | 17 => exact common35P0Moms_ok_17
  | 18 => exact common35P0Moms_ok_18
  | 19 => exact common35P0Moms_ok_19
  | 20 => exact common35P0Moms_ok_20
  | 21 => exact common35P0Moms_ok_21
  | 22 => exact common35P0Moms_ok_22
  | 23 => exact common35P0Moms_ok_23
  | 24 => exact common35P0Moms_ok_24
  | 25 => exact common35P0Moms_ok_25
  | 26 => exact common35P0Moms_ok_26
  | 27 => exact common35P0Moms_ok_27
  | 28 => exact common35P0Moms_ok_28
  | 29 => exact common35P0Moms_ok_29
  | 30 => exact common35P0Moms_ok_30
  | 31 => exact common35P0Moms_ok_31
  | 32 => exact common35P0Moms_ok_32
  | 33 => exact common35P0Moms_ok_33
  | 34 => exact common35P0Moms_ok_34
  | _ + 35 => omega

end TrialJCertMidMoms

end PrimeGap186
