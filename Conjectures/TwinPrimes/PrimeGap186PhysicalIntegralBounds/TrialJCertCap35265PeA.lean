import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap35265Tail

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186 Complex

private lemma diag_1_jRem : decide ((jRemBox1400Iter 0 24).lo ≤ (jRemBox1400Iter 0 24).hi) = true := by decide +kernel
private lemma diag_2_cbExp : decide ((cbExpNegRootTight2 0 1331 0).re.lo ≤ (cbExpNegRootTight2 0 1331 0).re.hi) = true := by decide +kernel
private lemma diag_3_basis : decide (((evalCBasis (expArgNegBox jM 0 1400 jSigmaNum jSigmaDen) 24).getD 23 (CBox.ofIBox (IBox.ofInt 0))).re.lo ≤ ((evalCBasis (expArgNegBox jM 0 1400 jSigmaNum jSigmaDen) 24).getD 23 (CBox.ofIBox (IBox.ofInt 0))).re.hi) = true := by decide +kernel
private lemma diag_4_oneCommon :
    let r := (evalPBlocksFoldTight10_2 0 24 0 (pCommonBlocks15.take 1) (List.replicate 13 (CBox.ofIBox (IBox.ofInt 0)))).getD 0 (CBox.ofIBox (IBox.ofInt 0))
    decide (r.re.lo ≤ r.re.hi) = true := by decide +kernel
private lemma diag_5_oneTail :
    let r := (evalPBlocksFoldTight10_2 0 24 35265 (cap35265TailBlocks.take 1) (List.replicate 13 (CBox.ofIBox (IBox.ofInt 0)))).getD 0 (CBox.ofIBox (IBox.ofInt 0))
    decide (r.re.lo ≤ r.re.hi) = true := by decide +kernel
private lemma diag_6_oneCommonEq :
    let r := (evalPBlocksFoldTight10_2 0 24 0 (pCommonBlocks15.take 1) (List.replicate 13 (CBox.ofIBox (IBox.ofInt 0))))
    decide (r = r) = true := by decide +kernel

end PrimeGap186PhysicalIntegralBounds
