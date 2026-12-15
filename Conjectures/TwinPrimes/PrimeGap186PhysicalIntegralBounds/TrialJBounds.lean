import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCapsA
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCapsB

namespace PrimeGap186

open PrimeGap186PhysicalIntegralBounds

/-- Certified lower bound on `PrimeGap186.trialJLambdaH`. -/
theorem trialJLambdaH_lower : (90248755123 : ℝ) / (10 : ℝ) ^ 24 ≤ PrimeGap186.trialJLambdaH := by
  have hA := capsA_sum_lower
  have hB := capsB_sum_lower
  have hsum : (4787275126402 : ℝ) / (10 : ℝ) ^ 9 ≤
      jCapSum 98264 (normWeight 68225) jWeight68225 +
      jCapSum 98264 (normWeight 49152) jWeight49152 +
      jCapSum 98264 (normWeight 46580) jWeight46580 +
      jCapSum 87250 (normWeight 44976) jWeight44976 +
      jCapSum 89915 (normWeightLo 35419) jWeight35419 +
      jCapSum 87195 (normWeight 44781) jWeight44781 +
      jCapSum 89525 (normWeightLo 35265) jWeight35265 := by
    linarith
  have hbern : 1 + (40 : ℕ) * (-18 / (212181325411850 : ℝ)) ≤
      ((cNorm : ℝ) / ((trialMesh : ℝ) * (trialProfileNormalizer : ℝ))) ^ 40 := by
    have h1 : (212181325411832 : ℝ) / 212181325411850 = 1 + (-18 / (212181325411850 : ℝ)) := by
      norm_num
    have hge : (-1 : ℝ) ≤ -18 / (212181325411850 : ℝ) := by norm_num
    have hb := one_add_mul_le_pow hge 40
    rw [← h1] at hb
    exact hb.trans normFactor_bounds.1
  have hpref_pos : (0 : ℝ) ≤ 40 / ((cNorm : ℝ) * (10000000000 : ℝ) ^ 2) := by
    unfold cNorm; norm_num
  have hbern_nn : (0 : ℝ) ≤ 1 + (40 : ℕ) * (-18 / (212181325411850 : ℝ)) := by norm_num
  have hsum_nn : (0 : ℝ) ≤ (4787275126402 : ℝ) / (10 : ℝ) ^ 9 := by norm_num
  have hmul1 : (40 / ((cNorm : ℝ) * (10000000000 : ℝ) ^ 2)) *
      (1 + (40 : ℕ) * (-18 / (212181325411850 : ℝ))) ≤
      (40 / ((cNorm : ℝ) * (10000000000 : ℝ) ^ 2)) *
      ((cNorm : ℝ) / ((trialMesh : ℝ) * (trialProfileNormalizer : ℝ))) ^ 40 :=
    mul_le_mul_of_nonneg_left hbern hpref_pos
  have hmul2 : (40 / ((cNorm : ℝ) * (10000000000 : ℝ) ^ 2)) *
      (1 + (40 : ℕ) * (-18 / (212181325411850 : ℝ))) * ((4787275126402 : ℝ) / (10 : ℝ) ^ 9) ≤
      (40 / ((cNorm : ℝ) * (10000000000 : ℝ) ^ 2)) *
      ((cNorm : ℝ) / ((trialMesh : ℝ) * (trialProfileNormalizer : ℝ))) ^ 40 *
      (jCapSum 98264 (normWeight 68225) jWeight68225 +
       jCapSum 98264 (normWeight 49152) jWeight49152 +
       jCapSum 98264 (normWeight 46580) jWeight46580 +
       jCapSum 87250 (normWeight 44976) jWeight44976 +
       jCapSum 89915 (normWeightLo 35419) jWeight35419 +
       jCapSum 87195 (normWeight 44781) jWeight44781 +
       jCapSum 89525 (normWeightLo 35265) jWeight35265) :=
    mul_le_mul hmul1 hsum hsum_nn (mul_nonneg hpref_pos (hbern_nn.trans hbern))
  have hnum : (90248755123 : ℝ) / (10 : ℝ) ^ 24 ≤
      (40 / ((cNorm : ℝ) * (10000000000 : ℝ) ^ 2)) *
      (1 + (40 : ℕ) * (-18 / (212181325411850 : ℝ))) * ((4787275126402 : ℝ) / (10 : ℝ) ^ 9) := by
    unfold cNorm; norm_num
  exact (hnum.trans hmul2).trans trialJLambdaH_ge_seven_caps_lo

end PrimeGap186
