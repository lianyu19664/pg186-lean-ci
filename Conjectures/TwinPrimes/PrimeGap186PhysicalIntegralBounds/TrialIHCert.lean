import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLo1
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLo2
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLo3
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLo4
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLo5
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLo6
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLo7
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLo8
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLo9
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLo10
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLo11
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLo12
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertMid
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertAlias

open scoped BigOperators
open Real Complex

namespace PrimeGap186

section TrialIHCert

/-- Combined complex 3-shell frequency term at `M = 524288`, `σ = 1 / 4000`. -/
private noncomputable def threeShellTerm (m : ℕ) : ℂ :=
  shellFreqTerm 524288 (1 / 4000) 0 89197 68225 m +
  shellFreqTerm 524288 (1 / 4000) 89197 95599 49152 m +
  shellFreqTerm 524288 (1 / 4000) 95599 98264 46580 m

private lemma threeShellTerm_conj {m : ℕ} (hm : m ≤ 524288) :
    threeShellTerm (524288 - m) = star (threeShellTerm m) := by
  unfold threeShellTerm
  rw [star_add, star_add,
    shellFreqTerm_conj (by norm_num : 0 < 524288) (1 / 4000) 0 89197 68225 hm,
    shellFreqTerm_conj (by norm_num : 0 < 524288) (1 / 4000) 89197 95599 49152 hm,
    shellFreqTerm_conj (by norm_num : 0 < 524288) (1 / 4000) 95599 98264 46580 hm]

private lemma sum_threeShellFreqRe_Ico_eq (a b : ℕ) (ha : 1 ≤ a) :
    ∑ m ∈ Finset.Ico a b, threeShellFreqRe m =
      2 * (∑ m ∈ Finset.Ico a b, (threeShellTerm m).re) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hne : m ≠ 0 := by
    have := (Finset.mem_Ico.mp hm).1
    omega
  unfold threeShellFreqRe threeShellTerm
  simp only [hne, ↓reduceIte]

private lemma sum_threeShellFreqRe_Ico_zero_240 :
    ∑ m ∈ Finset.Ico 0 240, threeShellFreqRe m =
      (threeShellTerm 0).re + 2 * (∑ m ∈ Finset.Ico 1 240, (threeShellTerm m).re) := by
  rw [← Finset.sum_Ico_consecutive threeShellFreqRe (by decide : 0 ≤ 1) (by decide : 1 ≤ 240)]
  have h01 : Finset.Ico 0 1 = {0} := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [h01, Finset.sum_singleton, sum_threeShellFreqRe_Ico_eq 1 240 (le_refl 1)]
  unfold threeShellFreqRe threeShellTerm
  simp only [↓reduceIte, one_mul]

private lemma loSum_all_bounds :
    (1241792791279 : ℝ) / (10 : ℝ) ^ 20 ≤ ∑ m ∈ Finset.Ico 0 240, threeShellFreqRe m ∧
    ∑ m ∈ Finset.Ico 0 240, threeShellFreqRe m ≤ (1241792794037 : ℝ) / (10 : ℝ) ^ 20 := by
  have hsplit : ∑ m ∈ Finset.Ico 0 240, threeShellFreqRe m =
      (∑ m ∈ Finset.Ico 0 20, threeShellFreqRe m) +
      (∑ m ∈ Finset.Ico 20 40, threeShellFreqRe m) +
      (∑ m ∈ Finset.Ico 40 60, threeShellFreqRe m) +
      (∑ m ∈ Finset.Ico 60 80, threeShellFreqRe m) +
      (∑ m ∈ Finset.Ico 80 100, threeShellFreqRe m) +
      (∑ m ∈ Finset.Ico 100 120, threeShellFreqRe m) +
      (∑ m ∈ Finset.Ico 120 140, threeShellFreqRe m) +
      (∑ m ∈ Finset.Ico 140 160, threeShellFreqRe m) +
      (∑ m ∈ Finset.Ico 160 180, threeShellFreqRe m) +
      (∑ m ∈ Finset.Ico 180 200, threeShellFreqRe m) +
      (∑ m ∈ Finset.Ico 200 220, threeShellFreqRe m) +
      (∑ m ∈ Finset.Ico 220 240, threeShellFreqRe m) := by
    rw [← Finset.sum_Ico_consecutive threeShellFreqRe (by decide : 0 ≤ 220) (by decide : 220 ≤ 240),
        ← Finset.sum_Ico_consecutive threeShellFreqRe (by decide : 0 ≤ 200) (by decide : 200 ≤ 220),
        ← Finset.sum_Ico_consecutive threeShellFreqRe (by decide : 0 ≤ 180) (by decide : 180 ≤ 200),
        ← Finset.sum_Ico_consecutive threeShellFreqRe (by decide : 0 ≤ 160) (by decide : 160 ≤ 180),
        ← Finset.sum_Ico_consecutive threeShellFreqRe (by decide : 0 ≤ 140) (by decide : 140 ≤ 160),
        ← Finset.sum_Ico_consecutive threeShellFreqRe (by decide : 0 ≤ 120) (by decide : 120 ≤ 140),
        ← Finset.sum_Ico_consecutive threeShellFreqRe (by decide : 0 ≤ 100) (by decide : 100 ≤ 120),
        ← Finset.sum_Ico_consecutive threeShellFreqRe (by decide : 0 ≤ 80) (by decide : 80 ≤ 100),
        ← Finset.sum_Ico_consecutive threeShellFreqRe (by decide : 0 ≤ 60) (by decide : 60 ≤ 80),
        ← Finset.sum_Ico_consecutive threeShellFreqRe (by decide : 0 ≤ 40) (by decide : 40 ≤ 60),
        ← Finset.sum_Ico_consecutive threeShellFreqRe (by decide : 0 ≤ 20) (by decide : 20 ≤ 40)]
  have h1 := loSum_1_bounds
  have h2 := loSum_2_bounds
  have h3 := loSum_3_bounds
  have h4 := loSum_4_bounds
  have h5 := loSum_5_bounds
  have h6 := loSum_6_bounds
  have h7 := loSum_7_bounds
  have h8 := loSum_8_bounds
  have h9 := loSum_9_bounds
  have h10 := loSum_10_bounds
  have h11 := loSum_11_bounds
  have h12 := loSum_12_bounds
  have hsc : (iScale2 : ℝ) = (10 : ℝ) ^ 20 := by unfold iScale2; norm_num
  rw [hsc] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  rw [hsplit]
  constructor <;> linarith

private lemma dft_sum_eq_three_regions :
    ∑ m ∈ Finset.range 524288, (threeShellTerm m).re =
      (∑ m ∈ Finset.Ico 0 240, threeShellFreqRe m) +
      (∑ m ∈ Finset.Ico 240 900, threeShellFreqRe m) +
      ((∑ m ∈ Finset.Ico 900 262144, threeShellFreqRe m) + (threeShellTerm 262144).re) := by
  have h2H : (524288 : ℕ) = 2 * 262144 := by decide
  have hconj : ∀ m, 1 ≤ m → m < 262144 → threeShellTerm (2 * 262144 - m) = star (threeShellTerm m) := by
    intro m _ hm
    rw [← h2H]
    exact threeShellTerm_conj (by omega)
  have hreg := dft_sum_re_three_region (H := 262144) (K := 240) (m_hi := 900)
    (by decide) (by decide) (by decide) threeShellTerm hconj
  rw [Complex.re_sum, ← h2H] at hreg
  rw [hreg, sum_threeShellFreqRe_Ico_zero_240,
    sum_threeShellFreqRe_Ico_eq 240 900 (by decide),
    sum_threeShellFreqRe_Ico_eq 900 262144 (by decide)]
  ring

private lemma dft_sum_bounds :
    (1241792791279 : ℝ) / (10 : ℝ) ^ 20 - (22 : ℝ) / (10 : ℝ) ^ 19 - (2 : ℝ) / (10 : ℝ) ^ 21 ≤
      ∑ m ∈ Finset.range 524288, (threeShellTerm m).re ∧
    ∑ m ∈ Finset.range 524288, (threeShellTerm m).re ≤
      (1241792794037 : ℝ) / (10 : ℝ) ^ 20 + (22 : ℝ) / (10 : ℝ) ^ 19 + (2 : ℝ) / (10 : ℝ) ^ 21 := by
  rw [dft_sum_eq_three_regions]
  have h1 := loSum_all_bounds
  have h2 := abs_le.mp region2_abs_le
  have h3 := abs_le.mp region3_abs_le
  change -((2 : ℝ) / (10 : ℝ) ^ 21) ≤
      (∑ m ∈ Finset.Ico 900 262144, threeShellFreqRe m) + (threeShellTerm 262144).re ∧
      (∑ m ∈ Finset.Ico 900 262144, threeShellFreqRe m) + (threeShellTerm 262144).re ≤
      (2 : ℝ) / (10 : ℝ) ^ 21 at h3
  constructor <;> linarith

private lemma shellRaw_sum_bounds :
    (1 / (524288 : ℝ)) * ((1241792791279 : ℝ) / (10 : ℝ) ^ 20 - (22 : ℝ) / (10 : ℝ) ^ 19 -
        (2 : ℝ) / (10 : ℝ) ^ 21) - (15 : ℝ) / (10 : ℝ) ^ 25 ≤
      shellRaw 0 89197 68225 + shellRaw 89197 95599 49152 + shellRaw 95599 98264 46580 ∧
    shellRaw 0 89197 68225 + shellRaw 89197 95599 49152 + shellRaw 95599 98264 46580 ≤
      (1 / (524288 : ℝ)) * ((1241792794037 : ℝ) / (10 : ℝ) ^ 20 + (22 : ℝ) / (10 : ℝ) ^ 19 +
        (2 : ℝ) / (10 : ℝ) ^ 21) + (15 : ℝ) / (10 : ℝ) ^ 25 := by
  have hdft := dft_sum_bounds
  have halias := abs_le.mp aliasing_abs_le
  change -((15 : ℝ) / (10 : ℝ) ^ 25) ≤
      (1 / (524288 : ℝ)) * (∑ m ∈ Finset.range 524288, (threeShellTerm m).re) -
        (shellRaw 0 89197 68225 + shellRaw 89197 95599 49152 + shellRaw 95599 98264 46580) ∧
      (1 / (524288 : ℝ)) * (∑ m ∈ Finset.range 524288, (threeShellTerm m).re) -
        (shellRaw 0 89197 68225 + shellRaw 89197 95599 49152 + shellRaw 95599 98264 46580) ≤
      (15 : ℝ) / (10 : ℝ) ^ 25 at halias
  constructor <;> linarith

private lemma normFactor_simple_bounds :
    1 + (40 : ℕ) * (-18 / (212181325411850 : ℝ)) ≤
      ((cNorm : ℝ) / ((trialMesh : ℝ) * (trialProfileNormalizer : ℝ))) ^ 40 ∧
    ((cNorm : ℝ) / ((trialMesh : ℝ) * (trialProfileNormalizer : ℝ))) ^ 40 ≤
      1 / (1 + (40 : ℕ) * (-18 / (212181325411832 : ℝ))) := by
  constructor
  · have h1 : (212181325411832 : ℝ) / 212181325411850 = 1 + (-18 / (212181325411850 : ℝ)) := by
      norm_num
    have hge : (-2 : ℝ) ≤ -18 / (212181325411850 : ℝ) := by norm_num
    have hbern := one_add_mul_le_pow hge 40
    rw [← h1] at hbern
    exact hbern.trans normFactor_bounds.1
  · have h1 : (212181325411814 : ℝ) / 212181325411832 = 1 + (-18 / (212181325411832 : ℝ)) := by
      norm_num
    have hge : (-2 : ℝ) ≤ -18 / (212181325411832 : ℝ) := by norm_num
    have hbern := one_add_mul_le_pow hge 40
    rw [← h1] at hbern
    have hpos : (0 : ℝ) < 1 + (40 : ℕ) * (-18 / (212181325411832 : ℝ)) := by norm_num
    have hdiv := one_div_le_one_div_of_le hpos hbern
    have heq : 1 / (((212181325411814 : ℝ) / 212181325411832) ^ 40) =
        ((212181325411832 : ℝ) / 212181325411814) ^ 40 := by
      rw [one_div, ← inv_pow, inv_div]
    rw [heq] at hdiv
    exact normFactor_bounds.2.trans hdiv

/-- Certified lower bound on `PrimeGap186.trialIH`. -/
theorem trialIH_lower : (23685317816 : ℝ) / (10 : ℝ) ^ 24 ≤ PrimeGap186.trialIH := by
  rw [trialIH_eq_normFactor_mul_sum_shells]
  have hnf := normFactor_simple_bounds.1
  have hraw := shellRaw_sum_bounds.1
  have hnf_nn : (0 : ℝ) ≤ 1 + (40 : ℕ) * (-18 / (212181325411850 : ℝ)) := by norm_num
  have hraw_nn : (0 : ℝ) ≤
      (1 / (524288 : ℝ)) * ((1241792791279 : ℝ) / (10 : ℝ) ^ 20 - (22 : ℝ) / (10 : ℝ) ^ 19 -
        (2 : ℝ) / (10 : ℝ) ^ 21) - (15 : ℝ) / (10 : ℝ) ^ 25 := by norm_num
  have hmul : (1 + (40 : ℕ) * (-18 / (212181325411850 : ℝ))) *
      ((1 / (524288 : ℝ)) * ((1241792791279 : ℝ) / (10 : ℝ) ^ 20 - (22 : ℝ) / (10 : ℝ) ^ 19 -
        (2 : ℝ) / (10 : ℝ) ^ 21) - (15 : ℝ) / (10 : ℝ) ^ 25) ≤
      ((cNorm : ℝ) / ((trialMesh : ℝ) * (trialProfileNormalizer : ℝ))) ^ 40 *
        (shellRaw 0 89197 68225 + shellRaw 89197 95599 49152 + shellRaw 95599 98264 46580) :=
    mul_le_mul hnf hraw hraw_nn (hnf_nn.trans hnf)
  have hnum : (23685317816 : ℝ) / (10 : ℝ) ^ 24 ≤
      (1 + (40 : ℕ) * (-18 / (212181325411850 : ℝ))) *
        ((1 / (524288 : ℝ)) * ((1241792791279 : ℝ) / (10 : ℝ) ^ 20 - (22 : ℝ) / (10 : ℝ) ^ 19 -
          (2 : ℝ) / (10 : ℝ) ^ 21) - (15 : ℝ) / (10 : ℝ) ^ 25) := by norm_num
  exact hnum.trans hmul

/-- Certified upper bound on `PrimeGap186.trialIH`. -/
theorem trialIH_upper : PrimeGap186.trialIH ≤ (23685317890 : ℝ) / (10 : ℝ) ^ 24 := by
  rw [trialIH_eq_normFactor_mul_sum_shells]
  have hnf := normFactor_simple_bounds.2
  have hraw := shellRaw_sum_bounds.2
  have hraw_nn : (0 : ℝ) ≤
      shellRaw 0 89197 68225 + shellRaw 89197 95599 49152 + shellRaw 95599 98264 46580 := by
    have h1 := shellRaw_sum_bounds.1
    have h2 : (0 : ℝ) ≤
        (1 / (524288 : ℝ)) * ((1241792791279 : ℝ) / (10 : ℝ) ^ 20 - (22 : ℝ) / (10 : ℝ) ^ 19 -
          (2 : ℝ) / (10 : ℝ) ^ 21) - (15 : ℝ) / (10 : ℝ) ^ 25 := by norm_num
    exact h2.trans h1
  have hnf_hi_nn : (0 : ℝ) ≤ 1 / (1 + (40 : ℕ) * (-18 / (212181325411832 : ℝ))) := by norm_num
  have hmul : ((cNorm : ℝ) / ((trialMesh : ℝ) * (trialProfileNormalizer : ℝ))) ^ 40 *
        (shellRaw 0 89197 68225 + shellRaw 89197 95599 49152 + shellRaw 95599 98264 46580) ≤
      (1 / (1 + (40 : ℕ) * (-18 / (212181325411832 : ℝ)))) *
        ((1 / (524288 : ℝ)) * ((1241792794037 : ℝ) / (10 : ℝ) ^ 20 + (22 : ℝ) / (10 : ℝ) ^ 19 +
          (2 : ℝ) / (10 : ℝ) ^ 21) + (15 : ℝ) / (10 : ℝ) ^ 25) :=
    mul_le_mul hnf hraw hraw_nn hnf_hi_nn
  have hnum : (1 / (1 + (40 : ℕ) * (-18 / (212181325411832 : ℝ)))) *
        ((1 / (524288 : ℝ)) * ((1241792794037 : ℝ) / (10 : ℝ) ^ 20 + (22 : ℝ) / (10 : ℝ) ^ 19 +
          (2 : ℝ) / (10 : ℝ) ^ 21) + (15 : ℝ) / (10 : ℝ) ^ 25) ≤
      (23685317890 : ℝ) / (10 : ℝ) ^ 24 := by norm_num
  exact hmul.trans hnum

end TrialIHCert

end PrimeGap186
