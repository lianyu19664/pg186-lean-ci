import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertMidP0
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHEngine

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertAliasConv1

private lemma normWeight_le_at_cut (C j : ℕ) (U : ℝ)
    (h : ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2 ≤ U) :
    normWeight C j ≤ U := by
  unfold normWeight
  have hrho : rhoBar C j ≤ 1 := rhoBar_le_one C j
  have hmesh : 0 ≤ (trialMesh : ℝ) / (cNorm : ℝ) := by unfold trialMesh cNorm; positivity
  have htp : (0 : ℝ) ≤ (trialProfileValue j : ℝ) ^ 2 := sq_nonneg _
  have hrew : (trialMesh : ℝ) * rhoBar C j * (trialProfileValue j : ℝ) ^ 2 / (cNorm : ℝ) =
      rhoBar C j * (((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2) := by ring
  rw [hrew]
  have h1 : rhoBar C j * (((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2) ≤
      1 * (((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right hrho (mul_nonneg hmesh htp)
  rw [one_mul] at h1
  exact h1.trans h

private lemma normWeight_cuts_ub (C : ℕ) :
    normWeight C 16384 ≤ 88 / 10000000 ∧
    normWeight C 25000 ≤ 76 / 10000000 ∧
    normWeight C 40000 ≤ 68 / 10000000 ∧
    normWeight C 60000 ≤ 63 / 10000000 := by
  refine ⟨
    normWeight_le_at_cut C 16384 _ (by rw [← trialProfile_midpoint]; unfold trialProfile trialCellMidpoint trialMesh cNorm; norm_num),
    normWeight_le_at_cut C 25000 _ (by rw [← trialProfile_midpoint]; unfold trialProfile trialCellMidpoint trialMesh cNorm; norm_num),
    normWeight_le_at_cut C 40000 _ (by rw [← trialProfile_midpoint]; unfold trialProfile trialCellMidpoint trialMesh cNorm; norm_num),
    normWeight_le_at_cut C 60000 _ (by rw [← trialProfile_midpoint]; unfold trialProfile trialCellMidpoint trialMesh cNorm; norm_num)⟩

private lemma midpoint_mono {j1 j2 : ℕ} (h : j1 ≤ j2) :
    (trialCellMidpoint j1 : ℝ) ≤ (trialCellMidpoint j2 : ℝ) := by
  unfold trialCellMidpoint
  have hj : (j1 : ℝ) + (1 : ℝ) / 2 ≤ (j2 : ℝ) + (1 : ℝ) / 2 := by
    have : (j1 : ℝ) ≤ (j2 : ℝ) := by exact_mod_cast h
    linarith
  have hm : (0 : ℝ) ≤ (trialMesh : ℝ) := by unfold trialMesh; positivity
  push_cast
  exact mul_le_mul_of_nonneg_right hj hm

private lemma midpoint_cuts_ub :
    (trialCellMidpoint 16383 : ℝ) ≤ 18 / 100 ∧
    (trialCellMidpoint 24999 : ℝ) ≤ 27 / 100 ∧
    (trialCellMidpoint 39999 : ℝ) ≤ 43 / 100 ∧
    (trialCellMidpoint 59999 : ℝ) ≤ 64 / 100 ∧
    (trialCellMidpoint 98263 : ℝ) ≤ 105 / 100 := by
  unfold trialCellMidpoint trialMesh; norm_num

lemma p0_at_one_le (C : ℕ) (hC : 46580 ≤ C) :
    ∑ j ∈ Finset.range 98264, normWeight C j ≤ 103 / 100 := by
  have hC0 : 0 < C := by omega
  have hsplit : ∑ j ∈ Finset.range 98264, normWeight C j =
      (∑ j ∈ Finset.range 16384, normWeight C j) +
      (∑ j ∈ Finset.Ico 16384 25000, normWeight C j) +
      (∑ j ∈ Finset.Ico 25000 40000, normWeight C j) +
      (∑ j ∈ Finset.Ico 40000 60000, normWeight C j) +
      (∑ j ∈ Finset.Ico 60000 98264, normWeight C j) := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 60000) (by omega : 60000 ≤ 98264),
      ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 40000) (by omega : 40000 ≤ 60000),
      ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 25000) (by omega : 25000 ≤ 40000),
      ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 16384) (by omega : 16384 ≤ 25000)]
  rw [hsplit]
  have h0 := sum_normWeight_16384_le C hC
  have hc := normWeight_cuts_ub C
  have hpiece : ∀ a b (U : ℝ), normWeight C a ≤ U →
      ∑ j ∈ Finset.Ico a b, normWeight C j ≤ ((b - a : ℕ) : ℝ) * U := by
    intro a b U hU
    have h : ∑ j ∈ Finset.Ico a b, normWeight C j ≤ ∑ _j ∈ Finset.Ico a b, U :=
      Finset.sum_le_sum (fun j hj => (normWeight_antitone hC0 (Finset.mem_Ico.mp hj).1).trans hU)
    simpa only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] using h
  have h1 := (hpiece 16384 25000 _ hc.1).trans (by norm_num : ((25000 - 16384 : ℕ) : ℝ) * (88 / 10000000) ≤ 759 / 10000)
  have h2 := (hpiece 25000 40000 _ hc.2.1).trans (by norm_num : ((40000 - 25000 : ℕ) : ℝ) * (76 / 10000000) ≤ 114 / 1000)
  have h3 := (hpiece 40000 60000 _ hc.2.2.1).trans (by norm_num : ((60000 - 40000 : ℕ) : ℝ) * (68 / 10000000) ≤ 136 / 1000)
  have h4 := (hpiece 60000 98264 _ hc.2.2.2).trans (by norm_num : ((98264 - 60000 : ℕ) : ℝ) * (63 / 10000000) ≤ 2411 / 10000)
  linarith

lemma pe_at_one_le (C e : ℕ) (hC : 46580 ≤ C) (he2 : 2 ≤ e) (he12 : e ≤ 12) :
    ∑ j ∈ Finset.range 98264, normWeight C j * (trialCellMidpoint j : ℝ) ^ e ≤ 6 / 10 := by
  have hC0 : 0 < C := by omega
  have hmc := midpoint_cuts_ub
  have hpow : ∀ j ∈ Finset.range 98264,
      (trialCellMidpoint j : ℝ) ^ e ≤ (trialCellMidpoint j : ℝ) ^ 2 * (105 / 100 : ℝ) ^ 10 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have ht0 : 0 ≤ (trialCellMidpoint j : ℝ) := by unfold trialCellMidpoint trialMesh; positivity
    have ht1 : (trialCellMidpoint j : ℝ) ≤ 105 / 100 := (midpoint_mono (by omega : j ≤ 98263)).trans hmc.2.2.2.2
    have heq : e = 2 + (e - 2) := by omega
    rw [heq, pow_add]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    calc (trialCellMidpoint j : ℝ) ^ (e - 2)
        ≤ (105 / 100 : ℝ) ^ (e - 2) := pow_le_pow_left₀ ht0 ht1 (e - 2)
      _ ≤ (105 / 100 : ℝ) ^ 10 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hred : ∑ j ∈ Finset.range 98264, normWeight C j * (trialCellMidpoint j : ℝ) ^ e ≤
      (105 / 100 : ℝ) ^ 10 * ∑ j ∈ Finset.range 98264, normWeight C j * (trialCellMidpoint j : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hmul := mul_le_mul_of_nonneg_left (hpow j hj) (normWeight_nonneg C j)
    refine hmul.trans_eq ?_
    ring
  have h2_le : ∑ j ∈ Finset.range 98264, normWeight C j * (trialCellMidpoint j : ℝ) ^ 2 ≤ 365 / 1000 := by
    have hsplit : ∑ j ∈ Finset.range 98264, normWeight C j * (trialCellMidpoint j : ℝ) ^ 2 =
        (∑ j ∈ Finset.range 16384, normWeight C j * (trialCellMidpoint j : ℝ) ^ 2) +
        (∑ j ∈ Finset.Ico 16384 25000, normWeight C j * (trialCellMidpoint j : ℝ) ^ 2) +
        (∑ j ∈ Finset.Ico 25000 40000, normWeight C j * (trialCellMidpoint j : ℝ) ^ 2) +
        (∑ j ∈ Finset.Ico 40000 60000, normWeight C j * (trialCellMidpoint j : ℝ) ^ 2) +
        (∑ j ∈ Finset.Ico 60000 98264, normWeight C j * (trialCellMidpoint j : ℝ) ^ 2) := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
        ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 60000) (by omega : 60000 ≤ 98264),
        ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 40000) (by omega : 40000 ≤ 60000),
        ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 25000) (by omega : 25000 ≤ 40000),
        ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 16384) (by omega : 16384 ≤ 25000)]
    rw [hsplit]
    have h0 : ∑ j ∈ Finset.range 16384, normWeight C j * (trialCellMidpoint j : ℝ) ^ 2 ≤
        (4625 / 10000 : ℝ) * (18 / 100 : ℝ) ^ 2 := by
      have ha : ∑ j ∈ Finset.range 16384, normWeight C j * (trialCellMidpoint j : ℝ) ^ 2 ≤
          ∑ j ∈ Finset.range 16384, normWeight C j * (18 / 100 : ℝ) ^ 2 := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        rw [Finset.mem_range] at hj
        have ht0 : 0 ≤ (trialCellMidpoint j : ℝ) := by unfold trialCellMidpoint trialMesh; positivity
        have ht1 : (trialCellMidpoint j : ℝ) ≤ 18 / 100 := (midpoint_mono (by omega : j ≤ 16383)).trans hmc.1
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht1 2) (normWeight_nonneg C j)
      rw [← Finset.sum_mul] at ha
      exact ha.trans (mul_le_mul_of_nonneg_right (sum_normWeight_16384_le C hC) (by positivity))
    have hc := normWeight_cuts_ub C
    have hpiece : ∀ a b (U T : ℝ), a < b → normWeight C a ≤ U → (trialCellMidpoint (b - 1) : ℝ) ≤ T →
        ∑ j ∈ Finset.Ico a b, normWeight C j * (trialCellMidpoint j : ℝ) ^ 2 ≤
          ((b - a : ℕ) : ℝ) * (U * T ^ 2) := by
      intro a b U T hab hU hT
      have h : ∑ j ∈ Finset.Ico a b, normWeight C j * (trialCellMidpoint j : ℝ) ^ 2 ≤
          ∑ _j ∈ Finset.Ico a b, U * T ^ 2 :=
        Finset.sum_le_sum (fun j hj => by
          rw [Finset.mem_Ico] at hj
          have ht0 : 0 ≤ (trialCellMidpoint j : ℝ) := by unfold trialCellMidpoint trialMesh; positivity
          have ht1 : (trialCellMidpoint j : ℝ) ≤ T := (midpoint_mono (by omega : j ≤ b - 1)).trans hT
          exact mul_le_mul ((normWeight_antitone hC0 hj.1).trans hU) (pow_le_pow_left₀ ht0 ht1 2)
            (sq_nonneg _) ((normWeight_nonneg C a).trans hU))
      simpa only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] using h
    have h0' := h0.trans (by norm_num : (4625 / 10000 : ℝ) * (18 / 100 : ℝ) ^ 2 ≤ 15 / 1000)
    have h1 := (hpiece 16384 25000 _ _ (by omega) hc.1 hmc.2.1).trans (by norm_num : ((25000 - 16384 : ℕ) : ℝ) * ((88 / 10000000) * (27 / 100) ^ 2) ≤ 6 / 1000)
    have h2 := (hpiece 25000 40000 _ _ (by omega) hc.2.1 hmc.2.2.1).trans (by norm_num : ((40000 - 25000 : ℕ) : ℝ) * ((76 / 10000000) * (43 / 100) ^ 2) ≤ 22 / 1000)
    have h3 := (hpiece 40000 60000 _ _ (by omega) hc.2.2.1 hmc.2.2.2.1).trans (by norm_num : ((60000 - 40000 : ℕ) : ℝ) * ((68 / 10000000) * (64 / 100) ^ 2) ≤ 56 / 1000)
    have h4 := (hpiece 60000 98264 _ _ (by omega) hc.2.2.2 hmc.2.2.2.2).trans (by norm_num : ((98264 - 60000 : ℕ) : ℝ) * ((63 / 10000000) * (105 / 100) ^ 2) ≤ 266 / 1000)
    linarith
  have h10 : (105 / 100 : ℝ) ^ 10 * (365 / 1000 : ℝ) ≤ 6 / 10 := by
    have p2 : (105 / 100 : ℝ) ^ 2 ≤ 11025 / 10000 := by norm_num
    have p4 : (105 / 100 : ℝ) ^ 4 ≤ 12156 / 10000 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
      exact (pow_le_pow_left₀ (by positivity) p2 2).trans (by norm_num)
    have p8 : (105 / 100 : ℝ) ^ 8 ≤ 14777 / 10000 := by
      rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul]
      exact (pow_le_pow_left₀ (by positivity) p4 2).trans (by norm_num)
    have p10 : (105 / 100 : ℝ) ^ 10 ≤ 1630 / 1000 := by
      rw [show (10 : ℕ) = 8 + 2 by decide, pow_add]
      exact (mul_le_mul p8 p2 (by positivity) (by positivity)).trans (by norm_num)
    exact (mul_le_mul_of_nonneg_right p10 (by norm_num)).trans (by norm_num)
  exact hred.trans ((mul_le_mul_of_nonneg_left h2_le (by positivity)).trans h10)


end TrialIHCertAliasConv1

end PrimeGap186
