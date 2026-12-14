import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertMidP0
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHEngine

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertAliasConv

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

private lemma p0_at_one_le (C : ℕ) (hC : 46580 ≤ C) :
    ∑ j ∈ Finset.range 98264, normWeight C j ≤ 103 / 100 := by
  have hC0 : 0 < C := by omega
  have hsplit : ∑ j ∈ Finset.range 98264, normWeight C j =
      (∑ j ∈ Finset.range 16384, normWeight C j) +
      (∑ j ∈ Finset.Ico 16384 25000, normWeight C j) +
      (∑ j ∈ Finset.Ico 25000 40000, normWeight C j) +
      (∑ j ∈ Finset.Ico 40000 60000, normWeight C j) +
      (∑ j ∈ Finset.Ico 60000 98264, normWeight C j) := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive _ (by decide : 0 ≤ 60000) (by decide : 60000 ≤ 98264),
      ← Finset.sum_Ico_consecutive _ (by decide : 0 ≤ 40000) (by decide : 40000 ≤ 60000),
      ← Finset.sum_Ico_consecutive _ (by decide : 0 ≤ 25000) (by decide : 25000 ≤ 40000),
      ← Finset.sum_Ico_consecutive _ (by decide : 0 ≤ 16384) (by decide : 16384 ≤ 25000)]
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

private lemma pe_at_one_le (C e : ℕ) (hC : 46580 ≤ C) (he2 : 2 ≤ e) (he12 : e ≤ 12) :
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
        ← Finset.sum_Ico_consecutive _ (by decide : 0 ≤ 60000) (by decide : 60000 ≤ 98264),
        ← Finset.sum_Ico_consecutive _ (by decide : 0 ≤ 40000) (by decide : 40000 ≤ 60000),
        ← Finset.sum_Ico_consecutive _ (by decide : 0 ≤ 25000) (by decide : 25000 ≤ 40000),
        ← Finset.sum_Ico_consecutive _ (by decide : 0 ≤ 16384) (by decide : 16384 ≤ 25000)]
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
    have h1 := (hpiece 16384 25000 _ _ (by decide) hc.1 hmc.2.1).trans (by norm_num : ((25000 - 16384 : ℕ) : ℝ) * ((88 / 10000000) * (27 / 100) ^ 2) ≤ 6 / 1000)
    have h2 := (hpiece 25000 40000 _ _ (by decide) hc.2.1 hmc.2.2.1).trans (by norm_num : ((40000 - 25000 : ℕ) : ℝ) * ((76 / 10000000) * (43 / 100) ^ 2) ≤ 22 / 1000)
    have h3 := (hpiece 40000 60000 _ _ (by decide) hc.2.2.1 hmc.2.2.2.1).trans (by norm_num : ((60000 - 40000 : ℕ) : ℝ) * ((68 / 10000000) * (64 / 100) ^ 2) ≤ 56 / 1000)
    have h4 := (hpiece 60000 98264 _ _ (by decide) hc.2.2.2 hmc.2.2.2.2).trans (by norm_num : ((98264 - 60000 : ℕ) : ℝ) * ((63 / 10000000) * (105 / 100) ^ 2) ≤ 266 / 1000)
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

private lemma blockConv_sum_le (C : ℕ) (hC : 46580 ≤ C) (B : List ℕ)
    (hBlen : B.length ≤ 40) (hBe : ∀ e ∈ B, 2 ≤ e ∧ e ≤ 12) :
    ∑ n ∈ Finset.range (40 * 98264 + 1), blockConv 40 (truncSeq 98264 (normWeight C)) B n ≤
      if B = [] then 327 / 100 else 191 / 100 := by
  have hgen := blockGenPoly_eq_genPoly_blockConv C B hBlen 1
  have hre : (∑ n ∈ Finset.range (40 * 98264 + 1),
      blockConv 40 (truncSeq 98264 (normWeight C)) B n : ℝ) =
      (blockGenPoly C B 1).re := by
    rw [hgen]; unfold genPoly
    simp only [one_pow, mul_one, Complex.re_sum, Complex.ofReal_re]
  rw [hre]
  have hnorm : (blockGenPoly C B 1).re ≤ ‖blockGenPoly C B 1‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
  refine hnorm.trans ?_
  unfold blockGenPoly
  rw [norm_mul, norm_pow]
  have hP0_1 : ‖shellGenPoly C 0 1‖ ≤ 103 / 100 := by
    unfold shellGenPoly genPoly
    have h1 : ‖∑ j ∈ Finset.range 98264, ((normWeight C j * (trialCellMidpoint j : ℝ) ^ 0 : ℝ) : ℂ) * 1 ^ j‖ ≤
        ∑ j ∈ Finset.range 98264, normWeight C j := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
      simp only [pow_zero, mul_one, one_pow, Complex.norm_real, Real.norm_of_nonneg (normWeight_nonneg C j)]
      exact le_refl _
    exact h1.trans (p0_at_one_le C hC)
  have hPe_1 : ∀ e, 2 ≤ e → e ≤ 12 → ‖shellGenPoly C e 1‖ ≤ 6 / 10 := by
    intro e he2 he12
    unfold shellGenPoly genPoly
    have h1 : ‖∑ j ∈ Finset.range 98264, ((normWeight C j * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) * 1 ^ j‖ ≤
        ∑ j ∈ Finset.range 98264, normWeight C j * (trialCellMidpoint j : ℝ) ^ e := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
      have hnn : 0 ≤ normWeight C j * (trialCellMidpoint j : ℝ) ^ e :=
        mul_nonneg (normWeight_nonneg C j) (pow_nonneg (by unfold trialCellMidpoint trialMesh; positivity) e)
      simp only [one_pow, mul_one, Complex.norm_real, Real.norm_of_nonneg hnn]
      exact le_refl _
    exact h1.trans (pe_at_one_le C e hC he2 he12)
  have hprod_le : ∀ L : List ℕ, (∀ e ∈ L, 2 ≤ e ∧ e ≤ 12) →
      ‖(L.map (fun e => shellGenPoly C e 1)).prod‖ ≤ (6 / 10 : ℝ) ^ L.length := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons e es ih =>
        intro hL
        simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
        have he := hL e (by simp)
        exact mul_le_mul (hPe_1 e he.1 he.2) (ih (fun x hx => hL x (by simp [hx])))
          (norm_nonneg _) (by norm_num)
  have hmain : ‖(B.map (fun e => shellGenPoly C e 1)).prod‖ * ‖shellGenPoly C 0 1‖ ^ (40 - B.length) ≤
      (6 / 10 : ℝ) ^ B.length * (103 / 100 : ℝ) ^ (40 - B.length) :=
    mul_le_mul (hprod_le B hBe) (pow_le_pow_left₀ (norm_nonneg _) hP0_1 _) (pow_nonneg (norm_nonneg _) _) (by positivity)
  refine hmain.trans ?_
  have hp2 : (103 / 100 : ℝ) ^ 2 ≤ 10609 / 10000 := by norm_num
  have hp4 : (103 / 100 : ℝ) ^ 4 ≤ 11256 / 10000 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hp2 2).trans (by norm_num)
  have hp8 : (103 / 100 : ℝ) ^ 8 ≤ 12670 / 10000 := by
    rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hp4 2).trans (by norm_num)
  have hp16 : (103 / 100 : ℝ) ^ 16 ≤ 16053 / 10000 := by
    rw [show (16 : ℕ) = 8 * 2 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hp8 2).trans (by norm_num)
  have hp32 : (103 / 100 : ℝ) ^ 32 ≤ 25770 / 10000 := by
    rw [show (32 : ℕ) = 16 * 2 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hp16 2).trans (by norm_num)
  have hp40 : (103 / 100 : ℝ) ^ 40 ≤ 327 / 100 := by
    rw [show (40 : ℕ) = 32 + 8 by decide, pow_add]
    exact (mul_le_mul hp32 hp8 (by positivity) (by positivity)).trans (by norm_num)
  have hp39 : (103 / 100 : ℝ) ^ 39 ≤ 317 / 100 := by
    have h6 : (103 / 100 : ℝ) ^ 6 ≤ 11942 / 10000 := by
      rw [show (6 : ℕ) = 4 + 2 by decide, pow_add]
      exact (mul_le_mul hp4 hp2 (by positivity) (by positivity)).trans (by norm_num)
    have h7 : (103 / 100 : ℝ) ^ 7 ≤ 12301 / 10000 := by
      rw [show (7 : ℕ) = 6 + 1 by decide, pow_add, pow_one]
      exact (mul_le_mul_of_nonneg_right h6 (by norm_num)).trans (by norm_num)
    rw [show (39 : ℕ) = 32 + 7 by decide, pow_add]
    exact (mul_le_mul hp32 h7 (by positivity) (by positivity)).trans (by norm_num)
  cases B with
  | nil =>
      simp only [List.length_nil, pow_zero, one_mul, Nat.sub_zero, ↓reduceIte]
      exact hp40
  | cons e es =>
      simp only [List.cons_ne_nil, ↓reduceIte, List.length_cons]
      have h1 : (6 / 10 : ℝ) ^ (es.length + 1) ≤ (6 / 10 : ℝ) := by
        rw [pow_succ']
        have hle1 : (6 / 10 : ℝ) ^ es.length ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        exact (mul_le_mul_of_nonneg_left hle1 (by norm_num)).trans_eq (mul_one _)
      have h2 : (103 / 100 : ℝ) ^ (40 - (es.length + 1)) ≤ (103 / 100 : ℝ) ^ 39 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (6 / 10 : ℝ) ^ (es.length + 1) * (103 / 100 : ℝ) ^ (40 - (es.length + 1)) ≤
          (6 / 10 : ℝ) * (103 / 100 : ℝ) ^ 39 :=
        mul_le_mul h1 h2 (by positivity) (by norm_num)
      exact h3.trans ((mul_le_mul_of_nonneg_left hp39 (by norm_num)).trans (by norm_num))

/-!
### Section 2: `expandFromNat` Weight Sum and Support Properties
-/

private lemma expandFromNat_sum_fst (d : ℕ) :
    ∀ (L blocks : List ℕ), blocks.length ≤ d →
      ((expandFromNat d blocks L).map Prod.fst).sum = d ^ L.length
  | [], blocks, _ => by simp [expandFromNat]
  | e :: rest, blocks, hbd => by
      simp only [expandFromNat, List.map_append, List.sum_append, List.length_cons, pow_succ']
      have hflat : ∀ (idxs : List (Fin blocks.length)),
          ((idxs.flatMap (fun idx =>
            expandFromNat d (blocks.set idx.val (blocks.get idx + e)) rest)).map Prod.fst).sum =
          idxs.length * d ^ rest.length := by
        intro idxs
        induction idxs with
        | nil => simp
        | cons idx tl iht =>
            simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons, iht]
            have hset : (blocks.set idx.val (blocks.get idx + e)).length ≤ d := by
              rw [List.length_set]; exact hbd
            rw [expandFromNat_sum_fst d rest _ hset]
            ring
      have h2 := hflat (List.finRange blocks.length)
      rw [List.length_finRange] at h2
      rw [h2]
      by_cases hlt : blocks.length < d
      · simp only [hlt, ↓reduceIte, List.map_map]
        have hmul : ((expandFromNat d (e :: blocks) rest).map (Prod.fst ∘ fun p => ((d - blocks.length) * p.1, p.2))).sum =
            (d - blocks.length) * ((expandFromNat d (e :: blocks) rest).map Prod.fst).sum := by
          have hgen : ∀ (P : List (ℕ × List ℕ)) (c : ℕ),
              (P.map (fun p => c * p.1)).sum = c * (P.map Prod.fst).sum := by
            intro P c; induction P with | nil => simp | cons x xs ih => simp [ih, mul_add]
          exact hgen _ (d - blocks.length)
        rw [hmul, expandFromNat_sum_fst d rest (e :: blocks) (by simp; omega)]
        have : (d - blocks.length) * d ^ rest.length + blocks.length * d ^ rest.length =
            (d - blocks.length + blocks.length) * d ^ rest.length := by ring
        rw [this, Nat.sub_add_cancel hbd]
      · simp only [hlt, ↓reduceIte, List.map_nil, List.sum_nil, zero_add]
        have heq : blocks.length = d := by omega
        rw [heq]

private lemma expandFromNat_mem_props (d : ℕ) :
    ∀ (L blocks : List ℕ),
      (∀ x ∈ blocks, 2 ≤ x) → (∀ x ∈ L, 2 ≤ x) →
      ∀ p ∈ expandFromNat d blocks L,
        (∀ x ∈ p.2, 2 ≤ x) ∧ p.2.sum = blocks.sum + L.sum ∧
        (blocks ≠ [] ∨ L ≠ [] → p.2 ≠ [])
  | [], blocks, hb, _, p, hp => by
      simp only [expandFromNat, List.mem_singleton] at hp
      subst hp
      exact ⟨hb, by simp, fun h => by rcases h with h | h; exact h; exact absurd rfl h⟩
  | e :: rest, blocks, hb, hL, p, hp => by
      simp only [expandFromNat, List.mem_append] at hp
      have he2 : 2 ≤ e := hL e (by simp)
      have hrest2 : ∀ x ∈ rest, 2 ≤ x := fun x hx => hL x (by simp [hx])
      rcases hp with hp1 | hp2
      · split_ifs at hp1 with hlt
        · rw [List.mem_map] at hp1
          rcases hp1 with ⟨q, hq, rfl⟩
          have hb' : ∀ x ∈ e :: blocks, 2 ≤ x := by
            intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact he2; exact hb x hx
          have ih := expandFromNat_mem_props d rest (e :: blocks) hb' hrest2 q hq
          refine ⟨ih.1, ?_, fun _ => ih.2.2 (Or.inl (List.cons_ne_nil _ _))⟩
          simp only [List.sum_cons] at ih ⊢; omega
        · simp at hp1
      · rw [List.mem_flatMap] at hp2
        rcases hp2 with ⟨idx, _, hq⟩
        have hb' : ∀ x ∈ blocks.set idx.val (blocks.get idx + e), 2 ≤ x := by
          intro x hx
          rw [List.mem_iff_getElem] at hx
          rcases hx with ⟨i, hi, rfl⟩
          rw [List.length_set] at hi
          by_cases heq : i = idx.val
          · subst heq; rw [List.getElem_set_self]; omega
          · rw [List.getElem_set_ne (Ne.symm heq)]
            exact hb _ (List.getElem_mem _)
        have hsum_set : (blocks.set idx.val (blocks.get idx + e)).sum = blocks.sum + e := by
          have hgen : ∀ (xs : List ℕ) (i : ℕ) (hi : i < xs.length),
              (xs.set i (xs[i] + e)).sum = xs.sum + e := by
            intro xs
            induction xs with
            | nil => intro i hi; simp at hi
            | cons a tl ihx =>
                intro i hi
                cases i with
                | zero => simp [List.set, List.sum_cons]; omega
                | succ k =>
                    simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
                    have := ihx k (by simp at hi; omega)
                    omega
          simpa using hgen blocks idx.val idx.isLt
        have hne_set : blocks.set idx.val (blocks.get idx + e) ≠ [] := by
          intro hnil
          have hlen := congrArg List.length hnil
          simp only [List.length_set, List.length_nil] at hlen
          have hlt := idx.isLt
          omega
        have ih := expandFromNat_mem_props d rest _ hb' hrest2 p hq
        refine ⟨ih.1, ?_, fun _ => ih.2.2 (Or.inl hne_set)⟩
        rw [ih.2.1, hsum_set]; simp only [List.sum_cons]; omega

/-!
### Section 3: Piecewise Radial Bound and 3-Shell Aliasing
-/


lemma expand_conv_sum_le (C : ℕ) (hC : 46580 ≤ C) (s1 s2 : Fin 11) :
    ((expandSignature 40 (trialAngularList s1 ++ trialAngularList s2)).map (fun p =>
      |p.1| * ∑ n ∈ Finset.range (40 * 98264 + 1),
        blockConv 40 (truncSeq 98264 (normWeight C)) p.2 n)).sum ≤
      ((40 ^ ((trialAngularList s1).length + (trialAngularList s2).length) *
        (if (trialAngularList s1).length + (trialAngularList s2).length = 0 then 327 else 191) : ℕ) : ℝ) / 100 := by
  set L := trialAngularList s1 ++ trialAngularList s2
  have hL_props : (∀ x ∈ L, 2 ≤ x) ∧ L.sum ≤ 12 := by
    have hs : ∀ s : Fin 11, (∀ x ∈ trialAngularList s, 2 ≤ x) ∧ (trialAngularList s).sum ≤ 6 := by
      intro s; fin_cases s <;> decide
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [List.mem_append] at hx; rcases hx with h | h; exact (hs s1).1 x h; exact (hs s2).1 x h
    · rw [List.sum_append]; have := (hs s1).2; have := (hs s2).2; omega
  have heq : expandSignature 40 L = (expandSignatureNat 40 L).map (fun p => ((p.1 : ℝ), p.2)) :=
    expandFrom_eq_map_nat 40 L []
  rw [heq, List.map_map]
  have hbfac : ∀ p ∈ expandSignatureNat 40 L,
      ∑ n ∈ Finset.range (40 * 98264 + 1), blockConv 40 (truncSeq 98264 (normWeight C)) p.2 n ≤
        (if L.length = 0 then (327 : ℝ) else 191) / 100 := by
    intro p hp
    have hprops := expandFromNat_mem_props 40 L [] (by simp) hL_props.1 p hp
    have hlen : p.2.length ≤ 40 := by
      have hmem : ((p.1 : ℝ), p.2) ∈ expandSignature 40 L := by
        rw [heq, List.mem_map]; exact ⟨p, hp, rfl⟩
      exact expandSignature_length_le 40 L ((p.1 : ℝ), p.2) hmem
    have he12 : ∀ e ∈ p.2, 2 ≤ e ∧ e ≤ 12 := fun e he =>
      ⟨hprops.1 e he, le_trans (List.le_sum_of_mem he) (by rw [hprops.2.1]; simp; omega)⟩
    have hbc := blockConv_sum_le C hC p.2 hlen he12
    refine hbc.trans ?_
    by_cases hL0 : L.length = 0
    · simp only [hL0, ↓reduceIte]
      split_ifs <;> norm_num
    · have hLne : L ≠ [] := by intro h; simp [h] at hL0
      have hpne : p.2 ≠ [] := hprops.2.2 (Or.inr hLne)
      simp only [hL0, hpne, ↓reduceIte]; exact le_refl _
  have hsum : ((expandSignatureNat 40 L).map (fun p =>
      |(p.1 : ℝ)| * ∑ n ∈ Finset.range (40 * 98264 + 1),
        blockConv 40 (truncSeq 98264 (normWeight C)) p.2 n)).sum ≤
      (((expandSignatureNat 40 L).map Prod.fst).sum : ℝ) *
        ((if L.length = 0 then (327 : ℝ) else 191) / 100) := by
    have hgen : ∀ (P : List (ℕ × List ℕ)),
        (∀ p ∈ P, ∑ n ∈ Finset.range (40 * 98264 + 1),
          blockConv 40 (truncSeq 98264 (normWeight C)) p.2 n ≤
          (if L.length = 0 then (327 : ℝ) else 191) / 100) →
        (P.map (fun p => |(p.1 : ℝ)| * ∑ n ∈ Finset.range (40 * 98264 + 1),
          blockConv 40 (truncSeq 98264 (normWeight C)) p.2 n)).sum ≤
        ((P.map Prod.fst).sum : ℝ) * ((if L.length = 0 then (327 : ℝ) else 191) / 100) := by
      intro P
      induction P with
      | nil => intro _; simp
      | cons x xs ih =>
          intro hP
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
          rw [abs_of_nonneg (Nat.cast_nonneg x.1)]
          exact add_le_add (mul_le_mul_of_nonneg_left (hP x (by simp)) (Nat.cast_nonneg x.1))
            (ih (fun y hy => hP y (by simp [hy])))
    exact hgen (expandSignatureNat 40 L) hbfac
  refine hsum.trans (le_of_eq ?_)
  have hfst : ((expandSignatureNat 40 L).map Prod.fst).sum = 40 ^ L.length :=
    expandFromNat_sum_fst 40 L [] (by simp)
  rw [hfst]
  have hlen : L.length = (trialAngularList s1).length + (trialAngularList s2).length := List.length_append
  rw [hlen]
  split_ifs <;> push_cast <;> ring


end TrialIHCertAliasConv

end PrimeGap186
