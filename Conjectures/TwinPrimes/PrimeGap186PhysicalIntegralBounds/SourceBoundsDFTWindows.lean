import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsDFTEngine

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set

namespace PrimeGap186

section RadialMaskWindowSupport

/-- Any `r` in the support of `physicalSourceRadialMask g j d` satisfies
`r ≤ ⌊(physicalSourceGroup g).upperRadius / trialMesh⌋`. -/
lemma physicalSourceRadialMask_upper_le (g : Fin 6) (j d r : ℕ)
    (hm : physicalSourceRadialMask g j d r ≠ 0) :
    (r : ℤ) ≤ (⌊(physicalSourceGroup g).upperRadius / trialMesh⌋ : ℤ) := by
  unfold physicalSourceRadialMask at hm
  dsimp only at hm
  have hcase : ∀ (c : ℚ) (rmax : ℕ),
      (if j < physicalSourceRowCount g ∧
          r ≤ rmax ∧
          (⌊c / trialMesh⌋ : ℤ) - (d : ℤ) + 1 ≤ (r : ℤ) ∧
          (r : ℤ) ≤ (⌊(physicalSourceGroup g).upperRadius / trialMesh⌋ : ℤ)
        then (1 : ℝ) else 0) ≠ 0 →
      (r : ℤ) ≤ (⌊(physicalSourceGroup g).upperRadius / trialMesh⌋ : ℤ) := by
    intro c rmax hne
    by_contra hgt
    have hnot : ¬ (j < physicalSourceRowCount g ∧
        r ≤ rmax ∧
        (⌊c / trialMesh⌋ : ℤ) - (d : ℤ) + 1 ≤ (r : ℤ) ∧
        (r : ℤ) ≤ (⌊(physicalSourceGroup g).upperRadius / trialMesh⌋ : ℤ)) := by
      intro hcond
      omega
    exact hne (ite_eq_right_of_eq_false _ _ (eq_false hnot))
  by_cases hk : physicalSourceComponentKind g j = 0
  · simp only [hk, ↓reduceIte] at hm
    cases hclip : physicalSourceLowClipping g (physicalSourceComponentEndpoints g j).2 with
    | none =>
      rw [hclip] at hm
      exact absurd rfl hm
    | some c =>
      rw [hclip] at hm
      dsimp only at hm
      exact hcase c _ hm
  · simp only [hk, ↓reduceIte] at hm
    exact hcase _ _ hm


/-- Any `r` in the support of `physicalSourceRadialMask g j d` satisfies the group cap `rmax`. -/
lemma physicalSourceRadialMask_le_rmax (g : Fin 6) (j d r : ℕ)
    (hm : physicalSourceRadialMask g j d r ≠ 0) :
    r ≤ (if g.val < 2 then 98263 else if g.val < 4 then 89524 else 89914) := by
  unfold physicalSourceRadialMask at hm
  dsimp only at hm
  have hcase : ∀ (c : ℚ),
      (if j < physicalSourceRowCount g ∧
          r ≤ (if g.val < 2 then 98263 else if g.val < 4 then 89524 else 89914) ∧
          (⌊c / trialMesh⌋ : ℤ) - (d : ℤ) + 1 ≤ (r : ℤ) ∧
          (r : ℤ) ≤ (⌊(physicalSourceGroup g).upperRadius / trialMesh⌋ : ℤ)
        then (1 : ℝ) else 0) ≠ 0 →
      r ≤ (if g.val < 2 then 98263 else if g.val < 4 then 89524 else 89914) := by
    intro c hne
    by_contra hgt
    have hnot : ¬ (j < physicalSourceRowCount g ∧
        r ≤ (if g.val < 2 then 98263 else if g.val < 4 then 89524 else 89914) ∧
        (⌊c / trialMesh⌋ : ℤ) - (d : ℤ) + 1 ≤ (r : ℤ) ∧
        (r : ℤ) ≤ (⌊(physicalSourceGroup g).upperRadius / trialMesh⌋ : ℤ)) :=
      fun hcond => hgt hcond.2.1
    exact hne (ite_eq_right_of_eq_false _ _ (eq_false hnot))
  by_cases hk : physicalSourceComponentKind g j = 0
  · simp only [hk, ↓reduceIte] at hm
    cases hclip : physicalSourceLowClipping g (physicalSourceComponentEndpoints g j).2 with
    | none =>
      rw [hclip] at hm
      exact absurd rfl hm
    | some c =>
      rw [hclip] at hm
      dsimp only at hm
      exact hcase c hm
  · simp only [hk, ↓reduceIte] at hm
    exact hcase _ hm

private lemma omegaPrefix_zero_win (ν : Fin 2) : physicalSourceOmegaPrefix ν 0 = 0 := rfl

private lemma omegaPrefix_succ_win (ν : Fin 2) (t : ℕ) :
    physicalSourceOmegaPrefix ν (t + 1) =
      let Ω : ℚ := if ν = 0 then 12499 / 1000000 else 253 / 20000
      let ε : ℚ := if ν = 0 then 1 / 1000000 else 1 / 10000000
      let E : ℚ := physicalSourceRho *
        (physicalSourceOuterRadius + physicalSourceInnerRadius ν) - 1 / 2
      let cs := physicalSourceAffine ν t
      let prev := physicalSourceOmegaPrefix ν t
      if prev = Ω then Ω else
        min Ω ((cs.1 - ε - E + 2 * prev - 1 / 10000000) / cs.2) := rfl

lemma group0_upperRadius_floor :
    (⌊(physicalSourceGroup 0).upperRadius / trialMesh⌋ : ℤ) = 95638 := by
  rw [Int.floor_eq_iff]
  norm_num [physicalSourceGroup, physicalSourceRow, omegaPrefix_succ_win, omegaPrefix_zero_win,
    physicalSourceAffine, physicalSourceOrder, physicalSourceRho,
    physicalSourceInnerRadius, physicalSourceOuterRadius, physicalSourceAdvance, trialMesh]

lemma group2_upperRadius_floor :
    (⌊(physicalSourceGroup 2).upperRadius / trialMesh⌋ : ℤ) = 87233 := by
  rw [Int.floor_eq_iff]
  norm_num [physicalSourceGroup, physicalSourceRow, omegaPrefix_succ_win, omegaPrefix_zero_win,
    physicalSourceAffine, physicalSourceOrder, physicalSourceRho,
    physicalSourceInnerRadius, physicalSourceOuterRadius, physicalSourceAdvance, trialMesh]

lemma group4_upperRadius_floor :
    (⌊(physicalSourceGroup 4).upperRadius / trialMesh⌋ : ℤ) = 87288 := by
  rw [Int.floor_eq_iff]
  norm_num [physicalSourceGroup, physicalSourceRow, omegaPrefix_succ_win, omegaPrefix_zero_win,
    physicalSourceAffine, physicalSourceOrder, physicalSourceRho,
    physicalSourceInnerRadius, physicalSourceOuterRadius, physicalSourceAdvance, trialMesh]

/-- Main radial window `[89197, 95638]` for all rows of Group 0 (`outerOrderTwoBounds`). -/
theorem outer0_radialMask_support (j r : ℕ) (hm : physicalSourceRadialMask 0 j 40 r ≠ 0) :
    r ∈ Finset.Icc 89197 95638 := by
  have hlo := physicalSourceRadialMask_lower_le 0 j 40 r hm
  have hhi := physicalSourceRadialMask_upper_le 0 j 40 r hm
  rw [group0_lowerRadius_floor] at hlo
  rw [group0_upperRadius_floor] at hhi
  rw [Finset.mem_Icc]
  omega

/-- Main radial window `[95599, 98263]` for all rows of Group 1 (`outerOrderFiveHalvesBounds`). -/
theorem outer1_radialMask_support (j r : ℕ) (hm : physicalSourceRadialMask 1 j 40 r ≠ 0) :
    r ∈ Finset.Icc 95599 98263 := by
  have hlo := physicalSourceRadialMask_lower_le 1 j 40 r hm
  have hhi := physicalSourceRadialMask_le_rmax 1 j 40 r hm
  dsimp only at hhi
  rw [group1_lowerRadius_floor] at hlo
  rw [Finset.mem_Icc]
  omega

/-- Main radial window `[84931, 87233]` for all rows of Group 2 (`innerBaseOrderTwoBounds`). -/
theorem inner2_radialMask_support (j r : ℕ) (hm : physicalSourceRadialMask 2 j 39 r ≠ 0) :
    r ∈ Finset.Icc 84931 87233 := by
  have hlo := physicalSourceRadialMask_lower_le 2 j 39 r hm
  have hhi := physicalSourceRadialMask_upper_le 2 j 39 r hm
  rw [group2_lowerRadius_floor] at hlo
  rw [group2_upperRadius_floor] at hhi
  rw [Finset.mem_Icc]
  omega

/-- Main radial window `[87195, 89524]` for all rows of Group 3 (`innerBaseOrderFiveHalvesBounds`). -/
theorem inner3_radialMask_support (j r : ℕ) (hm : physicalSourceRadialMask 3 j 39 r ≠ 0) :
    r ∈ Finset.Icc 87195 89524 := by
  have hlo := physicalSourceRadialMask_lower_le 3 j 39 r hm
  have hhi := physicalSourceRadialMask_le_rmax 3 j 39 r hm
  dsimp only at hhi
  rw [group3_lowerRadius_floor] at hlo
  rw [Finset.mem_Icc]
  omega

/-- Main radial window `[85162, 87288]` for all rows of Group 4 (`innerEnlargedOrderTwoBounds`). -/
theorem inner4_radialMask_support (j r : ℕ) (hm : physicalSourceRadialMask 4 j 39 r ≠ 0) :
    r ∈ Finset.Icc 85162 87288 := by
  have hlo := physicalSourceRadialMask_lower_le 4 j 39 r hm
  have hhi := physicalSourceRadialMask_upper_le 4 j 39 r hm
  rw [group4_lowerRadius_floor] at hlo
  rw [group4_upperRadius_floor] at hhi
  rw [Finset.mem_Icc]
  omega

/-- Main radial window `[87250, 89914]` for all rows of Group 5 (`innerEnlargedOrderFiveHalvesBounds`). -/
theorem inner5_radialMask_support (j r : ℕ) (hm : physicalSourceRadialMask 5 j 39 r ≠ 0) :
    r ∈ Finset.Icc 87250 89914 := by
  have hlo := physicalSourceRadialMask_lower_le 5 j 39 r hm
  have hhi := physicalSourceRadialMask_le_rmax 5 j 39 r hm
  dsimp only at hhi
  rw [group5_lowerRadius_floor] at hlo
  rw [Finset.mem_Icc]
  omega

/-- Upper-bound any masked radial sum by the constant-`1` window sum over `[rLo, rHi]`. -/
lemma masked_radial_sum_le_const_one {g : Fin 6} {j d rLo rHi : ℕ} {c : ℕ → ℝ}
    (hc_nn : ∀ r, 0 ≤ c r) :
    ∑ r ∈ Finset.Icc rLo rHi, physicalSourceRadialMask g j d r * c r ≤
      ∑ r ∈ Finset.Icc rLo rHi, (1 : ℝ) * c r := by
  refine Finset.sum_le_sum (fun r _ => ?_)
  exact mul_le_mul_of_nonneg_right (physicalSourceRadialMask_le_one g j d r) (hc_nn r)

/-- Elementary aliasing prefactor bound for constant-`1` radial window `Icc rLo rHi`. -/
lemma radial_window_aliasing_factor_le {rLo rHi : ℕ} (hlo : rLo ≤ rHi) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∑ r ∈ Finset.Icc rLo rHi, |(1 : ℝ)| * Real.exp (σ * (r : ℝ)) ≤
      ((rHi + 1 - rLo : ℕ) : ℝ) * Real.exp (σ * (rHi : ℝ)) := by
  have hle : ∑ r ∈ Finset.Icc rLo rHi, |(1 : ℝ)| * Real.exp (σ * (r : ℝ)) ≤
      ∑ _r ∈ Finset.Icc rLo rHi, Real.exp (σ * (rHi : ℝ)) := by
    refine Finset.sum_le_sum (fun r hr => ?_)
    rw [abs_one, one_mul]
    apply Real.exp_le_exp.mpr
    have hrhi : (r : ℝ) ≤ (rHi : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hr).2
    nlinarith
  refine hle.trans (le_of_eq ?_)
  have hIcc : Finset.Icc rLo rHi = Finset.Ico rLo (rHi + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

end RadialMaskWindowSupport

section RadialWindowQEvaluator

/-- Scaled frequency parameter `w * W` for the radial window DFT factor
`exp((σ - i * 2 * π * m / (8 * K)) * r)` at block half-width `W`. -/
def radialWindowStepBox2 (K m W : ℕ) (sigmaNum sigmaDen : ℤ) : CBox2 :=
  ⟨IBox2.ofRat (sigmaNum * (W : ℤ)) sigmaDen,
    (IBox2.ofRat (-(2 * (m : ℤ) * (W : ℤ))) (8 * (K : ℤ))).mulFast IBox2.pi⟩

/-- Computable `CBox2` evaluator for the radial-window DFT factor
`∑ r ∈ Icc rLo rHi, exp(σ * r) * (rootOfUnity (8 * K) ^ (-r)) ^ m`
using `powSumShifted2` and `evalBlockFromBasis2` from `TrialIHCore`. -/
def evalRadialWindowQ2 (K m rLo rHi : ℕ) (sigmaNum sigmaDen : ℤ)
    (W Nt : ℕ) (err : ℤ) : CBox2 :=
  let L := rHi + 1 - rLo
  let jc_rel := L / 2
  let jc := rLo + jc_rel
  let expJc := CBox2.expPosConjRoot2 K m jc sigmaNum sigmaDen
  let moms := powSumShifted2 (Nt - 1) L jc_rel W
  let basis := evalBasis2 (radialWindowStepBox2 K m W sigmaNum sigmaDen) Nt
  evalBlockFromBasis2 expJc moms basis err

private lemma mem_radialWindowStepBox2 {K m W : ℕ} (hK : 0 < K)
    {sigmaNum sigmaDen : ℤ} (hden : 0 < sigmaDen) :
    (radialWindowStepBox2 K m W sigmaNum sigmaDen).mem
      ((((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ) * (W : ℂ) -
        (((2 * Real.pi * (m : ℝ) / ((8 * K : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) * (W : ℂ)) := by
  unfold radialWindowStepBox2
  constructor
  · have h1 := IBox2.mem_ofRat (sigmaNum * (W : ℤ)) hden
    have heq : (((sigmaNum * (W : ℤ) : ℤ) : ℝ) / (sigmaDen : ℝ)) =
        ((((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ) * (W : ℂ) -
          (((2 * Real.pi * (m : ℝ) / ((8 * K : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) * (W : ℂ)).re := by
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im]
      push_cast
      ring
    rwa [heq] at h1
  · have h8K : (0 : ℤ) < 8 * (K : ℤ) := by omega
    have h1 := IBox2.mem_ofRat (-(2 * (m : ℤ) * (W : ℤ))) h8K
    have hmul := IBox2.mem_mulFast h1 IBox2.mem_pi
    have heq : ((-(2 * (m : ℤ) * (W : ℤ)) : ℤ) : ℝ) / ((8 * (K : ℤ) : ℤ) : ℝ) * Real.pi =
        ((((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ) * (W : ℂ) -
          (((2 * Real.pi * (m : ℝ) / ((8 * K : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) * (W : ℂ)).im := by
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im]
      push_cast
      ring
    rwa [heq] at hmul

/-- Soundness of `evalRadialWindowQ2` for ANY radial window `[rLo, rHi]` (all 25 windows
across the 6 tables) with zero hardcoded window moment tables. -/
theorem mem_evalRadialWindowQ2 {K m rLo rHi W Nt : ℕ}
    (hK : 0 < K) (hlo : rLo ≤ rHi) (hW : 0 < W) (hW_half : (rHi + 1 - rLo) / 2 + 1 ≤ W)
    (hNt : 1 ≤ Nt) {sigmaNum sigmaDen : ℤ} (hden : 0 < sigmaDen) {err : ℤ}
    (herr : Real.exp (((sigmaNum : ℝ) / (sigmaDen : ℝ)) * ((rLo + (rHi + 1 - rLo) / 2 : ℕ) : ℝ)) *
      ((rHi + 1 - rLo : ℕ) : ℝ) *
      (‖((((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ) -
          ((2 * Real.pi * (m : ℝ) / ((8 * K : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) * (W : ℂ)‖ ^ Nt /
        (Nat.factorial Nt : ℝ) *
        Real.exp ‖((((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ) -
          ((2 * Real.pi * (m : ℝ) / ((8 * K : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) * (W : ℂ)‖) ≤
      (err : ℝ) / (iScale2 : ℝ)) :
    (evalRadialWindowQ2 K m rLo rHi sigmaNum sigmaDen W Nt err).mem
      (∑ r ∈ Finset.Icc rLo rHi,
        ((1 : ℝ) : ℂ) *
          Complex.exp ((((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ) * (r : ℂ)) *
          (rootOfUnity (8 * K) ^ (-(r : ℤ))) ^ m) := by
  unfold evalRadialWindowQ2
  dsimp only
  set L : ℕ := rHi + 1 - rLo
  set jc_rel : ℕ := L / 2
  set jc : ℕ := rLo + jc_rel
  set σ : ℝ := (sigmaNum : ℝ) / (sigmaDen : ℝ)
  set w : ℂ := (σ : ℂ) - ((2 * Real.pi * (m : ℝ) / ((8 * K : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I
  have hIcc : Finset.Icc rLo rHi = Finset.Ico rLo (rLo + L) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hdist : ∀ r ∈ Finset.Ico rLo (rLo + L), |(r : ℝ) - (jc : ℝ)| ≤ (W : ℝ) := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    rw [abs_le]
    constructor
    · have : (jc : ℤ) - (r : ℤ) ≤ (W : ℤ) := by omega
      have hR : (jc : ℝ) - (r : ℝ) ≤ (W : ℝ) := by exact_mod_cast this
      linarith
    · have : (r : ℤ) - (jc : ℤ) ≤ (W : ℤ) := by omega
      have hR : (r : ℝ) - (jc : ℝ) ≤ (W : ℝ) := by exact_mod_cast this
      linarith
  have hexp : (CBox2.expPosConjRoot2 K m jc sigmaNum sigmaDen).mem (Complex.exp (w * (jc : ℂ))) := by
    have h1 := CBox2.mem_expPosConjRoot2 (K := K) (m := m) (jc := jc) (sigmaNum := sigmaNum) hK hden
    have heq : (Complex.exp (σ : ℂ) * rootOfUnity (8 * K) ^ (-(m : ℤ))) ^ jc =
        Complex.exp (w * (jc : ℂ)) := by
      rw [mul_pow, ← Complex.exp_nat_mul, ← zpow_natCast (rootOfUnity (8 * K) ^ (-(m : ℤ))),
        ← zpow_mul, rootOfUnity_zpow, ← Complex.exp_add]
      congr 1
      dsimp only [w]
      push_cast
      ring
    rwa [heq] at h1
  have hstep : (radialWindowStepBox2 K m W sigmaNum sigmaDen).mem (w * (W : ℂ)) := by
    have h1 := mem_radialWindowStepBox2 (K := K) (m := m) (W := W) (sigmaNum := sigmaNum) hK hden
    have heq : (σ : ℂ) * (W : ℂ) -
        (((2 * Real.pi * (m : ℝ) / ((8 * K : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) * (W : ℂ) =
        w * (W : ℂ) := by
      dsimp only [w]
      ring
    rwa [heq] at h1
  have hbasis_len : (evalBasis2 (radialWindowStepBox2 K m W sigmaNum sigmaDen) Nt).length = Nt :=
    evalBasis2_length _ Nt
  have hbasis : ∀ n (hn : n < Nt),
      ((evalBasis2 (radialWindowStepBox2 K m W sigmaNum sigmaDen) Nt)[n]'(by rw [hbasis_len]; exact hn)).mem
        ((w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ)) :=
    mem_evalBasis2 hstep Nt
  have hmoms_len : Nt ≤ (powSumShifted2 (Nt - 1) L jc_rel W).length := by
    rw [powSumShifted2_length]
    omega
  have hmoms : ∀ n (hn : n < Nt),
      ((powSumShifted2 (Nt - 1) L jc_rel W)[n]'(by omega)).mem
        (∑ r ∈ Finset.Ico rLo (rLo + L), (1 : ℝ) * (((r : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n) := by
    intro n hn
    have h1 := mem_powSumShifted2 (P := Nt - 1) (L := L) (jc_rel := jc_rel) hW n (by omega)
    have hsum_eq : ∑ j ∈ Finset.range L, (((j : ℝ) - (jc_rel : ℝ)) / (W : ℝ)) ^ n =
        ∑ r ∈ Finset.Ico rLo (rLo + L), (1 : ℝ) * (((r : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n := by
      rw [Finset.sum_Ico_eq_sum_range]
      have hsub : rLo + L - rLo = L := by omega
      rw [hsub]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hjc : ((rLo + j : ℕ) : ℝ) - (jc : ℝ) = (j : ℝ) - (jc_rel : ℝ) := by
        dsimp only [jc]
        push_cast
        ring
      rw [one_mul, hjc]
    rwa [hsum_eq] at h1
  have herr' : Real.exp (w.re * (jc : ℝ)) *
      (∑ _r ∈ Finset.Ico rLo (rLo + L), |(1 : ℝ)|) *
      (‖w * (W : ℂ)‖ ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp ‖w * (W : ℂ)‖) ≤
      (err : ℝ) / (iScale2 : ℝ) := by
    have hwre : w.re = σ := by
      change ((σ : ℂ) - ((2 * Real.pi * (m : ℝ) / ((8 * K : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I).re = σ
      rw [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hcard : ∑ _r ∈ Finset.Ico rLo (rLo + L), |(1 : ℝ)| = (L : ℝ) := by
      simp [abs_one, Nat.card_Ico]
    rw [hwre, hcard]
    exact herr
  have hmain := mem_evalBlockFromBasis2 (a := rLo) (b := rLo + L) (jc := jc) (W := W) (Nt := Nt)
    hW hdist hexp hbasis_len hbasis hmoms_len hmoms herr'
  have hsum_target :
      ∑ r ∈ Finset.Ico rLo (rLo + L), ((1 : ℝ) : ℂ) * Complex.exp (w * (r : ℂ)) =
      ∑ r ∈ Finset.Icc rLo rHi,
        ((1 : ℝ) : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity (8 * K) ^ (-(r : ℤ))) ^ m := by
    rw [hIcc]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have hexp_r : Complex.exp (w * (r : ℂ)) =
        Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity (8 * K) ^ (-(r : ℤ))) ^ m := by
      rw [← zpow_natCast (rootOfUnity (8 * K) ^ (-(r : ℤ))), ← zpow_mul, rootOfUnity_zpow,
        ← Complex.exp_add]
      congr 1
      dsimp only [w]
      push_cast
      ring
    rw [hexp_r, mul_assoc]
  rwa [hsum_target] at hmain

end RadialWindowQEvaluator

end PrimeGap186
