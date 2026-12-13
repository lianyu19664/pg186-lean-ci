import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCert

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

namespace PrimeGap186

section UnconditionalCapBounds

/-- Any `r` in the support of `physicalSourceRadialMask g j d` satisfies
`(⌊(physicalSourceGroup g).lowerRadius / trialMesh⌋ : ℤ) - d + 1 ≤ r`. -/
lemma physicalSourceRadialMask_lower_le (g : Fin 6) (j d r : ℕ)
    (hm : physicalSourceRadialMask g j d r ≠ 0) :
    (⌊(physicalSourceGroup g).lowerRadius / trialMesh⌋ : ℤ) - (d : ℤ) + 1 ≤ (r : ℤ) := by
  unfold physicalSourceRadialMask at hm
  dsimp only at hm
  have hcase : ∀ (c : ℚ) (rmax : ℕ), (physicalSourceGroup g).lowerRadius ≤ c →
      (if j < physicalSourceRowCount g ∧
          r ≤ rmax ∧
          (⌊c / trialMesh⌋ : ℤ) - (d : ℤ) + 1 ≤ (r : ℤ) ∧
          (r : ℤ) ≤ (⌊(physicalSourceGroup g).upperRadius / trialMesh⌋ : ℤ)
        then (1 : ℝ) else 0) ≠ 0 →
      (⌊(physicalSourceGroup g).lowerRadius / trialMesh⌋ : ℤ) - (d : ℤ) + 1 ≤ (r : ℤ) := by
    intro c rmax hc hne
    by_contra hlt
    have hmesh : (0 : ℚ) < trialMesh := by unfold trialMesh; norm_num
    have hdiv : (physicalSourceGroup g).lowerRadius / trialMesh ≤ c / trialMesh :=
      div_le_div_of_nonneg_right hc hmesh.le
    have hfl : (⌊(physicalSourceGroup g).lowerRadius / trialMesh⌋ : ℤ) ≤ ⌊c / trialMesh⌋ :=
      Int.floor_mono hdiv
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
      have hcle : (physicalSourceGroup g).lowerRadius ≤ c := by
        unfold physicalSourceLowClipping at hclip
        dsimp only at hclip
        split_ifs at hclip
        all_goals
          try exact absurd hclip (by decide)
          try (injection hclip with hc; rw [← hc]; exact le_max_left _ _)
      exact hcase c _ hcle hm
  · simp only [hk, ↓reduceIte] at hm
    exact hcase _ _ (le_refl _) hm

private lemma omegaPrefix_zero (ν : Fin 2) : physicalSourceOmegaPrefix ν 0 = 0 := rfl

private lemma omegaPrefix_succ (ν : Fin 2) (t : ℕ) :
    physicalSourceOmegaPrefix ν (t + 1) =
      let Ω : ℚ := if ν = 0 then 12499 / 1000000 else 253 / 20000
      let ε : ℚ := if ν = 0 then 1 / 1000000 else 1 / 10000000
      let E : ℚ := physicalSourceRho *
        (physicalSourceOuterRadius + physicalSourceInnerRadius ν) - 1 / 2
      let cs := physicalSourceAffine ν t
      let prev := physicalSourceOmegaPrefix ν t
      if prev = Ω then Ω else
        min Ω ((cs.1 - ε - E + 2 * prev - 1 / 10000000) / cs.2) := rfl

lemma group0_lowerRadius_floor :
    (⌊(physicalSourceGroup 0).lowerRadius / trialMesh⌋ : ℤ) = 89236 := by
  rw [Int.floor_eq_iff]
  norm_num [physicalSourceGroup, physicalSourceRow, omegaPrefix_succ, omegaPrefix_zero,
    physicalSourceAffine, physicalSourceOrder, physicalSourceRho,
    physicalSourceInnerRadius, physicalSourceOuterRadius, physicalSourceAdvance, trialMesh]

lemma group1_lowerRadius_floor :
    (⌊(physicalSourceGroup 1).lowerRadius / trialMesh⌋ : ℤ) = 95638 := by
  rw [Int.floor_eq_iff]
  norm_num [physicalSourceGroup, physicalSourceRow, omegaPrefix_succ, omegaPrefix_zero,
    physicalSourceAffine, physicalSourceOrder, physicalSourceRho,
    physicalSourceInnerRadius, physicalSourceOuterRadius, physicalSourceAdvance, trialMesh]

lemma group2_lowerRadius_floor :
    (⌊(physicalSourceGroup 2).lowerRadius / trialMesh⌋ : ℤ) = 84969 := by
  rw [Int.floor_eq_iff]
  norm_num [physicalSourceGroup, physicalSourceRow, omegaPrefix_succ, omegaPrefix_zero,
    physicalSourceAffine, physicalSourceOrder, physicalSourceRho,
    physicalSourceInnerRadius, physicalSourceOuterRadius, physicalSourceAdvance, trialMesh]

lemma group3_lowerRadius_floor :
    (⌊(physicalSourceGroup 3).lowerRadius / trialMesh⌋ : ℤ) = 87233 := by
  rw [Int.floor_eq_iff]
  norm_num [physicalSourceGroup, physicalSourceRow, omegaPrefix_succ, omegaPrefix_zero,
    physicalSourceAffine, physicalSourceOrder, physicalSourceRho,
    physicalSourceInnerRadius, physicalSourceOuterRadius, physicalSourceAdvance, trialMesh]

lemma group4_lowerRadius_floor :
    (⌊(physicalSourceGroup 4).lowerRadius / trialMesh⌋ : ℤ) = 85200 := by
  rw [Int.floor_eq_iff]
  norm_num [physicalSourceGroup, physicalSourceRow, omegaPrefix_succ, omegaPrefix_zero,
    physicalSourceAffine, physicalSourceOrder, physicalSourceRho,
    physicalSourceInnerRadius, physicalSourceOuterRadius, physicalSourceAdvance, trialMesh]

lemma group5_lowerRadius_floor :
    (⌊(physicalSourceGroup 5).lowerRadius / trialMesh⌋ : ℤ) = 87288 := by
  rw [Int.floor_eq_iff]
  norm_num [physicalSourceGroup, physicalSourceRow, omegaPrefix_succ, omegaPrefix_zero,
    physicalSourceAffine, physicalSourceOrder, physicalSourceRho,
    physicalSourceInnerRadius, physicalSourceOuterRadius, physicalSourceAdvance, trialMesh]

/-- Unconditional cap bound `≤ 49152` for all rows of Group 0 (`outerOrderTwoBounds`). -/
theorem outer0_hcap (j r : ℕ) (hm : physicalSourceRadialMask 0 j 40 r ≠ 0) :
    physicalSourceAlignedCapIndex 0 r ≤ 49152 := by
  have h := physicalSourceRadialMask_lower_le 0 j 40 r hm
  rw [group0_lowerRadius_floor] at h
  exact physicalSourceAlignedCapIndex_g0_le_49152 (by omega)

/-- Unconditional cap bound `≤ 46580` for all rows of Group 1 (`outerOrderFiveHalvesBounds`). -/
theorem outer1_hcap (j r : ℕ) (hm : physicalSourceRadialMask 1 j 40 r ≠ 0) :
    physicalSourceAlignedCapIndex 1 r ≤ 46580 := by
  have h := physicalSourceRadialMask_lower_le 1 j 40 r hm
  rw [group1_lowerRadius_floor] at h
  rw [physicalSourceAlignedCapIndex_g1_eq_46580 (by omega)]

/-- Unconditional cap bound `≤ 46580` for all rows of Group 2 (`innerBaseOrderTwoBounds`). -/
theorem inner2_hcap (j r : ℕ) (hm : physicalSourceRadialMask 2 j 39 r ≠ 0) :
    physicalSourceAlignedCapIndex 2 r ≤ 46580 := by
  have h := physicalSourceRadialMask_lower_le 2 j 39 r hm
  rw [group2_lowerRadius_floor] at h
  exact physicalSourceAlignedCapIndex_g2_le_46580 (by omega)

/-- Unconditional cap bound `≤ 46580` for all rows of Group 3 (`innerBaseOrderFiveHalvesBounds`). -/
theorem inner3_hcap (j r : ℕ) (hm : physicalSourceRadialMask 3 j 39 r ≠ 0) :
    physicalSourceAlignedCapIndex 3 r ≤ 46580 := by
  have h := physicalSourceRadialMask_lower_le 3 j 39 r hm
  rw [group3_lowerRadius_floor] at h
  rw [physicalSourceAlignedCapIndex_g3_eq_35265 (by omega)]
  omega

/-- Unconditional cap bound `≤ 46580` for all rows of Group 4 (`innerEnlargedOrderTwoBounds`). -/
theorem inner4_hcap (j r : ℕ) (hm : physicalSourceRadialMask 4 j 39 r ≠ 0) :
    physicalSourceAlignedCapIndex 4 r ≤ 46580 := by
  have h := physicalSourceRadialMask_lower_le 4 j 39 r hm
  rw [group4_lowerRadius_floor] at h
  exact physicalSourceAlignedCapIndex_g4_le_46580 (by omega)

/-- Unconditional cap bound `≤ 46580` for all rows of Group 5 (`innerEnlargedOrderFiveHalvesBounds`). -/
theorem inner5_hcap (j r : ℕ) (hm : physicalSourceRadialMask 5 j 39 r ≠ 0) :
    physicalSourceAlignedCapIndex 5 r ≤ 46580 := by
  have h := physicalSourceRadialMask_lower_le 5 j 39 r hm
  rw [group5_lowerRadius_floor] at h
  rw [physicalSourceAlignedCapIndex_g5_eq_35419 (by omega)]
  omega

end UnconditionalCapBounds

section NormalizedScaleBridge

/-- Lower bound on `sourceNormLo40 / cNorm ^ 40` via Bernoulli inequality (avoids expanding 40th powers). -/
lemma normLo40_div_cNorm40_ge :
    (99999999999 : ℝ) / (10 : ℝ) ^ 11 ≤ sourceNormLo40 / (cNorm : ℝ) ^ 40 := by
  have hratio : sourceNormLo40 / (cNorm : ℝ) ^ 40 =
      (1 + (-18 / (212181325411832 : ℝ))) ^ 40 := by
    unfold sourceNormLo40 cNorm
    rw [← div_pow]
    congr 1
    push_cast
    norm_num
  rw [hratio]
  have hge : (-2 : ℝ) ≤ -18 / (212181325411832 : ℝ) := by norm_num
  have hbern := one_add_mul_le_pow hge 40
  have hlin : (99999999999 : ℝ) / (10 : ℝ) ^ 11 ≤
      1 + (40 : ℕ) * (-18 / (212181325411832 : ℝ)) := by
    norm_num
  exact hlin.trans hbern

/-- Clean `cNorm ^ 40`-scaled lower bound on `sourceIHLo * sourceNormLo40`. -/
lemma sourceIHLo_mul_normLo40_ge :
    ((23685317815 : ℝ) / (10 : ℝ) ^ 24) * (cNorm : ℝ) ^ 40 ≤ sourceIHLo * sourceNormLo40 := by
  have hc40 : (0 : ℝ) < (cNorm : ℝ) ^ 40 := pow_pos cNorm_pos 40
  have h1 := normLo40_div_cNorm40_ge
  have h2 : ((99999999999 : ℝ) / (10 : ℝ) ^ 11) * (cNorm : ℝ) ^ 40 ≤ sourceNormLo40 :=
    (le_div_iff₀ hc40).mp h1
  have hIH : (0 : ℝ) ≤ sourceIHLo := sourceIHLo_pos.le
  have hmul := mul_le_mul_of_nonneg_left h2 hIH
  have hconst : (23685317815 : ℝ) / (10 : ℝ) ^ 24 ≤
      sourceIHLo * ((99999999999 : ℝ) / (10 : ℝ) ^ 11) := by
    unfold sourceIHLo
    norm_num
  calc ((23685317815 : ℝ) / (10 : ℝ) ^ 24) * (cNorm : ℝ) ^ 40
      ≤ (sourceIHLo * ((99999999999 : ℝ) / (10 : ℝ) ^ 11)) * (cNorm : ℝ) ^ 40 :=
        mul_le_mul_of_nonneg_right hconst hc40.le
    _ = sourceIHLo * (((99999999999 : ℝ) / (10 : ℝ) ^ 11) * (cNorm : ℝ) ^ 40) := by ring
    _ ≤ sourceIHLo * sourceNormLo40 := hmul

/-- Fast pure-natural-number check that `40 * (num / den) * cNorm ^ 40` is at most
`((target : ℝ) / 10^18) * sourceIHLo * sourceNormLo40`. -/
def checkNormUpperNat (num den target : ℕ) : Bool :=
  decide (0 < den ∧ 40 * num * 10 ^ 42 ≤ target * 23685317815 * den)

lemma checkNormUpperNat_sound {num den target : ℕ}
    (hchk : checkNormUpperNat num den target = true) :
    40 * (((num : ℝ) / (den : ℝ)) * (cNorm : ℝ) ^ 40) ≤
      ((target : ℝ) / (10 : ℝ) ^ 18) * sourceIHLo * sourceNormLo40 := by
  unfold checkNormUpperNat at hchk
  rw [decide_eq_true_eq] at hchk
  rcases hchk with ⟨hden, hle⟩
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have h42 : (0 : ℝ) < (10 : ℝ) ^ 42 := by positivity
  have hrat : 40 * ((num : ℝ) / (den : ℝ)) ≤
      ((target : ℝ) / (10 : ℝ) ^ 18) * ((23685317815 : ℝ) / (10 : ℝ) ^ 24) := by
    have hcast : (40 : ℝ) * (num : ℝ) * (10 : ℝ) ^ 42 ≤
        (target : ℝ) * (23685317815 : ℝ) * (den : ℝ) := by
      exact_mod_cast hle
    have heq1 : 40 * ((num : ℝ) / (den : ℝ)) = (40 * (num : ℝ)) / (den : ℝ) := by ring
    have heq2 : ((target : ℝ) / (10 : ℝ) ^ 18) * ((23685317815 : ℝ) / (10 : ℝ) ^ 24) =
        ((target : ℝ) * (23685317815 : ℝ)) / (10 : ℝ) ^ 42 := by ring
    rw [heq1, heq2, div_le_div_iff₀ hdenR h42]
    linarith
  have hc40 : (0 : ℝ) ≤ (cNorm : ℝ) ^ 40 := (pow_pos cNorm_pos 40).le
  calc 40 * (((num : ℝ) / (den : ℝ)) * (cNorm : ℝ) ^ 40)
      = (40 * ((num : ℝ) / (den : ℝ))) * (cNorm : ℝ) ^ 40 := by ring
    _ ≤ (((target : ℝ) / (10 : ℝ) ^ 18) * ((23685317815 : ℝ) / (10 : ℝ) ^ 24)) * (cNorm : ℝ) ^ 40 :=
        mul_le_mul_of_nonneg_right hrat hc40
    _ = ((target : ℝ) / (10 : ℝ) ^ 18) * (((23685317815 : ℝ) / (10 : ℝ) ^ 24) * (cNorm : ℝ) ^ 40) := by ring
    _ ≤ ((target : ℝ) / (10 : ℝ) ^ 18) * (sourceIHLo * sourceNormLo40) :=
        mul_le_mul_of_nonneg_left sourceIHLo_mul_normLo40_ge (by positivity)
    _ = ((target : ℝ) / (10 : ℝ) ^ 18) * sourceIHLo * sourceNormLo40 := by ring

end NormalizedScaleBridge

section WitnessConstructors

/-- Construct an `OuterRootWitness` from a `cNorm ^ 40`-normalized rational bound `num / den`. -/
noncomputable def mkOuterRootWitness_norm (g : Fin 6) (j target num den : ℕ)
    (hchk : checkNormUpperNat num den target = true)
    (hlint : ∀ i : Fin 40,
      ∫⁻ X : Fin 40 → FiniteMeasure ℝ,
        ENNReal.ofReal (physicalSourceCover g j X *
          faceWeightCell (∑ k : Fin 39, trialCellIndex (i.removeNth X k)) *
          ((∏ k : Fin 40, (trialProfileValue (trialCellIndex (X k)) : ℝ) ^ 2) *
            trialPolyCell (fun k => trialCellIndex (X k)) ^ 2))
        ∂Measure.pi (fun _ : Fin 40 => trialPhysicalMeasure) ≤
        ENNReal.ofReal (((num : ℝ) / (den : ℝ)) * (cNorm : ℝ) ^ 40)) :
    OuterRootWitness g j target :=
  { B := ((num : ℝ) / (den : ℝ)) * (cNorm : ℝ) ^ 40
    hB_nonneg := mul_nonneg (div_nonneg (Nat.cast_nonneg num) (Nat.cast_nonneg den))
      (pow_pos cNorm_pos 40).le
    hlintegral := hlint
    hnum := checkNormUpperNat_sound hchk }

/-- Construct an `OuterFace0Witness` from a `cNorm ^ 40`-normalized rational bound `num / den`,
automatically discharging `hcap` via `outer0_hcap`. -/
noncomputable def mkOuterFace0Witness_norm (j target num den : ℕ)
    (hchk : checkNormUpperNat num den target = true)
    (hlint : ∀ i : Fin 40,
      ∫⁻ X : Fin 40 → FiniteMeasure ℝ,
        ENNReal.ofReal (physicalSourceCover 0 j X *
          faceWeightCell (∑ k : Fin 39, trialCellIndex (i.removeNth X k)) *
          (outerShellPrefix 1 (fun k => trialCellIndex (i.removeNth X k)) ^ 2 +
            outerShellPrefix 2 (fun k => trialCellIndex (i.removeNth X k)) ^ 2))
        ∂Measure.pi (fun _ : Fin 40 => trialPhysicalMeasure) ≤
        ENNReal.ofReal (((num : ℝ) / (den : ℝ)) * (cNorm : ℝ) ^ 40)) :
    OuterFace0Witness j target :=
  { B := ((num : ℝ) / (den : ℝ)) * (cNorm : ℝ) ^ 40
    hB_nonneg := mul_nonneg (div_nonneg (Nat.cast_nonneg num) (Nat.cast_nonneg den))
      (pow_pos cNorm_pos 40).le
    hcap := outer0_hcap j
    hlintegral := hlint
    hnum := checkNormUpperNat_sound hchk }

/-- Construct an `OuterFace1Witness` from a `cNorm ^ 40`-normalized rational bound `num / den`,
automatically discharging `hcap` via `outer1_hcap`. -/
noncomputable def mkOuterFace1Witness_norm (j target num den : ℕ)
    (hchk : checkNormUpperNat num den target = true)
    (hlint : ∀ i : Fin 40,
      ∫⁻ X : Fin 40 → FiniteMeasure ℝ,
        ENNReal.ofReal (physicalSourceCover 1 j X *
          faceWeightCell (∑ k : Fin 39, trialCellIndex (i.removeNth X k)) *
          outerShellPrefix 2 (fun k => trialCellIndex (i.removeNth X k)) ^ 2)
        ∂Measure.pi (fun _ : Fin 40 => trialPhysicalMeasure) ≤
        ENNReal.ofReal (((num : ℝ) / (den : ℝ)) * (cNorm : ℝ) ^ 40)) :
    OuterFace1Witness j target :=
  { B := ((num : ℝ) / (den : ℝ)) * (cNorm : ℝ) ^ 40
    hB_nonneg := mul_nonneg (div_nonneg (Nat.cast_nonneg num) (Nat.cast_nonneg den))
      (pow_pos cNorm_pos 40).le
    hcap := outer1_hcap j
    hlintegral := hlint
    hnum := checkNormUpperNat_sound hchk }

/-- Construct an `InnerMassWitness` for `g = 2, 3, 4, 5` from a `cNorm ^ 40`-normalized rational bound,
automatically discharging `hcap`. -/
noncomputable def mkInnerMassWitness_norm (g : Fin 6) (hg : 2 ≤ g.val) (j target num den : ℕ)
    (hchk : checkNormUpperNat num den target = true)
    (hlint : ∫⁻ Y : Fin 39 → FiniteMeasure ℝ,
        ENNReal.ofReal (physicalSourceCover g j Y *
          outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2)
        ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure) ≤
        ENNReal.ofReal (((num : ℝ) / (den : ℝ)) * (cNorm : ℝ) ^ 40)) :
    InnerMassWitness g j target :=
  { B := ((num : ℝ) / (den : ℝ)) * (cNorm : ℝ) ^ 40
    hB_nonneg := mul_nonneg (div_nonneg (Nat.cast_nonneg num) (Nat.cast_nonneg den))
      (pow_pos cNorm_pos 40).le
    hcap := by
      fin_cases g
      · exfalso; dsimp at hg; omega
      · exfalso; dsimp at hg; omega
      · exact inner2_hcap j
      · exact inner3_hcap j
      · exact inner4_hcap j
      · exact inner5_hcap j
    hlintegral := hlint
    hnum := checkNormUpperNat_sound hchk }

/-- Canonical maximal `cNorm ^ 40`-scaled bound for any integer table target `target : ℕ`,
retaining 99.999999995+ of the target ceiling with zero `IBox` rounding loss. -/
noncomputable def sourceTargetBound (target : ℕ) : ℝ :=
  (((target : ℝ) * 23685317815) / (40 * (10 : ℝ) ^ 42)) * (cNorm : ℝ) ^ 40

lemma sourceTargetBound_nonneg (target : ℕ) : 0 ≤ sourceTargetBound target := by
  unfold sourceTargetBound
  exact mul_nonneg (by positivity) (pow_pos cNorm_pos 40).le

lemma sourceTargetBound_hnum (target : ℕ) :
    40 * sourceTargetBound target ≤
      ((target : ℝ) / (10 : ℝ) ^ 18) * sourceIHLo * sourceNormLo40 := by
  unfold sourceTargetBound
  have hc40 : (0 : ℝ) ≤ (cNorm : ℝ) ^ 40 := (pow_pos cNorm_pos 40).le
  have heq : 40 * ((((target : ℝ) * 23685317815) / (40 * (10 : ℝ) ^ 42)) * (cNorm : ℝ) ^ 40) =
      ((target : ℝ) / (10 : ℝ) ^ 18) * (((23685317815 : ℝ) / (10 : ℝ) ^ 24) * (cNorm : ℝ) ^ 40) := by
    ring
  rw [heq]
  calc ((target : ℝ) / (10 : ℝ) ^ 18) * (((23685317815 : ℝ) / (10 : ℝ) ^ 24) * (cNorm : ℝ) ^ 40)
      ≤ ((target : ℝ) / (10 : ℝ) ^ 18) * (sourceIHLo * sourceNormLo40) :=
        mul_le_mul_of_nonneg_left sourceIHLo_mul_normLo40_ge (by positivity)
    _ = ((target : ℝ) / (10 : ℝ) ^ 18) * sourceIHLo * sourceNormLo40 := by ring

end WitnessConstructors

end PrimeGap186
