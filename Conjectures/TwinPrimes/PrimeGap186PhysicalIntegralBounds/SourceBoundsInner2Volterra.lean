import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2Gen

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set PrimeGap186PhysicalIntegralBounds

namespace PrimeGap186

section TwoStageVolterraContraction

/-- Multi-stage extension of `kind0Scaled_contraction_enclosure`:
if `|kind0ScaledDensity a c θ x - Q x| ≤ δ₀` on `(-∞, X₁]` (with `0 < a ≤ X₁ ≤ X₂`),
and on `(X₁, X₂]` the weighted residual satisfies
`exp(-dL₂ * x) * |scaledVolterraOp a c θ Q x - Q x| ≤ ε₂` with contraction factor
`q₂ = ((1 - exp(-(θ + dL₂) * a)) / (θ + dL₂) + (exp(-dL₂ * a) - exp(-dL₂ * c)) / dL₂) / X₁ < 1`,
then for all `x ≤ X₂`:
`|kind0ScaledDensity a c θ x - Q x| ≤ max δ₀ (ε₂ / (1 - q₂)) * exp(dL₂ * x)`. -/
theorem kind0Scaled_contraction_extend {a c θ dL₂ q₂ δ₀ ε₂ X₁ X₂ : ℝ}
    (ha : 0 < a) (hac : a ≤ c) (hθ_nn : 0 ≤ θ) (hdL₂_pos : 0 < dL₂)
    (haX₁ : a ≤ X₁) (hX₁₂ : X₁ ≤ X₂)
    (hq₂_lt : q₂ < 1) (hδ₀ : 0 ≤ δ₀) (hε₂ : 0 ≤ ε₂)
    (hq₂_bound : ((1 - Real.exp (-(θ + dL₂) * a)) / (θ + dL₂) +
      (Real.exp (-dL₂ * a) - Real.exp (-dL₂ * c)) / dL₂) / X₁ ≤ q₂)
    (Q : ℝ → ℝ) (hQ_meas : Measurable Q)
    (hQ_nonpos : ∀ x ≤ 0, Q x = 0)
    (hQ_bdd : ∃ C : ℝ, ∀ x ∈ Set.Ioc 0 X₂, |Q x| ≤ C)
    (hinit : ∀ x ≤ X₁, |kind0ScaledDensity a c θ x - Q x| ≤ δ₀)
    (hres : ∀ x ∈ Set.Ioc X₁ X₂,
      Real.exp (-dL₂ * x) * |scaledVolterraOp a c θ Q x - Q x| ≤ ε₂) :
    ∀ x ≤ X₂, |kind0ScaledDensity a c θ x - Q x| ≤
      max δ₀ (ε₂ / (1 - q₂)) * Real.exp (dL₂ * x) := by
  have hX₁_pos : 0 < X₁ := lt_of_lt_of_le ha haX₁
  have h1q₂ : 0 < 1 - q₂ := sub_pos.mpr hq₂_lt
  set S : Set ℝ := (fun x : ℝ => Real.exp (-dL₂ * x) * |kind0ScaledDensity a c θ x - Q x|) '' Set.Ioc 0 X₂
  have hS_bdd : BddAbove S := by
    rcases hQ_bdd with ⟨C, hC⟩
    set M0 : ℝ := Real.exp (Real.exp (max 0 θ * c) * ((c - a) / a))
    refine ⟨max 0 (M0 + C), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hexp_le : Real.exp (-dL₂ * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
    have hexp_th : Real.exp (-θ * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
    have hsc_le : |kind0ScaledDensity a c θ x| ≤ M0 := by
      unfold kind0ScaledDensity
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (kind0Density_nonneg _ _ _ _)]
      calc Real.exp (-θ * x) * kind0Density a c θ x
          ≤ 1 * M0 := mul_le_mul hexp_th (kind0Density_le_bound ha hac x) (kind0Density_nonneg _ _ _ _) zero_le_one
        _ = M0 := one_mul _
    have habs : |kind0ScaledDensity a c θ x - Q x| ≤ M0 + C :=
      (abs_sub _ _).trans (add_le_add hsc_le (hC x hx))
    calc Real.exp (-dL₂ * x) * |kind0ScaledDensity a c θ x - Q x|
        ≤ 1 * (M0 + C) := mul_le_mul hexp_le habs (abs_nonneg _) zero_le_one
      _ = M0 + C := one_mul _
      _ ≤ max 0 (M0 + C) := le_max_right _ _
  set M : ℝ := max 0 (sSup S)
  have hM_nn : 0 ≤ M := le_max_left _ _
  have hdiff_le_M : ∀ y ≤ X₂, |kind0ScaledDensity a c θ y - Q y| ≤ M * Real.exp (dL₂ * y) := by
    intro y hy
    by_cases hy0 : y ≤ 0
    · unfold kind0ScaledDensity
      rw [kind0Density_of_nonpos ha hy0, mul_zero, hQ_nonpos y hy0, sub_self, abs_zero]
      exact mul_nonneg hM_nn (Real.exp_nonneg _)
    · push Not at hy0
      have hmem : Real.exp (-dL₂ * y) * |kind0ScaledDensity a c θ y - Q y| ∈ S := ⟨y, ⟨hy0, hy⟩, rfl⟩
      have hle : Real.exp (-dL₂ * y) * |kind0ScaledDensity a c θ y - Q y| ≤ M :=
        (le_csSup hS_bdd hmem).trans (le_max_right _ _)
      have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (dL₂ * y))
      have hcancel : Real.exp (dL₂ * y) * (Real.exp (-dL₂ * y) * |kind0ScaledDensity a c θ y - Q y|) =
          |kind0ScaledDensity a c θ y - Q y| := by
        rw [← mul_assoc, ← Real.exp_add]
        have : dL₂ * y + -dL₂ * y = 0 := by ring
        rw [this, Real.exp_zero, one_mul]
      linarith
  have hstep : ∀ x ∈ Set.Ioc 0 X₂,
      Real.exp (-dL₂ * x) * |kind0ScaledDensity a c θ x - Q x| ≤ max δ₀ (q₂ * M + ε₂) := by
    intro x hx
    by_cases hx1 : x ≤ X₁
    · have hexp_le : Real.exp (-dL₂ * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
      calc Real.exp (-dL₂ * x) * |kind0ScaledDensity a c θ x - Q x|
          ≤ 1 * δ₀ := mul_le_mul hexp_le (hinit x hx1) (abs_nonneg _) zero_le_one
        _ = δ₀ := one_mul _
        _ ≤ max δ₀ (q₂ * M + ε₂) := le_max_left _ _
    · push Not at hx1
      have hx_pos : 0 < x := hx.1
      have hfv : kind0ScaledDensity a c θ x = scaledVolterraOp a c θ (kind0ScaledDensity a c θ) x := by
        have hv : kind0Density a c θ x = volterraOp a c θ (kind0Density a c θ) x := by
          unfold volterraOp
          rw [← kind0Density_volterra ha hac hx_pos, mul_div_cancel_left₀ _ hx_pos.ne']
        have hrew : (fun y => Real.exp (θ * y) * kind0ScaledDensity a c θ y) = kind0Density a c θ := by
          funext y; unfold kind0ScaledDensity
          rw [← mul_assoc, ← Real.exp_add]
          have : θ * y + -θ * y = 0 := by ring
          rw [this, Real.exp_zero, one_mul]
        calc kind0ScaledDensity a c θ x = Real.exp (-θ * x) * kind0Density a c θ x := rfl
          _ = Real.exp (-θ * x) * volterraOp a c θ (kind0Density a c θ) x := by rw [hv]
          _ = Real.exp (-θ * x) * volterraOp a c θ (fun y => Real.exp (θ * y) * kind0ScaledDensity a c θ y) x := by
              rw [hrew]
          _ = scaledVolterraOp a c θ (kind0ScaledDensity a c θ) x :=
              exp_neg_mul_volterraOp_eq_scaled hac (kind0ScaledDensity a c θ)
      have htri : |kind0ScaledDensity a c θ x - Q x| ≤
          |scaledVolterraOp a c θ (kind0ScaledDensity a c θ) x - scaledVolterraOp a c θ Q x| +
          |scaledVolterraOp a c θ Q x - Q x| := by
        rw [hfv]; exact abs_sub_le _ _ _
      have hQ_bdd_all : ∃ C0 : ℝ, ∀ y ≤ X₂, |Q y| ≤ C0 := by
        rcases hQ_bdd with ⟨C, hC⟩
        refine ⟨max 0 C, fun y hy => ?_⟩
        by_cases hy0 : y ≤ 0
        · rw [hQ_nonpos y hy0, abs_zero]; exact le_max_left _ _
        · exact (hC y ⟨lt_of_not_ge hy0, hy⟩).trans (le_max_right _ _)
      rcases hQ_bdd_all with ⟨C0, hC0⟩
      set M0 : ℝ := Real.exp (Real.exp (max 0 θ * c) * ((c - a) / a))
      have hf_meas : Measurable (kind0ScaledDensity a c θ) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
          (measurable_kind0Density a c θ)
      have hf_bdd : ∀ y, |kind0ScaledDensity a c θ y| ≤ M0 := by
        intro y
        by_cases hy0 : y ≤ 0
        · unfold kind0ScaledDensity
          rw [kind0Density_of_nonpos ha hy0, mul_zero, abs_zero]
          exact Real.exp_nonneg _
        · push Not at hy0
          unfold kind0ScaledDensity
          rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (kind0Density_nonneg _ _ _ _)]
          calc Real.exp (-θ * y) * kind0Density a c θ y
              ≤ 1 * M0 := mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith))
                (kind0Density_le_bound ha hac y) (kind0Density_nonneg _ _ _ _) zero_le_one
            _ = M0 := one_mul _
      have hint_I1 : IntegrableOn (fun y => Real.exp (-θ * (x - y)) * kind0ScaledDensity a c θ y) (Set.Ioc (x - a) x) := by
        have : IsFiniteMeasure (volume.restrict (Set.Ioc (x - a) x)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
        refine Integrable.of_bound
          (((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).measurable).mul
            hf_meas).aestronglyMeasurable M0 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-θ * (x - y)) * |kind0ScaledDensity a c θ y|
            ≤ 1 * M0 := mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [hy.2])) (hf_bdd y) (abs_nonneg _) zero_le_one
          _ = M0 := one_mul _
      have hint_Q1 : IntegrableOn (fun y => Real.exp (-θ * (x - y)) * Q y) (Set.Ioc (x - a) x) := by
        have : IsFiniteMeasure (volume.restrict (Set.Ioc (x - a) x)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
        refine Integrable.of_bound
          (((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).measurable).mul
            hQ_meas).aestronglyMeasurable C0 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-θ * (x - y)) * |Q y|
            ≤ 1 * C0 := mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [hy.2]))
              (hC0 y (hy.2.trans hx.2)) (abs_nonneg _) zero_le_one
          _ = C0 := one_mul _
      have hint_I2 : IntegrableOn (kind0ScaledDensity a c θ) (Set.Ioc (x - c) (x - a)) := by
        have : IsFiniteMeasure (volume.restrict (Set.Ioc (x - c) (x - a))) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
        refine Integrable.of_bound hf_meas.aestronglyMeasurable M0 ?_
        filter_upwards with y; rw [Real.norm_eq_abs]; exact hf_bdd y
      have hint_Q2 : IntegrableOn Q (Set.Ioc (x - c) (x - a)) := by
        have : IsFiniteMeasure (volume.restrict (Set.Ioc (x - c) (x - a))) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
        refine Integrable.of_bound hQ_meas.aestronglyMeasurable C0 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        rw [Real.norm_eq_abs]; exact hC0 y (by linarith [hy.2, hx.2])
      have hI1_bd : |(∫ y in Set.Ioc (x - a) x, Real.exp (-θ * (x - y)) * kind0ScaledDensity a c θ y) -
            (∫ y in Set.Ioc (x - a) x, Real.exp (-θ * (x - y)) * Q y)| ≤
          M * Real.exp (dL₂ * x) * ((1 - Real.exp (-(θ + dL₂) * a)) / (θ + dL₂)) := by
        rw [← MeasureTheory.integral_sub hint_I1 hint_Q1]
        have hpt : ∀ y ∈ Set.Ioc (x - a) x,
            |Real.exp (-θ * (x - y)) * kind0ScaledDensity a c θ y - Real.exp (-θ * (x - y)) * Q y| ≤
            M * Real.exp (dL₂ * x) * Real.exp (-(θ + dL₂) * (x - y)) := by
          intro y hy
          rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
          calc Real.exp (-θ * (x - y)) * |kind0ScaledDensity a c θ y - Q y|
              ≤ Real.exp (-θ * (x - y)) * (M * Real.exp (dL₂ * y)) :=
                mul_le_mul_of_nonneg_left (hdiff_le_M y (hy.2.trans hx.2)) (Real.exp_nonneg _)
            _ = M * (Real.exp (dL₂ * x) * Real.exp (-(θ + dL₂) * (x - y))) := by
                rw [← mul_assoc, mul_comm (Real.exp (-θ * (x - y))) M, mul_assoc, ← Real.exp_add, ← Real.exp_add]
                congr 2; ring
            _ = _ := by ring
        have hint_rhs : IntegrableOn (fun y => M * Real.exp (dL₂ * x) * Real.exp (-(θ + dL₂) * (x - y)))
            (Set.Ioc (x - a) x) :=
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id)))).continuousOn).integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self
        have habs_int : |∫ y in Set.Ioc (x - a) x,
              (Real.exp (-θ * (x - y)) * kind0ScaledDensity a c θ y - Real.exp (-θ * (x - y)) * Q y)| ≤
            ∫ y in Set.Ioc (x - a) x, M * Real.exp (dL₂ * x) * Real.exp (-(θ + dL₂) * (x - y)) := by
          calc _ ≤ ∫ y in Set.Ioc (x - a) x,
                ‖Real.exp (-θ * (x - y)) * kind0ScaledDensity a c θ y - Real.exp (-θ * (x - y)) * Q y‖ :=
                MeasureTheory.norm_integral_le_integral_norm _
            _ ≤ _ := MeasureTheory.setIntegral_mono_on (hint_I1.sub hint_Q1).norm hint_rhs measurableSet_Ioc
                (fun y hy => by rw [Real.norm_eq_abs]; exact hpt y hy)
        have heval : ∫ y in Set.Ioc (x - a) x, M * Real.exp (dL₂ * x) * Real.exp (-(θ + dL₂) * (x - y)) =
            M * Real.exp (dL₂ * x) * ((1 - Real.exp (-(θ + dL₂) * a)) / (θ + dL₂)) := by
          rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le (by linarith : x - a ≤ x)]
          congr 1
          have hne : θ + dL₂ ≠ 0 := by linarith
          have hderiv : ∀ y ∈ Set.uIcc (x - a) x,
              HasDerivAt (fun t : ℝ => Real.exp (-(θ + dL₂) * (x - t)) / (θ + dL₂))
                (Real.exp (-(θ + dL₂) * (x - y))) y := by
            intro y _
            have h1 : HasDerivAt (fun t : ℝ => -(θ + dL₂) * (x - t)) (θ + dL₂) y := by
              have := ((hasDerivAt_const y x).sub (hasDerivAt_id y)).const_mul (-(θ + dL₂))
              simpa [zero_sub, mul_neg, neg_neg, mul_one] using this
            have h2 := ((Real.hasDerivAt_exp _).comp y h1).div_const (θ + dL₂)
            simpa [mul_div_cancel_right₀ _ hne] using h2
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _)]
          have h0 : x - x = 0 := sub_self x
          have ha' : x - (x - a) = a := by ring
          rw [h0, ha', mul_zero, Real.exp_zero]
          ring
        linarith
      have hI2_bd : |(∫ y in Set.Ioc (x - c) (x - a), kind0ScaledDensity a c θ y) -
            (∫ y in Set.Ioc (x - c) (x - a), Q y)| ≤
          M * Real.exp (dL₂ * x) * ((Real.exp (-dL₂ * a) - Real.exp (-dL₂ * c)) / dL₂) := by
        rw [← MeasureTheory.integral_sub hint_I2 hint_Q2]
        have hint_rhs : IntegrableOn (fun y => M * Real.exp (dL₂ * y)) (Set.Ioc (x - c) (x - a)) :=
          ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn).integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self
        have habs_int : |∫ y in Set.Ioc (x - c) (x - a), (kind0ScaledDensity a c θ y - Q y)| ≤
            ∫ y in Set.Ioc (x - c) (x - a), M * Real.exp (dL₂ * y) := by
          calc _ ≤ ∫ y in Set.Ioc (x - c) (x - a), ‖kind0ScaledDensity a c θ y - Q y‖ :=
                MeasureTheory.norm_integral_le_integral_norm _
            _ ≤ _ := MeasureTheory.setIntegral_mono_on (hint_I2.sub hint_Q2).norm hint_rhs measurableSet_Ioc
                (fun y hy => by rw [Real.norm_eq_abs]; exact hdiff_le_M y (by linarith [hy.2, hx.2]))
        have heval : ∫ y in Set.Ioc (x - c) (x - a), M * Real.exp (dL₂ * y) =
            M * Real.exp (dL₂ * x) * ((Real.exp (-dL₂ * a) - Real.exp (-dL₂ * c)) / dL₂) := by
          rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le (by linarith : x - c ≤ x - a)]
          have hderiv : ∀ y ∈ Set.uIcc (x - c) (x - a),
              HasDerivAt (fun t : ℝ => Real.exp (dL₂ * t) / dL₂) (Real.exp (dL₂ * y)) y := by
            intro y _
            have h1 : HasDerivAt (fun t : ℝ => dL₂ * t) dL₂ y := by
              simpa using (hasDerivAt_id y).const_mul dL₂
            have h2 := ((Real.hasDerivAt_exp _).comp y h1).div_const dL₂
            simpa [mul_div_cancel_right₀ _ hdL₂_pos.ne'] using h2
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
          have he1 : Real.exp (dL₂ * (x - a)) = Real.exp (dL₂ * x) * Real.exp (-dL₂ * a) := by
            rw [← Real.exp_add]; congr 1; ring
          have he2 : Real.exp (dL₂ * (x - c)) = Real.exp (dL₂ * x) * Real.exp (-dL₂ * c) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [he1, he2]; ring
        linarith
      have hop_bd : Real.exp (-dL₂ * x) *
          |scaledVolterraOp a c θ (kind0ScaledDensity a c θ) x - scaledVolterraOp a c θ Q x| ≤ q₂ * M := by
        unfold scaledVolterraOp
        rw [← sub_div, abs_div, abs_of_pos hx_pos]
        have hsub : ((∫ y in Set.Ioc (x - a) x, Real.exp (-θ * (x - y)) * kind0ScaledDensity a c θ y) +
            (∫ y in Set.Ioc (x - c) (x - a), kind0ScaledDensity a c θ y)) -
            ((∫ y in Set.Ioc (x - a) x, Real.exp (-θ * (x - y)) * Q y) +
            (∫ y in Set.Ioc (x - c) (x - a), Q y)) =
            ((∫ y in Set.Ioc (x - a) x, Real.exp (-θ * (x - y)) * kind0ScaledDensity a c θ y) -
             (∫ y in Set.Ioc (x - a) x, Real.exp (-θ * (x - y)) * Q y)) +
            ((∫ y in Set.Ioc (x - c) (x - a), kind0ScaledDensity a c θ y) -
             (∫ y in Set.Ioc (x - c) (x - a), Q y)) := by ring
        rw [hsub]
        have hnum := (abs_add_le _ _).trans (add_le_add hI1_bd hI2_bd)
        have hnum_eq : M * Real.exp (dL₂ * x) * ((1 - Real.exp (-(θ + dL₂) * a)) / (θ + dL₂)) +
            M * Real.exp (dL₂ * x) * ((Real.exp (-dL₂ * a) - Real.exp (-dL₂ * c)) / dL₂) =
            M * Real.exp (dL₂ * x) * (((1 - Real.exp (-(θ + dL₂) * a)) / (θ + dL₂)) +
              ((Real.exp (-dL₂ * a) - Real.exp (-dL₂ * c)) / dL₂)) := by ring
        rw [hnum_eq] at hnum
        have hdiv : |((∫ y in Set.Ioc (x - a) x, Real.exp (-θ * (x - y)) * kind0ScaledDensity a c θ y) -
            (∫ y in Set.Ioc (x - a) x, Real.exp (-θ * (x - y)) * Q y)) +
            ((∫ y in Set.Ioc (x - c) (x - a), kind0ScaledDensity a c θ y) -
             (∫ y in Set.Ioc (x - c) (x - a), Q y))| / x ≤
            M * Real.exp (dL₂ * x) * (((1 - Real.exp (-(θ + dL₂) * a)) / (θ + dL₂) +
              (Real.exp (-dL₂ * a) - Real.exp (-dL₂ * c)) / dL₂) / X₁) := by
          have hsum_nn : 0 ≤ (1 - Real.exp (-(θ + dL₂) * a)) / (θ + dL₂) +
              (Real.exp (-dL₂ * a) - Real.exp (-dL₂ * c)) / dL₂ := by
            have h1 : 0 ≤ (1 - Real.exp (-(θ + dL₂) * a)) / (θ + dL₂) :=
              div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) (by linarith)
            have h2 : 0 ≤ (Real.exp (-dL₂ * a) - Real.exp (-dL₂ * c)) / dL₂ :=
              div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))) hdL₂_pos.le
            linarith
          calc _ ≤ (M * Real.exp (dL₂ * x) * ((1 - Real.exp (-(θ + dL₂) * a)) / (θ + dL₂) +
                (Real.exp (-dL₂ * a) - Real.exp (-dL₂ * c)) / dL₂)) / x :=
                div_le_div_of_nonneg_right hnum hx_pos.le
            _ = M * Real.exp (dL₂ * x) * (((1 - Real.exp (-(θ + dL₂) * a)) / (θ + dL₂) +
                (Real.exp (-dL₂ * a) - Real.exp (-dL₂ * c)) / dL₂) / x) := by ring
            _ ≤ M * Real.exp (dL₂ * x) * (((1 - Real.exp (-(θ + dL₂) * a)) / (θ + dL₂) +
                (Real.exp (-dL₂ * a) - Real.exp (-dL₂ * c)) / dL₂) / X₁) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hsum_nn hX₁_pos hx1.le)
                  (mul_nonneg hM_nn (Real.exp_nonneg _))
        have hqmul := hdiv.trans (mul_le_mul_of_nonneg_left hq₂_bound (mul_nonneg hM_nn (Real.exp_nonneg _)))
        have hcancel : Real.exp (-dL₂ * x) * (M * Real.exp (dL₂ * x) * q₂) = q₂ * M := by
          rw [show Real.exp (-dL₂ * x) * (M * Real.exp (dL₂ * x) * q₂) =
            q₂ * M * (Real.exp (-dL₂ * x) * Real.exp (dL₂ * x)) by ring, ← Real.exp_add]
          have : -dL₂ * x + dL₂ * x = 0 := by ring
          rw [this, Real.exp_zero, mul_one]
        calc Real.exp (-dL₂ * x) * _ ≤ Real.exp (-dL₂ * x) * (M * Real.exp (dL₂ * x) * q₂) :=
              mul_le_mul_of_nonneg_left hqmul (Real.exp_nonneg _)
          _ = q₂ * M := hcancel
      have hres_x := hres x ⟨hx1, hx.2⟩
      have hcomb : Real.exp (-dL₂ * x) * |kind0ScaledDensity a c θ x - Q x| ≤ q₂ * M + ε₂ := by
        have h1 := mul_le_mul_of_nonneg_left htri (Real.exp_nonneg (-dL₂ * x))
        rw [mul_add] at h1
        linarith
      exact hcomb.trans (le_max_right _ _)
  have hM_le : M ≤ max δ₀ (ε₂ / (1 - q₂)) := by
    have hM_le_max : M ≤ max δ₀ (q₂ * M + ε₂) := by
      refine max_le (le_trans hδ₀ (le_max_left _ _)) ?_
      by_cases hSne : S.Nonempty
      · refine csSup_le hSne ?_
        rintro _ ⟨x, hx, rfl⟩
        exact hstep x hx
      · rw [Set.not_nonempty_iff_eq_empty.mp hSne, Real.sSup_empty]
        exact le_trans hδ₀ (le_max_left _ _)
    rcases le_max_iff.mp hM_le_max with h1 | h2
    · exact h1.trans (le_max_left _ _)
    · have h3 : (1 - q₂) * M ≤ ε₂ := by linarith
      have h4 : M ≤ ε₂ / (1 - q₂) := (le_div_iff₀ h1q₂).mpr (by linarith)
      exact h4.trans (le_max_right _ _)
  intro x hx
  exact (hdiff_le_M x hx).trans (mul_le_mul_of_nonneg_right hM_le (Real.exp_nonneg _))

end TwoStageVolterraContraction

section GeneralTVAbelBound

/-- General total-variation Abel bound for `genPoly D g z` with `‖z‖ ≤ 1` and `z ≠ 1`:
`‖genPoly D g z‖ ≤ (|g 0| + |g (D - 1)| + ∑ j ∈ range (D - 1), |g (j + 1) - g j|) / ‖1 - z‖`. -/
theorem genPoly_norm_le_tv_div {D : ℕ} (hD : 1 ≤ D) (g : ℕ → ℝ) {z : ℂ}
    (hz_le : ‖z‖ ≤ 1) (hz_ne : z ≠ 1) :
    ‖genPoly D g z‖ ≤
      (|g 0| + |g (D - 1)| + ∑ j ∈ Finset.range (D - 1), |g (j + 1) - g j|) / ‖(1 : ℂ) - z‖ := by
  have h1z_pos : 0 < ‖(1 : ℂ) - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne.symm)
  rw [le_div_iff₀ h1z_pos, mul_comm, ← norm_mul]
  have hD_eq : D = (D - 1) + 1 := by omega
  unfold genPoly
  rw [hD_eq, abel_sum_identity (D - 1) g z]
  have htri : ‖(g 0 : ℂ) - (g (D - 1) : ℂ) * z ^ ((D - 1) + 1) +
        ∑ j ∈ Finset.range (D - 1), ((g (j + 1) : ℂ) - (g j : ℂ)) * z ^ (j + 1)‖ ≤
      ‖(g 0 : ℂ)‖ + ‖(g (D - 1) : ℂ) * z ^ ((D - 1) + 1)‖ +
        ∑ j ∈ Finset.range (D - 1), ‖((g (j + 1) : ℂ) - (g j : ℂ)) * z ^ (j + 1)‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sum_le _ _))
  refine htri.trans ?_
  have h0 : ‖(g 0 : ℂ)‖ = |g 0| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hN : ‖(g (D - 1) : ℂ) * z ^ ((D - 1) + 1)‖ ≤ |g (D - 1)| := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc |g (D - 1)| * ‖z‖ ^ ((D - 1) + 1) ≤ |g (D - 1)| * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz_le) (abs_nonneg _)
      _ = |g (D - 1)| := mul_one _
  have hS : ∑ j ∈ Finset.range (D - 1), ‖((g (j + 1) : ℂ) - (g j : ℂ)) * z ^ (j + 1)‖ ≤
      ∑ j ∈ Finset.range (D - 1), |g (j + 1) - g j| := by
    refine Finset.sum_le_sum (fun j _ => ?_)
    rw [norm_mul, norm_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc |g (j + 1) - g j| * ‖z‖ ^ (j + 1) ≤ |g (j + 1) - g j| * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz_le) (abs_nonneg _)
      _ = |g (j + 1) - g j| := mul_one _
  simp only [Nat.add_sub_cancel]
  linarith

/-- Perturbation bound on total variation: if `|g j - h j| ≤ ε` for all `j < D`, then
`TV_D(g) ≤ TV_D(h) + 2 * D * ε`. -/
lemma tv_perturbation_le {D : ℕ} (hD : 1 ≤ D) (g h : ℕ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hdiff : ∀ j < D, |g j - h j| ≤ ε) :
    |g 0| + |g (D - 1)| + ∑ j ∈ Finset.range (D - 1), |g (j + 1) - g j| ≤
      (|h 0| + |h (D - 1)| + ∑ j ∈ Finset.range (D - 1), |h (j + 1) - h j|) +
        2 * (D : ℝ) * ε := by
  have h0 : |g 0| ≤ |h 0| + ε := by
    have := abs_sub_abs_le_abs_sub (g 0) (h 0)
    linarith [hdiff 0 (by omega)]
  have hN : |g (D - 1)| ≤ |h (D - 1)| + ε := by
    have := abs_sub_abs_le_abs_sub (g (D - 1)) (h (D - 1))
    linarith [hdiff (D - 1) (by omega)]
  have hS : ∑ j ∈ Finset.range (D - 1), |g (j + 1) - g j| ≤
      (∑ j ∈ Finset.range (D - 1), |h (j + 1) - h j|) + 2 * ((D - 1 : ℕ) : ℝ) * ε := by
    have hpt : ∀ j ∈ Finset.range (D - 1),
        |g (j + 1) - g j| ≤ |h (j + 1) - h j| + 2 * ε := by
      intro j hj
      have hjD : j + 1 < D := by rw [Finset.mem_range] at hj; omega
      have hsp : g (j + 1) - g j = (h (j + 1) - h j) + (g (j + 1) - h (j + 1)) - (g j - h j) := by ring
      rw [hsp]
      calc |(h (j + 1) - h j) + (g (j + 1) - h (j + 1)) - (g j - h j)|
          ≤ |(h (j + 1) - h j) + (g (j + 1) - h (j + 1))| + |g j - h j| := abs_sub _ _
        _ ≤ |h (j + 1) - h j| + |g (j + 1) - h (j + 1)| + |g j - h j| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ |h (j + 1) - h j| + ε + ε := by linarith [hdiff (j + 1) hjD, hdiff j (by omega)]
        _ = |h (j + 1) - h j| + 2 * ε := by ring
    calc _ ≤ ∑ j ∈ Finset.range (D - 1), (|h (j + 1) - h j| + 2 * ε) := Finset.sum_le_sum hpt
      _ = (∑ j ∈ Finset.range (D - 1), |h (j + 1) - h j|) + ((D - 1 : ℕ) : ℝ) * (2 * ε) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = _ := by ring
  have hcast : ((D - 1 : ℕ) : ℝ) + 1 = (D : ℝ) := by
    have : (D - 1) + 1 = D := by omega
    exact_mod_cast this
  nlinarith

/-- Computable derivative of a polynomial coefficient list `c_0 + c_1 u + c_2 u^2 + ...`. -/
def polyDerivAux2 (k : ℕ) : List IBox2 → List IBox2
  | [] => []
  | b :: rest => ((IBox2.ofInt (k : ℤ)).mulFast b) :: polyDerivAux2 (k + 1) rest

def polyDeriv2 : List IBox2 → List IBox2
  | [] => []
  | _ :: rest => polyDerivAux2 1 rest

def polyDerivAux (k : ℕ) : List ℝ → List ℝ
  | [] => []
  | c :: rest => ((k : ℝ) * c) :: polyDerivAux (k + 1) rest

def polyDeriv : List ℝ → List ℝ
  | [] => []
  | _ :: rest => polyDerivAux 1 rest

private lemma polyDerivAux_mem : ∀ (k : ℕ) {bs : List IBox2} {cs : List ℝ},
    PolyMem2 bs cs → PolyMem2 (polyDerivAux2 k bs) (polyDerivAux k cs)
  | _, [], [], _ => trivial
  | k, b :: bs, c :: cs, ⟨hb, hrest⟩ => by
      refine ⟨?_, polyDerivAux_mem (k + 1) hrest⟩
      have hk : (IBox2.ofInt (k : ℤ)).mem (k : ℝ) := by simpa using IBox2.mem_ofInt (k : ℤ)
      exact IBox2.mem_mulFast hk hb

lemma mem_polyDeriv2 {bs : List IBox2} {cs : List ℝ} (h : PolyMem2 bs cs) :
    PolyMem2 (polyDeriv2 bs) (polyDeriv cs) := by
  cases bs with
  | nil => cases cs with | nil => trivial | cons _ _ => cases h
  | cons _ restB => cases cs with | nil => cases h | cons _ restC => exact polyDerivAux_mem 1 h.2

private lemma hasDerivAt_pow_mul_evalPoly : ∀ (cs : List ℝ) (k : ℕ) (u : ℝ),
    HasDerivAt (fun t : ℝ => t ^ (k + 1) * evalPoly cs t)
      (u ^ k * evalPoly (polyDerivAux (k + 1) cs) u) u
  | [], k, u => by
      simp [evalPoly, polyDerivAux]
      exact hasDerivAt_const u (0 : ℝ)
  | c :: rest, k, u => by
      have hrew : (fun t : ℝ => t ^ (k + 1) * evalPoly (c :: rest) t) =
          (fun t : ℝ => c * t ^ (k + 1) + t ^ (k + 2) * evalPoly rest t) := by
        funext t; simp only [evalPoly]; ring
      rw [hrew]
      have h1 : HasDerivAt (fun t : ℝ => c * t ^ (k + 1)) (c * (((k + 1 : ℕ) : ℝ) * u ^ k)) u := by
        simpa [mul_one] using ((hasDerivAt_id u).pow (k + 1)).const_mul c
      have h2 := hasDerivAt_pow_mul_evalPoly rest (k + 1) u
      have hsum := h1.add h2
      have heq : c * (((k + 1 : ℕ) : ℝ) * u ^ k) + u ^ (k + 1) * evalPoly (polyDerivAux (k + 2) rest) u =
          u ^ k * evalPoly (polyDerivAux (k + 1) (c :: rest)) u := by
        simp only [polyDerivAux, evalPoly]; ring
      rwa [heq] at hsum

lemma hasDerivAt_evalPoly (cs : List ℝ) (u : ℝ) :
    HasDerivAt (fun t : ℝ => evalPoly cs t) (evalPoly (polyDeriv cs) u) u := by
  cases cs with
  | nil => simpa [evalPoly, polyDeriv] using hasDerivAt_const u (0 : ℝ)
  | cons c rest =>
      have hrew : (fun t : ℝ => evalPoly (c :: rest) t) =
          (fun t : ℝ => c + t ^ 1 * evalPoly rest t) := by
        funext t; simp [evalPoly]
      rw [hrew]
      have h1 := (hasDerivAt_pow_mul_evalPoly rest 0 u).const_add c
      simpa [polyDeriv] using h1

/-- Lipschitz bound on `evalPoly cs` over `[-1, 1]` via `polyL1Norm2 (polyDeriv2 csB)`. -/
lemma abs_evalPoly_sub_le {csB : List IBox2} {cs : List ℝ} (h : PolyMem2 csB cs)
    {u₁ u₂ : ℝ} (hu₁ : |u₁| ≤ 1) (hu₂ : |u₂| ≤ 1) :
    |evalPoly cs u₂ - evalPoly cs u₁| ≤
      ((polyL1Norm2 (polyDeriv2 csB) : ℝ) / (iScale2 : ℝ)) * |u₂ - u₁| := by
  set L : ℝ := (polyL1Norm2 (polyDeriv2 csB) : ℝ) / (iScale2 : ℝ)
  have hbd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖evalPoly (polyDeriv cs) x‖ ≤ L := by
    intro x hx
    rw [Real.norm_eq_abs]
    exact abs_evalPoly_le_polyL1Norm2 (mem_polyDeriv2 h) (abs_le.mpr hx)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => evalPoly cs t) (f' := fun t => evalPoly (polyDeriv cs) t)
    (s := Set.Icc (-1 : ℝ) 1) (C := L)
    (fun x _ => (hasDerivAt_evalPoly cs x).hasDerivWithinAt)
    hbd (convex_Icc (-1 : ℝ) 1) (abs_le.mp hu₁) (abs_le.mp hu₂)
  simpa [Real.norm_eq_abs] using hmv

end GeneralTVAbelBound

section CellAveragingPoly

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hsum_eq : (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, f j := by
      ext x; simp [Finset.sum_apply]
    have hsum_int : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b := by
      rw [hsum_eq]
      exact IntervalIntegrable.sum s (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum_int]
    rw [ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

/-- Exact `IBox2` enclosure of `∫ τ in 0..1, exp(α * τ) * τ^k` for `0 ≤ α ≤ 1/10`,
using the 5-term Taylor series `∑_{m=0}^4 (α^m / m!) / (k + m + 1)` plus remainder
`2 * α^5 / (120 * (k + 6))` (valid since `exp(α) ≤ 2` for `α ≤ 1/10`). -/
def expMoment01Box2 (αB : IBox2) (k : ℕ) : IBox2 :=
  let s := (List.range 5).foldl (fun acc m =>
    let term := ((αB.pow m).mulFast (IBox2.ofRat 1 (Nat.factorial m : ℤ))).mulFast
      (IBox2.ofRat 1 (k + m + 1 : ℤ))
    acc.add term) (IBox2.ofInt 0)
  let remB := ((IBox2.ofInt 2).mulFast (αB.pow 5)).mulFast (IBox2.ofRat 1 (120 * (k + 6 : ℤ)))
  let errInt : ℤ := max (Int.natAbs remB.lo : ℤ) (Int.natAbs remB.hi : ℤ) + 1
  ⟨s.lo - errInt, s.hi + errInt⟩

lemma mem_expMoment01Box2 {α : ℝ} {αB : IBox2} (hα : αB.mem α)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 10) (k : ℕ) :
    (expMoment01Box2 αB k).mem (∫ τ in (0 : ℝ)..1, Real.exp (α * τ) * τ ^ k) := by
  unfold expMoment01Box2
  dsimp only
  -- Bound `|∫_0^1 exp(α*τ)*τ^k - ∑_{m=0}^4 (α^m/m!)/(k+m+1)|`
  have hpoly_int : ∫ τ in (0 : ℝ)..1, evalPoly (expTaylorPoly α 4) τ * τ ^ k =
      ∑ m ∈ Finset.range 5, (α ^ m / (Nat.factorial m : ℝ)) / ((k + m + 1 : ℕ) : ℝ) := by
    have hev : ∀ τ : ℝ, evalPoly (expTaylorPoly α 4) τ * τ ^ k =
        ∑ m ∈ Finset.range 5, (α ^ m / (Nat.factorial m : ℝ)) * τ ^ (k + m) := by
      intro τ
      simp only [expTaylorPoly, evalPoly, List.range_succ, List.range_zero, List.map_append,
        List.map_cons, List.map_nil, List.nil_append, List.cons_append, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add]
      ring
    simp_rw [hev]
    rw [intervalIntegral_finset_sum]
    · refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp only [one_pow, zero_pow (Nat.succ_ne_zero (k + m)), sub_zero]
      push_cast; ring
    · intro m _
      exact (continuous_const.mul (continuous_pow (k + m))).intervalIntegrable 0 1
  have hdiff : |(∫ τ in (0 : ℝ)..1, Real.exp (α * τ) * τ ^ k) -
        ∑ m ∈ Finset.range 5, (α ^ m / (Nat.factorial m : ℝ)) / ((k + m + 1 : ℕ) : ℝ)| ≤
      2 * α ^ 5 / (120 * ((k + 6 : ℕ) : ℝ)) := by
    have h1_int : IntervalIntegrable (fun τ : ℝ => Real.exp (α * τ) * τ ^ k) volume 0 1 :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_pow k)).intervalIntegrable 0 1
    have h2_int : IntervalIntegrable (fun τ : ℝ => evalPoly (expTaylorPoly α 4) τ * τ ^ k) volume 0 1 := by
      have hcont : Continuous (fun τ : ℝ => evalPoly (expTaylorPoly α 4) τ * τ ^ k) := by
        simp only [expTaylorPoly, evalPoly, List.range_succ, List.range_zero, List.map_append,
          List.map_cons, List.map_nil, List.nil_append, List.cons_append]
        fun_prop
      exact hcont.intervalIntegrable 0 1
    rw [← hpoly_int, ← intervalIntegral.integral_sub h1_int h2_int]
    have hpt : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        |Real.exp (α * τ) * τ ^ k - evalPoly (expTaylorPoly α 4) τ * τ ^ k| ≤
          (2 * α ^ 5 / 120) * τ ^ (k + 5) := by
      intro τ hτ
      rw [← sub_mul, abs_mul, abs_of_nonneg (pow_nonneg hτ.1 k)]
      have hατ : |α * τ| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hα0, abs_of_nonneg hτ.1]
        nlinarith [hτ.2]
      have hbd := Real.exp_bound hατ (n := 5) (by norm_num)
      have hev4 : evalPoly (expTaylorPoly α 4) τ =
          ∑ m ∈ Finset.range 5, (α * τ) ^ m / (Nat.factorial m : ℝ) := by
        simp only [expTaylorPoly, evalPoly, List.range_succ, List.range_zero, List.map_append,
          List.map_cons, List.map_nil, List.nil_append, List.cons_append, Finset.sum_range_succ,
          Finset.range_zero, Finset.sum_empty, zero_add]
        ring
      rw [← hev4] at hbd
      have hsimp : |α * τ| ^ 5 * (((5 : ℕ).succ : ℝ) / ((Nat.factorial 5 : ℝ) * (5 : ℕ))) ≤
          (2 * α ^ 5 / 120) * τ ^ 5 := by
        rw [abs_mul, abs_of_nonneg hα0, abs_of_nonneg hτ.1, mul_pow]
        norm_num [Nat.factorial]
        nlinarith [pow_nonneg hα0 5, pow_nonneg hτ.1 5]
      calc |Real.exp (α * τ) - evalPoly (expTaylorPoly α 4) τ| * τ ^ k
          ≤ ((2 * α ^ 5 / 120) * τ ^ 5) * τ ^ k :=
            mul_le_mul_of_nonneg_right (hbd.trans hsimp) (pow_nonneg hτ.1 k)
        _ = (2 * α ^ 5 / 120) * τ ^ (k + 5) := by rw [pow_add]; ring
    have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun τ : ℝ => Real.exp (α * τ) * τ ^ k - evalPoly (expTaylorPoly α 4) τ * τ ^ k) (a := (0 : ℝ)) (b := 1) zero_le_one
    have hmono : (∫ τ in (0 : ℝ)..1, |Real.exp (α * τ) * τ ^ k - evalPoly (expTaylorPoly α 4) τ * τ ^ k|) ≤
        ∫ τ in (0 : ℝ)..1, (2 * α ^ 5 / 120) * τ ^ (k + 5) :=
      intervalIntegral.integral_mono_on zero_le_one
        (h1_int.sub h2_int).abs
        ((continuous_const.mul (continuous_pow (k + 5))).intervalIntegrable 0 1)
        (fun τ hτ => hpt τ hτ)
    have hrhs : ∫ τ in (0 : ℝ)..1, (2 * α ^ 5 / 120) * τ ^ (k + 5) =
        2 * α ^ 5 / (120 * ((k + 6 : ℕ) : ℝ)) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp only [one_pow, zero_pow (Nat.succ_ne_zero (k + 5)), sub_zero]
      push_cast; field_simp; ring
    linarith
  have hs_mem : ((List.range 5).foldl (fun acc m =>
      let term := ((αB.pow m).mulFast (IBox2.ofRat 1 (Nat.factorial m : ℤ))).mulFast
        (IBox2.ofRat 1 (k + m + 1 : ℤ))
      acc.add term) (IBox2.ofInt 0)).mem
      (∑ m ∈ Finset.range 5, (α ^ m / (Nat.factorial m : ℝ)) / ((k + m + 1 : ℕ) : ℝ)) := by
    have hstep : ∀ n : ℕ, ((List.range n).foldl (fun acc m =>
        let term := ((αB.pow m).mulFast (IBox2.ofRat 1 (Nat.factorial m : ℤ))).mulFast
          (IBox2.ofRat 1 (k + m + 1 : ℤ))
        acc.add term) (IBox2.ofInt 0)).mem
        (∑ m ∈ Finset.range n, (α ^ m / (Nat.factorial m : ℝ)) / ((k + m + 1 : ℕ) : ℝ)) := by
      intro n; induction n with
      | zero => simpa using IBox2.mem_ofInt 0
      | succ n ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
          refine IBox2.mem_add ih ?_
          have h1 := IBox2.mem_mulFast (IBox2.mem_pow hα n)
            (IBox2.mem_ofRat 1 (by exact_mod_cast Nat.factorial_pos n : (0 : ℤ) < (Nat.factorial n : ℤ)))
          have h2 := IBox2.mem_mulFast h1 (IBox2.mem_ofRat 1 (by omega : (0 : ℤ) < (k + n + 1 : ℤ)))
          have heq : α ^ n * ((1 : ℤ) : ℝ) / ((Nat.factorial n : ℤ) : ℝ) *
              (((1 : ℤ) : ℝ) / ((k + n + 1 : ℤ) : ℝ)) =
              (α ^ n / (Nat.factorial n : ℝ)) / ((k + n + 1 : ℕ) : ℝ) := by
            push_cast; ring
          have heq' : α ^ n * (((1 : ℤ) : ℝ) / ((Nat.factorial n : ℤ) : ℝ)) *
              (((1 : ℤ) : ℝ) / ((k + n + 1 : ℤ) : ℝ)) =
              (α ^ n / (Nat.factorial n : ℝ)) / ((k + n + 1 : ℕ) : ℝ) := by
            push_cast; ring
          rwa [heq'] at h2
    exact hstep 5
  have hrem_mem : (((IBox2.ofInt 2).mulFast (αB.pow 5)).mulFast (IBox2.ofRat 1 (120 * (k + 6 : ℤ)))).mem
      (2 * α ^ 5 / (120 * ((k + 6 : ℕ) : ℝ))) := by
    have h1 := IBox2.mem_mulFast (IBox2.mem_ofInt 2) (IBox2.mem_pow hα 5)
    have h2 := IBox2.mem_mulFast h1 (IBox2.mem_ofRat 1 (by omega : (0 : ℤ) < 120 * (k + 6 : ℤ)))
    have heq : ((2 : ℤ) : ℝ) * α ^ 5 * (((1 : ℤ) : ℝ) / ((120 * (k + 6 : ℤ) : ℤ) : ℝ)) =
        2 * α ^ 5 / (120 * ((k + 6 : ℕ) : ℝ)) := by push_cast; ring
    rwa [heq] at h2
  set remB := ((IBox2.ofInt 2).mulFast (αB.pow 5)).mulFast (IBox2.ofRat 1 (120 * (k + 6 : ℤ)))
  have hrem_le : 2 * α ^ 5 / (120 * ((k + 6 : ℕ) : ℝ)) ≤
      ((max (Int.natAbs remB.lo : ℤ) (Int.natAbs remB.hi : ℤ) + 1 : ℤ) : ℝ) / (iScale2 : ℝ) := by
    have h1 : (remB.hi : ℝ) ≤ ((max (Int.natAbs remB.lo : ℤ) (Int.natAbs remB.hi : ℤ) + 1 : ℤ) : ℝ) := by
      have : remB.hi ≤ (Int.natAbs remB.hi : ℤ) := Int.le_natAbs
      have : (Int.natAbs remB.hi : ℤ) ≤ max (Int.natAbs remB.lo : ℤ) (Int.natAbs remB.hi : ℤ) := le_max_right _ _
      exact_mod_cast (by omega : remB.hi ≤ max (Int.natAbs remB.lo : ℤ) (Int.natAbs remB.hi : ℤ) + 1)
    exact hrem_mem.2.trans (div_le_div_of_nonneg_right h1 iScale2_pos.le)
  have hdiff_le := hdiff.trans hrem_le
  rw [abs_le] at hdiff_le
  push_cast at hdiff_le hs_mem
  constructor
  · push_cast; rw [sub_div]; linarith [hs_mem.1, hdiff_le.1]
  · push_cast; rw [add_div]; linarith [hs_mem.2, hdiff_le.2]

/-- Convert a polynomial `csB` on `u = (x - jc * h) / (W * h)` into the exact `IBox2` polynomial
for `(1 / h) * ∫_{n*h}^{(n+1)*h} exp(θ * (x - n * h)) * evalPoly cs ((x - jc * h) / (W * h)) dx`
as a polynomial in `s = (n - jc) / W`. -/
def cellAvgPoly2 (αhB : IBox2) (W : ℕ) (csB : List IBox2) : List IBox2 :=
  let D := csB.length
  let invW := IBox2.ofRat 1 (W : ℤ)
  (List.range D).map fun j =>
    (List.range (D - j)).foldl (fun acc r =>
      let d := j + r
      let cB := csB.getD d (IBox2.ofInt 0)
      let fac := ((IBox2.ofInt (Nat.choose d j : ℤ)).mulFast (invW.pow r)).mulFast (expMoment01Box2 αhB r)
      acc.add (cB.mulFast fac)) (IBox2.ofInt 0)

lemma cellAvgPoly2_length (αhB : IBox2) (W : ℕ) (csB : List IBox2) :
    (cellAvgPoly2 αhB W csB).length = csB.length := by
  simp [cellAvgPoly2]

/-- Exact real value of the `j`-th coefficient of `cellAvgPoly2`. -/
noncomputable def cellAvgCoeff (α : ℝ) (W : ℕ) (cs : List ℝ) (j : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (cs.length - j),
    cs.getD (j + r) 0 * ((Nat.choose (j + r) j : ℝ) * ((1 : ℝ) / (W : ℝ)) ^ r *
      ∫ τ in (0 : ℝ)..1, Real.exp (α * τ) * τ ^ r)

lemma mem_cellAvgPoly2 {α : ℝ} {αhB : IBox2} (hα : αhB.mem α)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 10) {W : ℕ} (hW : 0 < W)
    {csB : List IBox2} {cs : List ℝ} (hcs : PolyMem2 csB cs) :
    ∀ j (hj : j < csB.length),
      ((cellAvgPoly2 αhB W csB)[j]'(by rw [cellAvgPoly2_length]; exact hj)).mem
        (cellAvgCoeff α W cs j) := by
  have hgetD : ∀ d, (csB.getD d (IBox2.ofInt 0)).mem (cs.getD d 0) := by
    intro d
    induction csB generalizing cs d with
    | nil => cases cs with | nil => simpa using IBox2.mem_ofInt 0 | cons _ _ => cases hcs
    | cons b bs ih =>
        cases cs with
        | nil => cases hcs
        | cons c cr =>
            cases d with
            | zero => simpa using hcs.1
            | succ d' => simpa using ih hcs.2 d'
  have hlen : csB.length = cs.length := by
    clear hgetD
    induction csB generalizing cs with
    | nil => cases cs with | nil => rfl | cons _ _ => cases hcs
    | cons _ _ ih => cases cs with | nil => cases hcs | cons _ _ => simp [ih hcs.2]
  intro j hj
  unfold cellAvgPoly2 cellAvgCoeff
  rw [List.getElem_map, List.getElem_range, ← hlen]
  have hfold : ∀ n : ℕ, ((List.range n).foldl (fun acc r =>
      let d := j + r
      let cB := csB.getD d (IBox2.ofInt 0)
      let fac := ((IBox2.ofInt (Nat.choose d j : ℤ)).mulFast ((IBox2.ofRat 1 (W : ℤ)).pow r)).mulFast
        (expMoment01Box2 αhB r)
      acc.add (cB.mulFast fac)) (IBox2.ofInt 0)).mem
      (∑ r ∈ Finset.range n,
        cs.getD (j + r) 0 * ((Nat.choose (j + r) j : ℝ) * ((1 : ℝ) / (W : ℝ)) ^ r *
          ∫ τ in (0 : ℝ)..1, Real.exp (α * τ) * τ ^ r)) := by
    intro n; induction n with
    | zero => simpa using IBox2.mem_ofInt 0
    | succ n ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
        refine IBox2.mem_add ih ?_
        have hch : (IBox2.ofInt (Nat.choose (j + n) j : ℤ)).mem (Nat.choose (j + n) j : ℝ) := by
          simpa using IBox2.mem_ofInt (Nat.choose (j + n) j : ℤ)
        have hW' : (IBox2.ofRat 1 (W : ℤ)).mem ((1 : ℝ) / (W : ℝ)) := by
          simpa using IBox2.mem_ofRat 1 (by omega : (0 : ℤ) < (W : ℤ))
        have hfac := IBox2.mem_mulFast (IBox2.mem_mulFast hch (IBox2.mem_pow hW' n))
          (mem_expMoment01Box2 hα hα0 hα1 n)
        exact IBox2.mem_mulFast (hgetD (j + n)) hfac
  exact hfold (csB.length - j)

/-- Exact identity relating `(1 / h) * ∫_{n*h}^{(n+1)*h} exp(θ * (x - n*h)) * evalPoly cs ((x - jc*h)/(W*h)) dx`
to `∑ j < cs.length, cellAvgCoeff (θ * h) W cs j * ((n - jc) / W)^j`. -/
lemma cell_avg_evalPoly_eq {θ : ℝ} {jc W : ℕ} (hW : 0 < W) (cs : List ℝ) (n : ℕ) :
    (1 / (trialMesh : ℝ)) *
      (∫ x in Set.Ioc ((n : ℝ) * (trialMesh : ℝ)) (((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ)),
        Real.exp (θ * (x - (n : ℝ) * (trialMesh : ℝ))) *
          evalPoly cs ((x - (jc : ℝ) * (trialMesh : ℝ)) / ((W : ℝ) * (trialMesh : ℝ)))) =
      ∑ j ∈ Finset.range cs.length,
        cellAvgCoeff (θ * (trialMesh : ℝ)) W cs j * (((n : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ j := by
  set h : ℝ := (trialMesh : ℝ)
  have hh : 0 < h := trialMesh_pos
  set s : ℝ := ((n : ℝ) - (jc : ℝ)) / (W : ℝ)
  have hchg : (1 / h) *
      (∫ x in Set.Ioc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h),
        Real.exp (θ * (x - (n : ℝ) * h)) *
          evalPoly cs ((x - (jc : ℝ) * h) / ((W : ℝ) * h))) =
      ∫ τ in (0 : ℝ)..1, Real.exp ((θ * h) * τ) * evalPoly cs (s + τ / (W : ℝ)) := by
    rw [← intervalIntegral.integral_of_le (by push_cast; nlinarith : (n : ℝ) * h ≤ ((n + 1 : ℕ) : ℝ) * h)]
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun x => Real.exp (θ * (x - (n : ℝ) * h)) * evalPoly cs ((x - (jc : ℝ) * h) / ((W : ℝ) * h)))
      (a := (0 : ℝ)) (b := 1) (c := h) (d := (n : ℝ) * h) hh.ne'
    have h0 : h * 0 + (n : ℝ) * h = (n : ℝ) * h := by ring
    have h1 : h * 1 + (n : ℝ) * h = ((n + 1 : ℕ) : ℝ) * h := by push_cast; ring
    rw [h0, h1] at hcomp
    have hsub : ∀ τ : ℝ,
        Real.exp (θ * (h * τ + (n : ℝ) * h - (n : ℝ) * h)) *
          evalPoly cs ((h * τ + (n : ℝ) * h - (jc : ℝ) * h) / ((W : ℝ) * h)) =
        Real.exp ((θ * h) * τ) * evalPoly cs (s + τ / (W : ℝ)) := by
      intro τ
      congr 1
      · congr 1; ring
      · congr 1; dsimp only [s]
        have hWne : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
        field_simp [hh.ne', hWne]; ring
    simp_rw [hsub] at hcomp
    rw [smul_eq_mul, ← one_div] at hcomp
    exact hcomp.symm
  rw [hchg]
  -- Expand `evalPoly cs (s + τ / W)` via `evalPoly_eq_sum` and `add_pow`
  have hexp : ∀ τ : ℝ, Real.exp ((θ * h) * τ) * evalPoly cs (s + τ / (W : ℝ)) =
      ∑ d ∈ Finset.range cs.length,
        ∑ j ∈ Finset.range (d + 1),
          cs.getD d 0 * (Nat.choose d j : ℝ) * ((1 : ℝ) / (W : ℝ)) ^ (d - j) * s ^ j *
            (Real.exp ((θ * h) * τ) * τ ^ (d - j)) := by
    intro τ
    rw [evalPoly_eq_sum, Finset.sum_fin_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hdlt : d < cs.length := Finset.mem_range.mp hd
    simp only [hdlt, ↓reduceDIte]
    rw [← List.getD_eq_getElem _ 0 hdlt, add_pow, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [div_eq_mul_one_div, mul_pow]
    ring
  simp_rw [hexp]
  rw [intervalIntegral_finset_sum]
  · have hinner : ∀ d, ∫ τ in (0 : ℝ)..1,
        ∑ j ∈ Finset.range (d + 1),
          cs.getD d 0 * (Nat.choose d j : ℝ) * ((1 : ℝ) / (W : ℝ)) ^ (d - j) * s ^ j *
            (Real.exp ((θ * h) * τ) * τ ^ (d - j)) =
        ∑ j ∈ Finset.range (d + 1),
          ∫ τ in (0 : ℝ)..1,
            cs.getD d 0 * (Nat.choose d j : ℝ) * ((1 : ℝ) / (W : ℝ)) ^ (d - j) * s ^ j *
              (Real.exp ((θ * h) * τ) * τ ^ (d - j)) := fun d =>
      intervalIntegral_finset_sum _ _ 0 1 (fun j _ =>
        (continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (continuous_pow (d - j)))).intervalIntegrable 0 1)
    simp_rw [hinner]
    simp_rw [intervalIntegral.integral_const_mul]
    -- Reindex `(d, j)` with `j ≤ d < cs.length` to `(j, r = d - j)` with `j < cs.length`, `r < cs.length - j`
    trans (∑ p ∈ (Finset.range cs.length).sigma (fun d => Finset.range (d + 1)),
        cs.getD p.1 0 * (Nat.choose p.1 p.2 : ℝ) * ((1 : ℝ) / (W : ℝ)) ^ (p.1 - p.2) * s ^ p.2 *
          ∫ τ in (0 : ℝ)..1, Real.exp ((θ * h) * τ) * τ ^ (p.1 - p.2))
    · rw [Finset.sum_sigma]
    trans (∑ q ∈ (Finset.range cs.length).sigma (fun j => Finset.range (cs.length - j)),
        cs.getD (q.1 + q.2) 0 * ((Nat.choose (q.1 + q.2) q.1 : ℝ) * ((1 : ℝ) / (W : ℝ)) ^ q.2 *
          ∫ τ in (0 : ℝ)..1, Real.exp ((θ * h) * τ) * τ ^ q.2) * s ^ q.1)
    · refine Finset.sum_nbij (fun p => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp1 hp2
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rcases p1 with ⟨d1, j1⟩; rcases p2 with ⟨d2, j2⟩
        dsimp only at heq hp1 hp2
        ext
        · dsimp only; omega
        · simp only [heq_eq_eq]; exact heq.1
      · intro q hq
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hq
        refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
        · ext
          · rfl
          · simp only [heq_eq_eq]; omega
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        have hadd : p.2 + (p.1 - p.2) = p.1 := by omega
        rw [hadd]; ring
    · rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      unfold cellAvgCoeff
      rw [Finset.sum_mul]
  · intro d _
    have hsum_eq : (fun τ => ∑ j ∈ Finset.range (d + 1),
        cs.getD d 0 * (Nat.choose d j : ℝ) * ((1 : ℝ) / (W : ℝ)) ^ (d - j) * s ^ j *
          (Real.exp ((θ * h) * τ) * τ ^ (d - j))) =
      ∑ j ∈ Finset.range (d + 1), (fun τ =>
        cs.getD d 0 * (Nat.choose d j : ℝ) * ((1 : ℝ) / (W : ℝ)) ^ (d - j) * s ^ j *
          (Real.exp ((θ * h) * τ) * τ ^ (d - j))) := by
      ext τ; simp [Finset.sum_apply]
    rw [hsum_eq]
    exact IntervalIntegrable.sum (Finset.range (d + 1)) (fun j _ =>
      (continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_pow (d - j)))).intervalIntegrable 0 1)

end CellAveragingPoly

end PrimeGap186
