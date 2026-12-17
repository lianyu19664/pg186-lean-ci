import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2DensityCheckers

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set PrimeGap186PhysicalIntegralBounds

namespace PrimeGap186

section DensityEnclosuresJ5J6

/-- FTC enclosure for `dickmanRho` on `[a, b]` (`1 ≤ a < b`) directly from `dickmanRho_sub_eq_integral`. -/
theorem dickmanRho_ftc_piece_enclosure {a b δ₀ ε : ℝ} (ha : 1 ≤ a) (hab : a < b) (hε : 0 ≤ ε)
    (Q : List ℝ)
    (hinit : |dickmanRho a - evalPoly Q (-1)| ≤ δ₀)
    (hres : ∀ x ∈ Set.Icc a b,
      |-(dickmanRho (x - 1) / x) -
        (2 / (b - a)) * evalPoly (polyDeriv Q) ((2 * x - (a + b)) / (b - a))| ≤ ε) :
    ∀ x ∈ Set.Icc a b,
      |dickmanRho x - evalPoly Q ((2 * x - (a + b)) / (b - a))| ≤ δ₀ + (x - a) * ε := by
  intro x hx
  have hQ_a : (2 * a - (a + b)) / (b - a) = -1 := by
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp [hba]; ring
  have hderivQ : ∀ t ∈ Set.uIcc a x,
      HasDerivAt (fun y => evalPoly Q ((2 * y - (a + b)) / (b - a)))
        ((2 / (b - a)) * evalPoly (polyDeriv Q) ((2 * t - (a + b)) / (b - a))) t := by
    intro t _
    have hlin : HasDerivAt (fun y => (2 * y - (a + b)) / (b - a)) (2 / (b - a)) t := by
      have h1 : HasDerivAt (fun y => 2 * y - (a + b)) 2 t := by
        simpa using ((hasDerivAt_id t).const_mul 2).sub_const (a + b)
      exact h1.div_const (b - a)
    have hcomp : HasDerivAt (fun y => evalPoly Q ((2 * y - (a + b)) / (b - a)))
        (evalPoly (polyDeriv Q) ((2 * t - (a + b)) / (b - a)) * (2 / (b - a))) t :=
      HasDerivAt.comp t (hasDerivAt_evalPoly Q ((2 * t - (a + b)) / (b - a))) hlin
    convert hcomp using 1
    ring
  have hQ_int : IntervalIntegrable
      (fun t => (2 / (b - a)) * evalPoly (polyDeriv Q) ((2 * t - (a + b)) / (b - a))) volume a x := by
    have hcont : Continuous (fun t => (2 / (b - a)) * evalPoly (polyDeriv Q) ((2 * t - (a + b)) / (b - a))) :=
      continuous_const.mul ((continuous_iff_continuousAt.mpr fun u => (hasDerivAt_evalPoly _ u).continuousAt).comp
        (((continuous_const.mul continuous_id).sub continuous_const).div_const _))
    exact hcont.intervalIntegrable a x
  have hQ_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderivQ hQ_int
  have hrho_ftc := dickmanRho_sub_eq_integral ha hx.1
  have hrho_int : IntervalIntegrable (fun t => -(dickmanRho (t - 1) / t)) volume a x :=
    (intervalIntegrable_dickmanRho_sub_one_div ha hx.1).neg
  have hdiff : dickmanRho x - evalPoly Q ((2 * x - (a + b)) / (b - a)) =
      (dickmanRho a - evalPoly Q (-1)) +
      ∫ t in a..x, (-(dickmanRho (t - 1) / t) -
        (2 / (b - a)) * evalPoly (polyDeriv Q) ((2 * t - (a + b)) / (b - a))) := by
    rw [intervalIntegral.integral_sub hrho_int hQ_int, intervalIntegral.integral_neg, hQ_ftc, hQ_a]
    linarith
  rw [hdiff]
  have hnorm : |∫ t in a..x, (-(dickmanRho (t - 1) / t) -
        (2 / (b - a)) * evalPoly (polyDeriv Q) ((2 * t - (a + b)) / (b - a)))| ≤
      ε * |x - a| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := x) (C := ε)
        (f := fun t => -(dickmanRho (t - 1) / t) -
          (2 / (b - a)) * evalPoly (polyDeriv Q) ((2 * t - (a + b)) / (b - a)))
        (fun t ht => by
          rw [Set.uIoc_of_le hx.1] at ht
          simpa [Real.norm_eq_abs] using hres t ⟨ht.1.le, ht.2.trans hx.2⟩)
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at hnorm
  calc |(dickmanRho a - evalPoly Q (-1)) +
          ∫ t in a..x, (-(dickmanRho (t - 1) / t) -
            (2 / (b - a)) * evalPoly (polyDeriv Q) ((2 * t - (a + b)) / (b - a)))|
      ≤ |dickmanRho a - evalPoly Q (-1)| +
          |∫ t in a..x, (-(dickmanRho (t - 1) / t) -
            (2 / (b - a)) * evalPoly (polyDeriv Q) ((2 * t - (a + b)) / (b - a)))| := abs_add_le _ _
    _ ≤ δ₀ + ε * (x - a) := add_le_add hinit hnorm
    _ = δ₀ + (x - a) * ε := by ring

/-- Measurability, upper bound, and support vanishing for `kind2Density a c m`. -/
lemma kind2Density_measurable {a c : ℝ} (ha : 0 < a) : ∀ m, Measurable (kind2Density a c m)
  | 0 => dickmanRho_measurable.comp (measurable_id.div_const c)
  | m + 1 => by
      have ih := kind2Density_measurable (c := c) ha m
      change Measurable (fun x => (1 / ((m + 1 : ℕ) : ℝ)) * ∫ v in Set.Ioc a c, (1 / v) * kind2Density a c m (x - v))
      refine measurable_const.mul ?_
      have hpair : Measurable (fun p : ℝ × ℝ => (1 / p.2) * kind2Density a c m (p.1 - p.2)) :=
        (measurable_const.div measurable_snd).mul (ih.comp (measurable_fst.sub measurable_snd))
      exact hpair.stronglyMeasurable.integral_prod_right'.measurable

lemma kind2Density_le_pow {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    ∀ m x, kind2Density a c m x ≤ (Real.log (c / a)) ^ m / (Nat.factorial m : ℝ)
  | 0, x => by simpa [kind2Density] using dickmanRho_le_one (x / c)
  | m + 1, x => by
      have ih := kind2Density_le_pow ha hac m
      unfold kind2Density
      have hlog_eq : ∫ v in Set.Ioc a c, (1 / v : ℝ) = Real.log (c / a) := by
        rw [← intervalIntegral.integral_of_le hac]
        simpa [one_div] using integral_inv_of_pos ha (ha.trans_le hac)
      have hle : ∫ v in Set.Ioc a c, (1 / v) * kind2Density a c m (x - v) ≤
          ∫ v in Set.Ioc a c, (1 / v) * ((Real.log (c / a)) ^ m / (Nat.factorial m : ℝ)) := by
        have hint_rhs : IntegrableOn (fun v => (1 / v) * ((Real.log (c / a)) ^ m / (Nat.factorial m : ℝ)))
            (Set.Ioc a c) :=
          (ContinuousOn.integrableOn_Icc (a := a) (b := c)
            ((continuousOn_const.div (continuousOn_id (s := Set.Icc a c)) (fun v hv => (ha.trans_le hv.1).ne')).mul
              continuousOn_const)).mono_set Set.Ioc_subset_Icc_self
        have hint_lhs : IntegrableOn (fun v => (1 / v) * kind2Density a c m (x - v)) (Set.Ioc a c) := by
          refine Integrable.mono' hint_rhs
            (((measurable_const.div measurable_id).mul
              ((kind2Density_measurable ha m).comp (measurable_const.sub measurable_id))).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg zero_le_one (ha.trans hv.1).le)
            (kind2Density_nonneg ha m _))]
          exact mul_le_mul_of_nonneg_left (ih (x - v)) (div_nonneg zero_le_one (ha.trans hv.1).le)
        refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc (fun v hv => ?_)
        exact mul_le_mul_of_nonneg_left (ih (x - v)) (div_nonneg zero_le_one (ha.trans hv.1).le)
      rw [MeasureTheory.integral_mul_const, hlog_eq] at hle
      calc (1 / ((m + 1 : ℕ) : ℝ)) * ∫ v in Set.Ioc a c, (1 / v) * kind2Density a c m (x - v)
          ≤ (1 / ((m + 1 : ℕ) : ℝ)) * (Real.log (c / a) * ((Real.log (c / a)) ^ m / (Nat.factorial m : ℝ))) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (Real.log (c / a)) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
            rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp

lemma kind2Density_eq_zero_of_le {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    ∀ (m : ℕ) {x : ℝ}, x ≤ (m : ℝ) * a → kind2Density a c m x = 0
  | 0, x, hx => by
      simp only [Nat.cast_zero, zero_mul] at hx
      exact dickmanRho_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx (ha.trans_le hac).le)
  | m + 1, x, hx => by
      unfold kind2Density
      have h0 : ∫ v in Set.Ioc a c, (1 / v) * kind2Density a c m (x - v) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero (fun v hv => ?_)
        rw [kind2Density_eq_zero_of_le ha hac m (by push_cast at hx; linarith [hv.1]), mul_zero]
      rw [h0, mul_zero]

/-- Exact `ENNReal` iterated-integral identity for `kind2Density a c m`. -/
lemma ofReal_kind2Density_eq_lintegral {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    ∀ (m : ℕ) (x : ℝ),
      ENNReal.ofReal (kind2Density a c m x) =
        ((Nat.factorial m : ℝ≥0∞))⁻¹ *
          ∫⁻ v : Fin m → ℝ,
            ENNReal.ofReal (dickmanRho ((x - ∑ r : Fin m, v r) / c))
            ∂(Measure.pi (fun _ : Fin m => (logIntensity a c : Measure ℝ)))
  | 0, x => by simp [kind2Density]
  | m + 1, x => by
      have hih := ofReal_kind2Density_eq_lintegral ha hac m
      unfold kind2Density
      rw [ENNReal.ofReal_mul (by positivity)]
      have hlog_eq : ∀ f : ℝ → ℝ≥0∞, Measurable f →
          ∫⁻ v : ℝ, f v ∂(logIntensity a c : Measure ℝ) =
            ∫⁻ v in Set.Ioc a c, ENNReal.ofReal (1 / v) * f v := by
        intro f hf
        rw [logIntensity_toMeasure ha]
        have hm : Measurable (fun u : ℝ => ENNReal.ofReal (1 / u)) :=
          (measurable_const.div measurable_id).ennreal_ofReal
        exact lintegral_withDensity_eq_lintegral_mul _ hm hf
      have hint_nn : IntegrableOn (fun v => (1 / v) * kind2Density a c m (x - v)) (Set.Ioc a c) := by
        have hbd := kind2Density_le_pow ha hac m
        have hrhs : IntegrableOn (fun v => (1 / v) * ((Real.log (c / a)) ^ m / (Nat.factorial m : ℝ)))
            (Set.Ioc a c) :=
          (ContinuousOn.integrableOn_Icc (a := a) (b := c)
            ((continuousOn_const.div (continuousOn_id (s := Set.Icc a c)) (fun v hv => (ha.trans_le hv.1).ne')).mul
              continuousOn_const)).mono_set Set.Ioc_subset_Icc_self
        refine Integrable.mono' hrhs
          (((measurable_const.div measurable_id).mul
            ((kind2Density_measurable ha m).comp (measurable_const.sub measurable_id))).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg zero_le_one (ha.trans hv.1).le)
          (kind2Density_nonneg ha m _))]
        exact mul_le_mul_of_nonneg_left (hbd (x - v)) (div_nonneg zero_le_one (ha.trans hv.1).le)
      rw [ofReal_integral_eq_lintegral_ofReal hint_nn
        (ae_restrict_of_forall_mem measurableSet_Ioc (fun v hv =>
          mul_nonneg (div_nonneg zero_le_one (ha.trans hv.1).le) (kind2Density_nonneg ha m _)))]
      have hinner : ∫⁻ v in Set.Ioc a c, ENNReal.ofReal ((1 / v) * kind2Density a c m (x - v)) =
          ((Nat.factorial m : ℝ≥0∞))⁻¹ *
            ∫⁻ v : ℝ, ∫⁻ w : Fin m → ℝ,
              ENNReal.ofReal (dickmanRho ((x - (v + ∑ r : Fin m, w r)) / c))
              ∂(Measure.pi (fun _ : Fin m => (logIntensity a c : Measure ℝ)))
            ∂(logIntensity a c : Measure ℝ) := by
        have h1 : ∀ v ∈ Set.Ioc a c,
            ENNReal.ofReal ((1 / v) * kind2Density a c m (x - v)) =
              ((Nat.factorial m : ℝ≥0∞))⁻¹ * (ENNReal.ofReal (1 / v) *
                ∫⁻ w : Fin m → ℝ,
                  ENNReal.ofReal (dickmanRho ((x - (v + ∑ r : Fin m, w r)) / c))
                  ∂(Measure.pi (fun _ : Fin m => (logIntensity a c : Measure ℝ)))) := by
          intro v hv
          rw [ENNReal.ofReal_mul (div_nonneg zero_le_one (ha.trans hv.1).le), hih (x - v)]
          have hsub : ∀ w : Fin m → ℝ, x - v - ∑ r : Fin m, w r = x - (v + ∑ r : Fin m, w r) :=
            fun _ => by ring
          simp_rw [hsub]; ring
        rw [setLIntegral_congr_fun measurableSet_Ioc h1, lintegral_const_mul']
        · congr 1
          rw [hlog_eq]
          have hmeas : Measurable (fun p : ℝ × (Fin m → ℝ) =>
              ENNReal.ofReal (dickmanRho ((x - (p.1 + ∑ r : Fin m, p.2 r)) / c))) :=
            (dickmanRho_measurable.comp ((measurable_const.sub
              (measurable_fst.add (Finset.measurable_sum Finset.univ (fun r _ =>
                (measurable_pi_apply r).comp measurable_snd)))).div_const c)).ennreal_ofReal
          exact hmeas.lintegral_prod_right'
        · exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
      rw [hinner]
      have hfac : ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ)) * ((Nat.factorial m : ℝ≥0∞))⁻¹ =
          ((Nat.factorial (m + 1) : ℝ≥0∞))⁻¹ := by
        rw [Nat.factorial_succ, Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)))
          (Or.inl (ENNReal.natCast_ne_top _))]
        congr 1
        rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
      rw [← mul_assoc, hfac]
      congr 1
      -- Use `MeasurePreserving` of `MeasurableEquiv.piFinSuccAbove` for `Measure.pi`:
      have hmp_pi := MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => (logIntensity a c : Measure ℝ)) 0
      have heq_int := hmp_pi.lintegral_comp
        (f := fun p : ℝ × (Fin m → ℝ) =>
          ENNReal.ofReal (dickmanRho ((x - (p.1 + ∑ r : Fin m, p.2 r)) / c)))
        ((dickmanRho_measurable.comp ((measurable_const.sub
          (measurable_fst.add (Finset.measurable_sum Finset.univ (fun r _ =>
            (measurable_pi_apply r).comp measurable_snd)))).div_const c)).ennreal_ofReal)
      rw [lintegral_prod] at heq_int
      · rw [← heq_int]
        refine lintegral_congr (fun v => ?_)
        congr 2; congr 1
        simp only [MeasurableEquiv.piFinSuccAbove_apply, Fin.sum_univ_succ, Fin.insertNth_zero]
        rfl
      · exact ((dickmanRho_measurable.comp ((measurable_const.sub
          (measurable_fst.add (Finset.measurable_sum Finset.univ (fun r _ =>
            (measurable_pi_apply r).comp measurable_snd)))).div_const c)).ennreal_ofReal).aemeasurable

/-- Exact cell-integral representation of `kind2Weight m a c n` via Tonelli. -/
theorem kind2Weight_eq_cellIntegral {a c : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hc : c ≤ (trialLargestCap : ℝ)) (m n : ℕ) :
    kind2Weight m a c n =
      ∫ x in Set.Ico ((n : ℝ) * (trialMesh : ℝ)) (((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ)),
        kind2Density a c m x := by
  set cell : Set ℝ := Set.Ico ((n : ℝ) * (trialMesh : ℝ)) (((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ))
  have hint : IntegrableOn (kind2Density a c m) cell := by
    have hfin : IsFiniteMeasure (volume.restrict cell) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ico_lt_top⟩
    refine Integrable.of_bound (kind2Density_measurable ha m).aestronglyMeasurable
      ((Real.log (c / a)) ^ m / (Nat.factorial m : ℝ)) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (kind2Density_nonneg ha m x)]
    exact kind2Density_le_pow ha hac m x
  have hnn_int : 0 ≤ ∫ x in cell, kind2Density a c m x :=
    setIntegral_nonneg measurableSet_Ico (fun x _ => kind2Density_nonneg ha m x)
  have hofReal : ENNReal.ofReal (kind2Weight m a c n) = ENNReal.ofReal (∫ x in cell, kind2Density a c m x) := by
    rw [kind2Weight_eq_iterated_lintegral ha hac hc m n,
      ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (kind2Density_nonneg ha m))]
    simp_rw [ofReal_kind2Density_eq_lintegral ha hac m]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)))]
    congr 1
    exact (lintegral_lintegral_swap
      ((dickmanRho_measurable.comp ((measurable_fst.sub
        (Finset.measurable_sum Finset.univ (fun r _ => (measurable_pi_apply r).comp measurable_snd))).div_const c)).ennreal_ofReal).aemeasurable).symm
  exact (ENNReal.ofReal_eq_ofReal_iff (kind2Weight_nonneg m a c n) hnn_int).mp hofReal

/-- General FTC piece enclosure on `[a, b]` for any function satisfying
`f x - f a = ∫ t in a..x, g t` on `[a, b]`: if `|Q(-1) - f a| ≤ δ₀` and
`|Q'(u) / hw - g(xm + hw * u)| ≤ ε` on `[-1, 1]`, then
`|f x - Q((x - xm) / hw)| ≤ δ₀ + (b - a) * ε` on `[a, b]`. -/
theorem ftc_integral_piece_enclosure {f g : ℝ → ℝ} {a b δ₀ ε : ℝ} (hab : a < b) (hε : 0 ≤ ε)
    (hf : ∀ x ∈ Set.Icc a b, f x - f a = ∫ t in a..x, g t)
    (hg_int : IntervalIntegrable g volume a b)
    (Q : List ℝ)
    (h0 : |evalPoly Q (-1) - f a| ≤ δ₀)
    (hderiv : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      |evalPoly (polyDeriv Q) u / ((b - a) / 2) - g ((a + b) / 2 + ((b - a) / 2) * u)| ≤ ε) :
    ∀ x ∈ Set.Icc a b,
      |f x - evalPoly Q ((x - (a + b) / 2) / ((b - a) / 2))| ≤ δ₀ + (b - a) * ε := by
  intro x hx
  set xm : ℝ := (a + b) / 2
  set hw : ℝ := (b - a) / 2
  have hhw : 0 < hw := by simp only [hw]; linarith
  set qFun : ℝ → ℝ := fun t => evalPoly Q ((t - xm) / hw)
  set qDeriv : ℝ → ℝ := fun t => evalPoly (polyDeriv Q) ((t - xm) / hw) / hw
  have hq_deriv : ∀ t ∈ Set.uIcc a x, HasDerivAt qFun (qDeriv t) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ => (s - xm) / hw) (1 / hw) t := by
      simpa using ((hasDerivAt_id t).sub_const xm).div_const hw
    have hcomp : HasDerivAt qFun (evalPoly (polyDeriv Q) ((t - xm) / hw) * (1 / hw)) t :=
      HasDerivAt.comp t (hasDerivAt_evalPoly Q ((t - xm) / hw)) hlin
    convert hcomp using 1
    simp only [qDeriv]; ring
  have hq_cont : Continuous qDeriv := by
    have h1 : Continuous (fun t : ℝ => (t - xm) / hw) :=
      (continuous_id.sub continuous_const).div_const hw
    exact ((continuous_iff_continuousAt.mpr fun u =>
      (hasDerivAt_evalPoly (polyDeriv Q) u).continuousAt).comp h1).div_const hw
  have hftc_q : ∫ t in a..x, qDeriv t = qFun x - qFun a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hq_deriv (hq_cont.intervalIntegrable a x)
  have hftc_f : ∫ t in a..x, g t = f x - f a := (hf x hx).symm
  have hg_ax : IntervalIntegrable g volume a x :=
    hg_int.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hab.le]; exact hx))
  have hdiff_eq : f x - qFun x =
      (f a - qFun a) + ∫ t in a..x, (g t - qDeriv t) := by
    rw [intervalIntegral.integral_sub hg_ax (hq_cont.intervalIntegrable a x), hftc_f, hftc_q]
    ring
  rw [hdiff_eq]
  have ha_u : (a - xm) / hw = -1 := by simp only [xm, hw]; field_simp; ring
  have hqa : |f a - qFun a| ≤ δ₀ := by
    rw [abs_sub_comm]; simpa [qFun, ha_u] using h0
  have hint_le : |∫ t in a..x, (g t - qDeriv t)| ≤ (b - a) * ε := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := x)
      (f := fun t => g t - qDeriv t) (C := ε) (fun t ht => by
        rw [Set.uIoc_of_le hx.1] at ht
        have hu_mem : (t - xm) / hw ∈ Set.Icc (-1 : ℝ) 1 := by
          constructor
          · rw [le_div_iff₀ hhw]; simp only [xm, hw]; linarith [ht.1]
          · rw [div_le_iff₀ hhw]; simp only [xm, hw]; linarith [ht.2, hx.2]
        have ht_eq : xm + hw * ((t - xm) / hw) = t := by field_simp; ring
        have hd := hderiv ((t - xm) / hw) hu_mem
        rw [ht_eq, abs_sub_comm] at hd
        simpa [Real.norm_eq_abs, qDeriv] using hd)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1), mul_comm] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_right (by linarith [hx.2]) hε)
  exact (abs_add_le _ _).trans (add_le_add hqa hint_le)

/-- Helper: `∫ t in a..b, 1 / t = Real.log (b / a)` for `0 < a ≤ b`. -/
lemma integral_one_div_eq_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (1 : ℝ) / t = Real.log (b / a) := by
  simpa [one_div] using integral_inv_of_pos ha (ha.trans_le hab)

/-- Helper: partial-fraction integral `∫ t in u..v, 1 / ((x - t) * t) = (log(v/(x-v)) - log(u/(x-u))) / x`. -/
lemma integral_inv_mul_sub {x u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hvx : v < x) :
    ∫ t in u..v, (1 : ℝ) / ((x - t) * t) =
      (Real.log (v / (x - v)) - Real.log (u / (x - u))) / x := by
  have hx : 0 < x := by linarith
  have hsub : ∀ t ∈ Set.uIcc u v, 0 < t ∧ 0 < x - t := by
    intro t ht; rw [Set.uIcc_of_le huv] at ht
    exact ⟨lt_of_lt_of_le hu ht.1, by linarith [ht.2]⟩
  have hderiv : ∀ t ∈ Set.uIcc u v,
      HasDerivAt (fun s : ℝ => Real.log (s / (x - s)) / x) (1 / ((x - t) * t)) t := by
    intro t ht
    obtain ⟨ht0, hxt0⟩ := hsub t ht
    have hsub_d : HasDerivAt (fun s : ℝ => x - s) (-1) t := by
      exact (hasDerivAt_id' t).const_sub x
    have hq : HasDerivAt (fun s : ℝ => s / (x - s))
        ((1 * (x - t) - t * (-1)) / (x - t) ^ 2) t :=
      (hasDerivAt_id t).div hsub_d hxt0.ne'
    have hdiv := (hq.log (div_pos ht0 hxt0).ne').div_const x
    convert hdiv using 1
    field_simp [ht0.ne', hxt0.ne', hx.ne']; ring
  have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / ((x - t) * t)) (Set.uIcc u v) := by
    refine continuousOn_const.div ((continuousOn_const.sub continuousOn_id).mul continuousOn_id) ?_
    intro t ht; obtain ⟨ht0, hxt0⟩ := hsub t ht; exact mul_ne_zero hxt0.ne' ht0.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]; ring

/-- Helper: Fubini swap for set integrals on a product of sets. -/
private lemma setIntegral_prod_symm' {s t : Set ℝ} {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f (s ×ˢ t)) :
    ∫ y in t, ∫ x in s, f (x, y) = ∫ x in s, ∫ y in t, f (x, y) := by
  have hf' : Integrable f ((volume.restrict s).prod (volume.restrict t)) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (MeasureTheory.integral_prod_symm f hf').symm.trans (MeasureTheory.integral_prod f hf')

/-- `kind2Density a c 1 x` as a real integral over `Ioc a c`. -/
lemma kind2Density_one_eq_integral {a c : ℝ} (_ha : 0 < a) (hac : a ≤ c) (x : ℝ) :
    kind2Density a c 1 x = ∫ t in a..c, dickmanRho ((x - t) / c) / t := by
  conv_lhs => unfold kind2Density
  rw [intervalIntegral.integral_of_le hac]
  simp only [zero_add, Nat.cast_one, div_one, one_mul, kind2Density]
  refine setIntegral_congr_fun measurableSet_Ioc (fun t _ => by ring)

/-- Exact formula `kind2Density a c 1 x = log(x / a)` on `[a, c]`. -/
lemma kind2Density_one_eq_log {a c x : ℝ} (ha : 0 < a) (hac : a ≤ c) (hax : a ≤ x) (hxc : x ≤ c) :
    kind2Density a c 1 x = Real.log (x / a) := by
  have hc : 0 < c := ha.trans_le hac
  rw [kind2Density_one_eq_integral ha hac x]
  have hint : IntegrableOn (fun t : ℝ => dickmanRho ((x - t) / c) / t) (Set.Ioc a c) := by
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc a c)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    refine Integrable.of_bound
      ((dickmanRho_measurable.comp ((measurable_const.sub measurable_id).div_const c)).div
        measurable_id).aestronglyMeasurable (1 / a) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ha.trans ht.1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (dickmanRho_nonneg _) ht0.le)]
    exact (div_le_div_of_nonneg_right (dickmanRho_le_one _) ht0.le).trans
      (one_div_le_one_div_of_le ha ht.1.le)
  have hii : IntervalIntegrable (fun t : ℝ => dickmanRho ((x - t) / c) / t) volume a c :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hac).mpr hint
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hii.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hac]; exact ⟨hax, hxc⟩)))
    (hii.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le hac]; exact ⟨hax, hxc⟩)))]
  have h1 : ∫ t in a..x, dickmanRho ((x - t) / c) / t = ∫ t in a..x, (1 : ℝ) / t := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ t ∂volume, t ≠ x := by rw [ae_iff]; simp
    filter_upwards [hne] with t htx ht
    rw [Set.uIoc_of_le hax] at ht
    have hxt : 0 < x - t := sub_pos.mpr (lt_of_le_of_ne ht.2 htx)
    rw [dickmanRho_of_Ioc_zero_one (div_pos hxt hc)
      ((div_le_one hc).mpr (by linarith [ht.1]))]
  have h2 : ∫ t in x..c, dickmanRho ((x - t) / c) / t = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    · filter_upwards with t ht
      rw [Set.uIoc_of_le hxc] at ht
      rw [dickmanRho_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) hc.le), zero_div]
  rw [h1, h2, add_zero, integral_one_div_eq_log ha hax]

/-- Exact formula `kind2Density a c 1 x = log(c / a)` on `[c, a + c]`. -/
lemma kind2Density_one_eq_const {a c x : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hcx : c ≤ x) (hxac : x ≤ a + c) :
    kind2Density a c 1 x = Real.log (c / a) := by
  have hc : 0 < c := ha.trans_le hac
  rw [kind2Density_one_eq_integral ha hac x]
  have h1 : ∫ t in a..c, dickmanRho ((x - t) / c) / t = ∫ t in a..c, (1 : ℝ) / t := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ t ∂volume, t ≠ x := by rw [ae_iff]; simp
    filter_upwards [hne] with t htx ht
    rw [Set.uIoc_of_le hac] at ht
    have hxt : 0 < x - t := sub_pos.mpr (lt_of_le_of_ne (by linarith [ht.2]) htx)
    rw [dickmanRho_of_Ioc_zero_one (div_pos hxt hc)
      ((div_le_one hc).mpr (by linarith [ht.1]))]
  rw [h1, integral_one_div_eq_log ha hac]

/-- Exact FTC integral identity for `kind2Density a c 1` on `[a + c, 2 * c]` via Fubini. -/
theorem kind2Density_one_sub_eq_integral {a c x₀ x : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hx₀ : a + c ≤ x₀) (hxx : x₀ ≤ x) (hx2c : x ≤ 2 * c) :
    kind2Density a c 1 x - kind2Density a c 1 x₀ =
      ∫ u in x₀..x, -(Real.log ((u - c) / c) + Real.log ((u - a) / a)) / u := by
  have hc : 0 < c := ha.trans_le hac
  have hrep : ∀ y, a + c ≤ y → y ≤ 2 * c →
      kind2Density a c 1 y = Real.log (c / a) - ∫ t in a..(y - c), Real.log ((y - t) / c) / t := by
    intro y hy1 hy2
    rw [kind2Density_one_eq_integral ha hac y]
    have hyl : a ≤ y - c := by linarith
    have hyr : y - c ≤ c := by linarith
    have hint_log : IntervalIntegrable (fun t : ℝ => Real.log ((y - t) / c) / t) volume a (y - c) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (ContinuousOn.log ((continuousOn_const.sub continuousOn_id).div_const c) ?_).div
        continuousOn_id ?_
      · intro t ht; rw [Set.uIcc_of_le hyl] at ht; dsimp only [Pi.sub_apply, id_eq]; exact (div_pos (by linarith [ht.2]) hc).ne'
      · intro t ht; rw [Set.uIcc_of_le hyl] at ht; exact (lt_of_lt_of_le ha ht.1).ne'
    have hint_inv : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / t) volume a c :=
      ContinuousOn.intervalIntegrable (continuousOn_const.div continuousOn_id (fun t ht => by
        rw [Set.uIcc_of_le hac] at ht; exact (lt_of_lt_of_le ha ht.1).ne'))
    have hint_d : IntervalIntegrable (fun t : ℝ => dickmanRho ((y - t) / c) / t) volume a c := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hac]
      have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc a c)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      refine Integrable.of_bound
        ((dickmanRho_measurable.comp ((measurable_const.sub measurable_id).div_const c)).div
          measurable_id).aestronglyMeasurable (1 / a) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := ha.trans ht.1
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (dickmanRho_nonneg _) ht0.le)]
      exact (div_le_div_of_nonneg_right (dickmanRho_le_one _) ht0.le).trans
        (one_div_le_one_div_of_le ha ht.1.le)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_d.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hac]; exact ⟨hyl, hyr⟩)))
      (hint_d.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le hac]; exact ⟨hyl, hyr⟩)))]
    have h1 : ∫ t in a..(y - c), dickmanRho ((y - t) / c) / t =
        (∫ t in a..(y - c), (1 : ℝ) / t) - ∫ t in a..(y - c), Real.log ((y - t) / c) / t := by
      rw [← intervalIntegral.integral_sub
        (hint_inv.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hac]; exact ⟨hyl, hyr⟩)))
        hint_log]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le hyl] at ht
      rw [dickmanRho_eq_one_sub_log ((one_le_div hc).mpr (by linarith [ht.2]))
        ((div_le_iff₀ hc).mpr (by linarith [ht.1])), sub_div]
    have h2 : ∫ t in (y - c)..c, dickmanRho ((y - t) / c) / t = ∫ t in (y - c)..c, (1 : ℝ) / t := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ t ∂volume, t ≠ y := by rw [ae_iff]; simp
      filter_upwards [hne] with t hty ht
      rw [Set.uIoc_of_le hyr] at ht
      have hyt : 0 < y - t := sub_pos.mpr (lt_of_le_of_ne (by linarith [ht.2]) hty)
      rw [dickmanRho_of_Ioc_zero_one (div_pos hyt hc)
        ((div_le_one hc).mpr (by linarith [ht.1]))]
    have hinv_add := intervalIntegral.integral_add_adjacent_intervals
      (hint_inv.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hac]; exact ⟨hyl, hyr⟩)))
      (hint_inv.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le hac]; exact ⟨hyl, hyr⟩)))
    rw [integral_one_div_eq_log ha hac] at hinv_add
    rw [h1, h2]; linarith
  rw [hrep x (hx₀.trans hxx) hx2c, hrep x₀ hx₀ (hxx.trans hx2c)]
  set S_tri : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Ioc x₀ x ∧ p.1 ∈ Set.Ioc a (p.2 - c)}
  set F : ℝ × ℝ → ℝ := fun p => if p ∈ S_tri then (1 : ℝ) / ((p.2 - p.1) * p.1) else 0
  have hF_nn : ∀ p, 0 ≤ F p := by
    intro p; simp only [F]; split_ifs with hp
    · exact div_nonneg zero_le_one (mul_nonneg (by linarith [hp.2.2]) (ha.trans hp.2.1).le)
    · exact le_rfl
  have hS_meas : MeasurableSet S_tri :=
    (measurableSet_Ioc.preimage measurable_snd).inter
      (MeasurableSet.inter (measurableSet_Ioi.preimage measurable_fst)
        (measurableSet_le measurable_fst (measurable_snd.sub measurable_const)))
  have hF_int : IntegrableOn F (Set.Ioc a (x - c) ×ˢ Set.Ioc x₀ x) := by
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc a (x - c) ×ˢ Set.Ioc x₀ x)) :=
      ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top⟩
    refine Integrable.of_bound
      ((measurable_const.div ((measurable_snd.sub measurable_fst).mul measurable_fst)).ite
        hS_meas measurable_const).aestronglyMeasurable (1 / (c * a)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn p)]
    simp only [F]; split_ifs with hps
    · exact one_div_le_one_div_of_le (mul_pos hc ha)
        (mul_le_mul (by linarith [hps.2.2]) hps.2.1.le ha.le (by linarith [hps.2.2]))
    · exact div_nonneg zero_le_one (mul_pos hc ha).le
  have hswap := setIntegral_prod_symm' (s := Set.Ioc a (x - c)) (t := Set.Ioc x₀ x)
    (f := F) hF_int
  have hrhs : ∫ u in Set.Ioc x₀ x, ∫ t in Set.Ioc a (x - c), F (t, u) =
      ∫ u in x₀..x, (Real.log ((u - c) / c) + Real.log ((u - a) / a)) / u := by
    rw [intervalIntegral.integral_of_le hxx]
    refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
    have hau : a < u - c := by linarith [hu.1]
    have hinner : ∫ t in Set.Ioc a (x - c), F (t, u) =
        ∫ t in a..(u - c), (1 : ℝ) / ((u - t) * t) := by
      rw [intervalIntegral.integral_of_le hau.le,
        ← Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right (by linarith [hu.2] : u - c ≤ x - c)),
        ← setIntegral_indicator measurableSet_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
      by_cases htu : t ≤ u - c <;> simp [F, S_tri, hu.1, hu.2, ht.1, htu]
    rw [hinner, integral_inv_mul_sub ha hau.le (by linarith)]
    have h1 : u - (u - c) = c := by ring
    rw [h1, sub_eq_add_neg, ← Real.log_inv (a / (u - a)), inv_div]
  have hlhs : ∫ t in Set.Ioc a (x - c), ∫ u in Set.Ioc x₀ x, F (t, u) =
      (∫ t in a..(x - c), Real.log ((x - t) / c) / t) -
      (∫ t in a..(x₀ - c), Real.log ((x₀ - t) / c) / t) := by
    have hsub_t : ∀ t ∈ Set.Ioc a (x - c),
        ∫ u in Set.Ioc x₀ x, F (t, u) =
          (Real.log ((x - t) / c) - (if t ≤ x₀ - c then Real.log ((x₀ - t) / c) else 0)) / t := by
      intro t ht
      set lo : ℝ := max x₀ (t + c)
      have hlo_le : lo ≤ x := max_le hxx (by linarith [ht.2])
      have hinner : ∫ u in Set.Ioc x₀ x, F (t, u) = ∫ u in lo..x, (1 : ℝ) / ((u - t) * t) := by
        rw [intervalIntegral.integral_of_le hlo_le,
          ← Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left (le_max_left x₀ (t + c))),
          ← setIntegral_indicator measurableSet_Ioc]
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        have hne : ∀ᵐ u ∂volume, u ≠ lo := by rw [ae_iff]; simp
        filter_upwards [hne] with u hune hu
        by_cases hulo : lo < u
        · have htu : t ≤ u - c := by linarith [le_max_right x₀ (t + c)]
          rw [Set.indicator_of_mem (show u ∈ Set.Ioc lo x from ⟨hulo, hu.2⟩)]
          simp [F, S_tri, hu.1, hu.2, ht.1, htu]
        · have hlt : u < lo := lt_of_le_of_ne (not_lt.mp hulo) hune
          have hnot : ¬ t ≤ u - c := by
            rcases max_cases x₀ (t + c) with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> linarith [hu.1]
          rw [Set.indicator_of_notMem (show u ∉ Set.Ioc lo x from fun h => hulo h.1)]
          simp [F, S_tri, hu.1, hu.2, hnot]
      rw [hinner]
      have hfact : ∫ u in lo..x, (1 : ℝ) / ((u - t) * t) =
          (∫ u in lo..x, (1 : ℝ) / (u - t)) / t := by
        rw [← intervalIntegral.integral_div]
        refine intervalIntegral.integral_congr (fun u _ => ?_); rw [div_div]
      rw [hfact]
      have hshift : ∫ u in lo..x, (1 : ℝ) / (u - t) = ∫ v in (lo - t)..(x - t), (1 : ℝ) / v := by
        simpa using intervalIntegral.integral_comp_sub_right (fun v : ℝ => (1 : ℝ) / v) t (a := lo) (b := x)
      rw [hshift, integral_one_div_eq_log (by linarith [le_max_right x₀ (t + c)]) (by linarith)]
      congr 1
      by_cases htx0 : t ≤ x₀ - c
      · have hlo_eq : lo = x₀ := max_eq_left (by linarith)
        rw [if_pos htx0, hlo_eq,
          ← Real.log_div (div_pos (by linarith) hc).ne' (div_pos (by linarith) hc).ne']
        congr 1; field_simp [hc.ne']
      · have hlo_eq : lo = t + c := max_eq_right (by linarith)
        rw [if_neg htx0, sub_zero, hlo_eq]
        have : t + c - t = c := by ring
        rw [this]
    rw [setIntegral_congr_fun measurableSet_Ioc hsub_t]
    have h1 : IntervalIntegrable (fun t : ℝ => Real.log ((x - t) / c) / t) volume a (x - c) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (ContinuousOn.log ((continuousOn_const.sub continuousOn_id).div_const c) ?_).div
        continuousOn_id ?_
      · intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht; dsimp only [Pi.sub_apply, id_eq]; exact (div_pos (by linarith [ht.2]) hc).ne'
      · intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht; exact (lt_of_lt_of_le ha ht.1).ne'
    have h2 : IntervalIntegrable (fun t : ℝ => Real.log ((x₀ - t) / c) / t) volume a (x₀ - c) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (ContinuousOn.log ((continuousOn_const.sub continuousOn_id).div_const c) ?_).div
        continuousOn_id ?_
      · intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht; dsimp only [Pi.sub_apply, id_eq]; exact (div_pos (by linarith [ht.2]) hc).ne'
      · intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht; exact (lt_of_lt_of_le ha ht.1).ne'
    have hsub_eq : Set.EqOn
        (fun t : ℝ => (if t ≤ x₀ - c then Real.log ((x₀ - t) / c) else 0) / t)
        ((Set.Ioc a (x₀ - c)).indicator (fun t : ℝ => Real.log ((x₀ - t) / c) / t))
        (Set.Ioc a (x - c)) := by
      intro t ht; by_cases htx0 : t ≤ x₀ - c <;> simp [ht.1, htx0]
    have h2_ind' : IntegrableOn
        ((Set.Ioc a (x₀ - c)).indicator (fun t : ℝ => Real.log ((x₀ - t) / c) / t))
        (Set.Ioc a (x - c)) := by
      rw [integrableOn_indicator_iff (s := Set.Ioc a (x₀ - c)) measurableSet_Ioc.nullMeasurableSet,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right (by linarith))]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp h2
    have h2_ind : IntegrableOn (fun t : ℝ => (if t ≤ x₀ - c then Real.log ((x₀ - t) / c) else 0) / t)
        (Set.Ioc a (x - c)) :=
      h2_ind'.congr_fun hsub_eq.symm measurableSet_Ioc
    have haxc : a ≤ x - c := by linarith
    have hax0c : a ≤ x₀ - c := by linarith
    have h1_int : Integrable (fun t : ℝ => Real.log ((x - t) / c) / t) (volume.restrict (Set.Ioc a (x - c))) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le haxc).mp h1
    have h2_int : Integrable (fun t : ℝ => (if t ≤ x₀ - c then Real.log ((x₀ - t) / c) else 0) / t) (volume.restrict (Set.Ioc a (x - c))) := h2_ind
    calc ∫ t in Set.Ioc a (x - c), (Real.log ((x - t) / c) - (if t ≤ x₀ - c then Real.log ((x₀ - t) / c) else 0)) / t
        = ∫ t in Set.Ioc a (x - c), (Real.log ((x - t) / c) / t - (if t ≤ x₀ - c then Real.log ((x₀ - t) / c) else 0) / t) :=
          setIntegral_congr_fun measurableSet_Ioc (fun t _ => sub_div _ _ _)
      _ = (∫ t in Set.Ioc a (x - c), Real.log ((x - t) / c) / t) -
          (∫ t in Set.Ioc a (x - c), (if t ≤ x₀ - c then Real.log ((x₀ - t) / c) else 0) / t) :=
          MeasureTheory.integral_sub h1_int h2_int
      _ = (∫ t in a..(x - c), Real.log ((x - t) / c) / t) -
          (∫ t in a..(x₀ - c), Real.log ((x₀ - t) / c) / t) := by
          rw [intervalIntegral.integral_of_le haxc, intervalIntegral.integral_of_le hax0c,
            setIntegral_congr_fun measurableSet_Ioc hsub_eq,
            setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right (by linarith))]
  have hfub : (∫ t in a..(x - c), Real.log ((x - t) / c) / t) -
      (∫ t in a..(x₀ - c), Real.log ((x₀ - t) / c) / t) =
      ∫ u in x₀..x, (Real.log ((u - c) / c) + Real.log ((u - a) / a)) / u := by
    rw [← hlhs, ← hswap, hrhs]
  have hneg : ∫ u in x₀..x, -(Real.log ((u - c) / c) + Real.log ((u - a) / a)) / u =
      -(∫ u in x₀..x, (Real.log ((u - c) / c) + Real.log ((u - a) / a)) / u) := by
    simp_rw [neg_div]; exact intervalIntegral.integral_neg
  linarith

/-- `kind2Density a c (m + 1) x` as a real integral over `Ioc a c`. -/
lemma kind2Density_succ_eq_integral {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) (m : ℕ) (x : ℝ) :
    kind2Density a c (m + 1) x =
      (1 / ((m + 1 : ℕ) : ℝ)) * ∫ t in a..c, kind2Density a c m (x - t) / t := by
  conv_lhs => unfold kind2Density
  rw [intervalIntegral.integral_of_le hac]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc (fun t _ => by ring)

/-- Exact FTC integral identity for `kind2Density a c 2` on `[2 * a, a + c]`. -/
theorem kind2Density_two_sub_eq_integral_lo {a c x₀ x : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hx₀ : 2 * a ≤ x₀) (hxx : x₀ ≤ x) (hxac : x ≤ a + c) :
    kind2Density a c 2 x - kind2Density a c 2 x₀ =
      ∫ u in x₀..x, Real.log ((u - a) / a) / u := by
  have hrep : ∀ y, 2 * a ≤ y → y ≤ a + c →
      kind2Density a c 2 y = (1 / 2 : ℝ) * ∫ t in a..(y - a), Real.log ((y - t) / a) / t := by
    intro y hy1 hy2
    rw [kind2Density_succ_eq_integral ha hac 1 y]
    have hyl : a ≤ y - a := by linarith
    have hyr : y - a ≤ c := by linarith
    have hnorm1 : (1 / ((1 + 1 : ℕ) : ℝ)) = (1 / 2 : ℝ) := by norm_num
    rw [hnorm1]; congr 1
    have hint_d : IntervalIntegrable (fun t : ℝ => kind2Density a c 1 (y - t) / t) volume a c := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hac]
      have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc a c)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      refine Integrable.of_bound
        (((kind2Density_measurable ha 1).comp (measurable_const.sub measurable_id)).div
          measurable_id).aestronglyMeasurable ((Real.log (c / a)) / a) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := ha.trans ht.1
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (kind2Density_nonneg ha 1 _) ht0.le)]
      have hle := kind2Density_le_pow ha hac 1 (y - t)
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hle
      exact (div_le_div_of_nonneg_right hle ht0.le).trans
        (div_le_div_of_nonneg_left (Real.log_nonneg ((one_le_div ha).mpr hac)) ha ht.1.le)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_d.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hac]; exact ⟨hyl, hyr⟩)))
      (hint_d.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le hac]; exact ⟨hyl, hyr⟩)))]
    have h2 : ∫ t in (y - a)..c, kind2Density a c 1 (y - t) / t = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
      · simp
      · filter_upwards with t ht
        rw [Set.uIoc_of_le hyr] at ht
        rw [kind2Density_eq_zero_of_le ha hac 1 (by push_cast; linarith [ht.1]), zero_div]
    rw [h2, add_zero]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le hyl] at ht
    rw [kind2Density_one_eq_log ha hac (by linarith [ht.2]) (by linarith [ht.1])]
  rw [hrep x (hx₀.trans hxx) hxac, hrep x₀ hx₀ (hxx.trans hxac), ← mul_sub]
  set S_tri : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Ioc x₀ x ∧ p.1 ∈ Set.Ioc a (p.2 - a)}
  set F : ℝ × ℝ → ℝ := fun p => if p ∈ S_tri then (1 : ℝ) / ((p.2 - p.1) * p.1) else 0
  have hF_nn : ∀ p, 0 ≤ F p := by
    intro p; simp only [F]; split_ifs with hp
    · exact div_nonneg zero_le_one (mul_nonneg (by linarith [hp.2.2]) (ha.trans hp.2.1).le)
    · exact le_rfl
  have hS_meas : MeasurableSet S_tri :=
    (measurableSet_Ioc.preimage measurable_snd).inter
      (MeasurableSet.inter (measurableSet_Ioi.preimage measurable_fst)
        (measurableSet_le measurable_fst (measurable_snd.sub measurable_const)))
  have hF_int : IntegrableOn F (Set.Ioc a (x - a) ×ˢ Set.Ioc x₀ x) := by
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc a (x - a) ×ˢ Set.Ioc x₀ x)) :=
      ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top⟩
    refine Integrable.of_bound
      ((measurable_const.div ((measurable_snd.sub measurable_fst).mul measurable_fst)).ite
        hS_meas measurable_const).aestronglyMeasurable (1 / (a * a)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn p)]
    simp only [F]; split_ifs with hps
    · exact one_div_le_one_div_of_le (mul_pos ha ha)
        (mul_le_mul (by linarith [hps.2.2]) hps.2.1.le ha.le (by linarith [hps.2.2]))
    · exact div_nonneg zero_le_one (mul_pos ha ha).le
  have hswap := setIntegral_prod_symm' (s := Set.Ioc a (x - a)) (t := Set.Ioc x₀ x)
    (f := F) hF_int
  have hrhs : ∫ u in Set.Ioc x₀ x, ∫ t in Set.Ioc a (x - a), F (t, u) =
      2 * ∫ u in x₀..x, Real.log ((u - a) / a) / u := by
    rw [intervalIntegral.integral_of_le hxx, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
    have hau : a < u - a := by linarith [hu.1]
    have hinner : ∫ t in Set.Ioc a (x - a), F (t, u) =
        ∫ t in a..(u - a), (1 : ℝ) / ((u - t) * t) := by
      rw [intervalIntegral.integral_of_le hau.le,
        ← Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right (by linarith [hu.2] : u - a ≤ x - a)),
        ← setIntegral_indicator measurableSet_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
      by_cases htu : t ≤ u - a <;> simp [F, S_tri, hu.1, hu.2, ht.1, htu]
    rw [hinner, integral_inv_mul_sub ha hau.le (by linarith)]
    have h1 : u - (u - a) = a := by ring
    rw [h1, sub_eq_add_neg, ← Real.log_inv (a / (u - a)), inv_div]; ring
  have hlhs : ∫ t in Set.Ioc a (x - a), ∫ u in Set.Ioc x₀ x, F (t, u) =
      (∫ t in a..(x - a), Real.log ((x - t) / a) / t) -
      (∫ t in a..(x₀ - a), Real.log ((x₀ - t) / a) / t) := by
    have hsub_t : ∀ t ∈ Set.Ioc a (x - a),
        ∫ u in Set.Ioc x₀ x, F (t, u) =
          (Real.log ((x - t) / a) - (if t ≤ x₀ - a then Real.log ((x₀ - t) / a) else 0)) / t := by
      intro t ht
      set lo : ℝ := max x₀ (t + a)
      have hlo_le : lo ≤ x := max_le hxx (by linarith [ht.2])
      have hinner : ∫ u in Set.Ioc x₀ x, F (t, u) = ∫ u in lo..x, (1 : ℝ) / ((u - t) * t) := by
        rw [intervalIntegral.integral_of_le hlo_le,
          ← Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left (le_max_left x₀ (t + a))),
          ← setIntegral_indicator measurableSet_Ioc]
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        have hne : ∀ᵐ u ∂volume, u ≠ lo := by rw [ae_iff]; simp
        filter_upwards [hne] with u hune hu
        by_cases hulo : lo < u
        · have htu : t ≤ u - a := by linarith [le_max_right x₀ (t + a)]
          rw [Set.indicator_of_mem (show u ∈ Set.Ioc lo x from ⟨hulo, hu.2⟩)]
          simp [F, S_tri, hu.1, hu.2, ht.1, htu]
        · have hlt : u < lo := lt_of_le_of_ne (not_lt.mp hulo) hune
          have hnot : ¬ t ≤ u - a := by
            rcases max_cases x₀ (t + a) with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> linarith [hu.1]
          rw [Set.indicator_of_notMem (show u ∉ Set.Ioc lo x from fun h => hulo h.1)]
          simp [F, S_tri, hu.1, hu.2, hnot]
      rw [hinner]
      have hfact : ∫ u in lo..x, (1 : ℝ) / ((u - t) * t) =
          (∫ u in lo..x, (1 : ℝ) / (u - t)) / t := by
        rw [← intervalIntegral.integral_div]
        refine intervalIntegral.integral_congr (fun u _ => ?_); rw [div_div]
      rw [hfact]
      have hshift : ∫ u in lo..x, (1 : ℝ) / (u - t) = ∫ v in (lo - t)..(x - t), (1 : ℝ) / v := by
        simpa using intervalIntegral.integral_comp_sub_right (fun v : ℝ => (1 : ℝ) / v) t (a := lo) (b := x)
      rw [hshift, integral_one_div_eq_log (by linarith [le_max_right x₀ (t + a)]) (by linarith)]
      congr 1
      by_cases htx0 : t ≤ x₀ - a
      · have hlo_eq : lo = x₀ := max_eq_left (by linarith)
        rw [if_pos htx0, hlo_eq,
          ← Real.log_div (div_pos (by linarith) ha).ne' (div_pos (by linarith) ha).ne']
        congr 1; field_simp [ha.ne']
      · have hlo_eq : lo = t + a := max_eq_right (by linarith)
        rw [if_neg htx0, sub_zero, hlo_eq]
        have : t + a - t = a := by ring
        rw [this]
    rw [setIntegral_congr_fun measurableSet_Ioc hsub_t]
    have h1 : IntervalIntegrable (fun t : ℝ => Real.log ((x - t) / a) / t) volume a (x - a) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (ContinuousOn.log ((continuousOn_const.sub continuousOn_id).div_const a) ?_).div
        continuousOn_id ?_
      · intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht; dsimp only [Pi.sub_apply, id_eq]; exact (div_pos (by linarith [ht.2]) ha).ne'
      · intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht; exact (lt_of_lt_of_le ha ht.1).ne'
    have h2 : IntervalIntegrable (fun t : ℝ => Real.log ((x₀ - t) / a) / t) volume a (x₀ - a) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (ContinuousOn.log ((continuousOn_const.sub continuousOn_id).div_const a) ?_).div
        continuousOn_id ?_
      · intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht; dsimp only [Pi.sub_apply, id_eq]; exact (div_pos (by linarith [ht.2]) ha).ne'
      · intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht; exact (lt_of_lt_of_le ha ht.1).ne'
    have hsub_eq : Set.EqOn
        (fun t : ℝ => (if t ≤ x₀ - a then Real.log ((x₀ - t) / a) else 0) / t)
        ((Set.Ioc a (x₀ - a)).indicator (fun t : ℝ => Real.log ((x₀ - t) / a) / t))
        (Set.Ioc a (x - a)) := by
      intro t ht; by_cases htx0 : t ≤ x₀ - a <;> simp [ht.1, htx0]
    have h2_ind' : IntegrableOn
        ((Set.Ioc a (x₀ - a)).indicator (fun t : ℝ => Real.log ((x₀ - t) / a) / t))
        (Set.Ioc a (x - a)) := by
      rw [integrableOn_indicator_iff (s := Set.Ioc a (x₀ - a)) measurableSet_Ioc.nullMeasurableSet,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right (by linarith))]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp h2
    have h2_ind : IntegrableOn (fun t : ℝ => (if t ≤ x₀ - a then Real.log ((x₀ - t) / a) else 0) / t)
        (Set.Ioc a (x - a)) :=
      h2_ind'.congr_fun hsub_eq.symm measurableSet_Ioc
    have haxa : a ≤ x - a := by linarith
    have hax0a : a ≤ x₀ - a := by linarith
    have h1_int : Integrable (fun t : ℝ => Real.log ((x - t) / a) / t) (volume.restrict (Set.Ioc a (x - a))) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le haxa).mp h1
    have h2_int : Integrable (fun t : ℝ => (if t ≤ x₀ - a then Real.log ((x₀ - t) / a) else 0) / t) (volume.restrict (Set.Ioc a (x - a))) := h2_ind
    calc ∫ t in Set.Ioc a (x - a), (Real.log ((x - t) / a) - (if t ≤ x₀ - a then Real.log ((x₀ - t) / a) else 0)) / t
        = ∫ t in Set.Ioc a (x - a), (Real.log ((x - t) / a) / t - (if t ≤ x₀ - a then Real.log ((x₀ - t) / a) else 0) / t) :=
          setIntegral_congr_fun measurableSet_Ioc (fun t _ => sub_div _ _ _)
      _ = (∫ t in Set.Ioc a (x - a), Real.log ((x - t) / a) / t) -
          (∫ t in Set.Ioc a (x - a), (if t ≤ x₀ - a then Real.log ((x₀ - t) / a) else 0) / t) :=
          MeasureTheory.integral_sub h1_int h2_int
      _ = (∫ t in a..(x - a), Real.log ((x - t) / a) / t) -
          (∫ t in a..(x₀ - a), Real.log ((x₀ - t) / a) / t) := by
          rw [intervalIntegral.integral_of_le haxa, intervalIntegral.integral_of_le hax0a,
            setIntegral_congr_fun measurableSet_Ioc hsub_eq,
            setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right (by linarith))]
  rw [← hlhs, ← hswap, hrhs]; ring

/-- Exact FTC integral identity for `kind2Density a c 2` on `[a + c, 2 * c]`. -/
theorem kind2Density_two_sub_eq_integral_hi {a c x₀ x : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hx₀ : a + c ≤ x₀) (hxx : x₀ ≤ x) (hx2c : x ≤ 2 * c) (hx2ac : x ≤ 2 * a + c) :
    kind2Density a c 2 x - kind2Density a c 2 x₀ =
      ∫ u in x₀..x, -Real.log ((u - c) / c) / u := by
  have hc : 0 < c := ha.trans_le hac
  have hrep : ∀ y, a + c ≤ y → y ≤ 2 * c → y ≤ 2 * a + c →
      kind2Density a c 2 y =
        (1 / 2 : ℝ) * (Real.log (c / a) ^ 2 - ∫ t in (y - c)..c, Real.log (c / (y - t)) / t) := by
    intro y hy1 hy2 hy3
    rw [kind2Density_succ_eq_integral ha hac 1 y]
    have hnorm1 : (1 / ((1 + 1 : ℕ) : ℝ)) = (1 / 2 : ℝ) := by norm_num
    rw [hnorm1]; congr 1
    have hyl : a ≤ y - c := by linarith
    have hyr : y - c ≤ c := by linarith
    have hint_d : IntervalIntegrable (fun t : ℝ => kind2Density a c 1 (y - t) / t) volume a c := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hac]
      have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc a c)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      refine Integrable.of_bound
        (((kind2Density_measurable ha 1).comp (measurable_const.sub measurable_id)).div
          measurable_id).aestronglyMeasurable ((Real.log (c / a)) / a) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := ha.trans ht.1
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (kind2Density_nonneg ha 1 _) ht0.le)]
      have hle := kind2Density_le_pow ha hac 1 (y - t)
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hle
      exact (div_le_div_of_nonneg_right hle ht0.le).trans
        (div_le_div_of_nonneg_left (Real.log_nonneg ((one_le_div ha).mpr hac)) ha ht.1.le)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_d.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hac]; exact ⟨hyl, hyr⟩)))
      (hint_d.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le hac]; exact ⟨hyl, hyr⟩)))]
    have h1 : ∫ t in a..(y - c), kind2Density a c 1 (y - t) / t =
        Real.log (c / a) * ∫ t in a..(y - c), (1 : ℝ) / t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le hyl] at ht
      rw [kind2Density_one_eq_const ha hac (by linarith [ht.2]) (by linarith [ht.1])]; ring
    have h2 : ∫ t in (y - c)..c, kind2Density a c 1 (y - t) / t =
        Real.log (c / a) * (∫ t in (y - c)..c, (1 : ℝ) / t) -
        ∫ t in (y - c)..c, Real.log (c / (y - t)) / t := by
      have hint_inv : IntervalIntegrable (fun t : ℝ => Real.log (c / a) * ((1 : ℝ) / t)) volume (y - c) c :=
        ContinuousOn.intervalIntegrable (continuousOn_const.mul
          (continuousOn_const.div continuousOn_id (fun t ht => by
            rw [Set.uIcc_of_le hyr] at ht; exact (by linarith [ht.1] : 0 < t).ne')))
      have hint_lg : IntervalIntegrable (fun t : ℝ => Real.log (c / (y - t)) / t) volume (y - c) c := by
        refine ContinuousOn.intervalIntegrable ?_
        refine (ContinuousOn.log (continuousOn_const.div (continuousOn_const.sub continuousOn_id) ?_) ?_).div
          continuousOn_id ?_
        · intro t ht; rw [Set.uIcc_of_le hyr] at ht; exact (by linarith [ht.2] : 0 < y - t).ne'
        · intro t ht; rw [Set.uIcc_of_le hyr] at ht; dsimp only [Pi.div_apply, Pi.sub_apply, id_eq]; exact (div_pos hc (by linarith [ht.2, hy1, ha])).ne'
        · intro t ht; rw [Set.uIcc_of_le hyr] at ht; exact (by linarith [ht.1] : 0 < t).ne'
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hint_inv hint_lg]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le hyr] at ht
      rw [kind2Density_one_eq_log ha hac (by linarith [ht.2]) (by linarith [ht.1])]
      have hlog_eq : Real.log ((y - t) / a) = Real.log (c / a) - Real.log (c / (y - t)) := by
        rw [← Real.log_div (div_pos hc ha).ne' (div_pos hc (by linarith [ht.2])).ne']
        congr 1; field_simp [hc.ne', ha.ne', (by linarith [ht.2] : y - t ≠ 0)]
      rw [hlog_eq]; ring
    rw [h1, h2]
    have hinv : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / t) volume a c :=
      ContinuousOn.intervalIntegrable (continuousOn_const.div continuousOn_id (fun t ht => by
        rw [Set.uIcc_of_le hac] at ht; exact (lt_of_lt_of_le ha ht.1).ne'))
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hinv.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hac]; exact ⟨hyl, hyr⟩)))
      (hinv.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le hac]; exact ⟨hyl, hyr⟩)))
    rw [integral_one_div_eq_log ha hac] at hadd
    have hmul : Real.log (c / a) * (∫ t in a..(y - c), (1 : ℝ) / t) +
        Real.log (c / a) * (∫ t in (y - c)..c, (1 : ℝ) / t) = Real.log (c / a) ^ 2 := by
      rw [← mul_add, hadd, sq]
    linarith
  rw [hrep x (hx₀.trans hxx) hx2c hx2ac, hrep x₀ hx₀ (hxx.trans hx2c) (hxx.trans hx2ac)]
  -- Use closed lower bound `p.2 - c ≤ p.1` in `S_tri` so `u ≤ t + c` matches `Ioc x₀ (min x (t+c))` cleanly
  set S_tri : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Ioc x₀ x ∧ p.2 - c ≤ p.1 ∧ p.1 ≤ c}
  set F : ℝ × ℝ → ℝ := fun p => if p ∈ S_tri then (1 : ℝ) / ((p.2 - p.1) * p.1) else 0
  have hF_nn : ∀ p, 0 ≤ F p := by
    intro p; simp only [F]; split_ifs with hp
    · exact div_nonneg zero_le_one (mul_nonneg (by linarith [hp.1.1, hp.2.2]) (by linarith [hp.1.1, hp.2.1]))
    · exact le_rfl
  have hS_meas : MeasurableSet S_tri :=
    (measurableSet_Ioc.preimage measurable_snd).inter
      ((measurableSet_le (measurable_snd.sub measurable_const) measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const))
  have hF_int : IntegrableOn F (Set.Ioc (x₀ - c) c ×ˢ Set.Ioc x₀ x) := by
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (x₀ - c) c ×ˢ Set.Ioc x₀ x)) :=
      ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top⟩
    refine Integrable.of_bound
      ((measurable_const.div ((measurable_snd.sub measurable_fst).mul measurable_fst)).ite
        hS_meas measurable_const).aestronglyMeasurable (1 / (a * a)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn p)]
    simp only [F]; split_ifs with hps
    · exact one_div_le_one_div_of_le (mul_pos ha ha)
        (mul_le_mul (by linarith [hps.1.1, hps.2.2]) (by linarith [hps.1.1, hps.2.1]) ha.le
          (by linarith [hps.1.1, hps.2.2]))
    · exact div_nonneg zero_le_one (mul_pos ha ha).le
  have hswap := setIntegral_prod_symm' (s := Set.Ioc (x₀ - c) c) (t := Set.Ioc x₀ x)
    (f := F) hF_int
  have hrhs : ∫ u in Set.Ioc x₀ x, ∫ t in Set.Ioc (x₀ - c) c, F (t, u) =
      2 * ∫ u in x₀..x, -Real.log ((u - c) / c) / u := by
    rw [intervalIntegral.integral_of_le hxx, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
    have huc : u - c ≤ c := by linarith [hu.2]
    have hinner : ∫ t in Set.Ioc (x₀ - c) c, F (t, u) =
        ∫ t in (u - c)..c, (1 : ℝ) / ((u - t) * t) := by
      rw [intervalIntegral.integral_of_le huc]
      conv_rhs => rw [← MeasureTheory.integral_Icc_eq_integral_Ioc]
      rw [← Set.inter_eq_right.mpr (Set.Icc_subset_Ioc_left (by linarith [hu.1] : x₀ - c < u - c)),
        ← setIntegral_indicator measurableSet_Icc]
      refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
      by_cases htu : u - c ≤ t
      · rw [Set.indicator_of_mem (show t ∈ Set.Icc (u - c) c from ⟨htu, ht.2⟩)]
        have hmem : (t, u) ∈ S_tri := ⟨hu, htu, ht.2⟩
        simp only [F, hmem, ↓reduceIte]
      · rw [Set.indicator_of_notMem (show t ∉ Set.Icc (u - c) c from fun h => htu h.1)]
        have hnmem : (t, u) ∉ S_tri := fun h => htu h.2.1
        simp only [F, hnmem, ↓reduceIte]
    rw [hinner, integral_inv_mul_sub (by linarith [hu.1]) huc (by linarith [hu.1])]
    have h1 : u - (u - c) = c := by ring
    have hlg : Real.log (c / (u - c)) = -Real.log ((u - c) / c) := by
      rw [← Real.log_inv, inv_div]
    rw [h1, hlg]; ring
  have hlhs : ∫ t in Set.Ioc (x₀ - c) c, ∫ u in Set.Ioc x₀ x, F (t, u) =
      (∫ t in (x₀ - c)..c, Real.log (c / (x₀ - t)) / t) -
      (∫ t in (x - c)..c, Real.log (c / (x - t)) / t) := by
    have hsub_t : ∀ t ∈ Set.Ioc (x₀ - c) c,
        ∫ u in Set.Ioc x₀ x, F (t, u) =
          (Real.log (c / (x₀ - t)) - (if x - c < t then Real.log (c / (x - t)) else 0)) / t := by
      intro t ht
      set hi : ℝ := min x (t + c)
      have hx0_le : x₀ ≤ hi := le_min hxx (by linarith [ht.1])
      have hinner : ∫ u in Set.Ioc x₀ x, F (t, u) = ∫ u in x₀..hi, (1 : ℝ) / ((u - t) * t) := by
        rw [intervalIntegral.integral_of_le hx0_le,
          ← Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right (min_le_left x (t + c))),
          ← setIntegral_indicator measurableSet_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
        by_cases huhi : u ≤ hi
        · have htu : u - c ≤ t := by linarith [huhi.trans (min_le_right x (t + c))]
          have htu' : u ≤ t + c := by linarith
          rw [Set.indicator_of_mem (show u ∈ Set.Ioc x₀ hi from ⟨hu.1, huhi⟩)]
          simp [F, S_tri, hu.1, hu.2, ht.2, htu, htu']
        · have hnot : ¬ u - c ≤ t := by
            have hlt : min x (t + c) < u := not_le.mp huhi
            rcases min_cases x (t + c) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> linarith [hu.2]
          rw [Set.indicator_of_notMem (show u ∉ Set.Ioc x₀ hi from fun h => huhi h.2)]
          have hnmem : (t, u) ∉ S_tri := fun h => hnot h.2.1
          simp only [F, hnmem, ↓reduceIte]
      rw [hinner]
      have hfact : ∫ u in x₀..hi, (1 : ℝ) / ((u - t) * t) =
          (∫ u in x₀..hi, (1 : ℝ) / (u - t)) / t := by
        rw [← intervalIntegral.integral_div]
        refine intervalIntegral.integral_congr (fun u _ => ?_); rw [div_div]
      rw [hfact]
      have hshift : ∫ u in x₀..hi, (1 : ℝ) / (u - t) = ∫ v in (x₀ - t)..(hi - t), (1 : ℝ) / v := by
        simpa using intervalIntegral.integral_comp_sub_right (fun v : ℝ => (1 : ℝ) / v) t (a := x₀) (b := hi)
      rw [hshift, integral_one_div_eq_log (by linarith [ht.2]) (by linarith)]
      congr 1
      by_cases hxt : x - c < t
      · have hhi_eq : hi = x := min_eq_left (by linarith)
        rw [if_pos hxt, hhi_eq,
          ← Real.log_div (div_pos hc (by linarith [ht.2, hx₀, ha])).ne' (div_pos hc (by linarith [ht.2, hx₀, hxx, ha])).ne']
        congr 1; field_simp [hc.ne', (by linarith [ht.2, hx₀, ha] : x₀ - t ≠ 0), (by linarith [ht.2, hx₀, hxx, ha] : x - t ≠ 0)]
      · have hhi_eq : hi = t + c := min_eq_right (by linarith)
        rw [if_neg hxt, sub_zero, hhi_eq]
        have : t + c - t = c := by ring
        rw [this]
    rw [setIntegral_congr_fun measurableSet_Ioc hsub_t]
    have h1 : IntervalIntegrable (fun t : ℝ => Real.log (c / (x₀ - t)) / t) volume (x₀ - c) c := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (ContinuousOn.log (continuousOn_const.div (continuousOn_const.sub continuousOn_id) ?_) ?_).div
        continuousOn_id ?_
      · intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht; exact (by linarith [ht.2, hx₀, ha] : 0 < x₀ - t).ne'
      · intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht; dsimp only [Pi.div_apply, Pi.sub_apply, id_eq]; exact (div_pos hc (by linarith [ht.2, hx₀, ha])).ne'
      · intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht; exact (by linarith [ht.1, hx₀, ha] : 0 < t).ne'
    have h2 : IntervalIntegrable (fun t : ℝ => Real.log (c / (x - t)) / t) volume (x - c) c := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (ContinuousOn.log (continuousOn_const.div (continuousOn_const.sub continuousOn_id) ?_) ?_).div
        continuousOn_id ?_
      · intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht; exact (by linarith [ht.2, hx₀, hxx, ha] : 0 < x - t).ne'
      · intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht; dsimp only [Pi.div_apply, Pi.sub_apply, id_eq]; exact (div_pos hc (by linarith [ht.2, hx₀, hxx, ha])).ne'
      · intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht; exact (by linarith [ht.1, hx₀, hxx, ha] : 0 < t).ne'
    have hsub_eq : Set.EqOn
        (fun t : ℝ => (if x - c < t then Real.log (c / (x - t)) else 0) / t)
        ((Set.Ioc (x - c) c).indicator (fun t : ℝ => Real.log (c / (x - t)) / t))
        (Set.Ioc (x₀ - c) c) := by
      intro t ht; by_cases hxt : x - c < t <;> simp [ht.2, hxt]
    have h2_ind' : IntegrableOn
        ((Set.Ioc (x - c) c).indicator (fun t : ℝ => Real.log (c / (x - t)) / t))
        (Set.Ioc (x₀ - c) c) := by
      rw [integrableOn_indicator_iff (s := Set.Ioc (x - c) c) measurableSet_Ioc.nullMeasurableSet,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_left (by linarith))]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp h2
    have h2_ind : IntegrableOn (fun t : ℝ => (if x - c < t then Real.log (c / (x - t)) else 0) / t)
        (Set.Ioc (x₀ - c) c) :=
      h2_ind'.congr_fun hsub_eq.symm measurableSet_Ioc
    have hx0c : x₀ - c ≤ c := by linarith
    have hxc : x - c ≤ c := by linarith
    have h1_int : Integrable (fun t : ℝ => Real.log (c / (x₀ - t)) / t) (volume.restrict (Set.Ioc (x₀ - c) c)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx0c).mp h1
    have h2_int : Integrable (fun t : ℝ => (if x - c < t then Real.log (c / (x - t)) else 0) / t) (volume.restrict (Set.Ioc (x₀ - c) c)) := h2_ind
    calc ∫ t in Set.Ioc (x₀ - c) c, (Real.log (c / (x₀ - t)) - (if x - c < t then Real.log (c / (x - t)) else 0)) / t
        = ∫ t in Set.Ioc (x₀ - c) c, (Real.log (c / (x₀ - t)) / t - (if x - c < t then Real.log (c / (x - t)) else 0) / t) :=
          setIntegral_congr_fun measurableSet_Ioc (fun t _ => sub_div _ _ _)
      _ = (∫ t in Set.Ioc (x₀ - c) c, Real.log (c / (x₀ - t)) / t) -
          (∫ t in Set.Ioc (x₀ - c) c, (if x - c < t then Real.log (c / (x - t)) else 0) / t) :=
          MeasureTheory.integral_sub h1_int h2_int
      _ = (∫ t in (x₀ - c)..c, Real.log (c / (x₀ - t)) / t) -
          (∫ t in (x - c)..c, Real.log (c / (x - t)) / t) := by
          rw [intervalIntegral.integral_of_le hx0c, intervalIntegral.integral_of_le hxc,
            setIntegral_congr_fun measurableSet_Ioc hsub_eq,
            setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left (by linarith))]
  have hfub : (∫ t in (x₀ - c)..c, Real.log (c / (x₀ - t)) / t) -
      (∫ t in (x - c)..c, Real.log (c / (x - t)) / t) =
      2 * ∫ u in x₀..x, -Real.log ((u - c) / c) / u := by
    rw [← hlhs, ← hswap, hrhs]
  linarith

/-- Exact FTC integral identity for `kind2Density a c 3` on `[3 * a, 2 * a + c]`:
`f_3(x) = ∫ u in (3 * a)..x, f_2(u - a) / u`, hence `f_3(x) - f_3(x₀) = ∫ u in x₀..x, f_2(u - a) / u`. -/
theorem kind2Density_three_eq_integral {a c x : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (h3a : 3 * a ≤ x) (hx2ac : x ≤ 2 * a + c) :
    kind2Density a c 3 x = ∫ u in (3 * a)..x, kind2Density a c 2 (u - a) / u := by
  have hrep3 : kind2Density a c 3 x =
      (1 / 3 : ℝ) * ∫ t in a..(x - 2 * a), kind2Density a c 2 (x - t) / t := by
    rw [kind2Density_succ_eq_integral ha hac 2 x]
    have hnorm3 : (1 / ((2 + 1 : ℕ) : ℝ)) = (1 / 3 : ℝ) := by norm_num
    rw [hnorm3]; congr 1
    have hyl : a ≤ x - 2 * a := by linarith
    have hyr : x - 2 * a ≤ c := by linarith
    have hint_d : IntervalIntegrable (fun t : ℝ => kind2Density a c 2 (x - t) / t) volume a c := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hac]
      have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc a c)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      refine Integrable.of_bound
        (((kind2Density_measurable ha 2).comp (measurable_const.sub measurable_id)).div
          measurable_id).aestronglyMeasurable
        (((Real.log (c / a)) ^ 2 / (Nat.factorial 2 : ℝ)) / a) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := ha.trans ht.1
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (kind2Density_nonneg ha 2 _) ht0.le)]
      exact (div_le_div_of_nonneg_right (kind2Density_le_pow ha hac 2 _) ht0.le).trans
        (div_le_div_of_nonneg_left
          (div_nonneg (pow_nonneg (Real.log_nonneg ((one_le_div ha).mpr hac)) 2) (Nat.cast_nonneg _))
          ha ht.1.le)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_d.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hac]; exact ⟨hyl, hyr⟩)))
      (hint_d.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le hac]; exact ⟨hyl, hyr⟩)))]
    have h2 : ∫ t in (x - 2 * a)..c, kind2Density a c 2 (x - t) / t = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
      · simp
      · filter_upwards with t ht
        rw [Set.uIoc_of_le hyr] at ht
        rw [kind2Density_eq_zero_of_le ha hac 2 (by push_cast; linarith [ht.1]), zero_div]
    rw [h2, add_zero]
  rw [hrep3]
  -- Rewrite `f_2(x - t) = ∫ v in (2*a)..(x - t), log((v - a)/a)/v`, shift `u = v + t`, and swap integrals!
  have hf2_eq : ∀ y, 2 * a ≤ y → y ≤ a + c →
      kind2Density a c 2 y = ∫ v in (2 * a)..y, Real.log ((v - a) / a) / v := by
    intro y hy1 hy2
    have h := kind2Density_two_sub_eq_integral_lo ha hac le_rfl hy1 hy2
    rw [kind2Density_eq_zero_of_le ha hac 2 (x := 2 * a) (by push_cast; linarith), sub_zero] at h
    exact h
  set S_tri : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Ioc (3 * a) x ∧ p.1 ∈ Set.Ioc a (p.2 - 2 * a)}
  set F : ℝ × ℝ → ℝ := fun p =>
    if p ∈ S_tri then Real.log ((p.2 - p.1 - a) / a) / ((p.2 - p.1) * p.1) else 0
  have hF_nn : ∀ p, 0 ≤ F p := by
    intro p; simp only [F]; split_ifs with hp
    · exact div_nonneg (Real.log_nonneg ((one_le_div ha).mpr (by linarith [hp.2.2])))
        (mul_nonneg (by linarith [hp.2.2]) (ha.trans hp.2.1).le)
    · exact le_rfl
  have hS_meas : MeasurableSet S_tri :=
    (measurableSet_Ioc.preimage measurable_snd).inter
      (MeasurableSet.inter (measurableSet_Ioi.preimage measurable_fst)
        (measurableSet_le measurable_fst (measurable_snd.sub measurable_const)))
  have hF_int : IntegrableOn F (Set.Ioc a (x - 2 * a) ×ˢ Set.Ioc (3 * a) x) := by
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc a (x - 2 * a) ×ˢ Set.Ioc (3 * a) x)) :=
      ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top⟩
    refine Integrable.of_bound
      ((((Real.measurable_log.comp (((measurable_snd.sub measurable_fst).sub measurable_const).div_const a)).div
        ((measurable_snd.sub measurable_fst).mul measurable_fst)).ite hS_meas measurable_const)).aestronglyMeasurable
      (Real.log (c / a) / (2 * a * a)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn p)]
    simp only [F]; split_ifs with hps
    · have hlg : Real.log ((p.2 - p.1 - a) / a) ≤ Real.log (c / a) :=
        Real.log_le_log (div_pos (by linarith [hps.2.2]) ha)
          (div_le_div_of_nonneg_right (by linarith [hps.1.2, hps.2.1]) ha.le)
      exact (div_le_div_of_nonneg_right hlg (mul_nonneg (by linarith [hps.2.2]) (ha.trans hps.2.1).le)).trans
        (div_le_div_of_nonneg_left (Real.log_nonneg ((one_le_div ha).mpr hac)) (by positivity)
          (mul_le_mul (by linarith [hps.2.2]) hps.2.1.le ha.le (by linarith [hps.2.2])))
    · exact div_nonneg (Real.log_nonneg ((one_le_div ha).mpr hac)) (by positivity)
  have hswap := setIntegral_prod_symm' (s := Set.Ioc a (x - 2 * a))
    (t := Set.Ioc (3 * a) x) (f := F) hF_int
  have hlhs : ∫ t in Set.Ioc a (x - 2 * a), ∫ u in Set.Ioc (3 * a) x, F (t, u) =
      ∫ t in a..(x - 2 * a), kind2Density a c 2 (x - t) / t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    have hinner : ∫ u in Set.Ioc (3 * a) x, F (t, u) =
        (∫ u in (t + 2 * a)..x, Real.log ((u - t - a) / a) / (u - t)) / t := by
      rw [intervalIntegral.integral_of_le (by linarith [ht.2]),
        ← Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left (by linarith [ht.1] : 3 * a ≤ t + 2 * a)),
        ← setIntegral_indicator measurableSet_Ioc, ← integral_div]
      refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
      by_cases htu : t + 2 * a < u
      · have hle : t ≤ u - 2 * a := by linarith
        rw [Set.indicator_of_mem (show u ∈ Set.Ioc (t + 2 * a) x from ⟨htu, hu.2⟩)]
        simp [F, S_tri, hu.1, hu.2, ht.1, hle]
        rw [div_div]
      · rw [Set.indicator_of_notMem (show u ∉ Set.Ioc (t + 2 * a) x from fun h => htu h.1)]
        by_cases heq : t = u - 2 * a
        · subst heq
          have h0 : Real.log ((u - (u - 2 * a) - a) / a) = 0 := by
            have : (u - (u - 2 * a) - a) / a = 1 := by field_simp [ha.ne']; ring
            rw [this, Real.log_one]
          simp only [F, S_tri, Set.mem_setOf_eq]
          split_ifs
          · rw [h0, zero_div, zero_div]
          · rw [zero_div]
        · have hnot' : ¬ t ≤ u - 2 * a := by
            push_neg; exact lt_of_le_of_ne (by linarith) (Ne.symm heq)
          simp [F, S_tri, hu.1, hu.2, hnot']
    rw [hinner, hf2_eq (x - t) (by linarith [ht.2]) (by linarith [ht.1])]
    congr 1
    have hshift := intervalIntegral.integral_comp_sub_right
      (fun v : ℝ => Real.log ((v - a) / a) / v) t (a := t + 2 * a) (b := x)
    have h1 : t + 2 * a - t = 2 * a := by ring
    rw [h1] at hshift
    exact hshift
  have hrhs : ∫ u in Set.Ioc (3 * a) x, ∫ t in Set.Ioc a (x - 2 * a), F (t, u) =
      3 * ∫ u in (3 * a)..x, kind2Density a c 2 (u - a) / u := by
    rw [intervalIntegral.integral_of_le h3a, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
    have hu0 : 0 < u := by linarith [hu.1]
    have hau : a ≤ u - 2 * a := by linarith [hu.1]
    have hinner : ∫ t in Set.Ioc a (x - 2 * a), F (t, u) =
        ∫ t in a..(u - 2 * a), Real.log ((u - t - a) / a) / ((u - t) * t) := by
      rw [intervalIntegral.integral_of_le hau,
        ← Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right (by linarith [hu.2] : u - 2 * a ≤ x - 2 * a)),
        ← setIntegral_indicator measurableSet_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
      by_cases htu : t ≤ u - 2 * a <;> simp [F, S_tri, hu.1, hu.2, ht.1, htu]
    rw [hinner]
    have hint1 : IntervalIntegrable (fun t : ℝ => Real.log ((u - t - a) / a) / t) volume a (u - 2 * a) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (ContinuousOn.log (((continuousOn_const.sub continuousOn_id).sub continuousOn_const).div_const a) ?_).div
        continuousOn_id ?_
      · intro t ht; rw [Set.uIcc_of_le hau] at ht; dsimp only [Pi.sub_apply, id_eq]; exact (div_pos (by linarith [ht.2]) ha).ne'
      · intro t ht; rw [Set.uIcc_of_le hau] at ht; exact (lt_of_lt_of_le ha ht.1).ne'
    have hint2 : IntervalIntegrable (fun t : ℝ => Real.log ((u - t - a) / a) / (u - t)) volume a (u - 2 * a) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (ContinuousOn.log (((continuousOn_const.sub continuousOn_id).sub continuousOn_const).div_const a) ?_).div
        (continuousOn_const.sub continuousOn_id) ?_
      · intro t ht; rw [Set.uIcc_of_le hau] at ht; dsimp only [Pi.sub_apply, id_eq]; exact (div_pos (by linarith [ht.2]) ha).ne'
      · intro t ht; rw [Set.uIcc_of_le hau] at ht; exact (by linarith [ht.2] : 0 < u - t).ne'
    have hpf : ∫ t in a..(u - 2 * a), Real.log ((u - t - a) / a) / ((u - t) * t) =
        ((∫ t in a..(u - 2 * a), Real.log ((u - t - a) / a) / t) +
         (∫ t in a..(u - 2 * a), Real.log ((u - t - a) / a) / (u - t))) / u := by
      rw [← intervalIntegral.integral_add hint1 hint2, ← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [Set.uIcc_of_le hau] at ht
      have ht0 : t ≠ 0 := (lt_of_lt_of_le ha ht.1).ne'
      have hut0 : u - t ≠ 0 := (by linarith [ht.2] : 0 < u - t).ne'
      field_simp [hu0.ne', ht0, hut0]; ring
    rw [hpf]
    -- Term 1: `∫ t in a..(u - 2*a), log((u - a - t)/a) / t = 2 * f_2(u - a)`
    have hterm1 : ∫ t in a..(u - 2 * a), Real.log ((u - t - a) / a) / t =
        2 * kind2Density a c 2 (u - a) := by
      have h2eq := kind2Density_succ_eq_integral ha hac 1 (u - a)
      have hnorm1 : (1 / ((1 + 1 : ℕ) : ℝ)) = (1 / 2 : ℝ) := by norm_num
      rw [hnorm1] at h2eq
      have hyl : a ≤ u - a - a := by linarith [hu.1]
      have hyr : u - a - a ≤ c := by linarith [hu.2]
      have hint_d : IntervalIntegrable (fun t : ℝ => kind2Density a c 1 (u - a - t) / t) volume a c := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hac]
        have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc a c)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
        refine Integrable.of_bound
          (((kind2Density_measurable ha 1).comp (measurable_const.sub measurable_id)).div
            measurable_id).aestronglyMeasurable ((Real.log (c / a)) / a) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht0 : 0 < t := ha.trans ht.1
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (kind2Density_nonneg ha 1 _) ht0.le)]
        have hle := kind2Density_le_pow ha hac 1 (u - a - t)
        simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hle
        exact (div_le_div_of_nonneg_right hle ht0.le).trans
          (div_le_div_of_nonneg_left (Real.log_nonneg ((one_le_div ha).mpr hac)) ha ht.1.le)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_d.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hac]; exact ⟨hyl, hyr⟩)))
        (hint_d.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le hac]; exact ⟨hyl, hyr⟩)))] at h2eq
      have hzero : ∫ t in (u - a - a)..c, kind2Density a c 1 (u - a - t) / t = 0 := by
        rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
        · simp
        · filter_upwards with t ht
          rw [Set.uIoc_of_le hyr] at ht
          rw [kind2Density_eq_zero_of_le ha hac 1 (by push_cast; linarith [ht.1]), zero_div]
      rw [hzero, add_zero] at h2eq
      have hcongr : ∫ t in a..(u - a - a), kind2Density a c 1 (u - a - t) / t =
          ∫ t in a..(u - 2 * a), Real.log ((u - t - a) / a) / t := by
        have hlim : u - a - a = u - 2 * a := by ring
        rw [hlim]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with t ht
        rw [Set.uIoc_of_le hau] at ht
        rw [kind2Density_one_eq_log ha hac (by linarith [ht.2]) (by linarith [ht.1, hu.2])]
        congr 2; ring
      rw [hcongr] at h2eq; linarith
    -- Term 2: `∫ t in a..(u - 2*a), log((u - t - a)/a) / (u - t) = f_2(u - a)` by `s = u - t`
    have hterm2 : ∫ t in a..(u - 2 * a), Real.log ((u - t - a) / a) / (u - t) =
        kind2Density a c 2 (u - a) := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun s : ℝ => Real.log ((s - a) / a) / s) u (a := a) (b := u - 2 * a)
      have h1 : u - (u - 2 * a) = 2 * a := by ring
      rw [h1] at hsub
      rw [hsub, hf2_eq (u - a) (by linarith [hu.1]) (by linarith [hu.2])]
    rw [hterm1, hterm2]; ring
  rw [← hlhs, ← hswap, hrhs]; ring

/-- FTC difference identity for `kind2Density a c 3` on `[3 * a, 2 * a + c]`. -/
theorem kind2Density_three_sub_eq_integral {a c x₀ x : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hx₀ : 3 * a ≤ x₀) (hxx : x₀ ≤ x) (hx2ac : x ≤ 2 * a + c) :
    kind2Density a c 3 x - kind2Density a c 3 x₀ =
      ∫ u in x₀..x, kind2Density a c 2 (u - a) / u := by
  rw [kind2Density_three_eq_integral ha hac (hx₀.trans hxx) hx2ac,
    kind2Density_three_eq_integral ha hac hx₀ (hxx.trans hx2ac)]
  have hint : IntervalIntegrable (fun u : ℝ => kind2Density a c 2 (u - a) / u) volume (3 * a) x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hx₀.trans hxx)]
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (3 * a) x)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    refine Integrable.of_bound
      (((kind2Density_measurable ha 2).comp (measurable_id.sub measurable_const)).div
        measurable_id).aestronglyMeasurable
      (((Real.log (c / a)) ^ 2 / (Nat.factorial 2 : ℝ)) / (3 * a)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := by linarith [hu.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (kind2Density_nonneg ha 2 _) hu0.le)]
    exact (div_le_div_of_nonneg_right (kind2Density_le_pow ha hac 2 _) hu0.le).trans
      (div_le_div_of_nonneg_left
        (div_nonneg (pow_nonneg (Real.log_nonneg ((one_le_div ha).mpr hac)) 2) (Nat.cast_nonneg _))
        (by positivity) hu.1.le)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le (hx₀.trans hxx)]; exact ⟨hx₀, hxx⟩)))
    (hint.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le (hx₀.trans hxx)]; exact ⟨hx₀, hxx⟩)))
  linarith

end DensityEnclosuresJ5J6

section ShellMomBlkAndHhiWrappers

/-- Computable `ShellMomBlk2` constructor from `certifyCellBlockFromPoly2`. -/
def buildShellMomBlk2 (a b jc W P Dp : ℕ) (scaleDiv4B : IBox2)
    (avgPolyB pows : List IBox2) (errTot : ℤ) : ShellMomBlk2 :=
  let prodPolyB := polyScale2 scaleDiv4B (polyMul2 (profSqPoly2 jc W Dp) avgPolyB)
  let moms := momsFromPoly2 prodPolyB pows P errTot
  { a := a, b := b, jc := jc, W := W, moms := moms, l1Hi := max 0 (moms.getD 0 (IBox2.ofInt 0)).hi }

/-- Computable single-cell `ShellMomBlk2` constructor for boundary cells straddling a piece endpoint. -/
def buildSingleCellBlk2 (j P : ℕ) (gBox : IBox2) : ShellMomBlk2 :=
  { a := j, b := j + 1, jc := j, W := 1,
    moms := gBox :: List.replicate (P - 1) (IBox2.ofInt 0), l1Hi := max 0 gBox.hi }

/-- Soundness of `buildShellMomBlk2` directly supplying all hypotheses of `mem_evalShellGen2`. -/
theorem mem_buildShellMomBlk2 {a b jc W P Dp : ℕ}
    (hW : 0 < W) (hP : 0 < P) (hb : b ≤ 87234)
    (hdist : ∀ j ∈ Finset.Ico a b, |(j : ℝ) - (jc : ℝ)| ≤ (W : ℝ))
    (hr2 : (907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) /
      (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ)) < 1)
    {scale : ℝ} (hscale_nn : 0 ≤ scale) {scaleDiv4B : IBox2} (hscaleB : scaleDiv4B.mem (scale / 4))
    {avg : ℕ → ℝ} (havg_nn : ∀ j ∈ Finset.Ico a b, 0 ≤ avg j)
    {avgPoly : List ℝ} {avgPolyB : List IBox2}
    (havg_pos : 0 < avgPolyB.length) (havg_mem : PolyMem2 avgPolyB avgPoly)
    {M_poly δ_avg : ℝ} (hM_poly : ∀ j ∈ Finset.Ico a b,
      |evalPoly avgPoly (((j : ℝ) - (jc : ℝ)) / (W : ℝ))| ≤ M_poly)
    (hδ_avg : ∀ j ∈ Finset.Ico a b,
      |avg j - evalPoly avgPoly (((j : ℝ) - (jc : ℝ)) / (W : ℝ))| ≤ δ_avg)
    {pows : List IBox2}
    (hpows_len : P + (Dp + avgPolyB.length) ≤ pows.length)
    (hpows : ∀ q (hq : q < P + (Dp + avgPolyB.length)),
      (pows[q]'(by omega)).mem
        (∑ j ∈ Finset.Ico a b, (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ q))
    {errTot : ℤ}
    (herrTot : ((b - a : ℕ) : ℝ) *
      ((scale / 4) * (4 * ((trialMesh : ℝ) / (cNorm : ℝ)) * δ_avg +
        profSqErrBound jc W Dp * M_poly)) ≤ (errTot : ℝ) / (iScale2 : ℝ)) :
    let blk := buildShellMomBlk2 a b jc W P Dp scaleDiv4B avgPolyB pows errTot
    let g : ℕ → ℝ := fun j => scale * ((trialMesh : ℝ) / (cNorm : ℝ)) *
      (trialProfileValue j : ℝ) ^ 2 * avg j
    blk.moms.length = P ∧
    (∀ p (hp : p < blk.moms.length),
      (blk.moms[p]'hp).mem (∑ j ∈ Finset.Ico blk.a blk.b, g j * (((j : ℝ) - (blk.jc : ℝ)) / (blk.W : ℝ)) ^ p)) ∧
    ∑ j ∈ Finset.Ico blk.a blk.b, |g j| ≤ (blk.l1Hi : ℝ) / (iScale2 : ℝ) := by
  intro blk g
  obtain ⟨hlen, hmoms⟩ := certifyCellBlockFromPoly2 hW hb hdist hr2 hscale_nn hscaleB
    havg_pos havg_mem hM_poly hδ_avg hpows_len hpows herrTot
  have hlen' : blk.moms.length = P := hlen
  refine ⟨hlen', fun p hp => hmoms p (by omega), ?_⟩
  have hg_nn : ∀ j ∈ Finset.Ico a b, 0 ≤ g j := by
    intro j hj
    exact mul_nonneg (mul_nonneg (mul_nonneg hscale_nn (div_nonneg trialMesh_pos.le cNorm_pos.le))
      (sq_nonneg _)) (havg_nn j hj)
  have h0 : (blk.moms[0]'(by rw [hlen']; exact hP)).mem
      (∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ 0) := hmoms 0 hP
  refine l1_le_of_nonneg_mom0 hg_nn h0 ?_
  show (blk.moms[0]'(by rw [hlen']; exact hP)).hi ≤ max 0 (blk.moms.getD 0 (IBox2.ofInt 0)).hi
  rw [List.getD_eq_getElem _ _ (by rw [hlen']; exact hP)]
  exact le_max_right (0 : ℤ) _

/-- Soundness of `buildSingleCellBlk2` for a single boundary cell `[j, j + 1)`. -/
theorem mem_buildSingleCellBlk2 {j P : ℕ} (hP : 1 ≤ P) {g : ℕ → ℝ} {gBox : IBox2}
    (hg_nn : 0 ≤ g j) (hg_mem : gBox.mem (g j)) :
    let blk := buildSingleCellBlk2 j P gBox
    blk.moms.length = P ∧
    (∀ p (hp : p < blk.moms.length),
      (blk.moms[p]'hp).mem (∑ k ∈ Finset.Ico blk.a blk.b, g k * (((k : ℝ) - (blk.jc : ℝ)) / (blk.W : ℝ)) ^ p)) ∧
    ∑ k ∈ Finset.Ico blk.a blk.b, |g k| ≤ (blk.l1Hi : ℝ) / (iScale2 : ℝ) := by
  intro blk
  refine ⟨by simp [blk, buildSingleCellBlk2]; omega, fun p hp => ?_, ?_⟩
  · cases p with
    | zero => simpa [blk, buildSingleCellBlk2, Nat.Ico_succ_singleton] using hg_mem
    | succ p' =>
        simp only [blk, buildSingleCellBlk2, List.getElem_cons_succ, List.getElem_replicate,
          Nat.Ico_succ_singleton, Finset.sum_singleton, sub_self, zero_div,
          zero_pow (Nat.succ_ne_zero p'), mul_zero]
        simpa using IBox2.mem_ofInt 0
  · simp only [blk, buildSingleCellBlk2, Nat.Ico_succ_singleton, Finset.sum_singleton,
      abs_of_nonneg hg_nn]
    exact hg_mem.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right (0 : ℤ) gBox.hi)) iScale2_pos.le)

end ShellMomBlkAndHhiWrappers

section CMatSubAndDampedAbelWrappers

/-- Check `evalG s₁ s₂ ⊆ cmatGet2 targetMat s₁ s₂` across all 121 pairs `(s₁, s₂)`. -/
def cmatMatSub (evalG : Fin 11 → Fin 11 → CBox2) (targetMat : List (List CBox2)) : Bool :=
  (List.finRange 11).all fun s₁ =>
    (List.finRange 11).all fun s₂ =>
      cbox2Sub (evalG s₁ s₂) (cmatGet2 targetMat s₁ s₂)

/-- Soundness of `cmatMatSub`. -/
theorem mem_cmatGet2_of_sub {evalG : Fin 11 → Fin 11 → CBox2}
    {targetMat : List (List CBox2)} {G_real : Fin 11 → Fin 11 → ℂ}
    (heval : ∀ s₁ s₂ : Fin 11, (evalG s₁ s₂).mem (G_real s₁ s₂))
    (hsub : cmatMatSub evalG targetMat = true) :
    ∀ s₁ s₂ : Fin 11, (cmatGet2 targetMat s₁ s₂).mem (G_real s₁ s₂) := by
  intro s₁ s₂
  unfold cmatMatSub at hsub
  have h1 := List.all_eq_true.mp hsub s₁ (List.mem_finRange s₁)
  have h2 := List.all_eq_true.mp h1 s₂ (List.mem_finRange s₂)
  exact CBox2.mem_of_sub h2 (heval s₁ s₂)

/-- Check `cmatMatSub` across a contiguous batch of frequency indices `[start, start + count)`. -/
def checkFreqBatchSub (evalAtM : ℕ → Fin 11 → Fin 11 → CBox2)
    (freqG : List (ℕ × List (List CBox2))) (start count : ℕ) : Bool :=
  (List.range count).all fun k =>
    let m := start + k
    match freqG.getD m (m, []) with
    | (m', mat) => decide (m' = m) && cmatMatSub (evalAtM m) mat

/-- Soundness of `checkFreqBatchSub`: certifies `hG` on every entry at index `m ∈ [start, start + count)`. -/
theorem mem_freqBatch_of_sub {evalAtM : ℕ → Fin 11 → Fin 11 → CBox2}
    {freqG : List (ℕ × List (List CBox2))} {start count : ℕ}
    {G_real : ℕ → Fin 11 → Fin 11 → ℂ}
    (heval : ∀ m, start ≤ m → m < start + count → ∀ s₁ s₂ : Fin 11,
      (evalAtM m s₁ s₂).mem (G_real m s₁ s₂))
    (hchk : checkFreqBatchSub evalAtM freqG start count = true) :
    ∀ m (hm : m < freqG.length), start ≤ m → m < start + count →
      let entry := freqG[m]'hm
      entry.1 = m ∧ ∀ s₁ s₂ : Fin 11, (cmatGet2 entry.2 s₁ s₂).mem (G_real m s₁ s₂) := by
  intro m hm hlo hhi
  unfold checkFreqBatchSub at hchk
  have hk := List.all_eq_true.mp hchk (m - start) (List.mem_range.mpr (by omega))
  have hm_eq : start + (m - start) = m := by omega
  dsimp only at hk
  rw [hm_eq, List.getD_eq_getElem _ _ hm] at hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  exact ⟨hk.1, mem_cmatGet2_of_sub (heval m hlo hhi) hk.2⟩

/-- Per-exponent (`e < 13`) Jet11 Abel tail bound for a single `kind = 1` bin (`j = 5`). -/
def evalInner2Kind1BinTVPerExp2 (c00 c10 c01 c11 : List IBox2) (s₁ s₂ : Fin 11) : IBox2 :=
  let es := expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)
  es.foldl (fun acc p =>
    let xs := List.replicate (39 - p.2.length) 0 ++ p.2
    let j11 : IBox2 × IBox2 × IBox2 × IBox2 := xs.foldl (fun st e =>
      let a00 := c00.getD e (IBox2.ofInt 0)
      let a10 := c10.getD e (IBox2.ofInt 0)
      let a01 := c01.getD e (IBox2.ofInt 0)
      let a11 := c11.getD e (IBox2.ofInt 0)
      let b00 := st.1.mulFast a00
      let b10 := (st.1.mulFast a10).add (st.2.1.mulFast a00)
      let b01 := (st.1.mulFast a01).add (st.2.2.1.mulFast a00)
      let b11 := (((st.1.mulFast a11).add (st.2.1.mulFast a01)).add
        (st.2.2.1.mulFast a10)).add (st.2.2.2.mulFast a00)
      (b00, b10, b01, b11)) (IBox2.ofInt 1, IBox2.ofInt 0, IBox2.ofInt 0, IBox2.ofInt 0)
    acc.add ((IBox2.ofInt (p.1 : ℤ)).mulFast j11.2.2.2)) (IBox2.ofInt 0)

/-- Compute `C_tail` for any per-pair `IBox2` bound `cG : Fin 11 → Fin 11 → IBox2` against
`inner2RadL1Mat sigRadNum sigRadDen`. -/
def evalInner2CTailOfCG2 (sigRadNum sigRadDen : ℤ) (cG : Fin 11 → Fin 11 → IBox2) : IBox2 :=
  let l1 := inner2RadL1Mat sigRadNum sigRadDen
  (List.finRange 11).foldl (fun acc₁ s₁ =>
    (List.finRange 11).foldl (fun acc₂ s₂ =>
      acc₂.add ((imatGet2 l1 s₁ s₂).mulFast (cG s₁ s₂))) acc₁) (IBox2.ofInt 0)

/-- Damped Abel tail theorem for `inner2_abel_tail_39_sound` with `σ_abel = 0`:
if `‖genPoly D (S s₁ s₂) (exp(-σ) * ω^m)‖ ≤ C_G s₁ s₂ / ‖1 - ω^m‖^39` for all `m ∈ [K_freq, 4*K_oct]`,
then a single `IBox2` check with `σ_abel = 0` (no `exp(39*σ/2)` blowup) certifies `hhi`. -/
theorem inner2_abel_tail_39_damped_sound {K_oct K_freq D : ℕ}
    (hK_oct : 0 < K_oct) (hK1 : 1 ≤ K_freq) (hKH : K_freq ≤ 4 * K_oct)
    {σ prefVal : ℝ} (hpref_nn : 0 ≤ prefVal)
    {sigRadNum sigRadDen : ℤ} (hden : 0 < sigRadDen) (hsig_nn : 0 ≤ sigRadNum)
    (S : Fin 11 → Fin 11 → ℕ → ℝ)
    (C_G : Fin 11 → Fin 11 → ℝ) (hCG_nn : ∀ s₁ s₂, 0 ≤ C_G s₁ s₂)
    (hG_abel : ∀ (m : ℕ), K_freq ≤ m → m ≤ 4 * K_oct → ∀ s₁ s₂ : Fin 11,
      let z := Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m
      ‖genPoly D (S s₁ s₂) z‖ ≤ C_G s₁ s₂ / ‖(1 : ℂ) - rootOfUnity (8 * K_oct) ^ m‖ ^ 39)
    {C_tail : ℝ}
    (hC_tail : ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
      (((imatGet2 (inner2RadL1Mat sigRadNum sigRadDen) s₁ s₂).hi : ℝ) / (iScale2 : ℝ)) *
        C_G s₁ s₂ ≤ C_tail)
    {hiScaled : ℤ}
    (hhi_check :
      2 * prefVal * C_tail * Real.exp (39 * (0 : ℝ) / 2) *
        ((((8 * K_oct : ℕ) : ℝ) / (6 * (K_freq : ℝ))) ^ 39 * (1 + (K_freq : ℝ) / 38) +
          ((4 * K_oct : ℕ) : ℝ)) ≤ (hiScaled : ℝ) / (iScale2 : ℝ)) :
    2 * ∑ m ∈ Finset.Ico K_freq (4 * K_oct),
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            ((prefVal * Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) *
          genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m)‖ +
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            ((prefVal * Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ (4 * K_oct)) *
          genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ (4 * K_oct))‖ ≤
        (hiScaled : ℝ) / (iScale2 : ℝ) := by
  set S_d : Fin 11 → Fin 11 → ℕ → ℝ := fun s₁ s₂ j => S s₁ s₂ j * Real.exp (-σ * (j : ℝ))
  have hgen_eq : ∀ s₁ s₂ m,
      genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m) =
        genPoly D (S_d s₁ s₂) (Complex.exp (-((0 : ℝ) : ℂ)) * rootOfUnity (8 * K_oct) ^ m) := by
    intro s₁ s₂ m
    simp only [Complex.ofReal_zero, neg_zero, Complex.exp_zero, one_mul]
    unfold genPoly S_d
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_pow, ← Complex.exp_nat_mul]
    have hre : ((Real.exp (-σ * (j : ℝ)) : ℝ) : ℂ) = Complex.exp (((j : ℕ) : ℂ) * (-(σ : ℂ))) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [Complex.ofReal_mul, hre]; ring
  have hmain := inner2_abel_tail_39_sound (D := D) hK_oct hK1 hKH hpref_nn hden hsig_nn S_d C_G hCG_nn
    (fun m hmK hmH s₁ s₂ => by
      have h1 := hG_abel m hmK hmH s₁ s₂
      dsimp only at h1 ⊢
      rw [hgen_eq s₁ s₂ m] at h1
      simpa only [Complex.ofReal_zero, neg_zero, Complex.exp_zero, one_mul] using h1)
    hC_tail hhi_check
  simpa only [← hgen_eq] using hmain

/-- Total variation of a nonnegative antitone sequence on `Finset.range (N + 1)` is `2 * a 0`. -/
lemma tv_nonneg_antitone_le {N : ℕ} {a : ℕ → ℝ}
    (hnn : ∀ j ≤ N, 0 ≤ a j) (hanti : ∀ j < N, a (j + 1) ≤ a j) :
    |a 0| + |a N| + ∑ j ∈ Finset.range N, |a (j + 1) - a j| ≤ 2 * a 0 := by
  have hsum : ∑ j ∈ Finset.range N, |a (j + 1) - a j| = a 0 - a N := by
    have hterm : ∀ j ∈ Finset.range N, |a (j + 1) - a j| = a j - a (j + 1) := by
      intro j hj
      have hjN : j < N := Finset.mem_range.mp hj
      rw [abs_of_nonpos (sub_nonpos.mpr (hanti j hjN))]; ring
    rw [Finset.sum_congr rfl hterm]
    induction N with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih (fun j hj => hnn j (by omega)) (fun j hj => hanti j (by omega))
          (fun j hj => hterm j (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)))]
        ring
  rw [hsum, abs_of_nonneg (hnn 0 (Nat.zero_le _)), abs_of_nonneg (hnn N le_rfl)]
  linarith

end CMatSubAndDampedAbelWrappers

end PrimeGap186
