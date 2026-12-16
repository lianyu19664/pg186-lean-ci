import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsVolterraEval
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJPolyEngine

open scoped BigOperators ENNReal NNReal
open Real MeasureTheory Set

namespace PrimeGap186

section CapMonotonicity

private lemma measurableSet_cap_cell (c : ℝ) (n : ℕ) :
    MeasurableSet {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n} :=
  MeasurableSet.inter
    (measurableSet_eq_fun ((Measure.measurable_coe measurableSet_Ioi).comp measurable_subtype_coe) measurable_const)
    (measurableSet_eq_fun measurable_trialCellIndex measurable_const)

private lemma unweightedCount_Ioi_le_ennreal {a : ℝ} (ha : 0 < a) (X : FiniteMeasure ℝ) :
    unweightedCount X (Set.Ioi a) ≤ ENNReal.ofReal a⁻¹ * (X : Measure ℝ) Set.univ := by
  unfold unweightedCount
  rw [withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have hle : ∀ t ∈ Set.Ioi a ∩ Set.Ioi (0 : ℝ), ENNReal.ofReal t⁻¹ ≤ ENNReal.ofReal a⁻¹ := by
    intro t ht
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ ha ht.1.le)
  calc ∫⁻ t in Set.Ioi a ∩ Set.Ioi (0 : ℝ), ENNReal.ofReal t⁻¹ ∂(X : Measure ℝ)
      ≤ ∫⁻ _ in Set.Ioi a ∩ Set.Ioi (0 : ℝ), ENNReal.ofReal a⁻¹ ∂(X : Measure ℝ) :=
        setLIntegral_mono' (measurableSet_Ioi.inter measurableSet_Ioi) hle
    _ = ENNReal.ofReal a⁻¹ * (X : Measure ℝ) (Set.Ioi a ∩ Set.Ioi (0 : ℝ)) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal a⁻¹ * (X : Measure ℝ) Set.univ :=
        mul_le_mul_of_nonneg_left (measure_mono (Set.subset_univ _)) zero_le

private lemma unweightedCount_Ioi_le_div {a : ℝ} (ha : 0 < a) (X : FiniteMeasure ℝ) :
    (unweightedCount X).real (Set.Ioi a) ≤ (X.mass : ℝ) / a := by
  have hle := unweightedCount_Ioi_le_ennreal ha X
  have hfin : ENNReal.ofReal a⁻¹ * (X : Measure ℝ) Set.univ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have htr : (unweightedCount X (Set.Ioi a)).toReal ≤
      (ENNReal.ofReal a⁻¹ * (X : Measure ℝ) Set.univ).toReal :=
    ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr ha.le)] at htr
  have hmass : ((X : Measure ℝ) Set.univ).toReal = (X.mass : ℝ) := by
    rfl
  rw [hmass] at htr
  simpa [Measure.real, div_eq_inv_mul] using htr

/-- Monotonicity of `kind0Weight0` in the cap parameter `c`: for `c₁ ≤ c₂`, every measure
supported on `(-∞, c₁]` is also supported on `(-∞, c₂]`. -/
lemma kind0Weight0_mono_c {a c₁ c₂ θ : ℝ} (hc₁₂ : c₁ ≤ c₂) (n : ℕ) :
    kind0Weight0 a c₁ θ n ≤ kind0Weight0 a c₂ θ n := by
  unfold kind0Weight0
  have hsub : {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c₁) = 0 ∧ trialCellIndex X = n} ⊆
      {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c₂) = 0 ∧ trialCellIndex X = n} := by
    intro X hX
    refine ⟨?_, hX.2⟩
    have hIoi : Set.Ioi c₂ ⊆ Set.Ioi c₁ := fun t ht => lt_of_le_of_lt hc₁₂ ht
    exact le_antisymm ((measure_mono hIoi).trans (le_of_eq hX.1)) zero_le
  have hle := lintegral_mono_set (μ := trialPhysicalMeasure)
    (f := fun X : FiniteMeasure ℝ =>
      ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))) hsub
  have hfin : (∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c₂) = 0 ∧ trialCellIndex X = n},
      ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))
      ∂trialPhysicalMeasure) ≠ ⊤ := by
    have hbd : ∀ X ∈ {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c₂) = 0 ∧ trialCellIndex X = n},
        ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)))) ≤
          ENNReal.ofReal (Real.exp (|θ| * (((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ)))) := by
      intro X hX
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hcell : (X.mass : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ) :=
        ((trialCellIndex_eq_iff X n).mp hX.2).2.le
      have hIoc_nn : 0 ≤ (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a) := ENNReal.toReal_nonneg
      have hIoc_le : (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a) ≤ (X.mass : ℝ) :=
        measureReal_mono (Set.subset_univ _)
      have hdiff_nn : 0 ≤ (X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a) := sub_nonneg.mpr hIoc_le
      have hdiff_le : (X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a) ≤
          ((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ) := by linarith
      calc θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))
          ≤ |θ| * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)) :=
            mul_le_mul_of_nonneg_right (le_abs_self θ) hdiff_nn
        _ ≤ |θ| * (((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg θ)
    have hmono := setLIntegral_mono' (μ := trialPhysicalMeasure) (measurableSet_cap_cell c₂ n) hbd
    rw [setLIntegral_const] at hmono
    have hμ : trialPhysicalMeasure {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c₂) = 0 ∧ trialCellIndex X = n} < ⊤ :=
      (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top trialPhysicalMeasure Set.univ)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ.ne) hmono
  exact ENNReal.toReal_mono hfin hle

/-- Monotonicity of `kind0Weight1` in `c` assuming `0 < a`. -/
lemma kind0Weight1_mono_c {a b c₁ c₂ θ : ℝ} (ha : 0 < a) (hc₁₂ : c₁ ≤ c₂) (n : ℕ) :
    kind0Weight1 a b c₁ θ n ≤ kind0Weight1 a b c₂ θ n := by
  unfold kind0Weight1
  have hsub : {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c₁) = 0 ∧ trialCellIndex X = n} ⊆
      {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c₂) = 0 ∧ trialCellIndex X = n} := by
    intro X hX
    refine ⟨?_, hX.2⟩
    have hIoi : Set.Ioi c₂ ⊆ Set.Ioi c₁ := fun t ht => lt_of_le_of_lt hc₁₂ ht
    exact le_antisymm ((measure_mono hIoi).trans (le_of_eq hX.1)) zero_le
  have hle := lintegral_mono_set (μ := trialPhysicalMeasure)
    (f := fun X : FiniteMeasure ℝ =>
      (unweightedCount X) (Set.Ioc a b) *
        ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))) hsub
  have hfin : (∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c₂) = 0 ∧ trialCellIndex X = n},
      (unweightedCount X) (Set.Ioc a b) *
        ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))
      ∂trialPhysicalMeasure) ≠ ⊤ := by
    have hbd : ∀ X ∈ {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c₂) = 0 ∧ trialCellIndex X = n},
        (unweightedCount X) (Set.Ioc a b) *
          ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)))) ≤
          ENNReal.ofReal a⁻¹ * ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ)) *
            ENNReal.ofReal (Real.exp (|θ| * (((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ)))) := by
      intro X hX
      have hcell : (X.mass : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ) :=
        ((trialCellIndex_eq_iff X n).mp hX.2).2.le
      have hcnt : (unweightedCount X) (Set.Ioc a b) ≤
          ENNReal.ofReal a⁻¹ * ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ)) := by
        have h1 : (unweightedCount X) (Set.Ioc a b) ≤ (unweightedCount X) (Set.Ioi a) :=
          measure_mono (fun _ ht => ht.1)
        have h2 := unweightedCount_Ioi_le_ennreal ha X
        have h3 : (X : Measure ℝ) Set.univ ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ)) := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top (X : Measure ℝ) Set.univ)]
          exact ENNReal.ofReal_le_ofReal hcell
        exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left h3 zero_le)
      have hexp : ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)))) ≤
          ENNReal.ofReal (Real.exp (|θ| * (((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ)))) := by
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have hIoc_le : (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a) ≤ (X.mass : ℝ) :=
          measureReal_mono (Set.subset_univ _)
        have hdiff_nn : 0 ≤ (X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a) := sub_nonneg.mpr hIoc_le
        have hdiff_le : (X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a) ≤
            ((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ) := by have hnn : 0 ≤ (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a) := ENNReal.toReal_nonneg; linarith
        calc θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))
            ≤ |θ| * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)) :=
              mul_le_mul_of_nonneg_right (le_abs_self θ) hdiff_nn
          _ ≤ |θ| * (((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg θ)
      exact mul_le_mul' hcnt hexp
    have hmono := setLIntegral_mono' (μ := trialPhysicalMeasure) (measurableSet_cap_cell c₂ n) hbd
    rw [setLIntegral_const] at hmono
    have hμ : trialPhysicalMeasure {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c₂) = 0 ∧ trialCellIndex X = n} < ⊤ :=
      (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top trialPhysicalMeasure Set.univ)
    have hC_ne : ENNReal.ofReal a⁻¹ * ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ)) *
        ENNReal.ofReal (Real.exp (|θ| * (((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ)))) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC_ne hμ.ne) hmono
  exact ENNReal.toReal_mono hfin hle

/-- Monotonicity of `kind2Weight` in the cap parameter `c` assuming `0 < a`. -/
lemma kind2Weight_mono_c {m : ℕ} {a c₁ c₂ : ℝ} (ha : 0 < a) (hc₁₂ : c₁ ≤ c₂) (n : ℕ) :
    kind2Weight m a c₁ n ≤ kind2Weight m a c₂ n := by
  unfold kind2Weight
  have hsub : {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c₁) = 0 ∧ trialCellIndex X = n} ⊆
      {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c₂) = 0 ∧ trialCellIndex X = n} := by
    intro X hX
    refine ⟨?_, hX.2⟩
    have hIoi : Set.Ioi c₂ ⊆ Set.Ioi c₁ := fun t ht => lt_of_le_of_lt hc₁₂ ht
    exact le_antisymm ((measure_mono hIoi).trans (le_of_eq hX.1)) zero_le
  have hle := lintegral_mono_set (μ := trialPhysicalMeasure)
    (f := fun X : FiniteMeasure ℝ => (Nat.choose ⌊(unweightedCount X).real (Set.Ioi a)⌋₊ m : ℝ≥0∞)) hsub
  have hfin : (∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c₂) = 0 ∧ trialCellIndex X = n},
      (Nat.choose ⌊(unweightedCount X).real (Set.Ioi a)⌋₊ m : ℝ≥0∞) ∂trialPhysicalMeasure) ≠ ⊤ := by
    set K : ℕ := ⌊((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ) / a⌋₊
    have hbd : ∀ X ∈ {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c₂) = 0 ∧ trialCellIndex X = n},
        (Nat.choose ⌊(unweightedCount X).real (Set.Ioi a)⌋₊ m : ℝ≥0∞) ≤ (Nat.choose K m : ℝ≥0∞) := by
      intro X hX
      have hcell : (X.mass : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ) :=
        ((trialCellIndex_eq_iff X n).mp hX.2).2.le
      have hcnt : (unweightedCount X).real (Set.Ioi a) ≤ ((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ) / a :=
        (unweightedCount_Ioi_le_div ha X).trans (div_le_div_of_nonneg_right hcell ha.le)
      have hfl : ⌊(unweightedCount X).real (Set.Ioi a)⌋₊ ≤ K := Nat.floor_mono hcnt
      exact Nat.cast_le.mpr (Nat.choose_le_choose m hfl)
    have hmono := setLIntegral_mono' (μ := trialPhysicalMeasure) (measurableSet_cap_cell c₂ n) hbd
    rw [setLIntegral_const] at hmono
    have hμ : trialPhysicalMeasure {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c₂) = 0 ∧ trialCellIndex X = n} < ⊤ :=
      (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top trialPhysicalMeasure Set.univ)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hμ.ne) hmono
  exact ENNReal.toReal_mono hfin hle

end CapMonotonicity

section ScaledVolterraDensity

/-- Exponentially scaled `kind = 0` density `f̃_0(x) = exp(-θ * x) * kind0Density a c θ x`,
which stays `O(1)` in `[10^{-3}, 1]` across `[0, 1]` even for `θ = 140`. -/
noncomputable def kind0ScaledDensity (a c θ x : ℝ) : ℝ :=
  Real.exp (-θ * x) * kind0Density a c θ x

/-- Exponentially scaled marked `kind = 0` density `f̃_1(x) = exp(-θ * x) * kind0MarkedDensity a b c θ x`. -/
noncomputable def kind0ScaledMarkedDensity (a b c θ x : ℝ) : ℝ :=
  Real.exp (-θ * x) * kind0MarkedDensity a b c θ x

/-- Scaled Volterra operator `T̃` acting on `O(1)` candidates `Q` (with `Q(y) = exp(-θ * y)` on `(0, a]`):
`T̃(Q)(x) = (∫_{x-a}^x exp(-θ * (x - y)) * Q(y) dy + ∫_{x-c}^{x-a} Q(y) dy) / x`. -/
noncomputable def scaledVolterraOp (a c θ : ℝ) (Q : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((∫ y in Set.Ioc (x - a) x, Real.exp (-θ * (x - y)) * Q y) +
    (∫ y in Set.Ioc (x - c) (x - a), Q y)) / x

/-- Exact relation between `volterraOp` on `P(y) = exp(θ * y) * Q(y)` and `scaledVolterraOp` on `Q`. -/
lemma exp_neg_mul_volterraOp_eq_scaled {a c θ x : ℝ} (hac : a ≤ c) (Q : ℝ → ℝ) :
    Real.exp (-θ * x) * volterraOp a c θ (fun y => Real.exp (θ * y) * Q y) x =
      scaledVolterraOp a c θ Q x := by
  unfold volterraOp scaledVolterraOp
  rw [mul_div_assoc', mul_add]
  congr 1
  congr 1
  · rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun y _ => ?_)
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · rw [integral_volterra_jump_eq_sub hac (fun y => Real.exp (θ * y) * Q y)]
    have hcancel : Real.exp (-θ * x) * (Real.exp (θ * x) *
        ∫ y in Set.Ioc (x - c) (x - a), Real.exp (-θ * y) * (Real.exp (θ * y) * Q y)) =
        ∫ y in Set.Ioc (x - c) (x - a), Q y := by
      rw [← mul_assoc, ← Real.exp_add]
      have h0 : -θ * x + θ * x = 0 := by ring
      rw [h0, Real.exp_zero, one_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun y _ => ?_)
      rw [← mul_assoc, ← Real.exp_add]
      have hy : -θ * y + θ * y = 0 := by ring
      rw [hy, Real.exp_zero, one_mul]
    exact hcancel

/-- Scaled Volterra contraction enclosure: if `Q` equals `0` on `(-∞, 0]`, `exp(-θ * x)` on `(0, a]`,
and has weighted residual `exp(-dL * x) * |scaledVolterraOp a c θ Q x - Q x| ≤ ε` on `(a, X]`,
then `|kind0ScaledDensity a c θ x - Q x| ≤ (ε / (1 - q)) * exp(dL * x)` for all `x ≤ X`. -/
theorem kind0Scaled_contraction_enclosure {a c θ dL q ε X : ℝ}
    (ha : 0 < a) (hac : a ≤ c) (hθ_nn : 0 ≤ θ) (hdL_pos : 0 < dL)
    (hq_lt : q < 1) (hε : 0 ≤ ε)
    (hq_bound : ((1 - Real.exp (-(θ + dL) * a)) / (θ + dL) +
      (Real.exp (-dL * a) - Real.exp (-dL * c)) / dL) / a ≤ q)
    (Q : ℝ → ℝ) (hQ_meas : Measurable Q)
    (hQ_nonpos : ∀ x ≤ 0, Q x = 0)
    (hQ_low : ∀ x, 0 < x → x ≤ a → Q x = Real.exp (-θ * x))
    (hQ_bdd : ∃ C : ℝ, ∀ x ∈ Set.Ioc 0 X, |Q x| ≤ C)
    (hres : ∀ x ∈ Set.Ioc a X, Real.exp (-dL * x) * |scaledVolterraOp a c θ Q x - Q x| ≤ ε) :
    ∀ x ≤ X, |kind0ScaledDensity a c θ x - Q x| ≤ (ε / (1 - q)) * Real.exp (dL * x) := by
  set P : ℝ → ℝ := fun y => Real.exp (θ * y) * Q y
  have hP_meas : Measurable P :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul hQ_meas
  have hP_nonpos : ∀ x ≤ 0, P x = 0 := fun x hx => by
    dsimp only [P]; rw [hQ_nonpos x hx, mul_zero]
  have hP_low : ∀ x, 0 < x → x ≤ a → P x = 1 := fun x hx0 hxa => by
    dsimp only [P]
    rw [hQ_low x hx0 hxa, ← Real.exp_add]
    have : θ * x + -θ * x = 0 := by ring
    rw [this, Real.exp_zero]
  have hP_bdd : ∃ C : ℝ, ∀ x ∈ Set.Ioc 0 X, |P x| ≤ C := by
    rcases hQ_bdd with ⟨C, hC⟩
    refine ⟨Real.exp (θ * max 0 X) * max 0 C, fun x hx => ?_⟩
    dsimp only [P]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (θ * x) ≤ Real.exp (θ * max 0 X) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hx.2.trans (le_max_right 0 X)) hθ_nn)
    exact mul_le_mul hexp ((hC x hx).trans (le_max_right 0 C)) (abs_nonneg _) (Real.exp_nonneg _)
  have hq_bound' : ((1 - Real.exp (-(θ + dL) * a)) / (θ + dL) +
      (Real.exp ((θ - (θ + dL)) * a) - Real.exp ((θ - (θ + dL)) * c)) / ((θ + dL) - θ)) / a ≤ q := by
    have h1 : θ - (θ + dL) = -dL := by ring
    have h2 : (θ + dL) - θ = dL := by ring
    rwa [h1, h2]
  have hP_res : ∀ x ∈ Set.Ioc a X,
      Real.exp (-(θ + dL) * x) * |volterraOp a c θ P x - P x| ≤ ε := by
    intro x hx
    have hfac : Real.exp (-(θ + dL) * x) * |volterraOp a c θ P x - P x| =
        Real.exp (-dL * x) * |Real.exp (-θ * x) * volterraOp a c θ P x - Real.exp (-θ * x) * P x| := by
      have hexp : Real.exp (-(θ + dL) * x) = Real.exp (-dL * x) * Real.exp (-θ * x) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-(θ + dL) * x) * |volterraOp a c θ P x - P x|
          = Real.exp (-dL * x) * (Real.exp (-θ * x) * |volterraOp a c θ P x - P x|) := by
            rw [hexp, mul_assoc]
        _ = Real.exp (-dL * x) * (|Real.exp (-θ * x)| * |volterraOp a c θ P x - P x|) := by
            rw [abs_of_pos (Real.exp_pos (-θ * x))]
        _ = Real.exp (-dL * x) * |Real.exp (-θ * x) * (volterraOp a c θ P x - P x)| := by
            rw [← abs_mul]
        _ = Real.exp (-dL * x) * |Real.exp (-θ * x) * volterraOp a c θ P x - Real.exp (-θ * x) * P x| := by
            rw [mul_sub]
    rw [hfac, exp_neg_mul_volterraOp_eq_scaled hac Q]
    have hPx : Real.exp (-θ * x) * P x = Q x := by
      dsimp only [P]; rw [← mul_assoc, ← Real.exp_add]
      have : -θ * x + θ * x = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    rw [hPx]
    exact hres x hx
  have hmain := volterra_contraction_enclosure (a := a) (c := c) (θ := θ) (L := θ + dL)
    (q := q) (ε := ε) (X := X) ha hac (by linarith) (by linarith) hq_lt hε hq_bound'
    P hP_meas hP_nonpos hP_low hP_bdd hP_res
  intro x hx
  have h1 := hmain x hx
  have hsc : |kind0ScaledDensity a c θ x - Q x| = Real.exp (-θ * x) * |kind0Density a c θ x - P x| := by
    unfold kind0ScaledDensity
    have hPx : Real.exp (-θ * x) * P x = Q x := by
      dsimp only [P]; rw [← mul_assoc, ← Real.exp_add]
      have : -θ * x + θ * x = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    rw [← hPx, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos (-θ * x))]
  rw [hsc]
  calc Real.exp (-θ * x) * |kind0Density a c θ x - P x|
      ≤ Real.exp (-θ * x) * ((ε / (1 - q)) * Real.exp ((θ + dL) * x)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
    _ = (ε / (1 - q)) * Real.exp (dL * x) := by
        rw [← mul_assoc, mul_comm (Real.exp (-θ * x)), mul_assoc, ← Real.exp_add]
        congr 2; ring

/-- Exact identity for `kind0ScaledMarkedDensity`: the `exp(θ * u)` factor cancels completely,
leaving `f̃_1(x) = ∫ u in Ioc a b, (1 / u) * f̃_0(x - u)`. -/
lemma kind0ScaledMarkedDensity_eq (a b c θ x : ℝ) :
    kind0ScaledMarkedDensity a b c θ x =
      ∫ u in Set.Ioc a b, (1 / u) * kind0ScaledDensity a c θ (x - u) := by
  unfold kind0ScaledMarkedDensity kind0MarkedDensity kind0ScaledDensity
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun u _ => ?_)
  have h1 : Real.exp (-θ * x) * (Real.exp (θ * u) / u * kind0Density a c θ (x - u)) =
      (1 / u) * ((Real.exp (-θ * x) * Real.exp (θ * u)) * kind0Density a c θ (x - u)) := by ring
  rw [h1, ← Real.exp_add]
  congr 3
  ring

/-- Scaled cell weights `w̃0(n) = exp(-θ * n * h) * kind0Weight0 a c θ n` and
`w̃1(n) = exp(-θ * n * h) * kind0Weight1 a b c θ n`. -/
noncomputable def kind0ScaledWeight0 (a c θ : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-θ * ((n : ℝ) * (trialMesh : ℝ))) * kind0Weight0 a c θ n

noncomputable def kind0ScaledWeight1 (a b c θ : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-θ * ((n : ℝ) * (trialMesh : ℝ))) * kind0Weight1 a b c θ n

lemma kind0ScaledWeight0_nonneg (a c θ : ℝ) (n : ℕ) : 0 ≤ kind0ScaledWeight0 a c θ n :=
  mul_nonneg (Real.exp_nonneg _) (kind0Weight0_nonneg a c θ n)

lemma kind0ScaledWeight1_nonneg (a b c θ : ℝ) (n : ℕ) : 0 ≤ kind0ScaledWeight1 a b c θ n :=
  mul_nonneg (Real.exp_nonneg _) (kind0Weight1_nonneg a b c θ n)

/-- Integral representation of `kind0ScaledWeight0`:
`w̃0(n) = ∫ t in Ioc 0 h, exp(θ * t) * f̃_0(n * h + t)`. -/
lemma kind0ScaledWeight0_eq_integral {a c θ : ℝ} (ha : 0 < a) (hac : a ≤ c) (hc : c ≤ (trialLargestCap : ℝ))
    (n : ℕ) :
    kind0ScaledWeight0 a c θ n =
      ∫ x in Set.Ioc ((n : ℝ) * (trialMesh : ℝ)) (((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ)),
        Real.exp (θ * (x - (n : ℝ) * (trialMesh : ℝ))) * kind0ScaledDensity a c θ x := by
  unfold kind0ScaledWeight0 kind0ScaledDensity
  rw [kind0Weight0_eq_integral_density ha hac hc n, MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← MeasureTheory.integral_const_mul (Real.exp (-θ * ((n : ℝ) * (trialMesh : ℝ)))) (kind0Density a c θ)]
  have hpush : (((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ)) = ((n : ℝ) + 1) * (trialMesh : ℝ) := by push_cast; ring
  rw [hpush]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← mul_assoc (Real.exp (θ * _)), ← Real.exp_add]
  congr 2
  ring

/-- Integral representation of `kind0ScaledWeight1`:
`w̃1(n) = ∫ x in Ioc (n * h) ((n + 1) * h), exp(θ * (x - n * h)) * f̃_1(x)`. -/
lemma kind0ScaledWeight1_eq_integral {a b c θ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ (trialLargestCap : ℝ)) (n : ℕ) :
    kind0ScaledWeight1 a b c θ n =
      ∫ x in Set.Ioc ((n : ℝ) * (trialMesh : ℝ)) (((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ)),
        Real.exp (θ * (x - (n : ℝ) * (trialMesh : ℝ))) * kind0ScaledMarkedDensity a b c θ x := by
  unfold kind0ScaledWeight1 kind0ScaledMarkedDensity
  rw [kind0Weight1_eq_integral_density ha hab hbc hc n, MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← MeasureTheory.integral_const_mul (Real.exp (-θ * ((n : ℝ) * (trialMesh : ℝ)))) (kind0MarkedDensity a b c θ)]
  have hpush : (((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ)) = ((n : ℝ) + 1) * (trialMesh : ℝ) := by push_cast; ring
  rw [hpush]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← mul_assoc (Real.exp (θ * _)), ← Real.exp_add]
  congr 2
  ring

/-- Exact algebraic extraction of `exp(θ * r * h)` from `oneMarkedBlockConv`:
if `f0(n) = exp(θ * n * h) * g0(n)` and `f1(n) = exp(θ * n * h) * g1(n)`, then
`oneMarkedBlockConv d f0 f1 B r = exp(θ * r * h) * oneMarkedBlockConv d g0 g1 B r`. -/
lemma discreteConv_exp_extract (α : ℝ) (f g : ℕ → ℝ) (r : ℕ) :
    discreteConv (fun n => Real.exp (α * (n : ℝ)) * f n)
      (fun n => Real.exp (α * (n : ℝ)) * g n) r =
      Real.exp (α * (r : ℝ)) * discreteConv f g r := by
  unfold discreteConv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjr : j ≤ r := Finset.mem_range_succ_iff.mp hj
  have hcast : ((r - j : ℕ) : ℝ) = (r : ℝ) - (j : ℝ) := Nat.cast_sub hjr
  have hexp : Real.exp (α * (j : ℝ)) * Real.exp (α * ((r - j : ℕ) : ℝ)) = Real.exp (α * (r : ℝ)) := by
    rw [← Real.exp_add, hcast]
    congr 1; ring
  calc (Real.exp (α * (j : ℝ)) * f j) * (Real.exp (α * ((r - j : ℕ) : ℝ)) * g (r - j))
      = (Real.exp (α * (j : ℝ)) * Real.exp (α * ((r - j : ℕ) : ℝ))) * (f j * g (r - j)) := by ring
    _ = Real.exp (α * (r : ℝ)) * (f j * g (r - j)) := by rw [hexp]

lemma discreteConvPow_exp_extract (α : ℝ) (f : ℕ → ℝ) :
    ∀ (k r : ℕ),
      discreteConvPow (fun n => Real.exp (α * (n : ℝ)) * f n) k r =
        Real.exp (α * (r : ℝ)) * discreteConvPow f k r
  | 0, r => by
      unfold discreteConvPow
      by_cases hr : r = 0
      · subst hr; simp
      · simp [hr]
  | k + 1, r => by
      simp only [discreteConvPow]
      have hih : discreteConvPow (fun n => Real.exp (α * (n : ℝ)) * f n) k =
          fun (n : ℕ) => Real.exp (α * (n : ℝ)) * discreteConvPow f k n := by
        funext n; exact discreteConvPow_exp_extract α f k n
      rw [hih]
      exact discreteConv_exp_extract α f (discreteConvPow f k) r

lemma blockConv_exp_extract (α : ℝ) (f : ℕ → ℝ) :
    ∀ (B : List ℕ) (d r : ℕ),
      blockConv d (fun n => Real.exp (α * (n : ℝ)) * f n) B r =
        Real.exp (α * (r : ℝ)) * blockConv d f B r
  | [], d, r => by
      unfold blockConv
      exact discreteConvPow_exp_extract α f d r
  | e :: rest, 0, r => by
      unfold blockConv
      simp
  | e :: rest, d + 1, r => by
      unfold blockConv
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hih : blockConv d (fun n => Real.exp (α * (n : ℝ)) * f n) rest =
          fun (n : ℕ) => Real.exp (α * (n : ℝ)) * blockConv d f rest n := by
        funext n; exact blockConv_exp_extract α f rest d n
      have hhead : (fun (j : ℕ) => Real.exp (α * (j : ℝ)) * f j * (trialCellMidpoint j : ℝ) ^ e) =
          (fun (j : ℕ) => Real.exp (α * (j : ℝ)) * (f j * (trialCellMidpoint j : ℝ) ^ e)) := by
        funext j; ring
      rw [hih, hhead]
      exact discreteConv_exp_extract α (fun j => f j * (trialCellMidpoint j : ℝ) ^ e)
        (blockConv d f rest) r

lemma oneMarkedBlockConv_exp_extract (α : ℝ) (d : ℕ) (g0 g1 : ℕ → ℝ) (B : List ℕ) (r : ℕ) :
    oneMarkedBlockConv d (fun n => Real.exp (α * (n : ℝ)) * g0 n)
      (fun n => Real.exp (α * (n : ℝ)) * g1 n) B r =
      Real.exp (α * (r : ℝ)) * oneMarkedBlockConv d g0 g1 B r := by
  unfold oneMarkedBlockConv
  by_cases hB : B.length ≤ d
  · simp only [hB, ↓reduceIte]
    have h1 : discreteConv (fun n => Real.exp (α * (n : ℝ)) * g1 n)
        (blockConv (d - 1) (fun n => Real.exp (α * (n : ℝ)) * g0 n) B) r =
        Real.exp (α * (r : ℝ)) * discreteConv g1 (blockConv (d - 1) g0 B) r := by
      have hbc : blockConv (d - 1) (fun n => Real.exp (α * (n : ℝ)) * g0 n) B =
          fun (n : ℕ) => Real.exp (α * (n : ℝ)) * blockConv (d - 1) g0 B n := by
        funext n; exact blockConv_exp_extract α g0 B (d - 1) n
      rw [hbc]
      exact discreteConv_exp_extract α g1 (blockConv (d - 1) g0 B) r
    have h2 : ((List.finRange B.length).map (fun idx =>
        discreteConv (fun j => Real.exp (α * (j : ℝ)) * g1 j * (trialCellMidpoint j : ℝ) ^ (B.get idx))
          (blockConv (d - 1) (fun n => Real.exp (α * (n : ℝ)) * g0 n) (B.eraseIdx idx.val)) r)).sum =
        Real.exp (α * (r : ℝ)) * ((List.finRange B.length).map (fun idx =>
          discreteConv (fun j => g1 j * (trialCellMidpoint j : ℝ) ^ (B.get idx))
            (blockConv (d - 1) g0 (B.eraseIdx idx.val)) r)).sum := by
      rw [← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left (fun idx _ => ?_)
      have hbc : blockConv (d - 1) (fun n => Real.exp (α * (n : ℝ)) * g0 n) (B.eraseIdx idx.val) =
          fun (n : ℕ) => Real.exp (α * (n : ℝ)) * blockConv (d - 1) g0 (B.eraseIdx idx.val) n := by
        funext n; exact blockConv_exp_extract α g0 (B.eraseIdx idx.val) (d - 1) n
      have hhead : (fun (j : ℕ) => Real.exp (α * (j : ℝ)) * g1 j * (trialCellMidpoint j : ℝ) ^ (B.get idx)) =
          (fun (j : ℕ) => Real.exp (α * (j : ℝ)) * (g1 j * (trialCellMidpoint j : ℝ) ^ (B.get idx))) := by
        funext j; ring
      rw [hbc, hhead]
      exact discreteConv_exp_extract α (fun j => g1 j * (trialCellMidpoint j : ℝ) ^ (B.get idx))
        (blockConv (d - 1) g0 (B.eraseIdx idx.val)) r
    rw [h1, h2]
    ring
  · simp [hB]

end ScaledVolterraDensity

section PolyIBox2Ops

/-- Indefinite integral of a polynomial `cs` on `[-1, u]` (starting at `u = -1`, so `S(-1) = 0`).
If `evalPoly cs v = ∑ c_k v^k`, then `evalPoly (polyIntegFromNegOne cs) u = ∫ v in -1..u, evalPoly cs v`. -/
noncomputable def polyIntegFromNegOneAux (k : ℕ) : List ℝ → List ℝ
  | [] => []
  | c :: rest => (c / ((k + 1 : ℕ) : ℝ)) :: polyIntegFromNegOneAux (k + 1) rest

noncomputable def polyIntegFromNegOne (cs : List ℝ) : List ℝ :=
  let tail := polyIntegFromNegOneAux 0 cs
  let c0 := -(evalPoly (0 :: tail) (-1))
  c0 :: tail

/-- `IBox2` version of `polyIntegFromNegOne`. -/
def polyIntegFromNegOneAux2 (k : ℕ) : List IBox2 → List IBox2
  | [] => []
  | c :: rest => (c.mulFast (IBox2.ofRat 1 (k + 1 : ℤ))) :: polyIntegFromNegOneAux2 (k + 1) rest

def evalPoly2 (cs : List IBox2) (x : IBox2) : IBox2 :=
  cs.foldr (fun c acc => c.add (x.mulFast acc)) (IBox2.ofInt 0)

def polyIntegFromNegOne2 (cs : List IBox2) : List IBox2 :=
  let tail := polyIntegFromNegOneAux2 0 cs
  let c0 := (evalPoly2 (IBox2.ofInt 0 :: tail) (IBox2.ofInt (-1))).neg
  c0 :: tail

/-- `ℓ^1` norm upper bound of a polynomial `List IBox2` on `[-1, 1]`: `∑ k, max(|lo_k|, |hi_k|)`. -/
def polyL1Norm2 (cs : List IBox2) : ℤ :=
  cs.foldl (fun acc b => acc + max (Int.natAbs b.lo : ℤ) (Int.natAbs b.hi : ℤ)) 0

/-- Elementwise `IBox2` membership for polynomial coefficient lists. -/
def PolyMem2 : List IBox2 → List ℝ → Prop
  | [], [] => True
  | b :: bs, c :: cs => b.mem c ∧ PolyMem2 bs cs
  | _, _ => False

lemma evalPoly_mem_evalPoly2 :
    ∀ {csB : List IBox2} {cs : List ℝ} {xB : IBox2} {x : ℝ},
      PolyMem2 csB cs → xB.mem x → (evalPoly2 csB xB).mem (evalPoly cs x)
  | [], [], _, _, _, _ => by
      simpa [evalPoly2, evalPoly] using IBox2.mem_ofInt 0
  | b :: bs, c :: cs, xB, x, hmem, hx => by
      rcases hmem with ⟨hb, hrest⟩
      simp only [evalPoly2, List.foldr_cons, evalPoly]
      exact IBox2.mem_add hb (IBox2.mem_mulFast hx (evalPoly_mem_evalPoly2 hrest hx))

lemma polyIntegFromNegOneAux_mem :
    ∀ (k : ℕ) {csB : List IBox2} {cs : List ℝ},
      PolyMem2 csB cs → PolyMem2 (polyIntegFromNegOneAux2 k csB) (polyIntegFromNegOneAux k cs)
  | _, [], [], _ => trivial
  | k, b :: bs, c :: cs, ⟨hb, hrest⟩ => by
      refine ⟨?_, polyIntegFromNegOneAux_mem (k + 1) hrest⟩
      have hinv := IBox2.mem_ofRat 1 (by omega : (0 : ℤ) < (k + 1 : ℤ))
      have hmul := IBox2.mem_mulFast hb hinv
      have heq : c * ((1 : ℤ) : ℝ) / ((k + 1 : ℤ) : ℝ) = c / ((k + 1 : ℕ) : ℝ) := by
        push_cast; ring
      have heq' : c * (((1 : ℤ) : ℝ) / ((k + 1 : ℤ) : ℝ)) = c / ((k + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rwa [heq'] at hmul

lemma mem_polyIntegFromNegOne2 {csB : List IBox2} {cs : List ℝ} (h : PolyMem2 csB cs) :
    PolyMem2 (polyIntegFromNegOne2 csB) (polyIntegFromNegOne cs) := by
  unfold polyIntegFromNegOne2 polyIntegFromNegOne
  have htail := polyIntegFromNegOneAux_mem 0 h
  have h0 : PolyMem2 (IBox2.ofInt 0 :: polyIntegFromNegOneAux2 0 csB) (0 :: polyIntegFromNegOneAux 0 cs) :=
    ⟨by simpa using IBox2.mem_ofInt 0, htail⟩
  have hev := evalPoly_mem_evalPoly2 h0 (by simpa using IBox2.mem_ofInt (-1))
  exact ⟨IBox2.mem_neg hev, htail⟩

private lemma hasDerivAt_polyIntegAux :
    ∀ (cs : List ℝ) (k : ℕ) (u : ℝ),
      HasDerivAt (fun t : ℝ => t ^ (k + 1) * evalPoly (polyIntegFromNegOneAux k cs) t)
        (u ^ k * evalPoly cs u) u := by
  intro cs
  induction cs with
  | nil =>
      intro k u
      simp [polyIntegFromNegOneAux, evalPoly]
      exact hasDerivAt_const u (0 : ℝ)
  | cons c rest ih =>
      intro k u
      simp only [polyIntegFromNegOneAux, evalPoly]
      have hrew : (fun t : ℝ => t ^ (k + 1) * (c / ((k + 1 : ℕ) : ℝ) + t * evalPoly (polyIntegFromNegOneAux (k + 1) rest) t)) =
          (fun t : ℝ => (c / ((k + 1 : ℕ) : ℝ)) * t ^ (k + 1) + t ^ (k + 2) * evalPoly (polyIntegFromNegOneAux (k + 1) rest) t) := by
        funext t; ring
      rw [hrew]
      have h1 : HasDerivAt (fun t : ℝ => (c / ((k + 1 : ℕ) : ℝ)) * t ^ (k + 1))
          ((c / ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) * u ^ k)) u := by
        have hp := (hasDerivAt_id u).pow (k + 1)
        simpa [mul_one] using hp.const_mul (c / ((k + 1 : ℕ) : ℝ))
      have h2 := ih (k + 1) u
      have hsum := h1.add h2
      have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have heq : (c / ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) * u ^ k) + u ^ (k + 1) * evalPoly rest u =
          u ^ k * (c + u * evalPoly rest u) := by
        field_simp [hne]
        ring
      rwa [heq] at hsum

/-- Exact FTC identity: `∫ v in -1..u, evalPoly cs v = evalPoly (polyIntegFromNegOne cs) u`. -/
lemma integral_evalPoly_eq_polyIntegFromNegOne (cs : List ℝ) (u : ℝ) :
    ∫ v in (-1 : ℝ)..u, evalPoly cs v = evalPoly (polyIntegFromNegOne cs) u := by
  have hderiv : ∀ v ∈ Set.uIcc (-1 : ℝ) u,
      HasDerivAt (fun t : ℝ => evalPoly (polyIntegFromNegOne cs) t) (evalPoly cs v) v := by
    intro v _
    have hrew : (fun t : ℝ => evalPoly (polyIntegFromNegOne cs) t) =
        (fun t : ℝ => -(evalPoly (0 :: polyIntegFromNegOneAux 0 cs) (-1)) +
          t ^ 1 * evalPoly (polyIntegFromNegOneAux 0 cs) t) := by
      funext t; simp [polyIntegFromNegOne, evalPoly]
    rw [hrew]
    have h1 := hasDerivAt_polyIntegAux cs 0 v
    simpa using h1.const_add (-(evalPoly (0 :: polyIntegFromNegOneAux 0 cs) (-1)))
  have hcont : Continuous (fun v : ℝ => evalPoly cs v) := by
    clear hderiv
    induction cs with
    | nil => simpa [evalPoly] using continuous_const
    | cons c rest ih =>
        simp only [evalPoly]
        exact continuous_const.add (continuous_id.mul ih)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hneg1 : evalPoly (polyIntegFromNegOne cs) (-1) = 0 := by
    simp [polyIntegFromNegOne, evalPoly]
  rw [hneg1, sub_zero]

/-- `ℓ^1` bound on `|evalPoly cs u|` for `|u| ≤ 1`. -/
lemma abs_evalPoly_le_polyL1Norm2 {csB : List IBox2} {cs : List ℝ} (h : PolyMem2 csB cs)
    {u : ℝ} (hu : |u| ≤ 1) :
    |evalPoly cs u| ≤ (polyL1Norm2 csB : ℝ) / (iScale2 : ℝ) := by
  have hfold : ∀ (bs : List IBox2) (xs : List ℝ) (acc : ℤ),
      PolyMem2 bs xs →
      ((bs.foldl (fun (a : ℤ) b => a + max (Int.natAbs b.lo : ℤ) (Int.natAbs b.hi : ℤ)) acc : ℤ) : ℝ) / (iScale2 : ℝ) =
        (acc : ℝ) / (iScale2 : ℝ) +
        ((bs.foldl (fun (a : ℤ) b => a + max (Int.natAbs b.lo : ℤ) (Int.natAbs b.hi : ℤ)) 0 : ℤ) : ℝ) / (iScale2 : ℝ) := by
    intro bs
    induction bs with
    | nil => intro _ acc _; simp
    | cons b rest ih =>
        intro xs acc hmem
        cases xs with
        | nil => cases hmem
        | cons x xrest =>
            simp only [List.foldl_cons, zero_add]
            rw [ih xrest (acc + max (Int.natAbs b.lo : ℤ) (Int.natAbs b.hi : ℤ)) hmem.2,
                ih xrest (max (Int.natAbs b.lo : ℤ) (Int.natAbs b.hi : ℤ)) hmem.2]
            push_cast; ring
  induction csB generalizing cs with
  | nil =>
      cases cs with
      | nil => simp [evalPoly, polyL1Norm2]
      | cons _ _ => cases h
  | cons b rest ih =>
      cases cs with
      | nil => cases h
      | cons c crest =>
          rcases h with ⟨hb, hrest⟩
          simp only [evalPoly, polyL1Norm2, List.foldl_cons, zero_add]
          rw [hfold rest crest (max (Int.natAbs b.lo : ℤ) (Int.natAbs b.hi : ℤ)) hrest]
          have hcb : |c| ≤ (max (Int.natAbs b.lo : ℤ) (Int.natAbs b.hi : ℤ) : ℝ) / (iScale2 : ℝ) := by
            rw [abs_le]
            have hlo : -((max (Int.natAbs b.lo : ℤ) (Int.natAbs b.hi : ℤ) : ℝ)) ≤ (b.lo : ℝ) := by
              have : -(Int.natAbs b.lo : ℤ) ≤ b.lo := by omega
              have hle : (Int.natAbs b.lo : ℤ) ≤ max (Int.natAbs b.lo : ℤ) (Int.natAbs b.hi : ℤ) := le_max_left _ _
              exact_mod_cast (show -(max (Int.natAbs b.lo : ℤ) (Int.natAbs b.hi : ℤ)) ≤ b.lo by omega)
            have hhi : (b.hi : ℝ) ≤ (max (Int.natAbs b.lo : ℤ) (Int.natAbs b.hi : ℤ) : ℝ) := by
              have : b.hi ≤ (Int.natAbs b.hi : ℤ) := by omega
              have hle : (Int.natAbs b.hi : ℤ) ≤ max (Int.natAbs b.lo : ℤ) (Int.natAbs b.hi : ℤ) := le_max_right _ _
              exact_mod_cast (this.trans hle)
            constructor
            · calc -((max (Int.natAbs b.lo : ℤ) (Int.natAbs b.hi : ℤ) : ℝ) / (iScale2 : ℝ))
                  = (-((max (Int.natAbs b.lo : ℤ) (Int.natAbs b.hi : ℤ) : ℝ))) / (iScale2 : ℝ) := by ring
                _ ≤ (b.lo : ℝ) / (iScale2 : ℝ) := div_le_div_of_nonneg_right hlo iScale2_pos.le
                _ ≤ c := hb.1
            · calc c ≤ (b.hi : ℝ) / (iScale2 : ℝ) := hb.2
                _ ≤ (max (Int.natAbs b.lo : ℤ) (Int.natAbs b.hi : ℤ) : ℝ) / (iScale2 : ℝ) :=
                  div_le_div_of_nonneg_right hhi iScale2_pos.le
          have hih := ih hrest
          calc |c + u * evalPoly crest u|
              ≤ |c| + |u * evalPoly crest u| := abs_add_le _ _
            _ = |c| + |u| * |evalPoly crest u| := by rw [abs_mul]
            _ ≤ |c| + 1 * |evalPoly crest u| :=
                add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
            _ = |c| + |evalPoly crest u| := by rw [one_mul]
            _ ≤ (max (Int.natAbs b.lo : ℤ) (Int.natAbs b.hi : ℤ) : ℝ) / (iScale2 : ℝ) +
                (polyL1Norm2 rest : ℝ) / (iScale2 : ℝ) := add_le_add hcb hih
            _ = (((max (Int.natAbs b.lo : ℤ) (Int.natAbs b.hi : ℤ) : ℤ) : ℝ) / (iScale2 : ℝ)) +
                ((rest.foldl (fun (a : ℤ) b => a + max (Int.natAbs b.lo : ℤ) (Int.natAbs b.hi : ℤ)) 0 : ℤ) : ℝ) / (iScale2 : ℝ) := by
                unfold polyL1Norm2; push_cast; rfl

/-- Degree-`M` Taylor polynomial of `exp(α * u)`: `∑_{k=0}^M (α^k / k!) u^k`. -/
noncomputable def expTaylorPoly (α : ℝ) (M : ℕ) : List ℝ :=
  (List.range (M + 1)).map (fun k => α ^ k / (Nat.factorial k : ℝ))

/-- `IBox2` enclosure of `expTaylorPoly α M` given `αB.mem α`. -/
def expTaylorPoly2 (αB : IBox2) (M : ℕ) : List IBox2 :=
  (List.range (M + 1)).map (fun k => (αB.pow k).mulFast (IBox2.ofRat 1 (Nat.factorial k : ℤ)))

lemma mem_expTaylorPoly2 {α : ℝ} {αB : IBox2} (hα : αB.mem α) (M : ℕ) :
    PolyMem2 (expTaylorPoly2 αB M) (expTaylorPoly α M) := by
  unfold expTaylorPoly2 expTaylorPoly
  have haux : ∀ (L : List ℕ),
      PolyMem2 (L.map (fun k => (αB.pow k).mulFast (IBox2.ofRat 1 (Nat.factorial k : ℤ))))
        (L.map (fun k => α ^ k / (Nat.factorial k : ℝ))) := by
    intro L
    induction L with
    | nil => trivial
    | cons k rest ih =>
        refine ⟨?_, ih⟩
        have hp := IBox2.mem_pow hα k
        have hfac : (0 : ℤ) < (Nat.factorial k : ℤ) := by exact_mod_cast Nat.factorial_pos k
        have hinv := IBox2.mem_ofRat 1 hfac
        have hmul := IBox2.mem_mulFast hp hinv
        have heq : α ^ k * (((1 : ℤ) : ℝ) / ((Nat.factorial k : ℤ) : ℝ)) = α ^ k / (Nat.factorial k : ℝ) := by
          push_cast; ring
        rwa [heq] at hmul
  exact haux (List.range (M + 1))

/-- Taylor remainder bound for `exp(α * u)` on `|u| ≤ 1` when `|α| ≤ 1` (via Mathlib `Real.exp_bound`). -/
lemma abs_exp_sub_expTaylorPoly_le {α u : ℝ} {M : ℕ}
    (hu : |u| ≤ 1) (hα : |α| ≤ 1) :
    |Real.exp (α * u) - evalPoly (expTaylorPoly α M) u| ≤
      |α| ^ (M + 1) * (((M + 1).succ : ℝ) / ((Nat.factorial (M + 1) : ℝ) * ((M + 1 : ℕ) : ℝ))) := by
  have hev : evalPoly (expTaylorPoly α M) u =
      ∑ k ∈ Finset.range (M + 1), (α * u) ^ k / (Nat.factorial k : ℝ) := by
    rw [evalPoly_eq_sum]
    have hlen : (expTaylorPoly α M).length = M + 1 := by simp [expTaylorPoly]
    rw [Finset.sum_fin_eq_sum_range]
    simp only [hlen]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' : k < M + 1 := Finset.mem_range.mp hk
    simp only [hk', ↓reduceDIte, expTaylorPoly, List.getElem_map, List.getElem_range]
    rw [mul_pow]; ring
  rw [hev]
  have hxu : |α * u| ≤ 1 := by
    rw [abs_mul]
    calc |α| * |u| ≤ 1 * 1 := mul_le_mul hα hu (abs_nonneg _) zero_le_one
      _ = 1 := one_mul _
  have hbd := Real.exp_bound hxu (n := M + 1) (by omega : 0 < M + 1)
  refine hbd.trans ?_
  have hpow : |α * u| ^ (M + 1) ≤ |α| ^ (M + 1) := by
    rw [abs_mul, mul_pow]
    have hu_pow : |u| ^ (M + 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) hu
    calc |α| ^ (M + 1) * |u| ^ (M + 1) ≤ |α| ^ (M + 1) * 1 :=
          mul_le_mul_of_nonneg_left hu_pow (pow_nonneg (abs_nonneg _) _)
      _ = |α| ^ (M + 1) := mul_one _
  gcongr

end PolyIBox2Ops

end PrimeGap186
