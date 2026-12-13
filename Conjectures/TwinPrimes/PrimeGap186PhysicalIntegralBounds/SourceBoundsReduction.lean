import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.CellReduction
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.NormalizerBounds
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.DickmanBounds

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace PrimeGap186

section BasicCapAndMask

lemma physicalSourceAlignedCapIndex_pos (g : Fin 6) (r : ℕ) :
    (0 : ℝ) < (physicalSourceAlignedCapIndex g r : ℝ) * (trialMesh : ℝ) := by
  have hh := trialMesh_pos
  have hpos : (0 : ℝ) < (physicalSourceAlignedCapIndex g r : ℝ) := by
    unfold physicalSourceAlignedCapIndex
    split_ifs <;> norm_num
  exact mul_pos hpos hh

lemma physicalSourceAlignedCapIndex_le_68225 (g : Fin 6) (r : ℕ) :
    physicalSourceAlignedCapIndex g r ≤ 68225 := by
  unfold physicalSourceAlignedCapIndex
  split_ifs <;> omega

lemma physicalSourceAlignedCapIndex_le_trialLargestCap (g : Fin 6) (r : ℕ) :
    (physicalSourceAlignedCapIndex g r : ℝ) * (trialMesh : ℝ) ≤ (trialLargestCap : ℝ) := by
  have hle : (physicalSourceAlignedCapIndex g r : ℝ) ≤ (68225 : ℝ) := by
    exact_mod_cast physicalSourceAlignedCapIndex_le_68225 g r
  have hh := trialMesh_pos.le
  have hcap : (trialLargestCap : ℝ) = (68225 : ℝ) * (trialMesh : ℝ) := by
    unfold trialLargestCap; push_cast; ring
  rw [hcap]
  exact mul_le_mul_of_nonneg_right hle hh

lemma physicalSourceRadialMask_nonneg (g : Fin 6) (j d r : ℕ) :
    0 ≤ physicalSourceRadialMask g j d r := by
  unfold physicalSourceRadialMask
  dsimp only
  cases h : (if physicalSourceComponentKind g j = 0 then
      physicalSourceLowClipping g (physicalSourceComponentEndpoints g j).2
    else some (physicalSourceGroup g).lowerRadius) with
  | none => exact le_refl 0
  | some c =>
    dsimp only
    split_ifs <;> norm_num

lemma physicalSourceRadialMask_le_one (g : Fin 6) (j d r : ℕ) :
    physicalSourceRadialMask g j d r ≤ 1 := by
  unfold physicalSourceRadialMask
  dsimp only
  cases h : (if physicalSourceComponentKind g j = 0 then
      physicalSourceLowClipping g (physicalSourceComponentEndpoints g j).2
    else some (physicalSourceGroup g).lowerRadius) with
  | none => norm_num
  | some c =>
    dsimp only
    split_ifs <;> norm_num

lemma physicalSourceRadialMask_eq_zero_of_gt (g : Fin 6) (j d r : ℕ) (hr : 98263 < r) :
    physicalSourceRadialMask g j d r = 0 := by
  unfold physicalSourceRadialMask
  dsimp only
  cases h : (if physicalSourceComponentKind g j = 0 then
      physicalSourceLowClipping g (physicalSourceComponentEndpoints g j).2
    else some (physicalSourceGroup g).lowerRadius) with
  | none => rfl
  | some c =>
    dsimp only
    have hnot : ¬ (r ≤ if g.val < 2 then 98263 else if g.val < 4 then 89524 else 89914) := by
      split_ifs <;> omega
    have hfalse : ¬ (j < physicalSourceRowCount g ∧
        r ≤ (if g.val < 2 then 98263 else if g.val < 4 then 89524 else 89914) ∧
        (⌊c / trialMesh⌋ : ℤ) - (d : ℤ) + 1 ≤ (r : ℤ) ∧
        (r : ℤ) ≤ (⌊(physicalSourceGroup g).upperRadius / trialMesh⌋ : ℤ)) :=
      fun hcond => hnot hcond.2.1
    exact ite_eq_right_of_eq_false _ _ (eq_false hfalse)

lemma physicalSourceCover_nonneg (g : Fin 6) (j : ℕ) {d : ℕ}
    (X : Fin d → FiniteMeasure ℝ) :
    0 ≤ physicalSourceCover g j X := by
  unfold physicalSourceCover
  dsimp only
  split_ifs with hcap hk0 hk1
  · refine mul_nonneg (physicalSourceRadialMask_nonneg g j d _) ?_
    exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _)
  · refine mul_nonneg (physicalSourceRadialMask_nonneg g j d _) ?_
    refine setIntegral_nonneg measurableSet_Ioc (fun q _ => ?_)
    split_ifs <;> norm_num
  · refine mul_nonneg (physicalSourceRadialMask_nonneg g j d _) ?_
    exact Nat.cast_nonneg _
  · exact le_refl 0

lemma trialBaseMask_nonneg (Y : Fin 39 → FiniteMeasure ℝ) :
    0 ≤ trialBaseMask Y := by
  unfold trialBaseMask; dsimp only
  split_ifs <;> norm_num

lemma trialBaseMask_le_one (Y : Fin 39 → FiniteMeasure ℝ) :
    trialBaseMask Y ≤ 1 := by
  unfold trialBaseMask; dsimp only
  split_ifs <;> norm_num

lemma trialEnlargedMask_nonneg (Y : Fin 39 → FiniteMeasure ℝ) :
    0 ≤ trialEnlargedMask Y := by
  unfold trialEnlargedMask; dsimp only
  split_ifs <;> norm_num

lemma trialEnlargedMask_le_one (Y : Fin 39 → FiniteMeasure ℝ) :
    trialEnlargedMask Y ≤ 1 := by
  unfold trialEnlargedMask; dsimp only
  split_ifs <;> norm_num

/-- Cell-level upper bound on `physicalSourceFaceWeight Y` depending only on the radial sum `rY`. -/
noncomputable def faceWeightCell (rY : ℕ) : ℝ :=
  if rY ≤ 89524 then (1 : ℝ)
  else if rY ≤ 89914 then (24777924435 / 25000000000 : ℝ)
  else (843183 / 1000000000 : ℝ)

lemma faceWeightCell_nonneg (rY : ℕ) : 0 ≤ faceWeightCell rY := by
  unfold faceWeightCell
  split_ifs <;> norm_num

lemma faceWeightCell_le_one (rY : ℕ) : faceWeightCell rY ≤ 1 := by
  unfold faceWeightCell
  split_ifs <;> norm_num

lemma physicalSourceFaceWeight_le_faceWeightCell (Y : Fin 39 → FiniteMeasure ℝ) :
    physicalSourceFaceWeight Y ≤ faceWeightCell (∑ k : Fin 39, trialCellIndex (Y k)) :=
  physicalSourceFaceWeight_le_cell Y

/-- When all 39 coordinates of `Y` have cap at most `46580 * trialMesh`, `trialMarginal i Y`
equals `outerShellPrefix 2` exactly (independent of `i`). -/
lemma trialMarginal_eq_outerShellPrefix_two_of_cap46580 (i : Fin 40)
    (Y : Fin 39 → FiniteMeasure ℝ)
    (hcap : ∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((46580 : ℝ) * (trialMesh : ℝ))) = 0) :
    trialMarginal i Y = outerShellPrefix 2 (fun k => trialCellIndex (Y k)) := by
  rw [trialMarginal_eq_sum_shells]
  have h49 : ∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((49152 : ℝ) * (trialMesh : ℝ))) = 0 := by
    intro k
    refine measure_mono_null (Set.Ioi_subset_Ioi ?_) (hcap k)
    have hh := trialMesh_pos
    nlinarith
  have h68 : ∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((68225 : ℝ) * (trialMesh : ℝ))) = 0 := by
    intro k
    refine measure_mono_null (Set.Ioi_subset_Ioi ?_) (h49 k)
    have hh := trialMesh_pos
    nlinarith
  rw [ite_eq_left_of_eq_true _ _ (eq_true h68),
    ite_eq_left_of_eq_true _ _ (eq_true h49),
    ite_eq_left_of_eq_true _ _ (eq_true hcap)]
  rfl

/-- When all 39 coordinates of `Y` have cap at most `49152 * trialMesh`, `trialMarginal i Y ^ 2`
is bounded by `outerShellPrefix 1 ^ 2 + outerShellPrefix 2 ^ 2`. -/
lemma trialMarginal_sq_le_outerShellPrefix_of_cap49152 (i : Fin 40)
    (Y : Fin 39 → FiniteMeasure ℝ)
    (hcap : ∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((49152 : ℝ) * (trialMesh : ℝ))) = 0) :
    trialMarginal i Y ^ 2 ≤
      outerShellPrefix 1 (fun k => trialCellIndex (Y k)) ^ 2 +
        outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2 := by
  rw [trialMarginal_eq_sum_shells]
  have h68 : ∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((68225 : ℝ) * (trialMesh : ℝ))) = 0 := by
    intro k
    refine measure_mono_null (Set.Ioi_subset_Ioi ?_) (hcap k)
    have hh := trialMesh_pos
    nlinarith
  rw [ite_eq_left_of_eq_true _ _ (eq_true h68),
    ite_eq_left_of_eq_true _ _ (eq_true hcap)]
  by_cases h46 : ∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((46580 : ℝ) * (trialMesh : ℝ))) = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h46)]
    change outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2 ≤ _
    nlinarith [sq_nonneg (outerShellPrefix 1 (fun k => trialCellIndex (Y k)))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h46), add_zero]
    change outerShellPrefix 1 (fun k => trialCellIndex (Y k)) ^ 2 ≤ _
    nlinarith [sq_nonneg (outerShellPrefix 2 (fun k => trialCellIndex (Y k)))]

lemma physicalSourceOuterRoot_le_of_uniform (g : Fin 6) (j : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i : Fin 40,
      ∫⁻ X : Fin 40 → FiniteMeasure ℝ,
        ENNReal.ofReal (physicalSourceCover g j X *
          physicalSourceFaceWeight (i.removeNth X) * trialStepFunction X ^ 2)
        ∂Measure.pi (fun _ : Fin 40 => trialPhysicalMeasure) ≤ ENNReal.ofReal B) :
    physicalSourceOuterRoot g j ≤ (40 * B) / trialPhysicalNormalizer := by
  unfold physicalSourceOuterRoot
  refine div_le_div_of_nonneg_right ?_ trialPhysicalNormalizer_pos.le
  calc ∑ i : Fin 40,
        ∫ X : Fin 40 → FiniteMeasure ℝ,
          physicalSourceCover g j X * physicalSourceFaceWeight (i.removeNth X) *
            trialStepFunction X ^ 2
          ∂Measure.pi (fun _ : Fin 40 => trialPhysicalMeasure)
      ≤ ∑ _i : Fin 40, B := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        refine integral_le_of_lintegral_le (fun X => ?_) hB (h i)
        exact mul_nonneg (mul_nonneg (physicalSourceCover_nonneg g j X)
          (physicalSourceFaceWeight_nonneg _)) (sq_nonneg _)
    _ = 40 * B := by simp

lemma physicalSourceOuterFace_le_of_uniform (g : Fin 6) (j : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i : Fin 40,
      ∫⁻ X : Fin 40 → FiniteMeasure ℝ,
        ENNReal.ofReal (physicalSourceCover g j X *
          physicalSourceFaceWeight (i.removeNth X) * trialMarginal i (i.removeNth X) ^ 2)
        ∂Measure.pi (fun _ : Fin 40 => trialPhysicalMeasure) ≤ ENNReal.ofReal B) :
    physicalSourceOuterFace g j ≤ (40 * B) / trialPhysicalNormalizer := by
  unfold physicalSourceOuterFace
  refine div_le_div_of_nonneg_right ?_ trialPhysicalNormalizer_pos.le
  calc ∑ i : Fin 40,
        ∫ X : Fin 40 → FiniteMeasure ℝ,
          physicalSourceCover g j X * physicalSourceFaceWeight (i.removeNth X) *
            trialMarginal i (i.removeNth X) ^ 2
          ∂Measure.pi (fun _ : Fin 40 => trialPhysicalMeasure)
      ≤ ∑ _i : Fin 40, B := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        refine integral_le_of_lintegral_le (fun X => ?_) hB (h i)
        exact mul_nonneg (mul_nonneg (physicalSourceCover_nonneg g j X)
          (physicalSourceFaceWeight_nonneg _)) (sq_nonneg _)
    _ = 40 * B := by simp

lemma physicalSourceInnerMass_le_of_uniform (g : Fin 6) (j : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i : Fin 40,
      ∫⁻ Y : Fin 39 → FiniteMeasure ℝ,
        ENNReal.ofReal ((if g.val < 4 then trialBaseMask Y else trialEnlargedMask Y) *
          physicalSourceCover g j Y * trialMarginal i Y ^ 2)
        ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure) ≤ ENNReal.ofReal B) :
    physicalSourceInnerMass g j ≤ (40 * B) / trialPhysicalNormalizer := by
  unfold physicalSourceInnerMass
  refine div_le_div_of_nonneg_right ?_ trialPhysicalNormalizer_pos.le
  calc ∑ i : Fin 40,
        ∫ Y : Fin 39 → FiniteMeasure ℝ,
          (if g.val < 4 then trialBaseMask Y else trialEnlargedMask Y) *
            physicalSourceCover g j Y * trialMarginal i Y ^ 2
          ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure)
      ≤ ∑ _i : Fin 40, B := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        refine integral_le_of_lintegral_le (fun Y => ?_) hB (h i)
        refine mul_nonneg (mul_nonneg ?_ (physicalSourceCover_nonneg g j Y)) (sq_nonneg _)
        split_ifs
        · exact trialBaseMask_nonneg Y
        · exact trialEnlargedMask_nonneg Y
    _ = 40 * B := by simp

end BasicCapAndMask

section Kind0Reduction

/-- Single-coordinate unmarked cell weight for `kind = 0`: integral of
`exp (θ * (X.mass - X(Ioc 0 a)))` on `{X | X(Ioi c) = 0 ∧ trialCellIndex X = n}`. -/
noncomputable def kind0Weight0 (a c θ : ℝ) (n : ℕ) : ℝ :=
  (∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n},
      ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))
      ∂trialPhysicalMeasure).toReal

/-- Single-coordinate marked cell weight for `kind = 0`: integral of
`unweightedCount X (Ioc a b) * exp (θ * (X.mass - X(Ioc 0 a)))` on
`{X | X(Ioi c) = 0 ∧ trialCellIndex X = n}`. -/
noncomputable def kind0Weight1 (a b c θ : ℝ) (n : ℕ) : ℝ :=
  (∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n},
      (unweightedCount X) (Set.Ioc a b) *
        ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))
      ∂trialPhysicalMeasure).toReal

lemma kind0Weight0_nonneg (a c θ : ℝ) (n : ℕ) : 0 ≤ kind0Weight0 a c θ n :=
  ENNReal.toReal_nonneg

lemma kind0Weight1_nonneg (a b c θ : ℝ) (n : ℕ) : 0 ≤ kind0Weight1 a b c θ n :=
  ENNReal.toReal_nonneg

/-- Exact algebraic factorization of the `kind = 0` exponential tilt across coordinates. -/
lemma kind0_exp_factor {d : ℕ} (X : Fin d → FiniteMeasure ℝ) (a b θ μ T : ℝ) :
    Real.exp (θ * ((∑ i : Fin d, ((X i).mass : ℝ)) + (μ - 1) * b - T -
        ∑ i : Fin d, (X i : Measure ℝ).real (Set.Ioc (0 : ℝ) a))) =
      Real.exp (θ * ((μ - 1) * b - T)) *
        ∏ i : Fin d, Real.exp (θ * (((X i).mass : ℝ) -
          (X i : Measure ℝ).real (Set.Ioc (0 : ℝ) a))) := by
  rw [← Real.exp_sum, ← Real.exp_add]
  congr 1
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  ring

/-- Exact Laplace transform of the `kind = 0` unmarked single-coordinate measure with tilt `s > 0`:
`∫⁻ X in {X | X(Ioi c) = 0}, exp(θ * (X.mass - X(Ioc 0 a)) - s * X.mass) dμ
= a * exp(γ - Ein(s * a)) * exp(∫ u in Ioc a c, exp((θ - s) * u) / u)`. -/
lemma kind0_laplace_exact {a c θ s : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hc : c ≤ (trialLargestCap : ℝ)) (hs : 0 < s) :
    ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0},
        ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)) -
          s * (X.mass : ℝ))) ∂trialPhysicalMeasure =
      ENNReal.ofReal (a * Real.exp Real.eulerMascheroniConstant *
        Real.exp (-(∫ v in Set.Ioc (0 : ℝ) (s * a), (1 - Real.exp (-v)) / v)) *
        Real.exp (∫ u in Set.Ioc a c, Real.exp ((θ - s) * u) / u)) := by
  have hrewrite : ∀ X : FiniteMeasure ℝ,
      ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)) -
          s * (X.mass : ℝ))) =
        ENNReal.ofReal (Real.exp (-θ * (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))) *
          ENNReal.ofReal (Real.exp ((θ - s) * (X.mass : ℝ))) := by
    intro X
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2; ring
  simp_rw [hrewrite]
  have hg : Measurable (fun m : ℝ => ENNReal.ofReal (Real.exp ((θ - s) * m))) :=
    ((measurable_const.mul measurable_id).exp).ennreal_ofReal
  rw [trialPhysicalMeasure_split_exp_low ha hac hc _ hg]
  have hinner : ∀ (n : ℕ) (t : ℝ),
      ENNReal.ofReal (dickmanRho (t / a) * Real.exp (-θ * t)) *
        ∫⁻ u : Fin n → ℝ, ENNReal.ofReal (Real.exp ((θ - s) * (t + ∑ k : Fin n, u k)))
          ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))) =
      ENNReal.ofReal (dickmanRho (t / a) * Real.exp (-s * t)) *
        (∫⁻ u : ℝ, ENNReal.ofReal (Real.exp ((θ - s) * u)) ∂(logIntensity a c : Measure ℝ)) ^ n := by
    intro n t
    have hprod : ∀ u : Fin n → ℝ,
        ENNReal.ofReal (Real.exp ((θ - s) * (t + ∑ k : Fin n, u k))) =
          ENNReal.ofReal (Real.exp ((θ - s) * t)) *
            ∏ k : Fin n, ENNReal.ofReal (Real.exp ((θ - s) * u k)) := by
      intro u
      rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => Real.exp_nonneg _),
        ← Real.exp_sum, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      rw [← Finset.mul_sum]; ring
    simp_rw [hprod]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [lintegral_pi_fintype_prod (fun _ : Fin n => (logIntensity a c : Measure ℝ))
      (fun _ u => ENNReal.ofReal (Real.exp ((θ - s) * u)))
      (fun _ => ((measurable_const.mul measurable_id).exp).ennreal_ofReal)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (dickmanRho_nonneg _) (Real.exp_nonneg _))]
    congr 2
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  simp_rw [hinner]
  have hlog_int : ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp ((θ - s) * u)) ∂(logIntensity a c : Measure ℝ) =
      ENNReal.ofReal (∫ u in Set.Ioc a c, Real.exp ((θ - s) * u) / u) := by
    rw [logIntensity_toMeasure ha]
    have hinv_m : Measurable (fun u : ℝ => ENNReal.ofReal (1 / u)) :=
      (measurable_const.div measurable_id).ennreal_ofReal
    have hexp_m : Measurable (fun u : ℝ => ENNReal.ofReal (Real.exp ((θ - s) * u))) :=
      ((measurable_const.mul measurable_id).exp).ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul _ hinv_m hexp_m]
    have hmul_eq : ∀ u : ℝ, u ∈ Set.Ioc a c →
        ENNReal.ofReal (1 / u) * ENNReal.ofReal (Real.exp ((θ - s) * u)) =
          ENNReal.ofReal (Real.exp ((θ - s) * u) / u) := by
      intro u hu
      have hu_pos : 0 < u := ha.trans hu.1
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    simp only [Pi.mul_apply]
    rw [setLIntegral_congr_fun measurableSet_Ioc hmul_eq]
    have hint : IntegrableOn (fun u : ℝ => Real.exp ((θ - s) * u) / u) (Set.Ioc a c) := by
      have hcont : ContinuousOn (fun u : ℝ => Real.exp ((θ - s) * u) / u) (Set.Icc a c) :=
        (Continuous.continuousOn (Real.continuous_exp.comp (continuous_const.mul continuous_id))).div
          continuousOn_id (fun u hu => (ha.trans_le hu.1).ne')
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [ofReal_integral_eq_lintegral_ofReal hint]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu_pos : 0 < u := ha.trans hu.1
    positivity
  have ht_int : ∫⁻ t : ℝ, ENNReal.ofReal (dickmanRho (t / a) * Real.exp (-s * t)) =
      ENNReal.ofReal (a * Real.exp Real.eulerMascheroniConstant *
        Real.exp (-(∫ v in Set.Ioc (0 : ℝ) (s * a), (1 - Real.exp (-v)) / v))) := by
    have hsupp : ∀ t : ℝ, t ≤ 0 → dickmanRho (t / a) * Real.exp (-s * t) = 0 := by
      intro t ht
      have hdiv : t / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht ha.le
      rw [dickmanRho_of_nonpos hdiv, zero_mul]
    have hlhs_Ioi : ∫⁻ t : ℝ, ENNReal.ofReal (dickmanRho (t / a) * Real.exp (-s * t)) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (dickmanRho (t / a) * Real.exp (-s * t)) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr (fun t => ?_)
      by_cases ht : 0 < t
      · simp [ht]
      · rw [Set.indicator_of_notMem (by simp [Set.mem_Ioi, ht]), hsupp t (not_lt.mp ht), ENNReal.ofReal_zero]
    rw [hlhs_Ioi]
    have hint_t : IntegrableOn (fun t : ℝ => dickmanRho (t / a) * Real.exp (-s * t)) (Set.Ioi (0 : ℝ)) := by
      have hexp := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
      refine Integrable.mono' hexp ?_ ?_
      · exact ((dickmanRho_measurable.comp (measurable_id.div_const a)).mul
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        rw [Real.norm_of_nonneg (mul_nonneg (dickmanRho_nonneg _) (Real.exp_nonneg _))]
        exact mul_le_of_le_one_left (Real.exp_nonneg _) (dickmanRho_le_one _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t (Eventually.of_forall (fun t =>
      mul_nonneg (dickmanRho_nonneg _) (Real.exp_nonneg _)))]
    congr 1
    have hchg : ∫ t in Set.Ioi (0 : ℝ), dickmanRho (t / a) * Real.exp (-s * t) =
        a * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(s * a) * u) * dickmanRho u := by
      have hscale := integral_comp_mul_left_Ioi (fun t : ℝ => dickmanRho (t / a) * Real.exp (-s * t)) 0 ha
      have hzero : a * (0 : ℝ) = 0 := mul_zero a
      rw [hzero] at hscale
      have hinv : ∫ t in Set.Ioi (0 : ℝ), dickmanRho (t / a) * Real.exp (-s * t) =
          a * ∫ u in Set.Ioi (0 : ℝ), dickmanRho ((a * u) / a) * Real.exp (-s * (a * u)) := by
        have h1 : a⁻¹ * ∫ t in Set.Ioi (0 : ℝ), dickmanRho (t / a) * Real.exp (-s * t) =
            ∫ u in Set.Ioi (0 : ℝ), dickmanRho ((a * u) / a) * Real.exp (-s * (a * u)) := by
          simpa [smul_eq_mul] using hscale.symm
        calc ∫ t in Set.Ioi (0 : ℝ), dickmanRho (t / a) * Real.exp (-s * t)
            = a * (a⁻¹ * ∫ t in Set.Ioi (0 : ℝ), dickmanRho (t / a) * Real.exp (-s * t)) := by
              rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
          _ = a * ∫ u in Set.Ioi (0 : ℝ), dickmanRho ((a * u) / a) * Real.exp (-s * (a * u)) := by
              rw [h1]
      rw [hinv]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
      rw [mul_div_cancel_left₀ u ha.ne']
      ring_nf
    rw [hchg, dickmanRho_laplace (mul_pos hs ha)]
    ring
  have hmeas_t : Measurable (fun t : ℝ => ENNReal.ofReal (dickmanRho (t / a) * Real.exp (-s * t))) :=
    ((dickmanRho_measurable.comp (measurable_id.div_const a)).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).ennreal_ofReal
  have hpull : ∀ n : ℕ,
      ∫⁻ t : ℝ, ENNReal.ofReal (dickmanRho (t / a) * Real.exp (-s * t)) *
          (∫⁻ u : ℝ, ENNReal.ofReal (Real.exp ((θ - s) * u)) ∂(logIntensity a c : Measure ℝ)) ^ n =
        (∫⁻ t : ℝ, ENNReal.ofReal (dickmanRho (t / a) * Real.exp (-s * t))) *
          (∫⁻ u : ℝ, ENNReal.ofReal (Real.exp ((θ - s) * u)) ∂(logIntensity a c : Measure ℝ)) ^ n := by
    intro n
    exact lintegral_mul_const _ hmeas_t
  simp_rw [hpull, ht_int, hlog_int]
  set A : ℝ := a * Real.exp Real.eulerMascheroniConstant *
    Real.exp (-(∫ v in Set.Ioc (0 : ℝ) (s * a), (1 - Real.exp (-v)) / v))
  set I : ℝ := ∫ u in Set.Ioc a c, Real.exp ((θ - s) * u) / u
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hI_nn : 0 ≤ I := by
    refine setIntegral_nonneg measurableSet_Ioc (fun u hu => ?_)
    have hu_pos : 0 < u := ha.trans hu.1
    positivity
  have hseries : ∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ *
      (ENNReal.ofReal A * ENNReal.ofReal I ^ n) =
      ENNReal.ofReal A * ENNReal.ofReal (Real.exp I) := by
    have hfactor : ∀ n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ * (ENNReal.ofReal A * ENNReal.ofReal I ^ n) =
        ENNReal.ofReal A * (ENNReal.ofReal (I ^ n / (Nat.factorial n : ℝ))) := by
      intro n
      rw [← ENNReal.ofReal_pow hI_nn, ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)),
        ENNReal.ofReal_natCast, div_eq_mul_inv]
      ring
    simp_rw [hfactor]
    rw [ENNReal.tsum_mul_left]
    congr 1
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (Real.summable_pow_div_factorial I)]
  rw [hseries, ← ENNReal.ofReal_mul hA_nn]

/-- Exact Laplace transform of the `kind = 0` marked single-coordinate measure with tilt `s > 0`. -/
lemma kind0_marked_laplace_exact {a b c θ s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ (trialLargestCap : ℝ)) (hs : 0 < s) :
    ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0},
        (unweightedCount X) (Set.Ioc a b) *
          ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)) -
            s * (X.mass : ℝ))) ∂trialPhysicalMeasure =
      ENNReal.ofReal ((∫ q in Set.Ioc a b, Real.exp ((θ - s) * q) / q) *
        (a * Real.exp Real.eulerMascheroniConstant *
          Real.exp (-(∫ v in Set.Ioc (0 : ℝ) (s * a), (1 - Real.exp (-v)) / v)) *
          Real.exp (∫ u in Set.Ioc a c, Real.exp ((θ - s) * u) / u))) := by
  have hrewrite : ∀ X : FiniteMeasure ℝ,
      (unweightedCount X) (Set.Ioc a b) *
        ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)) -
          s * (X.mass : ℝ))) =
        (unweightedCount X) (Set.Ioc a b) *
          ENNReal.ofReal (Real.exp (-θ * (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))) *
            ENNReal.ofReal (Real.exp ((θ - s) * (X.mass : ℝ))) := by
    intro X
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 3; ring
  simp_rw [hrewrite]
  have hg : Measurable (fun m : ℝ => ENNReal.ofReal (Real.exp ((θ - s) * m))) :=
    ((measurable_const.mul measurable_id).exp).ennreal_ofReal
  rw [trialPhysicalMeasure_split_exp_low_marked ha hab hbc hc _ hg]
  have hq_pull : ∀ q : ℝ, q ∈ Set.Ioc a b →
      ENNReal.ofReal q⁻¹ *
        ∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ *
          ∫⁻ t : ℝ, ENNReal.ofReal (dickmanRho (t / a) * Real.exp (-θ * t)) *
            ∫⁻ u : Fin n → ℝ, ENNReal.ofReal (Real.exp ((θ - s) * (t + q + ∑ k : Fin n, u k)))
              ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))) =
      ENNReal.ofReal (Real.exp ((θ - s) * q) / q) *
        ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0},
          ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)) -
            s * (X.mass : ℝ))) ∂trialPhysicalMeasure := by
    intro q hq
    have hq_pos : 0 < q := ha.trans hq.1
    have hbase := trialPhysicalMeasure_split_exp_low (θ := θ) ha (hab.trans hbc) hc _ hg
    have hrew2 : ∀ X : FiniteMeasure ℝ,
        ENNReal.ofReal (Real.exp (-θ * (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))) *
          ENNReal.ofReal (Real.exp ((θ - s) * (X.mass : ℝ))) =
        ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)) -
          s * (X.mass : ℝ))) := by
      intro X
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2; ring
    simp_rw [hrew2] at hbase
    rw [hbase]
    have hstep : ∀ n : ℕ,
        ∫⁻ t : ℝ, ENNReal.ofReal (dickmanRho (t / a) * Real.exp (-θ * t)) *
          ∫⁻ u : Fin n → ℝ, ENNReal.ofReal (Real.exp ((θ - s) * (t + q + ∑ k : Fin n, u k)))
            ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))) =
        ENNReal.ofReal (Real.exp ((θ - s) * q)) *
          ∫⁻ t : ℝ, ENNReal.ofReal (dickmanRho (t / a) * Real.exp (-θ * t)) *
            ∫⁻ u : Fin n → ℝ, ENNReal.ofReal (Real.exp ((θ - s) * (t + ∑ k : Fin n, u k)))
              ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))) := by
      intro n
      have hfactor_u : ∀ (t : ℝ) (u : Fin n → ℝ),
          ENNReal.ofReal (Real.exp ((θ - s) * (t + q + ∑ k : Fin n, u k))) =
            ENNReal.ofReal (Real.exp ((θ - s) * q)) *
              ENNReal.ofReal (Real.exp ((θ - s) * (t + ∑ k : Fin n, u k))) := by
        intro t u
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        congr 2; ring
      simp_rw [hfactor_u]
      have hmeas_u : ∀ t : ℝ, Measurable (fun u : Fin n → ℝ =>
          ENNReal.ofReal (Real.exp ((θ - s) * (t + ∑ k : Fin n, u k)))) := fun t =>
        ((measurable_const.mul (measurable_const.add
          (Finset.measurable_sum Finset.univ (fun k _ => measurable_pi_apply k)))).exp).ennreal_ofReal
      simp_rw [lintegral_const_mul _ (hmeas_u _)]
      have hcomm : ∀ t : ℝ,
          ENNReal.ofReal (dickmanRho (t / a) * Real.exp (-θ * t)) *
            (ENNReal.ofReal (Real.exp ((θ - s) * q)) *
              ∫⁻ u : Fin n → ℝ, ENNReal.ofReal (Real.exp ((θ - s) * (t + ∑ k : Fin n, u k)))
                ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ)))) =
          ENNReal.ofReal (Real.exp ((θ - s) * q)) *
            (ENNReal.ofReal (dickmanRho (t / a) * Real.exp (-θ * t)) *
              ∫⁻ u : Fin n → ℝ, ENNReal.ofReal (Real.exp ((θ - s) * (t + ∑ k : Fin n, u k)))
                ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ)))) := fun t => by ring
      simp_rw [hcomm]
      rw [lintegral_const_mul]
      refine ((dickmanRho_measurable.comp (measurable_id.div_const a)).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).ennreal_ofReal.mul ?_
      refine Measurable.lintegral_prod_right'
        (f := fun p : ℝ × (Fin n → ℝ) => ENNReal.ofReal (Real.exp ((θ - s) * (p.1 + ∑ k : Fin n, p.2 k)))) ?_
      exact ((measurable_const.mul (measurable_fst.add
        (Finset.measurable_sum Finset.univ (fun k _ => (measurable_pi_apply k).comp measurable_snd)))).exp).ennreal_ofReal
    simp_rw [hstep]
    have hpull2 : ∀ n : ℕ,
        ((Nat.factorial n : ℝ≥0∞))⁻¹ * (ENNReal.ofReal (Real.exp ((θ - s) * q)) *
          ∫⁻ t : ℝ, ENNReal.ofReal (dickmanRho (t / a) * Real.exp (-θ * t)) *
            ∫⁻ u : Fin n → ℝ, ENNReal.ofReal (Real.exp ((θ - s) * (t + ∑ k : Fin n, u k)))
              ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ)))) =
        ENNReal.ofReal (Real.exp ((θ - s) * q)) *
          (((Nat.factorial n : ℝ≥0∞))⁻¹ *
            ∫⁻ t : ℝ, ENNReal.ofReal (dickmanRho (t / a) * Real.exp (-θ * t)) *
              ∫⁻ u : Fin n → ℝ, ENNReal.ofReal (Real.exp ((θ - s) * (t + ∑ k : Fin n, u k)))
                ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ)))) := fun n => by ring
    simp_rw [hpull2]
    rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; ring
  rw [setLIntegral_congr_fun measurableSet_Ioc hq_pull]
  rw [kind0_laplace_exact ha (hab.trans hbc) hc hs]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  have hint_q : IntegrableOn (fun q : ℝ => Real.exp ((θ - s) * q) / q) (Set.Ioc a b) := by
    have hcont : ContinuousOn (fun q : ℝ => Real.exp ((θ - s) * q) / q) (Set.Icc a b) :=
      (Continuous.continuousOn (Real.continuous_exp.comp (continuous_const.mul continuous_id))).div
        continuousOn_id (fun q hq => (ha.trans_le hq.1).ne')
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hq_nn : 0 ≤ ∫ q in Set.Ioc a b, Real.exp ((θ - s) * q) / q := by
    refine setIntegral_nonneg measurableSet_Ioc (fun q hq => ?_)
    have hq_pos : 0 < q := ha.trans hq.1
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint_q (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    have hq_pos : 0 < q := ha.trans hq.1
    positivity)]
  rw [← ENNReal.ofReal_mul hq_nn]

/-- Cell-level upper bound: `∑ n, kind0Weight0 a c θ n * exp(-s * n * h)` is bounded by
`exp(s * h)` times the exact continuous Laplace transform `kind0_laplace_exact`. -/
lemma sum_kind0Weight0_exp_le {a c θ s : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hc : c ≤ (trialLargestCap : ℝ)) (hs : 0 < s) (N : ℕ) :
    ∑ n ∈ Finset.range N, kind0Weight0 a c θ n * Real.exp (-s * (n : ℝ) * (trialMesh : ℝ)) ≤
      Real.exp (s * (trialMesh : ℝ)) *
        (a * Real.exp Real.eulerMascheroniConstant *
          Real.exp (-(∫ v in Set.Ioc (0 : ℝ) (s * a), (1 - Real.exp (-v)) / v)) *
          Real.exp (∫ u in Set.Ioc a c, Real.exp ((θ - s) * u) / u)) := by
  have hh := trialMesh_pos
  have hterm : ∀ n : ℕ,
      ENNReal.ofReal (kind0Weight0 a c θ n * Real.exp (-s * (n : ℝ) * (trialMesh : ℝ))) ≤
        ENNReal.ofReal (Real.exp (s * (trialMesh : ℝ))) *
          ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n},
            ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)) -
              s * (X.mass : ℝ))) ∂trialPhysicalMeasure := by
    intro n
    rw [ENNReal.ofReal_mul (kind0Weight0_nonneg a c θ n)]
    unfold kind0Weight0
    have h1 : ENNReal.ofReal (∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n},
        ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))
        ∂trialPhysicalMeasure).toReal ≤
        ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n},
          ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))
          ∂trialPhysicalMeasure := ENNReal.ofReal_toReal_le
    calc ENNReal.ofReal _ * ENNReal.ofReal (Real.exp (-s * (n : ℝ) * (trialMesh : ℝ)))
        ≤ (∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n},
            ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))
            ∂trialPhysicalMeasure) *
            ENNReal.ofReal (Real.exp (-s * (n : ℝ) * (trialMesh : ℝ))) :=
          mul_le_mul' h1 le_rfl
      _ = ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n},
            ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)) -
              s * (n : ℝ) * (trialMesh : ℝ))) ∂trialPhysicalMeasure := by
          rw [mul_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr (fun X => ?_)
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          congr 2; ring
      _ ≤ ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n},
            ENNReal.ofReal (Real.exp (s * (trialMesh : ℝ))) *
              ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)) -
                s * (X.mass : ℝ))) ∂trialPhysicalMeasure := by
          refine setLIntegral_mono' ?_ (fun X hX => ?_)
          · exact ((measurableSet_singleton 0).preimage
              ((Measure.measurable_coe measurableSet_Ioi).comp measurable_subtype_coe)).inter
              ((measurableSet_singleton n).preimage measurable_trialCellIndex)
          · rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            have hcell := (trialCellIndex_eq_iff X n).mp hX.2
            have hlt : (X.mass : ℝ) ≤ ((n : ℝ) + 1) * (trialMesh : ℝ) := by
              have hlt' := hcell.2
              push_cast at hlt'
              exact hlt'.le
            nlinarith
      _ = ENNReal.ofReal (Real.exp (s * (trialMesh : ℝ))) *
            ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n},
              ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)) -
                s * (X.mass : ℝ))) ∂trialPhysicalMeasure := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hsum_le : ENNReal.ofReal (∑ n ∈ Finset.range N,
      kind0Weight0 a c θ n * Real.exp (-s * (n : ℝ) * (trialMesh : ℝ))) ≤
      ENNReal.ofReal (Real.exp (s * (trialMesh : ℝ)) *
        (a * Real.exp Real.eulerMascheroniConstant *
          Real.exp (-(∫ v in Set.Ioc (0 : ℝ) (s * a), (1 - Real.exp (-v)) / v)) *
          Real.exp (∫ u in Set.Ioc a c, Real.exp ((θ - s) * u) / u))) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => mul_nonneg (kind0Weight0_nonneg a c θ n) (Real.exp_nonneg _))]
    calc ∑ n ∈ Finset.range N, ENNReal.ofReal (kind0Weight0 a c θ n * Real.exp (-s * (n : ℝ) * (trialMesh : ℝ)))
        ≤ ∑ n ∈ Finset.range N, ENNReal.ofReal (Real.exp (s * (trialMesh : ℝ))) *
            ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n},
              ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)) -
                s * (X.mass : ℝ))) ∂trialPhysicalMeasure :=
          Finset.sum_le_sum (fun n _ => hterm n)
      _ = ENNReal.ofReal (Real.exp (s * (trialMesh : ℝ))) *
            ∑ n ∈ Finset.range N,
              ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n},
                ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)) -
                  s * (X.mass : ℝ))) ∂trialPhysicalMeasure := by
          rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal (Real.exp (s * (trialMesh : ℝ))) *
            ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0},
              ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)) -
                s * (X.mass : ℝ))) ∂trialPhysicalMeasure := by
          refine mul_le_mul' le_rfl ?_
          rw [← lintegral_biUnion_finset (s := Finset.range N)
            (t := fun n => {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n})]
          · refine lintegral_mono_set (fun X hX => ?_)
            simp only [Set.mem_iUnion, Finset.mem_coe] at hX
            rcases hX with ⟨_, _, hXc, _⟩
            exact hXc
          · intro n₁ _ n₂ _ hne
            rw [Function.onFun, Set.disjoint_left]
            intro X h1 h2
            exact hne (h1.2.symm.trans h2.2)
          · intro n _
            exact ((measurableSet_singleton 0).preimage
              ((Measure.measurable_coe measurableSet_Ioi).comp measurable_subtype_coe)).inter
              ((measurableSet_singleton n).preimage measurable_trialCellIndex)
      _ = ENNReal.ofReal (Real.exp (s * (trialMesh : ℝ)) *
            (a * Real.exp Real.eulerMascheroniConstant *
              Real.exp (-(∫ v in Set.Ioc (0 : ℝ) (s * a), (1 - Real.exp (-v)) / v)) *
              Real.exp (∫ u in Set.Ioc a c, Real.exp ((θ - s) * u) / u))) := by
          rw [kind0_laplace_exact ha hac hc hs, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hrhs_nn : 0 ≤ Real.exp (s * (trialMesh : ℝ)) *
      (a * Real.exp Real.eulerMascheroniConstant *
        Real.exp (-(∫ v in Set.Ioc (0 : ℝ) (s * a), (1 - Real.exp (-v)) / v)) *
        Real.exp (∫ u in Set.Ioc a c, Real.exp ((θ - s) * u) / u)) := by positivity
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hsum_le

end Kind0Reduction

section Kind1Reduction

/-- Monotonicity of the cell-difference weight `trialCellWeight q n - trialCellWeight r n`:
decreasing `r` and increasing `q` increases the difference. -/
lemma trialCellWeight_sub_mono {r₁ r₂ q₁ q₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂)
    (hq : q₁ ≤ q₂) (hq₁ : 0 < q₁) (n : ℕ) :
    trialCellWeight q₁ n - trialCellWeight r₂ n ≤
      trialCellWeight q₂ n - trialCellWeight r₁ n := by
  have h1 : trialCellWeight q₁ n ≤ trialCellWeight q₂ n := trialCellWeight_mono_c hq₁ hq n
  have h2 : trialCellWeight r₁ n ≤ trialCellWeight r₂ n := trialCellWeight_mono_c hr₁ hr n
  linarith

/-- For `kind = 1`, on `q ∈ Ioc q_lo q_hi` with `r(q) = (T - q) / μ`, `r(q)` is decreasing in `q`,
so `trialCellWeight q n - trialCellWeight r(q) n ≤ trialCellWeight q_hi n - trialCellWeight r(q_hi) n`. -/
lemma kind1_cell_diff_subinterval_le {q q_hi T μ : ℝ} (hq : q ≤ q_hi) (hμ : 0 < μ)
    (hr_hi : 0 < (T - q_hi) / μ) (hq_pos : 0 < q) (n : ℕ) :
    trialCellWeight q n - trialCellWeight ((T - q) / μ) n ≤
      trialCellWeight q_hi n - trialCellWeight ((T - q_hi) / μ) n := by
  refine trialCellWeight_sub_mono hr_hi ?_ hq hq_pos n
  exact div_le_div_of_nonneg_right (by linarith) hμ.le

/-- Exact integral of `q⁻¹` over `Set.Ioc q_lo q_hi` equals `Real.log (q_hi / q_lo)`. -/
lemma lintegral_inv_Ioc {q_lo q_hi : ℝ} (hlo : 0 < q_lo) (hle : q_lo ≤ q_hi) :
    ∫⁻ q in Set.Ioc q_lo q_hi, ENNReal.ofReal q⁻¹ = ENNReal.ofReal (Real.log (q_hi / q_lo)) := by
  have hhi : 0 < q_hi := hlo.trans_le hle
  have hint : IntegrableOn (fun q : ℝ => q⁻¹) (Set.Ioc q_lo q_hi) := by
    have hcont : ContinuousOn (fun q : ℝ => q⁻¹) (Set.Icc q_lo q_hi) :=
      continuousOn_inv₀.mono (fun q hq => (hlo.trans_le hq.1).ne')
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    exact inv_nonneg.mpr (hlo.trans hq.1).le)]
  congr 1
  rw [← intervalIntegral.integral_of_le hle]
  exact integral_inv_of_pos hlo hhi

/-- On `N = physicalSourceCountMeasure X`, if `q ∈ Ioc r q` is an atom of coordinate `k`
and `2 ≤ N.real (Ioc r q)`, then after removing the atom `q` from coordinate `k`,
at least one coordinate `i : Fin d` has non-zero measure on `Ioc r q`. -/
lemma kind1_second_atom_indicator_le {d : ℕ} (X : Fin d → FiniteMeasure ℝ) (r q : ℝ)
    (hrq : r < q) (h2 : (2 : ℝ) ≤ (physicalSourceCountMeasure X + Measure.dirac q).real (Set.Ioc r q)) :
    (1 : ℝ≥0∞) ≤ ∑ i : Fin d,
      if (X i : Measure ℝ) (Set.Ioc r q) ≠ 0 then (1 : ℝ≥0∞) else 0 := by
  by_contra hlt
  push Not at hlt
  have hall_zero : ∀ i : Fin d, (X i : Measure ℝ) (Set.Ioc r q) = 0 := by
    intro i
    by_contra hne
    have hge : (1 : ℝ≥0∞) ≤ ∑ k : Fin d,
        if (X k : Measure ℝ) (Set.Ioc r q) ≠ 0 then (1 : ℝ≥0∞) else 0 := by
      have hterm : (if (X i : Measure ℝ) (Set.Ioc r q) ≠ 0 then (1 : ℝ≥0∞) else 0) = 1 := by
        simp [hne]
      calc (1 : ℝ≥0∞) = if (X i : Measure ℝ) (Set.Ioc r q) ≠ 0 then 1 else 0 := hterm.symm
        _ ≤ ∑ k : Fin d, if (X k : Measure ℝ) (Set.Ioc r q) ≠ 0 then (1 : ℝ≥0∞) else 0 :=
          Finset.single_le_sum (f := fun k : Fin d => if (X k : Measure ℝ) (Set.Ioc r q) ≠ 0 then (1 : ℝ≥0∞) else 0)
            (fun _ _ => bot_le) (Finset.mem_univ i)
    exact not_lt_of_ge hge hlt
  have hN0 : physicalSourceCountMeasure X (Set.Ioc r q) = 0 := by
    rw [physicalSourceCountMeasure_eq_sum]
    have hzero : ∀ s : Finset (Fin d), (∑ i ∈ s, unweightedCount (X i)) (Set.Ioc r q) = 0 := by
      intro s
      refine Finset.induction_on s (by simp) (fun a s' ha ih => ?_)
      rw [Finset.sum_insert ha, add_apply, ih, add_zero]
      exact unweightedCount_apply_zero_of_measure_zero measurableSet_Ioc (hall_zero a)
    exact hzero Finset.univ
  have hreal : (physicalSourceCountMeasure X + Measure.dirac q).real (Set.Ioc r q) = 1 := by
    rw [Measure.real, add_apply, hN0, zero_add, Measure.dirac_apply' q measurableSet_Ioc,
      Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hrq, le_refl q⟩)]
    simp
  linarith

end Kind1Reduction

section Kind2Reduction

/-- Single-coordinate `m`-th binomial factorial weight on cell `n` for `kind = 2`:
integral of `Nat.choose ⌊(unweightedCount X).real (Ioi a)⌋₊ m` on
`{X | X(Ioi c) = 0 ∧ trialCellIndex X = n}`. -/
noncomputable def kind2Weight (m : ℕ) (a c : ℝ) (n : ℕ) : ℝ :=
  (∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n},
      (Nat.choose ⌊(unweightedCount X).real (Set.Ioi a)⌋₊ m : ℝ≥0∞)
      ∂trialPhysicalMeasure).toReal

lemma kind2Weight_nonneg (m : ℕ) (a c : ℝ) (n : ℕ) : 0 ≤ kind2Weight m a c n :=
  ENNReal.toReal_nonneg

lemma kind2Weight_zero {a c : ℝ} (hc : 0 < c) (hc_le : c ≤ (trialLargestCap : ℝ)) (n : ℕ) :
    kind2Weight 0 a c n = trialCellWeight c n := by
  unfold kind2Weight
  simp only [Nat.choose_zero_right, Nat.cast_one, lintegral_const, one_mul,
    Measure.restrict_apply_univ]
  rw [trialPhysicalMeasure_cell hc hc_le n, ENNReal.toReal_ofReal (trialCellWeight_nonneg c n)]

/-- Combinatorial expansion of `Nat.choose (∑ i : Fin d, k i) 3` into the 3 partitions of 3:
`(3)`, `(2, 1)`, and `(1, 1, 1)`. -/
lemma choose_sum_three_eq {d : ℕ} (k : Fin d → ℕ) :
    Nat.choose (∑ i : Fin d, k i) 3 =
      ∑ v ∈ (Finset.univ : Finset (Fin d → Fin 4)).filter (fun v => ∑ i : Fin d, (v i).val = 3),
        ∏ i : Fin d, Nat.choose (k i) (v i).val :=
  choose_fin_sum_eq d k 3

/-- Exact Laplace transform of `kind2Weight m` with tilt `s > 0`:
for any `m : ℕ`, `∫⁻ X in {X | X(Ioi c) = 0}, choose ⌊N_X(Ioi a)⌋ m * exp(-s * X.mass) dμ
= (1 / m!) * (∫ v in Ioc a c, exp(-s * v) / v) ^ m *
  (a * exp(γ - Ein(s * a)) * exp(∫ u in Ioc a c, exp(-s * u) / u))`. -/
lemma kind2_laplace_exact {a c s : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hc : c ≤ (trialLargestCap : ℝ)) (hs : 0 < s) (m : ℕ) :
    ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0},
        (Nat.choose ⌊(unweightedCount X).real (Set.Ioi a)⌋₊ m : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-s * (X.mass : ℝ))) ∂trialPhysicalMeasure =
      ENNReal.ofReal (((∫ v in Set.Ioc a c, Real.exp (-s * v) / v) ^ m / (Nat.factorial m : ℝ)) *
        (a * Real.exp Real.eulerMascheroniConstant *
          Real.exp (-(∫ v in Set.Ioc (0 : ℝ) (s * a), (1 - Real.exp (-v)) / v)) *
          Real.exp (∫ u in Set.Ioc a c, Real.exp (-s * u) / u))) := by
  have hg : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-s * x))) :=
    ((measurable_const.mul measurable_id).exp).ennreal_ofReal
  rw [trialPhysicalMeasure_split_factorial ha hac hc m _ hg]
  have hbase_eq :
      ∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ *
        ∫⁻ t : ℝ, ENNReal.ofReal (dickmanRho (t / a)) *
          ∫⁻ u : Fin n → ℝ, ENNReal.ofReal (Real.exp (-s * (t + ∑ k : Fin n, u k)))
            ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))) =
      ENNReal.ofReal (a * Real.exp Real.eulerMascheroniConstant *
        Real.exp (-(∫ v in Set.Ioc (0 : ℝ) (s * a), (1 - Real.exp (-v)) / v)) *
        Real.exp (∫ u in Set.Ioc a c, Real.exp (-s * u) / u)) := by
    have h0 := kind0_laplace_exact (θ := 0) ha hac hc hs
    have hcongr_lhs : ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0},
        ENNReal.ofReal (Real.exp (0 * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)) -
          s * (X.mass : ℝ))) ∂trialPhysicalMeasure =
        ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0},
          ENNReal.ofReal (Real.exp (-0 * (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))) *
            ENNReal.ofReal (Real.exp (-s * (X.mass : ℝ))) ∂trialPhysicalMeasure := by
      refine lintegral_congr (fun X => ?_)
      simp
    rw [hcongr_lhs, trialPhysicalMeasure_split_exp_low ha hac hc (θ := 0) _ hg] at h0
    simpa using h0
  have hv_pull : ∀ v : Fin m → ℝ,
      ∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ *
        ∫⁻ t : ℝ, ENNReal.ofReal (dickmanRho (t / a)) *
          ∫⁻ u : Fin n → ℝ, ENNReal.ofReal (Real.exp (-s * (t + (∑ r : Fin m, v r) + ∑ k : Fin n, u k)))
            ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))) =
      (∏ r : Fin m, ENNReal.ofReal (Real.exp (-s * v r))) *
        ENNReal.ofReal (a * Real.exp Real.eulerMascheroniConstant *
          Real.exp (-(∫ v in Set.Ioc (0 : ℝ) (s * a), (1 - Real.exp (-v)) / v)) *
          Real.exp (∫ u in Set.Ioc a c, Real.exp (-s * u) / u)) := by
    intro v
    rw [← hbase_eq]
    have hprod_v : ∀ (n : ℕ) (t : ℝ) (u : Fin n → ℝ),
        ENNReal.ofReal (Real.exp (-s * (t + (∑ r : Fin m, v r) + ∑ k : Fin n, u k))) =
          (∏ r : Fin m, ENNReal.ofReal (Real.exp (-s * v r))) *
            ENNReal.ofReal (Real.exp (-s * (t + ∑ k : Fin n, u k))) := by
      intro n t u
      rw [← ENNReal.ofReal_prod_of_nonneg (fun r _ => Real.exp_nonneg _),
        ← Real.exp_sum, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      rw [← Finset.mul_sum]; ring
    simp_rw [hprod_v]
    have hstep : ∀ n : ℕ,
        ((Nat.factorial n : ℝ≥0∞))⁻¹ *
          ∫⁻ t : ℝ, ENNReal.ofReal (dickmanRho (t / a)) *
            ∫⁻ u : Fin n → ℝ, (∏ r : Fin m, ENNReal.ofReal (Real.exp (-s * v r))) *
              ENNReal.ofReal (Real.exp (-s * (t + ∑ k : Fin n, u k)))
              ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))) =
        (∏ r : Fin m, ENNReal.ofReal (Real.exp (-s * v r))) *
          (((Nat.factorial n : ℝ≥0∞))⁻¹ *
            ∫⁻ t : ℝ, ENNReal.ofReal (dickmanRho (t / a)) *
              ∫⁻ u : Fin n → ℝ, ENNReal.ofReal (Real.exp (-s * (t + ∑ k : Fin n, u k)))
                ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ)))) := by
      intro n
      have hfin : (∏ r : Fin m, ENNReal.ofReal (Real.exp (-s * v r))) ≠ ⊤ :=
        ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)
      simp_rw [lintegral_const_mul' _ _ hfin]
      have hcomm : ∀ t : ℝ,
          ENNReal.ofReal (dickmanRho (t / a)) *
            ((∏ r : Fin m, ENNReal.ofReal (Real.exp (-s * v r))) *
              ∫⁻ u : Fin n → ℝ, ENNReal.ofReal (Real.exp (-s * (t + ∑ k : Fin n, u k)))
                ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ)))) =
          (∏ r : Fin m, ENNReal.ofReal (Real.exp (-s * v r))) *
            (ENNReal.ofReal (dickmanRho (t / a)) *
              ∫⁻ u : Fin n → ℝ, ENNReal.ofReal (Real.exp (-s * (t + ∑ k : Fin n, u k)))
                ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ)))) := fun t => by ring
      simp_rw [hcomm]
      rw [lintegral_const_mul' _ _ hfin]
      ring
    simp_rw [hstep, ENNReal.tsum_mul_left]
  simp_rw [hv_pull]
  have hmeas_v : Measurable (fun v : Fin m → ℝ =>
      ∏ r : Fin m, ENNReal.ofReal (Real.exp (-s * v r))) :=
    Finset.measurable_prod Finset.univ (fun r _ =>
      ((measurable_const.mul (measurable_pi_apply r)).exp).ennreal_ofReal)
  rw [lintegral_mul_const _ hmeas_v]
  rw [lintegral_pi_fintype_prod (fun _ : Fin m => (logIntensity a c : Measure ℝ))
    (fun _ u => ENNReal.ofReal (Real.exp (-s * u)))
    (fun _ => ((measurable_const.mul measurable_id).exp).ennreal_ofReal)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hlog_m : ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-s * u)) ∂(logIntensity a c : Measure ℝ) =
      ENNReal.ofReal (∫ u in Set.Ioc a c, Real.exp (-s * u) / u) := by
    rw [logIntensity_toMeasure ha]
    have hinv_m : Measurable (fun u : ℝ => ENNReal.ofReal (1 / u)) :=
      (measurable_const.div measurable_id).ennreal_ofReal
    have hexp_m : Measurable (fun u : ℝ => ENNReal.ofReal (Real.exp (-s * u))) :=
      ((measurable_const.mul measurable_id).exp).ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul _ hinv_m hexp_m]
    have hmul_eq : ∀ u : ℝ, u ∈ Set.Ioc a c →
        ENNReal.ofReal (1 / u) * ENNReal.ofReal (Real.exp (-s * u)) =
          ENNReal.ofReal (Real.exp (-s * u) / u) := by
      intro u hu
      have hu_pos : 0 < u := ha.trans hu.1
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    simp only [Pi.mul_apply]
    rw [setLIntegral_congr_fun measurableSet_Ioc hmul_eq]
    have hint : IntegrableOn (fun u : ℝ => Real.exp (-s * u) / u) (Set.Ioc a c) := by
      have hcont : ContinuousOn (fun u : ℝ => Real.exp (-s * u) / u) (Set.Icc a c) :=
        (Continuous.continuousOn (Real.continuous_exp.comp (continuous_const.mul continuous_id))).div
          continuousOn_id (fun u hu => (ha.trans_le hu.1).ne')
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [ofReal_integral_eq_lintegral_ofReal hint]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu_pos : 0 < u := ha.trans hu.1
    positivity
  rw [hlog_m]
  have hIm_nn : 0 ≤ ∫ u in Set.Ioc a c, Real.exp (-s * u) / u := by
    refine setIntegral_nonneg measurableSet_Ioc (fun u hu => ?_)
    have hu_pos : 0 < u := ha.trans hu.1
    positivity
  rw [← ENNReal.ofReal_pow hIm_nn, ← mul_assoc,
    ← ENNReal.ofReal_natCast (Nat.factorial m),
    ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

end Kind2Reduction

end PrimeGap186
