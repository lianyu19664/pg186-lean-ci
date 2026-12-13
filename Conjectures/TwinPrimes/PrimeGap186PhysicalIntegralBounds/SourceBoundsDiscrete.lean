import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsEngine

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set Filter

namespace PrimeGap186

section CapSimplification

/-- For `g = 0` and any `r ≥ 89197`, the aligned cap index is at most `49152`. -/
lemma physicalSourceAlignedCapIndex_g0_le_49152 {r : ℕ} (hr : 89197 ≤ r) :
    physicalSourceAlignedCapIndex 0 r ≤ 49152 := by
  unfold physicalSourceAlignedCapIndex
  split_ifs <;> omega

/-- For `g = 1` and any `r ≥ 95599`, the aligned cap index equals `46580`. -/
lemma physicalSourceAlignedCapIndex_g1_eq_46580 {r : ℕ} (hr : 95599 ≤ r) :
    physicalSourceAlignedCapIndex 1 r = 46580 := by
  unfold physicalSourceAlignedCapIndex
  split_ifs <;> omega

/-- For `g = 2` and any `r ≥ 84931`, the aligned cap index is at most `44781` (hence `≤ 46580`). -/
lemma physicalSourceAlignedCapIndex_g2_le_46580 {r : ℕ} (hr : 84931 ≤ r) :
    physicalSourceAlignedCapIndex 2 r ≤ 46580 := by
  unfold physicalSourceAlignedCapIndex
  split_ifs <;> omega

/-- For `g = 3` and any `r ≥ 87195`, the aligned cap index equals `35265` (hence `≤ 46580`). -/
lemma physicalSourceAlignedCapIndex_g3_eq_35265 {r : ℕ} (hr : 87195 ≤ r) :
    physicalSourceAlignedCapIndex 3 r = 35265 := by
  unfold physicalSourceAlignedCapIndex
  split_ifs <;> omega

/-- For `g = 4` and any `r ≥ 85162`, the aligned cap index is at most `44976` (hence `≤ 46580`). -/
lemma physicalSourceAlignedCapIndex_g4_le_46580 {r : ℕ} (hr : 85162 ≤ r) :
    physicalSourceAlignedCapIndex 4 r ≤ 46580 := by
  unfold physicalSourceAlignedCapIndex
  split_ifs <;> omega

/-- For `g = 5` and any `r ≥ 87250`, the aligned cap index equals `35419` (hence `≤ 46580`). -/
lemma physicalSourceAlignedCapIndex_g5_eq_35419 {r : ℕ} (hr : 87250 ≤ r) :
    physicalSourceAlignedCapIndex 5 r = 35419 := by
  unfold physicalSourceAlignedCapIndex
  split_ifs <;> omega

/-- If `∀ k : Fin 39, Y k (Ioi (C * h)) = 0` with `C ≤ 46580`, then `trialMarginal i Y`
equals `outerShellPrefix 2 (fun k => trialCellIndex (Y k))`. -/
lemma trialMarginal_eq_outerShellPrefix_two_of_cap_le {C : ℕ} (hC : C ≤ 46580)
    (i : Fin 40) (Y : Fin 39 → FiniteMeasure ℝ)
    (hcap : ∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((C : ℝ) * (trialMesh : ℝ))) = 0) :
    trialMarginal i Y = outerShellPrefix 2 (fun k => trialCellIndex (Y k)) := by
  refine trialMarginal_eq_outerShellPrefix_two_of_cap46580 i Y (fun k => ?_)
  refine measure_mono_null (Set.Ioi_subset_Ioi ?_) (hcap k)
  have hCR : (C : ℝ) ≤ (46580 : ℝ) := by exact_mod_cast hC
  exact mul_le_mul_of_nonneg_right hCR trialMesh_pos.le

/-- If `∀ k : Fin 39, Y k (Ioi (C * h)) = 0` with `C ≤ 49152`, then `trialMarginal i Y ^ 2`
is bounded by `outerShellPrefix 1 ^ 2 + outerShellPrefix 2 ^ 2`. -/
lemma trialMarginal_sq_le_outerShellPrefix_of_cap_le {C : ℕ} (hC : C ≤ 49152)
    (i : Fin 40) (Y : Fin 39 → FiniteMeasure ℝ)
    (hcap : ∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((C : ℝ) * (trialMesh : ℝ))) = 0) :
    trialMarginal i Y ^ 2 ≤
      outerShellPrefix 1 (fun k => trialCellIndex (Y k)) ^ 2 +
        outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2 := by
  refine trialMarginal_sq_le_outerShellPrefix_of_cap49152 i Y (fun k => ?_)
  refine measure_mono_null (Set.Ioi_subset_Ioi ?_) (hcap k)
  have hCR : (C : ℝ) ≤ (49152 : ℝ) := by exact_mod_cast hC
  exact mul_le_mul_of_nonneg_right hCR trialMesh_pos.le

end CapSimplification

section ProductCellDisintegration

/-- Single-cell product measure disintegration on `Measure.pi`: for any family of measurable
functions `φ : Fin d → FiniteMeasure ℝ → ℝ≥0∞` and any cell tuple `j : Fin d → ℕ`, the
lintegral of `∏ k, φ k (X k)` restricted to `{X | ∀ k, trialCellIndex (X k) = j k}` equals
the product of the 1D restricted lintegrals. -/
lemma lintegral_pi_cell_prod {d : ℕ} (φ : Fin d → FiniteMeasure ℝ → ℝ≥0∞)
    (hφ : ∀ k, Measurable (φ k)) (j : Fin d → ℕ) :
    ∫⁻ X in {X : Fin d → FiniteMeasure ℝ | ∀ k : Fin d, trialCellIndex (X k) = j k},
        (∏ k : Fin d, φ k (X k))
        ∂Measure.pi (fun _ : Fin d => trialPhysicalMeasure) =
      ∏ k : Fin d,
        ∫⁻ x in {x : FiniteMeasure ℝ | trialCellIndex x = j k},
          φ k x ∂trialPhysicalMeasure := by
  have hset : {X : Fin d → FiniteMeasure ℝ | ∀ k : Fin d, trialCellIndex (X k) = j k} =
      Set.univ.pi (fun k : Fin d => {x : FiniteMeasure ℝ | trialCellIndex x = j k}) := by
    ext X
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
  have hmeas_k : ∀ k : Fin d, MeasurableSet {x : FiniteMeasure ℝ | trialCellIndex x = j k} :=
    fun k => (measurableSet_singleton (j k)).preimage measurable_trialCellIndex
  have hmeas_pi : MeasurableSet (Set.univ.pi (fun k : Fin d => {x : FiniteMeasure ℝ | trialCellIndex x = j k})) :=
    MeasurableSet.univ_pi hmeas_k
  rw [hset, ← lintegral_indicator hmeas_pi]
  have hind : ∀ X : Fin d → FiniteMeasure ℝ,
      (Set.univ.pi (fun k : Fin d => {x : FiniteMeasure ℝ | trialCellIndex x = j k})).indicator
          (fun X => ∏ k : Fin d, φ k (X k)) X =
        ∏ k : Fin d,
          ({x : FiniteMeasure ℝ | trialCellIndex x = j k}).indicator (φ k) (X k) := by
    intro X
    by_cases hX : X ∈ Set.univ.pi (fun k : Fin d => {x : FiniteMeasure ℝ | trialCellIndex x = j k})
    · rw [Set.indicator_of_mem hX]
      refine Finset.prod_congr rfl (fun k _ => ?_)
      rw [Set.indicator_of_mem (hX k (Set.mem_univ k))]
    · rw [Set.indicator_of_notMem hX]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hX
      rcases hX with ⟨k, hk⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rw [Set.indicator_of_notMem hk]
  simp_rw [hind]
  rw [lintegral_pi_fintype_prod (fun _ : Fin d => trialPhysicalMeasure)
    (fun k x => ({x : FiniteMeasure ℝ | trialCellIndex x = j k}).indicator (φ k) x)
    (fun k => (hφ k).indicator (hmeas_k k))]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  rw [lintegral_indicator (hmeas_k k)]

/-- Same single-cell product disintegration with cap condition `∀ k, X k (Ioi c) = 0`. -/
lemma lintegral_pi_cap_cell_prod {d : ℕ} (c : ℝ) (φ : Fin d → FiniteMeasure ℝ → ℝ≥0∞)
    (hφ : ∀ k, Measurable (φ k)) (j : Fin d → ℕ) :
    ∫⁻ X in {X : Fin d → FiniteMeasure ℝ |
          (∀ k : Fin d, (X k : Measure ℝ) (Set.Ioi c) = 0) ∧
          (∀ k : Fin d, trialCellIndex (X k) = j k)},
        (∏ k : Fin d, φ k (X k))
        ∂Measure.pi (fun _ : Fin d => trialPhysicalMeasure) =
      ∏ k : Fin d,
        ∫⁻ x in {x : FiniteMeasure ℝ | (x : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex x = j k},
          φ k x ∂trialPhysicalMeasure := by
  have hset : {X : Fin d → FiniteMeasure ℝ |
        (∀ k : Fin d, (X k : Measure ℝ) (Set.Ioi c) = 0) ∧
        (∀ k : Fin d, trialCellIndex (X k) = j k)} =
      Set.univ.pi (fun k : Fin d =>
        {x : FiniteMeasure ℝ | (x : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex x = j k}) := by
    ext X
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies, forall_and]
  have hmeas_k : ∀ k : Fin d,
      MeasurableSet {x : FiniteMeasure ℝ | (x : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex x = j k} :=
    fun k => ((measurableSet_singleton 0).preimage
      ((Measure.measurable_coe measurableSet_Ioi).comp measurable_subtype_coe)).inter
      ((measurableSet_singleton (j k)).preimage measurable_trialCellIndex)
  have hmeas_pi : MeasurableSet (Set.univ.pi (fun k : Fin d =>
      {x : FiniteMeasure ℝ | (x : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex x = j k})) :=
    MeasurableSet.univ_pi hmeas_k
  rw [hset, ← lintegral_indicator hmeas_pi]
  have hind : ∀ X : Fin d → FiniteMeasure ℝ,
      (Set.univ.pi (fun k : Fin d =>
          {x : FiniteMeasure ℝ | (x : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex x = j k})).indicator
          (fun X => ∏ k : Fin d, φ k (X k)) X =
        ∏ k : Fin d,
          ({x : FiniteMeasure ℝ | (x : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex x = j k}).indicator
            (φ k) (X k) := by
    intro X
    by_cases hX : X ∈ Set.univ.pi (fun k : Fin d =>
        {x : FiniteMeasure ℝ | (x : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex x = j k})
    · rw [Set.indicator_of_mem hX]
      refine Finset.prod_congr rfl (fun k _ => ?_)
      rw [Set.indicator_of_mem (hX k (Set.mem_univ k))]
    · rw [Set.indicator_of_notMem hX]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hX
      rcases hX with ⟨k, hk⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rw [Set.indicator_of_notMem hk]
  simp_rw [hind]
  rw [lintegral_pi_fintype_prod (fun _ : Fin d => trialPhysicalMeasure)
    (fun k x => ({x : FiniteMeasure ℝ | (x : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex x = j k}).indicator (φ k) x)
    (fun k => (hφ k).indicator (hmeas_k k))]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  rw [lintegral_indicator (hmeas_k k)]

/-- Decompose a `Measure.pi` lintegral supported on `∑ k, trialCellIndex (X k) ∈ Icc rLo rHi`
into a finite sum over `r ∈ Icc rLo rHi` and cell tuples `j : Fin d → Fin (r + 1)` with `∑ j = r`. -/
lemma lintegral_pi_radial_decomp {d : ℕ} (rLo rHi : ℕ)
    (F : (Fin d → FiniteMeasure ℝ) → ℝ≥0∞) (hF : Measurable F)
    (hsupp : ∀ X, (∑ k : Fin d, trialCellIndex (X k)) ∉ Finset.Icc rLo rHi → F X = 0) :
    ∫⁻ X : Fin d → FiniteMeasure ℝ, F X ∂Measure.pi (fun _ : Fin d => trialPhysicalMeasure) =
      ∑ r ∈ Finset.Icc rLo rHi,
        ∑ j : Fin d → Fin (r + 1),
          if (∑ k : Fin d, (j k).val) = r then
            ∫⁻ X in {X : Fin d → FiniteMeasure ℝ | ∀ k : Fin d, trialCellIndex (X k) = (j k).val},
              F X ∂Measure.pi (fun _ : Fin d => trialPhysicalMeasure)
          else 0 := by
  have hpt : ∀ X : Fin d → FiniteMeasure ℝ,
      F X = ∑ r ∈ Finset.Icc rLo rHi,
        ∑ j : Fin d → Fin (r + 1),
          if (∑ k : Fin d, (j k).val) = r then
            ({X : Fin d → FiniteMeasure ℝ | ∀ k : Fin d, trialCellIndex (X k) = (j k).val}).indicator F X
          else 0 := by
    intro X
    set r0 : ℕ := ∑ k : Fin d, trialCellIndex (X k)
    by_cases hr0 : r0 ∈ Finset.Icc rLo rHi
    · rw [Finset.sum_eq_single r0]
      · let j0 : Fin d → Fin (r0 + 1) := fun k =>
          ⟨trialCellIndex (X k), by
            have hle : trialCellIndex (X k) ≤ r0 :=
              Finset.single_le_sum (f := fun i => trialCellIndex (X i))
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
            omega⟩
        rw [Finset.sum_eq_single j0]
        · have hsum0 : (∑ k : Fin d, (j0 k).val) = r0 := rfl
          rw [if_pos hsum0, Set.indicator_of_mem (fun _ => rfl)]
        · intro j _ hjne
          split_ifs with hsum
          · refine Set.indicator_of_notMem (fun hmem => hjne ?_) _
            ext k; exact (hmem k).symm
          · rfl
        · intro hnot; exact absurd (Finset.mem_univ j0) hnot
      · intro r _ hrne
        refine Finset.sum_eq_zero (fun j _ => ?_)
        split_ifs with hsum
        · refine Set.indicator_of_notMem (fun hmem => hrne ?_) _
          have heq : r0 = ∑ k : Fin d, (j k).val := Finset.sum_congr rfl (fun k _ => hmem k)
          exact (heq.trans hsum).symm
        · rfl
      · intro hnot; exact absurd hr0 hnot
    · rw [hsupp X hr0]
      symm
      refine Finset.sum_eq_zero (fun r hr => Finset.sum_eq_zero (fun j _ => ?_))
      split_ifs with hsum
      · refine Set.indicator_of_notMem (fun hmem => hr0 ?_) _
        have heq : r0 = r := (Finset.sum_congr rfl (fun k _ => hmem k)).trans hsum
        rwa [heq]
      · rfl
  conv_lhs => rw [lintegral_congr hpt]
  have hmeas_cell : ∀ (r : ℕ) (j : Fin d → Fin (r + 1)),
      MeasurableSet {X : Fin d → FiniteMeasure ℝ | ∀ k : Fin d, trialCellIndex (X k) = (j k).val} := by
    intro r j
    have heq : {X : Fin d → FiniteMeasure ℝ | ∀ k : Fin d, trialCellIndex (X k) = (j k).val} =
        Set.univ.pi (fun k => {x : FiniteMeasure ℝ | trialCellIndex x = (j k).val}) := by
      ext X; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
    rw [heq]
    exact MeasurableSet.univ_pi (fun k => (measurableSet_singleton (j k).val).preimage measurable_trialCellIndex)
  rw [lintegral_finset_sum' _ (fun r _ => ?_)]
  · refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [lintegral_finset_sum' _ (fun j _ => ?_)]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs
      · rw [lintegral_indicator (hmeas_cell r j)]
      · rw [lintegral_zero]
    · intro j _
      split_ifs
      · exact (hF.indicator (hmeas_cell r j)).aemeasurable
      · exact measurable_const.aemeasurable
  · intro r _
    refine Finset.aemeasurable_sum _ (fun j _ => ?_)
    split_ifs
    · exact (hF.indicator (hmeas_cell r j)).aemeasurable
    · exact measurable_const.aemeasurable

end ProductCellDisintegration

section DiscreteReductionWrappers

/-- Upper bound for `physicalSourceOuterRoot g j` from any radial-shell upper bound `B`
that holds uniformly for every `i : Fin 40`. -/
lemma physicalSourceOuterRoot_ratio_le (g : Fin 6) (j : ℕ) {B : ℝ} {target : ℕ}
    (hB : 0 ≤ B)
    (h : ∀ i : Fin 40,
      ∫⁻ X : Fin 40 → FiniteMeasure ℝ,
        ENNReal.ofReal (physicalSourceCover g j X *
          faceWeightCell (∑ k : Fin 39, trialCellIndex (i.removeNth X k)) *
          ((∏ k : Fin 40, (trialProfileValue (trialCellIndex (X k)) : ℝ) ^ 2) *
            trialPolyCell (fun k => trialCellIndex (X k)) ^ 2))
        ∂Measure.pi (fun _ : Fin 40 => trialPhysicalMeasure) ≤ ENNReal.ofReal B)
    (hnum : 40 * B ≤ ((target : ℝ) / (10 : ℝ) ^ 18) * sourceIHLo * sourceNormLo40) :
    physicalSourceOuterRoot g j / ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      (target : ℝ) / (10 : ℝ) ^ 18 := by
  refine source_ratio_le_of_unnormalized hB ?_ hnum
  refine physicalSourceOuterRoot_le_of_uniform g j hB (fun i => ?_)
  refine (lintegral_mono (fun X => ENNReal.ofReal_le_ofReal ?_)).trans (h i)
  have hcov := physicalSourceCover_nonneg g j X
  have hfw := physicalSourceFaceWeight_le_faceWeightCell (i.removeNth X)
  have hfw_nn := physicalSourceFaceWeight_nonneg (i.removeNth X)
  have hstep := trialStepFunction_sq_le_cell X
  have hstep_nn : 0 ≤ trialStepFunction X ^ 2 := sq_nonneg _
  have hfwc_nn := faceWeightCell_nonneg (∑ k : Fin 39, trialCellIndex (i.removeNth X k))
  exact mul_le_mul (mul_le_mul_of_nonneg_left hfw hcov) hstep hstep_nn (mul_nonneg hcov hfwc_nn)

/-- Upper bound for `physicalSourceOuterFace g j` when all coordinates on the support of
`physicalSourceCover g j X` satisfy cap `≤ 46580 * trialMesh` (e.g. `g = 1`). -/
lemma physicalSourceOuterFace_ratio_le_cap46580 (g : Fin 6) (j : ℕ) {B : ℝ} {target : ℕ}
    (hB : 0 ≤ B)
    (hcap_le : ∀ r : ℕ, physicalSourceRadialMask g j 40 r ≠ 0 →
      physicalSourceAlignedCapIndex g r ≤ 46580)
    (h : ∀ i : Fin 40,
      ∫⁻ X : Fin 40 → FiniteMeasure ℝ,
        ENNReal.ofReal (physicalSourceCover g j X *
          faceWeightCell (∑ k : Fin 39, trialCellIndex (i.removeNth X k)) *
          outerShellPrefix 2 (fun k => trialCellIndex (i.removeNth X k)) ^ 2)
        ∂Measure.pi (fun _ : Fin 40 => trialPhysicalMeasure) ≤ ENNReal.ofReal B)
    (hnum : 40 * B ≤ ((target : ℝ) / (10 : ℝ) ^ 18) * sourceIHLo * sourceNormLo40) :
    physicalSourceOuterFace g j / ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      (target : ℝ) / (10 : ℝ) ^ 18 := by
  refine source_ratio_le_of_unnormalized hB ?_ hnum
  refine physicalSourceOuterFace_le_of_uniform g j hB (fun i => ?_)
  refine (lintegral_mono (fun X => ENNReal.ofReal_le_ofReal ?_)).trans (h i)
  by_cases hcov0 : physicalSourceCover g j X = 0
  · rw [hcov0, zero_mul, zero_mul, zero_mul, zero_mul]
  · have hmask_ne : physicalSourceRadialMask g j 40 (∑ k : Fin 40, trialCellIndex (X k)) ≠ 0 := by
      intro hm
      apply hcov0
      unfold physicalSourceCover; dsimp only
      split_ifs <;> simp [hm]
    have hcapX : ∀ k : Fin 40,
        (X k : Measure ℝ) (Set.Ioi ((physicalSourceAlignedCapIndex g (∑ m : Fin 40, trialCellIndex (X m)) : ℝ) *
          (trialMesh : ℝ))) = 0 := by
      by_contra hnot
      apply hcov0
      unfold physicalSourceCover; dsimp only
      exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
    have hcapY : ∀ k : Fin 39,
        (i.removeNth X k : Measure ℝ) (Set.Ioi ((physicalSourceAlignedCapIndex g (∑ m : Fin 40, trialCellIndex (X m)) : ℝ) *
          (trialMesh : ℝ))) = 0 :=
      fun k => hcapX (i.succAbove k)
    have hmarg := trialMarginal_eq_outerShellPrefix_two_of_cap_le (hcap_le _ hmask_ne) i (i.removeNth X) hcapY
    rw [hmarg]
    have hcov_nn := physicalSourceCover_nonneg g j X
    have hfw := physicalSourceFaceWeight_le_faceWeightCell (i.removeNth X)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfw hcov_nn) (sq_nonneg _)

/-- Upper bound for `physicalSourceOuterFace g j` when all coordinates on the support of
`physicalSourceCover g j X` satisfy cap `≤ 49152 * trialMesh` (e.g. `g = 0`). -/
lemma physicalSourceOuterFace_ratio_le_cap49152 (g : Fin 6) (j : ℕ) {B : ℝ} {target : ℕ}
    (hB : 0 ≤ B)
    (hcap_le : ∀ r : ℕ, physicalSourceRadialMask g j 40 r ≠ 0 →
      physicalSourceAlignedCapIndex g r ≤ 49152)
    (h : ∀ i : Fin 40,
      ∫⁻ X : Fin 40 → FiniteMeasure ℝ,
        ENNReal.ofReal (physicalSourceCover g j X *
          faceWeightCell (∑ k : Fin 39, trialCellIndex (i.removeNth X k)) *
          (outerShellPrefix 1 (fun k => trialCellIndex (i.removeNth X k)) ^ 2 +
            outerShellPrefix 2 (fun k => trialCellIndex (i.removeNth X k)) ^ 2))
        ∂Measure.pi (fun _ : Fin 40 => trialPhysicalMeasure) ≤ ENNReal.ofReal B)
    (hnum : 40 * B ≤ ((target : ℝ) / (10 : ℝ) ^ 18) * sourceIHLo * sourceNormLo40) :
    physicalSourceOuterFace g j / ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      (target : ℝ) / (10 : ℝ) ^ 18 := by
  refine source_ratio_le_of_unnormalized hB ?_ hnum
  refine physicalSourceOuterFace_le_of_uniform g j hB (fun i => ?_)
  refine (lintegral_mono (fun X => ENNReal.ofReal_le_ofReal ?_)).trans (h i)
  by_cases hcov0 : physicalSourceCover g j X = 0
  · rw [hcov0, zero_mul, zero_mul, zero_mul, zero_mul]
  · have hmask_ne : physicalSourceRadialMask g j 40 (∑ k : Fin 40, trialCellIndex (X k)) ≠ 0 := by
      intro hm
      apply hcov0
      unfold physicalSourceCover; dsimp only
      split_ifs <;> simp [hm]
    have hcapX : ∀ k : Fin 40,
        (X k : Measure ℝ) (Set.Ioi ((physicalSourceAlignedCapIndex g (∑ m : Fin 40, trialCellIndex (X m)) : ℝ) *
          (trialMesh : ℝ))) = 0 := by
      by_contra hnot
      apply hcov0
      unfold physicalSourceCover; dsimp only
      exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
    have hcapY : ∀ k : Fin 39,
        (i.removeNth X k : Measure ℝ) (Set.Ioi ((physicalSourceAlignedCapIndex g (∑ m : Fin 40, trialCellIndex (X m)) : ℝ) *
          (trialMesh : ℝ))) = 0 :=
      fun k => hcapX (i.succAbove k)
    have hmarg := trialMarginal_sq_le_outerShellPrefix_of_cap_le (hcap_le _ hmask_ne) i (i.removeNth X) hcapY
    have hcov_nn := physicalSourceCover_nonneg g j X
    have hfw := physicalSourceFaceWeight_le_faceWeightCell (i.removeNth X)
    have hfwc_nn := faceWeightCell_nonneg (∑ k : Fin 39, trialCellIndex (i.removeNth X k))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hfw hcov_nn) hmarg (sq_nonneg _)
      (mul_nonneg hcov_nn hfwc_nn)

/-- Upper bound for `physicalSourceInnerMass g j` when all 39 coordinates on the support of
`physicalSourceCover g j Y` satisfy cap `≤ 46580 * trialMesh` (which holds for all `g ∈ {2, 3, 4, 5}`). -/
lemma physicalSourceInnerMass_ratio_le_cap46580 (g : Fin 6) (j : ℕ) {B : ℝ} {target : ℕ}
    (hB : 0 ≤ B)
    (hcap_le : ∀ r : ℕ, physicalSourceRadialMask g j 39 r ≠ 0 →
      physicalSourceAlignedCapIndex g r ≤ 46580)
    (h : ∫⁻ Y : Fin 39 → FiniteMeasure ℝ,
        ENNReal.ofReal (physicalSourceCover g j Y *
          outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2)
        ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure) ≤ ENNReal.ofReal B)
    (hnum : 40 * B ≤ ((target : ℝ) / (10 : ℝ) ^ 18) * sourceIHLo * sourceNormLo40) :
    physicalSourceInnerMass g j / ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      (target : ℝ) / (10 : ℝ) ^ 18 := by
  refine source_ratio_le_of_unnormalized hB ?_ hnum
  refine physicalSourceInnerMass_le_of_uniform g j hB (fun i => ?_)
  refine (lintegral_mono (fun Y => ENNReal.ofReal_le_ofReal ?_)).trans h
  by_cases hcov0 : physicalSourceCover g j Y = 0
  · rw [hcov0, mul_zero, zero_mul, zero_mul]
  · have hmask_ne : physicalSourceRadialMask g j 39 (∑ k : Fin 39, trialCellIndex (Y k)) ≠ 0 := by
      intro hm
      apply hcov0
      unfold physicalSourceCover; dsimp only
      split_ifs <;> simp [hm]
    have hcapY : ∀ k : Fin 39,
        (Y k : Measure ℝ) (Set.Ioi ((physicalSourceAlignedCapIndex g (∑ m : Fin 39, trialCellIndex (Y m)) : ℝ) *
          (trialMesh : ℝ))) = 0 := by
      by_contra hnot
      apply hcov0
      unfold physicalSourceCover; dsimp only
      exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
    have hmarg := trialMarginal_eq_outerShellPrefix_two_of_cap_le (hcap_le _ hmask_ne) i Y hcapY
    rw [hmarg]
    have hcov_nn := physicalSourceCover_nonneg g j Y
    have hmask1 : (if g.val < 4 then trialBaseMask Y else trialEnlargedMask Y) ≤ 1 := by
      split_ifs
      · exact trialBaseMask_le_one Y
      · exact trialEnlargedMask_le_one Y
    have hmul : (if g.val < 4 then trialBaseMask Y else trialEnlargedMask Y) *
        physicalSourceCover g j Y ≤ physicalSourceCover g j Y := by
      calc (if g.val < 4 then trialBaseMask Y else trialEnlargedMask Y) * physicalSourceCover g j Y
          ≤ 1 * physicalSourceCover g j Y := mul_le_mul_of_nonneg_right hmask1 hcov_nn
        _ = physicalSourceCover g j Y := one_mul _
    exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _)

end DiscreteReductionWrappers

end PrimeGap186
