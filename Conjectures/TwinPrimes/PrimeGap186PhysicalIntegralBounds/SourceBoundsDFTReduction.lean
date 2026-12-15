import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsWitnessEngine

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

namespace PrimeGap186

section FaceWeightDrop

/-- Dropping `faceWeightCell ≤ 1` in `OuterRootWitness` reduces `hlintegral` to an
`i`-independent 40D product cell integral. -/
lemma outerRoot_lintegral_le_drop_faceWeight (g : Fin 6) (j : ℕ) (i : Fin 40) :
    ∫⁻ X : Fin 40 → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover g j X *
        faceWeightCell (∑ k : Fin 39, trialCellIndex (i.removeNth X k)) *
        ((∏ k : Fin 40, (trialProfileValue (trialCellIndex (X k)) : ℝ) ^ 2) *
          trialPolyCell (fun k => trialCellIndex (X k)) ^ 2))
      ∂Measure.pi (fun _ : Fin 40 => trialPhysicalMeasure) ≤
    ∫⁻ X : Fin 40 → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover g j X *
        ((∏ k : Fin 40, (trialProfileValue (trialCellIndex (X k)) : ℝ) ^ 2) *
          trialPolyCell (fun k => trialCellIndex (X k)) ^ 2))
      ∂Measure.pi (fun _ : Fin 40 => trialPhysicalMeasure) := by
  refine lintegral_mono (fun X => ENNReal.ofReal_le_ofReal ?_)
  have hcov : 0 ≤ physicalSourceCover g j X := physicalSourceCover_nonneg g j X
  have hfw : faceWeightCell (∑ k : Fin 39, trialCellIndex (i.removeNth X k)) ≤ 1 :=
    faceWeightCell_le_one _
  have hpoly : 0 ≤ (∏ k : Fin 40, (trialProfileValue (trialCellIndex (X k)) : ℝ) ^ 2) *
      trialPolyCell (fun k => trialCellIndex (X k)) ^ 2 :=
    mul_nonneg (Finset.prod_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _)
  have h1 : physicalSourceCover g j X *
      faceWeightCell (∑ k : Fin 39, trialCellIndex (i.removeNth X k)) ≤
      physicalSourceCover g j X := by
    calc physicalSourceCover g j X *
        faceWeightCell (∑ k : Fin 39, trialCellIndex (i.removeNth X k))
        ≤ physicalSourceCover g j X * 1 := mul_le_mul_of_nonneg_left hfw hcov
      _ = physicalSourceCover g j X := mul_one _
  exact mul_le_mul_of_nonneg_right h1 hpoly

/-- Dropping `faceWeightCell ≤ 1` in `OuterFace0Witness`. -/
lemma outerFace0_lintegral_le_drop_faceWeight (j : ℕ) (i : Fin 40) :
    ∫⁻ X : Fin 40 → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover 0 j X *
        faceWeightCell (∑ k : Fin 39, trialCellIndex (i.removeNth X k)) *
        (outerShellPrefix 1 (fun k => trialCellIndex (i.removeNth X k)) ^ 2 +
          outerShellPrefix 2 (fun k => trialCellIndex (i.removeNth X k)) ^ 2))
      ∂Measure.pi (fun _ : Fin 40 => trialPhysicalMeasure) ≤
    ∫⁻ X : Fin 40 → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover 0 j X *
        (outerShellPrefix 1 (fun k => trialCellIndex (i.removeNth X k)) ^ 2 +
          outerShellPrefix 2 (fun k => trialCellIndex (i.removeNth X k)) ^ 2))
      ∂Measure.pi (fun _ : Fin 40 => trialPhysicalMeasure) := by
  refine lintegral_mono (fun X => ENNReal.ofReal_le_ofReal ?_)
  have hcov : 0 ≤ physicalSourceCover 0 j X := physicalSourceCover_nonneg 0 j X
  have hfw : faceWeightCell (∑ k : Fin 39, trialCellIndex (i.removeNth X k)) ≤ 1 :=
    faceWeightCell_le_one _
  have hmarg : 0 ≤ outerShellPrefix 1 (fun k => trialCellIndex (i.removeNth X k)) ^ 2 +
      outerShellPrefix 2 (fun k => trialCellIndex (i.removeNth X k)) ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h1 : physicalSourceCover 0 j X *
      faceWeightCell (∑ k : Fin 39, trialCellIndex (i.removeNth X k)) ≤
      physicalSourceCover 0 j X := by
    calc physicalSourceCover 0 j X *
        faceWeightCell (∑ k : Fin 39, trialCellIndex (i.removeNth X k))
        ≤ physicalSourceCover 0 j X * 1 := mul_le_mul_of_nonneg_left hfw hcov
      _ = physicalSourceCover 0 j X := mul_one _
  exact mul_le_mul_of_nonneg_right h1 hmarg

/-- Dropping `faceWeightCell ≤ 1` in `OuterFace1Witness`. -/
lemma outerFace1_lintegral_le_drop_faceWeight (j : ℕ) (i : Fin 40) :
    ∫⁻ X : Fin 40 → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover 1 j X *
        faceWeightCell (∑ k : Fin 39, trialCellIndex (i.removeNth X k)) *
        outerShellPrefix 2 (fun k => trialCellIndex (i.removeNth X k)) ^ 2)
      ∂Measure.pi (fun _ : Fin 40 => trialPhysicalMeasure) ≤
    ∫⁻ X : Fin 40 → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover 1 j X *
        outerShellPrefix 2 (fun k => trialCellIndex (i.removeNth X k)) ^ 2)
      ∂Measure.pi (fun _ : Fin 40 => trialPhysicalMeasure) := by
  refine lintegral_mono (fun X => ENNReal.ofReal_le_ofReal ?_)
  have hcov : 0 ≤ physicalSourceCover 1 j X := physicalSourceCover_nonneg 1 j X
  have hfw : faceWeightCell (∑ k : Fin 39, trialCellIndex (i.removeNth X k)) ≤ 1 :=
    faceWeightCell_le_one _
  have h1 : physicalSourceCover 1 j X *
      faceWeightCell (∑ k : Fin 39, trialCellIndex (i.removeNth X k)) ≤
      physicalSourceCover 1 j X := by
    calc physicalSourceCover 1 j X *
        faceWeightCell (∑ k : Fin 39, trialCellIndex (i.removeNth X k))
        ≤ physicalSourceCover 1 j X * 1 := mul_le_mul_of_nonneg_left hfw hcov
      _ = physicalSourceCover 1 j X := mul_one _
  exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

end FaceWeightDrop

section CellWeightFiniteness

/-- The cell integral defining `kind0Weight0 a c θ n` is finite for `0 < a ≤ c ≤ trialLargestCap`. -/
lemma kind0Weight0_lintegral_ne_top {a c θ : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hc : c ≤ (trialLargestCap : ℝ)) (n : ℕ) :
    ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n},
        ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))
        ∂trialPhysicalMeasure ≠ ⊤ := by
  set s : ℝ := max 1 (θ + 1)
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hle : ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n},
      ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))
      ∂trialPhysicalMeasure ≤
      ENNReal.ofReal (Real.exp (s * (((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ)))) *
        ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0},
          ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)) -
            s * (X.mass : ℝ))) ∂trialPhysicalMeasure := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hsub : {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n} ⊆
        {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0} := fun _ h => h.1
    refine le_trans ?_ (lintegral_mono_set hsub)
    refine setLIntegral_mono' (by
      exact ((measurableSet_singleton 0).preimage
        ((Measure.measurable_coe measurableSet_Ioi).comp measurable_subtype_coe)).inter
        ((measurableSet_singleton n).preimage measurable_trialCellIndex)) (fun X hX => ?_)
    have hXlt : (X.mass : ℝ) < ((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ) :=
      ((trialCellIndex_eq_iff X n).mp hX.2).2
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    nlinarith
  refine ne_top_of_le_ne_top ?_ hle
  rw [kind0_laplace_exact ha hac hc hs]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

lemma ofReal_kind0Weight0 {a c θ : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hc : c ≤ (trialLargestCap : ℝ)) (n : ℕ) :
    ENNReal.ofReal (kind0Weight0 a c θ n) =
      ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n},
        ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))
        ∂trialPhysicalMeasure := by
  unfold kind0Weight0
  exact ENNReal.ofReal_toReal (kind0Weight0_lintegral_ne_top ha hac hc n)

/-- The cell integral defining `kind0Weight1 a b c θ n` is finite for `0 < a ≤ b ≤ c ≤ trialLargestCap`. -/
lemma kind0Weight1_lintegral_ne_top {a b c θ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ (trialLargestCap : ℝ)) (n : ℕ) :
    ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n},
        (unweightedCount X) (Set.Ioc a b) *
          ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))
        ∂trialPhysicalMeasure ≠ ⊤ := by
  set s : ℝ := max 1 (θ + 1)
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hle : ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n},
      (unweightedCount X) (Set.Ioc a b) *
        ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))
      ∂trialPhysicalMeasure ≤
      ENNReal.ofReal (Real.exp (s * (((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ)))) *
        ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0},
          (unweightedCount X) (Set.Ioc a b) *
            ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)) -
              s * (X.mass : ℝ))) ∂trialPhysicalMeasure := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hsub : {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n} ⊆
        {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0} := fun _ h => h.1
    refine le_trans ?_ (lintegral_mono_set hsub)
    refine setLIntegral_mono' (by
      exact ((measurableSet_singleton 0).preimage
        ((Measure.measurable_coe measurableSet_Ioi).comp measurable_subtype_coe)).inter
        ((measurableSet_singleton n).preimage measurable_trialCellIndex)) (fun X hX => ?_)
    have hXlt : (X.mass : ℝ) < ((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ) :=
      ((trialCellIndex_eq_iff X n).mp hX.2).2
    rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    gcongr
    nlinarith
  refine ne_top_of_le_ne_top ?_ hle
  rw [kind0_marked_laplace_exact ha hab hbc hc hs]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

lemma ofReal_kind0Weight1 {a b c θ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ (trialLargestCap : ℝ)) (n : ℕ) :
    ENNReal.ofReal (kind0Weight1 a b c θ n) =
      ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n},
        (unweightedCount X) (Set.Ioc a b) *
          ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))
        ∂trialPhysicalMeasure := by
  unfold kind0Weight1
  exact ENNReal.ofReal_toReal (kind0Weight1_lintegral_ne_top ha hab hbc hc n)

/-- The cell integral defining `kind2Weight m a c n` is finite for `0 < a ≤ c ≤ trialLargestCap`. -/
lemma kind2Weight_lintegral_ne_top {a c : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hc : c ≤ (trialLargestCap : ℝ)) (m n : ℕ) :
    ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n},
        (Nat.choose ⌊(unweightedCount X).real (Set.Ioi a)⌋₊ m : ℝ≥0∞)
        ∂trialPhysicalMeasure ≠ ⊤ := by
  have hle : ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n},
      (Nat.choose ⌊(unweightedCount X).real (Set.Ioi a)⌋₊ m : ℝ≥0∞)
      ∂trialPhysicalMeasure ≤
      ENNReal.ofReal (Real.exp (((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ))) *
        ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0},
          (Nat.choose ⌊(unweightedCount X).real (Set.Ioi a)⌋₊ m : ℝ≥0∞) *
            ENNReal.ofReal (Real.exp (-1 * (X.mass : ℝ))) ∂trialPhysicalMeasure := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hsub : {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n} ⊆
        {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0} := fun _ h => h.1
    refine le_trans ?_ (lintegral_mono_set hsub)
    refine setLIntegral_mono' (by
      exact ((measurableSet_singleton 0).preimage
        ((Measure.measurable_coe measurableSet_Ioi).comp measurable_subtype_coe)).inter
        ((measurableSet_singleton n).preimage measurable_trialCellIndex)) (fun X hX => ?_)
    have hXlt : (X.mass : ℝ) < ((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ) :=
      ((trialCellIndex_eq_iff X n).mp hX.2).2
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ((((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ)) + -1 * (X.mass : ℝ))) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
    have hmul_eq : ENNReal.ofReal (Real.exp (((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ))) *
        ((Nat.choose ⌊(unweightedCount X).real (Set.Ioi a)⌋₊ m : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-1 * (X.mass : ℝ)))) =
        (Nat.choose ⌊(unweightedCount X).real (Set.Ioi a)⌋₊ m : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp ((((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ)) + -1 * (X.mass : ℝ))) := by
      rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    rw [hmul_eq]
    calc (Nat.choose ⌊(unweightedCount X).real (Set.Ioi a)⌋₊ m : ℝ≥0∞)
        = (Nat.choose ⌊(unweightedCount X).real (Set.Ioi a)⌋₊ m : ℝ≥0∞) * 1 := (mul_one _).symm
      _ ≤ _ := by gcongr
  refine ne_top_of_le_ne_top ?_ hle
  rw [kind2_laplace_exact ha hac hc zero_lt_one m]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

lemma ofReal_kind2Weight {a c : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hc : c ≤ (trialLargestCap : ℝ)) (m n : ℕ) :
    ENNReal.ofReal (kind2Weight m a c n) =
      ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n},
        (Nat.choose ⌊(unweightedCount X).real (Set.Ioi a)⌋₊ m : ℝ≥0∞)
        ∂trialPhysicalMeasure := by
  unfold kind2Weight
  exact ENNReal.ofReal_toReal (kind2Weight_lintegral_ne_top ha hac hc m n)

end CellWeightFiniteness

section Kind0AndKind2Disintegration

/-- Helper: measurable single-coordinate exponential weight for `kind = 0`. -/
lemma measurable_kind0Exp (a θ : ℝ) :
    Measurable (fun x : FiniteMeasure ℝ =>
      ENNReal.ofReal (Real.exp (θ * ((x.mass : ℝ) - (x : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))) := by
  have hm1 : Measurable (fun x : FiniteMeasure ℝ => (x.mass : ℝ)) :=
    measurable_finiteMeasure_mass_real
  have hm2 : Measurable (fun x : FiniteMeasure ℝ => (x : Measure ℝ).real (Set.Ioc (0 : ℝ) a)) :=
    ENNReal.measurable_toReal.comp ((Measure.measurable_coe measurableSet_Ioc).comp measurable_subtype_coe)
  exact ((measurable_const.mul (hm1.sub hm2)).exp).ennreal_ofReal

/-- Helper: measurable single-coordinate marked weight for `kind = 0`. -/
lemma measurable_kind0Marked (a b θ : ℝ) :
    Measurable (fun x : FiniteMeasure ℝ =>
      (unweightedCount x) (Set.Ioc a b) *
        ENNReal.ofReal (Real.exp (θ * ((x.mass : ℝ) - (x : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))) := by
  have huc : Measurable (fun x : FiniteMeasure ℝ => (unweightedCount x) (Set.Ioc a b)) := by
    have h1 := measurable_lintegral_unweightedCount
      (fun (_ : FiniteMeasure ℝ) (t : ℝ) => (Set.Ioc a b).indicator (fun _ => (1 : ℝ≥0∞)) t)
      ((measurable_const.indicator measurableSet_Ioc).comp measurable_snd)
    convert h1 using 1
    ext x
    rw [lintegral_indicator measurableSet_Ioc, lintegral_const, one_mul, Measure.restrict_apply_univ]
  exact huc.mul (measurable_kind0Exp a θ)

/-- Helper: measurable `unweightedCount x (Ioi a)`. -/
lemma measurable_unweightedCount_Ioi (a : ℝ) :
    Measurable (fun x : FiniteMeasure ℝ => (unweightedCount x) (Set.Ioi a)) := by
  have h1 := measurable_lintegral_unweightedCount
    (fun (_ : FiniteMeasure ℝ) (t : ℝ) => (Set.Ioi a).indicator (fun _ => (1 : ℝ≥0∞)) t)
    ((measurable_const.indicator measurableSet_Ioi).comp measurable_snd)
  convert h1 using 1
  ext x
  rw [lintegral_indicator measurableSet_Ioi, lintegral_const, one_mul, Measure.restrict_apply_univ]

/-- Helper: measurable `kind = 2` binomial weight on a single coordinate. -/
lemma measurable_kind2Choose (a : ℝ) (m : ℕ) :
    Measurable (fun x : FiniteMeasure ℝ =>
      (Nat.choose ⌊(unweightedCount x).real (Set.Ioi a)⌋₊ m : ℝ≥0∞)) := by
  have hreal : Measurable (fun x : FiniteMeasure ℝ => (unweightedCount x).real (Set.Ioi a)) :=
    ENNReal.measurable_toReal.comp (measurable_unweightedCount_Ioi a)
  have hnat : Measurable (fun x : FiniteMeasure ℝ => Nat.choose ⌊(unweightedCount x).real (Set.Ioi a)⌋₊ m) :=
    (Measurable.of_discrete (f := fun n : ℕ => Nat.choose n m)).comp (Nat.measurable_floor.comp hreal)
  exact Measurable.of_discrete.comp hnat

private lemma finset_sum_measure_apply {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (μ : ι → Measure ℝ) (A : Set ℝ) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_apply, ih]

/-- Under `trialPhysicalMeasure`, for any `0 < a ≤ trialLargestCap`, the count of atoms above `a`
is almost everywhere a finite natural number. -/
lemma ae_unweightedCount_Ioi_nat {a : ℝ} (ha : 0 < a) (ha_cap : a ≤ (trialLargestCap : ℝ)) :
    ∀ᵐ X : FiniteMeasure ℝ ∂trialPhysicalMeasure,
      ∃ n : ℕ, (unweightedCount X) (Set.Ioi a) = (n : ℝ≥0∞) := by
  set S : Set (FiniteMeasure ℝ) := {X | ∃ n : ℕ, (unweightedCount X) (Set.Ioi a) = (n : ℝ≥0∞)}
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋃ n : ℕ, (fun X : FiniteMeasure ℝ => (unweightedCount X) (Set.Ioi a)) ⁻¹' {(n : ℝ≥0∞)} := by
      ext X; simp [S]
    rw [heq]
    exact MeasurableSet.iUnion (fun n => (measurableSet_singleton _).preimage (measurable_unweightedCount_Ioi a))
  have hS_compl : MeasurableSet Sᶜ := hS_meas.compl
  suffices hzero : trialPhysicalMeasure Sᶜ = 0 by
    exact ae_iff.mpr hzero
  unfold trialPhysicalMeasure
  rw [Measure.smul_apply, smul_eq_mul, fragmentLaw_split ha ha_cap]
  have hmap : Measure.map (fun p : FiniteMeasure ℝ × FiniteMeasure ℝ => p.1 + p.2)
      ((fragmentLaw a).prod (finitePoissonLaw (logIntensity a (trialLargestCap : ℝ)))) Sᶜ = 0 := by
    rw [Measure.map_apply measurable_finiteMeasure_add hS_compl]
    have hlint : ((fragmentLaw a).prod (finitePoissonLaw (logIntensity a (trialLargestCap : ℝ))))
        ((fun p : FiniteMeasure ℝ × FiniteMeasure ℝ => p.1 + p.2) ⁻¹' Sᶜ) =
        ∫⁻ p, ((fun p : FiniteMeasure ℝ × FiniteMeasure ℝ => p.1 + p.2) ⁻¹' Sᶜ).indicator (1 : (FiniteMeasure ℝ × FiniteMeasure ℝ) → ℝ≥0∞) p
          ∂((fragmentLaw a).prod (finitePoissonLaw (logIntensity a (trialLargestCap : ℝ)))) := by
      rw [lintegral_indicator_one (hS_compl.preimage measurable_finiteMeasure_add)]
    rw [hlint, lintegral_prod (((fun p : FiniteMeasure ℝ × FiniteMeasure ℝ => p.1 + p.2) ⁻¹' Sᶜ).indicator (1 : (FiniteMeasure ℝ × FiniteMeasure ℝ) → ℝ≥0∞)) (measurable_const.indicator (hS_compl.preimage measurable_finiteMeasure_add)).aemeasurable]
    refine (lintegral_eq_zero_iff (Measurable.lintegral_prod_right'
      (measurable_const.indicator (hS_compl.preimage measurable_finiteMeasure_add)))).mpr ?_
    filter_upwards [fragmentLaw_ae_supported_Ioc ha] with L hL
    have hL_Ioi : unweightedCount L (Set.Ioi a) = 0 := by
      refine unweightedCount_apply_zero_of_measure_zero measurableSet_Ioi ?_
      refine measure_mono_null (fun u hu => ?_) hL
      intro hmem
      exact not_lt_of_ge hmem.2 hu
    refine (lintegral_eq_zero_iff ((measurable_const.indicator
      (hS_compl.preimage measurable_finiteMeasure_add)).comp (measurable_const.prodMk measurable_id))).mpr ?_
    have hpoiss_ae : ∀ᵐ H ∂(finitePoissonLaw (logIntensity a (trialLargestCap : ℝ))),
        ∃ n : ℕ, unweightedCount H (Set.Ioi a) = (n : ℝ≥0∞) := by
      have hbad : (finitePoissonLaw (logIntensity a (trialLargestCap : ℝ))) Sᶜ = 0 := by
        have hind : (finitePoissonLaw (logIntensity a (trialLargestCap : ℝ))) Sᶜ =
            ∫⁻ H, Sᶜ.indicator (1 : FiniteMeasure ℝ → ℝ≥0∞) H
              ∂(finitePoissonLaw (logIntensity a (trialLargestCap : ℝ))) := by
          rw [lintegral_indicator_one hS_compl]
        rw [hind, finitePoissonLaw_lintegral_unnormalized (logIntensity a (trialLargestCap : ℝ)) (Sᶜ.indicator (1 : FiniteMeasure ℝ → ℝ≥0∞)) (measurable_const.indicator hS_compl)]
        suffices htsum : ∀ n : ℕ,
            ∫⁻ x : Fin n → ℝ, Sᶜ.indicator (1 : FiniteMeasure ℝ → ℝ≥0∞) (weightedEmpirical n x)
              ∂(Measure.pi (fun _ : Fin n => (logIntensity a (trialLargestCap : ℝ) : Measure ℝ))) = 0 by
          simp [htsum]
        intro n
        refine (lintegral_eq_zero_iff ((measurable_const.indicator hS_compl).comp (measurable_weightedEmpirical n))).mpr ?_
        have hae_coord : ∀ᵐ u : ℝ ∂(logIntensity a (trialLargestCap : ℝ) : Measure ℝ),
            u ∈ Set.Ioc a (trialLargestCap : ℝ) :=
          ae_iff.mpr (logIntensity_compl_Ioc ha)
        have hae_all : ∀ᵐ x : Fin n → ℝ ∂(Measure.pi (fun _ : Fin n => (logIntensity a (trialLargestCap : ℝ) : Measure ℝ))),
            ∀ i : Fin n, x i ∈ Set.Ioc a (trialLargestCap : ℝ) :=
          ae_pi_of_ae (logIntensity a (trialLargestCap : ℝ) : Measure ℝ) hae_coord measurableSet_Ioc n
        filter_upwards [hae_all] with x hx
        have hmem : weightedEmpirical n x ∈ S := by
          refine ⟨n, ?_⟩
          rw [unweightedCount_weightedEmpirical (fun i => ha.trans (hx i).1)]
          rw [finset_sum_measure_apply]
          simp only [Measure.dirac_apply' _ measurableSet_Ioi]
          have hall : ∀ i : Fin n, (Set.Ioi a).indicator (1 : ℝ → ℝ≥0∞) (x i) = 1 := fun i =>
            Set.indicator_of_mem (hx i).1 _
          simp [hall]
        exact Set.indicator_of_notMem (show weightedEmpirical n x ∉ Sᶜ from fun h => h hmem) _
      exact ae_iff.mpr hbad
    filter_upwards [hpoiss_ae] with H ⟨n, hn⟩
    have hmem : L + H ∈ S := by
      refine ⟨n, ?_⟩
      rw [unweightedCount_add, Measure.add_apply, hL_Ioi, zero_add, hn]
    exact Set.indicator_of_notMem (show (L, H) ∉ (fun p : FiniteMeasure ℝ × FiniteMeasure ℝ => p.1 + p.2) ⁻¹' Sᶜ from fun h => h hmem) _
  rw [hmap, mul_zero]

/-- Exact cell-disintegration upper bound for `kind = 0`: reduces any `d`-dimensional
`physicalSourceCover g j X * W (fun k => trialCellIndex (X k))` lintegral (with radial mask
supported on `Icc rLo rHi`) to a finite radial sum of products of `kind0Weight0` and `kind0Weight1`. -/
theorem kind0_lintegral_le_radial_sum {d : ℕ} (g : Fin 6) (j rLo rHi : ℕ)
    (hk0 : physicalSourceComponentKind g j = 0)
    (hmask : ∀ r, r ∉ Finset.Icc rLo rHi → physicalSourceRadialMask g j d r = 0)
    (W : (Fin d → ℕ) → ℝ) (hW_nn : ∀ idx, 0 ≤ W idx)
    (ha : 0 < ((physicalSourceComponentEndpoints g j).1 : ℝ))
    (hab : ((physicalSourceComponentEndpoints g j).1 : ℝ) ≤
      ((physicalSourceComponentEndpoints g j).2 : ℝ))
    (hbc : ∀ r ∈ Finset.Icc rLo rHi,
      ((physicalSourceComponentEndpoints g j).2 : ℝ) ≤
        (physicalSourceAlignedCapIndex g r : ℝ) * (trialMesh : ℝ)) :
    ∫⁻ X : Fin d → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover g j X * W (fun k => trialCellIndex (X k)))
      ∂Measure.pi (fun _ : Fin d => trialPhysicalMeasure) ≤
    ENNReal.ofReal (Real.exp ((physicalSourceTheta g j : ℝ) *
        ((((physicalSourceGroup g).order : ℝ) - 1) * ((physicalSourceComponentEndpoints g j).2 : ℝ) -
          ((physicalSourceGroup g).threshold : ℝ))) *
      ∑ r ∈ Finset.Icc rLo rHi,
        ∑ idx : Fin d → Fin (r + 1),
          if (∑ l : Fin d, (idx l).val) = r then
            W (fun l => (idx l).val) *
              ∑ k : Fin d,
                ∏ l : Fin d,
                  if l = k then
                    kind0Weight1 ((physicalSourceComponentEndpoints g j).1 : ℝ)
                      ((physicalSourceComponentEndpoints g j).2 : ℝ)
                      ((physicalSourceAlignedCapIndex g r : ℝ) * (trialMesh : ℝ))
                      (physicalSourceTheta g j : ℝ) (idx l).val
                  else
                    kind0Weight0 ((physicalSourceComponentEndpoints g j).1 : ℝ)
                      ((physicalSourceAlignedCapIndex g r : ℝ) * (trialMesh : ℝ))
                      (physicalSourceTheta g j : ℝ) (idx l).val
          else 0) := by
  set a : ℝ := ((physicalSourceComponentEndpoints g j).1 : ℝ)
  set b : ℝ := ((physicalSourceComponentEndpoints g j).2 : ℝ)
  set θ : ℝ := (physicalSourceTheta g j : ℝ)
  set C0 : ℝ := Real.exp (θ * ((((physicalSourceGroup g).order : ℝ) - 1) * b -
    ((physicalSourceGroup g).threshold : ℝ)))
  have hC0_nn : 0 ≤ C0 := Real.exp_nonneg _
  let F : (Fin d → FiniteMeasure ℝ) → ℝ≥0∞ := fun X =>
    let r : ℕ := ∑ l : Fin d, trialCellIndex (X l)
    let cap : ℝ := (physicalSourceAlignedCapIndex g r : ℝ) * (trialMesh : ℝ)
    if r ∈ Finset.Icc rLo rHi ∧ ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi cap) = 0 then
      ENNReal.ofReal (C0 * W (fun l => trialCellIndex (X l))) *
        ∑ k : Fin d,
          ∏ l : Fin d,
            if l = k then
              (unweightedCount (X l)) (Set.Ioc a b) *
                ENNReal.ofReal (Real.exp (θ * (((X l).mass : ℝ) -
                  (X l : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))
            else
              ENNReal.ofReal (Real.exp (θ * (((X l).mass : ℝ) -
                (X l : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))
    else 0
  have hpt : ∀ X : Fin d → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover g j X * W (fun l => trialCellIndex (X l))) ≤ F X := by
    intro X
    set r : ℕ := ∑ l : Fin d, trialCellIndex (X l)
    set cap : ℝ := (physicalSourceAlignedCapIndex g r : ℝ) * (trialMesh : ℝ)
    by_cases hcond : r ∈ Finset.Icc rLo rHi ∧ ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi cap) = 0
    · rcases hcond with ⟨hr, hcap⟩
      have hcov_eq : physicalSourceCover g j X =
          physicalSourceRadialMask g j d r *
            ((physicalSourceCountMeasure X).real (Set.Ioc a b) *
              Real.exp (θ * ((∑ l : Fin d, ((X l).mass : ℝ)) +
                (((physicalSourceGroup g).order : ℝ) - 1) * b -
                ((physicalSourceGroup g).threshold : ℝ) -
                ∑ l : Fin d, (X l : Measure ℝ).real (Set.Ioc (0 : ℝ) a)))) := by
        unfold physicalSourceCover
        dsimp only
        rw [if_pos hcap, if_pos hk0]
      have hχ : physicalSourceRadialMask g j d r ≤ 1 := physicalSourceRadialMask_le_one g j d r
      have hprod_le : physicalSourceCover g j X * W (fun l => trialCellIndex (X l)) ≤
          (physicalSourceCountMeasure X).real (Set.Ioc a b) *
            (C0 * W (fun l => trialCellIndex (X l)) *
              ∏ l : Fin d, Real.exp (θ * (((X l).mass : ℝ) -
                (X l : Measure ℝ).real (Set.Ioc (0 : ℝ) a)))) := by
        rw [hcov_eq, kind0_exp_factor X a b θ ((physicalSourceGroup g).order : ℝ)
          ((physicalSourceGroup g).threshold : ℝ)]
        have hnn : 0 ≤ (physicalSourceCountMeasure X).real (Set.Ioc a b) *
            (C0 * ∏ l : Fin d, Real.exp (θ * (((X l).mass : ℝ) -
              (X l : Measure ℝ).real (Set.Ioc (0 : ℝ) a)))) *
            W (fun l => trialCellIndex (X l)) :=
          mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
            (mul_nonneg hC0_nn (Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _)))) (hW_nn _)
        calc physicalSourceRadialMask g j d r *
              ((physicalSourceCountMeasure X).real (Set.Ioc a b) *
                (C0 * ∏ l : Fin d, Real.exp (θ * (((X l).mass : ℝ) -
                  (X l : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))) *
              W (fun l => trialCellIndex (X l))
            = physicalSourceRadialMask g j d r *
                ((physicalSourceCountMeasure X).real (Set.Ioc a b) *
                  (C0 * ∏ l : Fin d, Real.exp (θ * (((X l).mass : ℝ) -
                    (X l : Measure ℝ).real (Set.Ioc (0 : ℝ) a)))) *
                  W (fun l => trialCellIndex (X l))) := by ring
          _ ≤ 1 * ((physicalSourceCountMeasure X).real (Set.Ioc a b) *
                (C0 * ∏ l : Fin d, Real.exp (θ * (((X l).mass : ℝ) -
                  (X l : Measure ℝ).real (Set.Ioc (0 : ℝ) a)))) *
                W (fun l => trialCellIndex (X l))) :=
              mul_le_mul_of_nonneg_right hχ hnn
          _ = (physicalSourceCountMeasure X).real (Set.Ioc a b) *
                (C0 * W (fun l => trialCellIndex (X l)) *
                  ∏ l : Fin d, Real.exp (θ * (((X l).mass : ℝ) -
                    (X l : Measure ℝ).real (Set.Ioc (0 : ℝ) a)))) := by ring
      refine le_trans (ENNReal.ofReal_le_ofReal hprod_le) ?_
      rw [ENNReal.ofReal_mul (by unfold Measure.real; exact ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul (mul_nonneg hC0_nn (hW_nn _)),
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
      have hNle : ENNReal.ofReal ((physicalSourceCountMeasure X).real (Set.Ioc a b)) ≤
          ∑ k : Fin d, (unweightedCount (X k)) (Set.Ioc a b) := by
        calc ENNReal.ofReal ((physicalSourceCountMeasure X).real (Set.Ioc a b))
            ≤ (physicalSourceCountMeasure X) (Set.Ioc a b) := ENNReal.ofReal_toReal_le
          _ = (∑ k : Fin d, unweightedCount (X k)) (Set.Ioc a b) := by
              rw [physicalSourceCountMeasure_eq_sum]
          _ = ∑ k : Fin d, (unweightedCount (X k)) (Set.Ioc a b) :=
              finset_sum_measure_apply Finset.univ (fun k => unweightedCount (X k)) (Set.Ioc a b)
      have hF : F X = ENNReal.ofReal (C0 * W (fun l => trialCellIndex (X l))) *
          ∑ k : Fin d,
            ∏ l : Fin d,
              if l = k then
                (unweightedCount (X l)) (Set.Ioc a b) *
                  ENNReal.ofReal (Real.exp (θ * (((X l).mass : ℝ) -
                    (X l : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))
              else
                ENNReal.ofReal (Real.exp (θ * (((X l).mass : ℝ) -
                  (X l : Measure ℝ).real (Set.Ioc (0 : ℝ) a)))) := by
        dsimp only [F]
        rw [if_pos ⟨hr, hcap⟩]
      rw [hF]
      have hsum_eq : (∑ k : Fin d, (unweightedCount (X k)) (Set.Ioc a b)) *
          (∏ l : Fin d, ENNReal.ofReal (Real.exp (θ * (((X l).mass : ℝ) -
            (X l : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))) =
          ∑ k : Fin d,
            ∏ l : Fin d,
              if l = k then
                (unweightedCount (X l)) (Set.Ioc a b) *
                  ENNReal.ofReal (Real.exp (θ * (((X l).mass : ℝ) -
                    (X l : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))
              else
                ENNReal.ofReal (Real.exp (θ * (((X l).mass : ℝ) -
                  (X l : Measure ℝ).real (Set.Ioc (0 : ℝ) a)))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
        symm
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
        simp only [↓reduceIte]
        rw [mul_assoc]
        congr 2
        refine Finset.prod_congr rfl (fun l hl => ?_)
        have hne : l ≠ k := (Finset.mem_erase.mp hl).1
        simp only [hne, ↓reduceIte]
      calc ENNReal.ofReal ((physicalSourceCountMeasure X).real (Set.Ioc a b)) *
            (ENNReal.ofReal (C0 * W (fun l => trialCellIndex (X l))) *
              ∏ l : Fin d, ENNReal.ofReal (Real.exp (θ * (((X l).mass : ℝ) -
                (X l : Measure ℝ).real (Set.Ioc (0 : ℝ) a)))))
          = ENNReal.ofReal (C0 * W (fun l => trialCellIndex (X l))) *
              (ENNReal.ofReal ((physicalSourceCountMeasure X).real (Set.Ioc a b)) *
                ∏ l : Fin d, ENNReal.ofReal (Real.exp (θ * (((X l).mass : ℝ) -
                  (X l : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))) := by ring
        _ ≤ ENNReal.ofReal (C0 * W (fun l => trialCellIndex (X l))) *
              ((∑ k : Fin d, (unweightedCount (X k)) (Set.Ioc a b)) *
                ∏ l : Fin d, ENNReal.ofReal (Real.exp (θ * (((X l).mass : ℝ) -
                  (X l : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))) :=
            by gcongr
        _ = _ := by rw [hsum_eq]
    · have hzero : physicalSourceCover g j X = 0 := by
        unfold physicalSourceCover
        dsimp only
        by_cases hcap : ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi cap) = 0
        · have hr : r ∉ Finset.Icc rLo rHi := fun hr' => hcond ⟨hr', hcap⟩
          rw [if_pos hcap, hmask r hr, zero_mul]
        · rw [if_neg hcap]
      rw [hzero, zero_mul, ENNReal.ofReal_zero]
      exact zero_le
  have hF_meas : Measurable F := by
    have hidx : Measurable (fun X : Fin d → FiniteMeasure ℝ => fun l : Fin d => trialCellIndex (X l)) :=
      measurable_pi_iff.mpr (fun l => measurable_trialCellIndex.comp (measurable_pi_apply l))
    have hr_meas : Measurable (fun X : Fin d → FiniteMeasure ℝ => ∑ l : Fin d, trialCellIndex (X l)) :=
      Finset.measurable_sum _ (fun l _ => measurable_trialCellIndex.comp (measurable_pi_apply l))
    have hW_meas : Measurable (fun X : Fin d → FiniteMeasure ℝ =>
        ENNReal.ofReal (C0 * W (fun l => trialCellIndex (X l)))) :=
      (Measurable.of_discrete (f := fun f : Fin d → ℕ => ENNReal.ofReal (C0 * W f))).comp hidx
    have hsum_meas : Measurable (fun X : Fin d → FiniteMeasure ℝ =>
        ∑ k : Fin d, ∏ l : Fin d,
          if l = k then
            (unweightedCount (X l)) (Set.Ioc a b) *
              ENNReal.ofReal (Real.exp (θ * (((X l).mass : ℝ) -
                (X l : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))
          else
            ENNReal.ofReal (Real.exp (θ * (((X l).mass : ℝ) -
              (X l : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))) := by
      refine Finset.measurable_sum _ (fun k _ => Finset.measurable_prod _ (fun l _ => ?_))
      split_ifs
      · exact (measurable_kind0Marked a b θ).comp (measurable_pi_apply l)
      · exact (measurable_kind0Exp a θ).comp (measurable_pi_apply l)
    have hcond_meas : MeasurableSet {X : Fin d → FiniteMeasure ℝ |
        (∑ l : Fin d, trialCellIndex (X l)) ∈ Finset.Icc rLo rHi ∧
        ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi ((physicalSourceAlignedCapIndex g
          (∑ m : Fin d, trialCellIndex (X m)) : ℝ) * (trialMesh : ℝ))) = 0} := by
      have heq : {X : Fin d → FiniteMeasure ℝ |
          (∑ l : Fin d, trialCellIndex (X l)) ∈ Finset.Icc rLo rHi ∧
          ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi ((physicalSourceAlignedCapIndex g
            (∑ m : Fin d, trialCellIndex (X m)) : ℝ) * (trialMesh : ℝ))) = 0} =
          ⋃ r ∈ Finset.Icc rLo rHi,
            ({X : Fin d → FiniteMeasure ℝ | ∑ l : Fin d, trialCellIndex (X l) = r} ∩
              ⋂ l : Fin d, {X : Fin d → FiniteMeasure ℝ |
                (X l : Measure ℝ) (Set.Ioi ((physicalSourceAlignedCapIndex g r : ℝ) * (trialMesh : ℝ))) = 0}) := by
        ext X
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · rintro ⟨hr, hcap⟩
          exact ⟨∑ l : Fin d, trialCellIndex (X l), hr, rfl, hcap⟩
        · rintro ⟨r, hr, hreq, hcap⟩
          rw [hreq]
          exact ⟨hr, hcap⟩
      rw [heq]
      refine Finset.measurableSet_biUnion _ (fun r _ => ?_)
      refine ((measurableSet_singleton r).preimage hr_meas).inter ?_
      refine MeasurableSet.iInter (fun l => ?_)
      exact (measurableSet_singleton 0).preimage
        (((Measure.measurable_coe measurableSet_Ioi).comp measurable_subtype_coe).comp (measurable_pi_apply l))
    exact Measurable.ite hcond_meas (hW_meas.mul hsum_meas) measurable_const
  have hF_supp : ∀ X, (∑ l : Fin d, trialCellIndex (X l)) ∉ Finset.Icc rLo rHi → F X = 0 := by
    intro X hr
    simp only [F, hr, false_and, ↓reduceIte]
  refine le_trans (lintegral_mono hpt) ?_
  rw [lintegral_pi_radial_decomp rLo rHi F hF_meas hF_supp]
  rw [ENNReal.ofReal_mul hC0_nn]
  rw [ENNReal.ofReal_sum_of_nonneg (fun r _ => Finset.sum_nonneg (fun idx _ => by
    split_ifs
    · exact mul_nonneg (hW_nn _) (Finset.sum_nonneg (fun k _ => Finset.prod_nonneg (fun l _ => by
        split_ifs
        · exact kind0Weight1_nonneg _ _ _ _ _
        · exact kind0Weight0_nonneg _ _ _ _)))
    · exact le_refl 0))]
  rw [Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl (fun r hr => ?_))
  rw [ENNReal.ofReal_sum_of_nonneg (fun idx _ => by
    split_ifs
    · exact mul_nonneg (hW_nn _) (Finset.sum_nonneg (fun k _ => Finset.prod_nonneg (fun l _ => by
        split_ifs
        · exact kind0Weight1_nonneg _ _ _ _ _
        · exact kind0Weight0_nonneg _ _ _ _)))
    · exact le_refl 0)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun idx _ => ?_)
  split_ifs with hsum
  · set cap : ℝ := (physicalSourceAlignedCapIndex g r : ℝ) * (trialMesh : ℝ)
    have hbc_r : b ≤ cap := hbc r hr
    have hac_r : a ≤ cap := hab.trans hbc_r
    have hc_le : cap ≤ (trialLargestCap : ℝ) := physicalSourceAlignedCapIndex_le_trialLargestCap g r
    have hrestrict : ∫⁻ X in {X : Fin d → FiniteMeasure ℝ | ∀ l : Fin d, trialCellIndex (X l) = (idx l).val},
        F X ∂Measure.pi (fun _ : Fin d => trialPhysicalMeasure) =
        ENNReal.ofReal (C0 * W (fun l => (idx l).val)) *
          ∑ k : Fin d,
            ∫⁻ X in {X : Fin d → FiniteMeasure ℝ |
                (∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi cap) = 0) ∧
                (∀ l : Fin d, trialCellIndex (X l) = (idx l).val)},
              (∏ l : Fin d,
                if l = k then
                  (unweightedCount (X l)) (Set.Ioc a b) *
                    ENNReal.ofReal (Real.exp (θ * (((X l).mass : ℝ) -
                      (X l : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))
                else
                  ENNReal.ofReal (Real.exp (θ * (((X l).mass : ℝ) -
                    (X l : Measure ℝ).real (Set.Ioc (0 : ℝ) a)))))
              ∂Measure.pi (fun _ : Fin d => trialPhysicalMeasure) := by
      have hmeas_cap : MeasurableSet {X : Fin d → FiniteMeasure ℝ |
          ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi cap) = 0} := by
        have heq_cap : {X : Fin d → FiniteMeasure ℝ | ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi cap) = 0} =
            ⋂ l : Fin d, (fun X : Fin d → FiniteMeasure ℝ => (X l : Measure ℝ) (Set.Ioi cap)) ⁻¹' {0} := by
          ext X; simp
        rw [heq_cap]
        exact MeasurableSet.iInter (fun l => (measurableSet_singleton 0).preimage
          (((Measure.measurable_coe measurableSet_Ioi).comp measurable_subtype_coe).comp (measurable_pi_apply l)))
      have hcongr : ∀ X ∈ {X : Fin d → FiniteMeasure ℝ | ∀ l : Fin d, trialCellIndex (X l) = (idx l).val},
          F X = ({X : Fin d → FiniteMeasure ℝ | ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi cap) = 0}).indicator
            (fun X => ENNReal.ofReal (C0 * W (fun l => (idx l).val)) *
              ∑ k : Fin d, ∏ l : Fin d,
                if l = k then
                  (unweightedCount (X l)) (Set.Ioc a b) *
                    ENNReal.ofReal (Real.exp (θ * (((X l).mass : ℝ) -
                      (X l : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))
                else
                  ENNReal.ofReal (Real.exp (θ * (((X l).mass : ℝ) -
                    (X l : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))) X := by
        intro X hX
        have hsumX : ∑ l : Fin d, trialCellIndex (X l) = r :=
          (Finset.sum_congr rfl (fun l _ => hX l)).trans hsum
        have hfunX : (fun l : Fin d => trialCellIndex (X l)) = (fun l => (idx l).val) :=
          funext hX
        by_cases hcapX : ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi cap) = 0
        · rw [Set.indicator_of_mem hcapX]
          dsimp only [F]
          rw [hsumX, hfunX, if_pos ⟨hr, hcapX⟩]
        · rw [Set.indicator_of_notMem hcapX]
          dsimp only [F]
          rw [hsumX, if_neg (fun h => hcapX h.2)]
      rw [setLIntegral_congr_fun (by
        have heq : {X : Fin d → FiniteMeasure ℝ | ∀ l : Fin d, trialCellIndex (X l) = (idx l).val} =
            Set.univ.pi (fun l => {x : FiniteMeasure ℝ | trialCellIndex x = (idx l).val}) := by
          ext X; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
        rw [heq]
        exact MeasurableSet.univ_pi (fun l => (measurableSet_singleton (idx l).val).preimage measurable_trialCellIndex))
        hcongr]
      rw [lintegral_indicator hmeas_cap, Measure.restrict_restrict hmeas_cap]
      have hinter : {X : Fin d → FiniteMeasure ℝ | ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi cap) = 0} ∩
          {X : Fin d → FiniteMeasure ℝ | ∀ l : Fin d, trialCellIndex (X l) = (idx l).val} =
          {X : Fin d → FiniteMeasure ℝ |
            (∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi cap) = 0) ∧
            (∀ l : Fin d, trialCellIndex (X l) = (idx l).val)} := rfl
      rw [hinter, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      exact lintegral_finset_sum_ennreal _ _ (fun k _ => Finset.measurable_prod _ (fun l _ => by
        split_ifs
        · exact (measurable_kind0Marked a b θ).comp (measurable_pi_apply l)
        · exact (measurable_kind0Exp a θ).comp (measurable_pi_apply l)))
    rw [hrestrict]
    rw [ENNReal.ofReal_mul (hW_nn _), ← mul_assoc, ← ENNReal.ofReal_mul hC0_nn]
    congr 1
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => Finset.prod_nonneg (fun l _ => by
      split_ifs
      · exact kind0Weight1_nonneg _ _ _ _ _
      · exact kind0Weight0_nonneg _ _ _ _))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [lintegral_pi_cap_cell_prod cap
      (fun l x => if l = k then
          (unweightedCount x) (Set.Ioc a b) *
            ENNReal.ofReal (Real.exp (θ * ((x.mass : ℝ) - (x : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))
        else
          ENNReal.ofReal (Real.exp (θ * ((x.mass : ℝ) - (x : Measure ℝ).real (Set.Ioc (0 : ℝ) a)))))
      (fun l => by
        by_cases hlk : l = k
        · simpa [hlk] using measurable_kind0Marked a b θ
        · simpa [hlk] using measurable_kind0Exp a θ)
      (fun l => (idx l).val)]
    rw [ENNReal.ofReal_prod_of_nonneg (fun l _ => by
      split_ifs
      · exact kind0Weight1_nonneg _ _ _ _ _
      · exact kind0Weight0_nonneg _ _ _ _)]
    refine Finset.prod_congr rfl (fun l _ => ?_)
    split_ifs
    · exact (ofReal_kind0Weight1 ha hab hbc_r hc_le (idx l).val).symm
    · exact (ofReal_kind0Weight0 ha hac_r hc_le (idx l).val).symm
  · simp

/-- Exact cell-disintegration upper bound for `kind = 2`: reduces any `d`-dimensional
`physicalSourceCover g j X * W (fun k => trialCellIndex (X k))` lintegral (with radial mask
supported on `Icc rLo rHi`) to a finite radial sum over 3-partitions of `kind2Weight`. -/
theorem kind2_lintegral_le_radial_sum {d : ℕ} (g : Fin 6) (j rLo rHi : ℕ)
    (hk2 : physicalSourceComponentKind g j = 2)
    (hmask : ∀ r, r ∉ Finset.Icc rLo rHi → physicalSourceRadialMask g j d r = 0)
    (W : (Fin d → ℕ) → ℝ) (hW_nn : ∀ idx, 0 ≤ W idx)
    (ha : 0 < ((physicalSourceGroup g).split : ℝ))
    (ha_cap : ((physicalSourceGroup g).split : ℝ) ≤ (trialLargestCap : ℝ))
    (hac : ∀ r ∈ Finset.Icc rLo rHi,
      ((physicalSourceGroup g).split : ℝ) ≤
        (physicalSourceAlignedCapIndex g r : ℝ) * (trialMesh : ℝ)) :
    ∫⁻ X : Fin d → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover g j X * W (fun k => trialCellIndex (X k)))
      ∂Measure.pi (fun _ : Fin d => trialPhysicalMeasure) ≤
    ENNReal.ofReal (∑ r ∈ Finset.Icc rLo rHi,
      ∑ idx : Fin d → Fin (r + 1),
        if (∑ l : Fin d, (idx l).val) = r then
          W (fun l => (idx l).val) *
            ∑ v ∈ (Finset.univ : Finset (Fin d → Fin 4)).filter (fun v => ∑ l : Fin d, (v l).val = 3),
              ∏ l : Fin d,
                kind2Weight (v l).val ((physicalSourceGroup g).split : ℝ)
                  ((physicalSourceAlignedCapIndex g r : ℝ) * (trialMesh : ℝ)) (idx l).val
        else 0) := by
  set a : ℝ := ((physicalSourceGroup g).split : ℝ)
  set V3 : Finset (Fin d → Fin 4) :=
    (Finset.univ : Finset (Fin d → Fin 4)).filter (fun v => ∑ l : Fin d, (v l).val = 3)
  let F : (Fin d → FiniteMeasure ℝ) → ℝ≥0∞ := fun X =>
    let r : ℕ := ∑ l : Fin d, trialCellIndex (X l)
    let cap : ℝ := (physicalSourceAlignedCapIndex g r : ℝ) * (trialMesh : ℝ)
    if r ∈ Finset.Icc rLo rHi ∧ ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi cap) = 0 then
      ENNReal.ofReal (W (fun l => trialCellIndex (X l))) *
        ∑ v ∈ V3,
          ∏ l : Fin d, (Nat.choose ⌊(unweightedCount (X l)).real (Set.Ioi a)⌋₊ (v l).val : ℝ≥0∞)
    else 0
  have hae_nat : ∀ᵐ X : Fin d → FiniteMeasure ℝ ∂Measure.pi (fun _ : Fin d => trialPhysicalMeasure),
      ∀ l : Fin d, ∃ n : ℕ, (unweightedCount (X l)) (Set.Ioi a) = (n : ℝ≥0∞) := by
    have hfrag : ∀ᵐ x : FiniteMeasure ℝ ∂(fragmentLaw (trialLargestCap : ℝ)),
        ∃ n : ℕ, (unweightedCount x) (Set.Ioi a) = (n : ℝ≥0∞) := by
      have h1 := ae_unweightedCount_Ioi_nat ha ha_cap
      unfold trialPhysicalMeasure at h1
      rw [ae_iff, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h1
      rcases h1 with hzero | hzero
      · exfalso
        have hpos : (0 : ℝ) < Real.exp Real.eulerMascheroniConstant * (trialLargestCap : ℝ) :=
          mul_pos (Real.exp_pos _) trialLargestCap_pos
        exact (ENNReal.ofReal_pos.mpr hpos).ne' hzero
      · exact ae_iff.mpr hzero
    have hpi_frag : ∀ᵐ X : Fin d → FiniteMeasure ℝ ∂Measure.pi (fun _ : Fin d => fragmentLaw (trialLargestCap : ℝ)),
        ∀ l : Fin d, ∃ n : ℕ, (unweightedCount (X l)) (Set.Ioi a) = (n : ℝ≥0∞) := by
      rw [ae_all_iff]
      intro l
      exact (MeasureTheory.measurePreserving_eval
        (fun _ : Fin d => fragmentLaw (trialLargestCap : ℝ)) l).quasiMeasurePreserving.ae hfrag
    have hpi_eq : Measure.pi (fun _ : Fin d => trialPhysicalMeasure) =
        (∏ _ : Fin d, ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * (trialLargestCap : ℝ))) •
          Measure.pi (fun _ : Fin d => fragmentLaw (trialLargestCap : ℝ)) := by
      symm
      refine (Measure.pi_eq (fun s hs => ?_)).symm
      rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
      unfold trialPhysicalMeasure
      simp_rw [Measure.smul_apply, smul_eq_mul]
      rw [Finset.prod_mul_distrib]
    rw [hpi_eq, ae_iff, Measure.smul_apply, smul_eq_mul, ae_iff.mp hpi_frag, mul_zero]
  have hpt_ae : ∀ᵐ X : Fin d → FiniteMeasure ℝ ∂Measure.pi (fun _ : Fin d => trialPhysicalMeasure),
      ENNReal.ofReal (physicalSourceCover g j X * W (fun l => trialCellIndex (X l))) ≤ F X := by
    filter_upwards [hae_nat] with X hXnat
    set r : ℕ := ∑ l : Fin d, trialCellIndex (X l)
    set cap : ℝ := (physicalSourceAlignedCapIndex g r : ℝ) * (trialMesh : ℝ)
    by_cases hcond : r ∈ Finset.Icc rLo rHi ∧ ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi cap) = 0
    · rcases hcond with ⟨hr, hcap⟩
      have hk0 : physicalSourceComponentKind g j ≠ 0 := by omega
      have hk1 : physicalSourceComponentKind g j ≠ 1 := by omega
      have hcov_eq : physicalSourceCover g j X =
          physicalSourceRadialMask g j d r *
            (Nat.choose ⌊(physicalSourceCountMeasure X).real (Set.Ioi a)⌋₊ 3 : ℝ) := by
        unfold physicalSourceCover
        dsimp only
        rw [if_pos hcap, if_neg hk0, if_neg hk1]
      have hχ : physicalSourceRadialMask g j d r ≤ 1 := physicalSourceRadialMask_le_one g j d r
      have hfloor_eq : ⌊(physicalSourceCountMeasure X).real (Set.Ioi a)⌋₊ =
          ∑ l : Fin d, ⌊(unweightedCount (X l)).real (Set.Ioi a)⌋₊ := by
        choose n hn using hXnat
        have hN_eq : (physicalSourceCountMeasure X) (Set.Ioi a) = ((∑ l : Fin d, n l : ℕ) : ℝ≥0∞) := by
          rw [physicalSourceCountMeasure_eq_sum, finset_sum_measure_apply]
          simp [hn]
        have hreal_N : (physicalSourceCountMeasure X).real (Set.Ioi a) = ((∑ l : Fin d, n l : ℕ) : ℝ) := by
          rw [Measure.real, hN_eq, ENNReal.toReal_natCast]
        have hreal_l : ∀ l : Fin d, (unweightedCount (X l)).real (Set.Ioi a) = (n l : ℝ) := fun l => by
          simp [Measure.real, hn l]
        rw [hreal_N, Nat.floor_natCast]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [hreal_l l, Nat.floor_natCast]
      have hch_eq : (Nat.choose ⌊(physicalSourceCountMeasure X).real (Set.Ioi a)⌋₊ 3 : ℝ) =
          ((∑ v ∈ V3, ∏ l : Fin d, Nat.choose ⌊(unweightedCount (X l)).real (Set.Ioi a)⌋₊ (v l).val : ℕ) : ℝ) := by
        rw [hfloor_eq, choose_sum_three_eq]
      have hle_real : physicalSourceCover g j X * W (fun l => trialCellIndex (X l)) ≤
          W (fun l => trialCellIndex (X l)) *
            ((∑ v ∈ V3, ∏ l : Fin d, Nat.choose ⌊(unweightedCount (X l)).real (Set.Ioi a)⌋₊ (v l).val : ℕ) : ℝ) := by
        rw [hcov_eq, hch_eq]
        have hnn : 0 ≤ ((∑ v ∈ V3, ∏ l : Fin d,
            Nat.choose ⌊(unweightedCount (X l)).real (Set.Ioi a)⌋₊ (v l).val : ℕ) : ℝ) *
            W (fun l => trialCellIndex (X l)) :=
          mul_nonneg (Nat.cast_nonneg _) (hW_nn _)
        calc physicalSourceRadialMask g j d r *
              ((∑ v ∈ V3, ∏ l : Fin d,
                Nat.choose ⌊(unweightedCount (X l)).real (Set.Ioi a)⌋₊ (v l).val : ℕ) : ℝ) *
              W (fun l => trialCellIndex (X l))
            = physicalSourceRadialMask g j d r *
                (((∑ v ∈ V3, ∏ l : Fin d,
                  Nat.choose ⌊(unweightedCount (X l)).real (Set.Ioi a)⌋₊ (v l).val : ℕ) : ℝ) *
                W (fun l => trialCellIndex (X l))) := by ring
          _ ≤ 1 * (((∑ v ∈ V3, ∏ l : Fin d,
                Nat.choose ⌊(unweightedCount (X l)).real (Set.Ioi a)⌋₊ (v l).val : ℕ) : ℝ) *
              W (fun l => trialCellIndex (X l))) :=
              mul_le_mul_of_nonneg_right hχ hnn
          _ = W (fun l => trialCellIndex (X l)) *
                ((∑ v ∈ V3, ∏ l : Fin d,
                  Nat.choose ⌊(unweightedCount (X l)).real (Set.Ioi a)⌋₊ (v l).val : ℕ) : ℝ) := by ring
      refine le_trans (ENNReal.ofReal_le_ofReal hle_real) ?_
      rw [ENNReal.ofReal_mul (hW_nn _), ENNReal.ofReal_natCast]
      have hF_eq : F X = ENNReal.ofReal (W (fun l => trialCellIndex (X l))) *
          ∑ v ∈ V3, ∏ l : Fin d, (Nat.choose ⌊(unweightedCount (X l)).real (Set.Ioi a)⌋₊ (v l).val : ℝ≥0∞) := by
        dsimp only [F]
        rw [if_pos ⟨hr, hcap⟩]
      rw [hF_eq]
      simp only [Nat.cast_sum, Nat.cast_prod, le_refl]
    · have hzero : physicalSourceCover g j X = 0 := by
        unfold physicalSourceCover
        dsimp only
        by_cases hcap : ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi cap) = 0
        · have hr : r ∉ Finset.Icc rLo rHi := fun hr' => hcond ⟨hr', hcap⟩
          rw [if_pos hcap, hmask r hr, zero_mul]
        · rw [if_neg hcap]
      rw [hzero, zero_mul, ENNReal.ofReal_zero]
      exact zero_le
  have hF_meas : Measurable F := by
    have hidx : Measurable (fun X : Fin d → FiniteMeasure ℝ => fun l : Fin d => trialCellIndex (X l)) :=
      measurable_pi_iff.mpr (fun l => measurable_trialCellIndex.comp (measurable_pi_apply l))
    have hr_meas : Measurable (fun X : Fin d → FiniteMeasure ℝ => ∑ l : Fin d, trialCellIndex (X l)) :=
      Finset.measurable_sum _ (fun l _ => measurable_trialCellIndex.comp (measurable_pi_apply l))
    have hW_meas : Measurable (fun X : Fin d → FiniteMeasure ℝ =>
        ENNReal.ofReal (W (fun l => trialCellIndex (X l)))) :=
      (Measurable.of_discrete (f := fun f : Fin d → ℕ => ENNReal.ofReal (W f))).comp hidx
    have hsum_meas : Measurable (fun X : Fin d → FiniteMeasure ℝ =>
        ∑ v ∈ V3, ∏ l : Fin d, (Nat.choose ⌊(unweightedCount (X l)).real (Set.Ioi a)⌋₊ (v l).val : ℝ≥0∞)) :=
      Finset.measurable_sum _ (fun v _ => Finset.measurable_prod _ (fun l _ =>
        (measurable_kind2Choose a (v l).val).comp (measurable_pi_apply l)))
    have hcond_meas : MeasurableSet {X : Fin d → FiniteMeasure ℝ |
        (∑ l : Fin d, trialCellIndex (X l)) ∈ Finset.Icc rLo rHi ∧
        ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi ((physicalSourceAlignedCapIndex g
          (∑ m : Fin d, trialCellIndex (X m)) : ℝ) * (trialMesh : ℝ))) = 0} := by
      have heq : {X : Fin d → FiniteMeasure ℝ |
          (∑ l : Fin d, trialCellIndex (X l)) ∈ Finset.Icc rLo rHi ∧
          ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi ((physicalSourceAlignedCapIndex g
            (∑ m : Fin d, trialCellIndex (X m)) : ℝ) * (trialMesh : ℝ))) = 0} =
          ⋃ r ∈ Finset.Icc rLo rHi,
            ({X : Fin d → FiniteMeasure ℝ | ∑ l : Fin d, trialCellIndex (X l) = r} ∩
              ⋂ l : Fin d, {X : Fin d → FiniteMeasure ℝ |
                (X l : Measure ℝ) (Set.Ioi ((physicalSourceAlignedCapIndex g r : ℝ) * (trialMesh : ℝ))) = 0}) := by
        ext X
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · rintro ⟨hr, hcap⟩
          exact ⟨∑ l : Fin d, trialCellIndex (X l), hr, rfl, hcap⟩
        · rintro ⟨r, hr, hreq, hcap⟩
          rw [hreq]
          exact ⟨hr, hcap⟩
      rw [heq]
      refine Finset.measurableSet_biUnion _ (fun r _ => ?_)
      refine ((measurableSet_singleton r).preimage hr_meas).inter ?_
      refine MeasurableSet.iInter (fun l => ?_)
      exact (measurableSet_singleton 0).preimage
        (((Measure.measurable_coe measurableSet_Ioi).comp measurable_subtype_coe).comp (measurable_pi_apply l))
    exact Measurable.ite hcond_meas (hW_meas.mul hsum_meas) measurable_const
  have hF_supp : ∀ X, (∑ l : Fin d, trialCellIndex (X l)) ∉ Finset.Icc rLo rHi → F X = 0 := by
    intro X hr
    simp only [F, hr, false_and, ↓reduceIte]
  refine le_trans (lintegral_mono_ae hpt_ae) ?_
  rw [lintegral_pi_radial_decomp rLo rHi F hF_meas hF_supp]
  rw [ENNReal.ofReal_sum_of_nonneg (fun r _ => Finset.sum_nonneg (fun idx _ => by
    split_ifs
    · exact mul_nonneg (hW_nn _) (Finset.sum_nonneg (fun v _ => Finset.prod_nonneg (fun l _ =>
        kind2Weight_nonneg _ _ _ _)))
    · exact le_refl 0))]
  refine le_of_eq (Finset.sum_congr rfl (fun r hr => ?_))
  rw [ENNReal.ofReal_sum_of_nonneg (fun idx _ => by
    split_ifs
    · exact mul_nonneg (hW_nn _) (Finset.sum_nonneg (fun v _ => Finset.prod_nonneg (fun l _ =>
        kind2Weight_nonneg _ _ _ _)))
    · exact le_refl 0)]
  refine Finset.sum_congr rfl (fun idx _ => ?_)
  split_ifs with hsum
  · set cap : ℝ := (physicalSourceAlignedCapIndex g r : ℝ) * (trialMesh : ℝ)
    have hac_r : a ≤ cap := hac r hr
    have hc_le : cap ≤ (trialLargestCap : ℝ) := physicalSourceAlignedCapIndex_le_trialLargestCap g r
    have hrestrict : ∫⁻ X in {X : Fin d → FiniteMeasure ℝ | ∀ l : Fin d, trialCellIndex (X l) = (idx l).val},
        F X ∂Measure.pi (fun _ : Fin d => trialPhysicalMeasure) =
        ENNReal.ofReal (W (fun l => (idx l).val)) *
          ∑ v ∈ V3,
            ∫⁻ X in {X : Fin d → FiniteMeasure ℝ |
                (∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi cap) = 0) ∧
                (∀ l : Fin d, trialCellIndex (X l) = (idx l).val)},
              (∏ l : Fin d, (Nat.choose ⌊(unweightedCount (X l)).real (Set.Ioi a)⌋₊ (v l).val : ℝ≥0∞))
              ∂Measure.pi (fun _ : Fin d => trialPhysicalMeasure) := by
      have hmeas_cap : MeasurableSet {X : Fin d → FiniteMeasure ℝ |
          ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi cap) = 0} := by
        have heq_cap : {X : Fin d → FiniteMeasure ℝ | ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi cap) = 0} =
            ⋂ l : Fin d, (fun X : Fin d → FiniteMeasure ℝ => (X l : Measure ℝ) (Set.Ioi cap)) ⁻¹' {0} := by
          ext X; simp
        rw [heq_cap]
        exact MeasurableSet.iInter (fun l => (measurableSet_singleton 0).preimage
          (((Measure.measurable_coe measurableSet_Ioi).comp measurable_subtype_coe).comp (measurable_pi_apply l)))
      have hcongr : ∀ X ∈ {X : Fin d → FiniteMeasure ℝ | ∀ l : Fin d, trialCellIndex (X l) = (idx l).val},
          F X = ({X : Fin d → FiniteMeasure ℝ | ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi cap) = 0}).indicator
            (fun X => ENNReal.ofReal (W (fun l => (idx l).val)) *
              ∑ v ∈ V3, ∏ l : Fin d, (Nat.choose ⌊(unweightedCount (X l)).real (Set.Ioi a)⌋₊ (v l).val : ℝ≥0∞)) X := by
        intro X hX
        have hsumX : ∑ l : Fin d, trialCellIndex (X l) = r :=
          (Finset.sum_congr rfl (fun l _ => hX l)).trans hsum
        have hfunX : (fun l : Fin d => trialCellIndex (X l)) = (fun l => (idx l).val) :=
          funext hX
        by_cases hcapX : ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi cap) = 0
        · rw [Set.indicator_of_mem hcapX]
          dsimp only [F]
          rw [hsumX, hfunX, if_pos ⟨hr, hcapX⟩]
        · rw [Set.indicator_of_notMem hcapX]
          dsimp only [F]
          rw [hsumX, if_neg (fun h => hcapX h.2)]
      rw [setLIntegral_congr_fun (by
        have heq : {X : Fin d → FiniteMeasure ℝ | ∀ l : Fin d, trialCellIndex (X l) = (idx l).val} =
            Set.univ.pi (fun l => {x : FiniteMeasure ℝ | trialCellIndex x = (idx l).val}) := by
          ext X; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
        rw [heq]
        exact MeasurableSet.univ_pi (fun l => (measurableSet_singleton (idx l).val).preimage measurable_trialCellIndex))
        hcongr]
      rw [lintegral_indicator hmeas_cap, Measure.restrict_restrict hmeas_cap]
      have hinter : {X : Fin d → FiniteMeasure ℝ | ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi cap) = 0} ∩
          {X : Fin d → FiniteMeasure ℝ | ∀ l : Fin d, trialCellIndex (X l) = (idx l).val} =
          {X : Fin d → FiniteMeasure ℝ |
            (∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi cap) = 0) ∧
            (∀ l : Fin d, trialCellIndex (X l) = (idx l).val)} := rfl
      rw [hinter, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      exact lintegral_finset_sum_ennreal _ _ (fun v _ => Finset.measurable_prod _ (fun l _ =>
        (measurable_kind2Choose a (v l).val).comp (measurable_pi_apply l)))
    rw [hrestrict, ENNReal.ofReal_mul (hW_nn _)]
    congr 1
    rw [ENNReal.ofReal_sum_of_nonneg (fun v _ => Finset.prod_nonneg (fun l _ => kind2Weight_nonneg _ _ _ _))]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [lintegral_pi_cap_cell_prod cap _ (fun l => measurable_kind2Choose a (v l).val) (fun l => (idx l).val)]
    rw [ENNReal.ofReal_prod_of_nonneg (fun l _ => kind2Weight_nonneg _ _ _ _)]
    refine Finset.prod_congr rfl (fun l _ => ?_)
    exact (ofReal_kind2Weight ha hac_r hc_le (v l).val (idx l).val).symm
  · simp

end Kind0AndKind2Disintegration

end PrimeGap186
