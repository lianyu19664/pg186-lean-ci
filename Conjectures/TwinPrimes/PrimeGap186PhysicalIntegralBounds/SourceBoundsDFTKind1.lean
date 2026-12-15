import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsDFTMoments
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJReduction

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set

namespace PrimeGap186

section Kind1MeasurabilityHelpers

private lemma finset_sum_measure_apply {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (μ : ι → Measure ℝ) (A : Set ℝ) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma measurable_trialCellIndex_vec {d : ℕ} :
    Measurable (fun X : Fin d → FiniteMeasure ℝ => fun l : Fin d => trialCellIndex (X l)) :=
  measurable_pi_iff.mpr (fun l => measurable_trialCellIndex.comp (measurable_pi_apply l))

private lemma measurable_trialCellIndex_sum {d : ℕ} :
    Measurable (fun X : Fin d → FiniteMeasure ℝ => ∑ l : Fin d, trialCellIndex (X l)) :=
  Finset.measurable_sum _ (fun l _ => measurable_trialCellIndex.comp (measurable_pi_apply l))

private lemma measurableSet_coord_cap_zero (c : ℝ) :
    MeasurableSet {x : FiniteMeasure ℝ | (x : Measure ℝ) (Set.Ioi c) = 0} :=
  (measurableSet_singleton 0).preimage
    ((Measure.measurable_coe measurableSet_Ioi).comp measurable_subtype_coe)

private lemma measurableSet_all_cap_zero {d : ℕ} (c : ℝ) :
    MeasurableSet {X : Fin d → FiniteMeasure ℝ | ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi c) = 0} := by
  have heq : {X : Fin d → FiniteMeasure ℝ | ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi c) = 0} =
      ⋂ l : Fin d, {X : Fin d → FiniteMeasure ℝ | (X l : Measure ℝ) (Set.Ioi c) = 0} := by
    ext X; simp
  rw [heq]
  exact MeasurableSet.iInter (fun l => (measurableSet_coord_cap_zero c).preimage (measurable_pi_apply l))

private lemma measurableSet_coord_Ioc_ne_zero (a b : ℝ) :
    MeasurableSet {x : FiniteMeasure ℝ | (x : Measure ℝ) (Set.Ioc a b) ≠ 0} :=
  ((measurableSet_singleton 0).preimage
    ((Measure.measurable_coe measurableSet_Ioc).comp measurable_subtype_coe)).compl

private lemma measurable_unweightedCount_Ioc (a b : ℝ) :
    Measurable (fun x : FiniteMeasure ℝ => unweightedCount x (Set.Ioc a b)) := by
  have hrew : (fun x : FiniteMeasure ℝ => unweightedCount x (Set.Ioc a b)) =
      (fun x => ∫⁻ q, (Set.Ioc a b).indicator (fun _ => 1) q ∂(unweightedCount x)) := by
    funext x
    rw [lintegral_indicator measurableSet_Ioc, setLIntegral_one]
  rw [hrew]
  exact measurable_lintegral_unweightedCount
    (fun _ q => (Set.Ioc a b).indicator (fun _ => 1) q)
    ((measurable_const.indicator measurableSet_Ioc).comp measurable_snd)

private lemma measurable_countReal_Ioc {d : ℕ} (a b : ℝ) :
    Measurable (fun X : Fin d → FiniteMeasure ℝ =>
      (physicalSourceCountMeasure X).real (Set.Ioc a b)) := by
  have hrew : (fun X : Fin d → FiniteMeasure ℝ =>
      (physicalSourceCountMeasure X).real (Set.Ioc a b)) =
      (fun X => (∑ l : Fin d, unweightedCount (X l) (Set.Ioc a b)).toReal) := by
    funext X
    rw [Measure.real, physicalSourceCountMeasure_eq_sum, finset_sum_measure_apply]
  rw [hrew]
  exact ENNReal.measurable_toReal.comp
    (Finset.measurable_sum _ (fun l _ => (measurable_unweightedCount_Ioc a b).comp (measurable_pi_apply l)))

private lemma unweightedCount_Ioc_ne_top (x : FiniteMeasure ℝ) {a b : ℝ} (ha : 0 < a) :
    unweightedCount x (Set.Ioc a b) ≠ ⊤ := by
  unfold unweightedCount
  rw [withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr (fun (u : ℝ) (hu : u ∈ Set.Ioc a b) => ha.trans hu.1)]
  have hbd : ∫⁻ u in Set.Ioc a b, ENNReal.ofReal u⁻¹ ∂(x : Measure ℝ) ≤
      ∫⁻ _u in Set.Ioc a b, ENNReal.ofReal a⁻¹ ∂(x : Measure ℝ) :=
    setLIntegral_mono' measurableSet_Ioc (fun u hu =>
      ENNReal.ofReal_le_ofReal (inv_anti₀ ha hu.1.le))
  rw [setLIntegral_const] at hbd
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hbd

private lemma countMeasure_Ioc_ne_top {d : ℕ} (X : Fin d → FiniteMeasure ℝ) {a b : ℝ} (ha : 0 < a) :
    physicalSourceCountMeasure X (Set.Ioc a b) ≠ ⊤ := by
  rw [physicalSourceCountMeasure_eq_sum, finset_sum_measure_apply]
  exact ENNReal.sum_ne_top.mpr (fun l _ => unweightedCount_Ioc_ne_top (X l) ha)

end Kind1MeasurabilityHelpers

section Kind1Disintegration

private lemma lintegral_pi_finSuccAbove_phys {d : ℕ} (k : Fin (d + 1))
    (g : (Fin (d + 1) → FiniteMeasure ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ X : Fin (d + 1) → FiniteMeasure ℝ, g X
        ∂(Measure.pi (fun _ : Fin (d + 1) => trialPhysicalMeasure)) =
      ∫⁻ x : FiniteMeasure ℝ,
        (∫⁻ Y : Fin d → FiniteMeasure ℝ, g (k.insertNth x Y)
          ∂(Measure.pi (fun _ : Fin d => trialPhysicalMeasure)))
        ∂trialPhysicalMeasure := by
  have hmp := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (d + 1) => trialPhysicalMeasure) k).symm
  rw [← hmp.lintegral_comp_emb
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => FiniteMeasure ℝ) k).symm.measurableEmbedding g]
  have hmeas_comp : Measurable (fun p : FiniteMeasure ℝ × (Fin d → FiniteMeasure ℝ) =>
      g ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => FiniteMeasure ℝ) k).symm p)) :=
    hg.comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => FiniteMeasure ℝ) k).symm.measurable
  rw [lintegral_prod _ hmeas_comp.aemeasurable]
  rfl

private lemma trialCellIndex_add_weightedAtom_bounds (x : FiniteMeasure ℝ) {q q_lo q_hi : ℝ}
    (hq_lo : 0 < q_lo) (hq : q ∈ Set.Ioc q_lo q_hi) :
    trialCellIndex x + ⌊q_lo / (trialMesh : ℝ)⌋₊ ≤ trialCellIndex (x + weightedAtom q) ∧
    trialCellIndex (x + weightedAtom q) ≤ trialCellIndex x + ⌊q_hi / (trialMesh : ℝ)⌋₊ + 1 := by
  have hq0 : 0 < q := hq_lo.trans hq.1
  have hm : (0 : ℝ) < (trialMesh : ℝ) := trialMesh_pos
  have hmass : ((x + weightedAtom q).mass : ℝ) = (x.mass : ℝ) + q := by
    change (((x + weightedAtom q : FiniteMeasure ℝ) : Measure ℝ) Set.univ).toReal =
      ((x : Measure ℝ) Set.univ).toReal + q
    rw [FiniteMeasure.toMeasure_add, add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    congr 1
    unfold weightedAtom
    let atom : FiniteMeasure ℝ := ⟨Measure.dirac q, inferInstance⟩
    change ((q.toNNReal • atom).toMeasure Set.univ).toReal = q
    rw [FiniteMeasure.toMeasure_smul]
    change (((q.toNNReal : ℝ≥0∞) * Measure.dirac q Set.univ)).toReal = q
    simp [hq0.le]
  have hdiv : ((x + weightedAtom q).mass : ℝ) / (trialMesh : ℝ) =
      (x.mass : ℝ) / (trialMesh : ℝ) + q / (trialMesh : ℝ) := by
    rw [hmass, add_div]
  have hx_nn : 0 ≤ (x.mass : ℝ) / (trialMesh : ℝ) := div_nonneg x.mass.coe_nonneg hm.le
  have hq_nn : 0 ≤ q / (trialMesh : ℝ) := div_nonneg hq0.le hm.le
  have hq_lo_le : ⌊q_lo / (trialMesh : ℝ)⌋₊ ≤ ⌊q / (trialMesh : ℝ)⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right hq.1.le hm.le)
  have hq_hi_le : ⌊q / (trialMesh : ℝ)⌋₊ ≤ ⌊q_hi / (trialMesh : ℝ)⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right hq.2 hm.le)
  unfold trialCellIndex
  rw [hdiv]
  constructor
  · have h1 : ((⌊(x.mass : ℝ) / (trialMesh : ℝ)⌋₊ + ⌊q / (trialMesh : ℝ)⌋₊ : ℕ) : ℝ) ≤
        (x.mass : ℝ) / (trialMesh : ℝ) + q / (trialMesh : ℝ) := by
      push_cast
      exact add_le_add (Nat.floor_le hx_nn) (Nat.floor_le hq_nn)
    have h2 := Nat.le_floor h1
    omega
  · have h1 : (x.mass : ℝ) / (trialMesh : ℝ) + q / (trialMesh : ℝ) <
        ((⌊(x.mass : ℝ) / (trialMesh : ℝ)⌋₊ + ⌊q / (trialMesh : ℝ)⌋₊ + 2 : ℕ) : ℝ) := by
      push_cast
      have hx_lt := Nat.lt_floor_add_one ((x.mass : ℝ) / (trialMesh : ℝ))
      have hq_lt := Nat.lt_floor_add_one (q / (trialMesh : ℝ))
      linarith
    have h2 := (Nat.floor_lt (add_nonneg hx_nn hq_nn)).mpr h1
    omega

private lemma kind1_count_insertNth_add {d : ℕ} (k : Fin (d + 1)) (x : FiniteMeasure ℝ)
    (Y : Fin d → FiniteMeasure ℝ) {q : ℝ} (hq : 0 < q) :
    physicalSourceCountMeasure (k.insertNth (x + weightedAtom q) Y) =
      physicalSourceCountMeasure (k.insertNth x Y) + Measure.dirac q := by
  rw [physicalSourceCountMeasure_eq_sum, physicalSourceCountMeasure_eq_sum]
  have hsum : ∀ (u : FiniteMeasure ℝ),
      (∑ l : Fin (d + 1), unweightedCount (k.insertNth (α := fun _ => FiniteMeasure ℝ) u Y l)) =
        unweightedCount u + ∑ m : Fin d, unweightedCount (Y m) := by
    intro u
    rw [Fin.sum_univ_succAbove _ k]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [hsum (x + weightedAtom q), hsum x, unweightedCount_add, unweightedCount_weightedAtom hq]
  abel

private lemma kind1_ioi_zero_of_count_zero {d : ℕ} (X : Fin d → FiniteMeasure ℝ) {q : ℝ}
    (hq : 0 < q) (hN : physicalSourceCountMeasure X (Set.Ioi q) = 0) :
    ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi q) = 0 := by
  intro l
  rw [physicalSourceCountMeasure_eq_sum] at hN
  have hle : unweightedCount (X l) (Set.Ioi q) ≤
      (∑ i : Fin d, unweightedCount (X i)) (Set.Ioi q) := by
    rw [finset_sum_measure_apply]
    exact Finset.single_le_sum (f := fun i => unweightedCount (X i) (Set.Ioi q))
      (fun _ _ => zero_le) (Finset.mem_univ l)
  have hu0 : unweightedCount (X l) (Set.Ioi q) = 0 := le_antisymm (hle.trans hN.le) zero_le
  unfold unweightedCount at hu0
  rw [withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi] at hu0
  have hsub : Set.Ioi q ∩ Set.Ioi (0 : ℝ) = Set.Ioi q :=
    Set.inter_eq_left.mpr (fun t ht => hq.trans ht)
  rw [hsub] at hu0
  have hae := (lintegral_eq_zero_iff (measurable_id.inv.ennreal_ofReal)).mp hu0
  have h1 : ∀ᵐ t ∂((X l : Measure ℝ).restrict (Set.Ioi q)), t ∉ Set.Ioi q := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with t ht hmem
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal t⁻¹ :=
      ENNReal.ofReal_pos.mpr (inv_pos.mpr (hq.trans hmem))
    exact absurd ht hpos.ne'
  have h2 : ∀ᵐ t ∂((X l : Measure ℝ).restrict (Set.Ioi q)), False := by
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioi] with t ht hmem
    exact ht hmem
  rw [ae_iff] at h2
  simpa [Measure.restrict_apply_univ] using h2

private lemma kind1_bochner_integral_le {d : ℕ} (X : Fin (d + 1) → FiniteMeasure ℝ)
    {q_lo q_hi T μ : ℝ} (hq_lo : 0 < q_lo) (hmu_pos : 0 < μ)
    (hr_lo_pos : 0 < (T - q_hi) / μ) :
    ENNReal.ofReal (∫ q : ℝ in Set.Ioc q_lo q_hi,
      (if physicalSourceCountMeasure X (Set.Ioi q) = 0 ∧
          (2 : ℝ) ≤ (physicalSourceCountMeasure X).real (Set.Ioc ((T - q) / μ) q)
        then (1 : ℝ) else 0) ∂(physicalSourceCountMeasure X)) ≤
    if (∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi q_hi) = 0) ∧
        (2 : ℝ) ≤ (physicalSourceCountMeasure X).real (Set.Ioc ((T - q_hi) / μ) q_hi)
      then ∑ k : Fin (d + 1), unweightedCount (X k) (Set.Ioc q_lo q_hi)
      else 0 := by
  set r_lo : ℝ := (T - q_hi) / μ
  set f : ℝ → ℝ := fun q =>
    if physicalSourceCountMeasure X (Set.Ioi q) = 0 ∧
        (2 : ℝ) ≤ (physicalSourceCountMeasure X).real (Set.Ioc ((T - q) / μ) q)
      then (1 : ℝ) else 0
  by_cases hcond : (∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi q_hi) = 0) ∧
      (2 : ℝ) ≤ (physicalSourceCountMeasure X).real (Set.Ioc r_lo q_hi)
  · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
    have hfin : physicalSourceCountMeasure X (Set.Ioc q_lo q_hi) ≠ ⊤ :=
      countMeasure_Ioc_ne_top X hq_lo
    by_cases hint : Integrable f ((physicalSourceCountMeasure X).restrict (Set.Ioc q_lo q_hi))
    · have hfin_inst : IsFiniteMeasure ((physicalSourceCountMeasure X).restrict (Set.Ioc q_lo q_hi)) := by
        constructor
        rw [Measure.restrict_apply_univ]
        exact hfin.lt_top
      have hle : ∫ q in Set.Ioc q_lo q_hi, f q ∂(physicalSourceCountMeasure X) ≤
          ∫ _q in Set.Ioc q_lo q_hi, (1 : ℝ) ∂(physicalSourceCountMeasure X) :=
        integral_mono hint (integrable_const (1 : ℝ)) (fun q => by dsimp only [f]; split_ifs <;> norm_num)
      rw [setIntegral_const, smul_eq_mul, mul_one] at hle
      calc ENNReal.ofReal (∫ q in Set.Ioc q_lo q_hi, f q ∂(physicalSourceCountMeasure X))
          ≤ ENNReal.ofReal ((physicalSourceCountMeasure X).real (Set.Ioc q_lo q_hi)) :=
            ENNReal.ofReal_le_ofReal hle
        _ = physicalSourceCountMeasure X (Set.Ioc q_lo q_hi) := by
            rw [Measure.real, ENNReal.ofReal_toReal hfin]
        _ = ∑ k : Fin (d + 1), unweightedCount (X k) (Set.Ioc q_lo q_hi) := by
            rw [physicalSourceCountMeasure_eq_sum, finset_sum_measure_apply]
    · rw [integral_undef hint, ENNReal.ofReal_zero]
      exact zero_le
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
    have hzero_on : ∀ q ∈ Set.Ioc q_lo q_hi, f q = 0 := by
      intro q hq
      dsimp only [f]
      split_ifs with hqcond
      · exfalso
        apply hcond
        refine ⟨fun l => ?_, ?_⟩
        · have h0 := kind1_ioi_zero_of_count_zero X (hq_lo.trans hq.1) hqcond.1 l
          exact measure_mono_null (Set.Ioi_subset_Ioi hq.2) h0
        · have hsub : Set.Ioc ((T - q) / μ) q ⊆ Set.Ioc r_lo q_hi := by
            intro u hu
            refine ⟨?_, hu.2.trans hq.2⟩
            have hle_r : r_lo ≤ (T - q) / μ :=
              div_le_div_of_nonneg_right (by linarith [hq.2]) hmu_pos.le
            exact hle_r.trans_lt hu.1
          have hfin_r : physicalSourceCountMeasure X (Set.Ioc r_lo q_hi) ≠ ⊤ :=
            countMeasure_Ioc_ne_top X hr_lo_pos
          exact hqcond.2.trans (ENNReal.toReal_mono hfin_r (measure_mono hsub))
      · rfl
    have hzero_int : ∫ q in Set.Ioc q_lo q_hi, f q ∂(physicalSourceCountMeasure X) = 0 := by
      rw [setIntegral_eq_zero_of_forall_eq_zero hzero_on]
    rw [hzero_int, ENNReal.ofReal_zero]

private lemma measurable_lintegral_insertNth {d : ℕ} (k : Fin (d + 1))
    (g : (Fin (d + 1) → FiniteMeasure ℝ) → ℝ≥0∞) (hg : Measurable g) :
    Measurable (fun x : FiniteMeasure ℝ =>
      ∫⁻ Y : Fin d → FiniteMeasure ℝ, g (k.insertNth (α := fun _ => FiniteMeasure ℝ) x Y)
        ∂Measure.pi (fun _ : Fin d => trialPhysicalMeasure)) := by
  have hins : Measurable (fun p : FiniteMeasure ℝ × (Fin d → FiniteMeasure ℝ) =>
      k.insertNth (α := fun _ : Fin (d + 1) => FiniteMeasure ℝ) p.1 p.2) := by
    rw [measurable_pi_iff]
    intro i
    refine k.succAboveCases ?_ ?_ i
    · simp only [Fin.insertNth_apply_same]; exact measurable_fst
    · intro j; simp only [Fin.insertNth_apply_succAbove]; exact (measurable_pi_apply j).comp measurable_snd
  exact Measurable.lintegral_prod_right' (hg.comp hins)

/-- Exact `kind = 1` cell-disintegration upper bound on any subinterval `Ioc q_lo q_hi`:
applies `trialPhysicalMeasure_mecke_one`, `lintegral_pi_radial_decomp`,
`lintegral_pi_cap_cell_prod`, `trialPhysicalMeasure_cell`, `trialPhysicalMeasure_cell_diff`,
and `lintegral_inv_Ioc`. -/
theorem kind1_subinterval_lintegral_le_radial_sum {d : ℕ} (g : Fin 6) (rLo rHi : ℕ)
    (q_lo q_hi : ℝ) (hq_lo : 0 < q_lo) (hq_le : q_lo ≤ q_hi)
    (hq_cap : q_hi ≤ (trialLargestCap : ℝ))
    (hmu_pos : 0 < ((physicalSourceGroup g).order : ℝ))
    (hr_lo_pos : 0 < (((physicalSourceGroup g).threshold : ℝ) - q_hi) /
      ((physicalSourceGroup g).order : ℝ))
    (hr_lt_q : (((physicalSourceGroup g).threshold : ℝ) - q_lo) /
      ((physicalSourceGroup g).order : ℝ) < q_lo)
    (W : (Fin (d + 1) → ℕ) → ℝ) (hW_nn : ∀ idx, 0 ≤ W idx) :
    ∫⁻ X : Fin (d + 1) → FiniteMeasure ℝ,
      ENNReal.ofReal (
        (if (∑ l : Fin (d + 1), trialCellIndex (X l)) ∈ Finset.Icc rLo rHi then (1 : ℝ) else 0) *
        (∫ q : ℝ in Set.Ioc q_lo q_hi,
          (if physicalSourceCountMeasure X (Set.Ioi q) = 0 ∧
              (2 : ℝ) ≤ (physicalSourceCountMeasure X).real
                (Set.Ioc ((((physicalSourceGroup g).threshold : ℝ) - q) /
                  ((physicalSourceGroup g).order : ℝ)) q)
            then (1 : ℝ) else 0) ∂(physicalSourceCountMeasure X)) *
        W (fun l => trialCellIndex (X l)))
      ∂Measure.pi (fun _ : Fin (d + 1) => trialPhysicalMeasure) ≤
    ENNReal.ofReal (Real.log (q_hi / q_lo) *
      ∑ dq ∈ Finset.Icc ⌊q_lo / (trialMesh : ℝ)⌋₊ (⌊q_hi / (trialMesh : ℝ)⌋₊ + 1),
        ∑ r ∈ Finset.Icc rLo rHi,
          if dq ≤ r then
            ∑ idx : Fin (d + 1) → Fin (r - dq + 1),
              if (∑ l : Fin (d + 1), (idx l).val) = r - dq then
                ∑ k : Fin (d + 1),
                  W (fun l => if l = k then (idx l).val + dq else (idx l).val) *
                  ∑ i : Fin (d + 1),
                    ∏ l : Fin (d + 1),
                      if l = i then
                        (trialCellWeight q_hi (idx l).val -
                          trialCellWeight ((((physicalSourceGroup g).threshold : ℝ) - q_hi) /
                            ((physicalSourceGroup g).order : ℝ)) (idx l).val)
                      else trialCellWeight q_hi (idx l).val
              else 0
          else 0) := by
  set T : ℝ := ((physicalSourceGroup g).threshold : ℝ)
  set μ : ℝ := ((physicalSourceGroup g).order : ℝ)
  set r_lo : ℝ := (T - q_hi) / μ
  have hq_hi_pos : 0 < q_hi := hq_lo.trans_le hq_le
  have hr_lo_le_q_hi : r_lo ≤ q_hi := by
    have h1 : r_lo ≤ (T - q_lo) / μ := div_le_div_of_nonneg_right (by linarith) hmu_pos.le
    exact h1.trans (hr_lt_q.le.trans hq_le)
  let condX : (Fin (d + 1) → FiniteMeasure ℝ) → Prop := fun X =>
    (∑ l : Fin (d + 1), trialCellIndex (X l)) ∈ Finset.Icc rLo rHi ∧
    (∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi q_hi) = 0) ∧
    (2 : ℝ) ≤ (physicalSourceCountMeasure X).real (Set.Ioc r_lo q_hi)
  have hcondX_meas : MeasurableSet {X : Fin (d + 1) → FiniteMeasure ℝ | condX X} := by
    have hs1 : MeasurableSet {X : Fin (d + 1) → FiniteMeasure ℝ |
        (∑ l : Fin (d + 1), trialCellIndex (X l)) ∈ Finset.Icc rLo rHi} :=
      (Finset.Icc rLo rHi).measurableSet.preimage measurable_trialCellIndex_sum
    have hs2 := measurableSet_all_cap_zero (d := d + 1) q_hi
    have hs3 : MeasurableSet {X : Fin (d + 1) → FiniteMeasure ℝ |
        (2 : ℝ) ≤ (physicalSourceCountMeasure X).real (Set.Ioc r_lo q_hi)} :=
      measurableSet_Ici.preimage (measurable_countReal_Ioc r_lo q_hi)
    exact hs1.inter (hs2.inter hs3)
  have hW_meas : Measurable (fun X : Fin (d + 1) → FiniteMeasure ℝ =>
      ENNReal.ofReal (W (fun l => trialCellIndex (X l)))) :=
    (measurable_of_countable (fun idx : Fin (d + 1) → ℕ => ENNReal.ofReal (W idx))).comp
      measurable_trialCellIndex_vec
  let Fk : Fin (d + 1) → (Fin (d + 1) → FiniteMeasure ℝ) → ℝ≥0∞ := fun k X =>
    (if (X k : Measure ℝ) (Set.Ioi q_hi) = 0 then (1 : ℝ≥0∞) else 0) *
    (if condX X then ENNReal.ofReal (W (fun l => trialCellIndex (X l))) else 0) *
    unweightedCount (X k) (Set.Ioc q_lo q_hi)
  have hFk_meas : ∀ k : Fin (d + 1), Measurable (Fk k) := fun k => by
    have hm1 : Measurable (fun X : Fin (d + 1) → FiniteMeasure ℝ =>
        if (X k : Measure ℝ) (Set.Ioi q_hi) = 0 then (1 : ℝ≥0∞) else 0) :=
      Measurable.ite ((measurableSet_coord_cap_zero q_hi).preimage (measurable_pi_apply k))
        measurable_const measurable_const
    have hm2 : Measurable (fun X : Fin (d + 1) → FiniteMeasure ℝ =>
        if condX X then ENNReal.ofReal (W (fun l => trialCellIndex (X l))) else 0) :=
      Measurable.ite hcondX_meas hW_meas measurable_const
    exact (hm1.mul hm2).mul ((measurable_unweightedCount_Ioc q_lo q_hi).comp (measurable_pi_apply k))
  have hpt : ∀ X : Fin (d + 1) → FiniteMeasure ℝ,
      ENNReal.ofReal (
        (if (∑ l : Fin (d + 1), trialCellIndex (X l)) ∈ Finset.Icc rLo rHi then (1 : ℝ) else 0) *
        (∫ q : ℝ in Set.Ioc q_lo q_hi,
          (if physicalSourceCountMeasure X (Set.Ioi q) = 0 ∧
              (2 : ℝ) ≤ (physicalSourceCountMeasure X).real (Set.Ioc ((T - q) / μ) q)
            then (1 : ℝ) else 0) ∂(physicalSourceCountMeasure X)) *
        W (fun l => trialCellIndex (X l))) ≤
      ∑ k : Fin (d + 1), Fk k X := by
    intro X
    by_cases hr : (∑ l : Fin (d + 1), trialCellIndex (X l)) ∈ Finset.Icc rLo rHi
    · simp only [hr, ↓reduceIte, one_mul]
      rw [ENNReal.ofReal_mul (integral_nonneg (fun _ => by split_ifs <;> norm_num))]
      have hboch := kind1_bochner_integral_le X hq_lo hmu_pos hr_lo_pos
      refine (mul_le_mul' hboch le_rfl).trans ?_
      by_cases h2 : (∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi q_hi) = 0) ∧
          (2 : ℝ) ≤ (physicalSourceCountMeasure X).real (Set.Ioc r_lo q_hi)
      · have h2' : (∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi q_hi) = 0) ∧
            (2 : ℝ) ≤ (physicalSourceCountMeasure X).real (Set.Ioc ((T - q_hi) / μ) q_hi) := h2
        rw [ite_eq_left_iff.mpr (fun h => absurd h2' h)]
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun k _ => ?_)
        dsimp only [Fk]
        have hcond_ok : condX X := ⟨hr, h2.1, h2.2⟩
        simp only [h2.1 k, hcond_ok, ↓reduceIte, one_mul]
        rw [mul_comm]
      · have h2' : ¬((∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi q_hi) = 0) ∧
            (2 : ℝ) ≤ (physicalSourceCountMeasure X).real (Set.Ioc ((T - q_hi) / μ) q_hi)) := h2
        rw [ite_eq_right_iff.mpr (fun h => absurd h h2'), zero_mul]
        exact zero_le
    · simp only [hr, ↓reduceIte, zero_mul, ENNReal.ofReal_zero]
      exact zero_le
  have hstep1 :
      ∫⁻ X : Fin (d + 1) → FiniteMeasure ℝ,
        ENNReal.ofReal (
          (if (∑ l : Fin (d + 1), trialCellIndex (X l)) ∈ Finset.Icc rLo rHi then (1 : ℝ) else 0) *
          (∫ q : ℝ in Set.Ioc q_lo q_hi,
            (if physicalSourceCountMeasure X (Set.Ioi q) = 0 ∧
                (2 : ℝ) ≤ (physicalSourceCountMeasure X).real (Set.Ioc ((T - q) / μ) q)
              then (1 : ℝ) else 0) ∂(physicalSourceCountMeasure X)) *
          W (fun l => trialCellIndex (X l)))
        ∂Measure.pi (fun _ : Fin (d + 1) => trialPhysicalMeasure) ≤
      ∑ k : Fin (d + 1),
        ∫⁻ X : Fin (d + 1) → FiniteMeasure ℝ, Fk k X
          ∂Measure.pi (fun _ : Fin (d + 1) => trialPhysicalMeasure) :=
    (lintegral_mono hpt).trans (le_of_eq (lintegral_finset_sum_ennreal _ _ (fun k _ => hFk_meas k)))
  -- Step 2: Bound each coordinate `k` via `trialPhysicalMeasure_mecke_one`
  have hcoord : ∀ k : Fin (d + 1),
      ∫⁻ X : Fin (d + 1) → FiniteMeasure ℝ, Fk k X
        ∂Measure.pi (fun _ : Fin (d + 1) => trialPhysicalMeasure) ≤
      ENNReal.ofReal (Real.log (q_hi / q_lo)) *
        ∑ dq ∈ Finset.Icc ⌊q_lo / (trialMesh : ℝ)⌋₊ (⌊q_hi / (trialMesh : ℝ)⌋₊ + 1),
          ∑ r ∈ Finset.Icc rLo rHi,
            if dq ≤ r then
              ∑ idx : Fin (d + 1) → Fin (r - dq + 1),
                if (∑ l : Fin (d + 1), (idx l).val) = r - dq then
                  ENNReal.ofReal (W (fun l => if l = k then (idx l).val + dq else (idx l).val) *
                    ∑ i : Fin (d + 1),
                      ∏ l : Fin (d + 1),
                        if l = i then
                          (trialCellWeight q_hi (idx l).val - trialCellWeight r_lo (idx l).val)
                        else trialCellWeight q_hi (idx l).val)
                else 0
            else 0 := by
    intro k
    rw [lintegral_pi_finSuccAbove_phys k (Fk k) (hFk_meas k)]
    let gX : (Fin (d + 1) → FiniteMeasure ℝ) → ℝ≥0∞ :=
      fun X => if condX X then ENNReal.ofReal (W (fun l => trialCellIndex (X l))) else 0
    have hgX_meas : Measurable gX := Measurable.ite hcondX_meas hW_meas measurable_const
    let Hx : FiniteMeasure ℝ → ℝ → ℝ≥0∞ := fun x _ =>
      ∫⁻ Y : Fin d → FiniteMeasure ℝ,
        gX (k.insertNth (α := fun _ => FiniteMeasure ℝ) x Y)
        ∂(Measure.pi (fun _ : Fin d => trialPhysicalMeasure))
    have hrew_x : ∫⁻ x : FiniteMeasure ℝ,
        (∫⁻ Y : Fin d → FiniteMeasure ℝ, Fk k (k.insertNth x Y)
          ∂Measure.pi (fun _ : Fin d => trialPhysicalMeasure))
        ∂trialPhysicalMeasure =
      ∫⁻ x in {x : FiniteMeasure ℝ | (x : Measure ℝ) (Set.Ioi q_hi) = 0},
        (∫⁻ q in Set.Ioc q_lo q_hi, Hx x q ∂(unweightedCount x))
        ∂trialPhysicalMeasure := by
      rw [← lintegral_indicator (measurableSet_coord_cap_zero q_hi)]
      refine lintegral_congr (fun x => ?_)
      by_cases hx : (x : Measure ℝ) (Set.Ioi q_hi) = 0
      · rw [Set.indicator_of_mem hx]
        have hFk_eq : ∀ Y : Fin d → FiniteMeasure ℝ,
            Fk k (k.insertNth x Y) =
              (if condX (k.insertNth x Y)
                then ENNReal.ofReal (W (fun l => trialCellIndex (k.insertNth (α := fun _ => FiniteMeasure ℝ) x Y l)))
                else 0) * unweightedCount x (Set.Ioc q_lo q_hi) := by
          intro Y
          dsimp only [Fk]
          simp only [Fin.insertNth_apply_same, hx, ↓reduceIte, one_mul]
        simp_rw [hFk_eq]
        rw [lintegral_mul_const' _ _ (unweightedCount_Ioc_ne_top x hq_lo)]
        dsimp only [Hx]
        rw [setLIntegral_const]
      · rw [Set.indicator_of_notMem hx]
        have hzero : ∀ Y : Fin d → FiniteMeasure ℝ, Fk k (k.insertNth x Y) = 0 := by
          intro Y; dsimp only [Fk]; simp [Fin.insertNth_apply_same, hx]
        simp_rw [hzero, lintegral_zero]
    rw [hrew_x]
    have hHx_meas : Measurable (Function.uncurry Hx) :=
      (measurable_lintegral_insertNth k gX hgX_meas).comp measurable_fst
    rw [trialPhysicalMeasure_mecke_one hq_lo hq_le (le_refl q_hi) hq_cap Hx hHx_meas]
    let B_k : ℝ≥0∞ :=
      ∑ dq ∈ Finset.Icc ⌊q_lo / (trialMesh : ℝ)⌋₊ (⌊q_hi / (trialMesh : ℝ)⌋₊ + 1),
        ∑ r ∈ Finset.Icc rLo rHi,
          if dq ≤ r then
            ∑ idx : Fin (d + 1) → Fin (r - dq + 1),
              if (∑ l : Fin (d + 1), (idx l).val) = r - dq then
                ENNReal.ofReal (W (fun l => if l = k then (idx l).val + dq else (idx l).val) *
                  ∑ i : Fin (d + 1),
                    ∏ l : Fin (d + 1),
                      if l = i then
                        (trialCellWeight q_hi (idx l).val - trialCellWeight r_lo (idx l).val)
                      else trialCellWeight q_hi (idx l).val)
              else 0
          else 0
    have hterm_meas : ∀ (dq r : ℕ), Measurable (fun X : Fin (d + 1) → FiniteMeasure ℝ =>
        if dq ≤ r then
          (if (∑ l : Fin (d + 1), trialCellIndex (X l)) = r - dq ∧
              (∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi q_hi) = 0)
            then ENNReal.ofReal (W (fun l => if l = k then trialCellIndex (X l) + dq else trialCellIndex (X l))) *
              ∑ i : Fin (d + 1),
                if (X i : Measure ℝ) (Set.Ioc r_lo q_hi) ≠ 0 then (1 : ℝ≥0∞) else 0
            else 0)
        else 0) := fun dq r => by
      split_ifs
      · have hs1 : MeasurableSet {X : Fin (d + 1) → FiniteMeasure ℝ |
            (∑ l : Fin (d + 1), trialCellIndex (X l)) = r - dq} :=
          (measurableSet_singleton (r - dq)).preimage measurable_trialCellIndex_sum
        have hW_sh : Measurable (fun X : Fin (d + 1) → FiniteMeasure ℝ =>
            ENNReal.ofReal (W (fun l => if l = k then trialCellIndex (X l) + dq else trialCellIndex (X l)))) :=
          (measurable_of_countable (fun idx : Fin (d + 1) → ℕ =>
            ENNReal.ofReal (W (fun l => if l = k then idx l + dq else idx l)))).comp
              measurable_trialCellIndex_vec
        have hind_m : Measurable (fun X : Fin (d + 1) → FiniteMeasure ℝ =>
            ∑ i : Fin (d + 1), if (X i : Measure ℝ) (Set.Ioc r_lo q_hi) ≠ 0 then (1 : ℝ≥0∞) else 0) :=
          Finset.measurable_sum _ (fun i _ =>
            Measurable.ite ((measurableSet_coord_Ioc_ne_zero r_lo q_hi).preimage (measurable_pi_apply i))
              measurable_const measurable_const)
        exact Measurable.ite (hs1.inter (measurableSet_all_cap_zero q_hi)) (hW_sh.mul hind_m) measurable_const
      · exact measurable_const
    have hinner_le : ∀ q ∈ Set.Ioc q_lo q_hi,
        ∫⁻ x in {x : FiniteMeasure ℝ | (x : Measure ℝ) (Set.Ioi q_hi) = 0},
          Hx (x + weightedAtom q) q ∂trialPhysicalMeasure ≤ B_k := by
      intro q hq
      have hq0 : 0 < q := hq_lo.trans hq.1
      have hrew_pi : ∫⁻ x in {x : FiniteMeasure ℝ | (x : Measure ℝ) (Set.Ioi q_hi) = 0},
          Hx (x + weightedAtom q) q ∂trialPhysicalMeasure ≤
        ∑ dq ∈ Finset.Icc ⌊q_lo / (trialMesh : ℝ)⌋₊ (⌊q_hi / (trialMesh : ℝ)⌋₊ + 1),
          ∑ r ∈ Finset.Icc rLo rHi,
            if dq ≤ r then
              ∫⁻ X : Fin (d + 1) → FiniteMeasure ℝ,
                (if (∑ l : Fin (d + 1), trialCellIndex (X l)) = r - dq ∧
                    (∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi q_hi) = 0)
                  then ENNReal.ofReal (W (fun l => if l = k then trialCellIndex (X l) + dq else trialCellIndex (X l))) *
                    ∑ i : Fin (d + 1),
                      if (X i : Measure ℝ) (Set.Ioc r_lo q_hi) ≠ 0 then (1 : ℝ≥0∞) else 0
                  else 0)
                ∂Measure.pi (fun _ : Fin (d + 1) => trialPhysicalMeasure)
            else 0 := by
        rw [← lintegral_indicator (measurableSet_coord_cap_zero q_hi)]
        have hle_pi : ∫⁻ x : FiniteMeasure ℝ,
            ({x : FiniteMeasure ℝ | (x : Measure ℝ) (Set.Ioi q_hi) = 0}).indicator
              (fun x => Hx (x + weightedAtom q) q) x ∂trialPhysicalMeasure ≤
          ∫⁻ X : Fin (d + 1) → FiniteMeasure ℝ,
            (∑ dq ∈ Finset.Icc ⌊q_lo / (trialMesh : ℝ)⌋₊ (⌊q_hi / (trialMesh : ℝ)⌋₊ + 1),
              ∑ r ∈ Finset.Icc rLo rHi,
                if dq ≤ r then
                  (if (∑ l : Fin (d + 1), trialCellIndex (X l)) = r - dq ∧
                      (∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi q_hi) = 0)
                    then ENNReal.ofReal (W (fun l => if l = k then trialCellIndex (X l) + dq else trialCellIndex (X l))) *
                      ∑ i : Fin (d + 1),
                        if (X i : Measure ℝ) (Set.Ioc r_lo q_hi) ≠ 0 then (1 : ℝ≥0∞) else 0
                    else 0)
                else 0)
            ∂Measure.pi (fun _ : Fin (d + 1) => trialPhysicalMeasure) := by
          rw [lintegral_pi_finSuccAbove_phys k _
            (Finset.measurable_sum _ (fun dq _ => Finset.measurable_sum _ (fun r _ => hterm_meas dq r)))]
          refine lintegral_mono (fun x => ?_)
          by_cases hx : (x : Measure ℝ) (Set.Ioi q_hi) = 0
          · rw [Set.indicator_of_mem hx]
            dsimp only [Hx, gX]
            refine lintegral_mono (fun Y => ?_)
            set X : Fin (d + 1) → FiniteMeasure ℝ := k.insertNth (α := fun _ => FiniteMeasure ℝ) x Y
            set X' : Fin (d + 1) → FiniteMeasure ℝ := k.insertNth (α := fun _ => FiniteMeasure ℝ) (x + weightedAtom q) Y
            split_ifs with hcond
            · rcases hcond with ⟨hrX', hcapX', h2⟩
              have hbd := trialCellIndex_add_weightedAtom_bounds x hq_lo hq
              set dq0 : ℕ := trialCellIndex (x + weightedAtom q) - trialCellIndex x
              have hdq0_mem : dq0 ∈ Finset.Icc ⌊q_lo / (trialMesh : ℝ)⌋₊ (⌊q_hi / (trialMesh : ℝ)⌋₊ + 1) := by
                rw [Finset.mem_Icc]; omega
              set r0 : ℕ := ∑ l : Fin (d + 1), trialCellIndex (X' l)
              have hX'_idx : ∀ l : Fin (d + 1),
                  trialCellIndex (X' l) = if l = k then trialCellIndex (X l) + dq0 else trialCellIndex (X l) := by
                intro l
                by_cases hlk : l = k
                · subst hlk; simp only [X, X', Fin.insertNth_apply_same, ↓reduceIte]; omega
                · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hlk
                  simp [X, X', Fin.succAbove_ne, Fin.insertNth_apply_succAbove]
              have hr0_eq : r0 = (∑ l : Fin (d + 1), trialCellIndex (X l)) + dq0 := by
                dsimp only [r0]
                simp_rw [hX'_idx]
                have hsplit : (∑ l : Fin (d + 1),
                    if l = k then trialCellIndex (X l) + dq0 else trialCellIndex (X l)) =
                  (∑ l : Fin (d + 1), trialCellIndex (X l)) +
                  (∑ l : Fin (d + 1), if l = k then dq0 else 0) := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl (fun l _ => by split_ifs <;> ring)
                rw [hsplit, Finset.sum_ite_eq' Finset.univ k (fun _ => dq0)]
                simp
              have hdq0_le : dq0 ≤ r0 := by omega
              have hsum_eq : (∑ l : Fin (d + 1), trialCellIndex (X l)) = r0 - dq0 := by omega
              have hcapX : ∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi q_hi) = 0 := by
                intro l
                by_cases hlk : l = k
                · subst hlk; simpa [X] using hx
                · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hlk
                  simpa [X, X'] using hcapX' (k.succAbove m)
              have hcount_add := kind1_count_insertNth_add k x Y hq0
              have hr_lo_lt_q : r_lo < q := by
                have h1 : r_lo ≤ (T - q_lo) / μ :=
                  div_le_div_of_nonneg_right (by linarith [hq_le]) hmu_pos.le
                exact (h1.trans_lt hr_lt_q).trans hq.1
              have h2_q : (2 : ℝ) ≤ (physicalSourceCountMeasure X + Measure.dirac q).real (Set.Ioc r_lo q_hi) := by
                rwa [← hcount_add]
              have hind1 : (1 : ℝ≥0∞) ≤ ∑ i : Fin (d + 1),
                  if (X i : Measure ℝ) (Set.Ioc r_lo q_hi) ≠ 0 then (1 : ℝ≥0∞) else 0 := by
                by_contra hlt
                push Not at hlt
                have hall0 : ∀ i : Fin (d + 1), (X i : Measure ℝ) (Set.Ioc r_lo q_hi) = 0 := by
                  intro i
                  by_contra hne
                  have ht : (if (X i : Measure ℝ) (Set.Ioc r_lo q_hi) ≠ 0 then (1 : ℝ≥0∞) else 0) = 1 := by
                    simp [hne]
                  have hge : (1 : ℝ≥0∞) ≤ ∑ j' : Fin (d + 1),
                      if (X j' : Measure ℝ) (Set.Ioc r_lo q_hi) ≠ 0 then (1 : ℝ≥0∞) else 0 :=
                    ht.symm.le.trans (Finset.single_le_sum
                      (f := fun j' : Fin (d + 1) =>
                        if (X j' : Measure ℝ) (Set.Ioc r_lo q_hi) ≠ 0 then (1 : ℝ≥0∞) else 0)
                      (fun _ _ => zero_le) (Finset.mem_univ i))
                  exact not_lt_of_ge hge hlt
                have hN0 : physicalSourceCountMeasure X (Set.Ioc r_lo q_hi) = 0 := by
                  rw [physicalSourceCountMeasure_eq_sum, finset_sum_measure_apply]
                  exact Finset.sum_eq_zero (fun i _ =>
                    unweightedCount_apply_zero_of_measure_zero measurableSet_Ioc (hall0 i))
                have hdir : (Measure.dirac q) (Set.Ioc r_lo q_hi) = 1 := by
                  rw [Measure.dirac_apply' q measurableSet_Ioc,
                    Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hr_lo_lt_q, hq.2⟩)]
                  rfl
                have hreal : (physicalSourceCountMeasure X + Measure.dirac q).real (Set.Ioc r_lo q_hi) = 1 := by
                  rw [Measure.real, add_apply, hN0, zero_add, hdir]; simp
                linarith
              have hsingle : ENNReal.ofReal (W (fun l => trialCellIndex (X' l))) ≤
                  (if dq0 ≤ r0 then
                    (if (∑ l : Fin (d + 1), trialCellIndex (X l)) = r0 - dq0 ∧
                        (∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi q_hi) = 0)
                      then ENNReal.ofReal (W (fun l => if l = k then trialCellIndex (X l) + dq0 else trialCellIndex (X l))) *
                        ∑ i : Fin (d + 1),
                          if (X i : Measure ℝ) (Set.Ioc r_lo q_hi) ≠ 0 then (1 : ℝ≥0∞) else 0
                      else 0)
                  else 0) := by
                simp only [hdq0_le, hsum_eq, hcapX, ↓reduceIte]
                rw [congrArg W (funext hX'_idx)]
                calc ENNReal.ofReal (W (fun l => if l = k then trialCellIndex (X l) + dq0 else trialCellIndex (X l)))
                    = ENNReal.ofReal (W (fun l => if l = k then trialCellIndex (X l) + dq0 else trialCellIndex (X l))) * 1 :=
                      (mul_one _).symm
                  _ ≤ _ := mul_le_mul' le_rfl hind1
              refine hsingle.trans ?_
              let term_fn : ℕ → ℕ → ℝ≥0∞ := fun dq r =>
                if dq ≤ r then
                  (if (∑ l : Fin (d + 1), trialCellIndex (X l)) = r - dq ∧
                      (∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi q_hi) = 0)
                    then ENNReal.ofReal (W (fun l => if l = k then trialCellIndex (X l) + dq else trialCellIndex (X l))) *
                      ∑ i : Fin (d + 1),
                        if (X i : Measure ℝ) (Set.Ioc r_lo q_hi) ≠ 0 then (1 : ℝ≥0∞) else 0
                    else 0)
                else 0
              have hstep_r : term_fn dq0 r0 ≤ ∑ r ∈ Finset.Icc rLo rHi, term_fn dq0 r :=
                Finset.single_le_sum (f := fun r => term_fn dq0 r) (fun _ _ => zero_le) hrX'
              exact hstep_r.trans (Finset.single_le_sum (f := fun dq => ∑ r ∈ Finset.Icc rLo rHi, term_fn dq r)
                (fun _ _ => zero_le) hdq0_mem)
            · exact zero_le
          · rw [Set.indicator_of_notMem hx]; exact zero_le
        refine hle_pi.trans (le_of_eq ?_)
        rw [lintegral_finset_sum_ennreal _ _ (fun dq _ => Finset.measurable_sum _ (fun r _ => hterm_meas dq r))]
        refine Finset.sum_congr rfl (fun dq _ => ?_)
        rw [lintegral_finset_sum_ennreal _ _ (fun r _ => hterm_meas dq r)]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        split_ifs
        · rfl
        · rw [lintegral_zero]
      refine hrew_pi.trans (le_of_eq ?_)
      dsimp only [B_k]
      refine Finset.sum_congr rfl (fun dq _ => Finset.sum_congr rfl (fun r _ => ?_))
      split_ifs with hdq
      · have hdecomp := lintegral_pi_radial_decomp (d := d + 1) (r - dq) (r - dq)
          (fun X =>
            if (∑ l : Fin (d + 1), trialCellIndex (X l)) = r - dq ∧
                (∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi q_hi) = 0)
              then ENNReal.ofReal (W (fun l => if l = k then trialCellIndex (X l) + dq else trialCellIndex (X l))) *
                ∑ i : Fin (d + 1),
                  if (X i : Measure ℝ) (Set.Ioc r_lo q_hi) ≠ 0 then (1 : ℝ≥0∞) else 0
              else 0)
          (by simpa [hdq] using hterm_meas dq r)
          (fun X hnot => by
            have hne : (∑ l : Fin (d + 1), trialCellIndex (X l)) ≠ r - dq := by
              intro h; exact hnot (Finset.mem_Icc.mpr ⟨h.ge, h.le⟩)
            simp [hne])
        rw [hdecomp, Finset.Icc_self, Finset.sum_singleton]
        refine Finset.sum_congr rfl (fun idx _ => ?_)
        split_ifs with hsum_idx
        · have hcell_set : MeasurableSet {X : Fin (d + 1) → FiniteMeasure ℝ |
              ∀ l : Fin (d + 1), trialCellIndex (X l) = (idx l).val} := by
            have heq : {X : Fin (d + 1) → FiniteMeasure ℝ |
                ∀ l : Fin (d + 1), trialCellIndex (X l) = (idx l).val} =
                ⋂ l : Fin (d + 1), {X : Fin (d + 1) → FiniteMeasure ℝ |
                  trialCellIndex (X l) = (idx l).val} := by ext X; simp
            rw [heq]
            exact MeasurableSet.iInter (fun l => (measurableSet_singleton (idx l).val).preimage
              (measurable_trialCellIndex.comp (measurable_pi_apply l)))
          have hsub_ind :
              ∫⁻ X in {X : Fin (d + 1) → FiniteMeasure ℝ | ∀ l : Fin (d + 1), trialCellIndex (X l) = (idx l).val},
                (if (∑ l : Fin (d + 1), trialCellIndex (X l)) = r - dq ∧
                    (∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi q_hi) = 0)
                  then ENNReal.ofReal (W (fun l => if l = k then trialCellIndex (X l) + dq else trialCellIndex (X l))) *
                    ∑ i : Fin (d + 1),
                      if (X i : Measure ℝ) (Set.Ioc r_lo q_hi) ≠ 0 then (1 : ℝ≥0∞) else 0
                  else 0)
                ∂Measure.pi (fun _ : Fin (d + 1) => trialPhysicalMeasure) =
              ∫⁻ X in {X : Fin (d + 1) → FiniteMeasure ℝ |
                  (∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi q_hi) = 0) ∧
                  (∀ l : Fin (d + 1), trialCellIndex (X l) = (idx l).val)},
                (ENNReal.ofReal (W (fun l => if l = k then (idx l).val + dq else (idx l).val)) *
                  ∑ i : Fin (d + 1),
                    ∏ l : Fin (d + 1),
                      if l = i then
                        (if (X l : Measure ℝ) (Set.Ioc r_lo q_hi) ≠ 0 then (1 : ℝ≥0∞) else 0)
                      else 1)
                ∂Measure.pi (fun _ : Fin (d + 1) => trialPhysicalMeasure) := by
            have hset_inter : {X : Fin (d + 1) → FiniteMeasure ℝ | (∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi q_hi) = 0) ∧ (∀ l : Fin (d + 1), trialCellIndex (X l) = (idx l).val)} = {X : Fin (d + 1) → FiniteMeasure ℝ | ∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi q_hi) = 0} ∩ {X : Fin (d + 1) → FiniteMeasure ℝ | ∀ l : Fin (d + 1), trialCellIndex (X l) = (idx l).val} := rfl
            rw [hset_inter, ← lintegral_indicator hcell_set,
              ← lintegral_indicator ((measurableSet_all_cap_zero q_hi).inter hcell_set)]
            refine lintegral_congr (fun X => ?_)
            by_cases hXcell : ∀ l : Fin (d + 1), trialCellIndex (X l) = (idx l).val
            · have hsumX : (∑ l : Fin (d + 1), trialCellIndex (X l)) = r - dq := by
                rw [Finset.sum_congr rfl (fun l _ => hXcell l), hsum_idx]
              have hWX : W (fun l => if l = k then trialCellIndex (X l) + dq else trialCellIndex (X l)) =
                  W (fun l => if l = k then (idx l).val + dq else (idx l).val) :=
                congrArg W (funext (fun l => by rw [hXcell l]))
              by_cases hXcap : ∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi q_hi) = 0
              · have hXinter : X ∈ {X : Fin (d + 1) → FiniteMeasure ℝ | ∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi q_hi) = 0} ∩
                    {X : Fin (d + 1) → FiniteMeasure ℝ | ∀ l : Fin (d + 1), trialCellIndex (X l) = (idx l).val} :=
                  ⟨hXcap, hXcell⟩
                rw [Set.indicator_of_mem hXcell, Set.indicator_of_mem hXinter]
                simp only [hsumX, hXcap, and_self, ↓reduceIte, hWX]
                congr 1
                refine Finset.sum_congr rfl (fun i _ => ?_)
                rw [Finset.prod_ite_eq' Finset.univ i]; simp
              · have hnot1 : X ∉ {X : Fin (d + 1) → FiniteMeasure ℝ | ∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi q_hi) = 0} ∩
                    {X : Fin (d + 1) → FiniteMeasure ℝ | ∀ l : Fin (d + 1), trialCellIndex (X l) = (idx l).val} :=
                  fun h => hXcap h.1
                rw [Set.indicator_of_mem hXcell, Set.indicator_of_notMem hnot1]
                simp [hXcap]
            · have hnot2 : X ∉ {X : Fin (d + 1) → FiniteMeasure ℝ | ∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi q_hi) = 0} ∩
                  {X : Fin (d + 1) → FiniteMeasure ℝ | ∀ l : Fin (d + 1), trialCellIndex (X l) = (idx l).val} :=
                fun h => hXcell h.2
              rw [Set.indicator_of_notMem hXcell, Set.indicator_of_notMem hnot2]
          have hprod_m : ∀ i : Fin (d + 1), Measurable (fun X : Fin (d + 1) → FiniteMeasure ℝ =>
              ∏ l : Fin (d + 1),
                if l = i then (if (X l : Measure ℝ) (Set.Ioc r_lo q_hi) ≠ 0 then (1 : ℝ≥0∞) else 0) else 1) :=
            fun i => Finset.measurable_prod _ (fun l _ => by
              split_ifs
              · exact Measurable.ite ((measurableSet_coord_Ioc_ne_zero r_lo q_hi).preimage (measurable_pi_apply l))
                  measurable_const measurable_const
              · exact measurable_const)
          rw [hsub_ind, lintegral_const_mul _ (Finset.measurable_sum _ (fun i _ => hprod_m i)),
            lintegral_finset_sum_ennreal _ _ (fun i _ => hprod_m i)]
          have hprod_eval : ∀ i : Fin (d + 1),
              ∫⁻ X in {X : Fin (d + 1) → FiniteMeasure ℝ |
                  (∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi q_hi) = 0) ∧
                  (∀ l : Fin (d + 1), trialCellIndex (X l) = (idx l).val)},
                (∏ l : Fin (d + 1),
                  if l = i then
                    (if (X l : Measure ℝ) (Set.Ioc r_lo q_hi) ≠ 0 then (1 : ℝ≥0∞) else 0)
                  else 1)
                ∂Measure.pi (fun _ : Fin (d + 1) => trialPhysicalMeasure) =
              ENNReal.ofReal (∏ l : Fin (d + 1),
                if l = i then (trialCellWeight q_hi (idx l).val - trialCellWeight r_lo (idx l).val)
                else trialCellWeight q_hi (idx l).val) := by
            intro i
            rw [lintegral_pi_cap_cell_prod q_hi
              (fun l x => if l = i then (if (x : Measure ℝ) (Set.Ioc r_lo q_hi) ≠ 0 then (1 : ℝ≥0∞) else 0) else 1)
              (fun l => by
                split_ifs
                · exact Measurable.ite (measurableSet_coord_Ioc_ne_zero r_lo q_hi)
                    measurable_const measurable_const
                · exact measurable_const)
              (fun l => (idx l).val)]
            rw [ENNReal.ofReal_prod_of_nonneg (fun l _ => by
              split_ifs
              · exact sub_nonneg.mpr (trialCellWeight_mono_c hr_lo_pos hr_lo_le_q_hi (idx l).val)
              · exact trialCellWeight_nonneg q_hi (idx l).val)]
            refine Finset.prod_congr rfl (fun l _ => ?_)
            split_ifs
            · have hind_eq : (fun x : FiniteMeasure ℝ =>
                  if (x : Measure ℝ) (Set.Ioc r_lo q_hi) ≠ 0 then (1 : ℝ≥0∞) else 0) =
                  ({x : FiniteMeasure ℝ | (x : Measure ℝ) (Set.Ioc r_lo q_hi) ≠ 0}).indicator (fun _ => 1) := by
                funext x; by_cases h : (x : Measure ℝ) (Set.Ioc r_lo q_hi) ≠ 0 <;> simp [h]
              rw [hind_eq, lintegral_indicator (measurableSet_coord_Ioc_ne_zero r_lo q_hi),
                setLIntegral_one, Measure.restrict_apply (measurableSet_coord_Ioc_ne_zero r_lo q_hi)]
              have hset : {x : FiniteMeasure ℝ | (x : Measure ℝ) (Set.Ioc r_lo q_hi) ≠ 0} ∩
                  {x : FiniteMeasure ℝ | (x : Measure ℝ) (Set.Ioi q_hi) = 0 ∧ trialCellIndex x = (idx l).val} =
                  {x : FiniteMeasure ℝ | (x : Measure ℝ) (Set.Ioi q_hi) = 0 ∧
                    (x : Measure ℝ) (Set.Ioc r_lo q_hi) ≠ 0 ∧ trialCellIndex x = (idx l).val} := by
                ext x; simp only [Set.mem_inter_iff, Set.mem_setOf_eq]; tauto
              rw [hset]
              exact trialPhysicalMeasure_cell_diff hr_lo_pos hr_lo_le_q_hi hq_cap (idx l).val
            · rw [setLIntegral_one]
              exact trialPhysicalMeasure_cell hq_hi_pos hq_cap (idx l).val
          simp_rw [hprod_eval]
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.prod_nonneg (fun l _ => by
            split_ifs
            · exact sub_nonneg.mpr (trialCellWeight_mono_c hr_lo_pos hr_lo_le_q_hi (idx l).val)
            · exact trialCellWeight_nonneg q_hi (idx l).val)),
            ← ENNReal.ofReal_mul (hW_nn _)]
        · rfl
      · rfl
    calc ∫⁻ q in Set.Ioc q_lo q_hi,
          ENNReal.ofReal q⁻¹ *
            ∫⁻ x in {x : FiniteMeasure ℝ | (x : Measure ℝ) (Set.Ioi q_hi) = 0},
              Hx (x + weightedAtom q) q ∂trialPhysicalMeasure
        ≤ ∫⁻ q in Set.Ioc q_lo q_hi, ENNReal.ofReal q⁻¹ * B_k :=
          setLIntegral_mono' measurableSet_Ioc (fun q hq => mul_le_mul' le_rfl (hinner_le q hq))
      _ = (∫⁻ q in Set.Ioc q_lo q_hi, ENNReal.ofReal q⁻¹) * B_k :=
          lintegral_mul_const _ (measurable_id.inv.ennreal_ofReal)
      _ = ENNReal.ofReal (Real.log (q_hi / q_lo)) * B_k := by rw [lintegral_inv_Ioc hq_lo hq_le]
  -- Step 3: Combine across `k : Fin (d + 1)`
  refine hstep1.trans ?_
  calc ∑ k : Fin (d + 1),
        ∫⁻ X : Fin (d + 1) → FiniteMeasure ℝ, Fk k X
          ∂Measure.pi (fun _ : Fin (d + 1) => trialPhysicalMeasure)
      ≤ ∑ k : Fin (d + 1),
          ENNReal.ofReal (Real.log (q_hi / q_lo)) *
            ∑ dq ∈ Finset.Icc ⌊q_lo / (trialMesh : ℝ)⌋₊ (⌊q_hi / (trialMesh : ℝ)⌋₊ + 1),
              ∑ r ∈ Finset.Icc rLo rHi,
                if dq ≤ r then
                  ∑ idx : Fin (d + 1) → Fin (r - dq + 1),
                    if (∑ l : Fin (d + 1), (idx l).val) = r - dq then
                      ENNReal.ofReal (W (fun l => if l = k then (idx l).val + dq else (idx l).val) *
                        ∑ i : Fin (d + 1),
                          ∏ l : Fin (d + 1),
                            if l = i then
                              (trialCellWeight q_hi (idx l).val - trialCellWeight r_lo (idx l).val)
                            else trialCellWeight q_hi (idx l).val)
                    else 0
                else 0 := Finset.sum_le_sum (fun k _ => hcoord k)
    _ = ENNReal.ofReal (Real.log (q_hi / q_lo) *
          ∑ dq ∈ Finset.Icc ⌊q_lo / (trialMesh : ℝ)⌋₊ (⌊q_hi / (trialMesh : ℝ)⌋₊ + 1),
            ∑ r ∈ Finset.Icc rLo rHi,
              if dq ≤ r then
                ∑ idx : Fin (d + 1) → Fin (r - dq + 1),
                  if (∑ l : Fin (d + 1), (idx l).val) = r - dq then
                    ∑ k : Fin (d + 1),
                      W (fun l => if l = k then (idx l).val + dq else (idx l).val) *
                      ∑ i : Fin (d + 1),
                        ∏ l : Fin (d + 1),
                          if l = i then
                            (trialCellWeight q_hi (idx l).val - trialCellWeight r_lo (idx l).val)
                          else trialCellWeight q_hi (idx l).val
                  else 0
              else 0) := by
        have hlog_nn : 0 ≤ Real.log (q_hi / q_lo) :=
          Real.log_nonneg ((one_le_div hq_lo).mpr hq_le)
        rw [← Finset.mul_sum, ENNReal.ofReal_mul hlog_nn]
        congr 1
        have hterm_nn : ∀ (dq r : ℕ) (idx : Fin (d + 1) → Fin (r - dq + 1)) (k : Fin (d + 1)),
            0 ≤ W (fun l => if l = k then (idx l).val + dq else (idx l).val) *
              ∑ i : Fin (d + 1),
                ∏ l : Fin (d + 1),
                  if l = i then (trialCellWeight q_hi (idx l).val - trialCellWeight r_lo (idx l).val)
                  else trialCellWeight q_hi (idx l).val := fun dq r idx k =>
          mul_nonneg (hW_nn _) (Finset.sum_nonneg (fun i _ => Finset.prod_nonneg (fun l _ => by
            split_ifs
            · exact sub_nonneg.mpr (trialCellWeight_mono_c hr_lo_pos hr_lo_le_q_hi (idx l).val)
            · exact trialCellWeight_nonneg q_hi (idx l).val)))
        rw [Finset.sum_comm, ENNReal.ofReal_sum_of_nonneg (fun dq _ => Finset.sum_nonneg (fun r _ => by
          split_ifs
          · exact Finset.sum_nonneg (fun idx _ => by
              split_ifs
              · exact Finset.sum_nonneg (fun k _ => hterm_nn dq r idx k)
              · exact le_refl 0)
          · exact le_refl 0))]
        refine Finset.sum_congr rfl (fun dq _ => ?_)
        rw [Finset.sum_comm, ENNReal.ofReal_sum_of_nonneg (fun r _ => by
          split_ifs
          · exact Finset.sum_nonneg (fun idx _ => by
              split_ifs
              · exact Finset.sum_nonneg (fun k _ => hterm_nn dq r idx k)
              · exact le_refl 0)
          · exact le_refl 0)]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        split_ifs with hdq
        · rw [Finset.sum_comm, ENNReal.ofReal_sum_of_nonneg (fun idx _ => by
            split_ifs
            · exact Finset.sum_nonneg (fun k _ => hterm_nn dq r idx k)
            · exact le_refl 0)]
          refine Finset.sum_congr rfl (fun idx _ => ?_)
          split_ifs with hsum_idx
          · rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => hterm_nn dq r idx k)]
          · simp
        · simp

/-- Full `kind = 1` cell-disintegration upper bound for `physicalSourceCover g j X * W`. -/
theorem kind1_lintegral_le_radial_sum {d : ℕ} (g : Fin 6) (j rLo rHi : ℕ)
    (hk1 : physicalSourceComponentKind g j = 1)
    (hmask : ∀ r, r ∉ Finset.Icc rLo rHi → physicalSourceRadialMask g j (d + 1) r = 0)
    (W : (Fin (d + 1) → ℕ) → ℝ) (hW_nn : ∀ idx, 0 ≤ W idx)
    (hq_lo : 0 < ((physicalSourceComponentEndpoints g j).1 : ℝ))
    (hq_le : ((physicalSourceComponentEndpoints g j).1 : ℝ) ≤
      ((physicalSourceComponentEndpoints g j).2 : ℝ))
    (hq_cap : ((physicalSourceComponentEndpoints g j).2 : ℝ) ≤ (trialLargestCap : ℝ))
    (hmu_pos : 0 < ((physicalSourceGroup g).order : ℝ))
    (hr_lo_pos : 0 < (((physicalSourceGroup g).threshold : ℝ) -
        ((physicalSourceComponentEndpoints g j).2 : ℝ)) /
      ((physicalSourceGroup g).order : ℝ))
    (hr_lt_q : (((physicalSourceGroup g).threshold : ℝ) -
        ((physicalSourceComponentEndpoints g j).1 : ℝ)) /
      ((physicalSourceGroup g).order : ℝ) <
      ((physicalSourceComponentEndpoints g j).1 : ℝ)) :
    ∫⁻ X : Fin (d + 1) → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover g j X * W (fun l => trialCellIndex (X l)))
      ∂Measure.pi (fun _ : Fin (d + 1) => trialPhysicalMeasure) ≤
    ENNReal.ofReal (Real.log (((physicalSourceComponentEndpoints g j).2 : ℝ) /
        ((physicalSourceComponentEndpoints g j).1 : ℝ)) *
      ∑ dq ∈ Finset.Icc ⌊((physicalSourceComponentEndpoints g j).1 : ℝ) / (trialMesh : ℝ)⌋₊
          (⌊((physicalSourceComponentEndpoints g j).2 : ℝ) / (trialMesh : ℝ)⌋₊ + 1),
        ∑ r ∈ Finset.Icc rLo rHi,
          if dq ≤ r then
            ∑ idx : Fin (d + 1) → Fin (r - dq + 1),
              if (∑ l : Fin (d + 1), (idx l).val) = r - dq then
                ∑ k : Fin (d + 1),
                  W (fun l => if l = k then (idx l).val + dq else (idx l).val) *
                  ∑ i : Fin (d + 1),
                    ∏ l : Fin (d + 1),
                      if l = i then
                        (trialCellWeight ((physicalSourceComponentEndpoints g j).2 : ℝ) (idx l).val -
                          trialCellWeight ((((physicalSourceGroup g).threshold : ℝ) -
                            ((physicalSourceComponentEndpoints g j).2 : ℝ)) /
                            ((physicalSourceGroup g).order : ℝ)) (idx l).val)
                      else trialCellWeight ((physicalSourceComponentEndpoints g j).2 : ℝ) (idx l).val
              else 0
          else 0) := by
  refine (lintegral_mono (fun X => ENNReal.ofReal_le_ofReal ?_)).trans
    (kind1_subinterval_lintegral_le_radial_sum g rLo rHi
      ((physicalSourceComponentEndpoints g j).1 : ℝ)
      ((physicalSourceComponentEndpoints g j).2 : ℝ)
      hq_lo hq_le hq_cap hmu_pos hr_lo_pos hr_lt_q W hW_nn)
  unfold physicalSourceCover
  dsimp only
  have hk0 : physicalSourceComponentKind g j ≠ 0 := by omega
  simp only [hk0, hk1, ↓reduceIte]
  set r : ℕ := ∑ i : Fin (d + 1), trialCellIndex (X i)
  set cap : ℝ := (physicalSourceAlignedCapIndex g r : ℝ) * (trialMesh : ℝ)
  have hint_nn : 0 ≤ ∫ q in Set.Ioc ((physicalSourceComponentEndpoints g j).1 : ℝ)
      ((physicalSourceComponentEndpoints g j).2 : ℝ),
      (if physicalSourceCountMeasure X (Set.Ioi q) = 0 ∧
          (2 : ℝ) ≤ (physicalSourceCountMeasure X).real
            (Set.Ioc ((((physicalSourceGroup g).threshold : ℝ) - q) /
              ((physicalSourceGroup g).order : ℝ)) q)
        then (1 : ℝ) else 0) ∂(physicalSourceCountMeasure X) :=
    integral_nonneg (fun _ => by split_ifs <;> norm_num)
  by_cases hcap : ∀ i : Fin (d + 1), (X i : Measure ℝ) (Set.Ioi cap) = 0
  · rw [if_pos hcap]
    by_cases hr : r ∈ Finset.Icc rLo rHi
    · rw [if_pos hr]
      have hχ := physicalSourceRadialMask_le_one g j (d + 1) r
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hχ hint_nn) (hW_nn _)
    · rw [if_neg hr, hmask r hr, zero_mul, zero_mul, zero_mul, zero_mul]
  · rw [if_neg hcap, zero_mul]
    by_cases hr : r ∈ Finset.Icc rLo rHi
    · rw [if_pos hr, one_mul]
      exact mul_nonneg hint_nn (hW_nn _)
    · rw [if_neg hr, zero_mul, zero_mul]

end Kind1Disintegration

end PrimeGap186
