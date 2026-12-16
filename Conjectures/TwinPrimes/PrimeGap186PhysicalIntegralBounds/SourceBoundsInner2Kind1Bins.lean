import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2Kind12
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2Bridge
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2VolterraCheck

set_option Elab.async false

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set

namespace PrimeGap186

section Kind1CellRowCertifier

private lemma momcert_finset_sum_measure_apply {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (μ : ι → Measure ℝ) (A : Set ℝ) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_apply, ih]

private lemma momcert_measurableSet_coord_cap_zero (c : ℝ) :
    MeasurableSet {x : FiniteMeasure ℝ | (x : Measure ℝ) (Set.Ioi c) = 0} :=
  (measurableSet_singleton 0).preimage
    ((Measure.measurable_coe measurableSet_Ioi).comp measurable_subtype_coe)

private lemma momcert_measurableSet_all_cap_zero {d : ℕ} (c : ℝ) :
    MeasurableSet {X : Fin d → FiniteMeasure ℝ | ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi c) = 0} := by
  have heq : {X : Fin d → FiniteMeasure ℝ | ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi c) = 0} =
      ⋂ l : Fin d, {X : Fin d → FiniteMeasure ℝ | (X l : Measure ℝ) (Set.Ioi c) = 0} := by
    ext X; simp
  rw [heq]
  exact MeasurableSet.iInter (fun l =>
    (momcert_measurableSet_coord_cap_zero c).preimage (measurable_pi_apply l))

private lemma momcert_ioi_zero_of_count_zero {d : ℕ} (X : Fin d → FiniteMeasure ℝ) {q : ℝ}
    (hq : 0 < q) (hN : physicalSourceCountMeasure X (Set.Ioi q) = 0) :
    ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi q) = 0 := by
  intro l
  rw [physicalSourceCountMeasure_eq_sum] at hN
  have hle : unweightedCount (X l) (Set.Ioi q) ≤
      (∑ i : Fin d, unweightedCount (X i)) (Set.Ioi q) := by
    rw [momcert_finset_sum_measure_apply]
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

private lemma momcert_count_Ioc_eq_zero_of_all_ioi_zero {d : ℕ} (X : Fin d → FiniteMeasure ℝ)
    {c a b : ℝ} (hc : 0 < c) (hca : c ≤ a)
    (hzero : ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi c) = 0) :
    physicalSourceCountMeasure X (Set.Ioc a b) = 0 := by
  rw [physicalSourceCountMeasure_eq_sum, momcert_finset_sum_measure_apply]
  refine Finset.sum_eq_zero (fun l _ => ?_)
  have hsub : Set.Ioc a b ⊆ Set.Ioi c := fun x hx => lt_of_le_of_lt hca hx.1
  have hsub0 : Set.Ioc a b ∩ Set.Ioi (0 : ℝ) = Set.Ioc a b :=
    Set.inter_eq_left.mpr (fun x hx => hc.trans (hsub hx))
  unfold unweightedCount
  rw [withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, hsub0]
  have hnull : (X l : Measure ℝ) (Set.Ioc a b) = 0 := measure_mono_null hsub (hzero l)
  rw [Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure]

/-- Polymorphic cell-partitioned `kind = 1` upper bound with `3 * trialMesh / t m` weight. -/
theorem kind1_bin_grid_lintegral_le {d : ℕ} (g : Fin 6) (rLo rHi N : ℕ)
    (t : ℕ → ℝ) (ht_mono : ∀ m, t m ≤ t (m + 1))
    (ht0_pos : 0 < t 0)
    (htN_cap : t N ≤ (trialLargestCap : ℝ))
    (hmu_pos : 0 < ((physicalSourceGroup g).order : ℝ))
    (hr_lo_pos : 0 < (((physicalSourceGroup g).threshold : ℝ) - t N) /
      ((physicalSourceGroup g).order : ℝ))
    (hr_lt_q : (((physicalSourceGroup g).threshold : ℝ) - t 0) /
      ((physicalSourceGroup g).order : ℝ) < t 0)
    (W : (Fin (d + 1) → ℕ) → ℝ) (hW_nn : ∀ idx, 0 ≤ W idx) :
    ∫⁻ X : Fin (d + 1) → FiniteMeasure ℝ,
      ENNReal.ofReal (
        (if (∑ l : Fin (d + 1), trialCellIndex (X l)) ∈ Finset.Icc rLo rHi then (1 : ℝ) else 0) *
        (∫ q : ℝ in Set.Ioc (t 0) (t N),
          (if physicalSourceCountMeasure X (Set.Ioi q) = 0 ∧
              (2 : ℝ) ≤ (physicalSourceCountMeasure X).real
                (Set.Ioc ((((physicalSourceGroup g).threshold : ℝ) - q) /
                  ((physicalSourceGroup g).order : ℝ)) q)
            then (1 : ℝ) else 0) ∂(physicalSourceCountMeasure X)) *
        W (fun l => trialCellIndex (X l)))
      ∂Measure.pi (fun _ : Fin (d + 1) => trialPhysicalMeasure) ≤
    ENNReal.ofReal (∑ m ∈ Finset.range N,
      (3 * (trialMesh : ℝ) / t m) *
        ∑ dq ∈ Finset.Icc ⌊t m / (trialMesh : ℝ)⌋₊ (⌊t (m + 1) / (trialMesh : ℝ)⌋₊ + 1),
          ∑ r ∈ Finset.Icc rLo rHi,
            if dq ≤ r then
              ∑ idx : Fin (d + 1) → Fin (r - dq + 1),
                if (∑ l : Fin (d + 1), (idx l).val) = r - dq then
                  ∑ k : Fin (d + 1),
                    W (fun l => if l = k then (idx l).val + dq else (idx l).val) *
                    ∑ i : Fin (d + 1),
                      ∏ l : Fin (d + 1),
                        if l = i then
                          (trialCellWeight (t (m + 1)) (idx l).val -
                            trialCellWeight ((((physicalSourceGroup g).threshold : ℝ) - t (m + 1)) /
                              ((physicalSourceGroup g).order : ℝ)) (idx l).val)
                        else trialCellWeight (t (m + 1)) (idx l).val
                else 0
            else 0) := by
  have ht_le : ∀ m k, m ≤ k → t m ≤ t k := by
    intro m k hmk
    induction hmk with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (ht_mono _)
  let μpi : Measure (Fin (d + 1) → FiniteMeasure ℝ) :=
    Measure.pi (fun _ : Fin (d + 1) => trialPhysicalMeasure)
  let F : (Fin (d + 1) → FiniteMeasure ℝ) → ℝ≥0∞ := fun X =>
    ENNReal.ofReal (
      (if (∑ l : Fin (d + 1), trialCellIndex (X l)) ∈ Finset.Icc rLo rHi then (1 : ℝ) else 0) *
      (∫ q : ℝ in Set.Ioc (t 0) (t N),
        (if physicalSourceCountMeasure X (Set.Ioi q) = 0 ∧
            (2 : ℝ) ≤ (physicalSourceCountMeasure X).real
              (Set.Ioc ((((physicalSourceGroup g).threshold : ℝ) - q) /
                ((physicalSourceGroup g).order : ℝ)) q)
          then (1 : ℝ) else 0) ∂(physicalSourceCountMeasure X)) *
      W (fun l => trialCellIndex (X l)))
  let G : ℕ → (Fin (d + 1) → FiniteMeasure ℝ) → ℝ≥0∞ := fun m X =>
    ENNReal.ofReal (
      (if (∑ l : Fin (d + 1), trialCellIndex (X l)) ∈ Finset.Icc rLo rHi then (1 : ℝ) else 0) *
      (∫ q : ℝ in Set.Ioc (t m) (t (m + 1)),
        (if physicalSourceCountMeasure X (Set.Ioi q) = 0 ∧
            (2 : ℝ) ≤ (physicalSourceCountMeasure X).real
              (Set.Ioc ((((physicalSourceGroup g).threshold : ℝ) - q) /
                ((physicalSourceGroup g).order : ℝ)) q)
          then (1 : ℝ) else 0) ∂(physicalSourceCountMeasure X)) *
      W (fun l => trialCellIndex (X l)))
  have hpoint : ∀ X : Fin (d + 1) → FiniteMeasure ℝ, F X ≤ ∑ m ∈ Finset.range N, G m X := by
    intro X
    dsimp only [F, G]
    by_cases hfin : ∀ m < N,
        IntegrableOn (fun q : ℝ =>
          if physicalSourceCountMeasure X (Set.Ioi q) = 0 ∧
              (2 : ℝ) ≤ (physicalSourceCountMeasure X).real
                (Set.Ioc ((((physicalSourceGroup g).threshold : ℝ) - q) /
                  ((physicalSourceGroup g).order : ℝ)) q)
            then (1 : ℝ) else 0)
          (Set.Ioc (t m) (t (m + 1))) (physicalSourceCountMeasure X)
    · rw [setIntegral_Ioc_partition t ht_mono N hfin, Finset.mul_sum, Finset.sum_mul]
      exact ENNReal.ofReal_sum_of_nonneg (fun m _ => by
        refine mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) ?_) (hW_nn _)
        exact MeasureTheory.integral_nonneg (fun q => by split_ifs <;> norm_num)) |> le_of_eq
    · have hnot_all : ¬ IntegrableOn (fun q : ℝ =>
          if physicalSourceCountMeasure X (Set.Ioi q) = 0 ∧
              (2 : ℝ) ≤ (physicalSourceCountMeasure X).real
                (Set.Ioc ((((physicalSourceGroup g).threshold : ℝ) - q) /
                  ((physicalSourceGroup g).order : ℝ)) q)
            then (1 : ℝ) else 0)
          (Set.Ioc (t 0) (t N)) (physicalSourceCountMeasure X) := by
        intro hall
        apply hfin
        intro m hm
        exact hall.mono_set (Set.Ioc_subset_Ioc (ht_le 0 m (Nat.zero_le m)) (ht_le (m + 1) N (by omega)))
      rw [MeasureTheory.integral_undef hnot_all, mul_zero, zero_mul, ENNReal.ofReal_zero]
      exact bot_le
  let S : ℕ → Set (Fin (d + 1) → FiniteMeasure ℝ) := fun m =>
    {X | ∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi (t (m + 1))) = 0} ∩
    {X | ∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi (t m)) = 0}ᶜ
  have hS_meas : ∀ m, MeasurableSet (S m) := fun m =>
    (momcert_measurableSet_all_cap_zero (t (m + 1))).inter
      (momcert_measurableSet_all_cap_zero (t m)).compl
  have hS_disj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) S := by
    intro m1 _ m2 _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro X hX1 hX2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hX2.2 (fun l => measure_mono_null (Set.Ioi_subset_Ioi (ht_le (m1 + 1) m2 hlt)) (hX1.1 l))
    · exact hX1.2 (fun l => measure_mono_null (Set.Ioi_subset_Ioi (ht_le (m2 + 1) m1 hlt)) (hX2.1 l))
  have hF_le_ind : ∀ X, F X ≤ (⋃ m ∈ Finset.range N, S m).indicator F X := by
    intro X
    by_cases hmem : X ∈ ⋃ m ∈ Finset.range N, S m
    · simp only [Set.indicator, hmem, ↓reduceIte, le_rfl]
    · simp only [Set.indicator, hmem, ↓reduceIte]
      have hzero : ∫ q : ℝ in Set.Ioc (t 0) (t N),
          (if physicalSourceCountMeasure X (Set.Ioi q) = 0 ∧
              (2 : ℝ) ≤ (physicalSourceCountMeasure X).real
                (Set.Ioc ((((physicalSourceGroup g).threshold : ℝ) - q) /
                  ((physicalSourceGroup g).order : ℝ)) q)
            then (1 : ℝ) else 0) ∂(physicalSourceCountMeasure X) = 0 := by
        by_cases h0 : ∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi (t 0)) = 0
        · have hnull := momcert_count_Ioc_eq_zero_of_all_ioi_zero X (b := t N) ht0_pos le_rfl h0
          rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]
        · have hnot : ∀ k ≤ N, ¬ (∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi (t k)) = 0) := by
            intro k hk
            induction k with
            | zero => exact h0
            | succ j ih =>
              intro hsucc
              apply hmem
              exact Set.mem_biUnion (Finset.mem_range.mpr (by omega)) ⟨hsucc, ih (by omega)⟩
          have hnotN := hnot N le_rfl
          refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (fun q hq => ?_)
          split_ifs with hqcond
          · exfalso
            apply hnotN
            intro l
            have hq0 := momcert_ioi_zero_of_count_zero X (ht0_pos.trans hq.1) hqcond.1 l
            exact measure_mono_null (Set.Ioi_subset_Ioi hq.2) hq0
          · rfl
      dsimp only [F]
      rw [hzero, mul_zero, zero_mul, ENNReal.ofReal_zero]
  have hstep1 : ∫⁻ X, F X ∂μpi ≤ ∑ m ∈ Finset.range N, ∫⁻ X in S m, F X ∂μpi := by
    calc ∫⁻ X, F X ∂μpi
        ≤ ∫⁻ X, (⋃ m ∈ Finset.range N, S m).indicator F X ∂μpi := lintegral_mono hF_le_ind
      _ = ∫⁻ X in ⋃ m ∈ Finset.range N, S m, F X ∂μpi :=
          lintegral_indicator (Finset.measurableSet_biUnion _ (fun m _ => hS_meas m)) F
      _ = ∑ m ∈ Finset.range N, ∫⁻ X in S m, F X ∂μpi :=
          lintegral_biUnion_finset hS_disj (fun m _ => hS_meas m) F
  have hstep2 : ∑ m ∈ Finset.range N, ∫⁻ X in S m, F X ∂μpi ≤
      ∑ m ∈ Finset.range N, ∫⁻ X, G m X ∂μpi := by
    refine Finset.sum_le_sum (fun m hm => ?_)
    have hFG : ∀ X ∈ S m, F X ≤ G m X := by
      intro X hXm
      refine (hpoint X).trans ?_
      have hsum_eq : ∑ m' ∈ Finset.range N, G m' X = G m X := by
        refine Finset.sum_eq_single m (fun m' hm' hne => ?_) (fun hnot => absurd hm hnot)
        have hzero : ∫ q : ℝ in Set.Ioc (t m') (t (m' + 1)),
            (if physicalSourceCountMeasure X (Set.Ioi q) = 0 ∧
                (2 : ℝ) ≤ (physicalSourceCountMeasure X).real
                  (Set.Ioc ((((physicalSourceGroup g).threshold : ℝ) - q) /
                    ((physicalSourceGroup g).order : ℝ)) q)
              then (1 : ℝ) else 0) ∂(physicalSourceCountMeasure X) = 0 := by
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (fun q hq => ?_)
            split_ifs with hqcond
            · exfalso
              apply hXm.2
              intro l
              have hq_pos : 0 < q := (ht0_pos.trans_le (ht_le 0 m' (Nat.zero_le _))).trans hq.1
              have hq0 := momcert_ioi_zero_of_count_zero X hq_pos hqcond.1 l
              exact measure_mono_null (Set.Ioi_subset_Ioi (hq.2.trans (ht_le (m' + 1) m hlt))) hq0
            · rfl
          · have htm1_pos : 0 < t (m + 1) := ht0_pos.trans_le (ht_le 0 (m + 1) (Nat.zero_le _))
            have hnull := momcert_count_Ioc_eq_zero_of_all_ioi_zero X (b := t (m' + 1)) htm1_pos (ht_le (m + 1) m' hlt) hXm.1
            rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]
        dsimp only [G]
        rw [hzero, mul_zero, zero_mul, ENNReal.ofReal_zero]
      exact le_of_eq hsum_eq
    have hae : ∀ᵐ X ∂(μpi.restrict (S m)), F X ≤ G m X := by
      filter_upwards [ae_restrict_mem (hS_meas m)] with X hXm
      exact hFG X hXm
    exact (lintegral_mono_ae hae).trans (setLIntegral_le_lintegral (S m) (G m))
  refine (hstep1.trans hstep2).trans ?_
  have hterm : ∀ m ∈ Finset.range N,
      ∫⁻ X, G m X ∂μpi ≤
      ENNReal.ofReal ((3 * (trialMesh : ℝ) / t m) *
        ∑ dq ∈ Finset.Icc ⌊t m / (trialMesh : ℝ)⌋₊ (⌊t (m + 1) / (trialMesh : ℝ)⌋₊ + 1),
          ∑ r ∈ Finset.Icc rLo rHi,
            if dq ≤ r then
              ∑ idx : Fin (d + 1) → Fin (r - dq + 1),
                if (∑ l : Fin (d + 1), (idx l).val) = r - dq then
                  ∑ k : Fin (d + 1),
                    W (fun l => if l = k then (idx l).val + dq else (idx l).val) *
                    ∑ i : Fin (d + 1),
                      ∏ l : Fin (d + 1),
                        if l = i then
                          (trialCellWeight (t (m + 1)) (idx l).val -
                            trialCellWeight ((((physicalSourceGroup g).threshold : ℝ) - t (m + 1)) /
                              ((physicalSourceGroup g).order : ℝ)) (idx l).val)
                        else trialCellWeight (t (m + 1)) (idx l).val
                else 0
            else 0) := by
    intro m hm
    rw [Finset.mem_range] at hm
    have htm0 : t 0 ≤ t m := ht_le 0 m (Nat.zero_le m)
    have htmN : t (m + 1) ≤ t N := ht_le (m + 1) N (by omega)
    exact kind1_bin_cell_weight_le (d := d) g rLo rHi
      (ht0_pos.trans_le htm0) (ht_mono m) (htmN.trans htN_cap) hmu_pos
      (hr_lo_pos.trans_le (div_le_div_of_nonneg_right (by linarith) hmu_pos.le))
      ((div_le_div_of_nonneg_right (by linarith) hmu_pos.le).trans_lt (hr_lt_q.trans_le htm0))
      W hW_nn
  refine (Finset.sum_le_sum hterm).trans (le_of_eq (ENNReal.ofReal_sum_of_nonneg ?_).symm)
  intro m hm
  rw [Finset.mem_range] at hm
  have htm_pos : 0 < t m := ht0_pos.trans_le (ht_le 0 m (Nat.zero_le m))
  have htmN : t (m + 1) ≤ t N := ht_le (m + 1) N (by omega)
  have hr_le_t : (((physicalSourceGroup g).threshold : ℝ) - t (m + 1)) /
      ((physicalSourceGroup g).order : ℝ) ≤ t (m + 1) :=
    ((div_le_div_of_nonneg_right (by linarith [ht_le 0 (m + 1) (Nat.zero_le _)]) hmu_pos.le).trans_lt
      (hr_lt_q.trans_le (ht_le 0 (m + 1) (Nat.zero_le _)))).le
  have hr_pos : 0 < (((physicalSourceGroup g).threshold : ℝ) - t (m + 1)) /
      ((physicalSourceGroup g).order : ℝ) :=
    hr_lo_pos.trans_le (div_le_div_of_nonneg_right (by linarith) hmu_pos.le)
  refine mul_nonneg (div_nonneg (mul_nonneg (by norm_num) trialMesh_pos.le) htm_pos.le) ?_
  refine Finset.sum_nonneg (fun dq _ => Finset.sum_nonneg (fun r _ => ?_))
  split_ifs
  · refine Finset.sum_nonneg (fun idx _ => ?_)
    split_ifs
    · refine Finset.sum_nonneg (fun k _ => mul_nonneg (hW_nn _)
        (Finset.sum_nonneg (fun i _ => Finset.prod_nonneg (fun l _ => ?_))))
      split_ifs
      · exact sub_nonneg.mpr (trialCellWeight_mono_c hr_pos hr_le_t (idx l).val)
      · exact trialCellWeight_nonneg (t (m + 1)) (idx l).val
    · exact le_rfl
  · exact le_rfl

/-- Bin-sum reduction of the `kind = 1` `lintegral` (`j = 5`, `g = 2`) across `N_bins` coarse bins
`[t m, t (m + 1)]` with weight `3 * trialMesh / t m` per `dq`. -/
theorem inner2_kind1_cell_lintegral_le_bins (N_bins : ℕ)
    (t : ℕ → ℝ) (ht_mono : ∀ m, t m ≤ t (m + 1))
    (ht0 : t 0 = ((physicalSourceComponentEndpoints 2 5).1 : ℝ))
    (htN : t N_bins = ((physicalSourceComponentEndpoints 2 5).2 : ℝ))
    (hk1 : physicalSourceComponentKind 2 5 = 1)
    (hq_lo : 0 < t 0) (hq_cap : t N_bins ≤ (trialLargestCap : ℝ))
    (hmu_pos : 0 < ((physicalSourceGroup 2).order : ℝ))
    (hr_lo_pos : 0 < (((physicalSourceGroup 2).threshold : ℝ) - t N_bins) /
      ((physicalSourceGroup 2).order : ℝ))
    (hr_lt_q : (((physicalSourceGroup 2).threshold : ℝ) - t 0) /
      ((physicalSourceGroup 2).order : ℝ) < t 0) :
    ∫⁻ Y : Fin 39 → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover 2 5 Y *
        outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2)
      ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure) ≤
    ENNReal.ofReal (∑ m ∈ Finset.range N_bins,
      (3 * (trialMesh : ℝ) / t m) *
        ∑ dq ∈ Finset.Icc ⌊t m / (trialMesh : ℝ)⌋₊ (⌊t (m + 1) / (trialMesh : ℝ)⌋₊ + 1),
          ∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            if dq ≤ r then
              ∑ idx : Fin 39 → Fin (r - dq + 1),
                if (∑ l : Fin 39, (idx l).val) = r - dq then
                  ∑ k : Fin 39,
                    outerShellPrefix 2 (fun l => if l = k then (idx l).val + dq else (idx l).val) ^ 2 *
                    ∑ i : Fin 39,
                      ∏ l : Fin 39,
                        if l = i then
                          (trialCellWeight (t (m + 1)) (idx l).val -
                            trialCellWeight ((((physicalSourceGroup 2).threshold : ℝ) - t (m + 1)) /
                              ((physicalSourceGroup 2).order : ℝ)) (idx l).val)
                        else trialCellWeight (t (m + 1)) (idx l).val
                else 0
            else 0) := by
  have hcover_le : ∀ Y : Fin 39 → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover 2 5 Y *
        outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2) ≤
      ENNReal.ofReal (
        (if (∑ l : Fin 39, trialCellIndex (Y l)) ∈ Finset.Icc (84931 : ℕ) 87233 then (1 : ℝ) else 0) *
        (∫ q : ℝ in Set.Ioc (t 0) (t N_bins),
          (if physicalSourceCountMeasure Y (Set.Ioi q) = 0 ∧
              (2 : ℝ) ≤ (physicalSourceCountMeasure Y).real
                (Set.Ioc ((((physicalSourceGroup 2).threshold : ℝ) - q) /
                  ((physicalSourceGroup 2).order : ℝ)) q)
            then (1 : ℝ) else 0) ∂(physicalSourceCountMeasure Y)) *
        outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2) := by
    intro Y
    apply ENNReal.ofReal_le_ofReal
    unfold physicalSourceCover
    dsimp only
    rw [hk1]
    simp only [one_ne_zero, ↓reduceIte, ← ht0, ← htN]
    set I : ℝ := ∫ q : ℝ in Set.Ioc (t 0) (t N_bins),
      (if physicalSourceCountMeasure Y (Set.Ioi q) = 0 ∧
          (2 : ℝ) ≤ (physicalSourceCountMeasure Y).real
            (Set.Ioc ((((physicalSourceGroup 2).threshold : ℝ) - q) /
              ((physicalSourceGroup 2).order : ℝ)) q)
        then (1 : ℝ) else 0) ∂(physicalSourceCountMeasure Y)
    have hint_nn : 0 ≤ I :=
      MeasureTheory.integral_nonneg (fun _ => by split_ifs; exact zero_le_one; exact le_rfl)
    by_cases hr : (∑ l : Fin 39, trialCellIndex (Y l)) ∈ Finset.Icc (84931 : ℕ) 87233
    · simp only [hr, ↓reduceIte, one_mul]
      split_ifs
      · have hmask : physicalSourceRadialMask 2 5 39 (∑ l : Fin 39, trialCellIndex (Y l)) ≤ 1 :=
          physicalSourceRadialMask_le_one 2 5 39 _
        have h1 : physicalSourceRadialMask 2 5 39 (∑ l : Fin 39, trialCellIndex (Y l)) * I ≤ 1 * I :=
          mul_le_mul_of_nonneg_right hmask hint_nn
        rw [one_mul] at h1
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      · rw [zero_mul]
        exact mul_nonneg hint_nn (sq_nonneg _)
    · simp only [hr, ↓reduceIte, zero_mul]
      split_ifs
      · rw [inner2_mask_eq_zero_outside 5 _ hr, zero_mul, zero_mul]
      · rw [zero_mul]
  exact (lintegral_mono hcover_le).trans
    (kind1_bin_grid_lintegral_le (d := 38) 2 84931 87233 N_bins t ht_mono hq_lo hq_cap
      hmu_pos hr_lo_pos hr_lt_q (fun idx => outerShellPrefix 2 idx ^ 2) (fun _ => sq_nonneg _))

theorem certify_inner2_kind1_cell_row (target K_oct K_freq Nt N_bins : ℕ)
    (t : ℕ → ℝ) (ht_mono : ∀ m, t m ≤ t (m + 1))
    (ht0 : t 0 = ((physicalSourceComponentEndpoints 2 5).1 : ℝ))
    (htN : t N_bins = ((physicalSourceComponentEndpoints 2 5).2 : ℝ))
    (hk1 : physicalSourceComponentKind 2 5 = 1)
    (hq_lo : 0 < t 0) (hq_cap : t N_bins ≤ (trialLargestCap : ℝ))
    (hmu_pos : 0 < ((physicalSourceGroup 2).order : ℝ))
    (hr_lo_pos : 0 < (((physicalSourceGroup 2).threshold : ℝ) - t N_bins) /
      ((physicalSourceGroup 2).order : ℝ))
    (hr_lt_q : (((physicalSourceGroup 2).threshold : ℝ) - t 0) /
      ((physicalSourceGroup 2).order : ℝ) < t 0)
    (hK_oct : 0 < K_oct) (hK1 : 1 ≤ K_freq) (hKH : K_freq ≤ 4 * K_oct)
    (h87233_M : 87233 < 8 * K_oct) (hNt : 1 ≤ Nt)
    (σ : ℝ) {sigRadNum sigRadDen : ℤ} (hden : 0 < sigRadDen) (hsig_nn : 0 ≤ sigRadNum)
    (hσ_eq : σ = (sigRadNum : ℝ) / (sigRadDen : ℝ))
    {prefBox : IBox2} (hpref : prefBox.mem (1 / (cNorm : ℝ)))
    (S : Fin 11 → Fin 11 → ℕ → ℝ)
    (hS_bound : (∑ m ∈ Finset.range N_bins,
      (3 * (trialMesh : ℝ) / t m) *
        ∑ dq ∈ Finset.Icc ⌊t m / (trialMesh : ℝ)⌋₊ (⌊t (m + 1) / (trialMesh : ℝ)⌋₊ + 1),
          ∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            if dq ≤ r then
              ∑ idx : Fin 39 → Fin (r - dq + 1),
                if (∑ l : Fin 39, (idx l).val) = r - dq then
                  ∑ k : Fin 39,
                    outerShellPrefix 2 (fun l => if l = k then (idx l).val + dq else (idx l).val) ^ 2 *
                    ∑ i : Fin 39,
                      ∏ l : Fin 39,
                        if l = i then
                          (trialCellWeight (t (m + 1)) (idx l).val -
                            trialCellWeight ((((physicalSourceGroup 2).threshold : ℝ) - t (m + 1)) /
                              ((physicalSourceGroup 2).order : ℝ)) (idx l).val)
                        else trialCellWeight (t (m + 1)) (idx l).val
                else 0
            else 0) ≤
      (cNorm : ℝ) ^ 40 * ∑ r ∈ Finset.Icc (84931 : ℕ) 87233, (1 / (cNorm : ℝ)) *
        ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (trialKernel012 s₁ r / (10000000000 : ℝ)) *
          (trialKernel012 s₂ r / (10000000000 : ℝ)) * S s₁ s₂ r)
    (hPSD : ∀ r ∈ Finset.Icc 84931 87233, ∀ n < 87234,
      0 ≤ ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (trialKernel012 s₁ r / (10000000000 : ℝ)) *
        (trialKernel012 s₂ r / (10000000000 : ℝ)) * S s₁ s₂ n)
    {freqG : List (ℕ × List (List CBox2))}
    (hfreq_ms : freqG.map Prod.fst = List.range K_freq)
    (hG : ∀ entry ∈ freqG, ∀ s₁ s₂ : Fin 11,
      (cmatGet2 entry.2 s₁ s₂).mem
        (genPoly 87234 (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ entry.1)))
    {blkHi : List ℤ} (hblkHi_len : blkHi.length = 13)
    (hblks : ∀ i (hi : i < 13),
      (evalInner2RadBlockQuad2 (inner2RBlks.getD i inner2RadBlkDef) K_oct Nt
        sigRadNum sigRadDen freqG).hi ≤ blkHi[i]'(by omega))
    {hiScaled : ℤ}
    (hhi : 2 * ∑ m ∈ Finset.Ico K_freq (4 * K_oct),
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            (((1 / (cNorm : ℝ)) *
              Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) *
          genPoly 87234 (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m)‖ +
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            (((1 / (cNorm : ℝ)) *
              Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ (4 * K_oct)) *
          genPoly 87234 (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ (4 * K_oct))‖ ≤
        (hiScaled : ℝ) / (iScale2 : ℝ))
    (hfinal :
      let loBox := prefBox.mulFast ⟨0, max 0 blkHi.sum⟩
      (loBox.hi + hiScaled) * 40 * (10 : ℤ) ^ 22 ≤
        (target : ℤ) * 23685317815 * (8 * (K_oct : ℤ))) :
    ∫⁻ Y : Fin 39 → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover 2 5 Y *
        outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2)
      ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure) ≤
    ENNReal.ofReal (sourceTargetBound target) := by
  have hlint_sum := inner2_kind1_cell_lintegral_le_bins N_bins t ht_mono ht0 htN hk1 hq_lo hq_cap hmu_pos hr_lo_pos hr_lt_q
  refine hlint_sum.trans (ENNReal.ofReal_le_ofReal (hS_bound.trans ?_))
  have hdft := inner2_quad_dft_of_blocks (K_oct := K_oct) (K_freq := K_freq) (Nt := Nt)
    (D := 87234) (target := target) hK_oct hK1 hKH h87233_M (by omega) hNt
    σ (fun _ => 1 / (cNorm : ℝ)) (fun _ _ => div_nonneg zero_le_one cNorm_pos.le)
    hden hsig_nn (div_nonneg zero_le_one cNorm_pos.le) hpref
    (fun r _ => by rw [hσ_eq]) S hPSD hfreq_ms hG hblkHi_len hblks hhi hfinal
  have hmul := mul_le_mul_of_nonneg_left hdft (pow_nonneg cNorm_pos.le 40)
  have htgt_eq : (cNorm : ℝ) ^ 40 * (((target : ℝ) * 23685317815) / (40 * (10 : ℝ) ^ 42)) =
      sourceTargetBound target := by
    unfold sourceTargetBound; ring
  rwa [htgt_eq] at hmul

end Kind1CellRowCertifier

end PrimeGap186
