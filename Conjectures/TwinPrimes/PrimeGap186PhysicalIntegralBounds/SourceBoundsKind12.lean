import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsVolterraODE

open scoped BigOperators ENNReal NNReal
open Real MeasureTheory Set

namespace PrimeGap186

section Kind1CellPartition

private lemma kind12_finset_sum_measure_apply {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (μ : ι → Measure ℝ) (A : Set ℝ) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_apply, ih]

private lemma kind12_measurableSet_coord_cap_zero (c : ℝ) :
    MeasurableSet {x : FiniteMeasure ℝ | (x : Measure ℝ) (Set.Ioi c) = 0} :=
  (measurableSet_singleton 0).preimage
    ((Measure.measurable_coe measurableSet_Ioi).comp measurable_subtype_coe)

private lemma kind12_measurableSet_all_cap_zero {d : ℕ} (c : ℝ) :
    MeasurableSet {X : Fin d → FiniteMeasure ℝ | ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi c) = 0} := by
  have heq : {X : Fin d → FiniteMeasure ℝ | ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi c) = 0} =
      ⋂ l : Fin d, {X : Fin d → FiniteMeasure ℝ | (X l : Measure ℝ) (Set.Ioi c) = 0} := by
    ext X; simp
  rw [heq]
  exact MeasurableSet.iInter (fun l =>
    (kind12_measurableSet_coord_cap_zero c).preimage (measurable_pi_apply l))

private lemma kind12_ioi_zero_of_count_zero {d : ℕ} (X : Fin d → FiniteMeasure ℝ) {q : ℝ}
    (hq : 0 < q) (hN : physicalSourceCountMeasure X (Set.Ioi q) = 0) :
    ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi q) = 0 := by
  intro l
  rw [physicalSourceCountMeasure_eq_sum] at hN
  have hle : unweightedCount (X l) (Set.Ioi q) ≤
      (∑ i : Fin d, unweightedCount (X i)) (Set.Ioi q) := by
    rw [kind12_finset_sum_measure_apply]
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

private lemma kind12_count_Ioc_eq_zero_of_all_ioi_zero {d : ℕ} (X : Fin d → FiniteMeasure ℝ)
    {c a b : ℝ} (hc : 0 < c) (hca : c ≤ a)
    (hzero : ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi c) = 0) :
    physicalSourceCountMeasure X (Set.Ioc a b) = 0 := by
  rw [physicalSourceCountMeasure_eq_sum, kind12_finset_sum_measure_apply]
  refine Finset.sum_eq_zero (fun l _ => ?_)
  have hsub : Set.Ioc a b ⊆ Set.Ioi c := fun x hx => lt_of_le_of_lt hca hx.1
  have hsub0 : Set.Ioc a b ∩ Set.Ioi (0 : ℝ) = Set.Ioc a b :=
    Set.inter_eq_left.mpr (fun x hx => hc.trans (hsub hx))
  unfold unweightedCount
  rw [withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, hsub0]
  have hnull : (X l : Measure ℝ) (Set.Ioc a b) = 0 := measure_mono_null hsub (hzero l)
  rw [Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure]

/-- Partition a set integral over `Ioc (t 0) (t N)` into the sum of integrals over adjacent
subintervals `Ioc (t m) (t (m + 1))` for any monotone grid `t : ℕ → ℝ`. -/
lemma setIntegral_Ioc_partition {μ : Measure ℝ} {f : ℝ → ℝ}
    (t : ℕ → ℝ) (ht : ∀ m, t m ≤ t (m + 1)) :
    ∀ (N : ℕ),
      (∀ m < N, IntegrableOn f (Set.Ioc (t m) (t (m + 1))) μ) →
      ∫ q in Set.Ioc (t 0) (t N), f q ∂μ =
        ∑ m ∈ Finset.range N, ∫ q in Set.Ioc (t m) (t (m + 1)), f q ∂μ
  | 0, _ => by
      simp
  | N + 1, hint => by
      have h0_le : ∀ n : ℕ, t 0 ≤ t n := by
        intro n
        induction n with
        | zero => exact le_rfl
        | succ k ih => exact ih.trans (ht k)
      have h0N : t 0 ≤ t N := h0_le N
      have hdisj : Disjoint (Set.Ioc (t 0) (t N)) (Set.Ioc (t N) (t (N + 1))) :=
        Set.Ioc_disjoint_Ioc_of_le le_rfl
      have hunion : Set.Ioc (t 0) (t (N + 1)) =
          Set.Ioc (t 0) (t N) ∪ Set.Ioc (t N) (t (N + 1)) :=
        (Set.Ioc_union_Ioc_eq_Ioc h0N (ht N)).symm
      have hint_left_aux : ∀ n : ℕ, (∀ m < n, IntegrableOn f (Set.Ioc (t m) (t (m + 1))) μ) →
          IntegrableOn f (Set.Ioc (t 0) (t n)) μ := by
        intro n
        induction n with
        | zero => intro _; simp
        | succ k ih =>
            intro h
            rw [← Set.Ioc_union_Ioc_eq_Ioc (h0_le k) (ht k)]
            exact (ih (fun m hm => h m (by omega))).union (h k (by omega))
      have hint_left : IntegrableOn f (Set.Ioc (t 0) (t N)) μ :=
        hint_left_aux N (fun m hm => hint m (by omega))
      rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hint_left (hint N (by omega)),
        setIntegral_Ioc_partition t ht N (fun m hm => hint m (by omega)), Finset.sum_range_succ]

/-- Cell-partitioned `kind = 1` upper bound: splits `Ioc q_lo q_hi` along any monotone grid
`t 0 = q_lo ≤ t 1 ≤ ... ≤ t N = q_hi` and sums `kind1_subinterval_lintegral_le_radial_sum`
over each cell `Ioc (t m) (t (m + 1))`, eliminating the `log(q_hi / q_lo)` × `dq_count` overcount. -/
theorem kind1_grid_lintegral_le_radial_sum {d : ℕ} (g : Fin 6) (rLo rHi N : ℕ)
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
      Real.log (t (m + 1) / t m) *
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
  -- Rewrite the `Ioc (t 0) (t N)` integral as a finite sum over `m ∈ Finset.range N`
  have hpoint : ∀ X : Fin (d + 1) → FiniteMeasure ℝ,
      ENNReal.ofReal (
        (if (∑ l : Fin (d + 1), trialCellIndex (X l)) ∈ Finset.Icc rLo rHi then (1 : ℝ) else 0) *
        (∫ q : ℝ in Set.Ioc (t 0) (t N),
          (if physicalSourceCountMeasure X (Set.Ioi q) = 0 ∧
              (2 : ℝ) ≤ (physicalSourceCountMeasure X).real
                (Set.Ioc ((((physicalSourceGroup g).threshold : ℝ) - q) /
                  ((physicalSourceGroup g).order : ℝ)) q)
            then (1 : ℝ) else 0) ∂(physicalSourceCountMeasure X)) *
        W (fun l => trialCellIndex (X l))) ≤
      ∑ m ∈ Finset.range N,
        ENNReal.ofReal (
          (if (∑ l : Fin (d + 1), trialCellIndex (X l)) ∈ Finset.Icc rLo rHi then (1 : ℝ) else 0) *
          (∫ q : ℝ in Set.Ioc (t m) (t (m + 1)),
            (if physicalSourceCountMeasure X (Set.Ioi q) = 0 ∧
                (2 : ℝ) ≤ (physicalSourceCountMeasure X).real
                  (Set.Ioc ((((physicalSourceGroup g).threshold : ℝ) - q) /
                    ((physicalSourceGroup g).order : ℝ)) q)
              then (1 : ℝ) else 0) ∂(physicalSourceCountMeasure X)) *
          W (fun l => trialCellIndex (X l))) := by
    intro X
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
    · -- If any piece is not integrable, the whole `Ioc (t 0) (t N)` is not integrable so its Bochner integral is `0`
      have hnot_all : ¬ IntegrableOn (fun q : ℝ =>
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
  let S : ℕ → Set (Fin (d + 1) → FiniteMeasure ℝ) := fun m =>
    {X | ∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi (t (m + 1))) = 0} ∩
    {X | ∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi (t m)) = 0}ᶜ
  have hS_meas : ∀ m, MeasurableSet (S m) := fun m =>
    (kind12_measurableSet_all_cap_zero (t (m + 1))).inter
      (kind12_measurableSet_all_cap_zero (t m)).compl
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
        · have hnull := kind12_count_Ioc_eq_zero_of_all_ioi_zero X (b := t N) ht0_pos le_rfl h0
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
            have hq0 := kind12_ioi_zero_of_count_zero X (ht0_pos.trans hq.1) hqcond.1 l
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
              have hq0 := kind12_ioi_zero_of_count_zero X hq_pos hqcond.1 l
              exact measure_mono_null (Set.Ioi_subset_Ioi (hq.2.trans (ht_le (m' + 1) m hlt))) hq0
            · rfl
          · have htm1_pos : 0 < t (m + 1) := ht0_pos.trans_le (ht_le 0 (m + 1) (Nat.zero_le _))
            have hnull := kind12_count_Ioc_eq_zero_of_all_ioi_zero X (b := t (m' + 1)) htm1_pos (ht_le (m + 1) m' hlt) hXm.1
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
      (∫⁻ X : Fin (d + 1) → FiniteMeasure ℝ,
        ENNReal.ofReal (
          (if (∑ l : Fin (d + 1), trialCellIndex (X l)) ∈ Finset.Icc rLo rHi then (1 : ℝ) else 0) *
          (∫ q : ℝ in Set.Ioc (t m) (t (m + 1)),
            (if physicalSourceCountMeasure X (Set.Ioi q) = 0 ∧
                (2 : ℝ) ≤ (physicalSourceCountMeasure X).real
                  (Set.Ioc ((((physicalSourceGroup g).threshold : ℝ) - q) /
                    ((physicalSourceGroup g).order : ℝ)) q)
              then (1 : ℝ) else 0) ∂(physicalSourceCountMeasure X)) *
          W (fun l => trialCellIndex (X l)))
        ∂Measure.pi (fun _ : Fin (d + 1) => trialPhysicalMeasure)) ≤
      ENNReal.ofReal (Real.log (t (m + 1) / t m) *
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
    have hmN : m < N := Finset.mem_range.mp hm
    have htm_pos : 0 < t m := lt_of_lt_of_le ht0_pos (ht_le 0 m (Nat.zero_le m))
    have htm1_cap : t (m + 1) ≤ (trialLargestCap : ℝ) := (ht_le (m + 1) N (by omega)).trans htN_cap
    have hrl_pos : 0 < (((physicalSourceGroup g).threshold : ℝ) - t (m + 1)) /
        ((physicalSourceGroup g).order : ℝ) :=
      lt_of_lt_of_le hr_lo_pos (div_le_div_of_nonneg_right (by linarith [ht_le (m + 1) N (by omega)]) hmu_pos.le)
    have hrl_lt : (((physicalSourceGroup g).threshold : ℝ) - t m) /
        ((physicalSourceGroup g).order : ℝ) < t m := by
      have h1 : (((physicalSourceGroup g).threshold : ℝ) - t m) / ((physicalSourceGroup g).order : ℝ) ≤
          (((physicalSourceGroup g).threshold : ℝ) - t 0) / ((physicalSourceGroup g).order : ℝ) :=
        div_le_div_of_nonneg_right (by linarith [ht_le 0 m (Nat.zero_le m)]) hmu_pos.le
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hr_lt_q (ht_le 0 m (Nat.zero_le m)))
    exact kind1_subinterval_lintegral_le_radial_sum g rLo rHi (t m) (t (m + 1))
      htm_pos (ht_mono m) htm1_cap hmu_pos hrl_pos hrl_lt W hW_nn
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg]
  intro m hm
  have hmN : m < N := Finset.mem_range.mp hm
  have htm_pos : 0 < t m := lt_of_lt_of_le ht0_pos (ht_le 0 m (Nat.zero_le m))
  have hlog_nn : 0 ≤ Real.log (t (m + 1) / t m) :=
    Real.log_nonneg ((one_le_div htm_pos).mpr (ht_mono m))
  refine mul_nonneg hlog_nn (Finset.sum_nonneg (fun dq _ => Finset.sum_nonneg (fun r _ => ?_)))
  split_ifs
  · refine Finset.sum_nonneg (fun idx _ => ?_)
    split_ifs
    · refine Finset.sum_nonneg (fun k _ => mul_nonneg (hW_nn _) (Finset.sum_nonneg (fun i _ => ?_)))
      refine Finset.prod_nonneg (fun l _ => ?_)
      split_ifs
      · have hle_r : (((physicalSourceGroup g).threshold : ℝ) - t (m + 1)) /
            ((physicalSourceGroup g).order : ℝ) ≤ t (m + 1) := by
          have h1 : (((physicalSourceGroup g).threshold : ℝ) - t (m + 1)) / ((physicalSourceGroup g).order : ℝ) ≤
              (((physicalSourceGroup g).threshold : ℝ) - t 0) / ((physicalSourceGroup g).order : ℝ) :=
            div_le_div_of_nonneg_right (by linarith [ht_le 0 (m + 1) (Nat.zero_le _)]) hmu_pos.le
          exact h1.trans (hr_lt_q.le.trans (ht_le 0 (m + 1) (Nat.zero_le _)))
        have hpos_r : 0 < (((physicalSourceGroup g).threshold : ℝ) - t (m + 1)) /
            ((physicalSourceGroup g).order : ℝ) :=
          lt_of_lt_of_le hr_lo_pos (div_le_div_of_nonneg_right (by linarith [ht_le (m + 1) N (by omega)]) hmu_pos.le)
        have hmono := trialCellWeight_mono_c hpos_r hle_r (idx l).val
        linarith
      · exact trialCellWeight_nonneg _ _
    · exact le_rfl
  · exact le_rfl

end Kind1CellPartition

section Kind2ConstantCapBridge

/-- Constant-cap reduction for row `j = 6` (`kind = 2`) of `innerBaseOrderTwoBounds` (`g = 2`):
uses `kind2Weight_mono_c` to replace `physicalSourceAlignedCapIndex 2 r` by constant `44781 * h`
across the entire radial window `r ∈ [84931, 87233]`. -/
theorem inner2_kind2_lintegral_le_const_cap
    (hk2 : physicalSourceComponentKind 2 6 = 2)
    (ha : 0 < ((physicalSourceGroup 2).split : ℝ))
    (ha_cap : ((physicalSourceGroup 2).split : ℝ) ≤ (trialLargestCap : ℝ))
    (hac : ((physicalSourceGroup 2).split : ℝ) ≤ (35265 : ℝ) * (trialMesh : ℝ)) :
    ∫⁻ Y : Fin 39 → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover 2 6 Y *
        outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2)
      ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure) ≤
    ENNReal.ofReal (∑ r ∈ Finset.Icc 84931 87233,
      ∑ idx : Fin 39 → Fin (r + 1),
        if (∑ l : Fin 39, (idx l).val) = r then
          outerShellPrefix 2 (fun l => (idx l).val) ^ 2 *
            ∑ v ∈ (Finset.univ : Finset (Fin 39 → Fin 4)).filter (fun v => ∑ l : Fin 39, (v l).val = 3),
              ∏ l : Fin 39,
                kind2Weight (v l).val ((physicalSourceGroup 2).split : ℝ)
                  ((44781 : ℝ) * (trialMesh : ℝ)) (idx l).val
        else 0) := by
  have hstep := inner2_kind2_lintegral_le_radial_sum hk2 ha ha_cap hac
  refine hstep.trans (ENNReal.ofReal_le_ofReal ?_)
  refine Finset.sum_le_sum (fun r hr => Finset.sum_le_sum (fun idx _ => ?_))
  split_ifs
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun v _ => ?_)) (sq_nonneg _)
    have hcap_le : (physicalSourceAlignedCapIndex 2 r : ℝ) * (trialMesh : ℝ) ≤
        (44781 : ℝ) * (trialMesh : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (inner2_cap_bounds hr).2) trialMesh_pos.le
    have hprod_le : ∀ s : Finset (Fin 39),
        ∏ l ∈ s, kind2Weight (v l).val ((physicalSourceGroup 2).split : ℝ)
          ((physicalSourceAlignedCapIndex 2 r : ℝ) * (trialMesh : ℝ)) (idx l).val ≤
        ∏ l ∈ s, kind2Weight (v l).val ((physicalSourceGroup 2).split : ℝ)
          ((44781 : ℝ) * (trialMesh : ℝ)) (idx l).val := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha_s ih =>
          rw [Finset.prod_insert ha_s, Finset.prod_insert ha_s]
          exact mul_le_mul (kind2Weight_mono_c ha hcap_le (idx a).val) ih
            (Finset.prod_nonneg (fun l _ => kind2Weight_nonneg _ _ _ _))
            (kind2Weight_nonneg _ _ _ _)
    exact hprod_le Finset.univ
  · exact le_rfl

end Kind2ConstantCapBridge

end PrimeGap186
