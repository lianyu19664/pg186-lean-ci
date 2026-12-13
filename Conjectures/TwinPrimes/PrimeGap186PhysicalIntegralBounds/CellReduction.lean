import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.MeckePalm
import Conjectures.EmberEdisonNumberTheory.PrimeGap186PhysicalIntegralInterface.PhysicalBounds

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace PrimeGap186

section CellWeights

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hsum : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact h1.add h2

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrable_sum_finset s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hsum : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum, integral_add h1 h2, Finset.sum_insert ha, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]


lemma trialMesh_pos : (0 : ℝ) < (trialMesh : ℝ) := by
  unfold trialMesh
  norm_num

lemma trialLargestCap_pos : (0 : ℝ) < (trialLargestCap : ℝ) := by
  unfold trialLargestCap trialMesh
  norm_num

instance : IsFiniteMeasure trialPhysicalMeasure := by
  refine ⟨?_⟩
  unfold trialPhysicalMeasure
  rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.ofReal_lt_top

/-- Dickman cell weight for cap `c` on cell `j`: integral of `dickmanRho (t / c)` over
`[j * h, (j + 1) * h)`. -/
noncomputable def trialCellWeight (c : ℝ) (j : ℕ) : ℝ :=
  ∫ t in Set.Ico ((j : ℝ) * (trialMesh : ℝ)) (((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ)),
    dickmanRho (t / c)

lemma trialCellWeight_nonneg (c : ℝ) (j : ℕ) : 0 ≤ trialCellWeight c j := by
  unfold trialCellWeight
  exact setIntegral_nonneg measurableSet_Ico (fun t _ => dickmanRho_nonneg _)

lemma trialCellIndex_eq_iff (X : FiniteMeasure ℝ) (j : ℕ) :
    trialCellIndex X = j ↔
      (X.mass : ℝ) ∈ Set.Ico ((j : ℝ) * (trialMesh : ℝ)) (((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ)) := by
  have hh : (0 : ℝ) < (trialMesh : ℝ) := trialMesh_pos
  have hnn : 0 ≤ (X.mass : ℝ) / (trialMesh : ℝ) := div_nonneg X.mass.coe_nonneg hh.le
  unfold trialCellIndex
  rw [Nat.floor_eq_iff hnn, Set.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(le_div_iff₀ hh).mp h1, ?_⟩
    push_cast
    exact (div_lt_iff₀ hh).mp h2
  · rintro ⟨h1, h2⟩
    refine ⟨(le_div_iff₀ hh).mpr h1, ?_⟩
    rw [div_lt_iff₀ hh]
    push_cast at h2
    exact h2

lemma measurable_trialCellIndex : Measurable trialCellIndex := by
  refine measurable_to_countable' (fun j => ?_)
  have heq : trialCellIndex ⁻¹' {j} =
      (fun X : FiniteMeasure ℝ => (X.mass : ℝ)) ⁻¹'
        Set.Ico ((j : ℝ) * (trialMesh : ℝ)) (((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ)) := by
    ext X
    simp only [Set.mem_preimage, Set.mem_singleton_iff, trialCellIndex_eq_iff]
  rw [heq]
  exact measurableSet_Ico.preimage measurable_finiteMeasure_mass_real

lemma integrableOn_dickmanRho_cell (c : ℝ) (j : ℕ) :
    IntegrableOn (fun t : ℝ => dickmanRho (t / c))
      (Set.Ico ((j : ℝ) * (trialMesh : ℝ)) (((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ))) volume := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ => dickmanRho (t / c))
      (volume.restrict (Set.Ico ((j : ℝ) * (trialMesh : ℝ)) (((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ)))) :=
    (dickmanRho_measurable.comp (measurable_id.div_const c)).aestronglyMeasurable
  have hbound : ∀ t : ℝ, ‖dickmanRho (t / c)‖ ≤ (1 : ℝ) := fun t => by
    rw [Real.norm_of_nonneg (dickmanRho_nonneg _)]
    exact dickmanRho_le_one _
  have : IsFiniteMeasure (volume.restrict
      (Set.Ico ((j : ℝ) * (trialMesh : ℝ)) (((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ico_lt_top⟩
  exact Integrable.of_bound hmeas 1 (Filter.Eventually.of_forall hbound)

theorem trialPhysicalMeasure_cell {c : ℝ} (hc : 0 < c) (hc_le : c ≤ (trialLargestCap : ℝ))
    (j : ℕ) :
    trialPhysicalMeasure {X : FiniteMeasure ℝ |
        (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = j} =
      ENNReal.ofReal (trialCellWeight c j) := by
  have hset : {X : FiniteMeasure ℝ |
      (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = j} =
      ((fun X : FiniteMeasure ℝ => (X.mass : ℝ)) ⁻¹'
        Set.Ico ((j : ℝ) * (trialMesh : ℝ)) (((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ))) ∩
        {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, trialCellIndex_eq_iff,
      and_comm]
  rw [hset, ← Measure.restrict_apply' (measurableSet_Ioi_eq_zero c)]
  rw [← Measure.map_apply measurable_finiteMeasure_mass_real measurableSet_Ico]
  rw [map_mass_trialPhysicalMeasure_restrict_Ioi_eq_zero hc hc_le]
  rw [withDensity_apply _ measurableSet_Ico]
  exact (ofReal_integral_eq_lintegral_ofReal (integrableOn_dickmanRho_cell c j)
    (Filter.Eventually.of_forall (fun t => dickmanRho_nonneg _))).symm

private lemma cell_single_eq_sum (c : ℝ) {M : ℕ} (f : ℕ → ℝ)
    (hf : ∀ j : ℕ, M ≤ j → f j = 0) (X : FiniteMeasure ℝ) :
    (if (X : Measure ℝ) (Set.Ioi c) = 0 then f (trialCellIndex X) else 0) =
    ∑ j ∈ Finset.range M,
      {Z : FiniteMeasure ℝ | (Z : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex Z = j}.indicator
        (fun _ => f j) X := by
  by_cases hcap : (X : Measure ℝ) (Set.Ioi c) = 0
  · simp only [hcap, ↓reduceIte]
    by_cases hlt : trialCellIndex X < M
    · rw [Finset.sum_eq_single (trialCellIndex X)]
      · have hmem : X ∈ {Z : FiniteMeasure ℝ |
            (Z : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex Z = trialCellIndex X} := ⟨hcap, rfl⟩
        rw [Set.indicator_of_mem hmem]
      · intro j _ hne
        have hnot : X ∉ {Z : FiniteMeasure ℝ |
            (Z : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex Z = j} := fun h => hne h.2.symm
        rw [Set.indicator_of_notMem hnot]
      · intro hmem
        exact (hmem (Finset.mem_range.mpr hlt)).elim
    · rw [hf (trialCellIndex X) (not_lt.mp hlt)]
      symm
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hjlt : j < M := Finset.mem_range.mp hj
      have hnot : X ∉ {Z : FiniteMeasure ℝ |
          (Z : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex Z = j} := fun h => hlt (h.2 ▸ hjlt)
      rw [Set.indicator_of_notMem hnot]
  · simp only [hcap, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hnot : X ∉ {Z : FiniteMeasure ℝ |
        (Z : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex Z = j} := fun h => hcap h.1
    rw [Set.indicator_of_notMem hnot]

lemma integrable_trialPhysicalMeasure_cell_single {c : ℝ} (hc : 0 < c)
    (hc_le : c ≤ (trialLargestCap : ℝ)) {M : ℕ} (f : ℕ → ℝ)
    (hf : ∀ j : ℕ, M ≤ j → f j = 0) :
    Integrable (fun X : FiniteMeasure ℝ =>
      if (X : Measure ℝ) (Set.Ioi c) = 0 then f (trialCellIndex X) else 0)
      trialPhysicalMeasure := by
  have hpoint : (fun X : FiniteMeasure ℝ =>
      if (X : Measure ℝ) (Set.Ioi c) = 0 then f (trialCellIndex X) else 0) =
      fun X => ∑ j ∈ Finset.range M,
        {Z : FiniteMeasure ℝ | (Z : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex Z = j}.indicator
          (fun _ => f j) X := funext (cell_single_eq_sum c f hf)
  rw [hpoint]
  refine integrable_sum_finset _ (fun j _ => ?_)
  have hmeas_j : MeasurableSet
      {Z : FiniteMeasure ℝ | (Z : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex Z = j} :=
    (measurableSet_Ioi_eq_zero c).inter ((measurableSet_singleton j).preimage measurable_trialCellIndex)
  rw [integrable_indicator_iff hmeas_j]
  refine integrableOn_const ?_
  rw [trialPhysicalMeasure_cell hc hc_le j]
  exact ENNReal.ofReal_ne_top

lemma integral_trialPhysicalMeasure_cell_single {c : ℝ} (hc : 0 < c)
    (hc_le : c ≤ (trialLargestCap : ℝ)) {M : ℕ} (f : ℕ → ℝ)
    (hf : ∀ j : ℕ, M ≤ j → f j = 0) :
    (∫ X : FiniteMeasure ℝ,
      (if (X : Measure ℝ) (Set.Ioi c) = 0 then f (trialCellIndex X) else 0)
      ∂trialPhysicalMeasure) =
    ∑ j ∈ Finset.range M, trialCellWeight c j * f j := by
  simp_rw [cell_single_eq_sum c f hf]
  have hmeas_j : ∀ j : ℕ, MeasurableSet
      {Z : FiniteMeasure ℝ | (Z : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex Z = j} := fun j =>
    (measurableSet_Ioi_eq_zero c).inter ((measurableSet_singleton j).preimage measurable_trialCellIndex)
  have hint_j : ∀ j ∈ Finset.range M,
      Integrable ({Z : FiniteMeasure ℝ |
        (Z : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex Z = j}.indicator (fun _ => f j))
        trialPhysicalMeasure := fun j _ => by
    rw [integrable_indicator_iff (hmeas_j j)]
    refine integrableOn_const ?_
    rw [trialPhysicalMeasure_cell hc hc_le j]
    exact ENNReal.ofReal_ne_top
  rw [integral_sum_finset _ hint_j]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_indicator_const (f j) (hmeas_j j), smul_eq_mul,
    Measure.real, trialPhysicalMeasure_cell hc hc_le j,
    ENNReal.toReal_ofReal (trialCellWeight_nonneg c j)]

private lemma cell_pi_eq_sum {d : ℕ} (c : ℝ) {M : ℕ} (F : (Fin d → ℕ) → ℝ)
    (hF : ∀ j : Fin d → ℕ, (∃ i : Fin d, M ≤ j i) → F j = 0)
    (X : Fin d → FiniteMeasure ℝ) :
    (if ∀ i : Fin d, (X i : Measure ℝ) (Set.Ioi c) = 0
      then F (fun i => trialCellIndex (X i)) else 0) =
    ∑ j : Fin d → Fin M,
      (Set.univ.pi (fun i : Fin d =>
        {Z : FiniteMeasure ℝ | (Z : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex Z = (j i).val})).indicator
        (fun _ => F (fun i => (j i).val)) X := by
  by_cases hcap : ∀ i : Fin d, (X i : Measure ℝ) (Set.Ioi c) = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcap)]
    by_cases hlt : ∀ i : Fin d, trialCellIndex (X i) < M
    · let j₀ : Fin d → Fin M := fun i => ⟨trialCellIndex (X i), hlt i⟩
      rw [Finset.sum_eq_single j₀]
      · have hmem : X ∈ Set.univ.pi (fun i : Fin d =>
            {Z : FiniteMeasure ℝ |
              (Z : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex Z = (j₀ i).val}) :=
          fun i _ => ⟨hcap i, rfl⟩
        rw [Set.indicator_of_mem hmem]
      · intro j _ hne
        have hnot : X ∉ Set.univ.pi (fun i : Fin d =>
            {Z : FiniteMeasure ℝ |
              (Z : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex Z = (j i).val}) := by
          intro hmem
          apply hne
          ext i
          exact (hmem i trivial).2.symm
        rw [Set.indicator_of_notMem hnot]
      · intro hmem
        exact (hmem (Finset.mem_univ j₀)).elim
    · push Not at hlt
      rw [hF (fun i => trialCellIndex (X i)) hlt]
      symm
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have hnot : X ∉ Set.univ.pi (fun i : Fin d =>
          {Z : FiniteMeasure ℝ |
            (Z : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex Z = (j i).val}) := by
        intro hmem
        obtain ⟨i, hi⟩ := hlt
        have heq := (hmem i trivial).2
        omega
      rw [Set.indicator_of_notMem hnot]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcap)]
    symm
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hnot : X ∉ Set.univ.pi (fun i : Fin d =>
        {Z : FiniteMeasure ℝ |
          (Z : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex Z = (j i).val}) :=
      fun hmem => hcap (fun i => (hmem i trivial).1)
    rw [Set.indicator_of_notMem hnot]

lemma integrable_pi_trialPhysicalMeasure_cell {d : ℕ} {c : ℝ} (hc : 0 < c)
    (hc_le : c ≤ (trialLargestCap : ℝ)) {M : ℕ} (F : (Fin d → ℕ) → ℝ)
    (hF : ∀ j : Fin d → ℕ, (∃ i : Fin d, M ≤ j i) → F j = 0) :
    Integrable (fun X : Fin d → FiniteMeasure ℝ =>
      if ∀ i : Fin d, (X i : Measure ℝ) (Set.Ioi c) = 0
        then F (fun i => trialCellIndex (X i)) else 0)
      (Measure.pi (fun _ : Fin d => trialPhysicalMeasure)) := by
  have hpoint : (fun X : Fin d → FiniteMeasure ℝ =>
      if ∀ i : Fin d, (X i : Measure ℝ) (Set.Ioi c) = 0
        then F (fun i => trialCellIndex (X i)) else 0) =
      fun X => ∑ j : Fin d → Fin M,
        (Set.univ.pi (fun i : Fin d =>
          {Z : FiniteMeasure ℝ | (Z : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex Z = (j i).val})).indicator
          (fun _ => F (fun i => (j i).val)) X := funext (cell_pi_eq_sum c F hF)
  rw [hpoint]
  refine integrable_sum_finset _ (fun j _ => ?_)
  have hmeas_j : MeasurableSet (Set.univ.pi (fun i : Fin d =>
      {Z : FiniteMeasure ℝ | (Z : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex Z = (j i).val})) :=
    MeasurableSet.univ_pi (fun i =>
      (measurableSet_Ioi_eq_zero c).inter
        ((measurableSet_singleton (j i).val).preimage measurable_trialCellIndex))
  rw [integrable_indicator_iff hmeas_j]
  refine integrableOn_const ?_
  rw [Measure.pi_pi]
  simp_rw [trialPhysicalMeasure_cell hc hc_le]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => trialCellWeight_nonneg c (j i).val)]
  exact ENNReal.ofReal_ne_top

/-- Multi-coordinate reduction of `Measure.pi (fun _ : Fin d => trialPhysicalMeasure)` for any
function of cell indices supported on `∀ i, j i < M`. -/
theorem integral_pi_trialPhysicalMeasure_cell {d : ℕ} {c : ℝ} (hc : 0 < c)
    (hc_le : c ≤ (trialLargestCap : ℝ)) {M : ℕ} (F : (Fin d → ℕ) → ℝ)
    (hF : ∀ j : Fin d → ℕ, (∃ i : Fin d, M ≤ j i) → F j = 0) :
    (∫ X : Fin d → FiniteMeasure ℝ,
      (if ∀ i : Fin d, (X i : Measure ℝ) (Set.Ioi c) = 0
        then F (fun i => trialCellIndex (X i)) else 0)
      ∂Measure.pi (fun _ : Fin d => trialPhysicalMeasure)) =
    ∑ j : Fin d → Fin M,
      (∏ i : Fin d, trialCellWeight c (j i).val) * F (fun i => (j i).val) := by
  simp_rw [cell_pi_eq_sum c F hF]
  have hmeas_j : ∀ j : Fin d → Fin M,
      MeasurableSet (Set.univ.pi (fun i : Fin d =>
        {Z : FiniteMeasure ℝ | (Z : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex Z = (j i).val})) :=
    fun j => MeasurableSet.univ_pi (fun i =>
      (measurableSet_Ioi_eq_zero c).inter
        ((measurableSet_singleton (j i).val).preimage measurable_trialCellIndex))
  have hvol_j : ∀ j : Fin d → Fin M,
      (Measure.pi (fun _ : Fin d => trialPhysicalMeasure))
        (Set.univ.pi (fun i : Fin d =>
          {Z : FiniteMeasure ℝ | (Z : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex Z = (j i).val})) =
      ENNReal.ofReal (∏ i : Fin d, trialCellWeight c (j i).val) := fun j => by
    rw [Measure.pi_pi]
    simp_rw [trialPhysicalMeasure_cell hc hc_le]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => trialCellWeight_nonneg c (j i).val)]
  have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin d → Fin M)),
      Integrable ((Set.univ.pi (fun i : Fin d =>
        {Z : FiniteMeasure ℝ | (Z : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex Z = (j i).val})).indicator
        (fun _ => F (fun i => (j i).val)))
        (Measure.pi (fun _ : Fin d => trialPhysicalMeasure)) := fun j _ => by
    rw [integrable_indicator_iff (hmeas_j j)]
    refine integrableOn_const ?_
    rw [hvol_j j]
    exact ENNReal.ofReal_ne_top
  rw [integral_sum_finset _ hint_j]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_indicator_const _ (hmeas_j j), smul_eq_mul, Measure.real, hvol_j j,
    ENNReal.toReal_ofReal (Finset.prod_nonneg (fun i _ => trialCellWeight_nonneg c (j i).val))]

end CellWeights

section DiscreteConvolution

/-- 1D discrete convolution of two sequences on `ℕ`. -/
def discreteConv (f g : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (r + 1), f k * g (r - k)

/-- `n`-fold discrete convolution of `f : ℕ → ℝ`. -/
def discreteConvPow (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun r => if r = 0 then 1 else 0
  | n + 1 => discreteConv f (discreteConvPow f n)

/-- Iterated discrete convolution of a `Fin d`-indexed family of sequences. -/
def multiConv : ∀ {d : ℕ}, (Fin d → ℕ → ℝ) → ℕ → ℝ
  | 0, _, r => if r = 0 then 1 else 0
  | _ + 1, a, r => discreteConv (a 0) (multiConv (fun i => a i.succ)) r

lemma multiConv_const (d : ℕ) (f : ℕ → ℝ) (r : ℕ) :
    multiConv (fun _ : Fin d => f) r = discreteConvPow f d r := by
  induction d generalizing r with
  | zero => rfl
  | succ n ih =>
    simp only [multiConv, discreteConvPow, discreteConv]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [ih]

lemma sum_prod_eq_multiConv {d : ℕ} (a : Fin d → ℕ → ℝ) (r : ℕ) :
    (∑ j : Fin d → Fin (r + 1),
      if (∑ i : Fin d, (j i).val) = r then ∏ i : Fin d, a i (j i).val else 0) =
    multiConv a r := by
  induction d generalizing r with
  | zero =>
    simp only [multiConv, Finset.univ_unique, Finset.sum_singleton]
    by_cases hr : 0 = r
    · subst hr; simp
    · have hr' : r ≠ 0 := Ne.symm hr
      simp [hr, hr']
  | succ n ih =>
    let e : (Fin (n + 1) → Fin (r + 1)) ≃ Fin (r + 1) × (Fin n → Fin (r + 1)) :=
      { toFun := fun j => (j 0, fun i => j i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun j => by
          ext i
          refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨x, y⟩ => by
          ext <;> rfl }
    rw [Fintype.sum_equiv e _ (fun p =>
      if p.1.val + ∑ i : Fin n, (p.2 i).val = r then
        a 0 p.1.val * ∏ i : Fin n, a i.succ (p.2 i).val
      else 0) (fun j => by
        simp only [e, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.prod_univ_succ])]
    rw [Fintype.sum_prod_type]
    simp only [multiConv, discreteConv]
    rw [← Fin.sum_univ_eq_sum_range (fun k => a 0 k * multiConv (fun i => a i.succ) (r - k)) (r + 1)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← ih (fun i => a i.succ) (r - k.val), Finset.mul_sum]
    have hrestrict :
        (∑ y : Fin n → Fin (r + 1),
          if k.val + ∑ i : Fin n, (y i).val = r then
            a 0 k.val * ∏ i : Fin n, a i.succ (y i).val
          else 0) =
        ∑ y : Fin n → Fin (r - k.val + 1),
          a 0 k.val *
            (if (∑ i : Fin n, (y i).val) = r - k.val then
              ∏ i : Fin n, a i.succ (y i).val
            else 0) := by
      let emb : (Fin n → Fin (r - k.val + 1)) ↪ (Fin n → Fin (r + 1)) :=
        { toFun := fun y i => ⟨(y i).val, by have := (y i).isLt; omega⟩
          inj' := fun y₁ y₂ h => by
            ext i
            simpa using congrArg Fin.val (congr_fun h i) }
      symm
      refine Finset.sum_of_injOn emb (fun _ _ _ _ h => emb.injective h)
        (fun _ _ => Finset.mem_univ _) (fun y _ hnot => ?_) (fun y _ => ?_)
      · simp only [Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and, not_exists] at hnot
        have hne : k.val + ∑ i : Fin n, (y i).val ≠ r := by
          intro heq
          apply hnot (fun i => ⟨(y i).val, by
            have hle : (y i).val ≤ ∑ j : Fin n, (y j).val :=
              Finset.single_le_sum (f := fun j => (y j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            omega⟩)
          ext i; rfl
        simp [hne]
      · have hiff : (∑ i : Fin n, (y i).val) = r - k.val ↔
            k.val + ∑ i : Fin n, (emb y i).val = r := by
          have hk : k.val ≤ r := Nat.lt_succ_iff.mp k.isLt
          have hval : (∑ i : Fin n, (emb y i).val) = ∑ i : Fin n, (y i).val := rfl
          rw [hval]
          omega
        by_cases h : (∑ i : Fin n, (y i).val) = r - k.val
        · simp only [h, hiff.mp h, ↓reduceIte]
          rfl
        · simp only [h, mt hiff.mpr h, ↓reduceIte, mul_zero]
    exact hrestrict

lemma sum_prod_eq_multiConv_of_le {d : ℕ} (a : Fin d → ℕ → ℝ) {M r : ℕ} (hr : r < M) :
    (∑ j : Fin d → Fin M,
      if (∑ i : Fin d, (j i).val) = r then ∏ i : Fin d, a i (j i).val else 0) =
    multiConv a r := by
  rw [← sum_prod_eq_multiConv a r]
  let emb : (Fin d → Fin (r + 1)) ↪ (Fin d → Fin M) :=
    { toFun := fun j i => ⟨(j i).val, by have := (j i).isLt; omega⟩
      inj' := fun j₁ j₂ h => by
        ext i
        simpa using congrArg Fin.val (congr_fun h i) }
  symm
  refine Finset.sum_of_injOn emb (fun _ _ _ _ h => emb.injective h)
    (fun _ _ => Finset.mem_univ _) (fun j _ hnot => ?_) (fun j _ => ?_)
  · simp only [Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and, not_exists] at hnot
    have hne : (∑ i : Fin d, (j i).val) ≠ r := by
      intro heq
      apply hnot (fun i => ⟨(j i).val, by
        have hle : (j i).val ≤ ∑ k : Fin d, (j k).val :=
          Finset.single_le_sum (f := fun k => (j k).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega⟩)
      ext i; rfl
    simp [hne]
  · rfl

end DiscreteConvolution


section TrialReduction

def trialOuterCapIdx (r : ℕ) : ℕ :=
  if r ≤ 89196 then 68225 else if r ≤ 95598 then 49152 else 46580

def trialBaseCapIdx (r : ℕ) : ℕ :=
  if r ≤ 84930 then 68225 else if r ≤ 87194 then 44781 else 35265

def trialEnlargedCapIdx (r : ℕ) : ℕ :=
  if r ≤ 85161 then 68225 else if r ≤ 87249 then 44976 else 35419

lemma trialOuterCapIdx_pos (r : ℕ) : (0 : ℝ) < (trialOuterCapIdx r : ℝ) * (trialMesh : ℝ) := by
  have hh := trialMesh_pos
  unfold trialOuterCapIdx
  split_ifs <;> positivity

lemma trialOuterCapIdx_le (r : ℕ) :
    (trialOuterCapIdx r : ℝ) * (trialMesh : ℝ) ≤ (trialLargestCap : ℝ) := by
  have hh := trialMesh_pos.le
  unfold trialOuterCapIdx trialLargestCap
  push_cast
  split_ifs <;> nlinarith

lemma trialOuterMask_eq (X : Fin 40 → FiniteMeasure ℝ) :
    trialOuterMask X =
      if (∑ i : Fin 40, trialCellIndex (X i)) ≤ 98263 ∧
          ∀ i : Fin 40,
            (X i : Measure ℝ) (Set.Ioi ((trialOuterCapIdx (∑ k : Fin 40, trialCellIndex (X k)) : ℝ) *
              (trialMesh : ℝ))) = 0
      then 1 else 0 := by
  unfold trialOuterMask trialOuterCapIdx
  rfl

def trialAngularList : Fin 11 → List ℕ :=
  ![[], [2], [3], [4], [5], [6], [2, 2], [2, 3], [2, 4], [3, 3], [2, 2, 2]]

lemma trialAngularSignature_eq_coe (s : Fin 11) :
    trialAngularSignature s = (trialAngularList s : Multiset ℕ) := by
  fin_cases s <;> rfl

noncomputable def trialRadialVal (s : Fin 11) (r : ℕ) : ℝ :=
  (trialRadialPolynomial s).eval₂ (Rat.castHom ℝ)
    ((((r : ℕ) : ℝ) + 20) * (trialMesh : ℝ) - 9 / 10)

def trialAngularCell {d : ℕ} (σ : Multiset ℕ) (j : Fin d → ℕ) : ℝ :=
  angularMonomial σ (fun i => (trialCellMidpoint (j i) : ℝ))

noncomputable def trialPolyCell (j : Fin 40 → ℕ) : ℝ :=
  ∑ s : Fin 11, trialRadialVal s (∑ i : Fin 40, j i) *
    trialAngularCell (trialAngularSignature s) j

theorem trialIH_eq_discrete :
    trialIH =
      (∑ r ∈ Finset.range 98264,
        ∑ j : Fin 40 → Fin (r + 1),
          if (∑ i : Fin 40, (j i).val) = r then
            (∏ i : Fin 40,
              trialCellWeight ((trialOuterCapIdx r : ℝ) * (trialMesh : ℝ)) (j i).val *
                (trialProfileValue (j i).val : ℝ) ^ 2) *
            trialPolyCell (fun i => (j i).val) ^ 2
          else 0) / trialPhysicalNormalizer := by
  unfold trialIH
  apply congrArg (· / trialPhysicalNormalizer)
  have hpoint : ∀ X : Fin 40 → FiniteMeasure ℝ,
      trialStepFunction X ^ 2 =
      ∑ r ∈ Finset.range 98264,
        if ∀ i : Fin 40,
            (X i : Measure ℝ) (Set.Ioi ((trialOuterCapIdx r : ℝ) * (trialMesh : ℝ))) = 0
        then
          (if (∑ i : Fin 40, trialCellIndex (X i)) = r then
            (∏ i : Fin 40, (trialProfileValue (trialCellIndex (X i)) : ℝ) ^ 2) *
              trialPolyCell (fun i => trialCellIndex (X i)) ^ 2
          else 0)
        else 0 := by
    intro X
    rw [trialStepFunction_eq_cellExpression]
    change (trialOuterMask X *
        (∏ i : Fin 40, (trialProfileValue (trialCellIndex (X i)) : ℝ)) *
        trialPolyCell (fun i => trialCellIndex (X i))) ^ 2 = _
    rw [trialOuterMask_eq]
    set rX : ℕ := ∑ i : Fin 40, trialCellIndex (X i)
    by_cases hle : rX ≤ 98263
    · have hmem : rX ∈ Finset.range 98264 := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single rX]
      · by_cases hcap : ∀ i : Fin 40,
            (X i : Measure ℝ) (Set.Ioi ((trialOuterCapIdx rX : ℝ) * (trialMesh : ℝ))) = 0
        · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hle, hcap⟩),
            ite_eq_left_of_eq_true _ _ (eq_true hcap),
            ite_eq_left_of_eq_true _ _ (eq_true rfl),
            one_mul, mul_pow, ← Finset.prod_pow]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hcap h.2)),
            ite_eq_right_of_eq_false _ _ (eq_false hcap),
            zero_mul, zero_mul, zero_pow (by norm_num)]
      · intro r _ hne
        by_cases hc : ∀ i : Fin 40,
            (X i : Measure ℝ) (Set.Ioi ((trialOuterCapIdx r : ℝ) * (trialMesh : ℝ))) = 0
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hc),
            ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hne))]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      · intro hnot; exact (hnot hmem).elim
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hle h.1)),
        zero_mul, zero_mul, zero_pow (by norm_num)]
      symm
      refine Finset.sum_eq_zero (fun r hr => ?_)
      have hrlt : r < 98264 := Finset.mem_range.mp hr
      have hne : rX ≠ r := by omega
      by_cases hc : ∀ i : Fin 40,
          (X i : Measure ℝ) (Set.Ioi ((trialOuterCapIdx r : ℝ) * (trialMesh : ℝ))) = 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc),
          ite_eq_right_of_eq_false _ _ (eq_false hne)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
  simp_rw [hpoint]
  have hint_r : ∀ r ∈ Finset.range 98264,
      Integrable (fun X : Fin 40 → FiniteMeasure ℝ =>
        if ∀ i : Fin 40,
            (X i : Measure ℝ) (Set.Ioi ((trialOuterCapIdx r : ℝ) * (trialMesh : ℝ))) = 0
        then
          (if (∑ i : Fin 40, trialCellIndex (X i)) = r then
            (∏ i : Fin 40, (trialProfileValue (trialCellIndex (X i)) : ℝ) ^ 2) *
              trialPolyCell (fun i => trialCellIndex (X i)) ^ 2
          else 0)
        else 0) (Measure.pi (fun _ : Fin 40 => trialPhysicalMeasure)) := fun r _ => by
    refine integrable_pi_trialPhysicalMeasure_cell (trialOuterCapIdx_pos r) (trialOuterCapIdx_le r)
      (M := r + 1) (fun j => if (∑ i : Fin 40, j i) = r then
        (∏ i : Fin 40, (trialProfileValue (j i) : ℝ) ^ 2) * trialPolyCell j ^ 2 else 0) (fun j hj => ?_)
    obtain ⟨i, hi⟩ := hj
    have hsum_ge : r + 1 ≤ ∑ k : Fin 40, j k :=
      hi.trans (Finset.single_le_sum (f := j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    have hne : (∑ k : Fin 40, j k) ≠ r := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
  rw [integral_sum_finset _ hint_r]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [integral_pi_trialPhysicalMeasure_cell (trialOuterCapIdx_pos r) (trialOuterCapIdx_le r)
    (M := r + 1) (fun j => if (∑ i : Fin 40, j i) = r then
      (∏ i : Fin 40, (trialProfileValue (j i) : ℝ) ^ 2) * trialPolyCell j ^ 2 else 0) (fun j hj => by
      obtain ⟨i, hi⟩ := hj
      have hsum_ge : r + 1 ≤ ∑ k : Fin 40, j k :=
        hi.trans (Finset.single_le_sum (f := j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      have hne : (∑ k : Fin 40, j k) ≠ r := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)])]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hsum : (∑ i : Fin 40, (j i).val) = r
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hsum), ite_eq_left_of_eq_true _ _ (eq_true hsum),
      ← mul_assoc, ← Finset.prod_mul_distrib]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hsum), ite_eq_right_of_eq_false _ _ (eq_false hsum),
      mul_zero]

/-- Fiber split for expanding `angularMonomial L (i.insertNth x y)` as a sum of
`x ^ e * angularMonomial rem y`. -/
def fiberSplit : List ℕ → List (ℕ × List ℕ)
  | [] => [(0, [])]
  | e :: rest =>
      (fiberSplit rest).flatMap (fun p => [(p.1 + e, p.2), (p.1, e :: p.2)])

private lemma list_sum_flatMap_pair {α : Type*} (l : List α) (f g : α → ℝ) (a b : ℝ) :
    ((l.flatMap (fun p => [a * f p, b * g p])).sum) =
      a * (l.map f).sum + b * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.sum_cons,
      List.map_cons, ih]
    ring

lemma angularMonomial_insertNth {d : ℕ} (i : Fin (d + 1)) (L : List ℕ) (x : ℝ) (y : Fin d → ℝ) :
    angularMonomial (L : Multiset ℕ) (i.insertNth x y) =
      ((fiberSplit L).map (fun p => x ^ p.1 * angularMonomial (p.2 : Multiset ℕ) y)).sum := by
  induction L with
  | nil =>
    simp [angularMonomial, fiberSplit]
  | cons e rest ih =>
    have hcons : ((e :: rest : List ℕ) : Multiset ℕ) = e ::ₘ (rest : Multiset ℕ) := rfl
    have hlhs : angularMonomial ((e :: rest : List ℕ) : Multiset ℕ) (i.insertNth x y) =
        (∑ k : Fin (d + 1), (i.insertNth (α := fun _ => ℝ) x y k) ^ e) *
          angularMonomial (rest : Multiset ℕ) (i.insertNth x y) := by
      rw [hcons]; unfold angularMonomial; rw [Multiset.map_cons, Multiset.prod_cons]
    have hsum : (∑ k : Fin (d + 1), (i.insertNth (α := fun _ => ℝ) x y k) ^ e) =
        x ^ e + ∑ k : Fin d, y k ^ e := by
      have h := Fin.sum_univ_succAbove
        (fun k : Fin (d + 1) => (i.insertNth (α := fun _ => ℝ) x y k) ^ e) i
      simpa [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using h
    rw [hlhs, hsum, ih, add_mul]
    simp only [fiberSplit, List.map_flatMap, List.map_cons, List.map_nil]
    have hstep : (fiberSplit rest).flatMap (fun p =>
          [x ^ (p.1 + e) * angularMonomial (p.2 : Multiset ℕ) y,
           x ^ p.1 * angularMonomial ((e :: p.2 : List ℕ) : Multiset ℕ) y]) =
        (fiberSplit rest).flatMap (fun p =>
          [x ^ e * (x ^ p.1 * angularMonomial (p.2 : Multiset ℕ) y),
           (∑ k : Fin d, y k ^ e) * (x ^ p.1 * angularMonomial (p.2 : Multiset ℕ) y)]) := by
      congr 1
      ext p
      have hcons2 : ((e :: p.2 : List ℕ) : Multiset ℕ) = e ::ₘ (p.2 : Multiset ℕ) := rfl
      have h1 : x ^ (p.1 + e) * angularMonomial (p.2 : Multiset ℕ) y =
          x ^ e * (x ^ p.1 * angularMonomial (p.2 : Multiset ℕ) y) := by rw [pow_add]; ring
      have h2 : x ^ p.1 * angularMonomial ((e :: p.2 : List ℕ) : Multiset ℕ) y =
          (∑ k : Fin d, y k ^ e) * (x ^ p.1 * angularMonomial (p.2 : Multiset ℕ) y) := by
        rw [hcons2]; unfold angularMonomial; rw [Multiset.map_cons, Multiset.prod_cons]; ring
      rw [h1, h2]
    rw [hstep, list_sum_flatMap_pair]

/-- Single-shell marginal contribution for a fixed outer shell cap and shell predicate. -/
noncomputable def trialShellMarginal (c : ℝ) (inShell : ℕ → Prop) [DecidablePred inShell]
    (y : Fin 39 → ℕ) : ℝ :=
  let rY := ∑ k : Fin 39, y k
  (∏ k : Fin 39, (trialProfileValue (y k) : ℝ)) *
    ∑ jX ∈ Finset.range (98264 - rY),
      if inShell (rY + jX) then
        trialCellWeight c jX *
          (trialProfileValue jX : ℝ) *
          ∑ s : Fin 11,
            trialRadialVal s (rY + jX) *
              ((fiberSplit (trialAngularList s)).map (fun p =>
                (trialCellMidpoint jX : ℝ) ^ p.1 *
                  trialAngularCell (p.2 : Multiset ℕ) y)).sum
      else 0

open scoped Classical in
theorem trialMarginal_eq_sum_shells (i : Fin 40) (Y : Fin 39 → FiniteMeasure ℝ) :
    trialMarginal i Y =
      (if ∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((68225 : ℝ) * (trialMesh : ℝ))) = 0
        then trialShellMarginal ((68225 : ℝ) * (trialMesh : ℝ)) (fun r => r ≤ 89196) (fun k => trialCellIndex (Y k)) else 0) +
      (if ∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((49152 : ℝ) * (trialMesh : ℝ))) = 0
        then trialShellMarginal ((49152 : ℝ) * (trialMesh : ℝ)) (fun r => 89196 < r ∧ r ≤ 95598) (fun k => trialCellIndex (Y k)) else 0) +
      (if ∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((46580 : ℝ) * (trialMesh : ℝ))) = 0
        then trialShellMarginal ((46580 : ℝ) * (trialMesh : ℝ)) (fun r => 95598 < r ∧ r ≤ 98263) (fun k => trialCellIndex (Y k)) else 0) := by
  unfold trialMarginal
  let y : Fin 39 → ℕ := fun k => trialCellIndex (Y k)
  let rY : ℕ := ∑ k : Fin 39, y k
  let baseF : ℕ → ℝ := fun jX =>
    (∏ k : Fin 39, (trialProfileValue (y k) : ℝ)) *
      (trialProfileValue jX : ℝ) *
      ∑ s : Fin 11,
        trialRadialVal s (rY + jX) *
          ((fiberSplit (trialAngularList s)).map (fun p =>
            (trialCellMidpoint jX : ℝ) ^ p.1 *
              trialAngularCell (p.2 : Multiset ℕ) y)).sum
  let g0 : FiniteMeasure ℝ → ℝ := fun X =>
    if (X : Measure ℝ) (Set.Ioi ((68225 : ℝ) * (trialMesh : ℝ))) = 0 then
      (if (∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((68225 : ℝ) * (trialMesh : ℝ))) = 0) ∧
          rY + trialCellIndex X ≤ 89196
        then baseF (trialCellIndex X) else 0)
    else 0
  let g1 : FiniteMeasure ℝ → ℝ := fun X =>
    if (X : Measure ℝ) (Set.Ioi ((49152 : ℝ) * (trialMesh : ℝ))) = 0 then
      (if (∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((49152 : ℝ) * (trialMesh : ℝ))) = 0) ∧
          89196 < rY + trialCellIndex X ∧ rY + trialCellIndex X ≤ 95598
        then baseF (trialCellIndex X) else 0)
    else 0
  let g2 : FiniteMeasure ℝ → ℝ := fun X =>
    if (X : Measure ℝ) (Set.Ioi ((46580 : ℝ) * (trialMesh : ℝ))) = 0 then
      (if (∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((46580 : ℝ) * (trialMesh : ℝ))) = 0) ∧
          95598 < rY + trialCellIndex X ∧ rY + trialCellIndex X ≤ 98263
        then baseF (trialCellIndex X) else 0)
    else 0
  have hdecomp : ∀ X : FiniteMeasure ℝ,
      trialStepFunction (i.insertNth X Y) = g0 X + g1 X + g2 X := by
    intro X
    set Z : Fin 40 → FiniteMeasure ℝ := i.insertNth X Y
    rw [trialStepFunction_eq_cellExpression Z]
    have hsum_idx : (∑ k : Fin 40, trialCellIndex (Z k)) = rY + trialCellIndex X := by
      have h := Fin.sum_univ_succAbove (fun k : Fin 40 => trialCellIndex (Z k)) i
      have h0 : Z i = X := Fin.insertNth_apply_same (α := fun _ => FiniteMeasure ℝ) i X Y
      have h1 : ∀ j : Fin 39, Z (i.succAbove j) = Y j := fun j => Fin.insertNth_apply_succAbove (α := fun _ => FiniteMeasure ℝ) i X Y j
      simp only [h0, h1] at h
      rw [h, add_comm]
    have hprod_prof : (∏ k : Fin 40, (trialProfileValue (trialCellIndex (Z k)) : ℝ)) =
        (∏ k : Fin 39, (trialProfileValue (y k) : ℝ)) * (trialProfileValue (trialCellIndex X) : ℝ) := by
      have h := Fin.prod_univ_succAbove
        (fun k : Fin 40 => (trialProfileValue (trialCellIndex (Z k)) : ℝ)) i
      have h0 : Z i = X := Fin.insertNth_apply_same (α := fun _ => FiniteMeasure ℝ) i X Y
      have h1 : ∀ j : Fin 39, Z (i.succAbove j) = Y j := fun j => Fin.insertNth_apply_succAbove (α := fun _ => FiniteMeasure ℝ) i X Y j
      simp only [h0, h1] at h
      rw [h, mul_comm]
    have hpoly : (∑ s : Fin 11,
        (trialRadialPolynomial s).eval₂ (Rat.castHom ℝ)
          ((((∑ k : Fin 40, trialCellIndex (Z k) : ℕ) : ℝ) + 20) * (trialMesh : ℝ) - 9 / 10) *
        angularMonomial (trialAngularSignature s)
          (fun k => (trialCellMidpoint (trialCellIndex (Z k)) : ℝ))) =
        ∑ s : Fin 11, trialRadialVal s (rY + trialCellIndex X) *
          ((fiberSplit (trialAngularList s)).map (fun p =>
            (trialCellMidpoint (trialCellIndex X) : ℝ) ^ p.1 *
              trialAngularCell (p.2 : Multiset ℕ) y)).sum := by
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [hsum_idx, trialAngularSignature_eq_coe]
      have hfun : (fun k : Fin 40 => (trialCellMidpoint (trialCellIndex (Z k)) : ℝ)) =
          i.insertNth (trialCellMidpoint (trialCellIndex X) : ℝ)
            (fun k : Fin 39 => (trialCellMidpoint (y k) : ℝ)) := by
        ext k
        by_cases hk : k = i
        · subst hk
          have h1 : Z k = X := Fin.insertNth_apply_same (α := fun _ => FiniteMeasure ℝ) k X Y
          have h2 : k.insertNth (α := fun _ => ℝ) (trialCellMidpoint (trialCellIndex X) : ℝ)
              (fun j : Fin 39 => (trialCellMidpoint (y j) : ℝ)) k =
              (trialCellMidpoint (trialCellIndex X) : ℝ) :=
            Fin.insertNth_apply_same (α := fun _ => ℝ) k _ _
          rw [h1, h2]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
          have h1 : Z (i.succAbove j) = Y j :=
            Fin.insertNth_apply_succAbove (α := fun _ => FiniteMeasure ℝ) i X Y j
          have h2 : i.insertNth (α := fun _ => ℝ) (trialCellMidpoint (trialCellIndex X) : ℝ)
              (fun m : Fin 39 => (trialCellMidpoint (y m) : ℝ)) (i.succAbove j) =
              (trialCellMidpoint (y j) : ℝ) :=
            Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i _ _ j
          rw [h1, h2]
      rw [hfun, angularMonomial_insertNth]
      rfl
    rw [hprod_prof, hpoly]
    have hcap_iff : ∀ c : ℝ,
        (∀ k : Fin 40, (Z k : Measure ℝ) (Set.Ioi c) = 0) ↔
        ((X : Measure ℝ) (Set.Ioi c) = 0 ∧ ∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi c) = 0) := by
      intro c
      constructor
      · intro h
        refine ⟨by simpa [Z, Fin.insertNth_apply_same] using h i, fun k => ?_⟩
        simpa [Z, Fin.insertNth_apply_succAbove] using h (i.succAbove k)
      · rintro ⟨hX, hY⟩ k
        by_cases hk : k = i
        · subst hk
          have h1 : Z k = X := Fin.insertNth_apply_same (α := fun _ => FiniteMeasure ℝ) k X Y
          rw [h1]; exact hX
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
          have h1 : Z (i.succAbove j) = Y j :=
            Fin.insertNth_apply_succAbove (α := fun _ => FiniteMeasure ℝ) i X Y j
          rw [h1]; exact hY j
    have hval : trialOuterMask Z *
        ((∏ k : Fin 39, (trialProfileValue (y k) : ℝ)) * (trialProfileValue (trialCellIndex X) : ℝ)) *
        (∑ s : Fin 11, trialRadialVal s (rY + trialCellIndex X) *
          ((fiberSplit (trialAngularList s)).map (fun p =>
            (trialCellMidpoint (trialCellIndex X) : ℝ) ^ p.1 *
              trialAngularCell (p.2 : Multiset ℕ) y)).sum) =
        trialOuterMask Z * baseF (trialCellIndex X) := by
      dsimp only [baseF]; ring
    rw [hval, trialOuterMask_eq, hsum_idx]
    dsimp only [g0, g1, g2]
    set sX : ℕ := rY + trialCellIndex X
    by_cases h0 : sX ≤ 89196
    · have hcap_val : trialOuterCapIdx sX = 68225 := by
        unfold trialOuterCapIdx; rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
      have h1 : ¬ (89196 < sX) := by omega
      have h2 : ¬ (95598 < sX) := by omega
      have hle : sX ≤ 98263 := by omega
      rw [hcap_val]
      simp only [Nat.cast_ofNat, hcap_iff, h0, h1, h2, hle, ↓reduceIte, true_and, false_and,
        and_false, and_true, ite_self, add_zero]
      by_cases hX : (X : Measure ℝ) (Set.Ioi ((68225 : ℝ) * (trialMesh : ℝ))) = 0 <;>
        by_cases hY : ∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((68225 : ℝ) * (trialMesh : ℝ))) = 0 <;>
        simp only [hX, hY, implies_true, and_self, and_false, false_and, ↓reduceIte, one_mul, zero_mul]
    · by_cases h1 : sX ≤ 95598
      · have hcap_val : trialOuterCapIdx sX = 49152 := by
          unfold trialOuterCapIdx
          rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_left_of_eq_true _ _ (eq_true h1)]
        have h1' : 89196 < sX := by omega
        have h2 : ¬ (95598 < sX) := by omega
        have hle : sX ≤ 98263 := by omega
        rw [hcap_val]
        simp only [Nat.cast_ofNat, hcap_iff, h0, h1, h1', h2, hle, ↓reduceIte, true_and,
          and_false, and_true, ite_self, zero_add, add_zero]
        by_cases hX : (X : Measure ℝ) (Set.Ioi ((49152 : ℝ) * (trialMesh : ℝ))) = 0 <;>
          by_cases hY : ∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((49152 : ℝ) * (trialMesh : ℝ))) = 0 <;>
          simp only [hX, hY, implies_true, and_self, and_false, false_and, ↓reduceIte, one_mul, zero_mul]
      · by_cases h2 : sX ≤ 98263
        · have hcap_val : trialOuterCapIdx sX = 46580 := by
            unfold trialOuterCapIdx
            rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1)]
          have h2' : 95598 < sX := by omega
          rw [hcap_val]
          simp only [Nat.cast_ofNat, hcap_iff, h0, h1, h2, h2', ↓reduceIte, true_and,
            and_false, and_true, ite_self, zero_add]
          by_cases hX : (X : Measure ℝ) (Set.Ioi ((46580 : ℝ) * (trialMesh : ℝ))) = 0 <;>
            by_cases hY : ∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((46580 : ℝ) * (trialMesh : ℝ))) = 0 <;>
            simp only [hX, hY, implies_true, and_self, and_false, false_and, ↓reduceIte, one_mul, zero_mul]
        · simp only [h0, h1, h2, ↓reduceIte, false_and, and_false, ite_self, zero_mul, add_zero]
  have hc0_pos : (0 : ℝ) < (68225 : ℝ) * (trialMesh : ℝ) := by have := trialMesh_pos; positivity
  have hc1_pos : (0 : ℝ) < (49152 : ℝ) * (trialMesh : ℝ) := by have := trialMesh_pos; positivity
  have hc2_pos : (0 : ℝ) < (46580 : ℝ) * (trialMesh : ℝ) := by have := trialMesh_pos; positivity
  have hc0_le : (68225 : ℝ) * (trialMesh : ℝ) ≤ (trialLargestCap : ℝ) := by
    unfold trialLargestCap; push_cast; linarith [trialMesh_pos]
  have hc1_le : (49152 : ℝ) * (trialMesh : ℝ) ≤ (trialLargestCap : ℝ) := by
    unfold trialLargestCap; push_cast; linarith [trialMesh_pos]
  have hc2_le : (46580 : ℝ) * (trialMesh : ℝ) ≤ (trialLargestCap : ℝ) := by
    unfold trialLargestCap; push_cast; linarith [trialMesh_pos]
  let f0 : ℕ → ℝ := fun jX =>
    if (∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((68225 : ℝ) * (trialMesh : ℝ))) = 0) ∧
        rY + jX ≤ 89196
      then baseF jX else 0
  let f1 : ℕ → ℝ := fun jX =>
    if (∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((49152 : ℝ) * (trialMesh : ℝ))) = 0) ∧
        89196 < rY + jX ∧ rY + jX ≤ 95598
      then baseF jX else 0
  let f2 : ℕ → ℝ := fun jX =>
    if (∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((46580 : ℝ) * (trialMesh : ℝ))) = 0) ∧
        95598 < rY + jX ∧ rY + jX ≤ 98263
      then baseF jX else 0
  have hf0 : ∀ j : ℕ, 98264 - rY ≤ j → f0 j = 0 := fun j hj => by
    have hnot : ¬ (rY + j ≤ 89196) := by omega
    exact ite_eq_right_of_eq_false _ _ (eq_false (fun h => hnot h.2))
  have hf1 : ∀ j : ℕ, 98264 - rY ≤ j → f1 j = 0 := fun j hj => by
    have hnot : ¬ (89196 < rY + j ∧ rY + j ≤ 95598) := by omega
    exact ite_eq_right_of_eq_false _ _ (eq_false (fun h => hnot h.2))
  have hf2 : ∀ j : ℕ, 98264 - rY ≤ j → f2 j = 0 := fun j hj => by
    have hnot : ¬ (95598 < rY + j ∧ rY + j ≤ 98263) := by omega
    exact ite_eq_right_of_eq_false _ _ (eq_false (fun h => hnot h.2))
  have hint0 : Integrable g0 trialPhysicalMeasure :=
    integrable_trialPhysicalMeasure_cell_single hc0_pos hc0_le (M := 98264 - rY) f0 hf0
  have hint1 : Integrable g1 trialPhysicalMeasure :=
    integrable_trialPhysicalMeasure_cell_single hc1_pos hc1_le (M := 98264 - rY) f1 hf1
  have hint2 : Integrable g2 trialPhysicalMeasure :=
    integrable_trialPhysicalMeasure_cell_single hc2_pos hc2_le (M := 98264 - rY) f2 hf2
  simp_rw [hdecomp]
  have hint01 : Integrable (fun X => g0 X + g1 X) trialPhysicalMeasure := hint0.add hint1
  rw [integral_add hint01 hint2, integral_add hint0 hint1]
  have heval0 : (∫ X, g0 X ∂trialPhysicalMeasure) =
      if ∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((68225 : ℝ) * (trialMesh : ℝ))) = 0
      then trialShellMarginal ((68225 : ℝ) * (trialMesh : ℝ)) (fun r => r ≤ 89196) y else 0 := by
    rw [integral_trialPhysicalMeasure_cell_single hc0_pos hc0_le (M := 98264 - rY) f0 hf0]
    by_cases hY : ∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((68225 : ℝ) * (trialMesh : ℝ))) = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hY)]
      unfold trialShellMarginal
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun jX _ => ?_)
      dsimp only [f0]
      by_cases hs : rY + jX ≤ 89196
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hY, hs⟩), ite_eq_left_of_eq_true _ _ (eq_true hs)]
        dsimp only [baseF, rY]; ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hs h.2)),
          ite_eq_right_of_eq_false _ _ (eq_false hs), mul_zero, mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hY)]
      refine Finset.sum_eq_zero (fun jX _ => ?_)
      dsimp only [f0]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hY h.1)), mul_zero]
  have heval1 : (∫ X, g1 X ∂trialPhysicalMeasure) =
      if ∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((49152 : ℝ) * (trialMesh : ℝ))) = 0
      then trialShellMarginal ((49152 : ℝ) * (trialMesh : ℝ)) (fun r => 89196 < r ∧ r ≤ 95598) y else 0 := by
    rw [integral_trialPhysicalMeasure_cell_single hc1_pos hc1_le (M := 98264 - rY) f1 hf1]
    by_cases hY : ∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((49152 : ℝ) * (trialMesh : ℝ))) = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hY)]
      unfold trialShellMarginal
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun jX _ => ?_)
      dsimp only [f1]
      by_cases hs : 89196 < rY + jX ∧ rY + jX ≤ 95598
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hY, hs⟩), ite_eq_left_of_eq_true _ _ (eq_true hs)]
        dsimp only [baseF, rY]; ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hs h.2)),
          ite_eq_right_of_eq_false _ _ (eq_false hs), mul_zero, mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hY)]
      refine Finset.sum_eq_zero (fun jX _ => ?_)
      dsimp only [f1]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hY h.1)), mul_zero]
  have heval2 : (∫ X, g2 X ∂trialPhysicalMeasure) =
      if ∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((46580 : ℝ) * (trialMesh : ℝ))) = 0
      then trialShellMarginal ((46580 : ℝ) * (trialMesh : ℝ)) (fun r => 95598 < r ∧ r ≤ 98263) y else 0 := by
    rw [integral_trialPhysicalMeasure_cell_single hc2_pos hc2_le (M := 98264 - rY) f2 hf2]
    by_cases hY : ∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((46580 : ℝ) * (trialMesh : ℝ))) = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hY)]
      unfold trialShellMarginal
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun jX _ => ?_)
      dsimp only [f2]
      by_cases hs : 95598 < rY + jX ∧ rY + jX ≤ 98263
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hY, hs⟩), ite_eq_left_of_eq_true _ _ (eq_true hs)]
        dsimp only [baseF, rY]; ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hs h.2)),
          ite_eq_right_of_eq_false _ _ (eq_false hs), mul_zero, mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hY)]
      refine Finset.sum_eq_zero (fun jX _ => ?_)
      dsimp only [f2]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hY h.1)), mul_zero]
  rw [heval0, heval1, heval2]

end TrialReduction


section CapLayerReduction

open scoped Classical

/-- The 7 distinct aligned cap indices in strictly increasing order. -/
def capLayerIdx : Fin 7 → ℕ :=
  ![35265, 35419, 44781, 44976, 46580, 49152, 68225]

lemma capLayerIdx_strictMono : StrictMono capLayerIdx := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [capLayerIdx]

lemma capLayerIdx_pos (ℓ : Fin 7) :
    (0 : ℝ) < (capLayerIdx ℓ : ℝ) * (trialMesh : ℝ) :=
  mul_pos (Nat.cast_pos.mpr (by fin_cases ℓ <;> decide)) trialMesh_pos

lemma capLayerIdx_le (ℓ : Fin 7) :
    (capLayerIdx ℓ : ℝ) * (trialMesh : ℝ) ≤ (trialLargestCap : ℝ) := by
  have hh := trialMesh_pos.le
  unfold trialLargestCap
  push_cast
  fin_cases ℓ <;> simp [capLayerIdx] <;> nlinarith

/-- Event that all 39 coordinates have no mass above `c`. -/
abbrev belowCap (c : ℝ) (Y : Fin 39 → FiniteMeasure ℝ) : Prop :=
  ∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi c) = 0

lemma belowCap_mono {c₁ c₂ : ℝ} (h : c₁ ≤ c₂) {Y : Fin 39 → FiniteMeasure ℝ}
    (hY : belowCap c₁ Y) : belowCap c₂ Y := fun k =>
  measure_mono_null (Set.Ioi_subset_Ioi h) (hY k)

/-- Disjoint cap layers partitioning `belowCap (68225 * trialMesh)`. -/
def inCapLayer (ℓ : Fin 7) (Y : Fin 39 → FiniteMeasure ℝ) : Prop :=
  belowCap ((capLayerIdx ℓ : ℝ) * (trialMesh : ℝ)) Y ∧
    (∀ h : 0 < ℓ.val,
      ¬ belowCap ((capLayerIdx ⟨ℓ.val - 1, by omega⟩ : ℝ) * (trialMesh : ℝ)) Y)

lemma inCapLayer_disjoint {ℓ₁ ℓ₂ : Fin 7} (hne : ℓ₁ ≠ ℓ₂) {Y : Fin 39 → FiniteMeasure ℝ}
    (h1 : inCapLayer ℓ₁ Y) (h2 : inCapLayer ℓ₂ Y) : False := by
  have hlt_or : ℓ₁ < ℓ₂ ∨ ℓ₂ < ℓ₁ := lt_or_gt_of_ne hne
  rcases hlt_or with hlt | hlt
  · have hpos : 0 < ℓ₂.val := by omega
    have hle_idx : ℓ₁ ≤ ⟨ℓ₂.val - 1, by omega⟩ := by
      show ℓ₁.val ≤ ℓ₂.val - 1; omega
    have hle_cap : (capLayerIdx ℓ₁ : ℝ) * (trialMesh : ℝ) ≤
        (capLayerIdx ⟨ℓ₂.val - 1, by omega⟩ : ℝ) * (trialMesh : ℝ) := by
      have hm : capLayerIdx ℓ₁ ≤ capLayerIdx ⟨ℓ₂.val - 1, by omega⟩ :=
        capLayerIdx_strictMono.monotone hle_idx
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) trialMesh_pos.le
    exact h2.2 hpos (belowCap_mono hle_cap h1.1)
  · have hpos : 0 < ℓ₁.val := by omega
    have hle_idx : ℓ₂ ≤ ⟨ℓ₁.val - 1, by omega⟩ := by
      show ℓ₂.val ≤ ℓ₁.val - 1; omega
    have hle_cap : (capLayerIdx ℓ₂ : ℝ) * (trialMesh : ℝ) ≤
        (capLayerIdx ⟨ℓ₁.val - 1, by omega⟩ : ℝ) * (trialMesh : ℝ) := by
      have hm : capLayerIdx ℓ₂ ≤ capLayerIdx ⟨ℓ₁.val - 1, by omega⟩ :=
        capLayerIdx_strictMono.monotone hle_idx
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) trialMesh_pos.le
    exact h1.2 hpos (belowCap_mono hle_cap h2.1)

lemma exists_inCapLayer_of_belowCap_top {Y : Fin 39 → FiniteMeasure ℝ}
    (hY : belowCap ((68225 : ℝ) * (trialMesh : ℝ)) Y) :
    ∃ ℓ : Fin 7, inCapLayer ℓ Y := by
  by_cases h0 : belowCap ((capLayerIdx 0 : ℝ) * (trialMesh : ℝ)) Y
  · exact ⟨0, h0, fun h => by omega⟩
  by_cases h1 : belowCap ((capLayerIdx 1 : ℝ) * (trialMesh : ℝ)) Y
  · exact ⟨1, h1, fun _ => h0⟩
  by_cases h2 : belowCap ((capLayerIdx 2 : ℝ) * (trialMesh : ℝ)) Y
  · exact ⟨2, h2, fun _ => h1⟩
  by_cases h3 : belowCap ((capLayerIdx 3 : ℝ) * (trialMesh : ℝ)) Y
  · exact ⟨3, h3, fun _ => h2⟩
  by_cases h4 : belowCap ((capLayerIdx 4 : ℝ) * (trialMesh : ℝ)) Y
  · exact ⟨4, h4, fun _ => h3⟩
  by_cases h5 : belowCap ((capLayerIdx 5 : ℝ) * (trialMesh : ℝ)) Y
  · exact ⟨5, h5, fun _ => h4⟩
  refine ⟨6, ?_, fun _ => h5⟩
  simpa [capLayerIdx] using hY

lemma belowCap_iff_of_inCapLayer {ℓ : Fin 7} {Y : Fin 39 → FiniteMeasure ℝ}
    (hℓ : inCapLayer ℓ Y) {cIdx : ℕ} (hc : ∃ m : Fin 7, capLayerIdx m = cIdx) :
    belowCap ((cIdx : ℝ) * (trialMesh : ℝ)) Y ↔ capLayerIdx ℓ ≤ cIdx := by
  obtain ⟨m, rfl⟩ := hc
  constructor
  · intro hbm
    by_contra hlt
    push Not at hlt
    have hm_lt : m < ℓ := by
      by_contra hge
      push Not at hge
      exact absurd (capLayerIdx_strictMono.monotone hge) (not_le.mpr hlt)
    have hpos : 0 < ℓ.val := by omega
    have hm_le : m ≤ ⟨ℓ.val - 1, by omega⟩ := by
      show m.val ≤ ℓ.val - 1; omega
    have hle_cap : (capLayerIdx m : ℝ) * (trialMesh : ℝ) ≤
        (capLayerIdx ⟨ℓ.val - 1, by omega⟩ : ℝ) * (trialMesh : ℝ) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (capLayerIdx_strictMono.monotone hm_le))
        trialMesh_pos.le
    exact hℓ.2 hpos (belowCap_mono hle_cap hbm)
  · intro hle
    exact belowCap_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) trialMesh_pos.le) hℓ.1

/-- Discrete layer integral of `F : (Fin 39 → ℕ) → ℝ` on cap layer `ℓ` (truncated to `y k < M`). -/
noncomputable def layerDiscreteSum (ℓ : Fin 7) (M : ℕ) (F : (Fin 39 → ℕ) → ℝ) : ℝ :=
  if h : 0 < ℓ.val then
    (∑ y : Fin 39 → Fin M,
      (∏ k : Fin 39, trialCellWeight ((capLayerIdx ℓ : ℝ) * (trialMesh : ℝ)) (y k).val) *
        F (fun k => (y k).val)) -
    (∑ y : Fin 39 → Fin M,
      (∏ k : Fin 39, trialCellWeight ((capLayerIdx ⟨ℓ.val - 1, by omega⟩ : ℝ) * (trialMesh : ℝ)) (y k).val) *
        F (fun k => (y k).val))
  else
    ∑ y : Fin 39 → Fin M,
      (∏ k : Fin 39, trialCellWeight ((capLayerIdx ℓ : ℝ) * (trialMesh : ℝ)) (y k).val) *
        F (fun k => (y k).val)

lemma integrable_inCapLayer_cell (ℓ : Fin 7) {M : ℕ} (F : (Fin 39 → ℕ) → ℝ)
    (hF : ∀ y : Fin 39 → ℕ, (∃ k : Fin 39, M ≤ y k) → F y = 0) :
    Integrable (fun Y : Fin 39 → FiniteMeasure ℝ =>
      if inCapLayer ℓ Y then F (fun k => trialCellIndex (Y k)) else 0)
      (Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure)) := by
  by_cases hpos : 0 < ℓ.val
  · have hle_cap : (capLayerIdx ⟨ℓ.val - 1, by omega⟩ : ℝ) * (trialMesh : ℝ) ≤
        (capLayerIdx ℓ : ℝ) * (trialMesh : ℝ) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (capLayerIdx_strictMono.monotone (by
        show ℓ.val - 1 ≤ ℓ.val; omega))) trialMesh_pos.le
    have hdiff : (fun Y : Fin 39 → FiniteMeasure ℝ =>
        if inCapLayer ℓ Y then F (fun k => trialCellIndex (Y k)) else 0) =
      fun Y =>
        (if belowCap ((capLayerIdx ℓ : ℝ) * (trialMesh : ℝ)) Y
          then F (fun k => trialCellIndex (Y k)) else 0) -
        (if belowCap ((capLayerIdx ⟨ℓ.val - 1, by omega⟩ : ℝ) * (trialMesh : ℝ)) Y
          then F (fun k => trialCellIndex (Y k)) else 0) := by
      ext Y
      by_cases h1 : belowCap ((capLayerIdx ℓ : ℝ) * (trialMesh : ℝ)) Y <;>
        by_cases h0 : belowCap ((capLayerIdx ⟨ℓ.val - 1, by omega⟩ : ℝ) * (trialMesh : ℝ)) Y
      · have hnot : ¬ inCapLayer ℓ Y := fun h => h.2 hpos h0
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot),
          ite_eq_left_of_eq_true _ _ (eq_true h1),
          ite_eq_left_of_eq_true _ _ (eq_true h0), sub_self]
      · have hmem : inCapLayer ℓ Y := ⟨h1, fun _ => h0⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hmem),
          ite_eq_left_of_eq_true _ _ (eq_true h1),
          ite_eq_right_of_eq_false _ _ (eq_false h0), sub_zero]
      · exact (h1 (belowCap_mono hle_cap h0)).elim
      · have hnot : ¬ inCapLayer ℓ Y := fun h => h1 h.1
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot),
          ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_right_of_eq_false _ _ (eq_false h0), sub_self]
    dsimp only [belowCap] at hdiff
    rw [hdiff]
    exact (integrable_pi_trialPhysicalMeasure_cell (capLayerIdx_pos ℓ) (capLayerIdx_le ℓ) F hF).sub
      (integrable_pi_trialPhysicalMeasure_cell (capLayerIdx_pos ⟨ℓ.val - 1, by omega⟩)
        (capLayerIdx_le ⟨ℓ.val - 1, by omega⟩) F hF)
  · have hEq : (fun Y : Fin 39 → FiniteMeasure ℝ =>
        if inCapLayer ℓ Y then F (fun k => trialCellIndex (Y k)) else 0) =
      fun Y =>
        if belowCap ((capLayerIdx ℓ : ℝ) * (trialMesh : ℝ)) Y
          then F (fun k => trialCellIndex (Y k)) else 0 := by
      ext Y
      have hiff : inCapLayer ℓ Y ↔ belowCap ((capLayerIdx ℓ : ℝ) * (trialMesh : ℝ)) Y :=
        ⟨fun h => h.1, fun h => ⟨h, fun hp => (hpos hp).elim⟩⟩
      simp [hiff]
    dsimp only [belowCap] at hEq
    rw [hEq]
    exact integrable_pi_trialPhysicalMeasure_cell (capLayerIdx_pos ℓ) (capLayerIdx_le ℓ) F hF

theorem integral_inCapLayer_cell (ℓ : Fin 7) {M : ℕ} (F : (Fin 39 → ℕ) → ℝ)
    (hF : ∀ y : Fin 39 → ℕ, (∃ k : Fin 39, M ≤ y k) → F y = 0) :
    (∫ Y : Fin 39 → FiniteMeasure ℝ,
      (if inCapLayer ℓ Y then F (fun k => trialCellIndex (Y k)) else 0)
      ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure)) =
    layerDiscreteSum ℓ M F := by
  unfold layerDiscreteSum
  by_cases hpos : 0 < ℓ.val
  · simp only [hpos, ↓reduceDIte]
    have hle_cap : (capLayerIdx ⟨ℓ.val - 1, by omega⟩ : ℝ) * (trialMesh : ℝ) ≤
        (capLayerIdx ℓ : ℝ) * (trialMesh : ℝ) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (capLayerIdx_strictMono.monotone (by
        show ℓ.val - 1 ≤ ℓ.val; omega))) trialMesh_pos.le
    have hdiff : (fun Y : Fin 39 → FiniteMeasure ℝ =>
        if inCapLayer ℓ Y then F (fun k => trialCellIndex (Y k)) else 0) =
      fun Y =>
        (if belowCap ((capLayerIdx ℓ : ℝ) * (trialMesh : ℝ)) Y
          then F (fun k => trialCellIndex (Y k)) else 0) -
        (if belowCap ((capLayerIdx ⟨ℓ.val - 1, by omega⟩ : ℝ) * (trialMesh : ℝ)) Y
          then F (fun k => trialCellIndex (Y k)) else 0) := by
      ext Y
      by_cases h1 : belowCap ((capLayerIdx ℓ : ℝ) * (trialMesh : ℝ)) Y <;>
        by_cases h0 : belowCap ((capLayerIdx ⟨ℓ.val - 1, by omega⟩ : ℝ) * (trialMesh : ℝ)) Y
      · have hnot : ¬ inCapLayer ℓ Y := fun h => h.2 hpos h0
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot),
          ite_eq_left_of_eq_true _ _ (eq_true h1),
          ite_eq_left_of_eq_true _ _ (eq_true h0), sub_self]
      · have hmem : inCapLayer ℓ Y := ⟨h1, fun _ => h0⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hmem),
          ite_eq_left_of_eq_true _ _ (eq_true h1),
          ite_eq_right_of_eq_false _ _ (eq_false h0), sub_zero]
      · exact (h1 (belowCap_mono hle_cap h0)).elim
      · have hnot : ¬ inCapLayer ℓ Y := fun h => h1 h.1
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot),
          ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_right_of_eq_false _ _ (eq_false h0), sub_self]
    dsimp only [belowCap] at hdiff
    rw [hdiff, integral_sub
      (integrable_pi_trialPhysicalMeasure_cell (capLayerIdx_pos ℓ) (capLayerIdx_le ℓ) F hF)
      (integrable_pi_trialPhysicalMeasure_cell (capLayerIdx_pos ⟨ℓ.val - 1, by omega⟩)
        (capLayerIdx_le ⟨ℓ.val - 1, by omega⟩) F hF)]
    rw [integral_pi_trialPhysicalMeasure_cell (capLayerIdx_pos ℓ) (capLayerIdx_le ℓ) F hF,
      integral_pi_trialPhysicalMeasure_cell (capLayerIdx_pos ⟨ℓ.val - 1, by omega⟩)
        (capLayerIdx_le ⟨ℓ.val - 1, by omega⟩) F hF]
  · simp only [hpos, ↓reduceDIte]
    have hEq : (fun Y : Fin 39 → FiniteMeasure ℝ =>
        if inCapLayer ℓ Y then F (fun k => trialCellIndex (Y k)) else 0) =
      fun Y =>
        if belowCap ((capLayerIdx ℓ : ℝ) * (trialMesh : ℝ)) Y
          then F (fun k => trialCellIndex (Y k)) else 0 := by
      ext Y
      have hiff : inCapLayer ℓ Y ↔ belowCap ((capLayerIdx ℓ : ℝ) * (trialMesh : ℝ)) Y :=
        ⟨fun h => h.1, fun h => ⟨h, fun hp => (hpos hp).elim⟩⟩
      simp [hiff]
    dsimp only [belowCap] at hEq
    rw [hEq, integral_pi_trialPhysicalMeasure_cell (capLayerIdx_pos ℓ) (capLayerIdx_le ℓ) F hF]

/-- Discrete marginal on cap layer `ℓ`. -/
noncomputable def trialMarginalOnLayer (ℓ : Fin 7) (y : Fin 39 → ℕ) : ℝ :=
  (if capLayerIdx ℓ ≤ 68225
    then trialShellMarginal ((68225 : ℝ) * (trialMesh : ℝ)) (fun r => r ≤ 89196) y else 0) +
  (if capLayerIdx ℓ ≤ 49152
    then trialShellMarginal ((49152 : ℝ) * (trialMesh : ℝ)) (fun r => 89196 < r ∧ r ≤ 95598) y else 0) +
  (if capLayerIdx ℓ ≤ 46580
    then trialShellMarginal ((46580 : ℝ) * (trialMesh : ℝ)) (fun r => 95598 < r ∧ r ≤ 98263) y else 0)

def trialBaseMaskOnLayer (ℓ : Fin 7) (r : ℕ) : ℝ :=
  if r ≤ 89524 ∧ capLayerIdx ℓ ≤ trialBaseCapIdx r then 1 else 0

def trialEnlargedMaskOnLayer (ℓ : Fin 7) (r : ℕ) : ℝ :=
  if r ≤ 89914 ∧ capLayerIdx ℓ ≤ trialEnlargedCapIdx r then 1 else 0

def trialFullMaskOnLayer (ℓ : Fin 7) (r : ℕ) : ℝ :=
  if r ≤ 98263 ∧ capLayerIdx ℓ ≤ 68225 then 1 else 0

lemma trialMarginal_eq_onLayer (i : Fin 40) {ℓ : Fin 7} {Y : Fin 39 → FiniteMeasure ℝ}
    (hℓ : inCapLayer ℓ Y) :
    trialMarginal i Y = trialMarginalOnLayer ℓ (fun k => trialCellIndex (Y k)) := by
  rw [trialMarginal_eq_sum_shells]
  unfold trialMarginalOnLayer
  have h68 : belowCap ((68225 : ℝ) * (trialMesh : ℝ)) Y ↔ capLayerIdx ℓ ≤ 68225 :=
    belowCap_iff_of_inCapLayer hℓ ⟨6, rfl⟩
  have h49 : belowCap ((49152 : ℝ) * (trialMesh : ℝ)) Y ↔ capLayerIdx ℓ ≤ 49152 :=
    belowCap_iff_of_inCapLayer hℓ ⟨5, rfl⟩
  have h46 : belowCap ((46580 : ℝ) * (trialMesh : ℝ)) Y ↔ capLayerIdx ℓ ≤ 46580 :=
    belowCap_iff_of_inCapLayer hℓ ⟨4, rfl⟩
  simp only [belowCap] at h68 h49 h46
  simp only [h68, h49, h46]

lemma trialBaseMask_eq_onLayer {ℓ : Fin 7} {Y : Fin 39 → FiniteMeasure ℝ}
    (hℓ : inCapLayer ℓ Y) :
    trialBaseMask Y = trialBaseMaskOnLayer ℓ (∑ k : Fin 39, trialCellIndex (Y k)) := by
  unfold trialBaseMask trialBaseMaskOnLayer
  dsimp only
  set r := ∑ k : Fin 39, trialCellIndex (Y k)
  have hc : ∃ m : Fin 7, capLayerIdx m = trialBaseCapIdx r := by
    unfold trialBaseCapIdx
    split_ifs
    · exact ⟨6, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨0, rfl⟩
  have hiff := belowCap_iff_of_inCapLayer hℓ hc
  simp only [belowCap] at hiff
  unfold trialBaseCapIdx at hiff ⊢
  simp only [hiff]

lemma trialEnlargedMask_eq_onLayer {ℓ : Fin 7} {Y : Fin 39 → FiniteMeasure ℝ}
    (hℓ : inCapLayer ℓ Y) :
    trialEnlargedMask Y = trialEnlargedMaskOnLayer ℓ (∑ k : Fin 39, trialCellIndex (Y k)) := by
  unfold trialEnlargedMask trialEnlargedMaskOnLayer
  dsimp only
  set r := ∑ k : Fin 39, trialCellIndex (Y k)
  have hc : ∃ m : Fin 7, capLayerIdx m = trialEnlargedCapIdx r := by
    unfold trialEnlargedCapIdx
    split_ifs
    · exact ⟨6, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨1, rfl⟩
  have hiff := belowCap_iff_of_inCapLayer hℓ hc
  simp only [belowCap] at hiff
  unfold trialEnlargedCapIdx at hiff ⊢
  simp only [hiff]

lemma trialFullMask_eq_onLayer {ℓ : Fin 7} {Y : Fin 39 → FiniteMeasure ℝ}
    (hℓ : inCapLayer ℓ Y) :
    trialFullMask Y = trialFullMaskOnLayer ℓ (∑ k : Fin 39, trialCellIndex (Y k)) := by
  unfold trialFullMask trialFullMaskOnLayer
  set r := ∑ k : Fin 39, trialCellIndex (Y k)
  have hcap_eq : (trialLargestCap : ℝ) = (68225 : ℝ) * (trialMesh : ℝ) := by
    unfold trialLargestCap; push_cast; rfl
  have hiff : belowCap ((68225 : ℝ) * (trialMesh : ℝ)) Y ↔ capLayerIdx ℓ ≤ 68225 :=
    belowCap_iff_of_inCapLayer hℓ ⟨6, rfl⟩
  simp only [belowCap] at hiff
  rw [hcap_eq]
  simp only [hiff]

/-- Generic layer-sum reduction for any `Fin 39 → FiniteMeasure ℝ` integrand that vanishes outside
`belowCap (68225 * trialMesh)` and equals `F ℓ (trialCellIndex ∘ Y)` on each layer `ℓ`. -/
theorem integral_pi39_eq_sum_layers (G : (Fin 39 → FiniteMeasure ℝ) → ℝ)
    (F : Fin 7 → (Fin 39 → ℕ) → ℝ) (M : ℕ)
    (hzero : ∀ Y, ¬ belowCap ((68225 : ℝ) * (trialMesh : ℝ)) Y → G Y = 0)
    (hon : ∀ (ℓ : Fin 7) (Y : Fin 39 → FiniteMeasure ℝ),
      inCapLayer ℓ Y → G Y = F ℓ (fun k => trialCellIndex (Y k)))
    (hsupp : ∀ (ℓ : Fin 7) (y : Fin 39 → ℕ), (∃ k : Fin 39, M ≤ y k) → F ℓ y = 0) :
    (∫ Y : Fin 39 → FiniteMeasure ℝ, G Y
      ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure)) =
    ∑ ℓ : Fin 7, layerDiscreteSum ℓ M (F ℓ) := by
  have hpoint : ∀ Y : Fin 39 → FiniteMeasure ℝ,
      G Y = ∑ ℓ : Fin 7, if inCapLayer ℓ Y then F ℓ (fun k => trialCellIndex (Y k)) else 0 := by
    intro Y
    by_cases htop : belowCap ((68225 : ℝ) * (trialMesh : ℝ)) Y
    · obtain ⟨ℓ₀, hℓ₀⟩ := exists_inCapLayer_of_belowCap_top htop
      rw [Finset.sum_eq_single ℓ₀]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hℓ₀), hon ℓ₀ Y hℓ₀]
      · intro ℓ _ hne
        have hnot : ¬ inCapLayer ℓ Y := fun h => inCapLayer_disjoint hne h hℓ₀
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      · intro hnot; exact (hnot (Finset.mem_univ ℓ₀)).elim
    · rw [hzero Y htop]
      symm
      refine Finset.sum_eq_zero (fun ℓ _ => ?_)
      have hnot : ¬ inCapLayer ℓ Y := fun h => by
        have hle : (capLayerIdx ℓ : ℝ) * (trialMesh : ℝ) ≤ (68225 : ℝ) * (trialMesh : ℝ) := by
          have hm : capLayerIdx ℓ ≤ 68225 := by fin_cases ℓ <;> simp [capLayerIdx]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) trialMesh_pos.le
        exact htop (belowCap_mono hle h.1)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  simp_rw [hpoint]
  rw [integral_sum_finset _ (fun ℓ _ => integrable_inCapLayer_cell ℓ (F ℓ) (hsupp ℓ))]
  refine Finset.sum_congr rfl (fun ℓ _ => integral_inCapLayer_cell ℓ (F ℓ) (hsupp ℓ))

theorem trialJ0_eq_discrete :
    trialJ0 =
      (40 * ∑ ℓ : Fin 7, layerDiscreteSum ℓ 89525 (fun y =>
        trialBaseMaskOnLayer ℓ (∑ k : Fin 39, y k) * trialMarginalOnLayer ℓ y ^ 2)) /
      trialPhysicalNormalizer := by
  unfold trialJ0
  apply congrArg (· / trialPhysicalNormalizer)
  have hterm : ∀ i : Fin 40,
      (∫ Y : Fin 39 → FiniteMeasure ℝ, trialBaseMask Y * trialMarginal i Y ^ 2
        ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure)) =
      ∑ ℓ : Fin 7, layerDiscreteSum ℓ 89525 (fun y =>
        trialBaseMaskOnLayer ℓ (∑ k : Fin 39, y k) * trialMarginalOnLayer ℓ y ^ 2) := fun i => by
    refine integral_pi39_eq_sum_layers _ _ 89525 ?_ ?_ ?_
    · intro Y hnot
      have hm : trialBaseMask Y = 0 := by
        unfold trialBaseMask
        dsimp only
        have hm_le : trialBaseCapIdx (∑ k : Fin 39, trialCellIndex (Y k)) ≤ 68225 := by
          unfold trialBaseCapIdx; split_ifs <;> omega
        have hcap_le : (trialBaseCapIdx (∑ k : Fin 39, trialCellIndex (Y k)) : ℝ) * (trialMesh : ℝ) ≤
            (68225 : ℝ) * (trialMesh : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hm_le) trialMesh_pos.le
          simpa only [Nat.cast_ofNat] using h1
        have hnot2 : ¬ belowCap ((trialBaseCapIdx (∑ k : Fin 39, trialCellIndex (Y k)) : ℝ) *
            (trialMesh : ℝ)) Y := fun h => hnot (belowCap_mono hcap_le h)
        dsimp only [belowCap, trialBaseCapIdx] at hnot2
        exact ite_eq_right_of_eq_false _ _ (eq_false (fun h => hnot2 h.2))
      rw [hm, zero_mul]
    · intro ℓ Y hℓ
      rw [trialBaseMask_eq_onLayer hℓ, trialMarginal_eq_onLayer i hℓ]
    · intro ℓ y hy
      obtain ⟨k, hk⟩ := hy
      have hge : 89525 ≤ ∑ j : Fin 39, y j :=
        hk.trans (Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
      have hnot : ¬ (∑ j : Fin 39, y j) ≤ 89524 := by omega
      unfold trialBaseMaskOnLayer
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hnot h.1)), zero_mul]
  simp_rw [hterm]
  simp [Finset.sum_const, Finset.card_univ]

theorem trialJPlus_eq_discrete :
    trialJPlus =
      (40 * ∑ ℓ : Fin 7, layerDiscreteSum ℓ 89915 (fun y =>
        trialEnlargedMaskOnLayer ℓ (∑ k : Fin 39, y k) *
          (1 - trialBaseMaskOnLayer ℓ (∑ k : Fin 39, y k)) *
          trialMarginalOnLayer ℓ y ^ 2)) /
      trialPhysicalNormalizer := by
  unfold trialJPlus
  apply congrArg (· / trialPhysicalNormalizer)
  have hterm : ∀ i : Fin 40,
      (∫ Y : Fin 39 → FiniteMeasure ℝ,
        trialEnlargedMask Y * (1 - trialBaseMask Y) * trialMarginal i Y ^ 2
        ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure)) =
      ∑ ℓ : Fin 7, layerDiscreteSum ℓ 89915 (fun y =>
        trialEnlargedMaskOnLayer ℓ (∑ k : Fin 39, y k) *
          (1 - trialBaseMaskOnLayer ℓ (∑ k : Fin 39, y k)) *
          trialMarginalOnLayer ℓ y ^ 2) := fun i => by
    refine integral_pi39_eq_sum_layers _ _ 89915 ?_ ?_ ?_
    · intro Y hnot
      have hm : trialEnlargedMask Y = 0 := by
        unfold trialEnlargedMask
        dsimp only
        have hm_le : trialEnlargedCapIdx (∑ k : Fin 39, trialCellIndex (Y k)) ≤ 68225 := by
          unfold trialEnlargedCapIdx; split_ifs <;> omega
        have hcap_le : (trialEnlargedCapIdx (∑ k : Fin 39, trialCellIndex (Y k)) : ℝ) * (trialMesh : ℝ) ≤
            (68225 : ℝ) * (trialMesh : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hm_le) trialMesh_pos.le
          simpa only [Nat.cast_ofNat] using h1
        have hnot2 : ¬ belowCap ((trialEnlargedCapIdx (∑ k : Fin 39, trialCellIndex (Y k)) : ℝ) *
            (trialMesh : ℝ)) Y := fun h => hnot (belowCap_mono hcap_le h)
        dsimp only [belowCap, trialEnlargedCapIdx] at hnot2
        exact ite_eq_right_of_eq_false _ _ (eq_false (fun h => hnot2 h.2))
      rw [hm, zero_mul, zero_mul]
    · intro ℓ Y hℓ
      rw [trialEnlargedMask_eq_onLayer hℓ, trialBaseMask_eq_onLayer hℓ, trialMarginal_eq_onLayer i hℓ]
    · intro ℓ y hy
      obtain ⟨k, hk⟩ := hy
      have hge : 89915 ≤ ∑ j : Fin 39, y j :=
        hk.trans (Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
      have hnot : ¬ (∑ j : Fin 39, y j) ≤ 89914 := by omega
      unfold trialEnlargedMaskOnLayer
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hnot h.1)), zero_mul, zero_mul]
  simp_rw [hterm]
  simp [Finset.sum_const, Finset.card_univ]

theorem trialJTail_eq_discrete :
    trialJTail =
      (40 * ∑ ℓ : Fin 7, layerDiscreteSum ℓ 98264 (fun y =>
        trialFullMaskOnLayer ℓ (∑ k : Fin 39, y k) *
          (1 - trialEnlargedMaskOnLayer ℓ (∑ k : Fin 39, y k)) *
          trialMarginalOnLayer ℓ y ^ 2)) /
      trialPhysicalNormalizer := by
  unfold trialJTail
  apply congrArg (· / trialPhysicalNormalizer)
  have hterm : ∀ i : Fin 40,
      (∫ Y : Fin 39 → FiniteMeasure ℝ,
        trialFullMask Y * (1 - trialEnlargedMask Y) * trialMarginal i Y ^ 2
        ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure)) =
      ∑ ℓ : Fin 7, layerDiscreteSum ℓ 98264 (fun y =>
        trialFullMaskOnLayer ℓ (∑ k : Fin 39, y k) *
          (1 - trialEnlargedMaskOnLayer ℓ (∑ k : Fin 39, y k)) *
          trialMarginalOnLayer ℓ y ^ 2) := fun i => by
    refine integral_pi39_eq_sum_layers _ _ 98264 ?_ ?_ ?_
    · intro Y hnot
      have hm : trialFullMask Y = 0 := by
        unfold trialFullMask
        have hcap_eq : (trialLargestCap : ℝ) = (68225 : ℝ) * (trialMesh : ℝ) := by
          unfold trialLargestCap; push_cast; rfl
        rw [hcap_eq]
        dsimp only [belowCap] at hnot
        exact ite_eq_right_of_eq_false _ _ (eq_false (fun h => hnot h.2))
      rw [hm, zero_mul, zero_mul]
    · intro ℓ Y hℓ
      rw [trialFullMask_eq_onLayer hℓ, trialEnlargedMask_eq_onLayer hℓ, trialMarginal_eq_onLayer i hℓ]
    · intro ℓ y hy
      obtain ⟨k, hk⟩ := hy
      have hge : 98264 ≤ ∑ j : Fin 39, y j :=
        hk.trans (Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
      have hnot : ¬ (∑ j : Fin 39, y j) ≤ 98263 := by omega
      unfold trialFullMaskOnLayer
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hnot h.1)), zero_mul, zero_mul]
  simp_rw [hterm]
  simp [Finset.sum_const, Finset.card_univ]

end CapLayerReduction


section SymmetricMomentConvolution

/-- Symmetric cell moment of weight sequence `f` on `Fin d` with angular multiset `σ` at total cell `r`. -/
def cellMoment (d : ℕ) (f : ℕ → ℝ) (σ : Multiset ℕ) (r : ℕ) : ℝ :=
  ∑ j : Fin d → Fin (r + 1),
    if (∑ i : Fin d, (j i).val) = r then
      (∏ i : Fin d, f (j i).val) * trialAngularCell σ (fun i => (j i).val)
    else 0

/-- Iterated 1D discrete convolution with marked coordinate powers `blocks`. -/
def blockConv (d : ℕ) (f : ℕ → ℝ) : List ℕ → ℕ → ℝ
  | [], r => discreteConvPow f d r
  | e :: rest, r =>
      if d = 0 then 0
      else discreteConv (fun j => f j * (trialCellMidpoint j : ℝ) ^ e)
        (blockConv (d - 1) f rest) r

/-- Generalized block moment: product of `f (j i)`, marked powers `blocks` on the first
`blocks.length` coordinates, and remaining symmetric angular monomial `L`. -/
def blockMoment (d : ℕ) (f : ℕ → ℝ) (blocks : List ℕ) (L : List ℕ) (r : ℕ) : ℝ :=
  ∑ j : Fin d → Fin (r + 1),
    if (∑ i : Fin d, (j i).val) = r then
      (∏ i : Fin d, f (j i).val) *
      (∏ m : Fin blocks.length,
        (trialCellMidpoint (if h : m.val < d then (j ⟨m.val, h⟩).val else 0) : ℝ) ^ (blocks.get m)) *
      trialAngularCell (L : Multiset ℕ) (fun i => (j i).val)
    else 0

/-- Recursive combinatorial expansion of `blocks` + remaining symmetric exponents `L` into
weighted block-power lists. -/
def expandFrom (d : ℕ) : List ℕ → List ℕ → List (ℝ × List ℕ)
  | blocks, [] => [(1, blocks)]
  | blocks, e :: rest =>
      (if blocks.length < d then
        (expandFrom d (e :: blocks) rest).map (fun p => ((d - blocks.length : ℝ) * p.1, p.2))
      else []) ++
      (List.finRange blocks.length).flatMap (fun idx =>
        expandFrom d (blocks.set idx.val (blocks.get idx + e)) rest)

/-- Combinatorial expansion of a list of angular exponents starting from empty `blocks`. -/
def expandSignature (d : ℕ) (L : List ℕ) : List (ℝ × List ℕ) :=
  expandFrom d [] L

private lemma blockConv_eq_multiConv (d : ℕ) (f : ℕ → ℝ) (blocks : List ℕ)
    (hbl : blocks.length ≤ d) (r : ℕ) :
    blockConv d f blocks r =
      multiConv (fun i : Fin d =>
        if h : i.val < blocks.length then
          fun j => f j * (trialCellMidpoint j : ℝ) ^ (blocks.get ⟨i.val, h⟩)
        else f) r := by
  induction blocks generalizing d r with
  | nil =>
    simp only [blockConv, List.length_nil, Nat.not_lt_zero, ↓reduceDIte]
    exact (multiConv_const d f r).symm
  | cons e rest ih =>
    cases d with
    | zero => simp at hbl
    | succ n =>
      have hbl' : rest.length ≤ n := by simpa using hbl
      simp only [blockConv, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, multiConv]
      unfold discreteConv
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have h0 : (if h : (0 : Fin (n + 1)).val < (e :: rest).length then
          fun j => f j * (trialCellMidpoint j : ℝ) ^ ((e :: rest).get ⟨(0 : Fin (n + 1)).val, h⟩)
        else f) k = f k * (trialCellMidpoint k : ℝ) ^ e := by simp
      rw [h0]
      congr 1
      rw [ih n hbl' (r - k)]
      congr 1
      ext i j
      by_cases hi : i.val < rest.length
      · simp [hi]
      · simp [hi]

private lemma blockMoment_nil (d : ℕ) (f : ℕ → ℝ) (blocks : List ℕ)
    (hbl : blocks.length ≤ d) (r : ℕ) :
    blockMoment d f blocks [] r = blockConv d f blocks r := by
  rw [blockConv_eq_multiConv d f blocks hbl r, ← sum_prod_eq_multiConv]
  unfold blockMoment
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hsum : (∑ i : Fin d, (j i).val) = r
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hsum), ite_eq_left_of_eq_true _ _ (eq_true hsum)]
    have hnil : trialAngularCell (([] : List ℕ) : Multiset ℕ) (fun i => (j i).val) = 1 := by
      simp [trialAngularCell, angularMonomial]
    rw [hnil, mul_one]
    have hsplit : (∏ i : Fin d,
        (if h : i.val < blocks.length then
          fun v => f v * (trialCellMidpoint v : ℝ) ^ (blocks.get ⟨i.val, h⟩)
        else f) (j i).val) =
      (∏ i : Fin d, f (j i).val) *
        ∏ i : Fin d,
          (if h : i.val < blocks.length then
            (trialCellMidpoint (j i).val : ℝ) ^ (blocks.get ⟨i.val, h⟩)
          else 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      by_cases hi : i.val < blocks.length <;> simp [hi]
    rw [hsplit]
    congr 1
    let emb : Fin blocks.length ↪ Fin d :=
      { toFun := fun m => ⟨m.val, lt_of_lt_of_le m.isLt hbl⟩
        inj' := fun m₁ m₂ h => Fin.ext (by simpa using congrArg Fin.val h) }
    refine Finset.prod_of_injOn emb (fun _ _ _ _ h => emb.injective h)
      (fun _ _ => Finset.mem_univ _) (fun i _ hnot => ?_) (fun m _ => ?_)
    · simp only [Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and, not_exists] at hnot
      have hge : ¬ i.val < blocks.length := fun hlt => hnot ⟨i.val, hlt⟩ (Fin.ext rfl)
      simp [hge]
    · have hm : m.val < d := lt_of_lt_of_le m.isLt hbl
      change (trialCellMidpoint (if h : m.val < d then (j ⟨m.val, h⟩).val else 0) : ℝ) ^
          (blocks.get m) =
        if h : m.val < blocks.length then
          (trialCellMidpoint (j ⟨m.val, hm⟩).val : ℝ) ^ (blocks.get ⟨m.val, h⟩)
        else 1
      simp [m.isLt, hm]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hsum), ite_eq_right_of_eq_false _ _ (eq_false hsum)]

private lemma trialAngularCell_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (L : Multiset ℕ) (j : Fin d → ℕ) :
    trialAngularCell L (fun i => j (σ i)) = trialAngularCell L j := by
  unfold trialAngularCell angularMonomial
  congr 1
  refine Multiset.map_congr rfl (fun e _ => ?_)
  exact Fintype.sum_equiv σ (fun i => (trialCellMidpoint (j (σ i)) : ℝ) ^ e)
    (fun i => (trialCellMidpoint (j i) : ℝ) ^ e) (fun _ => rfl)

private lemma list_sum_map_mul_left {α : Type*} (l : List α) (c : ℝ) (g : α → ℝ) :
    (l.map (fun x => c * g x)).sum = c * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma list_sum_flatMap_eq {α β : Type*} (l : List α) (h : α → List β) (g : β → ℝ) :
    ((l.flatMap h).map g).sum = (l.map (fun a => ((h a).map g).sum)).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private lemma blockMoment_cons (d : ℕ) (f : ℕ → ℝ) (blocks : List ℕ)
    (hbl : blocks.length ≤ d) (e : ℕ) (rest : List ℕ) (r : ℕ) :
    blockMoment d f blocks (e :: rest) r =
      (if blocks.length < d then (d - blocks.length : ℝ) * blockMoment d f (e :: blocks) rest r else 0) +
      ((List.finRange blocks.length).map (fun idx =>
        blockMoment d f (blocks.set idx.val (blocks.get idx + e)) rest r)).sum := by
  unfold blockMoment
  have hfactor : ∀ j : Fin d → Fin (r + 1),
      trialAngularCell ((e :: rest : List ℕ) : Multiset ℕ) (fun i => (j i).val) =
      (∑ i : Fin d, (trialCellMidpoint (j i).val : ℝ) ^ e) *
        trialAngularCell (rest : Multiset ℕ) (fun i => (j i).val) := fun j => by
    have hcons : ((e :: rest : List ℕ) : Multiset ℕ) = e ::ₘ (rest : Multiset ℕ) := rfl
    rw [hcons]
    unfold trialAngularCell angularMonomial
    rw [Multiset.map_cons, Multiset.prod_cons]
  have hswap :
      (∑ j : Fin d → Fin (r + 1),
        if (∑ k : Fin d, (j k).val) = r then
          (∏ k : Fin d, f (j k).val) *
          (∏ m : Fin blocks.length,
            (trialCellMidpoint (if h : m.val < d then (j ⟨m.val, h⟩).val else 0) : ℝ) ^ (blocks.get m)) *
          trialAngularCell ((e :: rest : List ℕ) : Multiset ℕ) (fun i => (j i).val)
        else 0) =
      ∑ i : Fin d,
        ∑ j : Fin d → Fin (r + 1),
          if (∑ k : Fin d, (j k).val) = r then
            (∏ k : Fin d, f (j k).val) *
            (∏ m : Fin blocks.length,
              (trialCellMidpoint (if h : m.val < d then (j ⟨m.val, h⟩).val else 0) : ℝ) ^ (blocks.get m)) *
            (trialCellMidpoint (j i).val : ℝ) ^ e *
            trialAngularCell (rest : Multiset ℕ) (fun k => (j k).val)
          else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hsum : (∑ k : Fin d, (j k).val) = r
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hsum), hfactor j]
      simp only [hsum, ↓reduceIte]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    · simp [hsum]
  rw [hswap]
  have hsplit_i :
      (∑ i : Fin d,
        ∑ j : Fin d → Fin (r + 1),
          if (∑ k : Fin d, (j k).val) = r then
            (∏ k : Fin d, f (j k).val) *
            (∏ m : Fin blocks.length,
              (trialCellMidpoint (if h : m.val < d then (j ⟨m.val, h⟩).val else 0) : ℝ) ^ (blocks.get m)) *
            (trialCellMidpoint (j i).val : ℝ) ^ e *
            trialAngularCell (rest : Multiset ℕ) (fun k => (j k).val)
          else 0) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin d => blocks.length ≤ i.val),
        ∑ j : Fin d → Fin (r + 1),
          if (∑ k : Fin d, (j k).val) = r then
            (∏ k : Fin d, f (j k).val) *
            (∏ m : Fin blocks.length,
              (trialCellMidpoint (if h : m.val < d then (j ⟨m.val, h⟩).val else 0) : ℝ) ^ (blocks.get m)) *
            (trialCellMidpoint (j i).val : ℝ) ^ e *
            trialAngularCell (rest : Multiset ℕ) (fun k => (j k).val)
          else 0) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < blocks.length),
        ∑ j : Fin d → Fin (r + 1),
          if (∑ k : Fin d, (j k).val) = r then
            (∏ k : Fin d, f (j k).val) *
            (∏ m : Fin blocks.length,
              (trialCellMidpoint (if h : m.val < d then (j ⟨m.val, h⟩).val else 0) : ℝ) ^ (blocks.get m)) *
            (trialCellMidpoint (j i).val : ℝ) ^ e *
            trialAngularCell (rest : Multiset ℕ) (fun k => (j k).val)
          else 0) := by
    have hfa := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin d => blocks.length ≤ i.val) (fun i =>
        ∑ j : Fin d → Fin (r + 1),
          if (∑ k : Fin d, (j k).val) = r then
            (∏ k : Fin d, f (j k).val) *
            (∏ m : Fin blocks.length,
              (trialCellMidpoint (if h : m.val < d then (j ⟨m.val, h⟩).val else 0) : ℝ) ^ (blocks.get m)) *
            (trialCellMidpoint (j i).val : ℝ) ^ e *
            trialAngularCell (rest : Multiset ℕ) (fun k => (j k).val)
          else 0)).symm
    refine hfa.trans ?_
    congr 1
    refine Finset.sum_congr (by ext i; simp [not_le]) (fun _ _ => rfl)
  rw [hsplit_i]
  congr 1
  · -- Unmarked coordinates: each equals `blockMoment d f (e :: blocks) rest r` by permutation symmetry
    by_cases hlt : blocks.length < d
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
      have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin d => blocks.length ≤ i.val),
          (∑ j : Fin d → Fin (r + 1),
            if (∑ k : Fin d, (j k).val) = r then
              (∏ k : Fin d, f (j k).val) *
              (∏ m : Fin blocks.length,
                (trialCellMidpoint (if h : m.val < d then (j ⟨m.val, h⟩).val else 0) : ℝ) ^ (blocks.get m)) *
              (trialCellMidpoint (j i).val : ℝ) ^ e *
              trialAngularCell (rest : Multiset ℕ) (fun k => (j k).val)
            else 0) =
          ∑ j : Fin d → Fin (r + 1),
            if (∑ k : Fin d, (j k).val) = r then
              (∏ k : Fin d, f (j k).val) *
              (∏ m : Fin (e :: blocks).length,
                (trialCellMidpoint (if h : m.val < d then (j ⟨m.val, h⟩).val else 0) : ℝ) ^
                  ((e :: blocks).get m)) *
              trialAngularCell (rest : Multiset ℕ) (fun k => (j k).val)
            else 0 := fun i hi => by
        have hi_ge : blocks.length ≤ i.val := (Finset.mem_filter.mp hi).2
        let fPerm : Fin d → Fin d := fun k =>
          if k.val = 0 then i
          else if k.val ≤ i.val then ⟨k.val - 1, by have := k.isLt; omega⟩
          else k
        let gPerm : Fin d → Fin d := fun k =>
          if k = i then ⟨0, by have := i.isLt; omega⟩
          else if hk : k.val < i.val then ⟨k.val + 1, by have := i.isLt; omega⟩
          else k
        let σ : Equiv.Perm (Fin d) :=
          { toFun := fPerm
            invFun := gPerm
            left_inv := fun k => by
              ext
              dsimp only [fPerm, gPerm]
              by_cases h0 : k.val = 0
              · simp [h0]
              · by_cases h2 : k.val ≤ i.val
                · have hne : (⟨k.val - 1, by omega⟩ : Fin d) ≠ i := by
                    intro heq; have := congrArg Fin.val heq; dsimp at this; omega
                  have hlti : k.val - 1 < i.val := by omega
                  simp [h0, h2, hne, hlti]; omega
                · have hne : k ≠ i := fun heq => h2 (heq ▸ le_rfl)
                  have hnotlt : ¬ k.val < i.val := by omega
                  simp [h0, h2, hne, hnotlt]
            right_inv := fun k => by
              ext
              dsimp only [fPerm, gPerm]
              by_cases hki : k = i
              · subst hki; simp
              · by_cases hlti : k.val < i.val
                · have hne0 : k.val + 1 ≠ 0 := by omega
                  have h2 : k.val + 1 ≤ i.val := by omega
                  simp [hki, hlti, h2]
                · have hne0 : k.val ≠ 0 := fun h0 => hlti (by omega)
                  have hnot2 : ¬ k.val ≤ i.val := fun hle => hki (Fin.ext (by omega))
                  simp [hki, hlti, hne0, hnot2] }
        let eJ : (Fin d → Fin (r + 1)) ≃ (Fin d → Fin (r + 1)) :=
          { toFun := fun j k => j (σ k)
            invFun := fun j k => j (σ.symm k)
            left_inv := fun j => by ext k; simp
            right_inv := fun j => by ext k; simp }
        refine Fintype.sum_equiv eJ _ _ (fun j => ?_)
        have hsum : (∑ k : Fin d, (j k).val) = ∑ k : Fin d, (eJ j k).val :=
          (Fintype.sum_equiv σ (fun k => (j (σ k)).val) (fun k => (j k).val) (fun _ => rfl)).symm
        by_cases hs : (∑ k : Fin d, (j k).val) = r
        · have hs' : (∑ k : Fin d, (eJ j k).val) = r := hsum ▸ hs
          rw [ite_eq_left_of_eq_true _ _ (eq_true hs), ite_eq_left_of_eq_true _ _ (eq_true hs')]
          have hprod_f : (∏ k : Fin d, f (j k).val) = ∏ k : Fin d, f (eJ j k).val :=
            (Fintype.prod_equiv σ (fun k => f (j (σ k)).val) (fun k => f (j k).val) (fun _ => rfl)).symm
          have hang : trialAngularCell (rest : Multiset ℕ) (fun k => (j k).val) =
              trialAngularCell (rest : Multiset ℕ) (fun k => (eJ j k).val) :=
            (trialAngularCell_perm σ (rest : Multiset ℕ) (fun k => (j k).val)).symm
          have hprod_b :
              (∏ m : Fin blocks.length,
                (trialCellMidpoint (if h : m.val < d then (j ⟨m.val, h⟩).val else 0) : ℝ) ^ (blocks.get m)) *
              (trialCellMidpoint (j i).val : ℝ) ^ e =
              ∏ m : Fin (e :: blocks).length,
                (trialCellMidpoint (if h : m.val < d then (eJ j ⟨m.val, h⟩).val else 0) : ℝ) ^
                  ((e :: blocks).get m) := by
            have hlen : (e :: blocks).length = blocks.length + 1 := rfl
            rw [mul_comm]
            have hfin := Fin.prod_univ_succ (n := blocks.length)
              (fun m : Fin (blocks.length + 1) =>
                (trialCellMidpoint (if h : m.val < d then (eJ j ⟨m.val, h⟩).val else 0) : ℝ) ^
                  ((e :: blocks).get m))
            change _ = ∏ m : Fin (blocks.length + 1), (trialCellMidpoint (if h : m.val < d then (eJ j ⟨m.val, h⟩).val else 0) : ℝ) ^ ((e :: blocks).get m)
            rw [hfin]
            congr 1
            · have h0d : (0 : ℕ) < d := by omega
              have hσ0 : σ ⟨0, h0d⟩ = i := by simp [σ, fPerm]
              simp [eJ, h0d, hσ0]
            · refine Finset.prod_congr rfl (fun m _ => ?_)
              have hmd : m.val < d := lt_of_lt_of_le m.isLt hbl
              have hmsd : m.val + 1 < d := by have := m.isLt; omega
              have hms_le : m.val + 1 ≤ i.val := by have := m.isLt; omega
              have hσm : σ ⟨m.val + 1, hmsd⟩ = ⟨m.val, hmd⟩ := by
                have hfin_le : (⟨m.val + 1, hmsd⟩ : Fin d) ≤ i := hms_le
                ext; simp [σ, fPerm, hfin_le]
              simp only [Fin.val_succ, hmd, hmsd, ↓reduceDIte, eJ, Equiv.coe_fn_mk, hσm]
              rfl
          rw [hprod_f, hang, mul_assoc (∏ k : Fin d, f (eJ j k).val), hprod_b]
        · have hs' : (∑ k : Fin d, (eJ j k).val) ≠ r := fun h => hs (hsum.trans h)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hs')]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard : (Finset.univ.filter (fun i : Fin d => blocks.length ≤ i.val)).card = d - blocks.length := by
        have hcomp : (Finset.univ.filter (fun i : Fin d => i.val < blocks.length)).card = blocks.length := by
          have hbij : Finset.univ.filter (fun i : Fin d => i.val < blocks.length) =
              Finset.univ.map ⟨fun m : Fin blocks.length => ⟨m.val, lt_of_lt_of_le m.isLt hbl⟩,
                fun m₁ m₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
            constructor
            · intro h; exact ⟨⟨i.val, h⟩, Fin.ext rfl⟩
            · rintro ⟨m, rfl⟩; exact m.isLt
          rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
          (p := fun i : Fin d => i.val < blocks.length)
        rw [Finset.card_univ, Fintype.card_fin, hcomp] at hadd
        have heq_f : Finset.univ.filter (fun i : Fin d => blocks.length ≤ i.val) =
            Finset.univ.filter (fun i : Fin d => ¬ i.val < blocks.length) := by
          ext i; simp [not_lt]
        rw [heq_f]; omega
      rw [hcard, Nat.cast_sub hbl]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hi_ge : blocks.length ≤ i.val := (Finset.mem_filter.mp hi).2
      omega
  · -- Marked coordinates: `i.val < blocks.length`
    have hbij : Finset.univ.filter (fun i : Fin d => i.val < blocks.length) =
        Finset.univ.map ⟨fun m : Fin blocks.length => ⟨m.val, lt_of_lt_of_le m.isLt hbl⟩,
          fun m₁ m₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro h; exact ⟨⟨i.val, h⟩, Fin.ext rfl⟩
      · rintro ⟨m, rfl⟩; exact m.isLt
    rw [hbij, Finset.sum_map, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl (fun idx _ => ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hsum : (∑ k : Fin d, (j k).val) = r
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hsum), ite_eq_left_of_eq_true _ _ (eq_true hsum)]
      congr 1
      rw [mul_assoc]
      congr 1
      have hlen : (blocks.set idx.val (blocks.get idx + e)).length = blocks.length := List.length_set
      let eIdx : Fin blocks.length ≃ Fin (blocks.set idx.val (blocks.get idx + e)).length :=
        finCongr hlen.symm
      rw [← Fintype.prod_equiv eIdx _ _ (fun m => rfl)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
      have hidx_get : (blocks.set idx.val (blocks.get idx + e)).get (eIdx idx) = blocks.get idx + e := by
        simp [eIdx, List.get_eq_getElem, List.getElem_set_self]
      have hidx_lt : idx.val < d := lt_of_lt_of_le idx.isLt hbl
      have herase : ∏ m ∈ Finset.univ.erase idx,
            (trialCellMidpoint (if h : m.val < d then (j ⟨m.val, h⟩).val else 0) : ℝ) ^ (blocks.get m) =
          ∏ m ∈ Finset.univ.erase idx,
            (trialCellMidpoint (if h : (eIdx m).val < d then (j ⟨(eIdx m).val, h⟩).val else 0) : ℝ) ^
              ((blocks.set idx.val (blocks.get idx + e)).get (eIdx m)) := by
        refine Finset.prod_congr rfl (fun m hm => ?_)
        have hne : m.val ≠ idx.val := fun h => (Finset.mem_erase.mp hm).1 (Fin.ext h)
        have hget_ne : (blocks.set idx.val (blocks.get idx + e)).get (eIdx m) = blocks.get m := by
          simp [eIdx, List.get_eq_getElem, List.getElem_set_ne (Ne.symm hne)]
        rw [hget_ne]; rfl
      rw [herase, hidx_get, pow_add]
      have hval_e : (eIdx idx).val = idx.val := rfl
      simp only [hval_e, hidx_lt, ↓reduceDIte]
      change ((trialCellMidpoint (j ⟨idx.val, hidx_lt⟩).val : ℝ) ^ blocks.get idx * _) *
          (trialCellMidpoint (j ⟨idx.val, hidx_lt⟩).val : ℝ) ^ e =
        (trialCellMidpoint (j ⟨idx.val, hidx_lt⟩).val : ℝ) ^ blocks.get idx *
          (trialCellMidpoint (j ⟨idx.val, hidx_lt⟩).val : ℝ) ^ e * _
      ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hsum), ite_eq_right_of_eq_false _ _ (eq_false hsum)]

theorem blockMoment_eq_sum_blockConv (d : ℕ) (f : ℕ → ℝ) (L : List ℕ) :
    ∀ (blocks : List ℕ), blocks.length ≤ d → ∀ r : ℕ,
      blockMoment d f blocks L r =
        ((expandFrom d blocks L).map (fun p => p.1 * blockConv d f p.2 r)).sum := by
  induction L with
  | nil =>
    intro blocks hbl r
    simp only [expandFrom, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    exact blockMoment_nil d f blocks hbl r
  | cons e rest ih =>
    intro blocks hbl r
    rw [blockMoment_cons d f blocks hbl e rest r]
    simp only [expandFrom, List.map_append, List.sum_append]
    congr 1
    · by_cases hlt : blocks.length < d
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        have hbl1 : (e :: blocks).length ≤ d := by simp; omega
        rw [ih (e :: blocks) hbl1 r, List.map_map]
        have hmul : (expandFrom d (e :: blocks) rest).map
            ((fun p : ℝ × List ℕ => p.1 * blockConv d f p.2 r) ∘
              (fun p : ℝ × List ℕ => ((d - blocks.length : ℝ) * p.1, p.2))) =
            (expandFrom d (e :: blocks) rest).map
              (fun p => (d - blocks.length : ℝ) * (p.1 * blockConv d f p.2 r)) := by
          refine List.map_congr_left (fun p _ => ?_)
          dsimp only [Function.comp_apply]; ring
        rw [hmul, list_sum_map_mul_left]
      · simp [hlt]
    · rw [list_sum_flatMap_eq]
      congr 1
      refine List.map_congr_left (fun idx _ => ?_)
      have hbl_set : (blocks.set idx.val (blocks.get idx + e)).length ≤ d := by
        simpa [List.length_set] using hbl
      exact ih (blocks.set idx.val (blocks.get idx + e)) hbl_set r

theorem cellMoment_eq_sum_blockConv (d : ℕ) (f : ℕ → ℝ) (L : List ℕ) (r : ℕ) :
    cellMoment d f (L : Multiset ℕ) r =
      ((expandSignature d L).map (fun p => p.1 * blockConv d f p.2 r)).sum := by
  have hcm : cellMoment d f (L : Multiset ℕ) r = blockMoment d f [] L r := by
    unfold cellMoment blockMoment
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp
  rw [hcm]
  exact blockMoment_eq_sum_blockConv d f L [] (Nat.zero_le d) r

end SymmetricMomentConvolution


section SourceCoverReduction

lemma integral_le_of_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {B : ℝ} (hf : ∀ x, 0 ≤ f x) (hB : 0 ≤ B)
    (hle : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal B) :
    ∫ x, f x ∂μ ≤ B := by
  by_cases hmeas : AEStronglyMeasurable f μ
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf) hmeas]
    exact ENNReal.toReal_le_of_le_ofReal hB hle
  · rw [integral_undef (fun hi => hmeas hi.aestronglyMeasurable)]
    exact hB

private lemma finiteMeasure_mass_add (X Y : FiniteMeasure ℝ) :
    ((X + Y).mass : ℝ) = (X.mass : ℝ) + (Y.mass : ℝ) := by
  change (((X + Y : FiniteMeasure ℝ) : Measure ℝ) Set.univ).toReal =
    ((X : Measure ℝ) Set.univ).toReal + ((Y : Measure ℝ) Set.univ).toReal
  rw [FiniteMeasure.toMeasure_add, add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

private lemma weightedEmpirical_mass_real {n : ℕ} {u : Fin n → ℝ} (hu : ∀ k, 0 < u k) :
    ((weightedEmpirical n u).mass : ℝ) = ∑ k : Fin n, u k := by
  change ((weightedEmpirical n u : Measure ℝ) Set.univ).toReal = _
  have hto : (weightedEmpirical n u : Measure ℝ) Set.univ = ∑ k : Fin n, ENNReal.ofReal (u k) := by
    unfold weightedEmpirical
    rw [FiniteMeasure.toMeasure_sum, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    change (ENNReal.ofReal (u k) • Measure.dirac (u k)) Set.univ = ENNReal.ofReal (u k)
    simp [smul_apply]
  rw [hto, ← ENNReal.ofReal_sum_of_nonneg (fun k _ => (hu k).le),
    ENNReal.toReal_ofReal (Finset.sum_nonneg (fun k _ => (hu k).le))]

lemma finitePoissonLaw_ae_supported (μ : FiniteMeasure ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    (hμ : (μ : Measure ℝ) sᶜ = 0) :
    ∀ᵐ (X : FiniteMeasure ℝ) ∂(finitePoissonLaw μ), (X : Measure ℝ) sᶜ = 0 := by
  have hmeas_eval : Measurable (fun X : FiniteMeasure ℝ => (X : Measure ℝ) sᶜ) :=
    ((Measure.measurable_coe hs.compl).comp measurable_subtype_coe)
  have hzero : ∫⁻ X, (X : Measure ℝ) sᶜ ∂(finitePoissonLaw μ) = 0 := by
    rw [finitePoissonLaw_lintegral_unnormalized μ _ hmeas_eval]
    have htsum : ∀ n : ℕ,
        ∫⁻ x : Fin n → ℝ, (weightedEmpirical n x : Measure ℝ) sᶜ
          ∂(Measure.pi (fun _ : Fin n => (μ : Measure ℝ))) = 0 := by
      intro n
      have hterm : ∀ x : Fin n → ℝ,
          (weightedEmpirical n x : Measure ℝ) sᶜ =
            ∑ i : Fin n, (weightedAtom (x i) : Measure ℝ) sᶜ := by
        intro x
        unfold weightedEmpirical
        rw [FiniteMeasure.toMeasure_sum, ← Measure.sum_fintype, Measure.sum_apply _ hs.compl, tsum_fintype]
        rfl
      simp_rw [hterm]
      rw [lintegral_finset_sum_ennreal Finset.univ
        (fun (i : Fin n) (x : Fin n → ℝ) => (weightedAtom (x i) : Measure ℝ) sᶜ) (fun i _ =>
        ((Measure.measurable_coe hs.compl).comp measurable_subtype_coe).comp
          (measurable_weightedAtom.comp (measurable_pi_apply i)))]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hconst : ∀ x : Fin n → ℝ,
          (weightedAtom (x i) : Measure ℝ) sᶜ =
            sᶜ.indicator (fun u => ENNReal.ofReal u) (x i) := by
        intro x
        unfold weightedAtom
        change (ENNReal.ofReal (x i) • Measure.dirac (x i)) sᶜ = _
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs.compl]
        by_cases hx : x i ∈ sᶜ <;> simp [hx]
      simp_rw [hconst]
      have hnull : (fun x : Fin n → ℝ => sᶜ.indicator (fun u => ENNReal.ofReal u) (x i)) =ᵐ[
          Measure.pi (fun _ : Fin n => (μ : Measure ℝ))] 0 := by
        have hae : ∀ᵐ u ∂(μ : Measure ℝ), u ∈ s := by
          rw [ae_iff]; simpa [Set.compl_def] using hμ
        filter_upwards [ae_pi_of_ae (μ : Measure ℝ) hae hs n] with x hx
        have hnot : x i ∉ sᶜ := fun h => h (hx i)
        simp [hnot]
      rw [lintegral_congr_ae hnull]; exact lintegral_zero
    simp [htsum]
  filter_upwards [(lintegral_eq_zero_iff hmeas_eval).mp hzero] with X hX
  exact hX

lemma unweightedCount_apply_zero_of_measure_zero {X : FiniteMeasure ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hX : (X : Measure ℝ) s = 0) :
    unweightedCount X s = 0 := by
  unfold unweightedCount
  rw [withDensity_apply _ hs, Measure.restrict_restrict hs]
  have hsub : (X : Measure ℝ) (s ∩ Set.Ioi (0 : ℝ)) = 0 :=
    measure_mono_null Set.inter_subset_left hX
  rw [Measure.restrict_eq_zero.mpr hsub, lintegral_zero_measure]

lemma fragmentLaw_ae_supported_Ioc {a : ℝ} (_ha : 0 < a) :
    ∀ᵐ (X : FiniteMeasure ℝ) ∂(fragmentLaw a), (X : Measure ℝ) (Set.Ioc (0 : ℝ) a)ᶜ = 0 := by
  have hmeas_eval : Measurable (fun X : FiniteMeasure ℝ => (X : Measure ℝ) (Set.Ioc (0 : ℝ) a)ᶜ) :=
    ((Measure.measurable_coe measurableSet_Ioc.compl).comp measurable_subtype_coe)
  have hzero : ∫⁻ X, (X : Measure ℝ) (Set.Ioc (0 : ℝ) a)ᶜ ∂(fragmentLaw a) = 0 := by
    unfold fragmentLaw
    rw [lintegral_map hmeas_eval measurable_finiteFragments]
    have hae_k : ∀ k : ℤ, ∀ᵐ (Y : FiniteMeasure ℝ) ∂(finitePoissonLaw (cappedDyadicIntensity a k)),
        (Y : Measure ℝ) (Set.Ioc (0 : ℝ) a)ᶜ = 0 := by
      intro k
      refine finitePoissonLaw_ae_supported _ measurableSet_Ioc ?_
      rw [cappedDyadicIntensity_toMeasure, Measure.restrict_apply measurableSet_Ioc.compl,
        withDensity_apply _ (measurableSet_Ioc.compl.inter measurableSet_Ioc),
        Measure.restrict_restrict (measurableSet_Ioc.compl.inter measurableSet_Ioc)]
      have hdisj : (Set.Ioc (0 : ℝ) a)ᶜ ∩ Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ∩ Set.Ioc (0 : ℝ) a = ∅ := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, _⟩, h2⟩; exact h1 h2
      rw [hdisj, Measure.restrict_empty, lintegral_zero_measure]
    have hae_all : ∀ᵐ ω ∂(Measure.infinitePi (fun k : ℤ => finitePoissonLaw (cappedDyadicIntensity a k))),
        ∀ k : ℤ, (ω k : Measure ℝ) (Set.Ioc (0 : ℝ) a)ᶜ = 0 := by
      rw [ae_all_iff]
      intro k
      have hmp : MeasurePreserving (Function.eval k)
          (Measure.infinitePi (fun j : ℤ => finitePoissonLaw (cappedDyadicIntensity a j)))
          (finitePoissonLaw (cappedDyadicIntensity a k)) :=
        measurePreserving_eval_infinitePi _ k
      exact hmp.quasiMeasurePreserving.ae (hae_k k)
    have hnull : (fun ω => (finiteFragments ω : Measure ℝ) (Set.Ioc (0 : ℝ) a)ᶜ) =ᵐ[
        Measure.infinitePi (fun k : ℤ => finitePoissonLaw (cappedDyadicIntensity a k))] 0 := by
      filter_upwards [hae_all] with ω hω
      by_cases hfin : IsFiniteMeasure (Measure.sum (fun k : ℤ => (ω k : Measure ℝ)))
      · have hsum_to : (finiteFragments ω : Measure ℝ) = Measure.sum (fun k : ℤ => (ω k : Measure ℝ)) := by
          unfold finiteFragments
          simp [hfin]
        rw [hsum_to, Measure.sum_apply _ measurableSet_Ioc.compl]
        simp [hω]
      · unfold finiteFragments
        simp [hfin]
    rw [lintegral_congr_ae hnull]; exact lintegral_zero
  filter_upwards [(lintegral_eq_zero_iff hmeas_eval).mp hzero] with X hX
  exact hX

lemma logIntensity_mass {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    ((logIntensity a c).mass : ℝ) = Real.log (c / a) := by
  have hto : ((logIntensity a c).mass : ℝ) = ((logIntensity a c : Measure ℝ) Set.univ).toReal := rfl
  rw [hto, logIntensity_toMeasure ha, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hint : IntegrableOn (fun u : ℝ => 1 / u) (Set.Ioc a c) volume := by
    have hcont : ContinuousOn (fun u : ℝ => 1 / u) (Set.Icc a c) := by
      intro u hu
      exact (continuousAt_const.div continuousAt_id (ne_of_gt (ha.trans_le hu.1))).continuousWithinAt
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hnn : ∀ u ∈ Set.Ioc a c, 0 ≤ 1 / u := fun u hu => by positivity [ha.trans hu.1]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu; exact hnn u hu)]
  rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc hnn)]
  rw [← intervalIntegral.integral_of_le hac]
  simp_rw [one_div]
  exact integral_inv_of_pos ha (ha.trans_le hac)

lemma trialPhysicalMeasure_mecke_one {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ (trialLargestCap : ℝ))
    (F : FiniteMeasure ℝ → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0},
        (∫⁻ q in Set.Ioc a b, F X q ∂(unweightedCount X)) ∂trialPhysicalMeasure =
      ∫⁻ q in Set.Ioc a b, ENNReal.ofReal q⁻¹ *
        ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0},
          F (X + weightedAtom q) q ∂trialPhysicalMeasure := by
  have hc0 : 0 < c := ha.trans_le (hab.trans hbc)
  have hrest := trialPhysicalMeasure_restrict_Ioi_eq_zero hc0 hc
  rw [hrest, lintegral_smul_measure]
  have hrhs_smul : ∀ q : ℝ,
      ENNReal.ofReal q⁻¹ *
        ∫⁻ X, F (X + weightedAtom q) q
          ∂(ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * c) • fragmentLaw c) =
      ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * c) *
        (ENNReal.ofReal q⁻¹ * ∫⁻ X, F (X + weightedAtom q) q ∂(fragmentLaw c)) := by
    intro q
    rw [lintegral_smul_measure]
    ring
  simp_rw [hrhs_smul]
  have hmeas_inner : Measurable (fun q : ℝ =>
      ENNReal.ofReal q⁻¹ * ∫⁻ X, F (X + weightedAtom q) q ∂(fragmentLaw c)) := by
    refine (measurable_id.inv.ennreal_ofReal).mul ?_
    refine Measurable.lintegral_prod_right'
      (f := fun p : ℝ × FiniteMeasure ℝ => F (p.2 + weightedAtom p.1) p.1) ?_
    exact hF.comp ((measurable_finiteMeasure_add.comp
      (measurable_snd.prodMk (measurable_weightedAtom.comp measurable_fst))).prodMk measurable_fst)
  rw [lintegral_const_mul _ hmeas_inner]
  refine congrArg (ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * c) * ·) ?_
  rw [fragmentLaw_split ha (hab.trans hbc)]
  have hmeas_lhs : Measurable (fun X : FiniteMeasure ℝ =>
      ∫⁻ q in Set.Ioc a b, F X q ∂(unweightedCount X)) := by
    have hF_ind : Function.uncurry (fun X q => (Set.Ioc a b).indicator (F X) q) =
        (Set.univ ×ˢ Set.Ioc a b).indicator (Function.uncurry F) := by
      ext ⟨X, q⟩; by_cases h : q ∈ Set.Ioc a b <;> simp [h]
    have hF' : Measurable (Function.uncurry (fun X q => (Set.Ioc a b).indicator (F X) q)) := by
      rw [hF_ind]; exact hF.indicator (MeasurableSet.univ.prod measurableSet_Ioc)
    have heq : (fun X : FiniteMeasure ℝ => ∫⁻ q in Set.Ioc a b, F X q ∂(unweightedCount X)) =
        fun X => ∫⁻ q, (Set.Ioc a b).indicator (F X) q ∂(unweightedCount X) := by
      ext X; rw [lintegral_indicator measurableSet_Ioc]
    rw [heq]
    exact measurable_lintegral_unweightedCount _ hF'
  rw [lintegral_map hmeas_lhs measurable_finiteMeasure_add]
  have hprod_m : Measurable (fun p : FiniteMeasure ℝ × FiniteMeasure ℝ =>
      ∫⁻ q in Set.Ioc a b, F (p.1 + p.2) q ∂(unweightedCount (p.1 + p.2))) :=
    hmeas_lhs.comp measurable_finiteMeasure_add
  rw [lintegral_prod _ hprod_m.aemeasurable]
  have hae_L : ∀ᵐ L ∂(fragmentLaw a),
      ∫⁻ H, (∫⁻ q in Set.Ioc a b, F (L + H) q ∂(unweightedCount (L + H)))
          ∂(finitePoissonLaw (logIntensity a c)) =
        ∫⁻ q in Set.Ioc a b, ENNReal.ofReal q⁻¹ *
          ∫⁻ H, F (L + H + weightedAtom q) q ∂(finitePoissonLaw (logIntensity a c)) := by
    filter_upwards [fragmentLaw_ae_supported_Ioc ha] with L hL
    have hL_Ioc : unweightedCount L (Set.Ioc a b) = 0 := by
      refine unweightedCount_apply_zero_of_measure_zero measurableSet_Ioc ?_
      refine measure_mono_null (fun u hu => ?_) hL
      intro hmem
      exact not_lt_of_ge hmem.2 hu.1
    have hcount_eq : ∀ H : FiniteMeasure ℝ,
        ∫⁻ q in Set.Ioc a b, F (L + H) q ∂(unweightedCount (L + H)) =
          ∫⁻ q, (Set.Ioc a b).indicator (F (L + H)) q ∂(unweightedCount H) := by
      intro H
      rw [unweightedCount_add, Measure.restrict_add, lintegral_add_measure]
      have hzero : ∫⁻ q in Set.Ioc a b, F (L + H) q ∂(unweightedCount L) = 0 := by
        rw [Measure.restrict_eq_zero.mpr hL_Ioc, lintegral_zero_measure]
      rw [hzero, zero_add, lintegral_indicator measurableSet_Ioc]
    simp_rw [hcount_eq]
    have hFL : Measurable (Function.uncurry (fun H q => (Set.Ioc a b).indicator (F (L + H)) q)) := by
      have h1 : Measurable (Function.uncurry (fun H q => F (L + H) q)) :=
        hF.comp ((measurable_finiteMeasure_add.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
      have h2 : Function.uncurry (fun H q => (Set.Ioc a b).indicator (F (L + H)) q) =
          (Set.univ ×ˢ Set.Ioc a b).indicator (Function.uncurry (fun H q => F (L + H) q)) := by
        ext ⟨H, q⟩; by_cases h : q ∈ Set.Ioc a b <;> simp [h]
      rw [h2]; exact h1.indicator (MeasurableSet.univ.prod measurableSet_Ioc)
    rw [finitePoissonLaw_mecke_one (logIntensity a c) (logIntensity_Iic_zero ha) _ hFL]
    have hinner : ∀ q : ℝ,
        ∫⁻ H, (Set.Ioc a b).indicator (F (L + (H + weightedAtom q))) q
            ∂(finitePoissonLaw (logIntensity a c)) =
          (Set.Ioc a b).indicator (fun q =>
            ∫⁻ H, F (L + H + weightedAtom q) q ∂(finitePoissonLaw (logIntensity a c))) q := by
      intro q
      by_cases hq : q ∈ Set.Ioc a b
      · simp [hq, add_assoc]
      · simp [hq]
    simp_rw [hinner]
    have hsub : Set.Ioc a b ∩ Set.Ioc a c = Set.Ioc a b :=
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hbc)
    rw [lintegral_indicator measurableSet_Ioc, logIntensity_toMeasure ha,
      restrict_withDensity measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, hsub]
    have hmeas_q : Measurable (fun q : ℝ =>
        ∫⁻ H, F (L + H + weightedAtom q) q ∂(finitePoissonLaw (logIntensity a c))) := by
      refine Measurable.lintegral_prod_right'
        (f := fun p : ℝ × FiniteMeasure ℝ => F (L + p.2 + weightedAtom p.1) p.1) ?_
      exact hF.comp ((measurable_finiteMeasure_add.comp
        ((measurable_finiteMeasure_add.comp (measurable_const.prodMk measurable_snd)).prodMk
          (measurable_weightedAtom.comp measurable_fst))).prodMk measurable_fst)
    have hinv_m : Measurable (fun u : ℝ => ENNReal.ofReal (1 / u)) :=
      (measurable_const.div measurable_id).ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul _ hinv_m hmeas_q]
    refine lintegral_congr (fun q => ?_)
    simp [one_div]
  rw [lintegral_congr_ae hae_L]
  have hton : Measurable (Function.uncurry (fun L q =>
      ENNReal.ofReal q⁻¹ *
        ∫⁻ H, F (L + H + weightedAtom q) q ∂(finitePoissonLaw (logIntensity a c)))) := by
    refine (measurable_snd.inv.ennreal_ofReal).mul ?_
    refine Measurable.lintegral_prod_right'
      (f := fun p : (FiniteMeasure ℝ × ℝ) × FiniteMeasure ℝ => F (p.1.1 + p.2 + weightedAtom p.1.2) p.1.2) ?_
    exact hF.comp ((measurable_finiteMeasure_add.comp
      ((measurable_finiteMeasure_add.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
        (measurable_weightedAtom.comp (measurable_snd.comp measurable_fst)))).prodMk
      (measurable_snd.comp measurable_fst))
  rw [lintegral_lintegral_swap hton.aemeasurable]
  refine lintegral_congr (fun q => ?_)
  have hmeas_Lq : Measurable (fun L : FiniteMeasure ℝ =>
      ∫⁻ H, F (L + H + weightedAtom q) q ∂(finitePoissonLaw (logIntensity a c))) := by
    refine Measurable.lintegral_prod_right'
      (f := fun p : FiniteMeasure ℝ × FiniteMeasure ℝ => F (p.1 + p.2 + weightedAtom q) q) ?_
    exact hF.comp ((measurable_finiteMeasure_add.comp
      ((measurable_finiteMeasure_add).prodMk measurable_const)).prodMk measurable_const)
  rw [lintegral_const_mul _ hmeas_Lq]
  congr 1
  have hF_q : Measurable (fun X : FiniteMeasure ℝ => F (X + weightedAtom q) q) :=
    hF.comp ((measurable_finiteMeasure_add.comp (measurable_id.prodMk measurable_const)).prodMk measurable_const)
  have hFq_prod : Measurable (fun p : FiniteMeasure ℝ × FiniteMeasure ℝ =>
      F (p.1 + p.2 + weightedAtom q) q) := hF_q.comp measurable_finiteMeasure_add
  rw [lintegral_map hF_q measurable_finiteMeasure_add, lintegral_prod _ hFq_prod.aemeasurable]

lemma trialPhysicalMeasure_split_exp_low {a c θ : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hc : c ≤ (trialLargestCap : ℝ)) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0},
        ENNReal.ofReal (Real.exp (-θ * (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))) *
          g (X.mass : ℝ) ∂trialPhysicalMeasure =
      ∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ *
        ∫⁻ t : ℝ, ENNReal.ofReal (dickmanRho (t / a) * Real.exp (-θ * t)) *
          ∫⁻ u : Fin n → ℝ, g (t + ∑ k : Fin n, u k)
            ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))) := by
  have hc0 : 0 < c := ha.trans_le hac
  have ha_cap : a ≤ (trialLargestCap : ℝ) := hac.trans hc
  rw [trialPhysicalMeasure_restrict_Ioi_eq_zero hc0 hc, lintegral_smul_measure,
    fragmentLaw_split ha hac]
  have hmeas_real : Measurable (fun X : FiniteMeasure ℝ => (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)) :=
    (((Measure.measurable_coe measurableSet_Ioc).comp measurable_subtype_coe)).ennreal_toReal
  have hmeas_int : Measurable (fun X : FiniteMeasure ℝ =>
      ENNReal.ofReal (Real.exp (-θ * (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))) * g (X.mass : ℝ)) :=
    ((measurable_const.mul hmeas_real).exp.ennreal_ofReal).mul (hg.comp measurable_finiteMeasure_mass_real)
  rw [lintegral_map hmeas_int measurable_finiteMeasure_add]
  have hprod_m : Measurable (fun p : FiniteMeasure ℝ × FiniteMeasure ℝ =>
      ENNReal.ofReal (Real.exp (-θ * ((p.1 + p.2 : FiniteMeasure ℝ) : Measure ℝ).real (Set.Ioc (0 : ℝ) a))) *
        g ((p.1 + p.2).mass : ℝ)) := hmeas_int.comp measurable_finiteMeasure_add
  rw [lintegral_prod _ hprod_m.aemeasurable]
  have hae_L : ∀ᵐ L ∂(fragmentLaw a),
      ∫⁻ H, ENNReal.ofReal (Real.exp (-θ * ((L + H : FiniteMeasure ℝ) : Measure ℝ).real (Set.Ioc (0 : ℝ) a))) *
            g ((L + H).mass : ℝ) ∂(finitePoissonLaw (logIntensity a c)) =
        ENNReal.ofReal (Real.exp (-θ * (L.mass : ℝ))) *
          ENNReal.ofReal (a / c) *
            ∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ *
              ∫⁻ u : Fin n → ℝ, g ((L.mass : ℝ) + ∑ k : Fin n, u k)
                ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))) := by
    filter_upwards [fragmentLaw_ae_supported_Ioc ha] with L hL
    have hL_real : (L : Measure ℝ).real (Set.Ioc (0 : ℝ) a) = (L.mass : ℝ) := by
      have huniv : (L : Measure ℝ) Set.univ = (L : Measure ℝ) (Set.Ioc (0 : ℝ) a) := by
        have := measure_add_measure_compl (μ := (L : Measure ℝ)) (s := Set.Ioc (0 : ℝ) a) measurableSet_Ioc
        rw [hL, add_zero] at this
        exact this.symm
      change ((L : Measure ℝ) (Set.Ioc (0 : ℝ) a)).toReal = ((L : Measure ℝ) Set.univ).toReal
      rw [huniv]
    have hae_H : ∀ᵐ H ∂(finitePoissonLaw (logIntensity a c)),
        ((L + H : FiniteMeasure ℝ) : Measure ℝ).real (Set.Ioc (0 : ℝ) a) = (L.mass : ℝ) := by
      filter_upwards [finitePoissonLaw_ae_supported (logIntensity a c) measurableSet_Ioc
        (logIntensity_compl_Ioc ha)] with H hH
      have hH_zero : (H : Measure ℝ) (Set.Ioc (0 : ℝ) a) = 0 := by
        refine measure_mono_null (fun u hu => ?_) hH
        intro hmem
        exact not_lt_of_ge hu.2 hmem.1
      rw [FiniteMeasure.toMeasure_add, Measure.real, add_apply, hH_zero, add_zero]
      exact hL_real
    have hcongr : (fun H : FiniteMeasure ℝ =>
        ENNReal.ofReal (Real.exp (-θ * ((L + H : FiniteMeasure ℝ) : Measure ℝ).real (Set.Ioc (0 : ℝ) a))) *
          g ((L + H).mass : ℝ)) =ᵐ[finitePoissonLaw (logIntensity a c)]
        fun H => ENNReal.ofReal (Real.exp (-θ * (L.mass : ℝ))) * g ((L.mass : ℝ) + (H.mass : ℝ)) := by
      filter_upwards [hae_H] with H hH
      rw [hH]
      have hmass : ((L + H).mass : ℝ) = (L.mass : ℝ) + (H.mass : ℝ) := by
        exact finiteMeasure_mass_add _ _
      rw [hmass]
    have hg_H : Measurable (fun H : FiniteMeasure ℝ => g ((L.mass : ℝ) + (H.mass : ℝ))) :=
      hg.comp (measurable_const.add measurable_finiteMeasure_mass_real)
    rw [lintegral_congr_ae hcongr,
      lintegral_const_mul _ hg_H,
      finitePoissonLaw_lintegral_unnormalized (logIntensity a c) _ hg_H]
    rw [logIntensity_mass ha hac, Real.exp_neg, Real.exp_log (div_pos hc0 ha), inv_div, ← mul_assoc]
    congr 1
    refine tsum_congr (fun n => ?_)
    congr 1
    refine lintegral_congr_ae ?_
    have hae_u : ∀ᵐ u : Fin n → ℝ ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))),
        ∀ k : Fin n, 0 < u k := by
      have hpos : ∀ᵐ x ∂(logIntensity a c : Measure ℝ), 0 < x := by
        rw [ae_iff]
        exact measure_mono_null (fun x hx => le_of_not_gt hx) (logIntensity_Iic_zero ha)
      exact ae_pi_of_ae _ hpos measurableSet_Ioi n
    filter_upwards [hae_u] with u hu
    have hwm : ((weightedEmpirical n u).mass : ℝ) = ∑ k : Fin n, u k := weightedEmpirical_mass_real hu
    rw [hwm]
  rw [lintegral_congr_ae hae_L]
  have hmeas_tsum : Measurable (fun t : ℝ =>
      ENNReal.ofReal (Real.exp (-θ * t)) *
        ∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ *
          ∫⁻ u : Fin n → ℝ, g (t + ∑ k : Fin n, u k)
            ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ)))) := by
    refine ((measurable_const.mul measurable_id).exp.ennreal_ofReal).mul ?_
    refine measurable_tsum_ennreal _ (fun n => Measurable.const_mul ?_ _)
    refine Measurable.lintegral_prod_right'
      (f := fun p : ℝ × (Fin n → ℝ) => g (p.1 + ∑ k : Fin n, p.2 k)) ?_
    exact hg.comp (measurable_fst.add
      (Finset.measurable_sum Finset.univ (fun k _ => (measurable_pi_apply k).comp measurable_snd)))
  have hpull : ∀ L : FiniteMeasure ℝ,
      ENNReal.ofReal (Real.exp (-θ * (L.mass : ℝ))) * ENNReal.ofReal (a / c) *
          ∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ *
            ∫⁻ u : Fin n → ℝ, g ((L.mass : ℝ) + ∑ k : Fin n, u k)
              ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))) =
        ENNReal.ofReal (a / c) *
          (ENNReal.ofReal (Real.exp (-θ * (L.mass : ℝ))) *
            ∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ *
              ∫⁻ u : Fin n → ℝ, g ((L.mass : ℝ) + ∑ k : Fin n, u k)
                ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ)))) := by
    intro L; ring
  simp_rw [hpull]
  have hmeas_tsum_L : Measurable (fun L : FiniteMeasure ℝ =>
      ENNReal.ofReal (Real.exp (-θ * (L.mass : ℝ))) *
        ∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ *
          ∫⁻ u : Fin n → ℝ, g ((L.mass : ℝ) + ∑ k : Fin n, u k)
            ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ)))) :=
    hmeas_tsum.comp measurable_finiteMeasure_mass_real
  rw [lintegral_const_mul _ hmeas_tsum_L, smul_eq_mul, ← mul_assoc]
  have hconst_eq : ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * c) * ENNReal.ofReal (a / c) =
      ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * a) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hc0.ne']
  rw [hconst_eq, ← smul_eq_mul, ← lintegral_smul_measure, ← trialPhysicalMeasure_restrict_Ioi_eq_zero ha ha_cap]
  have hdick_m : Measurable (fun t : ℝ => ENNReal.ofReal (dickmanRho (t / a))) :=
    (dickmanRho_measurable.comp (measurable_id.div_const a)).ennreal_ofReal
  rw [← lintegral_map hmeas_tsum measurable_finiteMeasure_mass_real,
    map_mass_trialPhysicalMeasure_restrict_Ioi_eq_zero ha ha_cap,
    lintegral_withDensity_eq_lintegral_mul _ hdick_m hmeas_tsum]
  have hdist : ∀ t : ℝ,
      ENNReal.ofReal (dickmanRho (t / a)) *
        (ENNReal.ofReal (Real.exp (-θ * t)) *
          ∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ *
            ∫⁻ u : Fin n → ℝ, g (t + ∑ k : Fin n, u k)
              ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ)))) =
      ∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ *
        (ENNReal.ofReal (dickmanRho (t / a) * Real.exp (-θ * t)) *
          ∫⁻ u : Fin n → ℝ, g (t + ∑ k : Fin n, u k)
            ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ)))) := by
    intro t
    rw [← mul_assoc, ← ENNReal.ofReal_mul (dickmanRho_nonneg _), ← ENNReal.tsum_mul_left]
    refine tsum_congr (fun n => by ring)
  simp_rw [Pi.mul_apply]; rw [lintegral_congr hdist]
  rw [lintegral_tsum]
  · refine tsum_congr (fun n => ?_)
    rw [lintegral_const_mul]
    refine ((dickmanRho_measurable.comp (measurable_id.div_const a)).mul
      (measurable_const.mul measurable_id).exp).ennreal_ofReal.mul ?_
    refine Measurable.lintegral_prod_right'
      (f := fun p : ℝ × (Fin n → ℝ) => g (p.1 + ∑ k : Fin n, p.2 k)) ?_
    exact hg.comp (measurable_fst.add
      (Finset.measurable_sum Finset.univ (fun k _ => (measurable_pi_apply k).comp measurable_snd)))
  · intro n
    refine (Measurable.const_mul ?_ _).aemeasurable
    refine ((dickmanRho_measurable.comp (measurable_id.div_const a)).mul
      (measurable_const.mul measurable_id).exp).ennreal_ofReal.mul ?_
    refine Measurable.lintegral_prod_right'
      (f := fun p : ℝ × (Fin n → ℝ) => g (p.1 + ∑ k : Fin n, p.2 k)) ?_
    exact hg.comp (measurable_fst.add
      (Finset.measurable_sum Finset.univ (fun k _ => (measurable_pi_apply k).comp measurable_snd)))

lemma trialPhysicalMeasure_split_factorial {a c : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hc : c ≤ (trialLargestCap : ℝ)) (m : ℕ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0},
        (Nat.choose ⌊(unweightedCount X).real (Set.Ioi a)⌋₊ m : ℝ≥0∞) *
          g (X.mass : ℝ) ∂trialPhysicalMeasure =
      ((Nat.factorial m : ℝ≥0∞))⁻¹ *
        ∫⁻ v : Fin m → ℝ,
          (∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ *
            ∫⁻ t : ℝ, ENNReal.ofReal (dickmanRho (t / a)) *
              ∫⁻ u : Fin n → ℝ, g (t + (∑ r : Fin m, v r) + ∑ k : Fin n, u k)
                ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))))
          ∂(Measure.pi (fun _ : Fin m => (logIntensity a c : Measure ℝ))) := by
  have hc0 : 0 < c := ha.trans_le hac
  have ha_cap : a ≤ (trialLargestCap : ℝ) := hac.trans hc
  rw [trialPhysicalMeasure_restrict_Ioi_eq_zero hc0 hc, lintegral_smul_measure,
    fragmentLaw_split ha hac]
  have hmeas_cnt : Measurable (fun X : FiniteMeasure ℝ => (unweightedCount X).real (Set.Ioi a)) := by
    have h1 : Measurable (fun X : FiniteMeasure ℝ => unweightedCount X (Set.Ioi a)) := by
      have heq : (fun X : FiniteMeasure ℝ => unweightedCount X (Set.Ioi a)) =
          fun X => ∫⁻ q, (Set.Ioi a).indicator (1 : ℝ → ℝ≥0∞) q ∂(unweightedCount X) := by
        ext X; rw [lintegral_indicator_one measurableSet_Ioi]
      rw [heq]
      have hind : Function.uncurry (fun (_ : FiniteMeasure ℝ) q => (Set.Ioi a).indicator (1 : ℝ → ℝ≥0∞) q) =
          (Set.univ ×ˢ Set.Ioi a).indicator (1 : FiniteMeasure ℝ × ℝ → ℝ≥0∞) := by
        ext ⟨X, q⟩; by_cases h : q ∈ Set.Ioi a <;> simp [h]
      refine measurable_lintegral_unweightedCount _ ?_
      rw [hind]
      exact measurable_const.indicator (MeasurableSet.univ.prod measurableSet_Ioi)
    exact h1.ennreal_toReal
  have hmeas_int : Measurable (fun X : FiniteMeasure ℝ =>
      (Nat.choose ⌊(unweightedCount X).real (Set.Ioi a)⌋₊ m : ℝ≥0∞) * g (X.mass : ℝ)) :=
    ((measurable_from_top (f := fun k : ℕ => (Nat.choose k m : ℝ≥0∞))).comp
      (Nat.measurable_floor.comp hmeas_cnt)).mul (hg.comp measurable_finiteMeasure_mass_real)
  rw [lintegral_map hmeas_int measurable_finiteMeasure_add]
  have hprod_m : Measurable (fun p : FiniteMeasure ℝ × FiniteMeasure ℝ =>
      (Nat.choose ⌊(unweightedCount (p.1 + p.2)).real (Set.Ioi a)⌋₊ m : ℝ≥0∞) *
        g ((p.1 + p.2).mass : ℝ)) := hmeas_int.comp measurable_finiteMeasure_add
  rw [lintegral_prod _ hprod_m.aemeasurable]
  have hae_L : ∀ᵐ L ∂(fragmentLaw a),
      ∫⁻ H, (Nat.choose ⌊(unweightedCount (L + H)).real (Set.Ioi a)⌋₊ m : ℝ≥0∞) *
            g ((L + H).mass : ℝ) ∂(finitePoissonLaw (logIntensity a c)) =
        ((Nat.factorial m : ℝ≥0∞))⁻¹ * ENNReal.ofReal (a / c) *
          ∫⁻ v : Fin m → ℝ,
            (∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ *
              ∫⁻ u : Fin n → ℝ, g ((L.mass : ℝ) + (∑ r : Fin m, v r) + ∑ k : Fin n, u k)
                ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))))
            ∂(Measure.pi (fun _ : Fin m => (logIntensity a c : Measure ℝ))) := by
    filter_upwards [fragmentLaw_ae_supported_Ioc ha] with L hL
    have hL_Ioi : unweightedCount L (Set.Ioi a) = 0 := by
      refine unweightedCount_apply_zero_of_measure_zero measurableSet_Ioi ?_
      refine measure_mono_null (fun u hu => ?_) hL
      intro hmem
      exact not_lt_of_ge hmem.2 hu
    have hae_H : ∀ᵐ H ∂(finitePoissonLaw (logIntensity a c)),
        (unweightedCount (L + H)).real (Set.Ioi a) = (unweightedCount H).real (Set.Ioi (0 : ℝ)) := by
      filter_upwards [finitePoissonLaw_ae_supported (logIntensity a c) measurableSet_Ioc
        (logIntensity_compl_Ioc ha)] with H hH
      have hH_Ioc0a : unweightedCount H (Set.Ioc (0 : ℝ) a) = 0 := by
        refine unweightedCount_apply_zero_of_measure_zero measurableSet_Ioc ?_
        refine measure_mono_null (fun u hu => ?_) hH
        intro hmem
        exact not_lt_of_ge hu.2 hmem.1
      rw [unweightedCount_add, Measure.real, add_apply, hL_Ioi, zero_add]
      have hsplit_Ioi : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) a ∪ Set.Ioi a := by
        ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro hu; by_cases h : u ≤ a; exact Or.inl ⟨hu, h⟩; exact Or.inr (lt_of_not_ge h)
        · rintro (⟨hu, _⟩ | hu); exact hu; exact ha.trans hu
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) a) (Set.Ioi a) := Set.Ioc_disjoint_Ioi_same
      have hH_eq : unweightedCount H (Set.Ioi (0 : ℝ)) = unweightedCount H (Set.Ioi a) := by
        rw [hsplit_Ioi, measure_union hdisj measurableSet_Ioi, hH_Ioc0a, zero_add]
      rw [← hH_eq]; rfl
    have hcongr : (fun H : FiniteMeasure ℝ =>
        (Nat.choose ⌊(unweightedCount (L + H)).real (Set.Ioi a)⌋₊ m : ℝ≥0∞) * g ((L + H).mass : ℝ)) =ᵐ[
        finitePoissonLaw (logIntensity a c)]
        fun H => (Nat.choose ⌊(unweightedCount H).real (Set.Ioi (0 : ℝ))⌋₊ m : ℝ≥0∞) *
          g ((L.mass : ℝ) + (H.mass : ℝ)) := by
      filter_upwards [hae_H] with H hH
      rw [hH]
      have hmass : ((L + H).mass : ℝ) = (L.mass : ℝ) + (H.mass : ℝ) := by
        exact finiteMeasure_mass_add _ _
      rw [hmass]
    have hg_H : Measurable (fun H : FiniteMeasure ℝ => g ((L.mass : ℝ) + (H.mass : ℝ))) :=
      hg.comp (measurable_const.add measurable_finiteMeasure_mass_real)
    rw [lintegral_congr_ae hcongr,
      finitePoissonLaw_factorial_moment (logIntensity a c) (logIntensity_Iic_zero ha) m _ hg_H]
    have hinner_v : ∀ᵐ v : Fin m → ℝ ∂(Measure.pi (fun _ : Fin m => (logIntensity a c : Measure ℝ))),
        ∫⁻ H, g ((L.mass : ℝ) + ((H + weightedEmpirical m v).mass : ℝ))
            ∂(finitePoissonLaw (logIntensity a c)) =
          ENNReal.ofReal (a / c) *
            ∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ *
              ∫⁻ u : Fin n → ℝ, g ((L.mass : ℝ) + (∑ r : Fin m, v r) + ∑ k : Fin n, u k)
                ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))) := by
      have hae_v : ∀ᵐ v : Fin m → ℝ ∂(Measure.pi (fun _ : Fin m => (logIntensity a c : Measure ℝ))),
          ∀ r : Fin m, 0 < v r := by
        have hpos : ∀ᵐ x ∂(logIntensity a c : Measure ℝ), 0 < x := by
          rw [ae_iff]
          exact measure_mono_null (fun x hx => le_of_not_gt hx) (logIntensity_Iic_zero ha)
        exact ae_pi_of_ae _ hpos measurableSet_Ioi m
      filter_upwards [hae_v] with v hv
      have hvm : ((weightedEmpirical m v).mass : ℝ) = ∑ r : Fin m, v r := weightedEmpirical_mass_real hv
      have hm_eq : ∀ H : FiniteMeasure ℝ,
          (L.mass : ℝ) + ((H + weightedEmpirical m v).mass : ℝ) =
            ((L.mass : ℝ) + ∑ r : Fin m, v r) + (H.mass : ℝ) := by
        intro H
        have hadd : ((H + weightedEmpirical m v).mass : ℝ) = (H.mass : ℝ) + ((weightedEmpirical m v).mass : ℝ) := by
          exact finiteMeasure_mass_add _ _
        rw [hadd, hvm]; ring
      simp_rw [hm_eq]
      have hg_H2 : Measurable (fun H : FiniteMeasure ℝ => g ((L.mass : ℝ) + (∑ r : Fin m, v r) + (H.mass : ℝ))) :=
        hg.comp (measurable_const.add measurable_finiteMeasure_mass_real)
      rw [finitePoissonLaw_lintegral_unnormalized (logIntensity a c) _ hg_H2]
      rw [logIntensity_mass ha hac, Real.exp_neg, Real.exp_log (div_pos hc0 ha), inv_div]
      congr 1
      refine tsum_congr (fun n => ?_)
      congr 1
      refine lintegral_congr_ae ?_
      have hae_u : ∀ᵐ u : Fin n → ℝ ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))),
          ∀ k : Fin n, 0 < u k := by
        have hpos : ∀ᵐ x ∂(logIntensity a c : Measure ℝ), 0 < x := by
          rw [ae_iff]
          exact measure_mono_null (fun x hx => le_of_not_gt hx) (logIntensity_Iic_zero ha)
        exact ae_pi_of_ae _ hpos measurableSet_Ioi n
      filter_upwards [hae_u] with u hu
      have hwm : ((weightedEmpirical n u).mass : ℝ) = ∑ k : Fin n, u k := weightedEmpirical_mass_real hu
      rw [hwm]
    rw [lintegral_congr_ae hinner_v]
    have hmeas_v : Measurable (fun v : Fin m → ℝ =>
        ∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ *
          ∫⁻ u : Fin n → ℝ, g ((L.mass : ℝ) + (∑ r : Fin m, v r) + ∑ k : Fin n, u k)
            ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ)))) := by
      refine measurable_tsum_ennreal _ (fun n => Measurable.const_mul ?_ _)
      refine Measurable.lintegral_prod_right'
        (f := fun p : (Fin m → ℝ) × (Fin n → ℝ) => g ((L.mass : ℝ) + (∑ r : Fin m, p.1 r) + ∑ k : Fin n, p.2 k)) ?_
      exact hg.comp ((measurable_const.add
        (Finset.measurable_sum Finset.univ (fun r _ => (measurable_pi_apply r).comp measurable_fst))).add
        (Finset.measurable_sum Finset.univ (fun k _ => (measurable_pi_apply k).comp measurable_snd)))
    rw [lintegral_const_mul _ hmeas_v, mul_assoc]
  rw [lintegral_congr_ae hae_L]
  have hmeas_t : Measurable (fun t : ℝ =>
      ∫⁻ v : Fin m → ℝ,
        (∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ *
          ∫⁻ u : Fin n → ℝ, g (t + (∑ r : Fin m, v r) + ∑ k : Fin n, u k)
            ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))))
        ∂(Measure.pi (fun _ : Fin m => (logIntensity a c : Measure ℝ)))) := by
    refine Measurable.lintegral_prod_right'
      (f := fun p : ℝ × (Fin m → ℝ) =>
        ∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ *
          ∫⁻ u : Fin n → ℝ, g (p.1 + (∑ r : Fin m, p.2 r) + ∑ k : Fin n, u k)
            ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ)))) ?_
    refine measurable_tsum_ennreal _ (fun n => Measurable.const_mul ?_ _)
    refine Measurable.lintegral_prod_right'
      (f := fun q : (ℝ × (Fin m → ℝ)) × (Fin n → ℝ) =>
        g (q.1.1 + (∑ r : Fin m, q.1.2 r) + ∑ k : Fin n, q.2 k)) ?_
    exact hg.comp (((measurable_fst.comp measurable_fst).add
      (Finset.measurable_sum Finset.univ (fun r _ => (measurable_pi_apply r).comp (measurable_snd.comp measurable_fst)))).add
      (Finset.measurable_sum Finset.univ (fun k _ => (measurable_pi_apply k).comp measurable_snd)))
  have hmeas_t_L : Measurable (fun L : FiniteMeasure ℝ =>
      ∫⁻ v : Fin m → ℝ,
        (∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ *
          ∫⁻ u : Fin n → ℝ, g ((L.mass : ℝ) + (∑ r : Fin m, v r) + ∑ k : Fin n, u k)
            ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))))
        ∂(Measure.pi (fun _ : Fin m => (logIntensity a c : Measure ℝ)))) :=
    hmeas_t.comp measurable_finiteMeasure_mass_real
  rw [lintegral_const_mul _ hmeas_t_L, smul_eq_mul]
  have hconst_eq : ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * c) *
      (((Nat.factorial m : ℝ≥0∞))⁻¹ * ENNReal.ofReal (a / c)) =
      ((Nat.factorial m : ℝ≥0∞))⁻¹ * ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * a) := by
    have hmul : ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * c) * ENNReal.ofReal (a / c) =
        ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * a) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp [hc0.ne']
    calc ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * c) *
          (((Nat.factorial m : ℝ≥0∞))⁻¹ * ENNReal.ofReal (a / c))
        = ((Nat.factorial m : ℝ≥0∞))⁻¹ *
            (ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * c) * ENNReal.ofReal (a / c)) := by ring
      _ = ((Nat.factorial m : ℝ≥0∞))⁻¹ * ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * a) := by rw [hmul]
  rw [← mul_assoc, hconst_eq, mul_assoc]
  congr 1
  have hdick_m : Measurable (fun t : ℝ => ENNReal.ofReal (dickmanRho (t / a))) :=
    (dickmanRho_measurable.comp (measurable_id.div_const a)).ennreal_ofReal
  rw [← smul_eq_mul, ← lintegral_smul_measure,
    ← trialPhysicalMeasure_restrict_Ioi_eq_zero ha ha_cap,
    ← lintegral_map hmeas_t measurable_finiteMeasure_mass_real,
    map_mass_trialPhysicalMeasure_restrict_Ioi_eq_zero ha ha_cap,
    lintegral_withDensity_eq_lintegral_mul _ hdick_m hmeas_t]
  have hswap_m : Measurable (Function.uncurry (fun (t : ℝ) (v : Fin m → ℝ) =>
      ENNReal.ofReal (dickmanRho (t / a)) *
        ∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ *
          ∫⁻ u : Fin n → ℝ, g (t + (∑ r : Fin m, v r) + ∑ k : Fin n, u k)
            ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))))) := by
    refine ((dickmanRho_measurable.comp (measurable_fst.div_const a)).ennreal_ofReal).mul ?_
    refine measurable_tsum_ennreal _ (fun n => Measurable.const_mul ?_ _)
    refine Measurable.lintegral_prod_right'
      (f := fun q : (ℝ × (Fin m → ℝ)) × (Fin n → ℝ) =>
        g (q.1.1 + (∑ r : Fin m, q.1.2 r) + ∑ k : Fin n, q.2 k)) ?_
    exact hg.comp (((measurable_fst.comp measurable_fst).add
      (Finset.measurable_sum Finset.univ (fun r _ => (measurable_pi_apply r).comp (measurable_snd.comp measurable_fst)))).add
      (Finset.measurable_sum Finset.univ (fun k _ => (measurable_pi_apply k).comp measurable_snd)))
  have hpull_t : ∀ t : ℝ,
      ENNReal.ofReal (dickmanRho (t / a)) *
        ∫⁻ v : Fin m → ℝ,
          (∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ *
            ∫⁻ u : Fin n → ℝ, g (t + (∑ r : Fin m, v r) + ∑ k : Fin n, u k)
              ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))))
          ∂(Measure.pi (fun _ : Fin m => (logIntensity a c : Measure ℝ))) =
        ∫⁻ v : Fin m → ℝ,
          ENNReal.ofReal (dickmanRho (t / a)) *
            (∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ *
              ∫⁻ u : Fin n → ℝ, g (t + (∑ r : Fin m, v r) + ∑ k : Fin n, u k)
                ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))))
          ∂(Measure.pi (fun _ : Fin m => (logIntensity a c : Measure ℝ))) := by
    intro t
    rw [lintegral_const_mul]
    refine measurable_tsum_ennreal _ (fun n => Measurable.const_mul ?_ _)
    refine Measurable.lintegral_prod_right'
      (f := fun p : (Fin m → ℝ) × (Fin n → ℝ) => g (t + (∑ r : Fin m, p.1 r) + ∑ k : Fin n, p.2 k)) ?_
    exact hg.comp ((measurable_const.add
      (Finset.measurable_sum Finset.univ (fun r _ => (measurable_pi_apply r).comp measurable_fst))).add
      (Finset.measurable_sum Finset.univ (fun k _ => (measurable_pi_apply k).comp measurable_snd)))
  simp_rw [Pi.mul_apply, hpull_t]
  rw [lintegral_lintegral_swap hswap_m.aemeasurable]
  refine lintegral_congr (fun v => ?_)
  have hdist : ∀ t : ℝ,
      ENNReal.ofReal (dickmanRho (t / a)) *
        (∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ *
          ∫⁻ u : Fin n → ℝ, g (t + (∑ r : Fin m, v r) + ∑ k : Fin n, u k)
            ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ)))) =
      ∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ *
        (ENNReal.ofReal (dickmanRho (t / a)) *
          ∫⁻ u : Fin n → ℝ, g (t + (∑ r : Fin m, v r) + ∑ k : Fin n, u k)
            ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ)))) := by
    intro t
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr (fun n => by ring)
  rw [lintegral_congr hdist]
  rw [lintegral_tsum]
  · refine tsum_congr (fun n => ?_)
    rw [lintegral_const_mul]
    refine ((dickmanRho_measurable.comp (measurable_id.div_const a)).ennreal_ofReal).mul ?_
    refine Measurable.lintegral_prod_right'
      (f := fun p : ℝ × (Fin n → ℝ) => g (p.1 + (∑ r : Fin m, v r) + ∑ k : Fin n, p.2 k)) ?_
    exact hg.comp ((measurable_fst.add measurable_const).add
      (Finset.measurable_sum Finset.univ (fun k _ => (measurable_pi_apply k).comp measurable_snd)))
  · intro n
    refine (Measurable.const_mul ?_ _).aemeasurable
    refine ((dickmanRho_measurable.comp (measurable_id.div_const a)).ennreal_ofReal).mul ?_
    refine Measurable.lintegral_prod_right'
      (f := fun p : ℝ × (Fin n → ℝ) => g (p.1 + (∑ r : Fin m, v r) + ∑ k : Fin n, p.2 k)) ?_
    exact hg.comp ((measurable_fst.add measurable_const).add
      (Finset.measurable_sum Finset.univ (fun k _ => (measurable_pi_apply k).comp measurable_snd)))


lemma trialPhysicalMeasure_split_exp_low_marked {a b c θ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hc : c ≤ (trialLargestCap : ℝ)) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0},
        (unweightedCount X) (Set.Ioc a b) *
          ENNReal.ofReal (Real.exp (-θ * (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))) *
            g (X.mass : ℝ) ∂trialPhysicalMeasure =
      ∫⁻ q in Set.Ioc a b, ENNReal.ofReal q⁻¹ *
        ∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ *
          ∫⁻ t : ℝ, ENNReal.ofReal (dickmanRho (t / a) * Real.exp (-θ * t)) *
            ∫⁻ u : Fin n → ℝ, g (t + q + ∑ k : Fin n, u k)
              ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))) := by
  let F : FiniteMeasure ℝ → ℝ → ℝ≥0∞ := fun X _ =>
    ENNReal.ofReal (Real.exp (-θ * (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))) * g (X.mass : ℝ)
  have hmeas_real : Measurable (fun X : FiniteMeasure ℝ => (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)) :=
    ((Measure.measurable_coe measurableSet_Ioc).comp measurable_subtype_coe).ennreal_toReal
  have hF : Measurable (Function.uncurry F) := by
    have h1 : Measurable (fun X : FiniteMeasure ℝ =>
        ENNReal.ofReal (Real.exp (-θ * (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))) * g (X.mass : ℝ)) :=
      ((measurable_const.mul hmeas_real).exp.ennreal_ofReal).mul (hg.comp measurable_finiteMeasure_mass_real)
    exact h1.comp measurable_fst
  have hlhs : ∀ X : FiniteMeasure ℝ,
      (unweightedCount X) (Set.Ioc a b) *
          ENNReal.ofReal (Real.exp (-θ * (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))) * g (X.mass : ℝ) =
        ∫⁻ q in Set.Ioc a b, F X q ∂(unweightedCount X) := by
    intro X
    change (unweightedCount X) (Set.Ioc a b) * _ * _ =
      ∫⁻ _ in Set.Ioc a b, (ENNReal.ofReal (Real.exp (-θ * (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))) * g (X.mass : ℝ))
        ∂(unweightedCount X)
    rw [setLIntegral_const, mul_assoc, mul_comm]
  simp_rw [hlhs]
  rw [trialPhysicalMeasure_mecke_one ha hab hbc hc F hF]
  refine setLIntegral_congr_fun measurableSet_Ioc (fun q hq => ?_)
  congr 1
  have hq_pos : 0 < q := ha.trans hq.1
  have hq_not_mem : q ∉ Set.Ioc (0 : ℝ) a := fun hm => not_le_of_gt hq.1 hm.2
  have hF_eq : ∀ X : FiniteMeasure ℝ,
      F (X + weightedAtom q) q =
        ENNReal.ofReal (Real.exp (-θ * (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))) *
          g ((X.mass : ℝ) + q) := by
    intro X
    change ENNReal.ofReal (Real.exp (-θ * ((X + weightedAtom q : FiniteMeasure ℝ) : Measure ℝ).real (Set.Ioc (0 : ℝ) a))) *
        g ((X + weightedAtom q).mass : ℝ) = _
    have hreal_eq : ((X + weightedAtom q : FiniteMeasure ℝ) : Measure ℝ).real (Set.Ioc (0 : ℝ) a) =
        (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a) := by
      rw [FiniteMeasure.toMeasure_add, Measure.real, add_apply]
      have hat : (weightedAtom q : Measure ℝ) (Set.Ioc (0 : ℝ) a) = 0 := by
        change (ENNReal.ofReal q • Measure.dirac q) (Set.Ioc (0 : ℝ) a) = 0
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioc,
          Set.indicator_of_notMem hq_not_mem, mul_zero]
      rw [hat, add_zero]; rfl
    have hmass_eq : ((X + weightedAtom q).mass : ℝ) = (X.mass : ℝ) + q := by
      rw [finiteMeasure_mass_add]
      congr 1
      change ((ENNReal.ofReal q • Measure.dirac q) Set.univ).toReal = q
      simp [smul_apply, ENNReal.toReal_ofReal hq_pos.le]
    rw [hreal_eq, hmass_eq]
  simp_rw [hF_eq]
  have hsplit := trialPhysicalMeasure_split_exp_low ha (hab.trans hbc) hc (θ := θ)
    (fun t => g (t + q)) (hg.comp (measurable_id.add measurable_const))
  rw [hsplit]
  refine tsum_congr (fun n => ?_)
  congr 1
  refine lintegral_congr (fun t => ?_)
  congr 1
  refine lintegral_congr (fun u => ?_)
  congr 1
  ring

lemma choose_fin_sum_eq (d : ℕ) (k : Fin d → ℕ) (m : ℕ) :
    Nat.choose (∑ i : Fin d, k i) m =
      ∑ v ∈ (Finset.univ : Finset (Fin d → Fin (m + 1))).filter
          (fun v => ∑ i : Fin d, (v i).val = m),
        ∏ i : Fin d, Nat.choose (k i) (v i).val := by
  induction d generalizing m with
  | zero =>
    cases m with
    | zero =>
      simp
    | succ m =>
      have hempty : (Finset.univ : Finset (Fin 0 → Fin (m + 2))).filter
          (fun v => ∑ i : Fin 0, (v i).val = m + 1) = ∅ := by
        ext v; simp
      rw [hempty, Finset.sum_empty]
      simp
  | succ d ih =>
    rw [Fin.sum_univ_succ, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y => Nat.choose (k 0) x * Nat.choose (∑ i : Fin d, k i.succ) y),
      ← Fin.sum_univ_eq_sum_range]
    have hsplit_rhs :
        ∑ v ∈ (Finset.univ : Finset (Fin (d + 1) → Fin (m + 1))).filter
            (fun v => ∑ i : Fin (d + 1), (v i).val = m),
          ∏ i : Fin (d + 1), Nat.choose (k i) (v i).val =
        ∑ a : Fin (m + 1),
          Nat.choose (k 0) a.val *
            ∑ w ∈ (Finset.univ : Finset (Fin d → Fin (m - a.val + 1))).filter
                (fun w => ∑ i : Fin d, (w i).val = m - a.val),
              ∏ i : Fin d, Nat.choose (k i.succ) (w i).val := by
      let S := (Finset.univ : Finset (Fin (d + 1) → Fin (m + 1))).filter
        (fun v => ∑ i : Fin (d + 1), (v i).val = m)
      have hpart : ∑ v ∈ S, ∏ i : Fin (d + 1), Nat.choose (k i) (v i).val =
          ∑ a : Fin (m + 1), ∑ v ∈ S.filter (fun v => v 0 = a),
            ∏ i : Fin (d + 1), Nat.choose (k i) (v i).val := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : Fin (d + 1) → Fin (m + 1) => v 0)
          (fun _ _ => Finset.mem_univ _)]
      rw [hpart]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_nbij'
        (fun v => fun i : Fin d =>
          if h : (v i.succ).val < m - a.val + 1 then ⟨(v i.succ).val, h⟩
          else ⟨0, Nat.zero_lt_succ _⟩)
        (fun w => Fin.cons a (fun i : Fin d => ⟨(w i).val, by have := (w i).isLt; omega⟩))
        ?_ ?_ ?_ ?_ ?_
      · intro v hv
        have hsum : ∑ j : Fin (d + 1), (v j).val = m := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
        have hv0 : v 0 = a := (Finset.mem_filter.mp hv).2
        rw [Fin.sum_univ_succ, hv0] at hsum
        have hlt_i : ∀ i : Fin d, (v i.succ).val < m - a.val + 1 := by
          intro i
          have hle : (v i.succ).val ≤ ∑ j : Fin d, (v j.succ).val :=
            Finset.single_le_sum (f := fun j : Fin d => (v j.succ).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hvals : (∑ i : Fin d, (if h : (v i.succ).val < m - a.val + 1 then (⟨(v i.succ).val, h⟩ : Fin (m - a.val + 1)) else ⟨0, Nat.zero_lt_succ _⟩).val) =
            ∑ i : Fin d, (v i.succ).val := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp [hlt_i i]
        rw [hvals]; omega
      · intro w hw
        have hsum : ∑ i : Fin d, (w i).val = m - a.val := (Finset.mem_filter.mp hw).2
        have hle : a.val ≤ m := Nat.le_of_lt_succ a.isLt
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_zero]
        refine ⟨?_, trivial⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      · intro v hv
        have hsum : ∑ j : Fin (d + 1), (v j).val = m := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
        have hv0 : v 0 = a := (Finset.mem_filter.mp hv).2
        rw [Fin.sum_univ_succ, hv0] at hsum
        have hlt_i : ∀ i : Fin d, (v i.succ).val < m - a.val + 1 := by
          intro i
          have hle : (v i.succ).val ≤ ∑ j : Fin d, (v j.succ).val :=
            Finset.single_le_sum (f := fun j : Fin d => (v j.succ).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        ext j
        refine Fin.cases ?_ ?_ j
        · simp [hv0]
        · intro i
          have hle_i : (v i.succ).val ≤ m - a.val := Nat.le_of_lt_succ (hlt_i i)
          simp [hle_i]
      · intro w hw
        ext i; simp [(w i).isLt]
      · intro v hv
        have hsum : ∑ j : Fin (d + 1), (v j).val = m := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
        have hv0 : v 0 = a := (Finset.mem_filter.mp hv).2
        rw [Fin.sum_univ_succ, hv0] at hsum
        have hlt_i : ∀ i : Fin d, (v i.succ).val < m - a.val + 1 := by
          intro i
          have hle : (v i.succ).val ≤ ∑ j : Fin d, (v j.succ).val :=
            Finset.single_le_sum (f := fun j : Fin d => (v j.succ).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        rw [Fin.prod_univ_succ, hv0]
        congr 1
        refine Finset.prod_congr rfl (fun i _ => ?_)
        simp [hlt_i i]
    rw [hsplit_rhs]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [ih (fun i => k i.succ) (m - a.val)]

lemma trialPhysicalMeasure_cell_diff {r q : ℝ} (hr0 : 0 < r) (hrq : r ≤ q)
    (hq : q ≤ (trialLargestCap : ℝ)) (j : ℕ) :
    trialPhysicalMeasure
        {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi q) = 0 ∧
          (X : Measure ℝ) (Set.Ioc r q) ≠ 0 ∧ trialCellIndex X = j} =
      ENNReal.ofReal (trialCellWeight q j - trialCellWeight r j) := by
  have hq0 : 0 < q := hr0.trans_le hrq
  have hr_cap : r ≤ (trialLargestCap : ℝ) := hrq.trans hq
  let A : Set (FiniteMeasure ℝ) :=
    {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi r) = 0 ∧ trialCellIndex X = j}
  let B : Set (FiniteMeasure ℝ) :=
    {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi q) = 0 ∧
      (X : Measure ℝ) (Set.Ioc r q) ≠ 0 ∧ trialCellIndex X = j}
  let C : Set (FiniteMeasure ℝ) :=
    {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi q) = 0 ∧ trialCellIndex X = j}
  have hunion : C = A ∪ B := by
    ext X
    simp only [A, B, C, Set.mem_union, Set.mem_ofPred_eq]
    have hsplit_set : Set.Ioi r = Set.Ioc r q ∪ Set.Ioi q := by
      ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hu; by_cases h : u ≤ q; exact Or.inl ⟨hu, h⟩; exact Or.inr (lt_of_not_ge h)
      · rintro (⟨hu, _⟩ | hu); exact hu; exact hrq.trans_lt hu
    have hdisj_set : Disjoint (Set.Ioc r q) (Set.Ioi q) := Set.Ioc_disjoint_Ioi_same
    have hmeas_add : (X : Measure ℝ) (Set.Ioi r) =
        (X : Measure ℝ) (Set.Ioc r q) + (X : Measure ℝ) (Set.Ioi q) := by
      rw [hsplit_set, measure_union hdisj_set measurableSet_Ioi]
    constructor
    · rintro ⟨hqX, hj⟩
      by_cases hIoc : (X : Measure ℝ) (Set.Ioc r q) = 0
      · left; exact ⟨by rw [hmeas_add, hIoc, hqX, add_zero], hj⟩
      · right; exact ⟨hqX, hIoc, hj⟩
    · rintro (⟨hrX, hj⟩ | ⟨hqX, _, hj⟩)
      · have hqX : (X : Measure ℝ) (Set.Ioi q) = 0 :=
          measure_mono_null (Set.Ioi_subset_Ioi hrq) hrX
        exact ⟨hqX, hj⟩
      · exact ⟨hqX, hj⟩
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro X hA hB
    exact hB.2.1 (measure_mono_null (fun u hu => hu.1) hA.1)
  have hB_meas : MeasurableSet B := by
    have h1 : MeasurableSet {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi q) = 0} :=
      (measurableSet_singleton 0).preimage ((Measure.measurable_coe measurableSet_Ioi).comp measurable_subtype_coe)
    have h2 : MeasurableSet {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioc r q) ≠ 0} :=
      ((measurableSet_singleton 0).preimage ((Measure.measurable_coe measurableSet_Ioc).comp measurable_subtype_coe)).compl
    have h3 : MeasurableSet {X : FiniteMeasure ℝ | trialCellIndex X = j} :=
      (measurableSet_singleton j).preimage measurable_trialCellIndex
    exact h1.inter (h2.inter h3)
  have hadd : trialPhysicalMeasure C = trialPhysicalMeasure A + trialPhysicalMeasure B := by
    rw [hunion, measure_union hdisj hB_meas]
  have hC : trialPhysicalMeasure C = ENNReal.ofReal (trialCellWeight q j) :=
    trialPhysicalMeasure_cell hq0 hq j
  have hA : trialPhysicalMeasure A = ENNReal.ofReal (trialCellWeight r j) :=
    trialPhysicalMeasure_cell hr0 hr_cap j
  rw [hC, hA] at hadd
  have hsub : trialPhysicalMeasure B =
      ENNReal.ofReal (trialCellWeight q j) - ENNReal.ofReal (trialCellWeight r j) := by
    have := congrArg (· - ENNReal.ofReal (trialCellWeight r j)) hadd
    rw [ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top] at this
    exact this.symm
  rw [hsub, ENNReal.ofReal_sub _ (trialCellWeight_nonneg r j)]

lemma physicalSourceFaceWeight_nonneg (Y : Fin 39 → FiniteMeasure ℝ) :
    0 ≤ physicalSourceFaceWeight Y := by
  unfold physicalSourceFaceWeight
  split_ifs
  · norm_num
  · exact le_max_of_le_left (abs_nonneg _)
  · exact abs_nonneg _

lemma physicalSourceFaceWeight_le_one (Y : Fin 39 → FiniteMeasure ℝ) :
    physicalSourceFaceWeight Y ≤ 1 := by
  unfold physicalSourceFaceWeight
  split_ifs
  · norm_num
  · norm_num
  · norm_num

lemma physicalSourceFaceWeight_le_cell (Y : Fin 39 → FiniteMeasure ℝ) :
    physicalSourceFaceWeight Y ≤
      if ∑ k : Fin 39, trialCellIndex (Y k) ≤ 89524 then (1 : ℝ)
      else if ∑ k : Fin 39, trialCellIndex (Y k) ≤ 89914 then (24777924435 / 25000000000 : ℝ)
      else (843183 / 1000000000 : ℝ) := by
  unfold physicalSourceFaceWeight
  by_cases hsum1 : ∑ k : Fin 39, trialCellIndex (Y k) ≤ 89524
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hsum1)]
    by_cases hb : trialBaseMask Y = 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
      by_cases he : trialEnlargedMask Y = 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true he)]; norm_num
      · rw [ite_eq_right_of_eq_false _ _ (eq_false he)]; norm_num
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hsum1)]
    have hbase0 : trialBaseMask Y = 0 := by
      unfold trialBaseMask; dsimp only
      have hnot : ¬ (∑ k : Fin 39, trialCellIndex (Y k) ≤ 89524 ∧
          ∀ k : Fin 39, (Y k : Measure ℝ)
            (Set.Ioi (((if ∑ j : Fin 39, trialCellIndex (Y j) ≤ 84930 then (68225 : ℕ)
              else if ∑ j : Fin 39, trialCellIndex (Y j) ≤ 87194 then 44781 else 35265 : ℕ) : ℝ) * (trialMesh : ℝ))) = 0) :=
        fun h => hsum1 h.1
      exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
    have hbase_ne : trialBaseMask Y ≠ 1 := by rw [hbase0]; norm_num
    rw [ite_eq_right_of_eq_false _ _ (eq_false hbase_ne)]
    by_cases hsum2 : ∑ k : Fin 39, trialCellIndex (Y k) ≤ 89914
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hsum2)]
      by_cases he : trialEnlargedMask Y = 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true he)]; norm_num
      · rw [ite_eq_right_of_eq_false _ _ (eq_false he)]; norm_num
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hsum2)]
      have henl0 : trialEnlargedMask Y = 0 := by
        unfold trialEnlargedMask; dsimp only
        have hnot : ¬ (∑ k : Fin 39, trialCellIndex (Y k) ≤ 89914 ∧
            ∀ k : Fin 39, (Y k : Measure ℝ)
              (Set.Ioi (((if ∑ j : Fin 39, trialCellIndex (Y j) ≤ 85161 then (68225 : ℕ)
                else if ∑ j : Fin 39, trialCellIndex (Y j) ≤ 87249 then 44976 else 35419 : ℕ) : ℝ) * (trialMesh : ℝ))) = 0) :=
          fun h => hsum2 h.1
        exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
      have henl_ne : trialEnlargedMask Y ≠ 1 := by rw [henl0]; norm_num
      rw [ite_eq_right_of_eq_false _ _ (eq_false henl_ne)]
      norm_num

lemma trialStepFunction_sq_le_cell (X : Fin 40 → FiniteMeasure ℝ) :
    trialStepFunction X ^ 2 ≤
      (∏ i : Fin 40, (trialProfileValue (trialCellIndex (X i)) : ℝ) ^ 2) *
        trialPolyCell (fun k => trialCellIndex (X k)) ^ 2 := by
  rw [trialStepFunction_eq_cellExpression]
  change (trialOuterMask X *
      (∏ i : Fin 40, (trialProfileValue (trialCellIndex (X i)) : ℝ)) *
      trialPolyCell (fun k => trialCellIndex (X k))) ^ 2 ≤ _
  have hmask : trialOuterMask X = 0 ∨ trialOuterMask X = 1 := by
    rw [trialOuterMask_eq]
    by_cases h : (∑ i : Fin 40, trialCellIndex (X i)) ≤ 98263 ∧
        ∀ i : Fin 40, (X i : Measure ℝ) (Set.Ioi ((trialOuterCapIdx (∑ j : Fin 40, trialCellIndex (X j)) : ℝ) * (trialMesh : ℝ))) = 0
    · right; exact ite_eq_left_of_eq_true _ _ (eq_true h)
    · left; exact ite_eq_right_of_eq_false _ _ (eq_false h)
  rcases hmask with h0 | h1
  · rw [h0, zero_mul, zero_mul, zero_pow two_ne_zero]
    exact mul_nonneg (Finset.prod_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _)
  · rw [h1, one_mul, mul_pow, Finset.prod_pow]

/-- Cumulative outer-shell marginal prefix for shell index `s : Fin 3`:
`s = 0` is shell 0 (`cap = 68225`), `s = 1` is shells `0 + 1` (`cap = 49152`),
`s = 2` is shells `0 + 1 + 2` (`cap = 46580`). -/
noncomputable def outerShellPrefix (s : Fin 3) (j : Fin 39 → ℕ) : ℝ :=
  match s.val with
  | 0 => trialShellMarginal ((68225 : ℝ) * (trialMesh : ℝ)) (fun r => r ≤ 89196) j
  | 1 => trialShellMarginal ((68225 : ℝ) * (trialMesh : ℝ)) (fun r => r ≤ 89196) j +
      trialShellMarginal ((49152 : ℝ) * (trialMesh : ℝ)) (fun r => 89196 < r ∧ r ≤ 95598) j
  | _ => trialShellMarginal ((68225 : ℝ) * (trialMesh : ℝ)) (fun r => r ≤ 89196) j +
      trialShellMarginal ((49152 : ℝ) * (trialMesh : ℝ)) (fun r => 89196 < r ∧ r ≤ 95598) j +
      trialShellMarginal ((46580 : ℝ) * (trialMesh : ℝ)) (fun r => 95598 < r ∧ r ≤ 98263) j

lemma trialMarginal_sq_le_sum_shells (i : Fin 40) (Y : Fin 39 → FiniteMeasure ℝ) :
    trialMarginal i Y ^ 2 ≤
      ∑ s : Fin 3, outerShellPrefix s (fun k => trialCellIndex (Y k)) ^ 2 := by
  rw [trialMarginal_eq_sum_shells]
  set j : Fin 39 → ℕ := fun k => trialCellIndex (Y k)
  set a0 := trialShellMarginal ((68225 : ℝ) * (trialMesh : ℝ)) (fun r => r ≤ 89196) j
  set a1 := trialShellMarginal ((49152 : ℝ) * (trialMesh : ℝ)) (fun r => 89196 < r ∧ r ≤ 95598) j
  set a2 := trialShellMarginal ((46580 : ℝ) * (trialMesh : ℝ)) (fun r => 95598 < r ∧ r ≤ 98263) j
  have hsum_exp : ∑ s : Fin 3, outerShellPrefix s j ^ 2 =
      a0 ^ 2 + (a0 + a1) ^ 2 + (a0 + a1 + a2) ^ 2 := by
    rw [Fin.sum_univ_three]
    rfl
  rw [hsum_exp]
  have h68_of_49 : (∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((49152 : ℝ) * (trialMesh : ℝ))) = 0) →
      (∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((68225 : ℝ) * (trialMesh : ℝ))) = 0) := by
    intro h k
    refine measure_mono_null (Set.Ioi_subset_Ioi ?_) (h k)
    have hh := trialMesh_pos
    nlinarith
  have h49_of_46 : (∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((46580 : ℝ) * (trialMesh : ℝ))) = 0) →
      (∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((49152 : ℝ) * (trialMesh : ℝ))) = 0) := by
    intro h k
    refine measure_mono_null (Set.Ioi_subset_Ioi ?_) (h k)
    have hh := trialMesh_pos
    nlinarith
  by_cases h46 : ∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((46580 : ℝ) * (trialMesh : ℝ))) = 0
  · have h49 := h49_of_46 h46
    have h68 := h68_of_49 h49
    rw [ite_eq_left_of_eq_true _ _ (eq_true h68),
      ite_eq_left_of_eq_true _ _ (eq_true h49),
      ite_eq_left_of_eq_true _ _ (eq_true h46)]
    nlinarith [sq_nonneg a0, sq_nonneg (a0 + a1)]
  · by_cases h49 : ∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((49152 : ℝ) * (trialMesh : ℝ))) = 0
    · have h68 := h68_of_49 h49
      rw [ite_eq_left_of_eq_true _ _ (eq_true h68),
        ite_eq_left_of_eq_true _ _ (eq_true h49),
        ite_eq_right_of_eq_false _ _ (eq_false h46), add_zero]
      nlinarith [sq_nonneg a0, sq_nonneg (a0 + a1 + a2)]
    · by_cases h68 : ∀ k : Fin 39, (Y k : Measure ℝ) (Set.Ioi ((68225 : ℝ) * (trialMesh : ℝ))) = 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h68),
          ite_eq_right_of_eq_false _ _ (eq_false h49),
          ite_eq_right_of_eq_false _ _ (eq_false h46), add_zero, add_zero]
        nlinarith [sq_nonneg (a0 + a1), sq_nonneg (a0 + a1 + a2)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h68),
          ite_eq_right_of_eq_false _ _ (eq_false h49),
          ite_eq_right_of_eq_false _ _ (eq_false h46), add_zero, add_zero]
        nlinarith [sq_nonneg a0, sq_nonneg (a0 + a1), sq_nonneg (a0 + a1 + a2)]

end SourceCoverReduction

end PrimeGap186
