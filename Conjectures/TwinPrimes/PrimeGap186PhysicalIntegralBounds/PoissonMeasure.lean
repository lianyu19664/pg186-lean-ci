import Conjectures.EmberEdisonNumberTheory.PrimeGap186PhysicalIntegralInterface.Measures
import Conjectures.EmberEdisonNumberTheory.PrimeGap186PhysicalIntegralInterface.Trial

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set

namespace PrimeGap186

lemma finiteMeasure_finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → FiniteMeasure ℝ) (A : Set ℝ) :
    (((∑ i ∈ s, f i : FiniteMeasure ℝ) : Measure ℝ) A) = ∑ i ∈ s, ((f i : Measure ℝ) A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a + ∑ i ∈ s, f i).toMeasure A = (f a).toMeasure A + ∑ x ∈ s, (f x).toMeasure A
    rw [FiniteMeasure.toMeasure_add, FunLike.coe_add, Pi.add_apply]
    congr 1

lemma weightedEmpirical_apply (n : ℕ) (x : Fin n → ℝ) (s : Set ℝ) :
    ((weightedEmpirical n x : FiniteMeasure ℝ) : Measure ℝ) s =
      ∑ i : Fin n, ENNReal.ofReal (x i) * Measure.dirac (x i) s := by
  classical
  unfold weightedEmpirical
  rw [finiteMeasure_finset_sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  let atom : FiniteMeasure ℝ := ⟨Measure.dirac (x i), inferInstance⟩
  change ((x i).toNNReal • atom).toMeasure s = _
  rw [FiniteMeasure.toMeasure_smul]
  change ((x i).toNNReal : ℝ≥0∞) * Measure.dirac (x i) s = _
  rfl

lemma weightedEmpirical_mass (n : ℕ) (x : Fin n → ℝ) :
    (weightedEmpirical n x).mass = ∑ i : Fin n, (x i).toNNReal := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass, weightedEmpirical_apply]
  simp [ENNReal.ofReal]

lemma measurable_weightedEmpirical_pair :
    Measurable (fun p : ℕ × (ℕ → ℝ) =>
      weightedEmpirical p.1 (fun i : Fin p.1 => p.2 i.val)) := by
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hcur : ∀ n : ℕ, Measurable (fun x : ℕ → ℝ =>
      ((weightedEmpirical n (fun i : Fin n => x i.val) : FiniteMeasure ℝ) : Measure ℝ) s) := by
    intro n
    have hfun : (fun x : ℕ → ℝ =>
        ((weightedEmpirical n (fun i : Fin n => x i.val) : FiniteMeasure ℝ) : Measure ℝ) s) =
        fun x => ∑ i : Fin n, ENNReal.ofReal (x i.val) * Measure.dirac (x i.val) s := by
      ext x
      exact weightedEmpirical_apply n (fun i => x i.val) s
    rw [hfun]
    refine Finset.measurable_sum Finset.univ (fun i _ => ?_)
    refine Measurable.mul ?_ ?_
    · exact ENNReal.measurable_ofReal.comp (measurable_pi_apply i.val)
    · exact (Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp (measurable_pi_apply i.val))
  exact measurable_from_prod_countable_right hcur

instance isProbabilityMeasure_finitePoissonLaw (μ : FiniteMeasure ℝ) :
    IsProbabilityMeasure (finitePoissonLaw μ) := by
  unfold finitePoissonLaw
  refine ⟨?_⟩
  rw [Measure.map_apply measurable_weightedEmpirical_pair MeasurableSet.univ, Set.preimage_univ]
  exact measure_univ

lemma measurable_finiteFragments :
    Measurable finiteFragments := by
  classical
  have hsum : Measurable (fun ω : ℤ → FiniteMeasure ℝ =>
      Measure.sum (fun k : ℤ => (ω k : Measure ℝ))) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have hfun : (fun ω : ℤ → FiniteMeasure ℝ =>
        (Measure.sum (fun k : ℤ => (ω k : Measure ℝ))) s) =
        fun ω => ⨆ t : Finset ℤ, ∑ k ∈ t, ((ω k : Measure ℝ) s) := by
      ext ω
      rw [Measure.sum_apply _ hs, tsum_eq_iSup_sum]
    rw [hfun]
    refine Measurable.iSup (fun t => Finset.measurable_sum t (fun k _ => ?_))
    exact (Measure.measurable_coe hs).comp (measurable_subtype_coe.comp (measurable_pi_apply k))
  have hset : MeasurableSet {ω : ℤ → FiniteMeasure ℝ |
      IsFiniteMeasure (Measure.sum (fun k : ℤ => (ω k : Measure ℝ)))} :=
    hsum FiniteMeasure.measurableSet_isFiniteMeasure
  refine Measurable.subtype_mk ?_
  change Measurable (fun ω : ℤ → FiniteMeasure ℝ => (finiteFragments ω : Measure ℝ))
  have hcoe : (fun ω : ℤ → FiniteMeasure ℝ => (finiteFragments ω : Measure ℝ)) =
      Set.piecewise {ω | IsFiniteMeasure (Measure.sum (fun k : ℤ => (ω k : Measure ℝ)))}
        (fun ω => Measure.sum (fun k : ℤ => (ω k : Measure ℝ)))
        (fun _ => (0 : Measure ℝ)) := by
    ext ω s
    by_cases h : IsFiniteMeasure (Measure.sum (fun k : ℤ => (ω k : Measure ℝ)))
    · simp [finiteFragments, h, Set.piecewise]
    · simp [finiteFragments, h, Set.piecewise]
  rw [hcoe]
  exact Measurable.piecewise hset hsum measurable_const

instance isProbabilityMeasure_fragmentLaw (ζ : ℝ) :
    IsProbabilityMeasure (fragmentLaw ζ) := by
  unfold fragmentLaw
  refine ⟨?_⟩
  rw [Measure.map_apply measurable_finiteFragments MeasurableSet.univ, Set.preimage_univ]
  exact measure_univ

lemma cappedDyadicIntensity_toMeasure (ζ : ℝ) (k : ℤ) :
    ((cappedDyadicIntensity ζ k : FiniteMeasure ℝ) : Measure ℝ) =
      ((volume.restrict (Set.Ioc (0 : ℝ) ζ)).withDensity
        (fun u : ℝ => ENNReal.ofReal (1 / u))).restrict
        (Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) :=
  rfl

lemma cappedDyadicIntensity_eq_zero_of_le {ζ : ℝ} {k : ℤ} (hζ : ζ ≤ (2 : ℝ) ^ k) :
    cappedDyadicIntensity ζ k = 0 := by
  apply Subtype.ext
  change ((cappedDyadicIntensity ζ k : FiniteMeasure ℝ) : Measure ℝ) = 0
  rw [cappedDyadicIntensity_toMeasure, restrict_withDensity measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc]
  have hempty : Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ∩ Set.Ioc (0 : ℝ) ζ = ∅ := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨h1, _⟩, ⟨_, h2⟩⟩
    linarith
  rw [hempty, Measure.restrict_empty, withDensity_zero_left]

lemma cappedDyadicIntensity_eq_of_le {c ζ : ℝ} {k : ℤ}
    (hcζ : c ≤ ζ) (hk : (2 : ℝ) ^ (k + 1) ≤ c) :
    cappedDyadicIntensity c k = cappedDyadicIntensity ζ k := by
  apply Subtype.ext
  change ((cappedDyadicIntensity c k : FiniteMeasure ℝ) : Measure ℝ) =
    ((cappedDyadicIntensity ζ k : FiniteMeasure ℝ) : Measure ℝ)
  rw [cappedDyadicIntensity_toMeasure, cappedDyadicIntensity_toMeasure,
    restrict_withDensity measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    restrict_withDensity measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
  have hsub : Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ∩ Set.Ioc (0 : ℝ) c =
      Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ∩ Set.Ioc (0 : ℝ) ζ := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨⟨h1, h2⟩, ⟨h3, h4.trans hcζ⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, _⟩⟩
      exact ⟨⟨h1, h2⟩, ⟨h3, h2.trans hk⟩⟩
  rw [hsub]

lemma cappedDyadicIntensity_mass_eq_of_gt {ζ : ℝ} {k : ℤ} (hζ : (2 : ℝ) ^ k < ζ) :
    ((cappedDyadicIntensity ζ k).mass : ℝ) =
      Real.log (min ζ ((2 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ k) := by
  have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have hmin_gt : (2 : ℝ) ^ k < min ζ ((2 : ℝ) ^ (k + 1)) := by
    refine lt_min hζ ?_
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    linarith
  have hmin_pos : 0 < min ζ ((2 : ℝ) ^ (k + 1)) := hkpos.trans hmin_gt
  have hinter : Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ∩ Set.Ioc (0 : ℝ) ζ =
      Set.Ioc ((2 : ℝ) ^ k) (min ζ ((2 : ℝ) ^ (k + 1))) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Ioc, le_min_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨_, h4⟩⟩
      exact ⟨h1, h4, h2⟩
    · rintro ⟨h1, h4, h2⟩
      exact ⟨⟨h1, h2⟩, ⟨hkpos.trans h1, h4⟩⟩
  have hmass_enn : ((cappedDyadicIntensity ζ k).mass : ℝ≥0∞) =
      ∫⁻ u in Set.Ioc ((2 : ℝ) ^ k) (min ζ ((2 : ℝ) ^ (k + 1))), ENNReal.ofReal (1 / u) := by
    rw [FiniteMeasure.ennreal_mass, cappedDyadicIntensity_toMeasure,
      restrict_withDensity measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      hinter, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnonneg : ∀ u ∈ Set.Ioc ((2 : ℝ) ^ k) (min ζ ((2 : ℝ) ^ (k + 1))), 0 ≤ 1 / u := by
    intro u hu
    exact one_div_nonneg.mpr (hkpos.trans hu.1).le
  have hint_eq : ∫ u in Set.Ioc ((2 : ℝ) ^ k) (min ζ ((2 : ℝ) ^ (k + 1))), (1 / u) =
      Real.log (min ζ ((2 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ k) := by
    rw [← intervalIntegral.integral_of_le hmin_gt.le]
    simpa [one_div] using
      (integral_inv_of_pos hkpos hmin_pos :
        ∫ x in ((2 : ℝ) ^ k)..(min ζ ((2 : ℝ) ^ (k + 1))), x⁻¹ =
          Real.log (min ζ ((2 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ k))
  have hint : IntegrableOn (fun u : ℝ => 1 / u) (Set.Ioc ((2 : ℝ) ^ k) (min ζ ((2 : ℝ) ^ (k + 1)))) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hmin_gt.le]
    refine ContinuousOn.intervalIntegrable ?_
    intro u hu
    rw [Set.uIcc_of_le hmin_gt.le] at hu
    exact continuousAt_const.div continuousAt_id (hkpos.trans_le hu.1).ne' |>.continuousWithinAt
  have hreal : (∫⁻ u in Set.Ioc ((2 : ℝ) ^ k) (min ζ ((2 : ℝ) ^ (k + 1))), ENNReal.ofReal (1 / u)).toReal =
      ∫ u in Set.Ioc ((2 : ℝ) ^ k) (min ζ ((2 : ℝ) ^ (k + 1))), (1 / u) := by
    rw [integral_eq_lintegral_of_nonneg_ae]
    · exact ae_restrict_of_forall_mem measurableSet_Ioc hnonneg
    · exact hint.aestronglyMeasurable
  have hcoe : ((cappedDyadicIntensity ζ k).mass : ℝ) =
      ((cappedDyadicIntensity ζ k).mass : ℝ≥0∞).toReal := rfl
  rw [hcoe, hmass_enn, hreal, hint_eq]

end PrimeGap186
