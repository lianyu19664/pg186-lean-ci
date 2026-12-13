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

namespace PrimeGap186

lemma measurable_weightedEmpirical (n : ℕ) :
    Measurable (weightedEmpirical n) := by
  apply Measurable.subtype_mk
  change Measurable (fun x : Fin n → ℝ => (weightedEmpirical n x : Measure ℝ))
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hfun : (fun x : Fin n → ℝ => ((weightedEmpirical n x : FiniteMeasure ℝ) : Measure ℝ) s) =
      fun x => ∑ i : Fin n, ENNReal.ofReal (x i) * Measure.dirac (x i) s := by
    ext x
    exact weightedEmpirical_apply n x s
  rw [hfun]
  refine Finset.measurable_sum Finset.univ (fun i _ => ?_)
  exact (ENNReal.measurable_ofReal.comp (measurable_pi_apply i)).mul
    ((Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp (measurable_pi_apply i)))

lemma infinitePi_map_fin (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => ν)).map (fun (x : ℕ → ℝ) (i : Fin n) => x i.val) =
      Measure.pi (fun _ : Fin n => ν) := by
  let e : (Finset.range n : Type) ≃ Fin n :=
    { toFun := fun k => ⟨k.1, Finset.mem_range.mp k.2⟩
      invFun := fun i => ⟨i.1, Finset.mem_range.mpr i.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hcomp : (fun (x : ℕ → ℝ) (i : Fin n) => x i.val) =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e) ∘ (Finset.range n).restrict := by
    ext x i
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, e, Finset.restrict]
  rw [hcomp, ← Measure.map_map (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e).measurable
    (Finset.measurable_restrict (Finset.range n)), Measure.infinitePi_map_restrict]
  exact (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n => ν) e).map_eq

lemma finitePoissonLaw_apply (μ : FiniteMeasure ℝ) {A : Set (FiniteMeasure ℝ)}
    (hA : MeasurableSet A) :
    finitePoissonLaw μ A =
      ∑' n : ℕ,
        ENNReal.ofReal (Real.exp (-(μ.mass : ℝ)) * (μ.mass : ℝ) ^ n / (Nat.factorial n : ℝ)) *
          (Measure.pi (fun _ : Fin n => (μ.normalize : Measure ℝ)))
            {x : Fin n → ℝ | weightedEmpirical n x ∈ A} := by
  unfold finitePoissonLaw
  rw [Measure.map_apply measurable_weightedEmpirical_pair hA]
  rw [Measure.prod_apply (measurable_weightedEmpirical_pair hA)]
  rw [ProbabilityTheory.poissonMeasure, lintegral_sum_measure]
  refine tsum_congr (fun n => ?_)
  rw [lintegral_smul_measure, lintegral_dirac]
  congr 1
  have hmeas : Measurable (fun (x : ℕ → ℝ) (i : Fin n) => x i.val) :=
    Measurable.of_eval (fun i => measurable_pi_apply i.val)
  have hpre : Prod.mk n ⁻¹' ((fun p : ℕ × (ℕ → ℝ) =>
      weightedEmpirical p.1 (fun i : Fin p.1 => p.2 i.val)) ⁻¹' A) =
      (fun (x : ℕ → ℝ) (i : Fin n) => x i.val) ⁻¹' (weightedEmpirical n ⁻¹' A) := by
    ext x
    rfl
  rw [hpre, ← Measure.map_apply hmeas (measurable_weightedEmpirical n hA),
    infinitePi_map_fin (μ.normalize : Measure ℝ) n]
  rfl

lemma measure_pi_fin_zero_eq (ν₁ ν₂ : Measure ℝ) [SigmaFinite ν₁] [SigmaFinite ν₂] :
    Measure.pi (fun _ : Fin 0 => ν₁) = Measure.pi (fun _ : Fin 0 => ν₂) := by
  symm
  refine Measure.pi_eq (fun s _ => ?_)
  rw [Measure.pi_pi]
  simp

lemma measure_pi_smul_const (c : ℝ≥0∞) (hc : c ≠ ∞) (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ) :
    Measure.pi (fun _ : Fin n => c • ν) = c ^ n • Measure.pi (fun _ : Fin n => ν) := by
  have : IsFiniteMeasure (c • ν) := ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top ν _)⟩
  refine Measure.pi_eq (fun s _ => ?_)
  rw [smul_apply, smul_eq_mul, Measure.pi_pi]
  simp [smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma finitePoissonLaw_zero :
    finitePoissonLaw 0 = Measure.dirac 0 := by
  classical
  ext A hA
  rw [finitePoissonLaw_apply 0 hA, Measure.dirac_apply' 0 hA]
  have hterm : ∀ n : ℕ, n ≠ 0 →
      ENNReal.ofReal (Real.exp (-((0 : FiniteMeasure ℝ).mass : ℝ)) *
          ((0 : FiniteMeasure ℝ).mass : ℝ) ^ n / (Nat.factorial n : ℝ)) *
        (Measure.pi (fun _ : Fin n => ((0 : FiniteMeasure ℝ).normalize : Measure ℝ)))
          {x : Fin n → ℝ | weightedEmpirical n x ∈ A} = 0 := by
    intro n hn
    simp [zero_pow hn]
  rw [tsum_eq_single 0 hterm]
  have hzero_emp : ∀ x : Fin 0 → ℝ, weightedEmpirical 0 x = 0 := by
    intro x
    simp [weightedEmpirical]
  have hset : {x : Fin 0 → ℝ | weightedEmpirical 0 x ∈ A} =
      if (0 : FiniteMeasure ℝ) ∈ A then Set.univ else ∅ := by
    ext x
    by_cases h0 : (0 : FiniteMeasure ℝ) ∈ A <;> simp [hzero_emp, h0]
  rw [hset]
  by_cases h0 : (0 : FiniteMeasure ℝ) ∈ A <;> simp [h0]

lemma measurableSet_Ioi_eq_zero (c : ℝ) :
    MeasurableSet {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0} := by
  have hmeas : Measurable (fun X : FiniteMeasure ℝ => (X : Measure ℝ) (Set.Ioi c)) :=
    (Measure.measurable_coe measurableSet_Ioi).comp measurable_subtype_coe
  exact hmeas (measurableSet_singleton (0 : ℝ≥0∞))

lemma finitePoissonLaw_restrict_Ioi_eq_zero (μ : FiniteMeasure ℝ) (c : ℝ)
    (hpos : (μ : Measure ℝ) (Set.Iic 0) = 0) :
    (finitePoissonLaw μ).restrict {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0} =
      ENNReal.ofReal (Real.exp (-((μ : Measure ℝ) (Set.Ioi c)).toReal)) •
        finitePoissonLaw ⟨(μ : Measure ℝ).restrict (Set.Iic c), inferInstance⟩ := by
  let μle : FiniteMeasure ℝ := ⟨(μ : Measure ℝ).restrict (Set.Iic c), inferInstance⟩
  let S : Set (FiniteMeasure ℝ) := {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0}
  have hS : MeasurableSet S := measurableSet_Ioi_eq_zero c
  ext A hA
  rw [Measure.restrict_apply hA, smul_apply, smul_eq_mul]
  rw [finitePoissonLaw_apply μ (hA.inter hS), finitePoissonLaw_apply μle hA,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  have hIoi_fin : (μ : Measure ℝ) (Set.Ioi c) ≠ ∞ := measure_ne_top _ _
  have hIic_fin : (μ : Measure ℝ) (Set.Iic c) ≠ ∞ := measure_ne_top _ _
  have hmass_split : (μ.mass : ℝ) = (μle.mass : ℝ) + ((μ : Measure ℝ) (Set.Ioi c)).toReal := by
    have hunion : (μ : Measure ℝ) Set.univ =
        (μ : Measure ℝ) (Set.Iic c) + (μ : Measure ℝ) (Set.Ioi c) := by
      rw [← measure_union (Set.disjoint_left.mpr (fun x hx1 hx2 => not_lt.mpr hx1 hx2))
        measurableSet_Ioi, Set.Iic_union_Ioi]
    have h1 : (μ.mass : ℝ) = ((μ : Measure ℝ) Set.univ).toReal := by
      rw [← FiniteMeasure.ennreal_mass]; rfl
    have h2 : (μle.mass : ℝ) = ((μ : Measure ℝ) (Set.Iic c)).toReal := by
      have hm : (μle.mass : ℝ≥0∞) = (μle : Measure ℝ) Set.univ := μle.ennreal_mass
      have h2' : (μle.mass : ℝ) = ((μle.mass : ℝ≥0∞)).toReal := rfl
      rw [h2', hm]
      change (((μ : Measure ℝ).restrict (Set.Iic c)) Set.univ).toReal = _
      rw [Measure.restrict_apply_univ]
    rw [h1, h2, hunion, ENNReal.toReal_add hIic_fin hIoi_fin]
  have hIoi_eq : ((μ : Measure ℝ) (Set.Ioi c)).toReal = (μ.mass : ℝ) - (μle.mass : ℝ) := by
    linarith
  by_cases hμ0 : μ.mass = 0
  · have hμ_zero : (μ : Measure ℝ) = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← FiniteMeasure.ennreal_mass, hμ0]; rfl
    have hμle0 : μle.mass = 0 := by
      apply ENNReal.coe_injective
      rw [FiniteMeasure.ennreal_mass]
      change ((μ : Measure ℝ).restrict (Set.Iic c)) Set.univ = 0
      rw [hμ_zero, Measure.restrict_zero]; rfl
    have hIoi0 : ((μ : Measure ℝ) (Set.Ioi c)).toReal = 0 := by
      rw [hμ_zero]; simp
    cases n with
    | zero =>
      simp only [hμ0, hμle0, hIoi0, NNReal.coe_zero, neg_zero, Real.exp_zero, pow_zero,
        Nat.factorial_zero, Nat.cast_one, mul_one, div_one, ENNReal.ofReal_one, one_mul]
      have h0eq : {x : Fin 0 → ℝ | weightedEmpirical 0 x ∈ A ∩ S} =
          {x : Fin 0 → ℝ | weightedEmpirical 0 x ∈ A} := by
        ext x
        have hzero : weightedEmpirical 0 x = 0 := by simp [weightedEmpirical]
        have h0S : (0 : FiniteMeasure ℝ) ∈ S := by simp [S]
        simp [hzero, h0S]
      rw [h0eq, measure_pi_fin_zero_eq (μ.normalize : Measure ℝ) (μle.normalize : Measure ℝ)]
    | succ m =>
      simp [hμ0, hμle0, zero_pow (Nat.succ_ne_zero m)]
  · have hμ_ne : μ ≠ 0 := by
      intro h; apply hμ0; rw [h]; simp
    have hnorm_eq : (μ.normalize : Measure ℝ) = (μ.mass : ℝ≥0∞)⁻¹ • (μ : Measure ℝ) := by
      have h := μ.toMeasure_normalize_eq_of_ne_zero hμ_ne
      rw [h]
      ext s _
      simp [ENNReal.smul_def, ENNReal.coe_inv hμ0]
    have hnorm_pos : (μ.normalize : Measure ℝ) (Set.Iic 0) = 0 := by
      rw [hnorm_eq, smul_apply, smul_eq_mul, hpos, mul_zero]
    have hae_pos : ∀ᵐ (x : Fin n → ℝ) ∂(Measure.pi (fun _ : Fin n => (μ.normalize : Measure ℝ))),
        ∀ i : Fin n, 0 < x i := by
      rw [ae_all_iff]
      intro i
      have hproj : Measure.map (fun x : Fin n → ℝ => x i)
          (Measure.pi (fun _ : Fin n => (μ.normalize : Measure ℝ))) = (μ.normalize : Measure ℝ) :=
        (MeasureTheory.measurePreserving_eval (fun _ : Fin n => (μ.normalize : Measure ℝ)) i).map_eq
      have h0 : (Measure.pi (fun _ : Fin n => (μ.normalize : Measure ℝ))) {x | ¬ 0 < x i} = 0 := by
        have hset : {x : Fin n → ℝ | ¬ 0 < x i} = (fun x : Fin n → ℝ => x i) ⁻¹' Set.Iic 0 := by
          ext x; simp [not_lt]
        rw [hset, ← Measure.map_apply (measurable_pi_apply i) measurableSet_Iic, hproj, hnorm_pos]
      exact measure_mono_null (fun x hx => hx) h0
    have hset_ae : {x : Fin n → ℝ | weightedEmpirical n x ∈ A ∩ S} =ᵐ[Measure.pi (fun _ : Fin n => (μ.normalize : Measure ℝ))]
        ((weightedEmpirical n ⁻¹' A) ∩ Set.univ.pi (fun _ : Fin n => Set.Iic c)) := by
      filter_upwards [hae_pos] with x hx
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ_pi,
        Set.mem_Iic, S]
      refine and_congr_right (fun _ => ?_)
      rw [weightedEmpirical_apply, Finset.sum_eq_zero_iff]
      constructor
      · intro h i
        have hi := h i (Finset.mem_univ i)
        rw [mul_eq_zero] at hi
        rcases hi with h1 | h2
        · exfalso
          exact (ENNReal.ofReal_pos.mpr (hx i)).ne' h1
        · by_contra hgt
          push Not at hgt
          rw [Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_of_mem hgt] at h2
          exact one_ne_zero h2
      · intro h i _
        have hnot : x i ∉ Set.Ioi c := not_lt.mpr (h i)
        rw [Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_of_notMem hnot, mul_zero]
    rw [measure_congr hset_ae]
    have hpi_restrict :
        (Measure.pi (fun _ : Fin n => (μ.normalize : Measure ℝ)))
          ((weightedEmpirical n ⁻¹' A) ∩ Set.univ.pi (fun _ : Fin n => Set.Iic c)) =
        (Measure.pi (fun _ : Fin n => ((μ.normalize : Measure ℝ).restrict (Set.Iic c))))
          (weightedEmpirical n ⁻¹' A) := by
      rw [← Measure.restrict_apply (measurable_weightedEmpirical n hA), Measure.restrict_pi_pi]
    rw [hpi_restrict]
    by_cases hle0 : μle.mass = 0
    · have hle_zero : (μle : Measure ℝ) = 0 := by
        rw [← Measure.measure_univ_eq_zero, ← FiniteMeasure.ennreal_mass, hle0]; rfl
      have hrest0 : (μ.normalize : Measure ℝ).restrict (Set.Iic c) = 0 := by
        rw [hnorm_eq, Measure.restrict_smul]
        change (μ.mass : ℝ≥0∞)⁻¹ • (μle : Measure ℝ) = 0
        rw [hle_zero, smul_zero]
      cases n with
      | zero =>
        have hIoi_eq' : ((μ : Measure ℝ) (Set.Ioi c)).toReal = (μ.mass : ℝ) := by
          rw [hIoi_eq, hle0]; simp
        simp only [hle0, hIoi_eq', NNReal.coe_zero, neg_zero, Real.exp_zero, pow_zero,
          Nat.factorial_zero, Nat.cast_one, mul_one, div_one, ENNReal.ofReal_one, one_mul]
        exact congrArg (fun m : Measure (Fin 0 → ℝ) => ENNReal.ofReal (Real.exp (-↑μ.mass)) * m (weightedEmpirical 0 ⁻¹' A))
          (measure_pi_fin_zero_eq _ _)
      | succ m =>
        have hpi0 : Measure.pi (fun _ : Fin (m + 1) => ((μ.normalize : Measure ℝ).restrict (Set.Iic c))) = 0 := by
          rw [hrest0]
          refine Measure.pi_eq (fun s _ => ?_)
          simp
        rw [hpi0]
        simp [hle0, zero_pow (Nat.succ_ne_zero m)]
    · have hμ_pos : (0 : ℝ) < (μ.mass : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hμ0)
      have hle_pos : (0 : ℝ) < (μle.mass : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hle0)
      have hle_ne : μle ≠ 0 := by
        intro h; apply hle0; rw [h]; simp
      have hnorm_le_eq : (μle.normalize : Measure ℝ) = (μle.mass : ℝ≥0∞)⁻¹ • (μle : Measure ℝ) := by
        have h := μle.toMeasure_normalize_eq_of_ne_zero hle_ne
        rw [h]
        ext s _
        simp [ENNReal.smul_def, ENNReal.coe_inv hle0]
      have hscale : ((μ.normalize : Measure ℝ).restrict (Set.Iic c)) =
          ENNReal.ofReal ((μle.mass : ℝ) / (μ.mass : ℝ)) • (μle.normalize : Measure ℝ) := by
        rw [hnorm_eq, hnorm_le_eq, Measure.restrict_smul]
        change (μ.mass : ℝ≥0∞)⁻¹ • (μle : Measure ℝ) =
          ENNReal.ofReal ((μle.mass : ℝ) / (μ.mass : ℝ)) • ((μle.mass : ℝ≥0∞)⁻¹ • (μle : Measure ℝ))
        rw [smul_smul]
        congr 1
        rw [ENNReal.ofReal_div_of_pos hμ_pos, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
          div_eq_mul_inv, mul_comm (μle.mass : ℝ≥0∞), mul_assoc,
          ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hle0) ENNReal.coe_ne_top, mul_one]
      have hpi_scale : Measure.pi (fun _ : Fin n => ((μ.normalize : Measure ℝ).restrict (Set.Iic c))) =
          (ENNReal.ofReal ((μle.mass : ℝ) / (μ.mass : ℝ))) ^ n •
            Measure.pi (fun _ : Fin n => (μle.normalize : Measure ℝ)) := by
        simp_rw [hscale]
        exact measure_pi_smul_const _ ENNReal.ofReal_ne_top _ n
      rw [hpi_scale, smul_apply, smul_eq_mul, ← mul_assoc, ← mul_assoc]
      congr 1
      rw [← ENNReal.ofReal_pow (div_nonneg hle_pos.le hμ_pos.le),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [hIoi_eq, div_pow]
      have hexp : Real.exp (-((μ.mass : ℝ) - (μle.mass : ℝ))) * Real.exp (-(μle.mass : ℝ)) =
          Real.exp (-(μ.mass : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hpow : (μ.mass : ℝ) ^ n ≠ 0 := pow_ne_zero n hμ_pos.ne'
      rw [← hexp]
      field_simp [hfac, hpow]

end PrimeGap186
