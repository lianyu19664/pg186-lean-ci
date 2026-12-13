import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.PoissonMeasure

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set

namespace PrimeGap186

lemma lintegral_finset_sum_ennreal {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Measurable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left hfa, ih hfs]

lemma finitePoissonLaw_lintegral_apply (μ : FiniteMeasure ℝ) (f : FiniteMeasure ℝ → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ X, f X ∂(finitePoissonLaw μ) =
      ∑' n : ℕ,
        ENNReal.ofReal (Real.exp (-(μ.mass : ℝ)) * (μ.mass : ℝ) ^ n / (Nat.factorial n : ℝ)) *
          ∫⁻ x : Fin n → ℝ, f (weightedEmpirical n x)
            ∂(Measure.pi (fun _ : Fin n => (μ.normalize : Measure ℝ))) := by
  unfold finitePoissonLaw
  rw [lintegral_map hf measurable_weightedEmpirical_pair]
  have hcomp_meas : Measurable (fun p : ℕ × (ℕ → ℝ) =>
      f (weightedEmpirical p.1 (fun i : Fin p.1 => p.2 i.val))) :=
    hf.comp measurable_weightedEmpirical_pair
  rw [lintegral_prod _ hcomp_meas.aemeasurable]
  rw [ProbabilityTheory.poissonMeasure, lintegral_sum_measure]
  refine tsum_congr (fun n => ?_)
  rw [lintegral_smul_measure, lintegral_dirac]
  congr 1
  have hmeas : Measurable (fun (x : ℕ → ℝ) (i : Fin n) => x i.val) :=
    Measurable.of_eval (fun i => measurable_pi_apply i.val)
  rw [← infinitePi_map_fin (μ.normalize : Measure ℝ) n]
  symm
  exact lintegral_map (hf.comp (measurable_weightedEmpirical n)) hmeas

lemma finitePoissonLaw_lintegral_mass (μ : FiniteMeasure ℝ) :
    ∫⁻ X, ((X : Measure ℝ) Set.univ) ∂(finitePoissonLaw μ) =
      ∫⁻ u, ENNReal.ofReal u ∂(μ : Measure ℝ) := by
  have hmeas_univ : Measurable (fun X : FiniteMeasure ℝ => (X : Measure ℝ) Set.univ) :=
    (Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe
  rw [finitePoissonLaw_lintegral_apply μ _ hmeas_univ]
  have hinner : ∀ n : ℕ,
      ∫⁻ x : Fin n → ℝ, ((weightedEmpirical n x : FiniteMeasure ℝ) : Measure ℝ) Set.univ
        ∂(Measure.pi (fun _ : Fin n => (μ.normalize : Measure ℝ))) =
        (n : ℝ≥0∞) * ∫⁻ u, ENNReal.ofReal u ∂(μ.normalize : Measure ℝ) := by
    intro n
    have hfun : (fun x : Fin n → ℝ =>
        ((weightedEmpirical n x : FiniteMeasure ℝ) : Measure ℝ) Set.univ) =
        fun x => ∑ i : Fin n, ENNReal.ofReal (x i) := by
      ext x
      rw [weightedEmpirical_apply]
      simp
    rw [hfun, lintegral_finset_sum_ennreal Finset.univ (fun (i : Fin n) (x : Fin n → ℝ) => ENNReal.ofReal (x i))
      (fun i _ => ENNReal.measurable_ofReal.comp (measurable_pi_apply i))]
    have hcoord : ∀ i : Fin n,
        ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (x i)
          ∂(Measure.pi (fun _ : Fin n => (μ.normalize : Measure ℝ))) =
          ∫⁻ u, ENNReal.ofReal u ∂(μ.normalize : Measure ℝ) := by
      intro i
      have hproj : Measure.map (fun x : Fin n → ℝ => x i)
          (Measure.pi (fun _ : Fin n => (μ.normalize : Measure ℝ))) = (μ.normalize : Measure ℝ) :=
        (MeasureTheory.measurePreserving_eval (fun _ : Fin n => (μ.normalize : Measure ℝ)) i).map_eq
      have hlm := lintegral_map (μ := Measure.pi (fun _ : Fin n => (μ.normalize : Measure ℝ)))
        ENNReal.measurable_ofReal (measurable_pi_apply i)
      rw [hproj] at hlm
      exact hlm.symm
    simp_rw [hcoord]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hinner]
  by_cases hμ0 : μ.mass = 0
  · have hμ_zero : (μ : Measure ℝ) = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← FiniteMeasure.ennreal_mass, hμ0]; rfl
    rw [hμ_zero, lintegral_zero_measure]
    refine tsum_eq_zero_iff.mpr (fun n => ?_)
    cases n with
    | zero => simp
    | succ m => simp [hμ0, zero_pow (Nat.succ_ne_zero m)]
  · have hμ_ne : μ ≠ 0 := by intro h; apply hμ0; rw [h]; simp
    have hnorm_eq : (μ.normalize : Measure ℝ) = (μ.mass : ℝ≥0∞)⁻¹ • (μ : Measure ℝ) := by
      have h := μ.toMeasure_normalize_eq_of_ne_zero hμ_ne
      rw [h]
      ext s _
      simp [ENNReal.smul_def, ENNReal.coe_inv hμ0]
    simp_rw [← mul_assoc]
    rw [ENNReal.tsum_mul_right]
    have hsum_n : (∑' n : ℕ,
        ENNReal.ofReal (Real.exp (-(μ.mass : ℝ)) * (μ.mass : ℝ) ^ n / (Nat.factorial n : ℝ)) *
          (n : ℝ≥0∞)) = (μ.mass : ℝ≥0∞) := by
      have hterm : ∀ m : ℕ,
          ENNReal.ofReal (Real.exp (-(μ.mass : ℝ)) * (μ.mass : ℝ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) *
            ((m + 1 : ℕ) : ℝ≥0∞) =
          (μ.mass : ℝ≥0∞) *
            ENNReal.ofReal (Real.exp (-(μ.mass : ℝ)) * (μ.mass : ℝ) ^ m / (Nat.factorial m : ℝ)) := by
        intro m
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        have hmfac : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        field_simp [hm1, hmfac]
      rw [tsum_eq_zero_add' CompleteLattice.summable]
      simp only [Nat.cast_zero, mul_zero, zero_add]
      simp_rw [hterm]
      rw [ENNReal.tsum_mul_left]
      have hpo_one : (∑' m : ℕ,
          ENNReal.ofReal (Real.exp (-(μ.mass : ℝ)) * (μ.mass : ℝ) ^ m / (Nat.factorial m : ℝ))) = 1 := by
        have hhs := ProbabilityTheory.hasSum_one_poissonMeasure μ.mass
        have hnn : ∀ m : ℕ, 0 ≤ Real.exp (-(μ.mass : ℝ)) * (μ.mass : ℝ) ^ m / (Nat.factorial m : ℝ) :=
          fun m => by positivity
        rw [← ENNReal.ofReal_tsum_of_nonneg hnn hhs.summable, hhs.tsum_eq, ENNReal.ofReal_one]
      rw [hpo_one, mul_one]
    rw [hsum_n, hnorm_eq, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hμ0) ENNReal.coe_ne_top, one_mul]

lemma cappedDyadicIntensity_lintegral_id (ζ : ℝ) (k : ℤ) :
    ∫⁻ u, ENNReal.ofReal u ∂(cappedDyadicIntensity ζ k : Measure ℝ) =
      volume (Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ∩ Set.Ioc (0 : ℝ) ζ) := by
  rw [cappedDyadicIntensity_toMeasure, restrict_withDensity measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc]
  have hmeas1 : Measurable (fun u : ℝ => ENNReal.ofReal (1 / u)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.div measurable_id)
  rw [lintegral_withDensity_eq_lintegral_mul _ hmeas1 ENNReal.measurable_ofReal]
  have h1 : ∀ᵐ u ∂(volume.restrict (Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ∩ Set.Ioc (0 : ℝ) ζ)),
      ENNReal.ofReal (1 / u) * ENNReal.ofReal u = 1 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.inter measurableSet_Ioc)] with u hu
    have hupos : 0 < u := hu.2.1
    rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr hupos.le), one_div_mul_cancel hupos.ne', ENNReal.ofReal_one]
  simp only [Pi.mul_apply]
  rw [lintegral_congr_ae h1, lintegral_const, one_mul, Measure.restrict_apply_univ]

lemma dyadic_iUnion_Ioc :
    (⋃ k : ℤ, Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) = Set.Ioi (0 : ℝ) := by
  ext u
  simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
  constructor
  · rintro ⟨k, h1, _⟩
    exact (zpow_pos (by norm_num : (0 : ℝ) < 2) k).trans h1
  · intro hu
    let k : ℤ := ⌈Real.logb 2 u⌉ - 1
    refine ⟨k, ?_, ?_⟩
    · have hlt : (k : ℝ) < Real.logb 2 u := by
        dsimp [k]
        push_cast
        linarith [Int.ceil_lt_add_one (Real.logb 2 u)]
      have h1 : (2 : ℝ) ^ (k : ℝ) < (2 : ℝ) ^ (Real.logb 2 u) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
      rw [Real.rpow_intCast, Real.rpow_logb (by norm_num) (by norm_num) hu] at h1
      exact h1
    · have hle : Real.logb 2 u ≤ ((k + 1 : ℤ) : ℝ) := by
        dsimp [k]
        push_cast
        linarith [Int.le_ceil (Real.logb 2 u)]
      have h2 : (2 : ℝ) ^ (Real.logb 2 u) ≤ (2 : ℝ) ^ (((k + 1 : ℤ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
      rw [Real.rpow_intCast, Real.rpow_logb (by norm_num) (by norm_num) hu] at h2
      exact h2

lemma dyadic_pairwiseDisjoint :
    Pairwise (fun k₁ k₂ : ℤ =>
      Disjoint (Set.Ioc ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ (k₁ + 1)))
        (Set.Ioc ((2 : ℝ) ^ k₂) ((2 : ℝ) ^ (k₂ + 1)))) := by
  intro k₁ k₂ hne
  rw [Set.disjoint_left]
  intro u h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : k₁ + 1 ≤ k₂ := Int.add_one_le_iff.mpr hlt
    have hpow : (2 : ℝ) ^ (k₁ + 1) ≤ (2 : ℝ) ^ k₂ :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
    linarith [h1.2, h2.1, hpow]
  · have hle : k₂ + 1 ≤ k₁ := Int.add_one_le_iff.mpr hgt
    have hpow : (2 : ℝ) ^ (k₂ + 1) ≤ (2 : ℝ) ^ k₁ :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
    linarith [h2.2, h1.1, hpow]

lemma ae_isFiniteMeasure_sum_cappedDyadic (ζ : ℝ) :
    ∀ᵐ ω ∂(Measure.infinitePi (fun k : ℤ => finitePoissonLaw (cappedDyadicIntensity ζ k))),
      IsFiniteMeasure (Measure.sum (fun k : ℤ => (ω k : Measure ℝ))) := by
  let P : Measure (ℤ → FiniteMeasure ℝ) :=
    Measure.infinitePi (fun k : ℤ => finitePoissonLaw (cappedDyadicIntensity ζ k))
  have hmeas_k : ∀ k : ℤ, Measurable (fun ω : ℤ → FiniteMeasure ℝ => ((ω k : Measure ℝ) Set.univ)) :=
    fun k => (Measure.measurable_coe MeasurableSet.univ).comp
      (measurable_subtype_coe.comp (measurable_pi_apply k))
  have hmeas_sum : Measurable (fun ω : ℤ → FiniteMeasure ℝ =>
      ∑' k : ℤ, ((ω k : Measure ℝ) Set.univ)) := by
    have hfun : (fun ω : ℤ → FiniteMeasure ℝ => ∑' k : ℤ, ((ω k : Measure ℝ) Set.univ)) =
        fun ω => ⨆ t : Finset ℤ, ∑ k ∈ t, ((ω k : Measure ℝ) Set.univ) := by
      ext ω
      exact tsum_eq_iSup_sum
    rw [hfun]
    exact Measurable.iSup (fun t => Finset.measurable_sum t (fun k _ => hmeas_k k))
  have hlint : ∫⁻ ω, (∑' k : ℤ, ((ω k : Measure ℝ) Set.univ)) ∂P < ∞ := by
    rw [lintegral_tsum (fun k => (hmeas_k k).aemeasurable)]
    have hterm : ∀ k : ℤ,
        ∫⁻ ω, ((ω k : Measure ℝ) Set.univ) ∂P =
          volume (Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ∩ Set.Ioc (0 : ℝ) ζ) := by
      intro k
      have hproj : Measure.map (fun ω : ℤ → FiniteMeasure ℝ => ω k) P =
          finitePoissonLaw (cappedDyadicIntensity ζ k) :=
        Measure.infinitePi_map_eval (fun j : ℤ => finitePoissonLaw (cappedDyadicIntensity ζ j)) k
      have hmeas_u : Measurable (fun X : FiniteMeasure ℝ => (X : Measure ℝ) Set.univ) :=
        (Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe
      rw [← cappedDyadicIntensity_lintegral_id ζ k,
        ← finitePoissonLaw_lintegral_mass (cappedDyadicIntensity ζ k), ← hproj,
        lintegral_map hmeas_u (measurable_pi_apply k)]
    simp_rw [hterm]
    have hdisj : Pairwise (fun k₁ k₂ : ℤ =>
        Disjoint (Set.Ioc ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ (k₁ + 1)) ∩ Set.Ioc (0 : ℝ) ζ)
          (Set.Ioc ((2 : ℝ) ^ k₂) ((2 : ℝ) ^ (k₂ + 1)) ∩ Set.Ioc (0 : ℝ) ζ)) :=
      fun k₁ k₂ hne => (dyadic_pairwiseDisjoint hne).mono Set.inter_subset_left Set.inter_subset_left
    rw [← measure_iUnion hdisj (fun _ => measurableSet_Ioc.inter measurableSet_Ioc),
      ← Set.iUnion_inter, dyadic_iUnion_Ioc]
    have hsub : Set.Ioi (0 : ℝ) ∩ Set.Ioc (0 : ℝ) ζ = Set.Ioc (0 : ℝ) ζ := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc, and_iff_right_iff_imp]
      exact fun h => h.1
    rw [hsub, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top hmeas_sum hlint.ne] with ω hω
  refine ⟨?_⟩
  rw [Measure.sum_apply _ MeasurableSet.univ]
  exact hω

lemma infinitePi_restrict_forall {ι α : Type*} [Countable ι] [MeasurableSpace α]
    (μ ν : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (S : Finset ι) (E : ι → Set α) (hE : ∀ i, MeasurableSet (E i))
    (a : ι → ℝ≥0∞) (ha_pos : ∀ i ∈ S, a i ≠ 0) (ha_fin : ∀ i ∈ S, a i ≠ ∞)
    (hout_eq : ∀ i, i ∉ S → μ i = ν i)
    (hout_ae : ∀ i, i ∉ S → (μ i) (E i)ᶜ = 0)
    (hin : ∀ i ∈ S, (μ i).restrict (E i) = a i • ν i) :
    (Measure.infinitePi μ).restrict (Set.univ.pi E) =
      (∏ i ∈ S, a i) • Measure.infinitePi ν := by
  classical
  have hpi_ae : (Set.univ.pi E) =ᵐ[Measure.infinitePi μ] ((S : Set ι).pi E) := by
    have hnull : (Measure.infinitePi μ) (((S : Set ι).pi E) \ (Set.univ.pi E)) = 0 := by
      have hsub : ((S : Set ι).pi E) \ (Set.univ.pi E) ⊆ ⋃ i : {i : ι // i ∉ S}, {ω : ι → α | ω i.1 ∈ (E i.1)ᶜ} := by
        intro ω hω
        simp only [Set.mem_sdiff, Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hω
        rcases hω.2 with ⟨i, hi⟩
        have hiS : i ∉ S := fun hmem => hi (hω.1 i hmem)
        exact Set.mem_iUnion.mpr ⟨⟨i, hiS⟩, hi⟩
      refine measure_mono_null hsub (measure_iUnion_null (fun ⟨i, hiS⟩ => ?_))
      have hpre : {ω : ι → α | ω i ∈ (E i)ᶜ} = (fun ω : ι → α => ω i) ⁻¹' (E i)ᶜ := rfl
      rw [hpre, ← Measure.map_apply (measurable_pi_apply i) (hE i).compl,
        Measure.infinitePi_map_eval μ i, hout_ae i hiS]
    have hsub2 : Set.univ.pi E ⊆ (S : Set ι).pi E := fun ω hω i _ => hω i trivial
    exact ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub2, measure_empty], hnull⟩
  rw [Measure.restrict_congr_set hpi_ae]
  let c : ℝ≥0∞ := ∏ i ∈ S, a i
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr ha_pos
  have hc_top : c ≠ ∞ := ENNReal.prod_ne_top ha_fin
  suffices hinv : c⁻¹ • ((Measure.infinitePi μ).restrict ((S : Set ι).pi E)) = Measure.infinitePi ν by
    calc
      (Measure.infinitePi μ).restrict ((S : Set ι).pi E)
          = (c * c⁻¹) • ((Measure.infinitePi μ).restrict ((S : Set ι).pi E)) := by
            rw [ENNReal.mul_inv_cancel hc0 hc_top, one_smul]
      _ = c • (c⁻¹ • ((Measure.infinitePi μ).restrict ((S : Set ι).pi E))) := mul_smul c c⁻¹ _
      _ = c • Measure.infinitePi ν := by rw [hinv]
  refine Measure.eq_infinitePi ν (fun T t ht => ?_)
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.pi T.countable_toSet (fun i _ => ht i))]
  let U : Finset ι := T ∪ S
  have hbox : ((T : Set ι).pi t) ∩ ((S : Set ι).pi E) =
      (U : Set ι).pi (fun i => (if i ∈ T then t i else Set.univ) ∩ (if i ∈ S then E i else Set.univ)) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, U, Finset.mem_union]
    constructor
    · rintro ⟨hT, hS⟩ i _
      constructor
      · split_ifs with hiT
        · exact hT i hiT
        · trivial
      · split_ifs with hiS
        · exact hS i hiS
        · trivial
    · intro h
      refine ⟨fun i hiT => ?_, fun i hiS => ?_⟩
      · have h1 := (h i (Or.inl hiT)).1
        simpa [hiT] using h1
      · have h2 := (h i (Or.inr hiS)).2
        simpa [hiS] using h2
  rw [hbox, Measure.infinitePi_pi]
  · have hprod : (∏ i ∈ U, μ i ((if i ∈ T then t i else Set.univ) ∩ (if i ∈ S then E i else Set.univ))) =
        c * ∏ i ∈ T, ν i (t i) := by
      have hfactor : ∀ i ∈ U,
          μ i ((if i ∈ T then t i else Set.univ) ∩ (if i ∈ S then E i else Set.univ)) =
            (if i ∈ S then a i else 1) * (if i ∈ T then ν i (t i) else 1) := by
        intro i _
        by_cases hiS : i ∈ S
        · simp only [hiS, ite_true]
          have hmeas_t : MeasurableSet (if i ∈ T then t i else Set.univ) := by
            split_ifs <;> [exact ht i; exact MeasurableSet.univ]
          rw [← Measure.restrict_apply hmeas_t, hin i hiS, smul_apply, smul_eq_mul]
          split_ifs <;> simp
        · simp only [hiS, ite_false, Set.inter_univ, one_mul, hout_eq i hiS]
          split_ifs <;> simp
      rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
      congr 1
      · rw [← Finset.prod_subset Finset.subset_union_right]
        · exact Finset.prod_congr rfl (fun i hi => by simp [hi])
        · intro i _ hi; simp [hi]
      · rw [← Finset.prod_subset Finset.subset_union_left]
        · exact Finset.prod_congr rfl (fun i hi => by simp [hi])
        · intro i _ hi; simp [hi]
    rw [hprod, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hc_top, one_mul]
  · intro i _
    refine MeasurableSet.inter ?_ ?_
    · split_ifs <;> [exact ht i; exact MeasurableSet.univ]
    · split_ifs <;> [exact hE i; exact MeasurableSet.univ]

lemma cappedDyadicIntensity_Iic_zero (ζ : ℝ) (k : ℤ) :
    ((cappedDyadicIntensity ζ k : FiniteMeasure ℝ) : Measure ℝ) (Set.Iic 0) = 0 := by
  rw [cappedDyadicIntensity_toMeasure, restrict_withDensity measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  have hempty : Set.Iic (0 : ℝ) ∩ (Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ∩ Set.Ioc (0 : ℝ) ζ) = ∅ := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, ⟨_, ⟨h2, _⟩⟩⟩
    linarith
  rw [hempty, Measure.restrict_empty, lintegral_zero_measure]

lemma cappedDyadicIntensity_restrict_Iic {c ζ : ℝ} (hcζ : c ≤ ζ) (k : ℤ) :
    (⟨((cappedDyadicIntensity ζ k : FiniteMeasure ℝ) : Measure ℝ).restrict (Set.Iic c), inferInstance⟩ : FiniteMeasure ℝ) =
      cappedDyadicIntensity c k := by
  apply Subtype.ext
  change ((cappedDyadicIntensity ζ k : FiniteMeasure ℝ) : Measure ℝ).restrict (Set.Iic c) =
    ((cappedDyadicIntensity c k : FiniteMeasure ℝ) : Measure ℝ)
  rw [cappedDyadicIntensity_toMeasure, cappedDyadicIntensity_toMeasure,
    restrict_withDensity measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    restrict_withDensity measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    restrict_withDensity measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  congr 1
  congr 1
  ext u
  simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, ⟨h4, _⟩⟩
    exact ⟨⟨h2, h3⟩, ⟨h4, h1⟩⟩
  · rintro ⟨⟨h2, h3⟩, ⟨h4, h5⟩⟩
    exact ⟨h5, ⟨h2, h3⟩, ⟨h4, h5.trans hcζ⟩⟩

lemma fragmentLaw_restrict_Ioi_eq_zero {c ζ : ℝ} (hc0 : 0 < c) (hcζ : c ≤ ζ) :
    (fragmentLaw ζ).restrict {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0} =
      ENNReal.ofReal (c / ζ) • fragmentLaw c := by
  let Sset : Set (FiniteMeasure ℝ) := {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0}
  have hSset : MeasurableSet Sset := measurableSet_Ioi_eq_zero c
  let μ : ℤ → Measure (FiniteMeasure ℝ) := fun k => finitePoissonLaw (cappedDyadicIntensity ζ k)
  let ν : ℤ → Measure (FiniteMeasure ℝ) := fun k => finitePoissonLaw (cappedDyadicIntensity c k)
  have hζ0 : 0 < ζ := hc0.trans_le hcζ
  unfold fragmentLaw
  rw [Measure.restrict_map measurable_finiteFragments hSset]
  have hpre_ae : (finiteFragments ⁻¹' Sset) =ᵐ[Measure.infinitePi μ]
      Set.univ.pi (fun _ : ℤ => Sset) := by
    filter_upwards [ae_isFiniteMeasure_sum_cappedDyadic ζ] with ω hfin
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi, Sset]
    have hff : (finiteFragments ω : Measure ℝ) = Measure.sum (fun k : ℤ => (ω k : Measure ℝ)) := by
      simp [finiteFragments, hfin]
    rw [hff, Measure.sum_apply _ measurableSet_Ioi, tsum_eq_zero_iff]
  rw [Measure.restrict_congr_set hpre_ae]
  let k0 : ℤ := ⌊Real.logb 2 c⌋ - 1
  let k1 : ℤ := ⌈Real.logb 2 ζ⌉ + 1
  have hk0 : (2 : ℝ) ^ (k0 + 1) ≤ c := by
    have hle : ((k0 + 1 : ℤ) : ℝ) ≤ Real.logb 2 c := by
      dsimp [k0]; push_cast; linarith [Int.floor_le (Real.logb 2 c)]
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle
    rwa [Real.rpow_intCast, Real.rpow_logb (by norm_num) (by norm_num) hc0] at h
  have hk1 : ζ ≤ (2 : ℝ) ^ k1 := by
    have hle : Real.logb 2 ζ ≤ (k1 : ℝ) := by
      dsimp [k1]; push_cast; linarith [Int.le_ceil (Real.logb 2 ζ)]
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle
    rwa [Real.rpow_intCast, Real.rpow_logb (by norm_num) (by norm_num) hζ0] at h
  let S : Finset ℤ := Finset.Icc k0 k1
  let a : ℤ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal (Real.exp (-(((cappedDyadicIntensity ζ k : FiniteMeasure ℝ) : Measure ℝ) (Set.Ioi c)).toReal))
  have hrestrict_pi : (Measure.infinitePi μ).restrict (Set.univ.pi (fun _ : ℤ => Sset)) =
      (∏ k ∈ S, a k) • Measure.infinitePi ν := by
    refine infinitePi_restrict_forall μ ν S (fun _ => Sset) (fun _ => hSset) a
      (fun k _ => ENNReal.ofReal_pos.mpr (Real.exp_pos _) |>.ne')
      (fun k _ => ENNReal.ofReal_ne_top) ?_ ?_ ?_
    · intro k hk
      simp only [S, Finset.mem_Icc, not_and_or, not_le] at hk
      rcases hk with hlt | hgt
      · have hk_le : (2 : ℝ) ^ (k + 1) ≤ c := by
          have : k + 1 ≤ k0 + 1 := by omega
          exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) this).trans hk0
        dsimp [μ, ν]
        rw [cappedDyadicIntensity_eq_of_le hcζ hk_le]
      · have hk_ge : ζ ≤ (2 : ℝ) ^ k :=
          hk1.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hgt.le)
        dsimp [μ, ν]
        rw [cappedDyadicIntensity_eq_zero_of_le hk_ge,
          cappedDyadicIntensity_eq_zero_of_le (hcζ.trans hk_ge)]
    · intro k hk
      have hIoi0 : ((cappedDyadicIntensity ζ k : FiniteMeasure ℝ) : Measure ℝ) (Set.Ioi c) = 0 := by
        simp only [S, Finset.mem_Icc, not_and_or, not_le] at hk
        rcases hk with hlt | hgt
        · have hk_le : (2 : ℝ) ^ (k + 1) ≤ c := by
            have : k + 1 ≤ k0 + 1 := by omega
            exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) this).trans hk0
          rw [cappedDyadicIntensity_toMeasure, restrict_withDensity measurableSet_Ioc,
            Measure.restrict_restrict measurableSet_Ioc, withDensity_apply _ measurableSet_Ioi,
            Measure.restrict_restrict measurableSet_Ioi]
          have hempty : Set.Ioi c ∩ (Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ∩ Set.Ioc (0 : ℝ) ζ) = ∅ := by
            ext u
            simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
            rintro ⟨h1, ⟨_, h2⟩, _⟩
            linarith
          rw [hempty, Measure.restrict_empty, lintegral_zero_measure]
        · have hk_ge : ζ ≤ (2 : ℝ) ^ k :=
            hk1.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hgt.le)
          rw [cappedDyadicIntensity_eq_zero_of_le hk_ge]
          simp
      have hrest := finitePoissonLaw_restrict_Ioi_eq_zero (cappedDyadicIntensity ζ k) c
        (cappedDyadicIntensity_Iic_zero ζ k)
      have hS1 : μ k Sset = 1 := by
        have h1 : μ k Sset = (μ k).restrict Sset Set.univ := by
          rw [Measure.restrict_apply_univ]
        rw [h1]
        dsimp [μ, Sset]
        rw [hrest, hIoi0]
        simp only [ENNReal.toReal_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_smul]
        exact (isProbabilityMeasure_finitePoissonLaw _).measure_univ
      have hcompl : μ k Sset + μ k Ssetᶜ = 1 := by
        rw [measure_add_measure_compl hSset, measure_univ]
      rw [hS1] at hcompl
      have hne : (1 : ℝ≥0∞) ≠ ∞ := ENNReal.one_ne_top
      exact (ENNReal.add_right_inj hne).mp (hcompl.trans (add_zero (1 : ℝ≥0∞)).symm)
    · intro k _
      dsimp [μ, ν, Sset, a]
      rw [finitePoissonLaw_restrict_Ioi_eq_zero (cappedDyadicIntensity ζ k) c
        (cappedDyadicIntensity_Iic_zero ζ k), cappedDyadicIntensity_restrict_Iic hcζ k]
  rw [hrestrict_pi, Measure.map_smul]
  swap
  · exact measurable_finiteFragments.aemeasurable
  congr 1
  have hsum_Ioi : (∑ k ∈ S, (((cappedDyadicIntensity ζ k : FiniteMeasure ℝ) : Measure ℝ) (Set.Ioi c)).toReal) =
      Real.log (ζ / c) := by
    have hterm : ∀ k ∈ S,
        (((cappedDyadicIntensity ζ k : FiniteMeasure ℝ) : Measure ℝ) (Set.Ioi c)).toReal =
          ∫ u in Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ∩ Set.Ioc c ζ, (1 / u) := by
      intro k _
      have hinter : Set.Ioi c ∩ (Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ∩ Set.Ioc (0 : ℝ) ζ) =
          Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ∩ Set.Ioc c ζ := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
        constructor
        · rintro ⟨h1, ⟨h2, h3⟩, ⟨_, h5⟩⟩; exact ⟨⟨h2, h3⟩, ⟨h1, h5⟩⟩
        · rintro ⟨⟨h2, h3⟩, ⟨h1, h5⟩⟩; exact ⟨h1, ⟨h2, h3⟩, ⟨hc0.trans h1, h5⟩⟩
      rw [cappedDyadicIntensity_toMeasure, restrict_withDensity measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc, withDensity_apply _ measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi, hinter]
      symm
      refine integral_eq_lintegral_of_nonneg_ae ?_ ?_
      · filter_upwards [ae_restrict_mem (measurableSet_Ioc.inter measurableSet_Ioc)] with u hu
        exact one_div_nonneg.mpr (hc0.trans hu.2.1).le
      · have hint_Ioc : IntegrableOn (fun u : ℝ => 1 / u) (Set.Ioc c ζ) := by
          rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hcζ]
          refine ContinuousOn.intervalIntegrable (fun u hu => ?_)
          rw [Set.uIcc_of_le hcζ] at hu
          exact (continuousAt_const.div continuousAt_id (hc0.trans_le hu.1).ne').continuousWithinAt
        exact (hint_Ioc.mono_set Set.inter_subset_right).aestronglyMeasurable
    rw [Finset.sum_congr rfl hterm]
    have hdisj : Set.PairwiseDisjoint (S : Set ℤ)
        (fun k => Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ∩ Set.Ioc c ζ) :=
      fun k₁ _ k₂ _ hne => (dyadic_pairwiseDisjoint hne).mono Set.inter_subset_left Set.inter_subset_left
    have hint_Ioc : IntegrableOn (fun u : ℝ => 1 / u) (Set.Ioc c ζ) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hcζ]
      refine ContinuousOn.intervalIntegrable (fun u hu => ?_)
      rw [Set.uIcc_of_le hcζ] at hu
      exact (continuousAt_const.div continuousAt_id (hc0.trans_le hu.1).ne').continuousWithinAt
    rw [← integral_biUnion_finset S (fun _ _ => measurableSet_Ioc.inter measurableSet_Ioc) hdisj
      (fun _ _ => hint_Ioc.mono_set Set.inter_subset_right)]
    have hunion : (⋃ k ∈ S, Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ∩ Set.Ioc c ζ) = Set.Ioc c ζ := by
      ext u
      simp only [Set.mem_iUnion, Set.mem_inter_iff, S, Finset.mem_Icc]
      constructor
      · rintro ⟨_, _, _, hu⟩; exact hu
      · intro hu
        have hu0 : 0 < u := hc0.trans hu.1
        have hmem : u ∈ ⋃ k : ℤ, Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) := by
          rw [dyadic_iUnion_Ioc]; exact hu0
        rcases Set.mem_iUnion.mp hmem with ⟨k, hk_u⟩
        refine ⟨k, ⟨?_, ?_⟩, hk_u, hu⟩
        · by_contra hlt
          push Not at hlt
          have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (k0 + 1) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
          linarith [hk_u.2, hk0, hu.1]
        · by_contra hgt
          push Not at hgt
          have hpow : (2 : ℝ) ^ k1 ≤ (2 : ℝ) ^ k :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hgt.le
          linarith [hk_u.1, hk1, hu.2]
    rw [hunion, ← intervalIntegral.integral_of_le hcζ]
    simpa [one_div] using (integral_inv_of_pos hc0 hζ0 : ∫ x in c..ζ, x⁻¹ = Real.log (ζ / c))
  have hprod_a : (∏ k ∈ S, a k) =
      ENNReal.ofReal (Real.exp (-(∑ k ∈ S, (((cappedDyadicIntensity ζ k : FiniteMeasure ℝ) : Measure ℝ) (Set.Ioi c)).toReal))) := by
    dsimp [a]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => (Real.exp_pos _).le),
      ← Real.exp_sum, Finset.sum_neg_distrib]
  rw [hprod_a, hsum_Ioi, ← Real.log_inv, Real.exp_log (inv_pos.mpr (div_pos hζ0 hc0)), inv_div]

theorem trialPhysicalMeasure_restrict_Ioi_eq_zero {c : ℝ}
    (hc0 : 0 < c) (hc : c ≤ (trialLargestCap : ℝ)) :
    trialPhysicalMeasure.restrict {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0} =
      ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * c) • fragmentLaw c := by
  unfold trialPhysicalMeasure
  rw [Measure.restrict_smul, fragmentLaw_restrict_Ioi_eq_zero hc0 hc, smul_smul]
  congr 1
  have hcap_pos : (0 : ℝ) < (trialLargestCap : ℝ) := hc0.trans_le hc
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [hcap_pos.ne']

end PrimeGap186
