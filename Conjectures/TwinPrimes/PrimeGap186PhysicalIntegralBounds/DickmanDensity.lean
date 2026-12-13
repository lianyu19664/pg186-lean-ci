import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.FragmentRestriction

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set

namespace PrimeGap186

lemma measurable_finiteMeasure_mass_real :
    Measurable (fun X : FiniteMeasure ℝ => (X.mass : ℝ)) := by
  have h1 : Measurable (fun X : FiniteMeasure ℝ => (X : Measure ℝ) Set.univ) :=
    (Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe
  have hfun : (fun X : FiniteMeasure ℝ => (X.mass : ℝ)) =
      fun X : FiniteMeasure ℝ => ((X : Measure ℝ) Set.univ).toReal := by
    ext X
    rw [← FiniteMeasure.ennreal_mass]
    rfl
  rw [hfun]
  exact ENNReal.measurable_toReal.comp h1

private lemma lintegral_pi_fin_prod :
    ∀ (n : ℕ) {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
      (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
      (f : ∀ i, α i → ℝ≥0∞) (_hf : ∀ i, Measurable (f i)),
      ∫⁻ x : ∀ i, α i, (∏ i : Fin n, f i (x i)) ∂(Measure.pi μ) =
        ∏ i : Fin n, ∫⁻ y, f i y ∂(μ i)
  | 0, α, _, μ, _, f, _ => by
      simp
  | n + 1, α, _, μ, _, f, hf => by
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove μ 0
      let g : α 0 × (∀ j : Fin n, α (Fin.succAbove 0 j)) → ℝ≥0∞ :=
        fun p => f 0 p.1 * ∏ j : Fin n, f (Fin.succAbove 0 j) (p.2 j)
      have hg : Measurable g :=
        ((hf 0).comp measurable_fst).mul
          (Finset.measurable_prod Finset.univ (fun j _ => (hf (Fin.succAbove 0 j)).comp ((measurable_pi_apply j).comp measurable_snd)))
      have hlm := hmp.lintegral_comp hg
      have hcomp : ∀ x : ∀ i : Fin (n + 1), α i,
          g (MeasurableEquiv.piFinSuccAbove α 0 x) = ∏ i : Fin (n + 1), f i (x i) := by
        intro x
        rw [Fin.prod_univ_succ]
        rfl
      simp_rw [hcomp] at hlm
      rw [hlm, lintegral_prod g hg.aemeasurable]
      have hinner : ∀ y : α 0,
          ∫⁻ z : ∀ j : Fin n, α (Fin.succAbove 0 j), g (y, z) ∂(Measure.pi (fun j : Fin n => μ (Fin.succAbove 0 j))) =
            f 0 y * ∏ j : Fin n, ∫⁻ w, f (Fin.succAbove 0 j) w ∂(μ (Fin.succAbove 0 j)) := by
        intro y
        have hmeas_prod : Measurable (fun z : ∀ j : Fin n, α (Fin.succAbove 0 j) =>
            ∏ j : Fin n, f (Fin.succAbove 0 j) (z j)) :=
          Finset.measurable_prod Finset.univ (fun j _ => (hf (Fin.succAbove 0 j)).comp (measurable_pi_apply j))
        change ∫⁻ z : ∀ j : Fin n, α (Fin.succAbove 0 j),
            f 0 y * (∏ j : Fin n, f (Fin.succAbove 0 j) (z j))
              ∂(Measure.pi (fun j : Fin n => μ (Fin.succAbove 0 j))) = _
        rw [lintegral_const_mul _ hmeas_prod]
        rw [lintegral_pi_fin_prod n (fun j => μ (Fin.succAbove 0 j)) (fun j => f (Fin.succAbove 0 j)) (fun j => hf (Fin.succAbove 0 j))]
      simp_rw [hinner]
      rw [lintegral_mul_const _ (hf 0), Fin.prod_univ_succ]
      rfl

lemma lintegral_pi_fintype_prod {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (f : ∀ i, α i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ∀ i, α i, (∏ i : ι, f i (x i)) ∂(Measure.pi μ) =
      ∏ i : ι, ∫⁻ y, f i y ∂(μ i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun i : ι => μ i) e
  let g : (∀ i : ι, α i) → ℝ≥0∞ := fun x => ∏ i : ι, f i (x i)
  have hg : Measurable g :=
    Finset.measurable_prod Finset.univ (fun i _ => (hf i).comp (measurable_pi_apply i))
  have hlm := hmp.lintegral_comp hg
  have hcomp : ∀ y : ∀ j : Fin (Fintype.card ι), α (e j),
      g (MeasurableEquiv.piCongrLeft α e y) = ∏ j : Fin (Fintype.card ι), f (e j) (y j) := by
    intro y
    dsimp [g]
    rw [← Equiv.prod_comp e (fun i => f i (MeasurableEquiv.piCongrLeft α e y i))]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    have hval : MeasurableEquiv.piCongrLeft α e y (e j) = y j := by
      simp [MeasurableEquiv.piCongrLeft]
    rw [hval]
  simp_rw [hcomp] at hlm
  rw [← hlm, lintegral_pi_fin_prod (Fintype.card ι) (fun j => μ (e j)) (fun j => f (e j)) (fun j => hf (e j))]
  exact Equiv.prod_comp e (fun i => ∫⁻ y, f i y ∂(μ i))

lemma finitePoissonLaw_lintegral_exp_neg_mul_mass (μ : FiniteMeasure ℝ)
    (hpos : (μ : Measure ℝ) (Set.Iic 0) = 0) {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ X, ENNReal.ofReal (Real.exp (-s * (X.mass : ℝ))) ∂(finitePoissonLaw μ) =
      ENNReal.ofReal (Real.exp (-(∫ u, (1 - Real.exp (-s * u)) ∂(μ : Measure ℝ)))) := by
  have hf : Measurable (fun X : FiniteMeasure ℝ => ENNReal.ofReal (Real.exp (-s * (X.mass : ℝ)))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_finiteMeasure_mass_real))
  rw [finitePoissonLaw_lintegral_apply μ _ hf]
  by_cases hμ0 : μ.mass = 0
  · have hμ_zero : (μ : Measure ℝ) = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← FiniteMeasure.ennreal_mass, hμ0]; rfl
    rw [hμ_zero, integral_zero_measure, neg_zero, Real.exp_zero, ENNReal.ofReal_one]
    have hterm : ∀ n : ℕ, n ≠ 0 →
        ENNReal.ofReal (Real.exp (-(μ.mass : ℝ)) * (μ.mass : ℝ) ^ n / (Nat.factorial n : ℝ)) *
          ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (Real.exp (-s * ((weightedEmpirical n x).mass : ℝ)))
            ∂(Measure.pi (fun _ : Fin n => (μ.normalize : Measure ℝ))) = 0 := by
      intro n hn
      simp [hμ0, zero_pow hn]
    rw [tsum_eq_single 0 hterm]
    have h0 : ∀ x : Fin 0 → ℝ, (weightedEmpirical 0 x).mass = 0 := by
      intro x; simp [weightedEmpirical_mass]
    simp [hμ0, h0]
  · have hμ_ne : μ ≠ 0 := by intro h; apply hμ0; rw [h]; simp
    have hnorm_eq : (μ.normalize : Measure ℝ) = (μ.mass : ℝ≥0∞)⁻¹ • (μ : Measure ℝ) := by
      have h := μ.toMeasure_normalize_eq_of_ne_zero hμ_ne
      rw [h]
      ext A _
      simp [ENNReal.smul_def, ENNReal.coe_inv hμ0]
    have hnorm_pos : (μ.normalize : Measure ℝ) (Set.Iic 0) = 0 := by
      rw [hnorm_eq, smul_apply, smul_eq_mul, hpos, mul_zero]
    have hae_pos_μ : ∀ᵐ u ∂(μ : Measure ℝ), 0 < u := by
      have hset : {u : ℝ | ¬ 0 < u} = Set.Iic 0 := by ext u; simp [not_lt]
      exact measure_mono_null (fun u hu => by simpa [hset] using hu) hpos
    have hbd_μ : ∀ᵐ u ∂(μ : Measure ℝ), ‖Real.exp (-s * u)‖ ≤ 1 := by
      filter_upwards [hae_pos_μ] with u hu
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hint_exp_μ : Integrable (fun u : ℝ => Real.exp (-s * u)) (μ : Measure ℝ) := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ hbd_μ
      exact (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
    have hbd_norm : ∀ᵐ u ∂(μ.normalize : Measure ℝ), ‖Real.exp (-s * u)‖ ≤ 1 := by
      have hae_pos_n : ∀ᵐ u ∂(μ.normalize : Measure ℝ), 0 < u := by
        have hset : {u : ℝ | ¬ 0 < u} = Set.Iic 0 := by ext u; simp [not_lt]
        exact measure_mono_null (fun u hu => by simpa [hset] using hu) hnorm_pos
      filter_upwards [hae_pos_n] with u hu
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hint_exp_norm : Integrable (fun u : ℝ => Real.exp (-s * u)) (μ.normalize : Measure ℝ) := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ hbd_norm
      exact (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
    let I : ℝ := ∫ u, Real.exp (-s * u) ∂(μ.normalize : Measure ℝ)
    have hI_nonneg : 0 ≤ I := integral_nonneg (fun u => (Real.exp_pos _).le)
    have hI_enn : ∫⁻ u, ENNReal.ofReal (Real.exp (-s * u)) ∂(μ.normalize : Measure ℝ) = ENNReal.ofReal I := by
      symm
      exact ofReal_integral_eq_lintegral_ofReal hint_exp_norm (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))
    have hinner : ∀ n : ℕ,
        ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (Real.exp (-s * ((weightedEmpirical n x).mass : ℝ)))
          ∂(Measure.pi (fun _ : Fin n => (μ.normalize : Measure ℝ))) =
          ENNReal.ofReal (I ^ n) := by
      intro n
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
      have hprod_ae : (fun x : Fin n → ℝ => ENNReal.ofReal (Real.exp (-s * ((weightedEmpirical n x).mass : ℝ))))
          =ᵐ[Measure.pi (fun _ : Fin n => (μ.normalize : Measure ℝ))]
          (fun x : Fin n → ℝ => ∏ i : Fin n, ENNReal.ofReal (Real.exp (-s * x i))) := by
        filter_upwards [hae_pos] with x hx
        rw [weightedEmpirical_mass, NNReal.coe_sum]
        have hsum_eq : (∑ i : Fin n, ((x i).toNNReal : ℝ)) = ∑ i : Fin n, x i := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          exact Real.coe_toNNReal (x i) (hx i).le
        rw [hsum_eq, Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
      rw [lintegral_congr_ae hprod_ae]
      rw [lintegral_pi_fin_prod n (fun _ => (μ.normalize : Measure ℝ))
        (fun _ u => ENNReal.ofReal (Real.exp (-s * u)))
        (fun _ => ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))]
      simp_rw [hI_enn]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hI_nonneg]
    simp_rw [hinner]
    have hterm_eq : ∀ n : ℕ,
        ENNReal.ofReal (Real.exp (-(μ.mass : ℝ)) * (μ.mass : ℝ) ^ n / (Nat.factorial n : ℝ)) *
          ENNReal.ofReal (I ^ n) =
        ENNReal.ofReal (Real.exp (-(μ.mass : ℝ)) * (((μ.mass : ℝ) * I) ^ n / (Nat.factorial n : ℝ))) := by
      intro n
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_pow]
      ring
    simp_rw [hterm_eq]
    have hhs : HasSum (fun n : ℕ => Real.exp (-(μ.mass : ℝ)) * (((μ.mass : ℝ) * I) ^ n / (Nat.factorial n : ℝ)))
        (Real.exp (-(μ.mass : ℝ)) * Real.exp ((μ.mass : ℝ) * I)) := by
      have hexp := NormedSpace.expSeries_div_hasSum_exp ((μ.mass : ℝ) * I)
      simpa [Real.exp_eq_exp_ℝ] using hexp.mul_left (Real.exp (-(μ.mass : ℝ)))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hhs.summable, hhs.tsum_eq]
    congr 1
    rw [← Real.exp_add]
    congr 1
    have hI_mul : (μ.mass : ℝ) * I = ∫ u, Real.exp (-s * u) ∂(μ : Measure ℝ) := by
      dsimp [I]
      rw [hnorm_eq, integral_smul_measure]
      have hμ_pos : (0 : ℝ) < (μ.mass : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hμ0)
      rw [ENNReal.toReal_inv, ENNReal.coe_toReal, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hμ_pos.ne', one_mul]
    have hsub : ∫ u, (1 - Real.exp (-s * u)) ∂(μ : Measure ℝ) =
        (μ.mass : ℝ) - ∫ u, Real.exp (-s * u) ∂(μ : Measure ℝ) := by
      rw [integral_sub (integrable_const (1 : ℝ)) hint_exp_μ, integral_const, smul_eq_mul, mul_one]
      have hreal : (μ : Measure ℝ).real Set.univ = (μ.mass : ℝ) := by
        rw [Measure.real, ← FiniteMeasure.ennreal_mass]
        rfl
      rw [hreal]
    linarith

lemma fragmentLaw_lintegral_exp_neg_mul_mass {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    ∫⁻ X, ENNReal.ofReal (Real.exp (-s * (X.mass : ℝ))) ∂(fragmentLaw c) =
      ENNReal.ofReal (Real.exp (-(∫ u in Set.Ioc (0 : ℝ) c, (1 - Real.exp (-s * u)) / u))) := by
  let μ : ℤ → Measure (FiniteMeasure ℝ) := fun k => finitePoissonLaw (cappedDyadicIntensity c k)
  let P : Measure (ℤ → FiniteMeasure ℝ) := Measure.infinitePi μ
  have hf : Measurable (fun X : FiniteMeasure ℝ => ENNReal.ofReal (Real.exp (-s * (X.mass : ℝ)))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_finiteMeasure_mass_real))
  unfold fragmentLaw
  rw [lintegral_map hf measurable_finiteFragments]
  let k1 : ℤ := ⌈Real.logb 2 c⌉ + 1
  have hk1 : c ≤ (2 : ℝ) ^ k1 := by
    have hle : Real.logb 2 c ≤ (k1 : ℝ) := by
      dsimp [k1]; push_cast; linarith [Int.le_ceil (Real.logb 2 c)]
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle
    rwa [Real.rpow_intCast, Real.rpow_logb (by norm_num) (by norm_num) hc] at h
  -- Truncated product over k ∈ Icc (-N) k1
  let g : ℕ → (ℤ → FiniteMeasure ℝ) → ℝ≥0∞ := fun N ω =>
    ∏ k ∈ Finset.Icc (-(N : ℤ)) k1, ENNReal.ofReal (Real.exp (-s * ((ω k).mass : ℝ)))
  have hg_meas : ∀ N : ℕ, Measurable (g N) := by
    intro N
    refine Finset.measurable_prod (Finset.Icc (-(N : ℤ)) k1) (fun k _ => ?_)
    exact hf.comp (measurable_pi_apply k)
  have hae_zero_hi : ∀ᵐ ω ∂P, ∀ k : ℤ, k1 < k → ω k = 0 := by
    have hnull : ∀ k : ℤ, k1 < k → P {ω | ω k ≠ 0} = 0 := by
      intro k hk
      have hc_le : c ≤ (2 : ℝ) ^ k := hk1.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk.le)
      have hμk : μ k = Measure.dirac 0 := by
        dsimp [μ]
        rw [cappedDyadicIntensity_eq_zero_of_le hc_le, finitePoissonLaw_zero]
      have hne_iff : ∀ X : FiniteMeasure ℝ, X ≠ 0 ↔ (X : Measure ℝ) Set.univ ≠ 0 := by
        intro X
        constructor
        · intro hX h0
          apply hX
          apply Subtype.ext
          exact Measure.measure_univ_eq_zero.mp h0
        · intro h0 hX
          apply h0
          rw [hX]; simp
      have hset_meas : MeasurableSet {X : FiniteMeasure ℝ | (X : Measure ℝ) Set.univ ≠ 0} := by
        have h1 : Measurable (fun X : FiniteMeasure ℝ => (X : Measure ℝ) Set.univ) :=
          (Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe
        exact h1 (measurableSet_singleton (0 : ℝ≥0∞)).compl
      have hpre : {ω : ℤ → FiniteMeasure ℝ | ω k ≠ 0} =
          (fun ω : ℤ → FiniteMeasure ℝ => ω k) ⁻¹' {X : FiniteMeasure ℝ | (X : Measure ℝ) Set.univ ≠ 0} := by
        ext ω
        simp [hne_iff]
      rw [hpre, ← Measure.map_apply (measurable_pi_apply k) hset_meas,
        Measure.infinitePi_map_eval μ k, hμk, Measure.dirac_apply' _ hset_meas]
      simp
    rw [ae_iff]
    have hsub : {ω : ℤ → FiniteMeasure ℝ | ¬ ∀ k : ℤ, k1 < k → ω k = 0} ⊆
        ⋃ k : {k : ℤ // k1 < k}, {ω : ℤ → FiniteMeasure ℝ | ω k.1 ≠ 0} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, not_forall] at hω
      rcases hω with ⟨k, hk, hne⟩
      exact Set.mem_iUnion.mpr ⟨⟨k, hk⟩, hne⟩
    exact measure_mono_null hsub (measure_iUnion_null (fun ⟨k, hk⟩ => hnull k hk))
  have hg_tendsto : ∀ᵐ ω ∂P, Filter.Tendsto (fun N : ℕ => g N ω) Filter.atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-s * ((finiteFragments ω).mass : ℝ))))) := by
    filter_upwards [ae_isFiniteMeasure_sum_cappedDyadic c, hae_zero_hi] with ω hfin hhi
    have hff : (finiteFragments ω : Measure ℝ) = Measure.sum (fun k : ℤ => (ω k : Measure ℝ)) := by
      simp [finiteFragments, hfin]
    have hmass_enn : ((finiteFragments ω).mass : ℝ≥0∞) = ∑' k : ℤ, ((ω k).mass : ℝ≥0∞) := by
      rw [FiniteMeasure.ennreal_mass, hff, Measure.sum_apply _ MeasurableSet.univ]
      simp_rw [FiniteMeasure.ennreal_mass]
    have hsum_fin : (∑' k : ℤ, ((ω k).mass : ℝ≥0∞)) ≠ ∞ := by
      rw [← hmass_enn]
      exact ENNReal.coe_ne_top
    have hsumm : Summable (fun k : ℤ => ((ω k).mass : ℝ)) := by
      have hsumm_nn : Summable (fun k : ℤ => (ω k).mass) := by
        rw [← ENNReal.tsum_coe_ne_top_iff_summable]
        exact hsum_fin
      exact NNReal.summable_coe.mpr hsumm_nn
    have hmass_real : ((finiteFragments ω).mass : ℝ) = ∑' k : ℤ, ((ω k).mass : ℝ) := by
      have h1 : ((finiteFragments ω).mass : ℝ) = ((finiteFragments ω).mass : ℝ≥0∞).toReal := rfl
      rw [h1, hmass_enn, ENNReal.tsum_toReal_eq (fun _ => ENNReal.coe_ne_top)]
      rfl
    have hsum_Icc : Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc (-(N : ℤ)) k1, ((ω k).mass : ℝ))
        Filter.atTop (𝓝 (∑' k : ℤ, ((ω k).mass : ℝ))) := by
      have hpart : ∀ N : ℕ, ∑ k ∈ Finset.Icc (-(N : ℤ)) k1, ((ω k).mass : ℝ) =
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (max k1 (N : ℤ)), ((ω k).mass : ℝ) := by
        intro N
        refine Finset.sum_subset (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega) (fun k hk hnot => ?_)
        simp only [Finset.mem_Icc] at hk hnot
        have hgt : k1 < k := by omega
        simp [hhi k hgt]
      simp_rw [hpart]
      have hhas : Filter.Tendsto (fun t : Finset ℤ => ∑ k ∈ t, ((ω k).mass : ℝ))
          Filter.atTop (𝓝 (∑' k : ℤ, ((ω k).mass : ℝ))) := hsumm.hasSum
      have hcomp_t : Filter.Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (max k1 (N : ℤ)))
          Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro t
        let M : ℕ := (t.image Int.natAbs).sup id
        refine ⟨M, fun N hN k hk => ?_⟩
        simp only [Finset.mem_Icc]
        have habs : k.natAbs ≤ M := Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
        have h1 : -(N : ℤ) ≤ k := by omega
        have h2 : k ≤ max k1 (N : ℤ) := by omega
        exact ⟨h1, h2⟩
      exact hhas.comp hcomp_t
    have hg_eq : ∀ N : ℕ, g N ω = ENNReal.ofReal (Real.exp (-s * ∑ k ∈ Finset.Icc (-(N : ℤ)) k1, ((ω k).mass : ℝ))) := by
      intro N
      dsimp [g]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum, Finset.mul_sum]
    simp_rw [hg_eq]
    rw [hmass_real]
    exact (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt.tendsto.comp hsum_Icc
  -- Evaluate ∫⁻ g N ∂P explicitly via independence of coordinates
  have hg_lint : ∀ N : ℕ, ∫⁻ ω, g N ω ∂P =
      ENNReal.ofReal (Real.exp (-(∫ u in Set.Ioc ((2 : ℝ) ^ (-(N : ℤ))) c, (1 - Real.exp (-s * u)) / u))) := by
    intro N
    let S : Finset ℤ := Finset.Icc (-(N : ℤ)) k1
    have hproj : Measure.map S.restrict P = Measure.pi (fun k : S => μ k.1) :=
      Measure.infinitePi_map_restrict (μ := μ)
    let G : ((k : S) → FiniteMeasure ℝ) → ℝ≥0∞ :=
      fun y => ∏ k : S, ENNReal.ofReal (Real.exp (-s * ((y k).mass : ℝ)))
    have hG_meas : Measurable G :=
      Finset.measurable_prod Finset.univ (fun k _ => hf.comp (measurable_pi_apply k))
    have hcomp : ∀ ω : ℤ → FiniteMeasure ℝ, g N ω = G (S.restrict ω) := by
      intro ω
      dsimp [g, G, S, Finset.restrict]
      exact (Finset.prod_attach _ _).symm
    have hlm := lintegral_map (μ := P) hG_meas (Finset.measurable_restrict S)
    rw [hproj] at hlm
    simp_rw [hcomp]
    rw [← hlm]
    have hprod_eval : ∫⁻ y : (k : S) → FiniteMeasure ℝ, G y ∂(Measure.pi (fun k : S => μ k.1)) =
        ∏ k : S, ∫⁻ X, ENNReal.ofReal (Real.exp (-s * (X.mass : ℝ))) ∂(μ k.1) :=
      lintegral_pi_fintype_prod (fun k : S => μ k.1)
        (fun _ X => ENNReal.ofReal (Real.exp (-s * (X.mass : ℝ)))) (fun _ => hf)
    rw [hprod_eval]
    have hcoord : ∀ k : S,
        ∫⁻ X, ENNReal.ofReal (Real.exp (-s * (X.mass : ℝ))) ∂(μ k.1) =
          ENNReal.ofReal (Real.exp (-(∫ u, (1 - Real.exp (-s * u)) ∂(cappedDyadicIntensity c k.1 : Measure ℝ)))) :=
      fun k => finitePoissonLaw_lintegral_exp_neg_mul_mass (cappedDyadicIntensity c k.1)
        (cappedDyadicIntensity_Iic_zero c k.1) hs
    simp_rw [hcoord]
    rw [Finset.prod_coe_sort S (fun k => ENNReal.ofReal (Real.exp (-(∫ u, (1 - Real.exp (-s * u)) ∂(cappedDyadicIntensity c k : Measure ℝ)))))]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum, Finset.sum_neg_distrib]
    congr 1
    congr 1
    congr 1
    -- Sum of integrals over dyadic pieces in S equals integral over Ioc (2^(-N)) c
    have hint_c : IntegrableOn (fun u : ℝ => (1 - Real.exp (-s * u)) / u) (Set.Ioc ((2 : ℝ) ^ (-(N : ℤ))) c) := by
      by_cases hle : (2 : ℝ) ^ (-(N : ℤ)) ≤ c
      · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
        refine ContinuousOn.intervalIntegrable (fun u hu => ?_)
        rw [Set.uIcc_of_le hle] at hu
        have hu0 : 0 < u := (zpow_pos (by norm_num : (0 : ℝ) < 2) _).trans_le hu.1
        exact ((continuousAt_const.sub (Real.continuous_exp.continuousAt.comp
          (continuousAt_const.mul continuousAt_id))).div continuousAt_id hu0.ne').continuousWithinAt
      · push Not at hle
        rw [Set.Ioc_eq_empty (not_lt.mpr hle.le)]
        exact integrableOn_empty
    have hpiece : ∀ k ∈ S,
        ∫ u, (1 - Real.exp (-s * u)) ∂(cappedDyadicIntensity c k : Measure ℝ) =
          ∫ u in Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ∩ Set.Ioc (0 : ℝ) c,
            (1 - Real.exp (-s * u)) / u := by
      intro k _
      rw [cappedDyadicIntensity_toMeasure, restrict_withDensity measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc]
      have hdens_meas : Measurable (fun u : ℝ => ENNReal.ofReal (1 / u)) :=
        ENNReal.measurable_ofReal.comp (measurable_const.div measurable_id)
      rw [integral_withDensity_eq_integral_toReal_smul hdens_meas
        (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
      refine setIntegral_congr_ae (measurableSet_Ioc.inter measurableSet_Ioc) ?_
      filter_upwards with u hu
      have hu0 : 0 < u := hu.2.1
      rw [ENNReal.toReal_ofReal (one_div_nonneg.mpr hu0.le), smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl hpiece]
    have hdisj : Set.PairwiseDisjoint (S : Set ℤ)
        (fun k => Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ∩ Set.Ioc (0 : ℝ) c) :=
      fun k₁ _ k₂ _ hne => (dyadic_pairwiseDisjoint hne).mono Set.inter_subset_left Set.inter_subset_left
    have hsub_piece : ∀ k ∈ S,
        Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ∩ Set.Ioc (0 : ℝ) c ⊆ Set.Ioc ((2 : ℝ) ^ (-(N : ℤ))) c := by
      intro k hk u hu
      simp only [S, Finset.mem_Icc] at hk
      refine ⟨?_, hu.2.2⟩
      exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk.1).trans_lt hu.1.1
    rw [← integral_biUnion_finset S (fun _ _ => measurableSet_Ioc.inter measurableSet_Ioc) hdisj
      (fun k hk => hint_c.mono_set (hsub_piece k hk))]
    congr 1
    congr 1
    ext u
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ioc, S, Finset.mem_Icc]
    constructor
    · rintro ⟨k, ⟨hklo, _⟩, ⟨hu1, _⟩, ⟨_, huc⟩⟩
      exact ⟨(zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hklo).trans_lt hu1, huc⟩
    · rintro ⟨hulo, huc⟩
      have hu0 : 0 < u := (zpow_pos (by norm_num : (0 : ℝ) < 2) _).trans hulo
      have hmem : u ∈ ⋃ k : ℤ, Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) := by
        rw [dyadic_iUnion_Ioc]; exact hu0
      rcases Set.mem_iUnion.mp hmem with ⟨k, hk_u⟩
      refine ⟨k, ⟨?_, ?_⟩, hk_u, ⟨hu0, huc⟩⟩
      · by_contra hlt
        push Not at hlt
        have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (-(N : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Int.add_one_le_iff.mpr hlt)
        linarith [hk_u.2, hulo]
      · by_contra hgt
        push Not at hgt
        have hpow : (2 : ℝ) ^ k1 ≤ (2 : ℝ) ^ k :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hgt.le
        linarith [hk_u.1, hk1, huc]
  -- Dominated convergence for lintegral of decreasing sequence g N bounded by 1
  have hlint_tendsto : Filter.Tendsto (fun N : ℕ => ∫⁻ ω, g N ω ∂P) Filter.atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (Real.exp (-s * ((finiteFragments ω).mass : ℝ))) ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => (1 : ℝ≥0∞))
      hg_meas ?_ ?_ hg_tendsto
    · intro N
      refine Filter.Eventually.of_forall (fun ω => ?_)
      dsimp [g]
      exact Finset.prod_le_one (fun k _ =>
        ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by nlinarith [(ω k).mass.coe_nonneg])))
    · rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.one_ne_top
  -- Limit of RHS as N → ∞
  have hrhs_tendsto : Filter.Tendsto (fun N : ℕ =>
      ENNReal.ofReal (Real.exp (-(∫ u in Set.Ioc ((2 : ℝ) ^ (-(N : ℤ))) c, (1 - Real.exp (-s * u)) / u))))
      Filter.atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-(∫ u in Set.Ioc (0 : ℝ) c, (1 - Real.exp (-s * u)) / u))))) := by
    have hint_full : IntegrableOn (fun u : ℝ => (1 - Real.exp (-s * u)) / u) (Set.Ioc (0 : ℝ) c) := by
      have hbd : ∀ᵐ u ∂(volume.restrict (Set.Ioc (0 : ℝ) c)), ‖(1 - Real.exp (-s * u)) / u‖ ≤ s := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hu0 : 0 < u := hu.1
        have h1 : 0 ≤ 1 - Real.exp (-s * u) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
        have h2 : 1 - Real.exp (-s * u) ≤ s * u := by
          linarith [Real.add_one_le_exp (-s * u)]
        rw [Real.norm_of_nonneg (div_nonneg h1 hu0.le), div_le_iff₀ hu0]
        exact h2
      refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ hbd
      exact (((measurable_const.sub (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id))).div measurable_id).aestronglyMeasurable)
    have hpow_tendsto : Filter.Tendsto (fun N : ℕ => (2 : ℝ) ^ (-(N : ℤ))) Filter.atTop (𝓝 (0 : ℝ)) := by
      have h1 : (fun N : ℕ => (2 : ℝ) ^ (-(N : ℤ))) = fun N : ℕ => ((1 / 2 : ℝ) ^ N) := by
        ext N
        rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      rw [h1]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hint_tendsto : Filter.Tendsto (fun N : ℕ =>
        ∫ u in Set.Ioc ((2 : ℝ) ^ (-(N : ℤ))) c, (1 - Real.exp (-s * u)) / u)
        Filter.atTop (𝓝 (∫ u in Set.Ioc (0 : ℝ) c, (1 - Real.exp (-s * u)) / u)) := by
      have hind : ∀ N : ℕ, (∫ u in Set.Ioc ((2 : ℝ) ^ (-(N : ℤ))) c, (1 - Real.exp (-s * u)) / u) =
          ∫ u in Set.Ioc (0 : ℝ) c, (Set.Ioc ((2 : ℝ) ^ (-(N : ℤ))) c).indicator
            (fun u => (1 - Real.exp (-s * u)) / u) u := by
        intro N
        symm
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
        have hinter : Set.Ioc ((2 : ℝ) ^ (-(N : ℤ))) c ∩ Set.Ioc (0 : ℝ) c = Set.Ioc ((2 : ℝ) ^ (-(N : ℤ))) c := by
          ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, and_iff_left_iff_imp]
          rintro ⟨h1, h2⟩
          exact ⟨(zpow_pos (by norm_num : (0 : ℝ) < 2) _).trans h1, h2⟩
        rw [hinter]
      simp_rw [hind]
      refine tendsto_integral_of_dominated_convergence (fun u => ‖(1 - Real.exp (-s * u)) / u‖) ?_ hint_full.norm ?_ ?_
      · intro N
        exact (hint_full.aestronglyMeasurable).indicator measurableSet_Ioc
      · intro N
        refine Filter.Eventually.of_forall (fun u => ?_)
        by_cases hu : u ∈ Set.Ioc ((2 : ℝ) ^ (-(N : ℤ))) c
        · rw [Set.indicator_of_mem hu]
        · rw [Set.indicator_of_notMem hu, norm_zero]
          exact norm_nonneg _
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hev : ∀ᶠ N : ℕ in Filter.atTop, (2 : ℝ) ^ (-(N : ℤ)) < u :=
          hpow_tendsto.eventually (gt_mem_nhds hu.1)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with N hN
        rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hN, hu.2⟩)]
    exact (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousAt.tendsto.comp hint_tendsto
  simp_rw [hg_lint] at hlint_tendsto
  exact tendsto_nhds_unique hlint_tendsto hrhs_tendsto

end PrimeGap186

namespace PrimeGap186

private lemma tendsto_one_sub_div_pow_exp (v : ℝ) :
    Filter.Tendsto (fun n : ℕ => (1 - v / (n : ℝ)) ^ n) Filter.atTop (𝓝 (Real.exp (-v))) := by
  have hlog_deriv : HasDerivAt (fun h : ℝ => Real.log (1 - v * h)) (-v) 0 := by
    have h1 : HasDerivAt (fun h : ℝ => 1 - v * h) (-v) 0 := by
      have h0 : HasDerivAt (fun h : ℝ => 1 - v * h) (0 - v * 1) 0 :=
        (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).const_mul v)
      simpa using h0
    have h3 := h1.log (by norm_num : 1 - v * (0 : ℝ) ≠ 0)
    simpa using h3
  have hslope : Filter.Tendsto (fun h : ℝ => h⁻¹ * Real.log (1 - v * h)) (𝓝[≠] 0) (𝓝 (-v)) := by
    have hs := hlog_deriv.tendsto_slope_zero
    refine hs.congr (fun h => ?_)
    simp [smul_eq_mul]
  have hinv : Filter.Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) Filter.atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hmul_log : Filter.Tendsto (fun n : ℕ => (n : ℝ) * Real.log (1 - v / (n : ℝ))) Filter.atTop (𝓝 (-v)) := by
    refine (hslope.comp hinv).congr (fun n => ?_)
    simp [div_eq_mul_inv]
  have hexp := (Real.continuous_exp.continuousAt.tendsto.comp hmul_log)
  refine hexp.congr' ?_
  have hev : ∀ᶠ n : ℕ in Filter.atTop, |v| + 1 ≤ (n : ℝ) :=
    Filter.tendsto_atTop.mp tendsto_natCast_atTop_atTop (|v| + 1)
  filter_upwards [hev] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [abs_nonneg v]
  have hpos : 0 < 1 - v / (n : ℝ) := by
    rw [sub_pos, div_lt_one hn_pos]
    linarith [le_abs_self v]
  dsimp only [Function.comp_apply]; rw [Real.exp_nat_mul, Real.exp_log hpos]

lemma eulerMascheroniConstant_eq_integral :
    Real.eulerMascheroniConstant =
      (∫ v in Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-v)) / v) -
      (∫ v in Set.Ioi (1 : ℝ), Real.exp (-v) / v) := by
  have h1_int : IntegrableOn (fun v : ℝ => (1 - Real.exp (-v)) / v) (Set.Ioc (0 : ℝ) 1) := by
    have hbd : ∀ᵐ v ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), ‖(1 - Real.exp (-v)) / v‖ ≤ 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have hv0 : 0 < v := hv.1
      have hnonneg : 0 ≤ 1 - Real.exp (-v) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
      have hle : 1 - Real.exp (-v) ≤ v := by linarith [Real.add_one_le_exp (-v)]
      rw [Real.norm_of_nonneg (div_nonneg hnonneg hv0.le), div_le_one hv0]
      exact hle
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ hbd
    exact (((measurable_const.sub (Real.continuous_exp.measurable.comp measurable_neg)).div
      measurable_id).aestronglyMeasurable)
  have h2_int : IntegrableOn (fun v : ℝ => Real.exp (-v) / v) (Set.Ioi (1 : ℝ)) := by
    have hexp_int : IntegrableOn (fun v : ℝ => Real.exp (-1 * v)) (Set.Ioi (1 : ℝ)) :=
      integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1
    have hbd : ∀ᵐ v ∂(volume.restrict (Set.Ioi (1 : ℝ))), ‖Real.exp (-v) / v‖ ≤ Real.exp (-1 * v) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv1 : 1 < v := hv
      have hv0 : 0 < v := by linarith
      rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hv0.le), neg_one_mul]
      exact div_le_self (Real.exp_pos _).le hv1.le
    refine Integrable.mono' hexp_int ?_ hbd
    exact (((Real.continuous_exp.measurable.comp measurable_neg).div measurable_id).aestronglyMeasurable)
  have hharm_eq : ∀ n : ℕ, 1 ≤ n →
      (harmonic n : ℝ) - Real.log n =
        (∫ v in Set.Ioc (0 : ℝ) 1, (1 - (1 - v / (n : ℝ)) ^ n) / v) -
        (∫ v in Set.Ioi (1 : ℝ), (Set.Ioc (1 : ℝ) (n : ℝ)).indicator (fun v => (1 - v / (n : ℝ)) ^ n / v) v) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hharm_sum : (harmonic n : ℝ) = ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Icc] at hi; simp only [Finset.mem_range]; omega
      · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_Icc] at hi₁ hi₂; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi; simp only [Finset.mem_Icc] at hi
        have h1 : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ i)]; push_cast; ring
        rw [h1, one_div]
    have hterm_int : ∀ k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) = ∫ t in (0 : ℝ)..1, (1 - t) ^ k := by
      intro k
      have hsub := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ k) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
      rw [sub_self, sub_zero, integral_pow] at hsub
      simpa using hsub.symm
    have hsum_int : ∀ m : ℕ,
        ∑ k ∈ Finset.range m, ∫ t in (0 : ℝ)..1, (1 - t) ^ k =
          ∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range m, (1 - t) ^ k := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have h1 : IntervalIntegrable (fun t : ℝ => ∑ k ∈ Finset.range m, (1 - t) ^ k) volume 0 1 := by
            have hc : Continuous (fun t : ℝ => ∑ k ∈ Finset.range m, (1 - t) ^ k) := by
              clear ih; induction m with
              | zero => simp; exact continuous_const
              | succ k ihk =>
                  simp_rw [Finset.sum_range_succ]
                  exact ihk.add ((continuous_const.sub continuous_id).pow k)
            exact hc.intervalIntegrable 0 1
          have h2 : IntervalIntegrable (fun t : ℝ => (1 - t) ^ m) volume 0 1 :=
            ((continuous_const.sub continuous_id).pow m).intervalIntegrable 0 1
          rw [← intervalIntegral.integral_add h1 h2]
          refine intervalIntegral.integral_congr (fun t _ => ?_)
          rw [Finset.sum_range_succ]
    have hharm_int01 : (harmonic n : ℝ) = ∫ t in (0 : ℝ)..1, (1 - (1 - t) ^ n) / t := by
      rw [hharm_sum]
      simp_rw [hterm_int]
      rw [hsum_int n]
      refine intervalIntegral.integral_congr_ae ?_
      have hne0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := by
        rw [ae_iff]; simp
      filter_upwards [hne0] with t ht _
      have h1t : (1 - t) ≠ 1 := by intro h; exact ht (by linarith)
      rw [geom_sum_eq h1t]
      field_simp [ht]
      ring
    -- Change of variables t = v / n
    have hcv : ∫ t in (0 : ℝ)..1, (1 - (1 - t) ^ n) / t =
        ∫ v in (0 : ℝ)..(n : ℝ), (1 - (1 - v / (n : ℝ)) ^ n) / v := by
      have h := intervalIntegral.integral_comp_div (f := fun t : ℝ => (1 - (1 - t) ^ n) / t)
        (a := (0 : ℝ)) (b := (n : ℝ)) hn_pos.ne'
      rw [zero_div, div_self hn_pos.ne'] at h
      have hsimp : (∫ x in (0 : ℝ)..(n : ℝ), (1 - (1 - x / (n : ℝ)) ^ n) / (x / (n : ℝ))) =
          (n : ℝ) * ∫ x in (0 : ℝ)..(n : ℝ), (1 - (1 - x / (n : ℝ)) ^ n) / x := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (fun x _ => ?_)
        by_cases hx : x = 0
        · subst hx; simp
        · field_simp [hx, hn_pos.ne']
      rw [hsimp, smul_eq_mul] at h
      have hmul : (n : ℝ) * ∫ v in (0 : ℝ)..(n : ℝ), (1 - (1 - v / (n : ℝ)) ^ n) / v =
          (n : ℝ) * ∫ t in (0 : ℝ)..1, (1 - (1 - t) ^ n) / t := by linarith
      exact (mul_left_cancel₀ hn_pos.ne' hmul).symm
    have hf_cont_poly : ∀ v : ℝ, v ≠ 0 →
        (1 - (1 - v / (n : ℝ)) ^ n) / v = (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, (1 - v / (n : ℝ)) ^ k := by
      intro v hv
      have hne1 : 1 - v / (n : ℝ) ≠ 1 := by
        intro h
        have : v / (n : ℝ) = 0 := by linarith
        exact hv ((div_eq_zero_iff.mp this).resolve_right hn_pos.ne')
      rw [geom_sum_eq hne1]
      have hdenom : 1 - v / (n : ℝ) - 1 = -(v / (n : ℝ)) := by ring
      rw [hdenom]
      field_simp [hv, hn_pos.ne']
      ring
    have hint01_n : IntervalIntegrable (fun v : ℝ => (1 - (1 - v / (n : ℝ)) ^ n) / v) volume 0 1 := by
      have hc_sum : Continuous (fun v : ℝ => (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, (1 - v / (n : ℝ)) ^ k) := by
        have hm : ∀ m : ℕ, Continuous (fun v : ℝ => ∑ k ∈ Finset.range m, (1 - v / (n : ℝ)) ^ k) := by
          intro m
          induction m with
          | zero => simp; exact continuous_const
          | succ k ihk =>
              simp_rw [Finset.sum_range_succ]
              exact ihk.add ((continuous_const.sub (continuous_id.div_const _)).pow k)
        exact continuous_const.mul (hm n)
      have hpoly : IntervalIntegrable (fun v : ℝ => (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, (1 - v / (n : ℝ)) ^ k) volume 0 1 :=
        hc_sum.intervalIntegrable 0 1
      refine hpoly.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
      have hv0 : v ≠ 0 := by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
        exact hv.1.ne'
      exact (hf_cont_poly v hv0).symm
    have hint1n_n : IntervalIntegrable (fun v : ℝ => (1 - (1 - v / (n : ℝ)) ^ n) / v) volume 1 (n : ℝ) := by
      refine ContinuousOn.intervalIntegrable (fun v hv => ?_)
      rw [Set.uIcc_of_le hn_ge1] at hv
      have hv0 : (0 : ℝ) < v := by linarith [hv.1]
      exact ((continuousAt_const.sub ((continuousAt_const.sub (continuousAt_id.div_const _)).pow n)).div
        continuousAt_id hv0.ne').continuousWithinAt
    rw [hharm_int01, hcv, ← intervalIntegral.integral_add_adjacent_intervals hint01_n hint1n_n]
    have hlog : Real.log (n : ℝ) = ∫ v in (1 : ℝ)..(n : ℝ), (1 : ℝ) / v := by
      rw [integral_one_div_of_pos (by norm_num : (0 : ℝ) < 1) hn_pos, div_one]
    have h1v_int : IntervalIntegrable (fun v : ℝ => (1 : ℝ) / v) volume 1 (n : ℝ) := by
      refine ContinuousOn.intervalIntegrable (fun v hv => ?_)
      rw [Set.uIcc_of_le hn_ge1] at hv
      have hv0 : (0 : ℝ) < v := by linarith [hv.1]
      exact (continuousAt_const.div continuousAt_id hv0.ne').continuousWithinAt
    have hdiff_1n : (∫ v in (1 : ℝ)..(n : ℝ), (1 - (1 - v / (n : ℝ)) ^ n) / v) - Real.log (n : ℝ) =
        -(∫ v in (1 : ℝ)..(n : ℝ), (1 - v / (n : ℝ)) ^ n / v) := by
      rw [hlog, ← intervalIntegral.integral_sub hint1n_n h1v_int]
      have heq : (fun v : ℝ => (1 - (1 - v / (n : ℝ)) ^ n) / v - 1 / v) =
          fun v : ℝ => -((1 - v / (n : ℝ)) ^ n / v) := by
        ext v; ring
      rw [heq, intervalIntegral.integral_neg]
    have h01_set : ∫ v in (0 : ℝ)..1, (1 - (1 - v / (n : ℝ)) ^ n) / v =
        ∫ v in Set.Ioc (0 : ℝ) 1, (1 - (1 - v / (n : ℝ)) ^ n) / v :=
      intervalIntegral.integral_of_le (by norm_num)
    have h1n_set : ∫ v in (1 : ℝ)..(n : ℝ), (1 - v / (n : ℝ)) ^ n / v =
        ∫ v in Set.Ioi (1 : ℝ), (Set.Ioc (1 : ℝ) (n : ℝ)).indicator (fun v => (1 - v / (n : ℝ)) ^ n / v) v := by
      rw [intervalIntegral.integral_of_le hn_ge1]
      symm
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
      have hinter : Set.Ioc (1 : ℝ) (n : ℝ) ∩ Set.Ioi (1 : ℝ) = Set.Ioc (1 : ℝ) (n : ℝ) := by
        ext v; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi, and_iff_left_iff_imp]; exact fun h => h.1
      rw [hinter]
    linarith [hdiff_1n, h01_set, h1n_set]
  have ht1 : Filter.Tendsto (fun n : ℕ => ∫ v in Set.Ioc (0 : ℝ) 1, (1 - (1 - v / (n : ℝ)) ^ n) / v)
      Filter.atTop (𝓝 (∫ v in Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-v)) / v)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
    · intro n
      exact (((measurable_const.sub ((measurable_const.sub (measurable_id.div_const _)).pow_const n)).div
        measurable_id).aestronglyMeasurable)
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have hv0 : 0 < v := hv.1
      have hv1 : v ≤ 1 := hv.2
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
        have hvn_nonneg : 0 ≤ v / (n : ℝ) := div_nonneg hv0.le (by linarith)
        have hvn_le1 : v / (n : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (hv1.trans hn_ge1)
        have hpow_le1 : (1 - v / (n : ℝ)) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have hbern : 1 - v ≤ (1 - v / (n : ℝ)) ^ n := by
          have hb := one_add_mul_le_pow (a := -(v / (n : ℝ))) (by linarith) n
          have h1 : 1 + (n : ℝ) * -(v / (n : ℝ)) = 1 - v := by field_simp; ring
          have h2 : 1 + -(v / (n : ℝ)) = 1 - v / (n : ℝ) := by ring
          rw [h1, h2] at hb
          exact hb
        rw [Real.norm_of_nonneg (div_nonneg (by linarith) hv0.le), div_le_one hv0]
        linarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have hpow : Filter.Tendsto (fun n : ℕ => (1 - v / (n : ℝ)) ^ n) Filter.atTop (𝓝 (Real.exp (-v))) :=
        tendsto_one_sub_div_pow_exp v
      exact ((tendsto_const_nhds.sub hpow).div_const v)
  have ht2 : Filter.Tendsto (fun n : ℕ =>
      ∫ v in Set.Ioi (1 : ℝ), (Set.Ioc (1 : ℝ) (n : ℝ)).indicator (fun v => (1 - v / (n : ℝ)) ^ n / v) v)
      Filter.atTop (𝓝 (∫ v in Set.Ioi (1 : ℝ), Real.exp (-v) / v)) := by
    refine tendsto_integral_of_dominated_convergence (fun v => Real.exp (-v) / v) ?_ h2_int ?_ ?_
    · intro n
      exact (((((measurable_const.sub (measurable_id.div_const _)).pow_const n).div
        measurable_id).aestronglyMeasurable).indicator measurableSet_Ioc)
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv0 : 0 < v := by linarith [hv.out]
      by_cases hmem : v ∈ Set.Ioc (1 : ℝ) (n : ℝ)
      · rw [Set.indicator_of_mem hmem]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [hmem.1, hmem.2]
        have h1sub_nonneg : 0 ≤ 1 - v / (n : ℝ) := sub_nonneg.mpr ((div_le_one hn_pos).mpr hmem.2)
        have hle_exp : (1 - v / (n : ℝ)) ^ n ≤ Real.exp (-v) := by
          have h1 : 1 - v / (n : ℝ) ≤ Real.exp (-(v / (n : ℝ))) := by
            linarith [Real.add_one_le_exp (-(v / (n : ℝ)))]
          calc
            (1 - v / (n : ℝ)) ^ n ≤ (Real.exp (-(v / (n : ℝ)))) ^ n := pow_le_pow_left₀ h1sub_nonneg h1 n
            _ = Real.exp ((n : ℝ) * -(v / (n : ℝ))) := by rw [← Real.exp_nat_mul]
            _ = Real.exp (-v) := by congr 1; field_simp
        rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg h1sub_nonneg n) hv0.le)]
        exact div_le_div_of_nonneg_right hle_exp hv0.le
      · rw [Set.indicator_of_notMem hmem, norm_zero]
        exact div_nonneg (Real.exp_pos _).le hv0.le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hpow : Filter.Tendsto (fun n : ℕ => (1 - v / (n : ℝ)) ^ n / v) Filter.atTop (𝓝 (Real.exp (-v) / v)) :=
        (tendsto_one_sub_div_pow_exp v).div_const v
      refine hpow.congr' ?_
      have hev : ∀ᶠ n : ℕ in Filter.atTop, v ≤ (n : ℝ) := Filter.tendsto_atTop.mp tendsto_natCast_atTop_atTop v
      filter_upwards [hev] with n hn
      rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hv, hn⟩)]
  have hsub_tendsto : Filter.Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log n) Filter.atTop
      (𝓝 ((∫ v in Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-v)) / v) -
        (∫ v in Set.Ioi (1 : ℝ), Real.exp (-v) / v))) := by
    refine (ht1.sub ht2).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (hharm_eq n hn).symm
  exact tendsto_nhds_unique Real.tendsto_harmonic_sub_log hsub_tendsto

/-- Recursive construction of the Dickman function `ρ(u)` on `(0, n + 1]`. -/
noncomputable def dickmanRhoAux : ℕ → ℝ → ℝ
  | 0, u => if 0 < u ∧ u ≤ 1 then 1 else 0
  | n + 1, u =>
      if u ≤ (n + 1 : ℝ) then dickmanRhoAux n u
      else if u ≤ (n + 2 : ℝ) then
        dickmanRhoAux n (n + 1 : ℝ) - ∫ t in ((n + 1 : ℝ))..u, dickmanRhoAux n (t - 1) / t
      else 0

lemma dickmanRhoAux_zero (u : ℝ) :
    dickmanRhoAux 0 u = if 0 < u ∧ u ≤ 1 then 1 else 0 := rfl

lemma dickmanRhoAux_succ_of_le (n : ℕ) {u : ℝ} (hu : u ≤ (n + 1 : ℝ)) :
    dickmanRhoAux (n + 1) u = dickmanRhoAux n u := by
  change (if u ≤ (n + 1 : ℝ) then dickmanRhoAux n u else _) = dickmanRhoAux n u
  exact ite_eq_left_iff.mpr (fun h => (h hu).elim)

lemma dickmanRhoAux_succ_of_Ioc (n : ℕ) {u : ℝ} (h1 : (n + 1 : ℝ) < u) (h2 : u ≤ (n + 2 : ℝ)) :
    dickmanRhoAux (n + 1) u =
      dickmanRhoAux n (n + 1 : ℝ) - ∫ t in ((n + 1 : ℝ))..u, dickmanRhoAux n (t - 1) / t := by
  change (if u ≤ (n + 1 : ℝ) then dickmanRhoAux n u
    else if u ≤ (n + 2 : ℝ) then
      dickmanRhoAux n (n + 1 : ℝ) - ∫ t in ((n + 1 : ℝ))..u, dickmanRhoAux n (t - 1) / t
    else 0) = _
  rw [ite_eq_right_iff.mpr (fun h => (not_le.mpr h1 h).elim)]
  exact ite_eq_left_iff.mpr (fun h => (h h2).elim)

lemma dickmanRhoAux_of_le {n m : ℕ} (hnm : n ≤ m) {u : ℝ} (hu : u ≤ (n + 1 : ℝ)) :
    dickmanRhoAux m u = dickmanRhoAux n u := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ k hnk ih =>
      have huk : u ≤ (k + 1 : ℝ) := hu.trans (by exact_mod_cast Nat.add_le_add_right hnk 1)
      rw [dickmanRhoAux_succ_of_le k huk, ih]

lemma dickmanRhoAux_zero_of_nonpos : ∀ (n : ℕ) {u : ℝ}, u ≤ 0 → dickmanRhoAux n u = 0
  | 0, u, hu => by
      rw [dickmanRhoAux_zero]
      exact ite_eq_right_iff.mpr (fun h => by linarith [h.1])
  | n + 1, u, hu => by
      rw [dickmanRhoAux_succ_of_le n (by linarith : u ≤ (n + 1 : ℝ))]
      exact dickmanRhoAux_zero_of_nonpos n hu

lemma dickmanRhoAux_zero_of_gt : ∀ (n : ℕ) {u : ℝ}, (n + 1 : ℝ) < u → dickmanRhoAux n u = 0
  | 0, u, hu => by
      rw [dickmanRhoAux_zero]
      exact ite_eq_right_iff.mpr (fun h => by linarith [h.2])
  | n + 1, u, hu => by
      have h1 : ¬ u ≤ (n + 1 : ℝ) := by push_cast at hu ⊢; linarith
      have h2 : ¬ u ≤ (n + 2 : ℝ) := by push_cast at hu ⊢; linarith
      change (if u ≤ (n + 1 : ℝ) then _ else if u ≤ (n + 2 : ℝ) then _ else 0) = 0
      rw [ite_eq_right_iff.mpr (fun h => (h1 h).elim), ite_eq_right_iff.mpr (fun h => (h2 h).elim)]

/-- Core structural properties of `dickmanRhoAux n`, proved simultaneously by induction on `n`. -/
lemma dickmanRhoAux_props : ∀ n : ℕ,
    ContinuousOn (dickmanRhoAux n) (Set.Ioc 0 (n + 1 : ℝ)) ∧
    (∀ u, 0 < u → u ≤ (n + 1 : ℝ) → 0 < dickmanRhoAux n u) ∧
    (∀ u, dickmanRhoAux n u ≤ 1) ∧
    (∀ u, 0 ≤ dickmanRhoAux n u) ∧
    (∀ u, 0 < u → u ≤ (n + 1 : ℝ) → u * dickmanRhoAux n u = ∫ t in (u - 1)..u, dickmanRhoAux n t)
  | 0 => by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · refine (continuousOn_const (c := (1 : ℝ))).congr (fun u hu => ?_)
        rw [dickmanRhoAux_zero]
        have hu1 : u ≤ 1 := by simpa using hu.2
        exact ite_eq_left_iff.mpr (fun h => (h ⟨hu.1, hu1⟩).elim)
      · intro u hu0 hu1
        have hu1' : u ≤ 1 := by simpa using hu1
        rw [dickmanRhoAux_zero, ite_eq_left_iff.mpr (fun h => (h ⟨hu0, hu1'⟩).elim)]
        norm_num
      · intro u; rw [dickmanRhoAux_zero]; split_ifs <;> norm_num
      · intro u; rw [dickmanRhoAux_zero]; split_ifs <;> norm_num
      · intro u hu0 hu1
        have hu1' : u ≤ 1 := by simpa using hu1
        have hu_val : dickmanRhoAux 0 u = 1 := by
          rw [dickmanRhoAux_zero]; exact ite_eq_left_iff.mpr (fun h => (h ⟨hu0, hu1'⟩).elim)
        rw [hu_val, mul_one]
        have hsplit : ∫ t in (u - 1)..u, dickmanRhoAux 0 t =
            (∫ t in (u - 1)..(0 : ℝ), dickmanRhoAux 0 t) + ∫ t in (0 : ℝ)..u, dickmanRhoAux 0 t := by
          have hi1 : IntervalIntegrable (dickmanRhoAux 0) volume (u - 1) 0 := by
            refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
            rw [Set.uIoc_of_le (by linarith : u - 1 ≤ 0)] at ht
            exact (dickmanRhoAux_zero_of_nonpos 0 ht.2).symm
          have hi2 : IntervalIntegrable (dickmanRhoAux 0) volume 0 u := by
            refine (intervalIntegrable_const (c := (1 : ℝ))).congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
            rw [Set.uIoc_of_le hu0.le] at ht
            rw [dickmanRhoAux_zero]
            exact (ite_eq_left_iff.mpr (fun h => (h ⟨ht.1, ht.2.trans hu1'⟩).elim)).symm
          exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
        rw [hsplit]
        have hleft : ∫ t in (u - 1)..(0 : ℝ), dickmanRhoAux 0 t = 0 := by
          rw [intervalIntegral.integral_of_le (by linarith : u - 1 ≤ 0)]
          refine setIntegral_eq_zero_of_forall_eq_zero (fun t ht => ?_)
          exact dickmanRhoAux_zero_of_nonpos 0 ht.2
        have hright : ∫ t in (0 : ℝ)..u, dickmanRhoAux 0 t = u := by
          rw [intervalIntegral.integral_of_le hu0.le]
          have hcongr : ∫ t in Set.Ioc (0 : ℝ) u, dickmanRhoAux 0 t = ∫ t in Set.Ioc (0 : ℝ) u, (1 : ℝ) := by
            refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
            rw [dickmanRhoAux_zero]
            exact ite_eq_left_iff.mpr (fun h => (h ⟨ht.1, ht.2.trans hu1'⟩).elim)
          rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hu0.le, sub_zero]
        linarith
  | n + 1 => by
      obtain ⟨hcont_n, hpos_n, hle1_n, hnonneg_n, hint_n⟩ := dickmanRhoAux_props n
      have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
      let g : ℝ → ℝ := fun t => dickmanRhoAux n (t - 1) / t
      have hg_int_icc : IntegrableOn g (Set.uIcc (n + 1 : ℝ) (n + 2 : ℝ)) volume := by
        rw [Set.uIcc_of_le (by linarith : (n + 1 : ℝ) ≤ (n + 2 : ℝ)),
          integrableOn_Icc_iff_integrableOn_Ioc]
        have hcont_g : ContinuousOn g (Set.Ioc (n + 1 : ℝ) (n + 2 : ℝ)) := by
          intro t ht
          have ht0 : 0 < t := by linarith [ht.1]
          have hsub_cont : ContinuousWithinAt (fun x : ℝ => x - 1) (Set.Ioc (n + 1 : ℝ) (n + 2 : ℝ)) t :=
            (continuousAt_id.sub continuousAt_const).continuousWithinAt
          have hc1 : ContinuousWithinAt (dickmanRhoAux n) (Set.Ioc (0 : ℝ) (n + 1 : ℝ)) (t - 1) :=
            hcont_n (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have hc2 : ContinuousWithinAt (fun x : ℝ => dickmanRhoAux n (x - 1)) (Set.Ioc (n + 1 : ℝ) (n + 2 : ℝ)) t :=
            hc1.comp (f := fun x : ℝ => x - 1) hsub_cont (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
          exact hc2.div continuousWithinAt_id ht0.ne'
        refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
          (hcont_g.aestronglyMeasurable measurableSet_Ioc) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht1 : 1 ≤ t := by linarith [ht.1]
        have ht0 : 0 < t := by linarith
        rw [Real.norm_of_nonneg (div_nonneg (hnonneg_n _) ht0.le)]
        exact (div_le_one ht0).mpr ((hle1_n _).trans ht1)
      have hg_int : IntervalIntegrable g volume (n + 1 : ℝ) (n + 2 : ℝ) := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
        rwa [Set.uIcc_of_le (by linarith : (n + 1 : ℝ) ≤ (n + 2 : ℝ))] at hg_int_icc
      let F : ℝ → ℝ := fun u => dickmanRhoAux n (n + 1 : ℝ) - ∫ t in ((n + 1 : ℝ))..u, g t
      have hF_cont : ContinuousOn F (Set.Icc (n + 1 : ℝ) (n + 2 : ℝ)) := by
        refine continuousOn_const.sub ?_
        have hprim := intervalIntegral.continuousOn_primitive_interval hg_int_icc
        rwa [Set.uIcc_of_le (by linarith : (n + 1 : ℝ) ≤ (n + 2 : ℝ))] at hprim
      have hF_eq : ∀ u ∈ Set.Icc (n + 1 : ℝ) (n + 2 : ℝ), dickmanRhoAux (n + 1) u = F u := by
        intro u hu
        by_cases hle : u ≤ (n + 1 : ℝ)
        · have hu_eq : u = (n + 1 : ℝ) := le_antisymm hle hu.1
          rw [dickmanRhoAux_succ_of_le n hle, hu_eq]
          simp [F]
        · exact dickmanRhoAux_succ_of_Ioc n (lt_of_not_ge hle) hu.2
      -- Continuity of dickmanRhoAux (n + 1) on (0, n + 2]
      have hcont_ioc : ContinuousOn (dickmanRhoAux (n + 1)) (Set.Ioc 0 (n + 2 : ℝ)) := by
        intro u hu
        by_cases hlt : u < (n + 1 : ℝ)
        · have hmem : Set.Ioo (0 : ℝ) (n + 1 : ℝ) ∈ 𝓝 u := Ioo_mem_nhds hu.1 hlt
          have heq_nhds : dickmanRhoAux (n + 1) =ᶠ[𝓝 u] dickmanRhoAux n := by
            filter_upwards [hmem] with x hx
            exact dickmanRhoAux_succ_of_le n hx.2.le
          have hcn : ContinuousAt (dickmanRhoAux n) u :=
            hcont_n.continuousAt (Ioc_mem_nhds hu.1 hlt)
          exact (hcn.congr heq_nhds.symm).continuousWithinAt
        · push Not at hlt
          by_cases hgt : (n + 1 : ℝ) < u
          · have hsub : Set.Icc (n + 1 : ℝ) (n + 2 : ℝ) ∈ 𝓝[Set.Ioc (0 : ℝ) (n + 2 : ℝ)] u := by
              rw [mem_nhdsWithin]
              refine ⟨Set.Ioi (n + 1 : ℝ), isOpen_Ioi, hgt, fun x hx => ⟨hx.1.le, hx.2.2⟩⟩
            have hcF : ContinuousWithinAt F (Set.Icc (n + 1 : ℝ) (n + 2 : ℝ)) u := hF_cont u ⟨hlt, hu.2⟩
            have hc1 : ContinuousWithinAt (dickmanRhoAux (n + 1)) (Set.Icc (n + 1 : ℝ) (n + 2 : ℝ)) u :=
              hcF.congr hF_eq (hF_eq u ⟨hlt, hu.2⟩)
            exact hc1.mono_of_mem_nhdsWithin hsub
          · have hu_eq : u = (n + 1 : ℝ) := le_antisymm (not_lt.mp hgt) hlt
            subst hu_eq
            have hleft : ContinuousWithinAt (dickmanRhoAux (n + 1)) (Set.Ioc (0 : ℝ) (n + 1 : ℝ)) (n + 1 : ℝ) := by
              have h1 := hcont_n (n + 1 : ℝ) ⟨by positivity, le_rfl⟩
              exact h1.congr (fun x hx => dickmanRhoAux_succ_of_le n hx.2) (dickmanRhoAux_succ_of_le n le_rfl)
            have hright : ContinuousWithinAt (dickmanRhoAux (n + 1)) (Set.Icc (n + 1 : ℝ) (n + 2 : ℝ)) (n + 1 : ℝ) :=
              (hF_cont (n + 1 : ℝ) ⟨le_rfl, by linarith⟩).congr hF_eq (hF_eq (n + 1 : ℝ) ⟨le_rfl, by linarith⟩)
            have hunion : Set.Ioc (0 : ℝ) (n + 1 : ℝ) ∪ Set.Icc (n + 1 : ℝ) (n + 2 : ℝ) = Set.Ioc (0 : ℝ) (n + 2 : ℝ) := by
              ext x; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Icc]
              constructor
              · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                · exact ⟨h1, by linarith⟩
                · exact ⟨by linarith, h2⟩
              · rintro ⟨h1, h2⟩
                by_cases hx : x ≤ (n + 1 : ℝ)
                · exact Or.inl ⟨h1, hx⟩
                · exact Or.inr ⟨le_of_not_ge hx, h2⟩
            rw [← hunion]
            exact hleft.union hright
      have hcont_succ : ContinuousOn (dickmanRhoAux (n + 1)) (Set.Ioc 0 ((n + 1 : ℕ) + 1 : ℝ)) := by
        rwa [hcast]
      have hrho_int_icc : IntegrableOn (dickmanRhoAux (n + 1)) (Set.uIcc 0 (n + 2 : ℝ)) volume := by
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ (n + 2 : ℝ)),
          integrableOn_Icc_iff_integrableOn_Ioc]
        have hbd : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) (n + 2 : ℝ))),
            ‖dickmanRhoAux (n + 1) t‖ ≤ 1 + (n + 2 : ℝ) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          by_cases hle : t ≤ (n + 1 : ℝ)
          · rw [dickmanRhoAux_succ_of_le n hle, Real.norm_of_nonneg (hnonneg_n t)]
            linarith [hle1_n t]
          · rw [hF_eq t ⟨le_of_not_ge hle, ht.2⟩]
            dsimp [F]
            have hint_nonneg : 0 ≤ ∫ x in ((n + 1 : ℝ))..t, g x := by
              refine intervalIntegral.integral_nonneg (le_of_not_ge hle) (fun x hx => ?_)
              exact div_nonneg (hnonneg_n _) (by linarith [hx.1])
            have hint_le : ∫ x in ((n + 1 : ℝ))..t, g x ≤ t - (n + 1 : ℝ) := by
              have hle1_g : ∀ x ∈ Set.Icc (n + 1 : ℝ) t, g x ≤ 1 := fun x hx =>
                (div_le_one (by linarith [hx.1])).mpr ((hle1_n _).trans (by linarith [hx.1]))
              have hmono := intervalIntegral.integral_mono_on (le_of_not_ge hle)
                (hg_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨le_of_not_ge hle, ht.2⟩))))
                intervalIntegrable_const hle1_g
              simpa using hmono
            rw [abs_le]
            constructor <;> linarith [hnonneg_n (n + 1 : ℝ), hle1_n (n + 1 : ℝ), ht.2]
        exact Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (hcont_ioc.aestronglyMeasurable measurableSet_Ioc) hbd
      have hrho_int_0_n2 : IntervalIntegrable (dickmanRhoAux (n + 1)) volume 0 (n + 2 : ℝ) := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)]
        rwa [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ (n + 2 : ℝ))] at hrho_int_icc
      -- Integral equation u * ρ(u) = ∫_{u-1}^u ρ(t) dt on (0, n + 2]
      have hint_succ : ∀ u, 0 < u → u ≤ ((n + 1 : ℕ) + 1 : ℝ) →
          u * dickmanRhoAux (n + 1) u = ∫ t in (u - 1)..u, dickmanRhoAux (n + 1) t := by
        intro u hu0 hu2
        rw [hcast] at hu2
        by_cases hle : u ≤ (n + 1 : ℝ)
        · rw [dickmanRhoAux_succ_of_le n hle, hint_n u hu0 hle]
          refine intervalIntegral.integral_congr (fun t ht => ?_)
          rw [Set.uIcc_of_le (by linarith : u - 1 ≤ u)] at ht
          exact (dickmanRhoAux_succ_of_le n (ht.2.trans hle)).symm
        · push Not at hle
          let H : ℝ → ℝ := fun x =>
            x * dickmanRhoAux (n + 1) x -
              ((∫ t in (0 : ℝ)..x, dickmanRhoAux (n + 1) t) -
               (∫ t in (0 : ℝ)..(x - 1), dickmanRhoAux (n + 1) t))
          have hH_eq_diff : ∀ x ∈ Set.Icc (n + 1 : ℝ) (n + 2 : ℝ),
              H x = x * dickmanRhoAux (n + 1) x - ∫ t in (x - 1)..x, dickmanRhoAux (n + 1) t := by
            intro x hx
            dsimp [H]
            have hi1 : IntervalIntegrable (dickmanRhoAux (n + 1)) volume 0 (x - 1) :=
              hrho_int_0_n2.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
                (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [hx.1], by linarith [hx.2]⟩)))
            have hi2 : IntervalIntegrable (dickmanRhoAux (n + 1)) volume (x - 1) x :=
              hrho_int_0_n2.mono_set (Set.uIcc_subset_uIcc
                (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [hx.1], by linarith [hx.2]⟩))
                (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [hx.1], hx.2⟩)))
            rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
            ring
          have hH_cont : ContinuousOn H (Set.Icc (n + 1 : ℝ) (n + 2 : ℝ)) := by
            have hprim0 := intervalIntegral.continuousOn_primitive_interval hrho_int_icc
            rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ (n + 2 : ℝ))] at hprim0
            have hc1 : ContinuousOn (fun x => x * dickmanRhoAux (n + 1) x) (Set.Icc (n + 1 : ℝ) (n + 2 : ℝ)) :=
              continuousOn_id.mul (hF_cont.congr hF_eq)
            have hc2 : ContinuousOn (fun x => ∫ t in (0 : ℝ)..x, dickmanRhoAux (n + 1) t) (Set.Icc (n + 1 : ℝ) (n + 2 : ℝ)) :=
              hprim0.mono (fun x hx => ⟨by linarith [hx.1], hx.2⟩)
            have hc3 : ContinuousOn (fun x => ∫ t in (0 : ℝ)..(x - 1), dickmanRhoAux (n + 1) t) (Set.Icc (n + 1 : ℝ) (n + 2 : ℝ)) :=
              hprim0.comp (continuousOn_id.sub continuousOn_const) (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
            exact hc1.sub (hc2.sub hc3)
          have hH_deriv : ∀ x ∈ Set.Ioo (n + 1 : ℝ) (n + 2 : ℝ), HasDerivAt H 0 x := by
            intro x hx
            have hx0 : 0 < x := by linarith [hx.1]
            have hF_d : HasDerivAt F (-g x) x := by
              have hg_cont_ioo : ContinuousOn g (Set.Ioo (n + 1 : ℝ) (n + 2 : ℝ)) := by
                intro t ht
                have ht0 : 0 < t := by linarith [ht.1]
                have hsub_c : ContinuousWithinAt (fun y : ℝ => y - 1) (Set.Ioo (n + 1 : ℝ) (n + 2 : ℝ)) t :=
                  (continuousAt_id.sub continuousAt_const).continuousWithinAt
                have hc1 : ContinuousWithinAt (dickmanRhoAux n) (Set.Ioc (0 : ℝ) (n + 1 : ℝ)) (t - 1) :=
                  hcont_n (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
                exact (hc1.comp (f := fun y : ℝ => y - 1) hsub_c (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)).div
                  continuousWithinAt_id ht0.ne'
              have hg_cont_x : ContinuousAt g x := hg_cont_ioo.continuousAt (Ioo_mem_nhds hx.1 hx.2)
              have hg_sm : StronglyMeasurableAtFilter g (𝓝 x) volume :=
                hg_cont_ioo.stronglyMeasurableAtFilter isOpen_Ioo x hx
              have hg_int_x : IntervalIntegrable g volume (n + 1 : ℝ) x :=
                hg_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hx.1.le, hx.2.le⟩)))
              have hprim_d := intervalIntegral.integral_hasDerivAt_right hg_int_x hg_sm hg_cont_x
              have hsub : HasDerivAt (fun u => dickmanRhoAux n (n + 1 : ℝ) - ∫ t in ((n + 1 : ℝ))..u, g t)
                  (0 - g x) x := (hasDerivAt_const x (dickmanRhoAux n (n + 1 : ℝ))).sub hprim_d
              simpa [F] using hsub
            have hrho_d : HasDerivAt (dickmanRhoAux (n + 1)) (-g x) x := by
              refine hF_d.congr_of_eventuallyEq ?_
              filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
              exact hF_eq y ⟨hy.1.le, hy.2.le⟩
            have hprod_d : HasDerivAt (fun y => y * dickmanRhoAux (n + 1) y)
                (1 * dickmanRhoAux (n + 1) x + x * (-g x)) x :=
              (hasDerivAt_id x).mul hrho_d
            have hrho_cont_ioo : ContinuousOn (dickmanRhoAux (n + 1)) (Set.Ioo (0 : ℝ) (n + 2 : ℝ)) :=
              hcont_ioc.mono Set.Ioo_subset_Ioc_self
            have hrho_cont_x : ContinuousAt (dickmanRhoAux (n + 1)) x :=
              hrho_cont_ioo.continuousAt (Ioo_mem_nhds hx0 hx.2)
            have hrho_sm_x : StronglyMeasurableAtFilter (dickmanRhoAux (n + 1)) (𝓝 x) volume :=
              hrho_cont_ioo.stronglyMeasurableAtFilter isOpen_Ioo x ⟨hx0, hx.2⟩
            have hrho_cont_xm1 : ContinuousAt (dickmanRhoAux (n + 1)) (x - 1) :=
              hrho_cont_ioo.continuousAt (Ioo_mem_nhds (by linarith [hx.1]) (by linarith [hx.2]))
            have hrho_sm_xm1 : StronglyMeasurableAtFilter (dickmanRhoAux (n + 1)) (𝓝 (x - 1)) volume :=
              hrho_cont_ioo.stronglyMeasurableAtFilter isOpen_Ioo (x - 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩
            have hint1_d : HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, dickmanRhoAux (n + 1) t)
                (dickmanRhoAux (n + 1) x) x :=
              intervalIntegral.integral_hasDerivAt_right
                (hrho_int_0_n2.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hx0.le, hx.2.le⟩))))
                hrho_sm_x hrho_cont_x
            have hint2_d : HasDerivAt (fun y => ∫ t in (0 : ℝ)..(y - 1), dickmanRhoAux (n + 1) t)
                (dickmanRhoAux (n + 1) (x - 1) * 1) x := by
              have hbase := intervalIntegral.integral_hasDerivAt_right
                (hrho_int_0_n2.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [hx.1], by linarith [hx.2]⟩))))
                hrho_sm_xm1 hrho_cont_xm1
              exact hbase.comp x ((hasDerivAt_id x).sub_const 1)
            have hsub_d := hprod_d.sub (hint1_d.sub hint2_d)
            have hval : (1 * dickmanRhoAux (n + 1) x + x * -g x) -
                (dickmanRhoAux (n + 1) x - dickmanRhoAux (n + 1) (x - 1) * 1) = 0 := by
              have heq_xm1 : dickmanRhoAux (n + 1) (x - 1) = dickmanRhoAux n (x - 1) :=
                dickmanRhoAux_succ_of_le n (by linarith [hx.2])
              dsimp [g]
              rw [heq_xm1]
              field_simp [hx0.ne']
              ring
            rwa [hval] at hsub_d
          have hHu_eq : H u = H (n + 1 : ℝ) := by
            by_contra hne
            have hmvt := exists_hasDerivAt_eq_slope H (fun _ => 0) hle
              (hH_cont.mono (Set.Icc_subset_Icc_right hu2))
              (fun x hx => hH_deriv x ⟨hx.1, hx.2.trans_le hu2⟩)
            rcases hmvt with ⟨c, _, hc⟩
            have hdiff0 : H u - H (n + 1 : ℝ) = 0 := by
              have hpos_d : 0 < u - (n + 1 : ℝ) := sub_pos.mpr hle
              exact (div_eq_zero_iff.mp hc.symm).resolve_right hpos_d.ne'
            exact hne (sub_eq_zero.mp hdiff0)
          have hHn1 : H (n + 1 : ℝ) = 0 := by
            rw [hH_eq_diff (n + 1 : ℝ) ⟨le_rfl, by linarith⟩]
            have heq1 : dickmanRhoAux (n + 1) (n + 1 : ℝ) = dickmanRhoAux n (n + 1 : ℝ) :=
              dickmanRhoAux_succ_of_le n le_rfl
            have heq2 : ∫ t in ((n + 1 : ℝ) - 1)..(n + 1 : ℝ), dickmanRhoAux (n + 1) t =
                ∫ t in ((n + 1 : ℝ) - 1)..(n + 1 : ℝ), dickmanRhoAux n t := by
              refine intervalIntegral.integral_congr (fun t ht => ?_)
              rw [Set.uIcc_of_le (by linarith : (n + 1 : ℝ) - 1 ≤ (n + 1 : ℝ))] at ht
              exact dickmanRhoAux_succ_of_le n ht.2
            rw [heq1, heq2, hint_n (n + 1 : ℝ) (by positivity) le_rfl, sub_self]
          rw [hH_eq_diff u ⟨hle.le, hu2⟩] at hHu_eq
          linarith [hHu_eq, hHn1]
      -- Positivity on (0, n + 2]
      have hpos_succ : ∀ u, 0 < u → u ≤ ((n + 1 : ℕ) + 1 : ℝ) → 0 < dickmanRhoAux (n + 1) u := by
        intro u hu0 hu2
        rw [hcast] at hu2
        by_cases hle : u ≤ (n + 1 : ℝ)
        · rw [dickmanRhoAux_succ_of_le n hle]; exact hpos_n u hu0 hle
        · by_contra hnot
          push Not at hnot
          let S : Set ℝ := {x ∈ Set.Icc (n + 1 : ℝ) (n + 2 : ℝ) | dickmanRhoAux (n + 1) x ≤ 0}
          have hS_ne : S.Nonempty := ⟨u, ⟨le_of_not_ge hle, hu2⟩, hnot⟩
          have hS_closed : IsClosed S := by
            have h1 : S = {x ∈ Set.Icc (n + 1 : ℝ) (n + 2 : ℝ) | F x ≤ 0} := by
              ext x; simp only [S, Set.mem_ofPred_eq]
              constructor
              · rintro ⟨hx, hle0⟩; exact ⟨hx, by rwa [← hF_eq x hx]⟩
              · rintro ⟨hx, hle0⟩; exact ⟨hx, by rwa [hF_eq x hx]⟩
            rw [h1]
            exact hF_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
          have hS_bdd : BddBelow S := ⟨(n + 1 : ℝ), fun x hx => hx.1.1⟩
          let u0 : ℝ := sInf S
          have hu0_mem : u0 ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
          have hu0_gt : (n + 1 : ℝ) < u0 := by
            refine lt_of_le_of_ne hu0_mem.1.1 (fun heq => ?_)
            have h1 : 0 < dickmanRhoAux (n + 1) (n + 1 : ℝ) := by
              rw [dickmanRhoAux_succ_of_le n le_rfl]; exact hpos_n _ (by positivity) le_rfl
            have h2 := hu0_mem.2
            rw [← heq] at h2
            linarith
          have hall_pos : ∀ t ∈ Set.Ioo (u0 - 1) u0, 0 < dickmanRhoAux (n + 1) t := by
            intro t ht
            by_cases htl : t ≤ (n + 1 : ℝ)
            · rw [dickmanRhoAux_succ_of_le n htl]
              exact hpos_n t (by linarith [ht.1, hu0_gt]) htl
            · by_contra htn
              push Not at htn
              have ht_mem : t ∈ S := ⟨⟨le_of_not_ge htl, ht.2.le.trans hu0_mem.1.2⟩, htn⟩
              have hle_inf : u0 ≤ t := csInf_le hS_bdd ht_mem
              linarith [ht.2]
          have hint_pos : 0 < ∫ t in (u0 - 1)..u0, dickmanRhoAux (n + 1) t := by
            rw [intervalIntegral.integral_of_le (by linarith : u0 - 1 ≤ u0)]
            have hcont_sub : ContinuousOn (dickmanRhoAux (n + 1)) (Set.Ioo (u0 - 1) u0) :=
              hcont_ioc.mono (fun t ht => ⟨by linarith [ht.1, hu0_gt], ht.2.le.trans hu0_mem.1.2⟩)
            have hnonneg_ioc : ∀ t ∈ Set.Ioc (u0 - 1) u0, 0 ≤ dickmanRhoAux (n + 1) t := by
              intro t ht
              by_cases htu : t < u0
              · exact (hall_pos t ⟨ht.1, htu⟩).le
              · have hteq : t = u0 := le_antisymm ht.2 (not_lt.mp htu)
                subst hteq
                have hnhds_le : 𝓝[<] u0 ≤ 𝓝[Set.Ioc (0 : ℝ) (n + 2 : ℝ)] u0 := by
                  rw [nhdsWithin_le_iff, mem_nhdsWithin]
                  exact ⟨Set.Ioi (0 : ℝ), isOpen_Ioi, show 0 < u0 by linarith [hu0_gt, Nat.cast_nonneg (α := ℝ) n],
                    fun x hx => ⟨hx.1, hx.2.le.trans hu0_mem.1.2⟩⟩
                have hlim : Filter.Tendsto (dickmanRhoAux (n + 1)) (𝓝[<] u0) (𝓝 (dickmanRhoAux (n + 1) u0)) :=
                  (hcont_ioc u0 ⟨by linarith [hu0_gt, Nat.cast_nonneg (α := ℝ) n], hu0_mem.1.2⟩).mono_left hnhds_le
                have hev : ∀ᶠ x in 𝓝[<] u0, 0 ≤ dickmanRhoAux (n + 1) x := by
                  rw [eventually_nhdsWithin_iff]
                  filter_upwards [Ioi_mem_nhds (by linarith : u0 - 1 < u0)] with x hx hlt
                  exact (hall_pos x ⟨hx, hlt⟩).le
                exact ge_of_tendsto hlim hev
            have hne_ae : IntegrableOn (dickmanRhoAux (n + 1)) (Set.Ioc (u0 - 1) u0) := by
              rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
              exact hrho_int_0_n2.mono_set (Set.uIcc_subset_uIcc
                (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [hu0_gt, Nat.cast_nonneg (α := ℝ) n], by linarith [hu0_mem.1.2]⟩))
                (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [hu0_gt, Nat.cast_nonneg (α := ℝ) n], hu0_mem.1.2⟩)))
            have hmid : u0 - 1 / 2 ∈ Set.Ioo (u0 - 1) u0 := ⟨by linarith, by linarith⟩
            have hmid_pos : 0 < dickmanRhoAux (n + 1) (u0 - 1 / 2) := hall_pos _ hmid
            have hcont_mid : ContinuousAt (dickmanRhoAux (n + 1)) (u0 - 1 / 2) :=
              hcont_sub.continuousAt (Ioo_mem_nhds hmid.1 hmid.2)
            obtain ⟨δ, hδpos, hδball⟩ := Metric.continuousAt_iff.mp hcont_mid (dickmanRhoAux (n + 1) (u0 - 1 / 2) / 2) (by linarith)
            let ε : ℝ := min (δ / 2) (1 / 4)
            have hεpos : 0 < ε := lt_min (by linarith) (by norm_num)
            have hsub_int : Set.Ioc (u0 - 1 / 2 - ε) (u0 - 1 / 2 + ε) ⊆ Set.Ioc (u0 - 1) u0 := by
              intro x hx
              have hε14 : ε ≤ 1 / 4 := min_le_right _ _
              exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
            have hlow : ∀ x ∈ Set.Ioc (u0 - 1 / 2 - ε) (u0 - 1 / 2 + ε),
                dickmanRhoAux (n + 1) (u0 - 1 / 2) / 2 ≤ dickmanRhoAux (n + 1) x := by
              intro x hx
              have hdist : dist x (u0 - 1 / 2) < δ := by
                rw [Real.dist_eq, abs_lt]
                have hεd : ε ≤ δ / 2 := min_le_left _ _
                constructor <;> linarith [hx.1, hx.2]
              have hval := hδball hdist
              rw [Real.dist_eq, abs_lt] at hval
              linarith [hval.1]
            have hstep1 : (dickmanRhoAux (n + 1) (u0 - 1 / 2) / 2) * (2 * ε) ≤
                ∫ t in Set.Ioc (u0 - 1 / 2 - ε) (u0 - 1 / 2 + ε), dickmanRhoAux (n + 1) t := by
              have hle_int := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
                (hne_ae.mono_set hsub_int) measurableSet_Ioc hlow
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)] at hle_int
              linarith
            have hstep2 : ∫ t in Set.Ioc (u0 - 1 / 2 - ε) (u0 - 1 / 2 + ε), dickmanRhoAux (n + 1) t ≤
                ∫ t in Set.Ioc (u0 - 1) u0, dickmanRhoAux (n + 1) t :=
              setIntegral_mono_set hne_ae (ae_restrict_of_forall_mem measurableSet_Ioc hnonneg_ioc)
                (Filter.Eventually.of_forall hsub_int)
            have hprod_pos : 0 < (dickmanRhoAux (n + 1) (u0 - 1 / 2) / 2) * (2 * ε) := by positivity
            linarith
          have heq_u0 := hint_succ u0 (by linarith [hu0_gt]) (by rw [hcast]; exact hu0_mem.1.2)
          have hmul_le0 : u0 * dickmanRhoAux (n + 1) u0 ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith [hu0_gt]) hu0_mem.2
          linarith
      have hle1_succ : ∀ u, dickmanRhoAux (n + 1) u ≤ 1 := by
        intro u
        by_cases h1 : u ≤ (n + 1 : ℝ)
        · rw [dickmanRhoAux_succ_of_le n h1]; exact hle1_n u
        · by_cases h2 : u ≤ (n + 2 : ℝ)
          · rw [dickmanRhoAux_succ_of_Ioc n (lt_of_not_ge h1) h2]
            have hint_nn : 0 ≤ ∫ t in ((n + 1 : ℝ))..u, dickmanRhoAux n (t - 1) / t :=
              intervalIntegral.integral_nonneg (le_of_not_ge h1) (fun t ht =>
                div_nonneg (hnonneg_n _) (by linarith [ht.1]))
            linarith [hle1_n (n + 1 : ℝ)]
          · rw [dickmanRhoAux_zero_of_gt (n + 1) (by rw [hcast]; exact lt_of_not_ge h2)]
            norm_num
      have hnonneg_succ : ∀ u, 0 ≤ dickmanRhoAux (n + 1) u := by
        intro u
        by_cases hu0 : u ≤ 0
        · rw [dickmanRhoAux_zero_of_nonpos (n + 1) hu0]
        · push Not at hu0
          by_cases hu2 : u ≤ ((n + 1 : ℕ) + 1 : ℝ)
          · exact (hpos_succ u hu0 hu2).le
          · push Not at hu2
            rw [dickmanRhoAux_zero_of_gt (n + 1) hu2]
      exact ⟨hcont_succ, hpos_succ, hle1_succ, hnonneg_succ, hint_succ⟩

/-- The Dickman function `ρ(u)` on `ℝ`: `0` for `u ≤ 0`, `1` for `0 < u ≤ 1`,
and `u * ρ(u) = ∫_{u-1}^u ρ(t) dt` for all `u > 0`. -/
noncomputable def dickmanRho (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else dickmanRhoAux ⌊u⌋₊ u

lemma dickmanRho_of_nonpos {u : ℝ} (hu : u ≤ 0) : dickmanRho u = 0 := by
  simp [dickmanRho, hu]

lemma dickmanRho_eq_aux {n : ℕ} {u : ℝ} (hu : u ≤ (n + 1 : ℝ)) :
    dickmanRho u = dickmanRhoAux n u := by
  by_cases h0 : u ≤ 0
  · rw [dickmanRho_of_nonpos h0, dickmanRhoAux_zero_of_nonpos n h0]
  · push Not at h0
    simp only [dickmanRho, not_le.mpr h0, ↓reduceIte]
    by_cases hle_n : ⌊u⌋₊ ≤ n
    · exact (dickmanRhoAux_of_le hle_n (Nat.lt_floor_add_one u).le).symm
    · have hfl_gt : n < ⌊u⌋₊ := Nat.lt_of_not_ge hle_n
      have hge : (n + 1 : ℝ) ≤ u := by
        have h1 : (n + 1 : ℕ) ≤ ⌊u⌋₊ := hfl_gt
        have h2 : ((n + 1 : ℕ) : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast h1
        have h3 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le h0.le
        push_cast at h2; linarith
      have hueq : u = (n + 1 : ℝ) := le_antisymm hu hge
      rw [hueq]
      have hfl_eq : ⌊(n + 1 : ℝ)⌋₊ = n + 1 := by
        have : ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) := by push_cast; rfl
        rw [← this, Nat.floor_natCast]
      rw [hfl_eq]
      exact dickmanRhoAux_of_le (Nat.le_succ n) le_rfl

lemma dickmanRho_of_Ioc_zero_one {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) : dickmanRho u = 1 := by
  rw [dickmanRho_eq_aux (n := 0) (by simpa using hu1), dickmanRhoAux_zero]
  exact ite_eq_left_iff.mpr (fun h => (h ⟨hu0, hu1⟩).elim)

lemma dickmanRho_nonneg (u : ℝ) : 0 ≤ dickmanRho u := by
  by_cases h0 : u ≤ 0
  · rw [dickmanRho_of_nonpos h0]
  · rw [dickmanRho_eq_aux (n := ⌊u⌋₊) (Nat.lt_floor_add_one u).le]
    exact (dickmanRhoAux_props ⌊u⌋₊).2.2.2.1 u

lemma dickmanRho_le_one (u : ℝ) : dickmanRho u ≤ 1 := by
  by_cases h0 : u ≤ 0
  · rw [dickmanRho_of_nonpos h0]; norm_num
  · rw [dickmanRho_eq_aux (n := ⌊u⌋₊) (Nat.lt_floor_add_one u).le]
    exact (dickmanRhoAux_props ⌊u⌋₊).2.2.1 u

lemma dickmanRho_pos {u : ℝ} (hu : 0 < u) : 0 < dickmanRho u := by
  rw [dickmanRho_eq_aux (n := ⌊u⌋₊) (Nat.lt_floor_add_one u).le]
  exact (dickmanRhoAux_props ⌊u⌋₊).2.1 u hu (Nat.lt_floor_add_one u).le

lemma dickmanRho_continuousOn_Ioi : ContinuousOn dickmanRho (Set.Ioi (0 : ℝ)) := by
  intro u hu
  let n : ℕ := ⌊u⌋₊ + 1
  have hlt : u < (n + 1 : ℝ) := by
    have h1 := Nat.lt_floor_add_one u
    dsimp [n]; push_cast; linarith
  have hcont_n := (dickmanRhoAux_props n).1
  have hca : ContinuousAt (dickmanRhoAux n) u := hcont_n.continuousAt (Ioc_mem_nhds hu hlt)
  have heq : dickmanRho =ᶠ[𝓝 u] dickmanRhoAux n := by
    filter_upwards [Iio_mem_nhds hlt] with x hx
    exact dickmanRho_eq_aux hx.le
  exact (hca.congr heq.symm).continuousWithinAt

lemma dickmanRho_measurable : Measurable dickmanRho := by
  refine measurable_of_isOpen (fun U hU => ?_)
  have hsplit : dickmanRho ⁻¹' U = (dickmanRho ⁻¹' U ∩ Set.Ioi (0 : ℝ)) ∪ (dickmanRho ⁻¹' U ∩ Set.Iic (0 : ℝ)) := by
    ext u
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iic]
    by_cases h : 0 < u <;> simp [h, not_lt.mp]
  rw [hsplit]
  refine MeasurableSet.union ?_ ?_
  · have hopen : IsOpen (dickmanRho ⁻¹' U ∩ Set.Ioi (0 : ℝ)) := by
      have h1 := dickmanRho_continuousOn_Ioi.isOpen_inter_preimage isOpen_Ioi hU
      simpa [Set.inter_comm] using h1
    exact hopen.measurableSet
  · by_cases h0 : (0 : ℝ) ∈ U
    · have heq : dickmanRho ⁻¹' U ∩ Set.Iic (0 : ℝ) = Set.Iic (0 : ℝ) := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, and_iff_right_iff_imp]
        intro hu; rwa [dickmanRho_of_nonpos hu]
      rw [heq]; exact measurableSet_Iic
    · have heq : dickmanRho ⁻¹' U ∩ Set.Iic (0 : ℝ) = ∅ := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_and]
        intro hu hle; rw [dickmanRho_of_nonpos hle] at hu; exact h0 hu
      rw [heq]; exact MeasurableSet.empty

lemma dickmanRho_mul_eq_integral {u : ℝ} (hu : 0 < u) :
    u * dickmanRho u = ∫ t in (u - 1)..u, dickmanRho t := by
  let n : ℕ := ⌊u⌋₊
  have hle : u ≤ (n + 1 : ℝ) := (Nat.lt_floor_add_one u).le
  rw [dickmanRho_eq_aux hle, (dickmanRhoAux_props n).2.2.2.2 u hu hle]
  refine intervalIntegral.integral_congr (fun t ht => ?_)
  rw [Set.uIcc_of_le (by linarith : u - 1 ≤ u)] at ht
  exact (dickmanRho_eq_aux (ht.2.trans hle)).symm

end PrimeGap186


namespace PrimeGap186

private lemma integrableOn_exp_neg_mul_dickmanRho {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ => Real.exp (-s * u) * dickmanRho u) (Set.Ioi (0 : ℝ)) := by
  have hexp : IntegrableOn (fun u : ℝ => Real.exp (-s * u)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  refine Integrable.mono' hexp ?_ ?_
  · exact ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
      dickmanRho_measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (dickmanRho_nonneg u))]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (dickmanRho_le_one u)

private lemma integrableOn_one_sub_exp_div (s : ℝ) :
    IntegrableOn (fun v : ℝ => (1 - Real.exp (-v)) / v) (Set.Ioc (0 : ℝ) s) := by
  have hbd : ∀ᵐ v ∂(volume.restrict (Set.Ioc (0 : ℝ) s)), ‖(1 - Real.exp (-v)) / v‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hv0 : 0 < v := hv.1
    have hnn : 0 ≤ 1 - Real.exp (-v) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hle : 1 - Real.exp (-v) ≤ v := by linarith [Real.add_one_le_exp (-v)]
    rw [Real.norm_of_nonneg (div_nonneg hnn hv0.le), div_le_one hv0]
    exact hle
  refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ hbd
  exact (((measurable_const.sub (Real.continuous_exp.measurable.comp measurable_neg)).div
    measurable_id).aestronglyMeasurable)

lemma dickmanRho_laplace {s : ℝ} (hs : 0 < s) :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-s * u) * dickmanRho u =
      Real.exp Real.eulerMascheroniConstant *
        Real.exp (-(∫ v in Set.Ioc (0 : ℝ) s, (1 - Real.exp (-v)) / v)) := by
  let F : ℝ → ℝ := fun r => ∫ u in Set.Ioi (0 : ℝ), Real.exp (-r * u) * dickmanRho u
  let E : ℝ → ℝ := fun r => ∫ v in Set.Ioc (0 : ℝ) r, (1 - Real.exp (-v)) / v
  -- Step 1: Derivative of F(r) for r > 0
  have hF_deriv : ∀ r : ℝ, 0 < r →
      HasDerivAt F (-(∫ u in Set.Ioi (0 : ℝ), Real.exp (-r * u) * (u * dickmanRho u))) r := by
    intro r hr
    let δ : ℝ := r / 2
    have hδ : 0 < δ := by positivity
    have hbound_int : IntegrableOn (fun u : ℝ => u * Real.exp (-δ * u)) (Set.Ioi (0 : ℝ)) := by
      have hexp : IntegrableOn (fun u : ℝ => Real.exp (-(δ / 2) * u)) (Set.Ioi (0 : ℝ)) :=
        integrableOn_exp_mul_Ioi (by linarith) 0
      refine Integrable.mono' (hexp.const_mul (2 / δ)) ?_ ?_
      · exact (measurable_id.mul (Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_id))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0 : 0 < u := hu
        rw [Real.norm_of_nonneg (mul_nonneg hu0.le (Real.exp_pos _).le)]
        have hlin : (δ / 2) * u ≤ Real.exp ((δ / 2) * u) := by
          linarith [Real.add_one_le_exp ((δ / 2) * u)]
        have h2d_pos : 0 < 2 / δ := by positivity
        have hmul : u * Real.exp (-δ * u) ≤ (2 / δ) * Real.exp (-(δ / 2) * u) := by
          have hexp_eq : Real.exp (-δ * u) = Real.exp (-(δ / 2) * u) * (Real.exp ((δ / 2) * u))⁻¹ := by
            rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
          rw [hexp_eq]
          have h1 : u * (Real.exp ((δ / 2) * u))⁻¹ ≤ 2 / δ := by
            rw [mul_inv_le_iff₀ (Real.exp_pos _)]
            have h2 : u = (2 / δ) * ((δ / 2) * u) := by field_simp [hδ.ne']
            nlinarith [hlin, h2, h2d_pos]
          nlinarith [Real.exp_pos (-(δ / 2) * u), h1]
        exact hmul
    have hderiv_res := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (F := fun (x : ℝ) (u : ℝ) => Real.exp (-x * u) * dickmanRho u)
      (F' := fun (x : ℝ) (u : ℝ) => -(Real.exp (-x * u) * (u * dickmanRho u)))
      (x₀ := r) (s := Metric.ball r δ) (bound := fun u : ℝ => u * Real.exp (-δ * u))
      (Metric.ball_mem_nhds r hδ)
      (Filter.Eventually.of_forall (fun x =>
        ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
          dickmanRho_measurable).aestronglyMeasurable))
      (integrableOn_exp_neg_mul_dickmanRho hr)
      (((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
        (measurable_id.mul dickmanRho_measurable)).neg.aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu x hx
        have hu0 : 0 < u := hu
        have hxr : δ ≤ x := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
          dsimp [δ] at hx ⊢; linarith
        rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg hu0.le (dickmanRho_nonneg u)))]
        have hexp_le : Real.exp (-x * u) ≤ Real.exp (-δ * u) :=
          Real.exp_le_exp.mpr (by nlinarith)
        calc
          Real.exp (-x * u) * (u * dickmanRho u) ≤ Real.exp (-δ * u) * (u * 1) := by
            refine mul_le_mul hexp_le ?_ (mul_nonneg hu0.le (dickmanRho_nonneg u)) (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left (dickmanRho_le_one u) hu0.le
          _ = u * Real.exp (-δ * u) := by ring)
      hbound_int
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ x _
        have h1 : HasDerivAt (fun y : ℝ => -y * u) (-u) x := by
          have := ((hasDerivAt_id x).neg).mul_const u
          simpa using this
        have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y * u)) (Real.exp (-x * u) * (-u)) x :=
          h1.exp
        have h3 := h2.mul_const (dickmanRho u)
        convert h3 using 1
        ring)
    have hval := hderiv_res.2
    rw [integral_neg] at hval
    exact hval
  -- Step 2: Fubini identity ∫_0^∞ e^{-ru} u ρ(u) du = ((1 - e^{-r})/r) * F(r)
  have hF_ode : ∀ r : ℝ, 0 < r →
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-r * u) * (u * dickmanRho u) =
        ((1 - Real.exp (-r)) / r) * F r := by
    intro r hr
    have hrewrite : ∀ u ∈ Set.Ioi (0 : ℝ),
        Real.exp (-r * u) * (u * dickmanRho u) =
          ∫ v in Set.Ioc (0 : ℝ) 1, Real.exp (-r * u) * dickmanRho (u - v) := by
      intro u hu
      rw [dickmanRho_mul_eq_integral hu]
      have hcv : ∫ t in (u - 1)..u, dickmanRho t = ∫ v in (0 : ℝ)..1, dickmanRho (u - v) := by
        have h := intervalIntegral.integral_comp_sub_left dickmanRho u (a := (0 : ℝ)) (b := 1)
        rw [sub_zero] at h
        exact h.symm
      rw [hcv, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), ← integral_const_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hrewrite]
    have hfub_int : Integrable (Function.uncurry fun u v : ℝ => Real.exp (-r * u) * dickmanRho (u - v))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
      have hmeas : AEStronglyMeasurable (Function.uncurry fun u v : ℝ => Real.exp (-r * u) * dickmanRho (u - v))
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
        have hm1 : Measurable (fun p : ℝ × ℝ => Real.exp (-r * p.1)) :=
          Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)
        have hm2 : Measurable (fun p : ℝ × ℝ => dickmanRho (p.1 - p.2)) :=
          dickmanRho_measurable.comp (measurable_fst.sub measurable_snd)
        exact (hm1.mul hm2).aestronglyMeasurable
      have hdom : Integrable (fun p : ℝ × ℝ => Real.exp (-r * p.1) * (1 : ℝ))
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
        (integrableOn_exp_mul_Ioi (by linarith) 0).mul_prod (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      refine Integrable.mono' hdom hmeas ?_
      refine Filter.Eventually.of_forall (fun p => ?_)
      rw [Function.uncurry, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (dickmanRho_nonneg _)), mul_one]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (dickmanRho_le_one _)
    rw [integral_integral_swap hfub_int]
    have hinner : ∀ v ∈ Set.Ioc (0 : ℝ) 1,
        (∫ u in Set.Ioi (0 : ℝ), Real.exp (-r * u) * dickmanRho (u - v)) =
          Real.exp (-r * v) * F r := by
      intro v hv
      have hshift : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-r * u) * dickmanRho (u - v) =
          ∫ u in Set.Ioi v, Real.exp (-r * u) * dickmanRho (u - v) := by
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
          (fun u hu => hv.1.trans hu) ?_
        refine Filter.Eventually.of_forall (fun u hu => ?_)
        have huv : u - v ≤ 0 := by
          have : ¬ v < u := hu.2
          linarith
        rw [dickmanRho_of_nonpos huv, mul_zero]
      rw [hshift]
      have hsimp : (∫ u in Set.Ioi v, Real.exp (-r * u) * dickmanRho (u - v)) =
          ∫ w in Set.Ioi (0 : ℝ), Real.exp (-r * (w + v)) * dickmanRho w := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
        have htrans := integral_add_right_eq_self (μ := volume)
          (fun u : ℝ => (Set.Ioi v).indicator (fun x => Real.exp (-r * x) * dickmanRho (x - v)) u) v
        rw [← htrans]
        refine integral_congr_ae (Filter.Eventually.of_forall (fun w => ?_))
        dsimp only
        by_cases hw : 0 < w
        · have hwv : v < w + v := by linarith
          rw [Set.indicator_of_mem hwv, Set.indicator_of_mem hw, add_sub_cancel_right]
        · have hwv : ¬ v < w + v := by linarith
          rw [Set.indicator_of_notMem hwv, Set.indicator_of_notMem hw]
      rw [hsimp]
      have hfac : (fun w : ℝ => Real.exp (-r * (w + v)) * dickmanRho w) =
          fun w : ℝ => Real.exp (-r * v) * (Real.exp (-r * w) * dickmanRho w) := by
        ext w; rw [mul_add, Real.exp_add]; ring
      rw [hfac, integral_const_mul]
    rw [setIntegral_congr_fun measurableSet_Ioc hinner, integral_mul_const]
    congr 1
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hprim : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => -(Real.exp (-r * t) / r)) (Real.exp (-r * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => -r * t) (-r) x := by
        simpa using (hasDerivAt_id x).const_mul (-r)
      have h2 := (h1.exp.div_const r).neg
      convert h2 using 1
      field_simp [hr.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
    rw [mul_one, mul_zero, Real.exp_zero]
    field_simp [hr.ne']
    ring
  -- Step 3: Derivative of E(r) is (1 - e^{-r}) / r, so F(r) * exp(E(r)) is constant on (0, ∞)
  have hE_deriv : ∀ r : ℝ, 0 < r → HasDerivAt E ((1 - Real.exp (-r)) / r) r := by
    intro r hr
    have hE_eq : ∀ x ∈ Set.Ioi (0 : ℝ), E x = ∫ v in (0 : ℝ)..x, (1 - Real.exp (-v)) / v := by
      intro x hx
      dsimp [E]
      exact (intervalIntegral.integral_of_le hx.le).symm
    have hcont_ioi : ContinuousOn (fun v : ℝ => (1 - Real.exp (-v)) / v) (Set.Ioi (0 : ℝ)) := by
      intro v hv
      exact ((continuousAt_const.sub (Real.continuous_exp.continuousAt.comp continuousAt_neg)).div
        continuousAt_id hv.ne').continuousWithinAt
    have hint_0r : IntervalIntegrable (fun v : ℝ => (1 - Real.exp (-v)) / v) volume 0 r := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
      exact integrableOn_one_sub_exp_div r
    have hbase := intervalIntegral.integral_hasDerivAt_right hint_0r
      (hcont_ioi.stronglyMeasurableAtFilter isOpen_Ioi r hr)
      (hcont_ioi.continuousAt (Ioi_mem_nhds hr))
    refine hbase.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact hE_eq x hx
  let G : ℝ → ℝ := fun r => F r * Real.exp (E r)
  have hG_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt G 0 r := by
    intro r hr
    have hd1 := hF_deriv r hr
    rw [hF_ode r hr] at hd1
    have hd2 := (hE_deriv r hr).exp
    have hprod := hd1.mul hd2
    convert hprod using 1
    ring
  have hG_const : ∀ r : ℝ, 0 < r → G r = G s := by
    intro r hr
    by_cases hrs : r = s
    · rw [hrs]
    · rcases lt_or_gt_of_ne hrs with hlt | hgt
      · by_contra hne
        have hcont_Icc : ContinuousOn G (Set.Icc r s) :=
          fun x hx => (hG_deriv x (hr.trans_le hx.1)).continuousAt.continuousWithinAt
        have hmvt := exists_hasDerivAt_eq_slope G (fun _ => 0) hlt hcont_Icc
          (fun x hx => hG_deriv x (hr.trans hx.1))
        rcases hmvt with ⟨c, _, hc⟩
        have h0 : G s - G r = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right (sub_pos.mpr hlt).ne'
        exact hne (sub_eq_zero.mp h0).symm
      · by_contra hne
        have hcont_Icc : ContinuousOn G (Set.Icc s r) :=
          fun x hx => (hG_deriv x (hs.trans_le hx.1)).continuousAt.continuousWithinAt
        have hmvt := exists_hasDerivAt_eq_slope G (fun _ => 0) hgt hcont_Icc
          (fun x hx => hG_deriv x (hs.trans hx.1))
        rcases hmvt with ⟨c, _, hc⟩
        have h0 : G r - G s = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right (sub_pos.mpr hgt).ne'
        exact hne (sub_eq_zero.mp h0)
  -- Step 4: Limit as r → +∞ gives G(s) = exp(γ)
  have hrF_tendsto : Filter.Tendsto (fun r : ℝ => r * F r) Filter.atTop (𝓝 (1 : ℝ)) := by
    have hdecomp : ∀ r : ℝ, 0 < r →
        r * F r = (1 - Real.exp (-r)) + r * ∫ u in Set.Ioi (1 : ℝ), Real.exp (-r * u) * dickmanRho u := by
      intro r hr
      have hsplit : F r = (∫ u in Set.Ioc (0 : ℝ) 1, Real.exp (-r * u) * dickmanRho u) +
          (∫ u in Set.Ioi (1 : ℝ), Real.exp (-r * u) * dickmanRho u) := by
        dsimp [F]
        have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
          ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
          constructor
          · intro hu; by_cases h1 : u ≤ 1; exact Or.inl ⟨hu, h1⟩; exact Or.inr (lt_of_not_ge h1)
          · rintro (⟨h1, _⟩ | h1); exact h1; linarith
        have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
          Set.disjoint_left.mpr (fun u h1 h2 => by linarith [h1.2, h2.out])
        rw [hunion, setIntegral_union hdisj measurableSet_Ioi
          ((integrableOn_exp_neg_mul_dickmanRho hr).mono_set (fun u hu => hu.1))
          ((integrableOn_exp_neg_mul_dickmanRho hr).mono_set (fun u hu => show (0 : ℝ) < u by linarith [hu.out]))]
      have h01 : ∫ u in Set.Ioc (0 : ℝ) 1, Real.exp (-r * u) * dickmanRho u = (1 - Real.exp (-r)) / r := by
        have hcongr : ∫ u in Set.Ioc (0 : ℝ) 1, Real.exp (-r * u) * dickmanRho u =
            ∫ u in Set.Ioc (0 : ℝ) 1, Real.exp (-r * u) := by
          refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
          rw [dickmanRho_of_Ioc_zero_one hu.1 hu.2, mul_one]
        rw [hcongr, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        have hprim : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun t : ℝ => -(Real.exp (-r * t) / r)) (Real.exp (-r * x)) x := by
          intro x _
          have h1 : HasDerivAt (fun t : ℝ => -r * t) (-r) x := by
            simpa using (hasDerivAt_id x).const_mul (-r)
          have h2 := (h1.exp.div_const r).neg
          convert h2 using 1
          field_simp [hr.ne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
        rw [mul_one, mul_zero, Real.exp_zero]
        field_simp [hr.ne']
        ring
      rw [hsplit, h01, mul_add]
      congr 1
      field_simp [hr.ne']
    have htail_tendsto : Filter.Tendsto (fun r : ℝ => r * ∫ u in Set.Ioi (1 : ℝ), Real.exp (-r * u) * dickmanRho u)
        Filter.atTop (𝓝 (0 : ℝ)) := by
      refine squeeze_zero' ?_ ?_ (Real.tendsto_exp_neg_atTop_nhds_zero)
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
        refine mul_nonneg hr.le (setIntegral_nonneg measurableSet_Ioi (fun u _ =>
          mul_nonneg (Real.exp_pos _).le (dickmanRho_nonneg u)))
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
        have hle : ∫ u in Set.Ioi (1 : ℝ), Real.exp (-r * u) * dickmanRho u ≤
            ∫ u in Set.Ioi (1 : ℝ), Real.exp (-r * u) := by
          refine setIntegral_mono_on ((integrableOn_exp_neg_mul_dickmanRho hr).mono_set
            (fun u hu => show (0 : ℝ) < u by linarith [hu.out]))
            (integrableOn_exp_mul_Ioi (by linarith) 1) measurableSet_Ioi (fun u _ =>
              mul_le_of_le_one_right (Real.exp_pos _).le (dickmanRho_le_one u))
        have hexp_eval : ∫ u in Set.Ioi (1 : ℝ), Real.exp (-r * u) = Real.exp (-r) / r := by
          rw [integral_exp_mul_Ioi (by linarith : -r < 0) 1]
          rw [mul_one]
          field_simp [hr.ne']
        rw [hexp_eval] at hle
        calc
          r * ∫ u in Set.Ioi (1 : ℝ), Real.exp (-r * u) * dickmanRho u ≤ r * (Real.exp (-r) / r) :=
            mul_le_mul_of_nonneg_left hle hr.le
          _ = Real.exp (-r) := by field_simp [hr.ne']
    have h1sub : Filter.Tendsto (fun r : ℝ => (1 - Real.exp (-r)) +
        r * ∫ u in Set.Ioi (1 : ℝ), Real.exp (-r * u) * dickmanRho u) Filter.atTop (𝓝 (1 : ℝ)) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero).add htail_tendsto
      simpa using h
    refine h1sub.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
    exact (hdecomp r hr).symm
  have hE_sub_log : Filter.Tendsto (fun r : ℝ => E r - Real.log r) Filter.atTop (𝓝 Real.eulerMascheroniConstant) := by
    have hdecomp : ∀ r : ℝ, 1 ≤ r →
        E r - Real.log r = (∫ v in Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-v)) / v) -
          (∫ v in Set.Ioi (1 : ℝ), (Set.Ioc (1 : ℝ) r).indicator (fun v => Real.exp (-v) / v) v) := by
      intro r hr
      have hr0 : 0 < r := by linarith
      have hsplit : E r = (∫ v in Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-v)) / v) +
          (∫ v in Set.Ioc (1 : ℝ) r, (1 - Real.exp (-v)) / v) := by
        dsimp [E]
        have hunion : Set.Ioc (0 : ℝ) r = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioc (1 : ℝ) r :=
          (Set.Ioc_union_Ioc_eq_Ioc (by norm_num) hr).symm
        have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioc (1 : ℝ) r) :=
          Set.disjoint_left.mpr (fun v h1 h2 => by linarith [h1.2, h2.1])
        rw [hunion, setIntegral_union hdisj measurableSet_Ioc
          (integrableOn_one_sub_exp_div 1)
          ((integrableOn_one_sub_exp_div r).mono_set (fun v hv => ⟨by linarith [hv.1], hv.2⟩))]
      have hlog : Real.log r = ∫ v in Set.Ioc (1 : ℝ) r, (1 : ℝ) / v := by
        rw [← intervalIntegral.integral_of_le hr, integral_one_div_of_pos (by norm_num) hr0, div_one]
      have h1v_int : IntegrableOn (fun v : ℝ => (1 : ℝ) / v) (Set.Ioc (1 : ℝ) r) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hr]
        refine ContinuousOn.intervalIntegrable (fun v hv => ?_)
        rw [Set.uIcc_of_le hr] at hv
        have hv0 : v ≠ 0 := by linarith [hv.1]
        exact (continuousAt_const.div continuousAt_id hv0).continuousWithinAt
      have hdiff : (∫ v in Set.Ioc (1 : ℝ) r, (1 - Real.exp (-v)) / v) - Real.log r =
          -(∫ v in Set.Ioc (1 : ℝ) r, Real.exp (-v) / v) := by
        have hsub_1r : Set.Ioc (1 : ℝ) r ⊆ Set.Ioc (0 : ℝ) r := fun v hv => ⟨by linarith [hv.1], hv.2⟩
        rw [hlog, ← integral_sub ((integrableOn_one_sub_exp_div r).mono_set hsub_1r) h1v_int]
        have heq : (fun v : ℝ => (1 - Real.exp (-v)) / v - 1 / v) = fun v => -(Real.exp (-v) / v) := by
          ext v; ring
        rw [heq, integral_neg]
      have hind : ∫ v in Set.Ioc (1 : ℝ) r, Real.exp (-v) / v =
          ∫ v in Set.Ioi (1 : ℝ), (Set.Ioc (1 : ℝ) r).indicator (fun v => Real.exp (-v) / v) v := by
        symm
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
        have hinter : Set.Ioc (1 : ℝ) r ∩ Set.Ioi (1 : ℝ) = Set.Ioc (1 : ℝ) r := by
          ext v; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi, and_iff_left_iff_imp]; exact fun h => h.1
        rw [hinter]
      linarith [hsplit, hdiff, hind]
    have h2_int : IntegrableOn (fun v : ℝ => Real.exp (-v) / v) (Set.Ioi (1 : ℝ)) := by
      refine Integrable.mono' (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1)
        (((Real.continuous_exp.measurable.comp measurable_neg).div measurable_id).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv1 : 1 < v := hv
      rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (by linarith)), neg_one_mul]
      exact div_le_self (Real.exp_pos _).le hv1.le
    have ht_ind : Filter.Tendsto (fun r : ℝ =>
        ∫ v in Set.Ioi (1 : ℝ), (Set.Ioc (1 : ℝ) r).indicator (fun v => Real.exp (-v) / v) v)
        Filter.atTop (𝓝 (∫ v in Set.Ioi (1 : ℝ), Real.exp (-v) / v)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun v => Real.exp (-v) / v) ?_ ?_ h2_int ?_
      · exact Filter.Eventually.of_forall (fun r => h2_int.aestronglyMeasurable.indicator measurableSet_Ioc)
      · exact Filter.Eventually.of_forall (fun r => by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
          have hv0 : 0 < v := by linarith [hv.out]
          by_cases hm : v ∈ Set.Ioc (1 : ℝ) r
          · rw [Set.indicator_of_mem hm, Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hv0.le)]
          · rw [Set.indicator_of_notMem hm, norm_zero]
            exact div_nonneg (Real.exp_pos _).le hv0.le)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop v] with r hr
        rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hv, hr⟩)]
    rw [eulerMascheroniConstant_eq_integral]
    refine (tendsto_const_nhds.sub ht_ind).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
    exact (hdecomp r hr).symm
  have hG_tendsto : Filter.Tendsto G Filter.atTop (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
    have hprod := hrF_tendsto.mul (Real.continuous_exp.continuousAt.tendsto.comp hE_sub_log)
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
    dsimp [G, Function.comp_apply]
    rw [Real.exp_sub, Real.exp_log hr]
    field_simp [hr.ne']
  have hG_const_tendsto : Filter.Tendsto G Filter.atTop (𝓝 (G s)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
    exact (hG_const r hr).symm
  have hGs_eq : G s = Real.exp Real.eulerMascheroniConstant :=
    tendsto_nhds_unique hG_const_tendsto hG_tendsto
  have hFs : F s = Real.exp Real.eulerMascheroniConstant * Real.exp (-(E s)) := by
    dsimp [G] at hGs_eq
    rw [Real.exp_neg, ← hGs_eq, mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  exact hFs

lemma dickmanRho_lintegral_eq :
    ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-Real.eulerMascheroniConstant) * dickmanRho u) = 1 := by
  let f : ℕ → ℝ → ℝ≥0∞ := fun n u =>
    ENNReal.ofReal (Real.exp (-((1 : ℝ) / ((n : ℝ) + 1)) * u) *
      (Real.exp (-Real.eulerMascheroniConstant) * dickmanRho u))
  have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n =>
    ENNReal.measurable_ofReal.comp ((Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id)).mul (measurable_const.mul dickmanRho_measurable))
  have hf_mono : ∀ u ∈ Set.Ioi (0 : ℝ), Monotone (fun n : ℕ => f n u) := by
    intro u hu n₁ n₂ hn
    dsimp [f]
    apply ENNReal.ofReal_le_ofReal
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.exp_pos _).le (dickmanRho_nonneg u))
    apply Real.exp_le_exp.mpr
    have h1 : (1 : ℝ) / ((n₂ : ℝ) + 1) ≤ (1 : ℝ) / ((n₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    nlinarith [hu.out]
  have hf_tendsto : ∀ u ∈ Set.Ioi (0 : ℝ),
      Filter.Tendsto (fun n : ℕ => f n u) Filter.atTop
        (𝓝 (ENNReal.ofReal (Real.exp (-Real.eulerMascheroniConstant) * dickmanRho u))) := by
    intro u _
    have hinv : Filter.Tendsto (fun n : ℕ => -((1 : ℝ) / ((n : ℝ) + 1)) * u) Filter.atTop (𝓝 (0 : ℝ)) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (h1.neg.mul_const u)
    have h2 : Filter.Tendsto (fun n : ℕ => Real.exp (-((1 : ℝ) / ((n : ℝ) + 1)) * u) *
        (Real.exp (-Real.eulerMascheroniConstant) * dickmanRho u))
        Filter.atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant) * dickmanRho u)) := by
      have h := (Real.continuous_exp.continuousAt.tendsto.comp hinv).mul_const
        (Real.exp (-Real.eulerMascheroniConstant) * dickmanRho u)
      simpa [Function.comp_apply] using h
    have h3 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2
    exact h3
  have hlint_eval : ∀ n : ℕ, ∫⁻ u in Set.Ioi (0 : ℝ), f n u =
      ENNReal.ofReal (Real.exp (-(∫ v in Set.Ioc (0 : ℝ) ((1 : ℝ) / ((n : ℝ) + 1)), (1 - Real.exp (-v)) / v))) := by
    intro n
    let r : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
    have hr : 0 < r := by positivity
    have hint : IntegrableOn (fun u : ℝ => Real.exp (-r * u) *
        (Real.exp (-Real.eulerMascheroniConstant) * dickmanRho u)) (Set.Ioi (0 : ℝ)) := by
      have h := (integrableOn_exp_neg_mul_dickmanRho hr).const_mul (Real.exp (-Real.eulerMascheroniConstant))
      refine h.congr (Filter.Eventually.of_forall (fun u => ?_))
      ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall (fun u =>
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (dickmanRho_nonneg u))))]
    congr 1
    have hpull : (∫ u in Set.Ioi (0 : ℝ), Real.exp (-r * u) *
        (Real.exp (-Real.eulerMascheroniConstant) * dickmanRho u)) =
        Real.exp (-Real.eulerMascheroniConstant) *
          ∫ u in Set.Ioi (0 : ℝ), Real.exp (-r * u) * dickmanRho u := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => by ring)
    rw [hpull, dickmanRho_laplace hr, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hrhs_tendsto : Filter.Tendsto (fun n : ℕ =>
      ENNReal.ofReal (Real.exp (-(∫ v in Set.Ioc (0 : ℝ) ((1 : ℝ) / ((n : ℝ) + 1)), (1 - Real.exp (-v)) / v))))
      Filter.atTop (𝓝 (1 : ℝ≥0∞)) := by
    have hint0 : Filter.Tendsto (fun n : ℕ =>
        ∫ v in Set.Ioc (0 : ℝ) ((1 : ℝ) / ((n : ℝ) + 1)), (1 - Real.exp (-v)) / v)
        Filter.atTop (𝓝 (0 : ℝ)) := by
      refine squeeze_zero ?_ ?_ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      · intro n
        refine setIntegral_nonneg measurableSet_Ioc (fun v hv => ?_)
        exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hv.1]))) hv.1.le
      · intro n
        have hle := setIntegral_mono_on (integrableOn_one_sub_exp_div ((1 : ℝ) / ((n : ℝ) + 1)))
          (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
          (fun v hv => (div_le_one hv.1).mpr (by linarith [Real.add_one_le_exp (-v)]))
        rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le (by positivity), sub_zero] at hle
        exact hle
    have h1 : Filter.Tendsto (fun n : ℕ =>
        ENNReal.ofReal (Real.exp (-(∫ v in Set.Ioc (0 : ℝ) ((1 : ℝ) / ((n : ℝ) + 1)), (1 - Real.exp (-v)) / v))))
        Filter.atTop (𝓝 (ENNReal.ofReal (Real.exp (-0)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (Real.continuous_exp.continuousAt.tendsto.comp hint0.neg)
    simpa using h1
  have hsupr_eq : (fun u => ⨆ n : ℕ, f n u) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (fun u => ENNReal.ofReal (Real.exp (-Real.eulerMascheroniConstant) * dickmanRho u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact tendsto_nhds_unique (tendsto_atTop_iSup (hf_mono u hu)) (hf_tendsto u hu)
  have hmono_ae : ∀ n : ℕ, ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))), f n u ≤ f (n + 1) u := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact hf_mono u hu (Nat.le_succ n)
  have hmct := lintegral_iSup_ae hf_meas hmono_ae
  rw [← lintegral_congr_ae hsupr_eq, hmct]
  have hsup_tendsto : Filter.Tendsto (fun n : ℕ => ∫⁻ u in Set.Ioi (0 : ℝ), f n u)
      Filter.atTop (𝓝 (⨆ n : ℕ, ∫⁻ u in Set.Ioi (0 : ℝ), f n u)) :=
    tendsto_atTop_iSup (fun n₁ n₂ hn => lintegral_mono_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hf_mono u hu hn))
  simp_rw [hlint_eval] at hsup_tendsto ⊢
  exact tendsto_nhds_unique hsup_tendsto hrhs_tendsto

/-- Uniqueness of finite measures on `[0, ∞)` determined by their integer Laplace moments `∫ e^{-k x}`. -/
lemma measure_eq_of_laplace_nat_eq {P Q : Measure ℝ} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hP : P (Set.Iio 0) = 0) (hQ : Q (Set.Iio 0) = 0)
    (hlap : ∀ k : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (-(k : ℝ) * x)) ∂P =
      ∫⁻ x, ENNReal.ofReal (Real.exp (-(k : ℝ) * x)) ∂Q) : P = Q := by
  let P' : Measure ℝ≥0 := Measure.map Real.toNNReal P
  let Q' : Measure ℝ≥0 := Measure.map Real.toNNReal Q
  have hP'_fin : IsFiniteMeasure P' := Measure.isFiniteMeasure_map P Real.toNNReal
  have hQ'_fin : IsFiniteMeasure Q' := Measure.isFiniteMeasure_map Q Real.toNNReal
  let g : BoundedContinuousFunction ℝ≥0 ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x : ℝ≥0 => Real.exp (-(x : ℝ)),
        Real.continuous_exp.comp continuous_subtype_val.neg⟩
      1
      (fun x y => by
        change |Real.exp (-(x : ℝ)) - Real.exp (-(y : ℝ))| ≤ 1
        rw [abs_le]
        have hx0 : 0 < Real.exp (-(x : ℝ)) := Real.exp_pos _
        have hx1 : Real.exp (-(x : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [x.coe_nonneg])
        have hy0 : 0 < Real.exp (-(y : ℝ)) := Real.exp_pos _
        have hy1 : Real.exp (-(y : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [y.coe_nonneg])
        constructor <;> linarith)
  let A_alg : Subalgebra ℝ (BoundedContinuousFunction ℝ≥0 ℝ) := Algebra.adjoin ℝ {g}
  let A : StarSubalgebra ℝ (BoundedContinuousFunction ℝ≥0 ℝ) :=
    { A_alg with
      star_mem' := fun {x} hx => by
        have hstar : star x = x := by ext t; simp
        rwa [hstar] }
  have hA_sep : (A.map (BoundedContinuousFunction.toContinuousMapStarₐ ℝ)).SeparatesPoints := by
    intro x y hxy
    have hg_mem : (BoundedContinuousFunction.toContinuousMapStarₐ ℝ) g ∈
        (A.map (BoundedContinuousFunction.toContinuousMapStarₐ ℝ)) :=
      ⟨g, Algebra.subset_adjoin (Set.mem_singleton g), rfl⟩
    refine ⟨_, ⟨(BoundedContinuousFunction.toContinuousMapStarₐ ℝ) g, hg_mem, rfl⟩, ?_⟩
    intro heq
    have hval : Real.exp (-(x : ℝ)) = Real.exp (-(y : ℝ)) := heq
    have hcoe : (x : ℝ) = (y : ℝ) := by linarith [Real.exp_injective hval]
    exact hxy (NNReal.coe_injective hcoe)
  have hpow_eq : ∀ k : ℕ, ∫ x : ℝ≥0, ((g ^ k : BoundedContinuousFunction ℝ≥0 ℝ) : ℝ≥0 → ℝ) x ∂P' =
      ∫ x : ℝ≥0, ((g ^ k : BoundedContinuousFunction ℝ≥0 ℝ) : ℝ≥0 → ℝ) x ∂Q' := by
    intro k
    have hfn : ∀ x : ℝ≥0, ((g ^ k : BoundedContinuousFunction ℝ≥0 ℝ) : ℝ≥0 → ℝ) x =
        Real.exp (-(k : ℝ) * (x : ℝ)) := by
      intro x
      change (Real.exp (-(x : ℝ))) ^ k = Real.exp (-(k : ℝ) * (x : ℝ))
      rw [← Real.exp_nat_mul]
      congr 1; ring
    simp_rw [hfn]
    have hm_int : ∀ (M : Measure ℝ) [IsFiniteMeasure M], M (Set.Iio 0) = 0 →
        ∫ x : ℝ≥0, Real.exp (-(k : ℝ) * (x : ℝ)) ∂(Measure.map Real.toNNReal M) =
          (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(k : ℝ) * x)) ∂M).toReal := by
      intro M _ hM0
      have hmeas : Measurable (fun x : ℝ≥0 => Real.exp (-(k : ℝ) * (x : ℝ))) :=
        Real.continuous_exp.measurable.comp (measurable_const.mul measurable_coe_nnreal_real)
      have hmeas_enn : Measurable (fun x : ℝ≥0 => ENNReal.ofReal (Real.exp (-(k : ℝ) * (x : ℝ)))) :=
        ENNReal.measurable_ofReal.comp hmeas
      have _ : IsFiniteMeasure (Measure.map Real.toNNReal M) := Measure.isFiniteMeasure_map M Real.toNNReal
      have hint_nn : Integrable (fun x : ℝ≥0 => Real.exp (-(k : ℝ) * (x : ℝ))) (Measure.map Real.toNNReal M) := by
        refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable ?_
        refine Filter.Eventually.of_forall (fun x => ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith [x.coe_nonneg])
      have hl := ofReal_integral_eq_lintegral_ofReal hint_nn
        (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))
      have hnn_int : 0 ≤ ∫ x : ℝ≥0, Real.exp (-(k : ℝ) * (x : ℝ)) ∂(Measure.map Real.toNNReal M) :=
        integral_nonneg (fun _ => (Real.exp_pos _).le)
      rw [← ENNReal.toReal_ofReal hnn_int, hl, lintegral_map hmeas_enn continuous_real_toNNReal.measurable]
      congr 1
      refine lintegral_congr_ae ?_
      have hae : ∀ᵐ x ∂M, 0 ≤ x := by
        have hset : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by ext x; simp [not_le]
        exact measure_mono_null (fun x hx => by simpa [hset] using hx) hM0
      filter_upwards [hae] with x hx
      rw [Real.coe_toNNReal x hx]
    rw [hm_int P hP, hm_int Q hQ, hlap k]
  have hint_eq_subalg : ∀ h ∈ A, ∫ x : ℝ≥0, (h : ℝ≥0 → ℝ) x ∂P' = ∫ x : ℝ≥0, (h : ℝ≥0 → ℝ) x ∂Q' := by
    have hclosed : ∀ (h₁ h₂ : BoundedContinuousFunction ℝ≥0 ℝ),
        (∫ x, h₁ x ∂P' = ∫ x, h₁ x ∂Q') → (∫ x, h₂ x ∂P' = ∫ x, h₂ x ∂Q') →
        ∫ x, (h₁ + h₂) x ∂P' = ∫ x, (h₁ + h₂) x ∂Q' := by
      intro h₁ h₂ e₁ e₂
      change ∫ x, (h₁ x + h₂ x) ∂P' = ∫ x, (h₁ x + h₂ x) ∂Q'
      rw [integral_add (h₁.integrable (μ := P')) (h₂.integrable (μ := P')),
        integral_add (h₁.integrable (μ := Q')) (h₂.integrable (μ := Q')), e₁, e₂]
    intro h hh
    have hmem : h ∈ Algebra.adjoin ℝ ({g} : Set (BoundedContinuousFunction ℝ≥0 ℝ)) := hh
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    rcases hmem with ⟨p, rfl⟩
    clear hh
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
        rw [map_add]
        exact hclosed _ _ ih₁ ih₂
    | monomial k a =>
        change ∫ x : ℝ≥0, (Polynomial.aeval g (Polynomial.monomial k a)) x ∂P' =
          ∫ x : ℝ≥0, (Polynomial.aeval g (Polynomial.monomial k a)) x ∂Q'
        rw [Polynomial.aeval_monomial]
        have hsmul : ∀ x : ℝ≥0, (algebraMap ℝ (BoundedContinuousFunction ℝ≥0 ℝ) a * g ^ k) x =
            a * ((g ^ k : BoundedContinuousFunction ℝ≥0 ℝ) : ℝ≥0 → ℝ) x := fun _ => rfl
        simp_rw [hsmul]
        rw [integral_const_mul, integral_const_mul, hpow_eq k]
  have hPQ' : P' = Q' :=
    MeasureTheory.ext_of_forall_mem_subalgebra_integral_eq_of_polish (𝕜 := ℝ) hA_sep hint_eq_subalg
  have hback : ∀ (M : Measure ℝ), M (Set.Iio 0) = 0 →
      Measure.map (fun x : ℝ≥0 => (x : ℝ)) (Measure.map Real.toNNReal M) = M := by
    intro M hM0
    rw [Measure.map_map measurable_coe_nnreal_real continuous_real_toNNReal.measurable]
    have hae : (fun x : ℝ => (x.toNNReal : ℝ)) =ᵐ[M] id := by
      have h0 : ∀ᵐ x ∂M, 0 ≤ x := by
        have hset : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by ext x; simp [not_le]
        exact measure_mono_null (fun x hx => by simpa [hset] using hx) hM0
      filter_upwards [h0] with x hx
      exact Real.coe_toNNReal x hx
    change Measure.map (fun x : ℝ => (x.toNNReal : ℝ)) M = M
    rw [Measure.map_congr hae, Measure.map_id]
  rw [← hback P hP, ← hback Q hQ]
  exact congrArg (Measure.map (fun x : ℝ≥0 => (x : ℝ))) hPQ'

theorem map_mass_fragmentLaw {c : ℝ} (hc : 0 < c) :
    Measure.map (fun X : FiniteMeasure ℝ => (X.mass : ℝ)) (fragmentLaw c) =
      volume.withDensity (fun t : ℝ =>
        ENNReal.ofReal (Real.exp (-Real.eulerMascheroniConstant) / c * dickmanRho (t / c))) := by
  let P : Measure ℝ := Measure.map (fun X : FiniteMeasure ℝ => (X.mass : ℝ)) (fragmentLaw c)
  let ρc : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal (Real.exp (-Real.eulerMascheroniConstant) / c * dickmanRho (t / c))
  let Q : Measure ℝ := volume.withDensity ρc
  have hρc_meas : Measurable ρc :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (dickmanRho_measurable.comp (measurable_id.div_const c)))
  have hmul_c_meas : Measurable (fun u : ℝ => c * u) := measurable_const.mul measurable_id
  have hmap_c : Measure.map (fun u : ℝ => c * u) (volume.restrict (Set.Ioi (0 : ℝ))) =
      ENNReal.ofReal c⁻¹ • volume.restrict (Set.Ioi (0 : ℝ)) := by
    have h1 := Real.map_volume_mul_left hc.ne'
    ext s hs
    rw [Measure.map_apply hmul_c_meas hs, smul_apply, smul_eq_mul,
      Measure.restrict_apply (hmul_c_meas hs), Measure.restrict_apply hs]
    have hpre : (fun u : ℝ => c * u) ⁻¹' s ∩ Set.Ioi (0 : ℝ) = (fun u : ℝ => c * u) ⁻¹' (s ∩ Set.Ioi (0 : ℝ)) := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, mul_pos hc h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (mul_pos_iff_of_pos_left hc).mp h2⟩⟩
    rw [hpre, ← Measure.map_apply hmul_c_meas (hs.inter measurableSet_Ioi), h1]
    simp [abs_of_pos hc, ENNReal.ofReal_inv_of_pos hc]
  have _ : IsFiniteMeasure P := Measure.isFiniteMeasure_map (fragmentLaw c) _
  have hQ_univ : Q Set.univ = 1 := by
    dsimp [Q]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hsupp : ∫⁻ t : ℝ, ρc t = ∫⁻ t in Set.Ioi (0 : ℝ), ρc t := by
      symm
      refine setLIntegral_eq_of_support_subset (fun t ht => ?_)
      by_contra hnot
      have ht0 : t ≤ 0 := not_lt.mp hnot
      have hdiv : t / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht0 hc.le
      apply ht
      simp [ρc, dickmanRho_of_nonpos hdiv]
    rw [hsupp]
    have hcv : ∫⁻ t in Set.Ioi (0 : ℝ), ρc t =
        ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-Real.eulerMascheroniConstant) * dickmanRho u) := by
      have hl := lintegral_map hρc_meas hmul_c_meas (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      rw [hmap_c, lintegral_smul_measure, smul_eq_mul] at hl
      have hscale : ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * ∫⁻ t in Set.Ioi (0 : ℝ), ρc t) =
          ∫⁻ t in Set.Ioi (0 : ℝ), ρc t := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]
      have h1 : Measurable (fun u : ℝ => ρc (c * u)) := hρc_meas.comp hmul_c_meas
      rw [← hscale, hl, ← lintegral_const_mul _ h1]
      refine lintegral_congr (fun u => ?_)
      dsimp [ρc]
      rw [← ENNReal.ofReal_mul hc.le]
      congr 1
      have hcu : c * u / c = u := mul_div_cancel_left₀ u hc.ne'
      rw [hcu]
      field_simp [hc.ne']
    rw [hcv, dickmanRho_lintegral_eq]
  have _ : IsFiniteMeasure Q := ⟨by rw [hQ_univ]; exact ENNReal.one_lt_top⟩
  have hP_neg : P (Set.Iio 0) = 0 := by
    dsimp [P]
    rw [Measure.map_apply measurable_finiteMeasure_mass_real measurableSet_Iio]
    have hempty : (fun X : FiniteMeasure ℝ => (X.mass : ℝ)) ⁻¹' Set.Iio 0 = ∅ := by
      ext X; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
      exact X.mass.coe_nonneg
    rw [hempty, measure_empty]
  have hQ_neg : Q (Set.Iio 0) = 0 := by
    dsimp [Q]
    rw [withDensity_apply _ measurableSet_Iio]
    refine setLIntegral_eq_zero measurableSet_Iio (fun t ht => ?_)
    have hdiv : t / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht.le hc.le
    simp [ρc, dickmanRho_of_nonpos hdiv]
  refine measure_eq_of_laplace_nat_eq hP_neg hQ_neg (fun k => ?_)
  have hexp_k_meas : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-(k : ℝ) * x))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hlhs : ∫⁻ x, ENNReal.ofReal (Real.exp (-(k : ℝ) * x)) ∂P =
      ENNReal.ofReal (Real.exp (-(∫ u in Set.Ioc (0 : ℝ) c, (1 - Real.exp (-(k : ℝ) * u)) / u))) := by
    dsimp [P]
    rw [lintegral_map hexp_k_meas measurable_finiteMeasure_mass_real]
    exact fragmentLaw_lintegral_exp_neg_mul_mass hc (Nat.cast_nonneg k)
  have hrhs : ∫⁻ x, ENNReal.ofReal (Real.exp (-(k : ℝ) * x)) ∂Q =
      ENNReal.ofReal (Real.exp (-(∫ u in Set.Ioc (0 : ℝ) c, (1 - Real.exp (-(k : ℝ) * u)) / u))) := by
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, sub_self, zero_div,
        integral_zero, ENNReal.ofReal_one, lintegral_const, one_mul]
      exact hQ_univ
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      dsimp [Q]
      rw [lintegral_withDensity_eq_lintegral_mul _ hρc_meas hexp_k_meas]
      change ∫⁻ t : ℝ, ρc t * ENNReal.ofReal (Real.exp (-(k : ℝ) * t)) = _
      have hsupp : ∫⁻ t : ℝ, ρc t * ENNReal.ofReal (Real.exp (-(k : ℝ) * t)) =
          ∫⁻ t in Set.Ioi (0 : ℝ), ρc t * ENNReal.ofReal (Real.exp (-(k : ℝ) * t)) := by
        symm
        refine setLIntegral_eq_of_support_subset (fun t ht => ?_)
        by_contra hnot
        have hdiv : t / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hnot) hc.le
        apply ht
        simp [ρc, dickmanRho_of_nonpos hdiv]
      rw [hsupp]
      have hmeas_prod : Measurable (fun t : ℝ => ρc t * ENNReal.ofReal (Real.exp (-(k : ℝ) * t))) :=
        hρc_meas.mul hexp_k_meas
      have hl := lintegral_map hmeas_prod hmul_c_meas (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      rw [hmap_c, lintegral_smul_measure, smul_eq_mul] at hl
      have hscale : ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * ∫⁻ t in Set.Ioi (0 : ℝ),
          ρc t * ENNReal.ofReal (Real.exp (-(k : ℝ) * t))) =
          ∫⁻ t in Set.Ioi (0 : ℝ), ρc t * ENNReal.ofReal (Real.exp (-(k : ℝ) * t)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]
      have h2 : Measurable (fun u : ℝ => ρc (c * u) * ENNReal.ofReal (Real.exp (-(k : ℝ) * (c * u)))) := hmeas_prod.comp hmul_c_meas
      rw [← hscale, hl, ← lintegral_const_mul _ h2]
      have hcongr_u : ∀ u : ℝ, ENNReal.ofReal c * (ρc (c * u) * ENNReal.ofReal (Real.exp (-(k : ℝ) * (c * u)))) =
          ENNReal.ofReal (Real.exp (-Real.eulerMascheroniConstant) *
            (Real.exp (-((k : ℝ) * c) * u) * dickmanRho u)) := by
        intro u
        dsimp [ρc]
        have hnn1 : 0 ≤ Real.exp (-Real.eulerMascheroniConstant) / c * dickmanRho (c * u / c) :=
          mul_nonneg (div_nonneg (Real.exp_pos _).le hc.le) (dickmanRho_nonneg _)
        rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul hc.le, mul_div_cancel_left₀ u hc.ne']
        congr 1
        field_simp [hc.ne']
      simp_rw [hcongr_u]
      have hint_kc : IntegrableOn (fun u : ℝ => Real.exp (-Real.eulerMascheroniConstant) *
          (Real.exp (-((k : ℝ) * c) * u) * dickmanRho u)) (Set.Ioi (0 : ℝ)) :=
        (integrableOn_exp_neg_mul_dickmanRho (mul_pos hk_pos hc)).const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_kc
        (Filter.Eventually.of_forall (fun u =>
          mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (dickmanRho_nonneg u))))]
      congr 1
      rw [integral_const_mul, dickmanRho_laplace (mul_pos hk_pos hc),
        ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      congr 1
      congr 1
      rw [← intervalIntegral.integral_of_le (mul_pos hk_pos hc).le,
        ← intervalIntegral.integral_of_le hc.le]
      have hcv := intervalIntegral.integral_comp_mul_left
        (f := fun v : ℝ => (1 - Real.exp (-v)) / v) (a := (0 : ℝ)) (b := c) hk_pos.ne'
      rw [mul_zero] at hcv
      have hsimp : (∫ u in (0 : ℝ)..c, (1 - Real.exp (-((k : ℝ) * u))) / ((k : ℝ) * u)) =
          ((k : ℝ))⁻¹ * ∫ u in (0 : ℝ)..c, (1 - Real.exp (-(k : ℝ) * u)) / u := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (fun u _ => ?_)
        have hneg : -((k : ℝ) * u) = -(k : ℝ) * u := by ring
        rw [hneg]
        field_simp [hk_pos.ne']
      rw [hsimp, smul_eq_mul] at hcv
      have hcancel : ((k : ℝ))⁻¹ * ∫ u in (0 : ℝ)..c, (1 - Real.exp (-(k : ℝ) * u)) / u =
          ((k : ℝ))⁻¹ * ∫ v in (0 : ℝ)..((k : ℝ) * c), (1 - Real.exp (-v)) / v := hcv
      exact (mul_left_cancel₀ (inv_ne_zero hk_pos.ne') hcancel).symm
  rw [hlhs, hrhs]

theorem map_mass_trialPhysicalMeasure_restrict_Ioi_eq_zero {c : ℝ} (hc : 0 < c)
    (hc_le : c ≤ (trialLargestCap : ℝ)) :
    Measure.map (fun X : FiniteMeasure ℝ => (X.mass : ℝ))
        (trialPhysicalMeasure.restrict {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0}) =
      volume.withDensity (fun t : ℝ => ENNReal.ofReal (dickmanRho (t / c))) := by
  rw [trialPhysicalMeasure_restrict_Ioi_eq_zero hc hc_le,
    Measure.map_smul, map_mass_fragmentLaw hc]
  swap
  · exact measurable_finiteMeasure_mass_real.aemeasurable
  have hdens_meas : Measurable (fun t : ℝ =>
      ENNReal.ofReal (Real.exp (-Real.eulerMascheroniConstant) / c * dickmanRho (t / c))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (dickmanRho_measurable.comp (measurable_id.div_const c)))
  ext s hs
  rw [smul_apply, smul_eq_mul, withDensity_apply _ hs, withDensity_apply _ hs,
    ← lintegral_const_mul _ hdens_meas]
  refine setLIntegral_congr_fun hs (fun t _ => ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hexp : Real.exp Real.eulerMascheroniConstant * Real.exp (-Real.eulerMascheroniConstant) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp [hc.ne']
  calc
    Real.exp Real.eulerMascheroniConstant * Real.exp (-Real.eulerMascheroniConstant) * dickmanRho (t / c)
      = 1 * dickmanRho (t / c) := by rw [hexp]
    _ = dickmanRho (t / c) := one_mul _

end PrimeGap186
