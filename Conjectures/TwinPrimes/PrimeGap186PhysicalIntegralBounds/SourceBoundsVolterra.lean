import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsDFTBridges

open scoped BigOperators ENNReal NNReal
open Real MeasureTheory Set

namespace PrimeGap186

section Kind0Density

/-- The `n`-th Poisson-Dickman term of the `kind = 0` 1D mass density in `ℝ≥0∞`. -/
noncomputable def kind0DensityTerm (a c θ : ℝ) (n : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ((Nat.factorial n : ℝ≥0∞))⁻¹ *
    ∫⁻ u : Fin n → ℝ,
      ENNReal.ofReal (dickmanRho ((x - ∑ k : Fin n, u k) / a) * ∏ k : Fin n, Real.exp (θ * u k))
      ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ)))

/-- The exact 1D mass density of `exp(θ * (X.mass - X(Ioc 0 a)))` on `{X | X(Ioi c) = 0}`
under `trialPhysicalMeasure`, valued in `ℝ≥0∞`. -/
noncomputable def kind0DensityENN (a c θ : ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, kind0DensityTerm a c θ n x

/-- The real-valued 1D mass density `kind0Density a c θ x`. -/
noncomputable def kind0Density (a c θ : ℝ) (x : ℝ) : ℝ :=
  (kind0DensityENN a c θ x).toReal

lemma kind0Density_nonneg (a c θ x : ℝ) : 0 ≤ kind0Density a c θ x :=
  ENNReal.toReal_nonneg

private lemma measurable_kind0Integrand (a θ : ℝ) (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) =>
      ENNReal.ofReal (dickmanRho ((p.1 - ∑ k : Fin n, p.2 k) / a) *
        ∏ k : Fin n, Real.exp (θ * p.2 k))) := by
  have hsum : Measurable (fun p : ℝ × (Fin n → ℝ) => ∑ k : Fin n, p.2 k) :=
    Finset.measurable_sum Finset.univ (fun k _ => (measurable_pi_apply k).comp measurable_snd)
  have hrho : Measurable (fun p : ℝ × (Fin n → ℝ) => dickmanRho ((p.1 - ∑ k : Fin n, p.2 k) / a)) :=
    dickmanRho_measurable.comp ((measurable_fst.sub hsum).div_const a)
  have hprod : Measurable (fun p : ℝ × (Fin n → ℝ) => ∏ k : Fin n, Real.exp (θ * p.2 k)) :=
    Finset.measurable_prod Finset.univ (fun k _ =>
      Real.continuous_exp.measurable.comp (measurable_const.mul ((measurable_pi_apply k).comp measurable_snd)))
  exact (hrho.mul hprod).ennreal_ofReal

private lemma measurable_kind0Integrand_u (a θ x : ℝ) (n : ℕ) :
    Measurable (fun u : Fin n → ℝ =>
      ENNReal.ofReal (dickmanRho ((x - ∑ k : Fin n, u k) / a) *
        ∏ k : Fin n, Real.exp (θ * u k))) := by
  have hsum : Measurable (fun u : Fin n → ℝ => ∑ k : Fin n, u k) :=
    Finset.measurable_sum Finset.univ (fun k _ => measurable_pi_apply k)
  have hrho : Measurable (fun u : Fin n → ℝ => dickmanRho ((x - ∑ k : Fin n, u k) / a)) :=
    dickmanRho_measurable.comp ((measurable_const.sub hsum).div_const a)
  have hprod : Measurable (fun u : Fin n → ℝ => ∏ k : Fin n, Real.exp (θ * u k)) :=
    Finset.measurable_prod Finset.univ (fun k _ =>
      Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_pi_apply k)))
  exact (hrho.mul hprod).ennreal_ofReal

lemma measurable_kind0DensityTerm (a c θ : ℝ) (n : ℕ) :
    Measurable (kind0DensityTerm a c θ n) := by
  unfold kind0DensityTerm
  exact measurable_const.mul (Measurable.lintegral_prod_right (measurable_kind0Integrand a θ n))

lemma measurable_kind0DensityENN (a c θ : ℝ) :
    Measurable (kind0DensityENN a c θ) := by
  unfold kind0DensityENN
  have h : (fun x => ∑' n : ℕ, kind0DensityTerm a c θ n x) =
      fun x => ⨆ s : Finset ℕ, ∑ n ∈ s, kind0DensityTerm a c θ n x := by
    funext x; exact ENNReal.tsum_eq_iSup_sum
  rw [h]
  exact Measurable.iSup (fun s => Finset.measurable_sum s (fun n _ => measurable_kind0DensityTerm a c θ n))

lemma measurable_kind0Density (a c θ : ℝ) :
    Measurable (kind0Density a c θ) :=
  (measurable_kind0DensityENN a c θ).ennreal_toReal

private lemma logIntensity_ae_mem_Ioc {a c : ℝ} (ha : 0 < a) :
    ∀ᵐ u ∂(logIntensity a c : Measure ℝ), u ∈ Set.Ioc a c := by
  rw [ae_iff]
  exact logIntensity_compl_Ioc ha

private lemma pi_logIntensity_ae_mem_Ioc {a c : ℝ} (ha : 0 < a) (n : ℕ) :
    ∀ᵐ u : Fin n → ℝ ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))),
      ∀ k : Fin n, u k ∈ Set.Ioc a c :=
  ae_pi_of_ae (logIntensity a c : Measure ℝ) (logIntensity_ae_mem_Ioc ha) measurableSet_Ioc n

private lemma logIntensity_univ_le {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    (logIntensity a c : Measure ℝ) Set.univ ≤ ENNReal.ofReal ((c - a) / a) := by
  rw [logIntensity_toMeasure ha, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hle : ∀ u ∈ Set.Ioc a c, ENNReal.ofReal (1 / u) ≤ ENNReal.ofReal (1 / a) := by
    intro u hu
    exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le ha hu.1.le)
  calc ∫⁻ u in Set.Ioc a c, ENNReal.ofReal (1 / u)
      ≤ ∫⁻ _ in Set.Ioc a c, ENNReal.ofReal (1 / a) :=
        setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ hle)
    _ = ENNReal.ofReal (1 / a) * volume (Set.Ioc a c) := setLIntegral_const _ _
    _ = ENNReal.ofReal (1 / a) * ENNReal.ofReal (c - a) := by rw [Real.volume_Ioc]
    _ = ENNReal.ofReal ((c - a) / a) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma kind0DensityTerm_le {a c θ : ℝ} (ha : 0 < a) (hac : a ≤ c) (n : ℕ) (x : ℝ) :
    kind0DensityTerm a c θ n x ≤
      ENNReal.ofReal ((Real.exp (max 0 θ * c) * ((c - a) / a)) ^ n / (Nat.factorial n : ℝ)) := by
  unfold kind0DensityTerm
  set M : ℝ := Real.exp (max 0 θ * c)
  have hM_nn : 0 ≤ M := Real.exp_nonneg _
  have hca_nn : 0 ≤ (c - a) / a := div_nonneg (sub_nonneg.mpr hac) ha.le
  have hbound : ∀ᵐ u : Fin n → ℝ ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))),
      ENNReal.ofReal (dickmanRho ((x - ∑ k : Fin n, u k) / a) * ∏ k : Fin n, Real.exp (θ * u k)) ≤
        ENNReal.ofReal (M ^ n) := by
    filter_upwards [pi_logIntensity_ae_mem_Ioc ha n] with u hu
    apply ENNReal.ofReal_le_ofReal
    have hprod_le : ∏ k : Fin n, Real.exp (θ * u k) ≤ M ^ n := by
      calc ∏ k : Fin n, Real.exp (θ * u k)
          ≤ ∏ _ : Fin n, M := by
            gcongr with k _
            have huk_pos : 0 < u k := ha.trans (hu k).1
            have huk_le : u k ≤ c := (hu k).2
            apply Real.exp_le_exp.mpr
            calc θ * u k ≤ max 0 θ * u k := mul_le_mul_of_nonneg_right (le_max_right 0 θ) huk_pos.le
              _ ≤ max 0 θ * c := mul_le_mul_of_nonneg_left huk_le (le_max_left 0 θ)
        _ = M ^ n := by simp
    calc dickmanRho ((x - ∑ k : Fin n, u k) / a) * ∏ k : Fin n, Real.exp (θ * u k)
        ≤ 1 * M ^ n := mul_le_mul (dickmanRho_le_one _) hprod_le
          (Finset.prod_nonneg (fun k _ => Real.exp_nonneg _)) zero_le_one
      _ = M ^ n := one_mul _
  have hint_le : ∫⁻ u : Fin n → ℝ,
      ENNReal.ofReal (dickmanRho ((x - ∑ k : Fin n, u k) / a) * ∏ k : Fin n, Real.exp (θ * u k))
      ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))) ≤
      ENNReal.ofReal ((M * ((c - a) / a)) ^ n) := by
    calc ∫⁻ u : Fin n → ℝ,
          ENNReal.ofReal (dickmanRho ((x - ∑ k : Fin n, u k) / a) * ∏ k : Fin n, Real.exp (θ * u k))
          ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ)))
        ≤ ∫⁻ _ : Fin n → ℝ, ENNReal.ofReal (M ^ n)
            ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))) :=
          lintegral_mono_ae hbound
      _ = ENNReal.ofReal (M ^ n) * (Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))) Set.univ :=
          lintegral_const _
      _ = ENNReal.ofReal (M ^ n) * ((logIntensity a c : Measure ℝ) Set.univ) ^ n := by
          have huniv : (Set.univ : Set (Fin n → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
          rw [huniv, Measure.pi_pi]
          simp [Finset.prod_const]
      _ ≤ ENNReal.ofReal (M ^ n) * (ENNReal.ofReal ((c - a) / a)) ^ n := by
          gcongr
          exact logIntensity_univ_le ha hac
      _ = ENNReal.ofReal ((M * ((c - a) / a)) ^ n) := by
          rw [← ENNReal.ofReal_pow hca_nn, ← ENNReal.ofReal_mul (pow_nonneg hM_nn n), ← mul_pow]
  calc ((Nat.factorial n : ℝ≥0∞))⁻¹ * _
      ≤ ((Nat.factorial n : ℝ≥0∞))⁻¹ * ENNReal.ofReal ((M * ((c - a) / a)) ^ n) := by
        gcongr
    _ = ENNReal.ofReal ((M * ((c - a) / a)) ^ n / (Nat.factorial n : ℝ)) := by
        have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
        rw [ENNReal.ofReal_div_of_pos hfac_pos, ENNReal.ofReal_natCast, mul_comm, ← div_eq_mul_inv]

lemma kind0DensityENN_le_bound {a c θ : ℝ} (ha : 0 < a) (hac : a ≤ c) (x : ℝ) :
    kind0DensityENN a c θ x ≤
      ENNReal.ofReal (Real.exp (Real.exp (max 0 θ * c) * ((c - a) / a))) := by
  unfold kind0DensityENN
  set R : ℝ := Real.exp (max 0 θ * c) * ((c - a) / a)
  have hR_nn : 0 ≤ R := mul_nonneg (Real.exp_nonneg _) (div_nonneg (sub_nonneg.mpr hac) ha.le)
  calc ∑' n : ℕ, kind0DensityTerm a c θ n x
      ≤ ∑' n : ℕ, ENNReal.ofReal (R ^ n / (Nat.factorial n : ℝ)) :=
        ENNReal.tsum_le_tsum (fun n => kind0DensityTerm_le ha hac n x)
    _ = ENNReal.ofReal (∑' n : ℕ, R ^ n / (Nat.factorial n : ℝ)) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          (by
            have hsum := Real.summable_pow_div_factorial R
            simpa using hsum)]
    _ = ENNReal.ofReal (Real.exp R) := by
        congr 1
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

lemma kind0DensityENN_ne_top {a c θ : ℝ} (ha : 0 < a) (hac : a ≤ c) (x : ℝ) :
    kind0DensityENN a c θ x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (kind0DensityENN_le_bound ha hac x)

lemma kind0Density_le_bound {a c θ : ℝ} (ha : 0 < a) (hac : a ≤ c) (x : ℝ) :
    kind0Density a c θ x ≤ Real.exp (Real.exp (max 0 θ * c) * ((c - a) / a)) := by
  unfold kind0Density
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (kind0DensityENN_le_bound (θ := θ) ha hac x)
  rwa [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h

lemma kind0DensityENN_of_nonpos {a c θ : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ≤ 0) :
    kind0DensityENN a c θ x = 0 := by
  unfold kind0DensityENN
  rw [ENNReal.tsum_eq_zero]
  intro n
  unfold kind0DensityTerm
  have hzero : ∀ᵐ u : Fin n → ℝ ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))),
      ENNReal.ofReal (dickmanRho ((x - ∑ k : Fin n, u k) / a) * ∏ k : Fin n, Real.exp (θ * u k)) = 0 := by
    filter_upwards [pi_logIntensity_ae_mem_Ioc ha n] with u hu
    have hsum_nn : 0 ≤ ∑ k : Fin n, u k :=
      Finset.sum_nonneg (fun k _ => (ha.trans (hu k).1).le)
    have hle : (x - ∑ k : Fin n, u k) / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
    rw [dickmanRho_of_nonpos hle, zero_mul, ENNReal.ofReal_zero]
  rw [lintegral_congr_ae hzero, lintegral_zero, mul_zero]

lemma kind0Density_of_nonpos {a c θ : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ≤ 0) :
    kind0Density a c θ x = 0 := by
  unfold kind0Density
  rw [kind0DensityENN_of_nonpos ha hx, ENNReal.toReal_zero]

lemma kind0DensityENN_eq_one_of_Ioc {a c θ : ℝ} (ha : 0 < a) {x : ℝ} (hx0 : 0 < x) (hxa : x ≤ a) :
    kind0DensityENN a c θ x = 1 := by
  unfold kind0DensityENN
  rw [tsum_eq_single 0]
  · unfold kind0DensityTerm
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, Finset.univ_eq_empty,
      Finset.sum_empty, sub_zero, Finset.prod_empty, mul_one]
    have hdiv_pos : 0 < x / a := div_pos hx0 ha
    have hdiv_le : x / a ≤ 1 := (div_le_one ha).mpr hxa
    rw [dickmanRho_of_Ioc_zero_one hdiv_pos hdiv_le, ENNReal.ofReal_one, lintegral_const]
    have hpi : (Measure.pi (fun _ : Fin 0 => (logIntensity a c : Measure ℝ))) Set.univ = 1 := by
      have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
      rw [huniv, Measure.pi_pi]
      simp
    rw [hpi, mul_one]
  · intro n hn
    unfold kind0DensityTerm
    have hzero : ∀ᵐ u : Fin n → ℝ ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))),
        ENNReal.ofReal (dickmanRho ((x - ∑ k : Fin n, u k) / a) * ∏ k : Fin n, Real.exp (θ * u k)) = 0 := by
      filter_upwards [pi_logIntensity_ae_mem_Ioc ha n] with u hu
      have hk0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      have hsum_gt : a < ∑ k : Fin n, u k := by
        calc a < u hk0 := (hu hk0).1
          _ ≤ ∑ k : Fin n, u k :=
            Finset.single_le_sum (fun k _ => (ha.trans (hu k).1).le) (Finset.mem_univ hk0)
      have hle : (x - ∑ k : Fin n, u k) / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
      rw [dickmanRho_of_nonpos hle, zero_mul, ENNReal.ofReal_zero]
    rw [lintegral_congr_ae hzero, lintegral_zero, mul_zero]

lemma kind0Density_eq_one_of_Ioc {a c θ : ℝ} (ha : 0 < a) {x : ℝ} (hx0 : 0 < x) (hxa : x ≤ a) :
    kind0Density a c θ x = 1 := by
  unfold kind0Density
  rw [kind0DensityENN_eq_one_of_Ioc ha hx0 hxa, ENNReal.toReal_one]

/-- Master disintegration identity: integrating `exp(θ * (X.mass - X(Ioc 0 a))) * φ(X.mass)`
over `{X | X(Ioi c) = 0}` under `trialPhysicalMeasure` equals `∫⁻ x, φ x * kind0DensityENN a c θ x`. -/
theorem lintegral_kind0_eq_lintegral_density {a c θ : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hc : c ≤ (trialLargestCap : ℝ)) (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0},
        ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)))) *
          φ (X.mass : ℝ) ∂trialPhysicalMeasure =
      ∫⁻ x : ℝ, φ x * kind0DensityENN a c θ x := by
  have hrewrite : ∀ X : FiniteMeasure ℝ,
      ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)))) *
          φ (X.mass : ℝ) =
        ENNReal.ofReal (Real.exp (-θ * (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))) *
          (ENNReal.ofReal (Real.exp (θ * (X.mass : ℝ))) * φ (X.mass : ℝ)) := by
    intro X
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 3; ring
  simp_rw [hrewrite]
  have hg : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (θ * x)) * φ x) :=
    ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).ennreal_ofReal).mul hφ
  rw [trialPhysicalMeasure_split_exp_low ha hac hc _ hg]
  have hterm : ∀ n : ℕ,
      ((Nat.factorial n : ℝ≥0∞))⁻¹ *
        ∫⁻ t : ℝ, ENNReal.ofReal (dickmanRho (t / a) * Real.exp (-θ * t)) *
          ∫⁻ u : Fin n → ℝ,
            ENNReal.ofReal (Real.exp (θ * (t + ∑ k : Fin n, u k))) * φ (t + ∑ k : Fin n, u k)
            ∂(Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))) =
      ∫⁻ x : ℝ, φ x * kind0DensityTerm a c θ n x := by
    intro n
    set μn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))
    have hinner : ∀ t : ℝ,
        ENNReal.ofReal (dickmanRho (t / a) * Real.exp (-θ * t)) *
          ∫⁻ u : Fin n → ℝ,
            ENNReal.ofReal (Real.exp (θ * (t + ∑ k : Fin n, u k))) * φ (t + ∑ k : Fin n, u k) ∂μn =
        ∫⁻ u : Fin n → ℝ,
          φ (t + ∑ k : Fin n, u k) *
            ENNReal.ofReal (dickmanRho (t / a) * ∏ k : Fin n, Real.exp (θ * u k)) ∂μn := by
      intro t
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr (fun u => ?_)
      rw [mul_comm (ENNReal.ofReal (Real.exp _)) (φ _), ← mul_assoc,
        mul_comm (ENNReal.ofReal (dickmanRho _ * _)) (φ _), mul_assoc,
        ← ENNReal.ofReal_mul (mul_nonneg (dickmanRho_nonneg _) (Real.exp_nonneg _))]
      congr 2
      rw [mul_assoc, ← Real.exp_add, ← Real.exp_sum]
      congr 2
      rw [← Finset.mul_sum]; ring
    simp_rw [hinner]
    have hmeas_F : Measurable (fun p : ℝ × (Fin n → ℝ) =>
        φ (p.1 + ∑ k : Fin n, p.2 k) *
          ENNReal.ofReal (dickmanRho (p.1 / a) * ∏ k : Fin n, Real.exp (θ * p.2 k))) := by
      have hsum : Measurable (fun p : ℝ × (Fin n → ℝ) => ∑ k : Fin n, p.2 k) :=
        Finset.measurable_sum Finset.univ (fun k _ => (measurable_pi_apply k).comp measurable_snd)
      have h1 : Measurable (fun p : ℝ × (Fin n → ℝ) => φ (p.1 + ∑ k : Fin n, p.2 k)) :=
        hφ.comp (measurable_fst.add hsum)
      have h2 : Measurable (fun p : ℝ × (Fin n → ℝ) => dickmanRho (p.1 / a)) :=
        dickmanRho_measurable.comp (measurable_fst.div_const a)
      have h3 : Measurable (fun p : ℝ × (Fin n → ℝ) => ∏ k : Fin n, Real.exp (θ * p.2 k)) :=
        Finset.measurable_prod Finset.univ (fun k _ =>
          Real.continuous_exp.measurable.comp (measurable_const.mul ((measurable_pi_apply k).comp measurable_snd)))
      exact h1.mul (h2.mul h3).ennreal_ofReal
    rw [lintegral_lintegral_swap hmeas_F.aemeasurable]
    have hshift : ∀ u : Fin n → ℝ,
        ∫⁻ t : ℝ, φ (t + ∑ k : Fin n, u k) *
            ENNReal.ofReal (dickmanRho (t / a) * ∏ k : Fin n, Real.exp (θ * u k)) =
          ∫⁻ x : ℝ, φ x *
            ENNReal.ofReal (dickmanRho ((x - ∑ k : Fin n, u k) / a) * ∏ k : Fin n, Real.exp (θ * u k)) := by
      intro u
      set s : ℝ := ∑ k : Fin n, u k
      have h := lintegral_add_right_eq_self (μ := volume)
        (fun x : ℝ => φ x * ENNReal.ofReal (dickmanRho ((x - s) / a) * ∏ k : Fin n, Real.exp (θ * u k))) s
      simpa [add_sub_cancel_right] using h
    simp_rw [hshift]
    have hmeas_G : Measurable (fun p : (Fin n → ℝ) × ℝ =>
        φ p.2 * ENNReal.ofReal (dickmanRho ((p.2 - ∑ k : Fin n, p.1 k) / a) *
          ∏ k : Fin n, Real.exp (θ * p.1 k))) := by
      have hG := (hφ.comp measurable_fst).mul (measurable_kind0Integrand a θ n)
      exact hG.comp measurable_swap
    rw [lintegral_lintegral_swap hmeas_G.aemeasurable]
    have hfac_ne_top : ((Nat.factorial n : ℝ≥0∞))⁻¹ ≠ ⊤ := by
      simp [Nat.factorial_ne_zero n]
    rw [← lintegral_const_mul' _ _ hfac_ne_top]
    refine lintegral_congr (fun x => ?_)
    unfold kind0DensityTerm
    rw [lintegral_const_mul _ (measurable_kind0Integrand_u a θ x n)]
    ring
  simp_rw [hterm]
  rw [← lintegral_tsum (f := fun n x => φ x * kind0DensityTerm a c θ n x)
    (fun n => (hφ.mul (measurable_kind0DensityTerm a c θ n)).aemeasurable)]
  refine lintegral_congr (fun x => ?_)
  unfold kind0DensityENN
  rw [ENNReal.tsum_mul_left]

/-- Exact 1D cell-integral formula for `kind0Weight0`. -/
theorem kind0Weight0_eq_integral_density {a c θ : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hc : c ≤ (trialLargestCap : ℝ)) (n : ℕ) :
    kind0Weight0 a c θ n =
      ∫ x in Set.Ico ((n : ℝ) * (trialMesh : ℝ)) (((n : ℝ) + 1) * (trialMesh : ℝ)),
        kind0Density a c θ x := by
  unfold kind0Weight0
  set I : Set ℝ := Set.Ico ((n : ℝ) * (trialMesh : ℝ)) (((n : ℝ) + 1) * (trialMesh : ℝ))
  have hcell : ∀ X : FiniteMeasure ℝ,
      trialCellIndex X = n ↔ (X.mass : ℝ) ∈ I := by
    intro X
    unfold trialCellIndex
    have hh : (0 : ℝ) < (trialMesh : ℝ) := trialMesh_pos
    have hmass_nn : 0 ≤ (X.mass : ℝ) := X.mass.coe_nonneg
    rw [Nat.floor_eq_iff (div_nonneg hmass_nn hh.le), le_div_iff₀ hh, div_lt_iff₀ hh]
    rfl
  have hset : {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n} =
      {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0} ∩
        {X : FiniteMeasure ℝ | (X.mass : ℝ) ∈ I} := by
    ext X; simp [hcell]
  have hI_meas : MeasurableSet {X : FiniteMeasure ℝ | (X.mass : ℝ) ∈ I} :=
    measurableSet_Ico.preimage measurable_finiteMeasure_mass_real
  rw [hset, Set.inter_comm, ← Measure.restrict_restrict hI_meas, ← lintegral_indicator hI_meas]
  have hcongr : ∀ X : FiniteMeasure ℝ,
      ({X : FiniteMeasure ℝ | (X.mass : ℝ) ∈ I}).indicator
        (fun X => ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))) X =
      ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)))) *
        I.indicator (fun _ => (1 : ℝ≥0∞)) (X.mass : ℝ) := by
    intro X
    by_cases hX : (X.mass : ℝ) ∈ I <;> simp [hX]
  simp_rw [hcongr]
  have hφ : Measurable (I.indicator (fun _ : ℝ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator measurableSet_Ico
  rw [lintegral_kind0_eq_lintegral_density ha hac hc _ hφ]
  have hind : ∀ x : ℝ, I.indicator (fun _ => (1 : ℝ≥0∞)) x * kind0DensityENN a c θ x =
      I.indicator (kind0DensityENN a c θ) x := by
    intro x
    by_cases hx : x ∈ I <;> simp [hx]
  simp_rw [hind]
  rw [lintegral_indicator measurableSet_Ico]
  have hbound := kind0Density_le_bound (θ := θ) ha hac
  have hint : IntegrableOn (kind0Density a c θ) I := by
    have : IsFiniteMeasure (volume.restrict I) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ico_lt_top⟩
    refine Integrable.of_bound (measurable_kind0Density a c θ).aestronglyMeasurable
      (Real.exp (Real.exp (max 0 θ * c) * ((c - a) / a))) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (kind0Density_nonneg a c θ x)]
    exact hbound x
  have heq_ofReal : ∫⁻ x in I, kind0DensityENN a c θ x =
      ∫⁻ x in I, ENNReal.ofReal (kind0Density a c θ x) := by
    refine setLIntegral_congr_fun measurableSet_Ico (fun x _ => ?_)
    unfold kind0Density
    exact (ENNReal.ofReal_toReal (kind0DensityENN_ne_top ha hac x)).symm
  rw [heq_ofReal, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ (fun x => kind0Density_nonneg a c θ x)),
    ENNReal.toReal_ofReal (integral_nonneg (fun x => kind0Density_nonneg a c θ x))]

/-- Exact low-cell identity: for `(n + 1) * trialMesh ≤ a`, `kind0Weight0 a c θ n = trialMesh`. -/
theorem kind0Weight0_eq_mesh_of_le {a c θ : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hc : c ≤ (trialLargestCap : ℝ)) {n : ℕ}
    (hn : ((n : ℝ) + 1) * (trialMesh : ℝ) ≤ a) :
    kind0Weight0 a c θ n = (trialMesh : ℝ) := by
  rw [kind0Weight0_eq_integral_density ha hac hc n]
  have hlo_le : (n : ℝ) * (trialMesh : ℝ) ≤ ((n : ℝ) + 1) * (trialMesh : ℝ) := by
    have hh := trialMesh_pos; nlinarith
  have hae : ∀ᵐ x ∂(volume.restrict (Set.Ico ((n : ℝ) * (trialMesh : ℝ)) (((n : ℝ) + 1) * (trialMesh : ℝ)))),
      kind0Density a c θ x = 1 := by
    have hzero : volume ({(0 : ℝ)} : Set ℝ) = 0 := volume_singleton
    have hmem : ∀ᵐ x ∂(volume.restrict (Set.Ico ((n : ℝ) * (trialMesh : ℝ)) (((n : ℝ) + 1) * (trialMesh : ℝ)))),
        x ∈ Set.Ico ((n : ℝ) * (trialMesh : ℝ)) (((n : ℝ) + 1) * (trialMesh : ℝ)) ∧ x ≠ 0 := by
      have h1 := ae_restrict_mem (μ := volume) (measurableSet_Ico (a := (n : ℝ) * (trialMesh : ℝ))
        (b := ((n : ℝ) + 1) * (trialMesh : ℝ)))
      have h2 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by
        rw [ae_iff]; simp [volume_singleton]
      exact h1.and (ae_restrict_of_ae h2)
    filter_upwards [hmem] with x ⟨hx, hx0⟩
    have hx_pos : 0 < x := lt_of_le_of_ne (le_trans (mul_nonneg (Nat.cast_nonneg n) trialMesh_pos.le) hx.1)
      (Ne.symm hx0)
    exact kind0Density_eq_one_of_Ioc ha hx_pos (hx.2.le.trans hn)
  rw [setIntegral_congr_ae measurableSet_Ico (ae_imp_of_ae_restrict hae)]
  rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ico_of_le hlo_le]
  ring

end Kind0Density

section VolterraEquation

private lemma scaled_dickman_mul_eq_lintegral {a y : ℝ} (ha : 0 < a) :
    ENNReal.ofReal (y * dickmanRho (y / a)) =
      ∫⁻ z in Set.Ioc (y - a) y, ENNReal.ofReal (dickmanRho (z / a)) := by
  by_cases hy : y ≤ 0
  · have hdiv : y / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg hy ha.le
    rw [dickmanRho_of_nonpos hdiv, mul_zero, ENNReal.ofReal_zero]
    symm
    have hmeas : Measurable (fun z : ℝ => ENNReal.ofReal (dickmanRho (z / a))) :=
      (dickmanRho_measurable.comp (measurable_id.div_const a)).ennreal_ofReal
    rw [lintegral_eq_zero_iff hmeas]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    have hzd : z / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hz.2.trans hy) ha.le
    rw [dickmanRho_of_nonpos hzd, ENNReal.ofReal_zero]; rfl
  · push Not at hy
    have hdiv_pos : 0 < y / a := div_pos hy ha
    have hd := dickmanRho_mul_eq_integral hdiv_pos
    have hmul : y * dickmanRho (y / a) = a * ∫ t in (y / a - 1)..(y / a), dickmanRho t := by
      have := congrArg (fun v => a * v) hd
      rw [← mul_assoc, mul_div_cancel₀ _ ha.ne'] at this
      exact this
    have hcomp : ∫ z in (y - a)..y, dickmanRho (z / a) =
        a * ∫ t in (y / a - 1)..(y / a), dickmanRho t := by
      have h := intervalIntegral.integral_comp_div (f := dickmanRho) (a := y - a) (b := y) ha.ne'
      have hsub : (y - a) / a = y / a - 1 := by field_simp [ha.ne']
      rw [hsub] at h
      simpa [smul_eq_mul] using h
    have hle : y - a ≤ y := by linarith
    have hint_eq : y * dickmanRho (y / a) = ∫ z in Set.Ioc (y - a) y, dickmanRho (z / a) := by
      rw [hmul, ← hcomp, intervalIntegral.integral_of_le hle]
    have hint : IntegrableOn (fun z : ℝ => dickmanRho (z / a)) (Set.Ioc (y - a) y) := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (y - a) y)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      refine Integrable.of_bound (dickmanRho_measurable.comp (measurable_id.div_const a)).aestronglyMeasurable 1 ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (dickmanRho_nonneg _)]
      exact dickmanRho_le_one _
    rw [hint_eq, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (fun z => dickmanRho_nonneg _))]

/-- Exact Volterra integral equation for `kind0DensityENN` in `ℝ≥0∞`. -/
theorem kind0DensityENN_volterra {a c θ x : ℝ} (ha : 0 < a) (hac : a ≤ c) (hx : 0 < x) :
    ENNReal.ofReal x * kind0DensityENN a c θ x =
      (∫⁻ y in Set.Ioc (x - a) x, kind0DensityENN a c θ y) +
      (∫⁻ u in Set.Ioc a c, ENNReal.ofReal (Real.exp (θ * u)) * kind0DensityENN a c θ (x - u)) := by
  unfold kind0DensityENN
  rw [← ENNReal.tsum_mul_left]
  -- Split each `n`-th term into the Dickman part `A n` and the Poisson-jump part `B n`.
  let A : ℕ → ℝ≥0∞ := fun n => ∫⁻ y in Set.Ioc (x - a) x, kind0DensityTerm a c θ n y
  let B : ℕ → ℝ≥0∞ := fun n =>
    match n with
    | 0 => 0
    | m + 1 => ∫⁻ v in Set.Ioc a c, ENNReal.ofReal (Real.exp (θ * v)) * kind0DensityTerm a c θ m (x - v)
  have hterm_eq : ∀ n : ℕ, ENNReal.ofReal x * kind0DensityTerm a c θ n x = A n + B n := by
    intro n
    set μn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => (logIntensity a c : Measure ℝ))
    unfold kind0DensityTerm
    rw [← mul_assoc, mul_comm (ENNReal.ofReal x), mul_assoc,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hsplit_ae : ∀ᵐ u : Fin n → ℝ ∂μn,
        ENNReal.ofReal x * ENNReal.ofReal (dickmanRho ((x - ∑ k : Fin n, u k) / a) *
            ∏ k : Fin n, Real.exp (θ * u k)) =
          ENNReal.ofReal ((x - ∑ k : Fin n, u k) * dickmanRho ((x - ∑ k : Fin n, u k) / a) *
            ∏ k : Fin n, Real.exp (θ * u k)) +
          ∑ i : Fin n, ENNReal.ofReal (u i * dickmanRho ((x - ∑ k : Fin n, u k) / a) *
            ∏ k : Fin n, Real.exp (θ * u k)) := by
      filter_upwards [pi_logIntensity_ae_mem_Ioc ha n] with u hu
      have hprod_nn : 0 ≤ ∏ k : Fin n, Real.exp (θ * u k) :=
        Finset.prod_nonneg (fun k _ => Real.exp_nonneg _)
      by_cases hy : x - ∑ k : Fin n, u k ≤ 0
      · have hd0 : dickmanRho ((x - ∑ k : Fin n, u k) / a) = 0 :=
          dickmanRho_of_nonpos (div_nonpos_of_nonpos_of_nonneg hy ha.le)
        simp [hd0]
      · push Not at hy
        have hsum_eq : x * dickmanRho ((x - ∑ k : Fin n, u k) / a) * ∏ k : Fin n, Real.exp (θ * u k) =
            (x - ∑ k : Fin n, u k) * dickmanRho ((x - ∑ k : Fin n, u k) / a) * ∏ k : Fin n, Real.exp (θ * u k) +
            ∑ i : Fin n, u i * dickmanRho ((x - ∑ k : Fin n, u k) / a) * ∏ k : Fin n, Real.exp (θ * u k) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          ring
        rw [← ENNReal.ofReal_mul hx.le, ← mul_assoc, hsum_eq,
          ENNReal.ofReal_add (mul_nonneg (mul_nonneg hy.le (dickmanRho_nonneg _)) hprod_nn)
            (Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (ha.trans (hu i).1).le (dickmanRho_nonneg _)) hprod_nn)),
          ENNReal.ofReal_sum_of_nonneg (fun i _ =>
            mul_nonneg (mul_nonneg (ha.trans (hu i).1).le (dickmanRho_nonneg _)) hprod_nn)]
    rw [lintegral_congr_ae hsplit_ae]
    have hmeas1 : Measurable (fun u : Fin n → ℝ =>
        ENNReal.ofReal ((x - ∑ k : Fin n, u k) * dickmanRho ((x - ∑ k : Fin n, u k) / a) *
          ∏ k : Fin n, Real.exp (θ * u k))) := by
      have hsum : Measurable (fun u : Fin n → ℝ => ∑ k : Fin n, u k) :=
        Finset.measurable_sum Finset.univ (fun k _ => measurable_pi_apply k)
      have h1 : Measurable (fun u : Fin n → ℝ => x - ∑ k : Fin n, u k) := measurable_const.sub hsum
      have h2 : Measurable (fun u : Fin n → ℝ => dickmanRho ((x - ∑ k : Fin n, u k) / a)) :=
        dickmanRho_measurable.comp (h1.div_const a)
      have h3 : Measurable (fun u : Fin n → ℝ => ∏ k : Fin n, Real.exp (θ * u k)) :=
        Finset.measurable_prod Finset.univ (fun k _ =>
          Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_pi_apply k)))
      exact ((h1.mul h2).mul h3).ennreal_ofReal
    have hmeas2 : ∀ i : Fin n, Measurable (fun u : Fin n → ℝ =>
        ENNReal.ofReal (u i * dickmanRho ((x - ∑ k : Fin n, u k) / a) *
          ∏ k : Fin n, Real.exp (θ * u k))) := by
      intro i
      have hsum : Measurable (fun u : Fin n → ℝ => ∑ k : Fin n, u k) :=
        Finset.measurable_sum Finset.univ (fun k _ => measurable_pi_apply k)
      have h2 : Measurable (fun u : Fin n → ℝ => dickmanRho ((x - ∑ k : Fin n, u k) / a)) :=
        dickmanRho_measurable.comp ((measurable_const.sub hsum).div_const a)
      have h3 : Measurable (fun u : Fin n → ℝ => ∏ k : Fin n, Real.exp (θ * u k)) :=
        Finset.measurable_prod Finset.univ (fun k _ =>
          Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_pi_apply k)))
      exact (((measurable_pi_apply i).mul h2).mul h3).ennreal_ofReal
    have hfin_aux : ∀ s : Finset (Fin n), ∫⁻ u : Fin n → ℝ, ∑ i ∈ s,
          ENNReal.ofReal (u i * dickmanRho ((x - ∑ k : Fin n, u k) / a) * ∏ k : Fin n, Real.exp (θ * u k)) ∂μn =
        ∑ i ∈ s, ∫⁻ u : Fin n → ℝ,
          ENNReal.ofReal (u i * dickmanRho ((x - ∑ k : Fin n, u k) / a) * ∏ k : Fin n, Real.exp (θ * u k)) ∂μn := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        rw [lintegral_add_left (hmeas2 j), ih]
    have hfin := hfin_aux Finset.univ
    rw [lintegral_add_left hmeas1, hfin, mul_add]
    congr 1
    · -- Part A: Dickman integral identity + Tonelli
      have hpartA : ∀ u : Fin n → ℝ,
          ENNReal.ofReal ((x - ∑ k : Fin n, u k) * dickmanRho ((x - ∑ k : Fin n, u k) / a) *
              ∏ k : Fin n, Real.exp (θ * u k)) =
            ∫⁻ y in Set.Ioc (x - a) x,
              ENNReal.ofReal (dickmanRho ((y - ∑ k : Fin n, u k) / a) * ∏ k : Fin n, Real.exp (θ * u k)) := by
        intro u
        set s : ℝ := ∑ k : Fin n, u k
        set P : ℝ := ∏ k : Fin n, Real.exp (θ * u k)
        have hP_nn : 0 ≤ P := Finset.prod_nonneg (fun k _ => Real.exp_nonneg _)
        by_cases hy : x - s ≤ 0
        · have hd0 : dickmanRho ((x - s) / a) = 0 :=
            dickmanRho_of_nonpos (div_nonpos_of_nonpos_of_nonneg hy ha.le)
          rw [hd0, mul_zero, zero_mul, ENNReal.ofReal_zero]
          symm
          have hmeas_z : Measurable (fun y : ℝ => ENNReal.ofReal (dickmanRho ((y - s) / a) * P)) :=
            ((dickmanRho_measurable.comp ((measurable_id.sub_const s).div_const a)).mul measurable_const).ennreal_ofReal
          rw [lintegral_eq_zero_iff hmeas_z]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy_mem
          have hyd : (y - s) / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hy_mem.2]) ha.le
          rw [dickmanRho_of_nonpos hyd, zero_mul, ENNReal.ofReal_zero]; rfl
        · push Not at hy
          rw [ENNReal.ofReal_mul (mul_nonneg hy.le (dickmanRho_nonneg _)),
            scaled_dickman_mul_eq_lintegral ha, mul_comm,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          have hsub_shift : ∫⁻ z in Set.Ioc (x - s - a) (x - s),
              ENNReal.ofReal P * ENNReal.ofReal (dickmanRho (z / a)) =
            ∫⁻ y in Set.Ioc (x - a) x,
              ENNReal.ofReal P * ENNReal.ofReal (dickmanRho ((y - s) / a)) := by
            have h := lintegral_add_right_eq_self (μ := volume)
              (fun y : ℝ => (Set.Ioc (x - a) x).indicator
                (fun y => ENNReal.ofReal P * ENNReal.ofReal (dickmanRho ((y - s) / a))) y) s
            rw [lintegral_indicator measurableSet_Ioc] at h
            rw [← h, ← lintegral_indicator measurableSet_Ioc]
            refine lintegral_congr (fun z => ?_)
            by_cases hz : z ∈ Set.Ioc (x - s - a) (x - s)
            · have hz' : z + s ∈ Set.Ioc (x - a) x := ⟨by linarith [hz.1], by linarith [hz.2]⟩
              simp [hz, hz']
            · have hz' : z + s ∉ Set.Ioc (x - a) x := by
                intro hmem; exact hz ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
              simp [hz, hz']
          rw [hsub_shift]
          refine setLIntegral_congr_fun measurableSet_Ioc (fun y _ => ?_)
          rw [← ENNReal.ofReal_mul hP_nn, mul_comm]
      simp_rw [hpartA]
      have hmeas_swap : Measurable (fun p : (Fin n → ℝ) × ℝ =>
          ENNReal.ofReal (dickmanRho ((p.2 - ∑ k : Fin n, p.1 k) / a) *
            ∏ k : Fin n, Real.exp (θ * p.1 k))) := by
        have hsum : Measurable (fun p : (Fin n → ℝ) × ℝ => ∑ k : Fin n, p.1 k) :=
          Finset.measurable_sum Finset.univ (fun k _ => (measurable_pi_apply k).comp measurable_fst)
        have hrho : Measurable (fun p : (Fin n → ℝ) × ℝ => dickmanRho ((p.2 - ∑ k : Fin n, p.1 k) / a)) :=
          dickmanRho_measurable.comp ((measurable_snd.sub hsum).div_const a)
        have hprod : Measurable (fun p : (Fin n → ℝ) × ℝ => ∏ k : Fin n, Real.exp (θ * p.1 k)) :=
          Finset.measurable_prod Finset.univ (fun k _ =>
            Real.continuous_exp.measurable.comp (measurable_const.mul ((measurable_pi_apply k).comp measurable_fst)))
        exact (hrho.mul hprod).ennreal_ofReal
      rw [lintegral_lintegral_swap hmeas_swap.aemeasurable]
      have hfac_ne_top : ((Nat.factorial n : ℝ≥0∞))⁻¹ ≠ ⊤ := by simp [Nat.factorial_ne_zero n]
      rw [← lintegral_const_mul' _ _ hfac_ne_top]
      rfl
    · -- Part B: Poisson-jump `u i` cancels `1 / u i` in `logIntensity a c`
      cases n with
      | zero => simp [B]
      | succ m =>
        dsimp only [B]
        set μm : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => (logIntensity a c : Measure ℝ))
        have hcoord : ∀ i : Fin (m + 1),
            ∫⁻ u : Fin (m + 1) → ℝ,
              ENNReal.ofReal (u i * dickmanRho ((x - ∑ k : Fin (m + 1), u k) / a) *
                ∏ k : Fin (m + 1), Real.exp (θ * u k)) ∂μn =
            ∫⁻ v in Set.Ioc a c,
              ENNReal.ofReal (Real.exp (θ * v)) *
                ∫⁻ w : Fin m → ℝ,
                  ENNReal.ofReal (dickmanRho (((x - v) - ∑ k : Fin m, w k) / a) *
                    ∏ k : Fin m, Real.exp (θ * w k)) ∂μm := by
          intro i
          rw [lintegral_pi_finSuccAbove (logIntensity a c : Measure ℝ) i _ (hmeas2 i)]
          have houter_rw : ∀ f : ℝ → ℝ≥0∞,
              (∫⁻ v, f v ∂(logIntensity a c : Measure ℝ)) =
              ∫⁻ v, f v ∂((volume.restrict (Set.Ioc a c)).withDensity (fun u => ENNReal.ofReal (1 / u))) := by
            intro f; rw [logIntensity_toMeasure ha]
          change (∫⁻ v : ℝ,
              (∫⁻ w : Fin m → ℝ,
                ENNReal.ofReal (Fin.insertNth (α := fun _ => ℝ) i v w i *
                  dickmanRho ((x - ∑ k : Fin (m + 1), Fin.insertNth (α := fun _ => ℝ) i v w k) / a) *
                  ∏ k : Fin (m + 1), Real.exp (θ * Fin.insertNth (α := fun _ => ℝ) i v w k)) ∂μm)
              ∂(logIntensity a c : Measure ℝ)) = _
          rw [houter_rw]
          have hinv_m : Measurable (fun v : ℝ => ENNReal.ofReal (1 / v)) :=
            (measurable_const.div measurable_id).ennreal_ofReal
          have houter_m : Measurable (fun v : ℝ =>
              ∫⁻ w : Fin m → ℝ,
                ENNReal.ofReal (Fin.insertNth (α := fun _ => ℝ) i v w i *
                  dickmanRho ((x - ∑ k : Fin (m + 1), Fin.insertNth (α := fun _ => ℝ) i v w k) / a) *
                  ∏ k : Fin (m + 1), Real.exp (θ * Fin.insertNth (α := fun _ => ℝ) i v w k)) ∂μm) := by
            have hjoint : Measurable (fun p : ℝ × (Fin m → ℝ) =>
                ENNReal.ofReal (p.1 *
                  dickmanRho (((x - p.1) - ∑ k : Fin m, p.2 k) / a) *
                  (Real.exp (θ * p.1) * ∏ k : Fin m, Real.exp (θ * p.2 k)))) := by
              have hsum : Measurable (fun p : ℝ × (Fin m → ℝ) => ∑ k : Fin m, p.2 k) :=
                Finset.measurable_sum Finset.univ (fun k _ => (measurable_pi_apply k).comp measurable_snd)
              have hrho : Measurable (fun p : ℝ × (Fin m → ℝ) =>
                  dickmanRho (((x - p.1) - ∑ k : Fin m, p.2 k) / a)) :=
                dickmanRho_measurable.comp (((measurable_const.sub measurable_fst).sub hsum).div_const a)
              have hexp1 : Measurable (fun p : ℝ × (Fin m → ℝ) => Real.exp (θ * p.1)) :=
                Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)
              have hprod : Measurable (fun p : ℝ × (Fin m → ℝ) => ∏ k : Fin m, Real.exp (θ * p.2 k)) :=
                Finset.measurable_prod Finset.univ (fun k _ =>
                  Real.continuous_exp.measurable.comp (measurable_const.mul ((measurable_pi_apply k).comp measurable_snd)))
              exact (((measurable_fst.mul hrho).mul (hexp1.mul hprod))).ennreal_ofReal
            have heq_fn : (fun v : ℝ =>
                ∫⁻ w : Fin m → ℝ,
                  ENNReal.ofReal (Fin.insertNth (α := fun _ => ℝ) i v w i *
                    dickmanRho ((x - ∑ k : Fin (m + 1), Fin.insertNth (α := fun _ => ℝ) i v w k) / a) *
                    ∏ k : Fin (m + 1), Real.exp (θ * Fin.insertNth (α := fun _ => ℝ) i v w k)) ∂μm) =
                (fun v : ℝ =>
                  ∫⁻ w : Fin m → ℝ,
                    ENNReal.ofReal (v *
                      dickmanRho (((x - v) - ∑ k : Fin m, w k) / a) *
                      (Real.exp (θ * v) * ∏ k : Fin m, Real.exp (θ * w k))) ∂μm) := by
              funext v
              refine lintegral_congr (fun w => ?_)
              simp only [Fin.insertNth_apply_same, Fin.sum_univ_succAbove _ i,
                Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_succAbove]
              congr 2; ring_nf
            rw [heq_fn]
            exact Measurable.lintegral_prod_right hjoint
          rw [lintegral_withDensity_eq_lintegral_mul _ hinv_m houter_m]
          refine setLIntegral_congr_fun measurableSet_Ioc (fun v hv => ?_)
          have hv_pos : 0 < v := ha.trans hv.1
          simp only [Pi.mul_apply]
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr (fun w => ?_)
          simp only [Fin.insertNth_apply_same, Fin.sum_univ_succAbove _ i,
            Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_succAbove]
          have hprod_nn : 0 ≤ ∏ k : Fin m, Real.exp (θ * w k) :=
            Finset.prod_nonneg (fun k _ => Real.exp_nonneg _)
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
          congr 1
          have hsub : x - (v + ∑ k : Fin m, w k) = (x - v) - ∑ k : Fin m, w k := by ring
          rw [hsub]
          field_simp [hv_pos.ne']
        simp_rw [hcoord]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc]
        have hfac : ((Nat.factorial (m + 1) : ℝ≥0∞))⁻¹ * ((m + 1 : ℕ) : ℝ≥0∞) =
            ((Nat.factorial m : ℝ≥0∞))⁻¹ := by
          rw [Nat.factorial_succ, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)),
            mul_comm (((m + 1 : ℕ) : ℝ≥0∞)⁻¹), mul_assoc,
            ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
        rw [hfac]
        have hfac_ne_top : ((Nat.factorial m : ℝ≥0∞))⁻¹ ≠ ⊤ := by simp [Nat.factorial_ne_zero m]
        rw [← lintegral_const_mul' _ _ hfac_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioc (fun v _ => ?_)
        unfold kind0DensityTerm
        ring
  simp_rw [hterm_eq]
  rw [ENNReal.tsum_add]
  congr 1
  · rw [← lintegral_tsum (fun n => (measurable_kind0DensityTerm a c θ n).aemeasurable)]
  · have hB_split : ∀ f : ℕ → ℝ≥0∞, (∑' n : ℕ, f n) = f 0 + ∑' m : ℕ, f (m + 1) := by
      intro f
      rw [tsum_eq_iSup_sum, tsum_eq_iSup_sum, ENNReal.add_iSup]
      apply le_antisymm
      · refine iSup_le (fun s => ?_)
        set k := s.sup id + 1
        have hs : s ⊆ Finset.range k := fun x hx =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))
        calc ∑ i ∈ s, f i ≤ ∑ i ∈ Finset.range k, f i := Finset.sum_le_sum_of_subset hs
          _ = f 0 + ∑ i ∈ Finset.range (k - 1), f (i + 1) := by
              cases k with
              | zero => simp
              | succ m => rw [Finset.sum_range_succ', add_comm]; simp
          _ ≤ ⨆ t : Finset ℕ, (f 0 + ∑ i ∈ t, f (i + 1)) :=
              le_iSup (fun t : Finset ℕ => f 0 + ∑ i ∈ t, f (i + 1)) (Finset.range (k - 1))
      · refine iSup_le (fun t => ?_)
        have hdisj : Disjoint ({0} : Finset ℕ) (t.map ⟨Nat.succ, Nat.succ_injective⟩) := by
          simp
        calc f 0 + ∑ i ∈ t, f (i + 1)
            = ∑ i ∈ ({0} : Finset ℕ) ∪ t.map ⟨Nat.succ, Nat.succ_injective⟩, f i := by
                rw [Finset.sum_union hdisj, Finset.sum_singleton, Finset.sum_map]
                rfl
          _ ≤ ⨆ s : Finset ℕ, ∑ i ∈ s, f i :=
                le_iSup (fun s : Finset ℕ => ∑ i ∈ s, f i) _
    rw [hB_split B]
    have hB0 : B 0 = 0 := rfl
    rw [hB0, zero_add]
    dsimp only [B]
    rw [← lintegral_tsum (f := fun m v => ENNReal.ofReal (Real.exp (θ * v)) * kind0DensityTerm a c θ m (x - v)) (fun m =>
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).ennreal_ofReal.mul
        ((measurable_kind0DensityTerm a c θ m).comp (measurable_const.sub measurable_id))).aemeasurable)]
    refine setLIntegral_congr_fun measurableSet_Ioc (fun v _ => ?_)
    rw [← ENNReal.tsum_mul_left]

/-- Exact real-valued Volterra integral equation for `kind0Density`. -/
theorem kind0Density_volterra {a c θ x : ℝ} (ha : 0 < a) (hac : a ≤ c) (hx : 0 < x) :
    x * kind0Density a c θ x =
      (∫ y in Set.Ioc (x - a) x, kind0Density a c θ y) +
      (∫ u in Set.Ioc a c, Real.exp (θ * u) * kind0Density a c θ (x - u)) := by
  have h := congrArg ENNReal.toReal (kind0DensityENN_volterra (θ := θ) ha hac hx)
  set M : ℝ := Real.exp (Real.exp (max 0 θ * c) * ((c - a) / a))
  have hA_int : IntegrableOn (kind0Density a c θ) (Set.Ioc (x - a) x) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (x - a) x)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    refine Integrable.of_bound (measurable_kind0Density a c θ).aestronglyMeasurable M ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (kind0Density_nonneg a c θ y)]
    exact kind0Density_le_bound ha hac y
  have hB_int : IntegrableOn (fun u : ℝ => Real.exp (θ * u) * kind0Density a c θ (x - u)) (Set.Ioc a c) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc a c)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    refine Integrable.of_bound
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
        ((measurable_kind0Density a c θ).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      (Real.exp (max 0 θ * c) * M) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (kind0Density_nonneg a c θ _))]
    have hu_pos : 0 < u := ha.trans hu.1
    refine mul_le_mul ?_ (kind0Density_le_bound ha hac _) (kind0Density_nonneg _ _ _ _) (Real.exp_nonneg _)
    apply Real.exp_le_exp.mpr
    calc θ * u ≤ max 0 θ * u := mul_le_mul_of_nonneg_right (le_max_right 0 θ) hu_pos.le
      _ ≤ max 0 θ * c := mul_le_mul_of_nonneg_left hu.2 (le_max_left 0 θ)
  have hA_eq : ∫⁻ y in Set.Ioc (x - a) x, kind0DensityENN a c θ y =
      ENNReal.ofReal (∫ y in Set.Ioc (x - a) x, kind0Density a c θ y) := by
    rw [ofReal_integral_eq_lintegral_ofReal hA_int (ae_of_all _ (fun y => kind0Density_nonneg a c θ y))]
    refine setLIntegral_congr_fun measurableSet_Ioc (fun y _ => ?_)
    exact (ENNReal.ofReal_toReal (kind0DensityENN_ne_top ha hac y)).symm
  have hB_eq : ∫⁻ u in Set.Ioc a c, ENNReal.ofReal (Real.exp (θ * u)) * kind0DensityENN a c θ (x - u) =
      ENNReal.ofReal (∫ u in Set.Ioc a c, Real.exp (θ * u) * kind0Density a c θ (x - u)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hB_int
      (ae_of_all _ (fun u => mul_nonneg (Real.exp_nonneg _) (kind0Density_nonneg a c θ _)))]
    refine setLIntegral_congr_fun measurableSet_Ioc (fun u _ => ?_)
    unfold kind0Density
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_toReal (kind0DensityENN_ne_top ha hac _)]
  rw [hA_eq, hB_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hx.le,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (integral_nonneg (fun y => kind0Density_nonneg a c θ y)),
    ENNReal.toReal_ofReal (integral_nonneg (fun u => mul_nonneg (Real.exp_nonneg _) (kind0Density_nonneg a c θ _)))] at h
  exact h

/-- The Volterra operator `T` whose fixed point is `kind0Density a c θ`. -/
noncomputable def volterraOp (a c θ : ℝ) (P : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((∫ y in Set.Ioc (x - a) x, P y) + (∫ u in Set.Ioc a c, Real.exp (θ * u) * P (x - u))) / x

private lemma integral_exp_Ioc {α p q : ℝ} (hα : α ≠ 0) (hpq : p ≤ q) :
    ∫ u in Set.Ioc p q, Real.exp (α * u) = (Real.exp (α * q) - Real.exp (α * p)) / α := by
  rw [← intervalIntegral.integral_of_le hpq]
  have hderiv : ∀ u ∈ Set.uIcc p q,
      HasDerivAt (fun t : ℝ => Real.exp (α * t) / α) (Real.exp (α * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => α * t) α u := by simpa using (hasDerivAt_id u).const_mul α
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (α * t)) (Real.exp (α * u) * α) u :=
      (Real.hasDerivAt_exp (α * u)).comp u h1
    have h3 := h2.div_const α
    simpa [mul_div_cancel_right₀ _ hα] using h3
  have hint : IntervalIntegrable (fun u : ℝ => Real.exp (α * u)) volume p q :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable p q
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Weighted `sSup` Volterra contraction theorem: if a candidate `P` agrees with `kind0Density` on
`(-∞, a]` and has residual `exp(-L * x) * |volterraOp a c θ P x - P x| ≤ ε` on `(a, X]` with
contraction factor `q < 1`, then `|kind0Density a c θ x - P x| ≤ (ε / (1 - q)) * exp(L * x)`
for all `x ≤ X`. -/
theorem volterra_contraction_enclosure {a c θ L q ε X : ℝ}
    (ha : 0 < a) (hac : a ≤ c) (hL_pos : 0 < L) (hθL : θ < L)
    (hq_lt : q < 1) (hε : 0 ≤ ε)
    (hq_bound : ((1 - Real.exp (-L * a)) / L +
      (Real.exp ((θ - L) * a) - Real.exp ((θ - L) * c)) / (L - θ)) / a ≤ q)
    (P : ℝ → ℝ) (hP_meas : Measurable P)
    (hP_nonpos : ∀ x ≤ 0, P x = 0)
    (hP_low : ∀ x, 0 < x → x ≤ a → P x = 1)
    (hP_bdd : ∃ C : ℝ, ∀ x ∈ Set.Ioc 0 X, |P x| ≤ C)
    (hres : ∀ x ∈ Set.Ioc a X, Real.exp (-L * x) * |volterraOp a c θ P x - P x| ≤ ε) :
    ∀ x ≤ X, |kind0Density a c θ x - P x| ≤ (ε / (1 - q)) * Real.exp (L * x) := by
  set S : Set ℝ := (fun x : ℝ => Real.exp (-L * x) * |kind0Density a c θ x - P x|) '' Set.Ioc 0 X
  have hS_bdd : BddAbove S := by
    rcases hP_bdd with ⟨C, hC⟩
    set M0 : ℝ := Real.exp (Real.exp (max 0 θ * c) * ((c - a) / a))
    refine ⟨max 0 (M0 + C), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hexp_le : Real.exp (-L * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
    have habs : |kind0Density a c θ x - P x| ≤ M0 + C := by
      calc |kind0Density a c θ x - P x|
          ≤ |kind0Density a c θ x| + |P x| := abs_sub _ _
        _ = kind0Density a c θ x + |P x| := by rw [abs_of_nonneg (kind0Density_nonneg _ _ _ _)]
        _ ≤ M0 + C := add_le_add (kind0Density_le_bound ha hac x) (hC x hx)
    calc Real.exp (-L * x) * |kind0Density a c θ x - P x|
        ≤ 1 * (M0 + C) := mul_le_mul hexp_le habs (abs_nonneg _) zero_le_one
      _ = M0 + C := one_mul _
      _ ≤ max 0 (M0 + C) := le_max_right _ _
  set M : ℝ := max 0 (sSup S)
  have hM_nn : 0 ≤ M := le_max_left _ _
  have hdiff_le_M : ∀ y ≤ X, |kind0Density a c θ y - P y| ≤ M * Real.exp (L * y) := by
    intro y hy
    by_cases hy0 : y ≤ 0
    · rw [kind0Density_of_nonpos ha hy0, hP_nonpos y hy0, sub_self, abs_zero]
      exact mul_nonneg hM_nn (Real.exp_nonneg _)
    · push Not at hy0
      have hmem : Real.exp (-L * y) * |kind0Density a c θ y - P y| ∈ S := ⟨y, ⟨hy0, hy⟩, rfl⟩
      have hle : Real.exp (-L * y) * |kind0Density a c θ y - P y| ≤ M :=
        (le_csSup hS_bdd hmem).trans (le_max_right _ _)
      have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (L * y))
      have hcancel : Real.exp (L * y) * (Real.exp (-L * y) * |kind0Density a c θ y - P y|) =
          |kind0Density a c θ y - P y| := by
        rw [← mul_assoc, ← Real.exp_add]
        have : L * y + -L * y = 0 := by ring
        rw [this, Real.exp_zero, one_mul]
      linarith
  have hstep : ∀ x ∈ Set.Ioc 0 X, Real.exp (-L * x) * |kind0Density a c θ x - P x| ≤ q * M + ε := by
    intro x hx
    by_cases hxa : x ≤ a
    · rw [kind0Density_eq_one_of_Ioc ha hx.1 hxa, hP_low x hx.1 hxa, sub_self, abs_zero, mul_zero]
      have hq_nn : 0 ≤ q := by
        have h1 : 0 ≤ (1 - Real.exp (-L * a)) / L :=
          div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) hL_pos.le
        have h2 : 0 ≤ (Real.exp ((θ - L) * a) - Real.exp ((θ - L) * c)) / (L - θ) :=
          div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))) (by linarith)
        exact le_trans (div_nonneg (add_nonneg h1 h2) ha.le) hq_bound
      nlinarith
    · push Not at hxa
      have hx_pos : 0 < x := hx.1
      have hfv : kind0Density a c θ x = volterraOp a c θ (kind0Density a c θ) x := by
        unfold volterraOp
        rw [← kind0Density_volterra ha hac hx_pos, mul_div_cancel_left₀ _ hx_pos.ne']
      have htri : |kind0Density a c θ x - P x| ≤
          |volterraOp a c θ (kind0Density a c θ) x - volterraOp a c θ P x| +
          |volterraOp a c θ P x - P x| := by
        rw [hfv]
        exact abs_sub_le _ _ _
      -- Bound `|volterraOp f x - volterraOp P x|` using `hdiff_le_M`
      have hI1_int : IntegrableOn (fun y => kind0Density a c θ y) (Set.Ioc (x - a) x) := by
        have : IsFiniteMeasure (volume.restrict (Set.Ioc (x - a) x)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
        refine Integrable.of_bound (measurable_kind0Density a c θ).aestronglyMeasurable
          (Real.exp (Real.exp (max 0 θ * c) * ((c - a) / a))) ?_
        filter_upwards with y
        rw [Real.norm_of_nonneg (kind0Density_nonneg _ _ _ _)]
        exact kind0Density_le_bound ha hac y
      have hP_bdd_all : ∃ C0 : ℝ, ∀ y ≤ X, |P y| ≤ C0 := by
        rcases hP_bdd with ⟨C, hC⟩
        refine ⟨max 0 C, fun y hy => ?_⟩
        by_cases hy0 : y ≤ 0
        · rw [hP_nonpos y hy0, abs_zero]; exact le_max_left _ _
        · exact (hC y ⟨lt_of_not_ge hy0, hy⟩).trans (le_max_right _ _)
      rcases hP_bdd_all with ⟨C0, hC0⟩
      have hP1_int : IntegrableOn P (Set.Ioc (x - a) x) := by
        have : IsFiniteMeasure (volume.restrict (Set.Ioc (x - a) x)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
        refine Integrable.of_bound hP_meas.aestronglyMeasurable C0 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        exact hC0 y (hy.2.trans hx.2)
      have hI2_int : IntegrableOn (fun u => Real.exp (θ * u) * kind0Density a c θ (x - u)) (Set.Ioc a c) := by
        have : IsFiniteMeasure (volume.restrict (Set.Ioc a c)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
        refine Integrable.of_bound
          ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
            ((measurable_kind0Density a c θ).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
          (Real.exp (max 0 θ * c) * Real.exp (Real.exp (max 0 θ * c) * ((c - a) / a))) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (kind0Density_nonneg _ _ _ _))]
        refine mul_le_mul (Real.exp_le_exp.mpr ?_) (kind0Density_le_bound ha hac _) (kind0Density_nonneg _ _ _ _) (Real.exp_nonneg _)
        have hu_pos : 0 < u := ha.trans hu.1
        calc θ * u ≤ max 0 θ * u := mul_le_mul_of_nonneg_right (le_max_right 0 θ) hu_pos.le
          _ ≤ max 0 θ * c := mul_le_mul_of_nonneg_left hu.2 (le_max_left 0 θ)
      have hP2_int : IntegrableOn (fun u => Real.exp (θ * u) * P (x - u)) (Set.Ioc a c) := by
        have : IsFiniteMeasure (volume.restrict (Set.Ioc a c)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
        refine Integrable.of_bound
          ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
            (hP_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
          (Real.exp (max 0 θ * c) * C0) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
        have hu_pos : 0 < u := ha.trans hu.1
        refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hC0 (x - u) (by linarith [hx.2])) (abs_nonneg _) (Real.exp_nonneg _)
        calc θ * u ≤ max 0 θ * u := mul_le_mul_of_nonneg_right (le_max_right 0 θ) hu_pos.le
          _ ≤ max 0 θ * c := mul_le_mul_of_nonneg_left hu.2 (le_max_left 0 θ)
      have hterm1 : |(∫ y in Set.Ioc (x - a) x, kind0Density a c θ y) - (∫ y in Set.Ioc (x - a) x, P y)| ≤
          M * Real.exp (L * x) * ((1 - Real.exp (-L * a)) / L) := by
        rw [← integral_sub hI1_int hP1_int]
        have hint_rhs : IntegrableOn (fun y => M * Real.exp (L * y)) (Set.Ioc (x - a) x) :=
          (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).integrableOn_Ioc
        calc |∫ y in Set.Ioc (x - a) x, (kind0Density a c θ y - P y)|
            ≤ ∫ y in Set.Ioc (x - a) x, |kind0Density a c θ y - P y| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ y in Set.Ioc (x - a) x, M * Real.exp (L * y) := by
              refine setIntegral_mono_on (hI1_int.sub hP1_int).abs hint_rhs measurableSet_Ioc (fun y hy => ?_)
              exact hdiff_le_M y (hy.2.trans hx.2)
          _ = M * ∫ y in Set.Ioc (x - a) x, Real.exp (L * y) := integral_const_mul _ _
          _ = M * ((Real.exp (L * x) - Real.exp (L * (x - a))) / L) := by
              rw [integral_exp_Ioc hL_pos.ne' (by linarith)]
          _ = M * Real.exp (L * x) * ((1 - Real.exp (-L * a)) / L) := by
              have hexp_sub : Real.exp (L * (x - a)) = Real.exp (L * x) * Real.exp (-L * a) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [hexp_sub]; ring
      have hterm2 : |(∫ u in Set.Ioc a c, Real.exp (θ * u) * kind0Density a c θ (x - u)) -
            (∫ u in Set.Ioc a c, Real.exp (θ * u) * P (x - u))| ≤
          M * Real.exp (L * x) * ((Real.exp ((θ - L) * a) - Real.exp ((θ - L) * c)) / (L - θ)) := by
        rw [← integral_sub hI2_int hP2_int]
        have hint_rhs : IntegrableOn (fun u => M * Real.exp (L * x) * Real.exp ((θ - L) * u)) (Set.Ioc a c) :=
          (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).integrableOn_Ioc
        calc |∫ u in Set.Ioc a c, (Real.exp (θ * u) * kind0Density a c θ (x - u) -
                Real.exp (θ * u) * P (x - u))|
            ≤ ∫ u in Set.Ioc a c, |Real.exp (θ * u) * kind0Density a c θ (x - u) -
                Real.exp (θ * u) * P (x - u)| := abs_integral_le_integral_abs
          _ ≤ ∫ u in Set.Ioc a c, M * Real.exp (L * x) * Real.exp ((θ - L) * u) := by
              refine setIntegral_mono_on (hI2_int.sub hP2_int).abs hint_rhs measurableSet_Ioc (fun u hu => ?_)
              rw [← mul_sub, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
              have hu_pos : 0 < u := ha.trans hu.1
              have hd := hdiff_le_M (x - u) (by linarith [hx.2])
              calc Real.exp (θ * u) * |kind0Density a c θ (x - u) - P (x - u)|
                  ≤ Real.exp (θ * u) * (M * Real.exp (L * (x - u))) :=
                    mul_le_mul_of_nonneg_left hd (Real.exp_nonneg _)
                _ = M * Real.exp (L * x) * Real.exp ((θ - L) * u) := by
                    rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
                    congr 2; ring
          _ = M * Real.exp (L * x) * ∫ u in Set.Ioc a c, Real.exp ((θ - L) * u) := integral_const_mul _ _
          _ = M * Real.exp (L * x) * ((Real.exp ((θ - L) * c) - Real.exp ((θ - L) * a)) / (θ - L)) := by
              rw [integral_exp_Ioc (by linarith) hac]
          _ = M * Real.exp (L * x) * ((Real.exp ((θ - L) * a) - Real.exp ((θ - L) * c)) / (L - θ)) := by
              congr 1
              have hne1 : θ - L ≠ 0 := by linarith
              have hne2 : L - θ ≠ 0 := by linarith
              field_simp [hne1, hne2]; ring
      have hv_diff : |volterraOp a c θ (kind0Density a c θ) x - volterraOp a c θ P x| ≤
          q * M * Real.exp (L * x) := by
        unfold volterraOp
        rw [← sub_div, abs_div, abs_of_pos hx_pos, div_le_iff₀ hx_pos]
        have hsum_abs : |((∫ y in Set.Ioc (x - a) x, kind0Density a c θ y) +
              (∫ u in Set.Ioc a c, Real.exp (θ * u) * kind0Density a c θ (x - u))) -
            ((∫ y in Set.Ioc (x - a) x, P y) +
              (∫ u in Set.Ioc a c, Real.exp (θ * u) * P (x - u)))| ≤
            M * Real.exp (L * x) * (((1 - Real.exp (-L * a)) / L) +
              ((Real.exp ((θ - L) * a) - Real.exp ((θ - L) * c)) / (L - θ))) := by
          have heq : ((∫ y in Set.Ioc (x - a) x, kind0Density a c θ y) +
                (∫ u in Set.Ioc a c, Real.exp (θ * u) * kind0Density a c θ (x - u))) -
              ((∫ y in Set.Ioc (x - a) x, P y) +
                (∫ u in Set.Ioc a c, Real.exp (θ * u) * P (x - u))) =
              ((∫ y in Set.Ioc (x - a) x, kind0Density a c θ y) - (∫ y in Set.Ioc (x - a) x, P y)) +
              ((∫ u in Set.Ioc a c, Real.exp (θ * u) * kind0Density a c θ (x - u)) -
                (∫ u in Set.Ioc a c, Real.exp (θ * u) * P (x - u))) := by ring
          rw [heq]
          calc _ ≤ _ + _ := abs_add_le _ _
            _ ≤ _ + _ := add_le_add hterm1 hterm2
            _ = _ := by ring
        have hq_mul : ((1 - Real.exp (-L * a)) / L +
            (Real.exp ((θ - L) * a) - Real.exp ((θ - L) * c)) / (L - θ)) ≤ q * x := by
          have h1 := (div_le_iff₀ ha).mp hq_bound
          have hq_nn : 0 ≤ q := by
            have hpos1 : 0 ≤ (1 - Real.exp (-L * a)) / L :=
              div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) hL_pos.le
            have hpos2 : 0 ≤ (Real.exp ((θ - L) * a) - Real.exp ((θ - L) * c)) / (L - θ) :=
              div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))) (by linarith)
            exact le_trans (div_nonneg (add_nonneg hpos1 hpos2) ha.le) hq_bound
          nlinarith
        calc _ ≤ M * Real.exp (L * x) * (((1 - Real.exp (-L * a)) / L) +
                ((Real.exp ((θ - L) * a) - Real.exp ((θ - L) * c)) / (L - θ))) := hsum_abs
          _ ≤ M * Real.exp (L * x) * (q * x) :=
              mul_le_mul_of_nonneg_left hq_mul (mul_nonneg hM_nn (Real.exp_nonneg _))
          _ = q * M * Real.exp (L * x) * x := by ring
      have hres_x := hres x ⟨hxa, hx.2⟩
      calc Real.exp (-L * x) * |kind0Density a c θ x - P x|
          ≤ Real.exp (-L * x) * (|volterraOp a c θ (kind0Density a c θ) x - volterraOp a c θ P x| +
              |volterraOp a c θ P x - P x|) :=
            mul_le_mul_of_nonneg_left htri (Real.exp_nonneg _)
        _ = Real.exp (-L * x) * |volterraOp a c θ (kind0Density a c θ) x - volterraOp a c θ P x| +
            Real.exp (-L * x) * |volterraOp a c θ P x - P x| := mul_add _ _ _
        _ ≤ Real.exp (-L * x) * (q * M * Real.exp (L * x)) + ε :=
            add_le_add (mul_le_mul_of_nonneg_left hv_diff (Real.exp_nonneg _)) hres_x
        _ = q * M + ε := by
            have hcancel : Real.exp (-L * x) * (q * M * Real.exp (L * x)) = q * M := by
              rw [mul_comm (q * M), ← mul_assoc, ← Real.exp_add]
              have : -L * x + L * x = 0 := by ring
              rw [this, Real.exp_zero, one_mul]
            rw [hcancel]
  have hM_le : M ≤ q * M + ε := by
    by_cases hne : S.Nonempty
    · have hsSup_le : sSup S ≤ q * M + ε := by
        refine csSup_le hne ?_
        rintro _ ⟨x, hx, rfl⟩
        exact hstep x hx
      have h0_le : 0 ≤ q * M + ε := by
        have hq_nn : 0 ≤ q := by
          have h1 : 0 ≤ (1 - Real.exp (-L * a)) / L :=
            div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) hL_pos.le
          have h2 : 0 ≤ (Real.exp ((θ - L) * a) - Real.exp ((θ - L) * c)) / (L - θ) :=
            div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))) (by linarith)
          exact le_trans (div_nonneg (add_nonneg h1 h2) ha.le) hq_bound
        nlinarith
      exact max_le h0_le hsSup_le
    · have hS_empty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have hM0 : M = 0 := by simp [M, hS_empty]
      rw [hM0]; linarith
  have hM_bound : M ≤ ε / (1 - q) := by
    rw [le_div_iff₀ (by linarith : 0 < 1 - q)]
    linarith
  intro x hx
  exact (hdiff_le_M x hx).trans (mul_le_mul_of_nonneg_right hM_bound (Real.exp_nonneg _))

end VolterraEquation

section Kind0MarkedDensity

/-- The exact 1D marked density for `kind0Weight1`: convolution of `exp(θ * u) / u` on `(a, b]`
with `kind0Density a c θ`. -/
noncomputable def kind0MarkedDensity (a b c θ : ℝ) (x : ℝ) : ℝ :=
  ∫ u in Set.Ioc a b, (Real.exp (θ * u) / u) * kind0Density a c θ (x - u)

lemma kind0MarkedDensity_nonneg {a b c θ : ℝ} (ha : 0 < a) (x : ℝ) :
    0 ≤ kind0MarkedDensity a b c θ x := by
  unfold kind0MarkedDensity
  refine setIntegral_nonneg measurableSet_Ioc (fun u hu => ?_)
  have hu_pos : 0 < u := ha.trans hu.1
  exact mul_nonneg (div_nonneg (Real.exp_nonneg _) hu_pos.le) (kind0Density_nonneg _ _ _ _)

lemma kind0MarkedDensity_eq_zero_of_le {a b c θ : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ≤ a) :
    kind0MarkedDensity a b c θ x = 0 := by
  unfold kind0MarkedDensity
  refine setIntegral_eq_zero_of_forall_eq_zero (fun u hu => ?_)
  rw [kind0Density_of_nonpos ha (by linarith [hu.1]), mul_zero]

private lemma kind0MarkedDensity_integrand_integrableOn {a b c θ : ℝ}
    (ha : 0 < a) (hac : a ≤ c) (x : ℝ) :
    IntegrableOn (fun u : ℝ => (Real.exp (θ * u) / u) * kind0Density a c θ (x - u)) (Set.Ioc a b) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  refine Integrable.of_bound
    (((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).div measurable_id).mul
      ((measurable_kind0Density a c θ).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    ((Real.exp (max 0 θ * b) / a) * Real.exp (Real.exp (max 0 θ * c) * ((c - a) / a))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hu_pos : 0 < u := ha.trans hu.1
  rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (Real.exp_nonneg _) hu_pos.le) (kind0Density_nonneg _ _ _ _))]
  refine mul_le_mul ?_ (kind0Density_le_bound ha hac _) (kind0Density_nonneg _ _ _ _) (by positivity)
  have hexp_le : Real.exp (θ * u) ≤ Real.exp (max 0 θ * b) := by
    apply Real.exp_le_exp.mpr
    calc θ * u ≤ max 0 θ * u := mul_le_mul_of_nonneg_right (le_max_right 0 θ) hu_pos.le
      _ ≤ max 0 θ * b := mul_le_mul_of_nonneg_left hu.2 (le_max_left 0 θ)
  exact div_le_div₀ (Real.exp_nonneg _) hexp_le ha hu.1.le

private lemma kind0MarkedDensity_ofReal_eq {a b c θ : ℝ} (ha : 0 < a) (hac : a ≤ c) (x : ℝ) :
    ∫⁻ u in Set.Ioc a b, ENNReal.ofReal (Real.exp (θ * u) / u) * kind0DensityENN a c θ (x - u) =
      ENNReal.ofReal (kind0MarkedDensity a b c θ x) := by
  have hint_u := kind0MarkedDensity_integrand_integrableOn (b := b) (θ := θ) ha hac x
  unfold kind0MarkedDensity
  rw [ofReal_integral_eq_lintegral_ofReal hint_u (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu_pos : 0 < u := ha.trans hu.1
    exact mul_nonneg (div_nonneg (Real.exp_nonneg _) hu_pos.le) (kind0Density_nonneg _ _ _ _))]
  refine setLIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
  have hu_pos : 0 < u := ha.trans hu.1
  unfold kind0Density
  rw [ENNReal.ofReal_mul (div_nonneg (Real.exp_nonneg _) hu_pos.le),
    ENNReal.ofReal_toReal (kind0DensityENN_ne_top ha hac _)]

private lemma measurable_kind0MarkedDensity {a b c θ : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    Measurable (kind0MarkedDensity a b c θ) := by
  have hmeas_xu : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (Real.exp (θ * p.2) / p.2) * kind0DensityENN a c θ (p.1 - p.2)) :=
    (((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd)).div measurable_snd).ennreal_ofReal).mul
      ((measurable_kind0DensityENN a c θ).comp (measurable_fst.sub measurable_snd))
  have h1 : Measurable (fun x : ℝ =>
      (∫⁻ u in Set.Ioc a b, ENNReal.ofReal (Real.exp (θ * u) / u) * kind0DensityENN a c θ (x - u)).toReal) :=
    (Measurable.lintegral_prod_right hmeas_xu).ennreal_toReal
  have heq : (fun x : ℝ =>
      (∫⁻ u in Set.Ioc a b, ENNReal.ofReal (Real.exp (θ * u) / u) * kind0DensityENN a c θ (x - u)).toReal) =
      kind0MarkedDensity a b c θ := by
    funext x
    rw [kind0MarkedDensity_ofReal_eq ha hac x, ENNReal.toReal_ofReal (kind0MarkedDensity_nonneg ha x)]
  rwa [← heq]

private lemma integrableOn_kind0MarkedDensity {a b c θ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hac : a ≤ c)
    (l r : ℝ) : IntegrableOn (kind0MarkedDensity a b c θ) (Set.Ico l r) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ico l r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ico_lt_top⟩
  set B_u : ℝ := (Real.exp (max 0 θ * b) / a) * Real.exp (Real.exp (max 0 θ * c) * ((c - a) / a))
  refine Integrable.of_bound (measurable_kind0MarkedDensity (b := b) ha hac).aestronglyMeasurable (B_u * (b - a)) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (kind0MarkedDensity_nonneg ha x)]
  unfold kind0MarkedDensity
  have hint_u := kind0MarkedDensity_integrand_integrableOn (b := b) (θ := θ) ha hac x
  calc ∫ u in Set.Ioc a b, (Real.exp (θ * u) / u) * kind0Density a c θ (x - u)
      ≤ ∫ _ in Set.Ioc a b, B_u := by
        refine setIntegral_mono_on hint_u (integrableOn_const (by simp)) measurableSet_Ioc (fun u hu => ?_)
        have hu_pos : 0 < u := ha.trans hu.1
        refine mul_le_mul ?_ (kind0Density_le_bound ha hac _) (kind0Density_nonneg _ _ _ _) (by positivity)
        have hexp_le : Real.exp (θ * u) ≤ Real.exp (max 0 θ * b) := by
          apply Real.exp_le_exp.mpr
          calc θ * u ≤ max 0 θ * u := mul_le_mul_of_nonneg_right (le_max_right 0 θ) hu_pos.le
            _ ≤ max 0 θ * b := mul_le_mul_of_nonneg_left hu.2 (le_max_left 0 θ)
        exact div_le_div₀ (Real.exp_nonneg _) hexp_le ha hu.1.le
    _ = B_u * (b - a) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab, mul_comm]

/-- Exact 1D cell-integral formula for `kind0Weight1` via `finitePoissonLaw_mecke_one` and
`lintegral_kind0_eq_lintegral_density`. -/
theorem kind0Weight1_eq_integral_density {a b c θ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ (trialLargestCap : ℝ)) (n : ℕ) :
    kind0Weight1 a b c θ n =
      ∫ x in Set.Ico ((n : ℝ) * (trialMesh : ℝ)) (((n : ℝ) + 1) * (trialMesh : ℝ)),
        kind0MarkedDensity a b c θ x := by
  unfold kind0Weight1
  have hac : a ≤ c := hab.trans hbc
  have hc0 : 0 < c := ha.trans_le hac
  set I : Set ℝ := Set.Ico ((n : ℝ) * (trialMesh : ℝ)) (((n : ℝ) + 1) * (trialMesh : ℝ))
  have hcell : ∀ X : FiniteMeasure ℝ,
      trialCellIndex X = n ↔ (X.mass : ℝ) ∈ I := by
    intro X
    unfold trialCellIndex
    have hh : (0 : ℝ) < (trialMesh : ℝ) := trialMesh_pos
    rw [Nat.floor_eq_iff (div_nonneg X.mass.coe_nonneg hh.le), le_div_iff₀ hh, div_lt_iff₀ hh]
    rfl
  have hset : {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n} =
      {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0} ∩
        {X : FiniteMeasure ℝ | (X.mass : ℝ) ∈ I} := by
    ext X; simp [hcell]
  have hI_meas : MeasurableSet {X : FiniteMeasure ℝ | (X.mass : ℝ) ∈ I} :=
    measurableSet_Ico.preimage measurable_finiteMeasure_mass_real
  rw [hset, Set.inter_comm, ← Measure.restrict_restrict hI_meas, ← lintegral_indicator hI_meas]
  rw [trialPhysicalMeasure_restrict_Ioi_eq_zero hc0 hc, lintegral_smul_measure,
    fragmentLaw_split ha hac]
  have hadd_meas : Measurable (fun p : FiniteMeasure ℝ × FiniteMeasure ℝ => p.1 + p.2) :=
    measurable_finiteMeasure_add
  have hf_meas : Measurable (fun X : FiniteMeasure ℝ =>
      ({X : FiniteMeasure ℝ | (X.mass : ℝ) ∈ I}).indicator
        (fun X => (unweightedCount X) (Set.Ioc a b) *
          ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))) X) := by
    refine Measurable.indicator ?_ (measurableSet_Ico.preimage measurable_finiteMeasure_mass_real)
    have hcnt : Measurable (fun X : FiniteMeasure ℝ => (unweightedCount X) (Set.Ioc a b)) := by
      have := measurable_lintegral_unweightedCount (fun _ u => (Set.Ioc a b).indicator (fun _ => (1 : ℝ≥0∞)) u)
        (measurable_const.indicator (measurableSet_Ioc.preimage measurable_snd))
      simpa [lintegral_indicator measurableSet_Ioc] using this
    have hexp : Measurable (fun X : FiniteMeasure ℝ =>
        ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))) :=
      ((Real.continuous_exp.measurable.comp (measurable_const.mul
        (measurable_finiteMeasure_mass_real.sub
          (((Measure.measurable_coe measurableSet_Ioc).comp measurable_subtype_coe).ennreal_toReal)))).ennreal_ofReal)
    exact hcnt.mul hexp
  rw [lintegral_map hf_meas hadd_meas]
  rw [lintegral_prod (f := fun p : FiniteMeasure ℝ × FiniteMeasure ℝ =>
    ({X : FiniteMeasure ℝ | (X.mass : ℝ) ∈ I}).indicator
      (fun X => (unweightedCount X) (Set.Ioc a b) *
        ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))) (p.1 + p.2))
    (hf_meas.comp hadd_meas).aemeasurable]
  have hlow_ae : ∀ᵐ X_low : FiniteMeasure ℝ ∂(fragmentLaw a), (X_low : Measure ℝ) (Set.Ioi a) = 0 ∧
      (X_low : Measure ℝ) (Set.Iic 0) = 0 := by
    filter_upwards [fragmentLaw_ae_supported_Ioc ha] with X_low hsupp
    have h1 : Set.Ioi a ⊆ (Set.Ioc (0 : ℝ) a)ᶜ := fun u hu hmem => not_lt.mpr hmem.2 hu
    have h2 : Set.Iic (0 : ℝ) ⊆ (Set.Ioc (0 : ℝ) a)ᶜ := fun u hu hmem => not_lt.mpr hu hmem.1
    exact ⟨measure_mono_null h1 hsupp, measure_mono_null h2 hsupp⟩
  have hhi_ae : ∀ᵐ X_hi : FiniteMeasure ℝ ∂(finitePoissonLaw (logIntensity a c)),
      (X_hi : Measure ℝ) (Set.Iic a) = 0 := by
    filter_upwards [finitePoissonLaw_ae_supported (logIntensity a c) measurableSet_Ioc
      (logIntensity_compl_Ioc ha)] with X_hi hsupp
    have hsub : Set.Iic a ⊆ (Set.Ioc a c)ᶜ := fun u hu hmem => not_lt.mpr hu hmem.1
    exact measure_mono_null hsub hsupp
  -- Apply Mecke-1 to the inner `X_hi` integral for a.e. `X_low`.
  have hinner_eq : ∀ᵐ X_low ∂(fragmentLaw a),
      ∫⁻ X_hi : FiniteMeasure ℝ,
        ({X : FiniteMeasure ℝ | (X.mass : ℝ) ∈ I}).indicator
          (fun X => (unweightedCount X) (Set.Ioc a b) *
            ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)))))
          (X_low + X_hi) ∂(finitePoissonLaw (logIntensity a c)) =
      ∫⁻ u in Set.Ioc a b,
        ENNReal.ofReal (Real.exp (θ * u) / u) *
          ∫⁻ X_hi : FiniteMeasure ℝ,
            ENNReal.ofReal (Real.exp (θ * ((X_low + X_hi).mass -
              ((X_low + X_hi : FiniteMeasure ℝ) : Measure ℝ).real (Set.Ioc (0 : ℝ) a)))) *
            I.indicator (fun _ => (1 : ℝ≥0∞)) (((X_low + X_hi).mass : ℝ) + u)
            ∂(finitePoissonLaw (logIntensity a c)) := by
    filter_upwards [hlow_ae] with X_low ⟨hlow_Ioi, hlow_Iic⟩
    let F : FiniteMeasure ℝ → ℝ → ℝ≥0∞ := fun X_hi u =>
      (Set.Ioc a b).indicator (fun _ => (1 : ℝ≥0∞)) u *
        I.indicator (fun _ => (1 : ℝ≥0∞)) ((X_low.mass : ℝ) + (X_hi.mass : ℝ)) *
        ENNReal.ofReal (Real.exp (θ * (X_hi.mass : ℝ)))
    have hF_meas : Measurable (Function.uncurry F) := by
      have h1 : Measurable (fun p : FiniteMeasure ℝ × ℝ => (Set.Ioc a b).indicator (fun _ => (1 : ℝ≥0∞)) p.2) :=
        (measurable_const.indicator measurableSet_Ioc).comp measurable_snd
      have h2 : Measurable (fun p : FiniteMeasure ℝ × ℝ =>
          I.indicator (fun _ => (1 : ℝ≥0∞)) ((X_low.mass : ℝ) + (p.1.mass : ℝ))) :=
        (measurable_const.indicator measurableSet_Ico).comp
          (measurable_const.add (measurable_finiteMeasure_mass_real.comp measurable_fst))
      have h3 : Measurable (fun p : FiniteMeasure ℝ × ℝ => ENNReal.ofReal (Real.exp (θ * (p.1.mass : ℝ)))) :=
        ((Real.continuous_exp.measurable.comp (measurable_const.mul
          (measurable_finiteMeasure_mass_real.comp measurable_fst))).ennreal_ofReal)
      exact (h1.mul h2).mul h3
    have hlow_0a : (X_low : Measure ℝ) (Set.Ioc 0 a) = (X_low : Measure ℝ) Set.univ := by
      have huniv : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioc 0 a ∪ Set.Ioi a := by
        ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ioc, Set.mem_Ioi, true_iff]
        by_cases h1 : t ≤ 0
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : t ≤ a
          · exact Or.inl (Or.inr ⟨lt_of_not_ge h1, h2⟩)
          · exact Or.inr (lt_of_not_ge h2)
      have h1 : (X_low : Measure ℝ) Set.univ ≤ (X_low : Measure ℝ) (Set.Iic 0) +
          (X_low : Measure ℝ) (Set.Ioc 0 a) + (X_low : Measure ℝ) (Set.Ioi a) := by
        rw [huniv]
        exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      rw [hlow_Iic, hlow_Ioi, zero_add, add_zero] at h1
      exact le_antisymm (measure_mono (Set.subset_univ _)) h1
    have hlhs_ae : ∀ᵐ X_hi ∂(finitePoissonLaw (logIntensity a c)),
        ({X : FiniteMeasure ℝ | (X.mass : ℝ) ∈ I}).indicator
          (fun X => (unweightedCount X) (Set.Ioc a b) *
            ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)))))
          (X_low + X_hi) =
        ∫⁻ u : ℝ, F X_hi u ∂(unweightedCount X_hi) := by
      filter_upwards [hhi_ae] with X_hi hhi_Iic
      have hlow_cnt : (unweightedCount X_low) (Set.Ioc a b) = 0 := by
        unfold unweightedCount
        rw [withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
        have hsub : Set.Ioc a b ∩ Set.Ioi 0 ⊆ Set.Ioi a := fun u hu => hu.1.1
        rw [Measure.restrict_eq_zero.mpr (measure_mono_null hsub hlow_Ioi), lintegral_zero_measure]
      have hmass_add : ((X_low + X_hi).mass : ℝ) = (X_low.mass : ℝ) + (X_hi.mass : ℝ) := by
        change (((X_low + X_hi : FiniteMeasure ℝ) : Measure ℝ) Set.univ).toReal =
          ((X_low : Measure ℝ) Set.univ).toReal + ((X_hi : Measure ℝ) Set.univ).toReal
        rw [FiniteMeasure.toMeasure_add, add_apply,
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      have hhi_0a : (X_hi : Measure ℝ) (Set.Ioc 0 a) = 0 :=
        measure_mono_null (fun u hu => hu.2) hhi_Iic
      have hIoc_eq : ((X_low + X_hi : FiniteMeasure ℝ) : Measure ℝ).real (Set.Ioc (0 : ℝ) a) = (X_low.mass : ℝ) := by
        rw [Measure.real, FiniteMeasure.toMeasure_add, add_apply, hhi_0a, add_zero, hlow_0a]
        rfl
      have hsub_mass : ((X_low + X_hi).mass : ℝ) - ((X_low + X_hi : FiniteMeasure ℝ) : Measure ℝ).real (Set.Ioc 0 a) =
          (X_hi.mass : ℝ) := by
        rw [hmass_add, hIoc_eq]; ring
      dsimp only [F]
      have hlind : ∫⁻ u : ℝ, (Set.Ioc a b).indicator (fun _ => (1 : ℝ≥0∞)) u *
            I.indicator (fun _ => (1 : ℝ≥0∞)) ((X_low.mass : ℝ) + (X_hi.mass : ℝ)) *
            ENNReal.ofReal (Real.exp (θ * (X_hi.mass : ℝ))) ∂(unweightedCount X_hi) =
          (unweightedCount X_hi) (Set.Ioc a b) *
            (I.indicator (fun _ => (1 : ℝ≥0∞)) ((X_low.mass : ℝ) + (X_hi.mass : ℝ)) *
              ENNReal.ofReal (Real.exp (θ * (X_hi.mass : ℝ)))) := by
        simp_rw [mul_assoc]
        rw [lintegral_mul_const _ (measurable_const.indicator measurableSet_Ioc),
          lintegral_indicator measurableSet_Ioc, setLIntegral_one]
      rw [hlind]
      simp only [Set.indicator_apply, Set.mem_setOf_eq, hmass_add]
      by_cases hmem : (X_low.mass : ℝ) + (X_hi.mass : ℝ) ∈ I
      · simp only [if_pos hmem, one_mul]
        rw [unweightedCount_add, add_apply, hlow_cnt, zero_add, hIoc_eq, add_sub_cancel_left]
      · simp only [if_neg hmem, zero_mul, mul_zero]
    have hlog_Iic : ((logIntensity a c : FiniteMeasure ℝ) : Measure ℝ) (Set.Iic (0 : ℝ)) = 0 :=
      measure_mono_null (show Set.Iic (0 : ℝ) ⊆ (Set.Ioc a c)ᶜ from
        fun u hu hmem => not_lt.mpr hu (ha.trans hmem.1)) (logIntensity_compl_Ioc ha)
    rw [lintegral_congr_ae hlhs_ae, finitePoissonLaw_mecke_one (logIntensity a c) hlog_Iic F hF_meas]
    rw [logIntensity_toMeasure ha]
    have hinv_m : Measurable (fun u : ℝ => ENNReal.ofReal (1 / u)) :=
      (measurable_const.div measurable_id).ennreal_ofReal
    have hmecke_m : Measurable (fun u : ℝ =>
        ∫⁻ X_hi : FiniteMeasure ℝ, F (X_hi + weightedAtom u) u ∂(finitePoissonLaw (logIntensity a c))) := by
      have hcomp : Measurable (fun p : ℝ × FiniteMeasure ℝ => F (p.2 + weightedAtom p.1) p.1) :=
        hF_meas.comp ((measurable_finiteMeasure_add.comp (measurable_snd.prodMk (measurable_weightedAtom.comp measurable_fst))).prodMk measurable_fst)
      exact Measurable.lintegral_prod_right hcomp
    rw [lintegral_withDensity_eq_lintegral_mul _ hinv_m hmecke_m]
    -- Restrict the outer integral from `Ioc a c` to `Ioc a b` using the indicator in `F`.
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr (fun u => ?_)
    by_cases hub : u ∈ Set.Ioc a b
    · have huc : u ∈ Set.Ioc a c := ⟨hub.1, hub.2.trans hbc⟩
      have hu_pos : 0 < u := ha.trans hub.1
      simp only [Set.indicator_of_mem huc, Set.indicator_of_mem hub, Pi.mul_apply]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae ?_
      filter_upwards [hhi_ae] with X_hi hhi_Iic
      have hwa_mass : ((weightedAtom u).mass : ℝ) = u := by
        change (((weightedAtom u : FiniteMeasure ℝ) : Measure ℝ) Set.univ).toReal = u
        unfold weightedAtom
        rw [FiniteMeasure.toMeasure_smul, smul_apply, ENNReal.smul_def, smul_eq_mul]
        change ((u.toNNReal : ℝ≥0∞) * Measure.dirac u Set.univ).toReal = u
        simp [Real.coe_toNNReal u hu_pos.le]
      have hmass_hi : ((X_hi + weightedAtom u).mass : ℝ) = (X_hi.mass : ℝ) + u := by
        have h : ((X_hi + weightedAtom u).mass : ℝ) = (X_hi.mass : ℝ) + ((weightedAtom u).mass : ℝ) := by
          change (((X_hi + weightedAtom u : FiniteMeasure ℝ) : Measure ℝ) Set.univ).toReal =
            ((X_hi : Measure ℝ) Set.univ).toReal + ((weightedAtom u : Measure ℝ) Set.univ).toReal
          rw [FiniteMeasure.toMeasure_add, add_apply,
            ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        rw [h, hwa_mass]
      have hmass_add : ((X_low + X_hi).mass : ℝ) = (X_low.mass : ℝ) + (X_hi.mass : ℝ) := by
        change (((X_low + X_hi : FiniteMeasure ℝ) : Measure ℝ) Set.univ).toReal =
          ((X_low : Measure ℝ) Set.univ).toReal + ((X_hi : Measure ℝ) Set.univ).toReal
        rw [FiniteMeasure.toMeasure_add, add_apply,
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      have hhi_0a : (X_hi : Measure ℝ) (Set.Ioc 0 a) = 0 :=
        measure_mono_null (fun t ht => ht.2) hhi_Iic
      have hIoc_eq : ((X_low + X_hi : FiniteMeasure ℝ) : Measure ℝ).real (Set.Ioc 0 a) = (X_low.mass : ℝ) := by
        rw [Measure.real, FiniteMeasure.toMeasure_add, add_apply, hhi_0a, add_zero, hlow_0a]
        rfl
      have hsub_mass : ((X_low + X_hi).mass : ℝ) - ((X_low + X_hi : FiniteMeasure ℝ) : Measure ℝ).real (Set.Ioc 0 a) =
          (X_hi.mass : ℝ) := by
        rw [hmass_add, hIoc_eq]; ring
      dsimp only [F]
      rw [Set.indicator_of_mem hub, one_mul, hmass_hi, hsub_mass, ← add_assoc, ← hmass_add]
      rw [← mul_assoc, mul_comm (ENNReal.ofReal (1 / u)), mul_assoc,
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / u),
        mul_comm (I.indicator _ _), ← mul_assoc (ENNReal.ofReal (Real.exp (θ * u) / u)),
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ Real.exp (θ * u) / u)]
      congr 2
      rw [mul_add, Real.exp_add]
      ring
    · simp only [Set.indicator_of_notMem hub]
      by_cases huc : u ∈ Set.Ioc a c
      · simp only [Set.indicator_of_mem huc, Pi.mul_apply, F, Set.indicator_of_notMem hub,
          zero_mul, lintegral_zero, mul_zero]
      · simp [huc]
  rw [lintegral_congr_ae hinner_eq]
  -- Swap `∫⁻ X_low` and `∫⁻ u in Ioc a b` via Tonelli.
  have hmeas_swap : Measurable (fun p : FiniteMeasure ℝ × ℝ =>
      ENNReal.ofReal (Real.exp (θ * p.2) / p.2) *
        ∫⁻ X_hi : FiniteMeasure ℝ,
          ENNReal.ofReal (Real.exp (θ * ((p.1 + X_hi).mass -
            ((p.1 + X_hi : FiniteMeasure ℝ) : Measure ℝ).real (Set.Ioc (0 : ℝ) a)))) *
          I.indicator (fun _ => (1 : ℝ≥0∞)) (((p.1 + X_hi).mass : ℝ) + p.2)
          ∂(finitePoissonLaw (logIntensity a c))) := by
    have h1 : Measurable (fun p : FiniteMeasure ℝ × ℝ => ENNReal.ofReal (Real.exp (θ * p.2) / p.2)) :=
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd)).div measurable_snd).ennreal_ofReal
    have hjoint : Measurable (fun q : (FiniteMeasure ℝ × ℝ) × FiniteMeasure ℝ =>
        ENNReal.ofReal (Real.exp (θ * ((q.1.1 + q.2).mass -
          ((q.1.1 + q.2 : FiniteMeasure ℝ) : Measure ℝ).real (Set.Ioc (0 : ℝ) a)))) *
        I.indicator (fun _ => (1 : ℝ≥0∞)) (((q.1.1 + q.2).mass : ℝ) + q.1.2)) := by
      have hadd_q : Measurable (fun q : (FiniteMeasure ℝ × ℝ) × FiniteMeasure ℝ => q.1.1 + q.2) :=
        measurable_finiteMeasure_add.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      have hexp_q : Measurable (fun q : (FiniteMeasure ℝ × ℝ) × FiniteMeasure ℝ =>
          ENNReal.ofReal (Real.exp (θ * ((q.1.1 + q.2).mass -
            ((q.1.1 + q.2 : FiniteMeasure ℝ) : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))) :=
        ((Real.continuous_exp.measurable.comp (measurable_const.mul
          ((measurable_finiteMeasure_mass_real.comp hadd_q).sub
            ((((Measure.measurable_coe measurableSet_Ioc).comp measurable_subtype_coe).comp hadd_q).ennreal_toReal)))).ennreal_ofReal)
      have hind_q : Measurable (fun q : (FiniteMeasure ℝ × ℝ) × FiniteMeasure ℝ =>
          I.indicator (fun _ => (1 : ℝ≥0∞)) (((q.1.1 + q.2).mass : ℝ) + q.1.2)) :=
        (measurable_const.indicator measurableSet_Ico).comp
          ((measurable_finiteMeasure_mass_real.comp hadd_q).add (measurable_snd.comp measurable_fst))
      exact hexp_q.mul hind_q
    exact h1.mul (Measurable.lintegral_prod_right hjoint)
  rw [lintegral_lintegral_swap hmeas_swap.aemeasurable]
  rw [smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- Reduce each fixed `u ∈ Ioc a b` to `∫⁻ x in I, kind0DensityENN a c θ (x - u)` via `lintegral_kind0_eq_lintegral_density`.
  have hinner_u : ∀ u : ℝ,
      ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * c) *
        ∫⁻ X_low : FiniteMeasure ℝ,
          ENNReal.ofReal (Real.exp (θ * u) / u) *
            ∫⁻ X_hi : FiniteMeasure ℝ,
              ENNReal.ofReal (Real.exp (θ * ((X_low + X_hi).mass -
                ((X_low + X_hi : FiniteMeasure ℝ) : Measure ℝ).real (Set.Ioc (0 : ℝ) a)))) *
              I.indicator (fun _ => (1 : ℝ≥0∞)) (((X_low + X_hi).mass : ℝ) + u)
              ∂(finitePoissonLaw (logIntensity a c)) ∂(fragmentLaw a) =
      ENNReal.ofReal (Real.exp (θ * u) / u) *
        ∫⁻ x in I, kind0DensityENN a c θ (x - u) := by
    intro u
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]
    congr 1
    have hmeas_X : Measurable (fun X : FiniteMeasure ℝ =>
        ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)))) *
          I.indicator (fun _ => (1 : ℝ≥0∞)) ((X.mass : ℝ) + u)) := by
      have hexp : Measurable (fun X : FiniteMeasure ℝ =>
          ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))))) :=
        ((Real.continuous_exp.measurable.comp (measurable_const.mul
          (measurable_finiteMeasure_mass_real.sub
            (((Measure.measurable_coe measurableSet_Ioc).comp measurable_subtype_coe).ennreal_toReal)))).ennreal_ofReal)
      have hind : Measurable (fun X : FiniteMeasure ℝ =>
          I.indicator (fun _ => (1 : ℝ≥0∞)) ((X.mass : ℝ) + u)) :=
        (measurable_const.indicator measurableSet_Ico).comp (measurable_finiteMeasure_mass_real.add measurable_const)
      exact hexp.mul hind
    have hback : ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * c) *
        ∫⁻ X_low : FiniteMeasure ℝ,
          ∫⁻ X_hi : FiniteMeasure ℝ,
            ENNReal.ofReal (Real.exp (θ * ((X_low + X_hi).mass -
              ((X_low + X_hi : FiniteMeasure ℝ) : Measure ℝ).real (Set.Ioc (0 : ℝ) a)))) *
            I.indicator (fun _ => (1 : ℝ≥0∞)) (((X_low + X_hi).mass : ℝ) + u)
            ∂(finitePoissonLaw (logIntensity a c)) ∂(fragmentLaw a) =
        ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0},
          ENNReal.ofReal (Real.exp (θ * ((X.mass : ℝ) - (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a)))) *
          I.indicator (fun _ => (1 : ℝ≥0∞)) ((X.mass : ℝ) + u) ∂trialPhysicalMeasure := by
      rw [trialPhysicalMeasure_restrict_Ioi_eq_zero hc0 hc, lintegral_smul_measure, smul_eq_mul,
        fragmentLaw_split ha hac, lintegral_map hmeas_X hadd_meas,
        lintegral_prod (f := fun p : FiniteMeasure ℝ × FiniteMeasure ℝ =>
          ENNReal.ofReal (Real.exp (θ * (((p.1 + p.2).mass : ℝ) - ((p.1 + p.2 : FiniteMeasure ℝ) : Measure ℝ).real (Set.Ioc (0 : ℝ) a)))) *
          I.indicator (fun _ => (1 : ℝ≥0∞)) (((p.1 + p.2).mass : ℝ) + u))
          (hmeas_X.comp hadd_meas).aemeasurable]
    rw [hback]
    have hφ_u : Measurable (fun y : ℝ => I.indicator (fun _ => (1 : ℝ≥0∞)) (y + u)) :=
      (measurable_const.indicator measurableSet_Ico).comp (measurable_id.add measurable_const)
    rw [lintegral_kind0_eq_lintegral_density ha hac hc _ hφ_u]
    have hshift := lintegral_add_right_eq_self (μ := volume)
      (fun x : ℝ => I.indicator (fun _ => (1 : ℝ≥0∞)) x * kind0DensityENN a c θ (x - u)) u
    have hshift' : ∫⁻ y : ℝ, I.indicator (fun _ => (1 : ℝ≥0∞)) (y + u) * kind0DensityENN a c θ y =
        ∫⁻ x : ℝ, I.indicator (fun _ => (1 : ℝ≥0∞)) x * kind0DensityENN a c θ (x - u) := by
      simpa [add_sub_cancel_right] using hshift
    rw [hshift', ← lintegral_indicator measurableSet_Ico]
    refine lintegral_congr (fun x => ?_)
    by_cases hx : x ∈ Set.Ico ((n : ℝ) * (trialMesh : ℝ)) (((n : ℝ) + 1) * (trialMesh : ℝ)) <;>
      simp [I, hx]
  simp_rw [hinner_u]
  -- Swap `∫⁻ u in Ioc a b` and `∫⁻ x in I` via Tonelli.
  have hmeas_ux : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (Real.exp (θ * p.1) / p.1) * kind0DensityENN a c θ (p.2 - p.1)) :=
    (((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)).div measurable_fst).ennreal_ofReal).mul
      ((measurable_kind0DensityENN a c θ).comp (measurable_snd.sub measurable_fst))
  have hpull : ∀ u : ℝ,
      ENNReal.ofReal (Real.exp (θ * u) / u) * ∫⁻ x in I, kind0DensityENN a c θ (x - u) =
        ∫⁻ x in I, ENNReal.ofReal (Real.exp (θ * u) / u) * kind0DensityENN a c θ (x - u) := by
    intro u
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [hpull]
  rw [lintegral_lintegral_swap hmeas_ux.aemeasurable]
  -- Convert `ℝ≥0∞` integral to real Bochner integral of `kind0MarkedDensity`.
  simp_rw [kind0MarkedDensity_ofReal_eq ha hac]
  have hint_x : IntegrableOn (kind0MarkedDensity a b c θ) I :=
    integrableOn_kind0MarkedDensity ha hab hac _ _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_x (ae_of_all _ (fun x => kind0MarkedDensity_nonneg ha x)),
    ENNReal.toReal_ofReal (integral_nonneg (fun x => kind0MarkedDensity_nonneg ha x))]

end Kind0MarkedDensity

end PrimeGap186
