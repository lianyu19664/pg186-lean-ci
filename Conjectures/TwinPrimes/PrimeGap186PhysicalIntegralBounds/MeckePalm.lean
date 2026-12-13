import Conjectures.EmberEdisonNumberTheory.PrimeGap186PhysicalIntegralInterface.PhysicalBounds
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.FragmentRestriction

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set

namespace PrimeGap186

lemma measurable_finiteMeasure_add :
    Measurable (fun p : FiniteMeasure ℝ × FiniteMeasure ℝ => p.1 + p.2) := by
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have h1 : Measurable (fun p : FiniteMeasure ℝ × FiniteMeasure ℝ => (p.1 : Measure ℝ) s) :=
    (Measure.measurable_coe hs).comp (measurable_subtype_coe.comp measurable_fst)
  have h2 : Measurable (fun p : FiniteMeasure ℝ × FiniteMeasure ℝ => (p.2 : Measure ℝ) s) :=
    (Measure.measurable_coe hs).comp (measurable_subtype_coe.comp measurable_snd)
  convert h1.add h2 using 1

local instance instMeasurableAdd₂FiniteMeasureReal : MeasurableAdd₂ (FiniteMeasure ℝ) :=
  ⟨measurable_finiteMeasure_add⟩

noncomputable def weightedAtom (u : ℝ) : FiniteMeasure ℝ :=
  let atom : FiniteMeasure ℝ := ⟨Measure.dirac u, inferInstance⟩
  u.toNNReal • atom

lemma measurable_weightedAtom : Measurable weightedAtom := by
  have h1 : weightedAtom = fun u : ℝ => weightedEmpirical 1 (fun _ : Fin 1 => u) := by
    ext u s
    simp [weightedAtom, weightedEmpirical]
  rw [h1]
  exact (measurable_weightedEmpirical 1).comp (Measurable.of_eval (fun _ => measurable_id))

lemma weightedEmpirical_finSucc {n : ℕ} (u : ℝ) (x : Fin n → ℝ) :
    weightedEmpirical (n + 1) (Fin.cons u x) = weightedAtom u + weightedEmpirical n x := by
  unfold weightedEmpirical weightedAtom
  rw [Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

lemma weightedEmpirical_finSuccAbove {n : ℕ} (i : Fin (n + 1)) (u : ℝ) (x : Fin n → ℝ) :
    weightedEmpirical (n + 1) (i.insertNth u x) = weightedAtom u + weightedEmpirical n x := by
  unfold weightedEmpirical weightedAtom
  rw [Fin.sum_univ_succAbove _ i]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

lemma weightedEmpirical_finAdd {m k : ℕ} (u : Fin m → ℝ) (x : Fin k → ℝ) :
    weightedEmpirical (m + k) (Fin.append u x) =
      weightedEmpirical m u + weightedEmpirical k x := by
  unfold weightedEmpirical
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [Fin.append_left]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [Fin.append_right]

lemma finitePoissonLaw_lintegral_unnormalized (μ : FiniteMeasure ℝ)
    (f : FiniteMeasure ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ X, f X ∂(finitePoissonLaw μ) =
      ENNReal.ofReal (Real.exp (-(μ.mass : ℝ))) *
        ∑' n : ℕ,
          ((Nat.factorial n : ℝ≥0∞))⁻¹ *
            ∫⁻ x : Fin n → ℝ, f (weightedEmpirical n x)
              ∂(Measure.pi (fun _ : Fin n => (μ : Measure ℝ))) := by
  rw [finitePoissonLaw_lintegral_apply μ f hf, ← ENNReal.tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  by_cases hμ : μ.mass = 0
  · have hμ0 : (μ : Measure ℝ) = 0 := by
      refine Measure.measure_univ_eq_zero.mp ?_
      rw [← FiniteMeasure.ennreal_mass, hμ, ENNReal.coe_zero]
    cases n with
    | zero =>
      simp only [hμ, NNReal.coe_zero, neg_zero, Real.exp_zero, pow_zero, mul_one,
        Nat.factorial_zero, Nat.cast_one, div_one, ENNReal.ofReal_one, one_mul, inv_one]
      rw [measure_pi_fin_zero_eq (μ.normalize : Measure ℝ) (μ : Measure ℝ)]
    | succ k =>
      have hpi0 : Measure.pi (fun _ : Fin (k + 1) => (μ : Measure ℝ)) = 0 := by
        rw [hμ0]
        refine Measure.measure_univ_eq_zero.mp ?_
        have huniv : (Set.univ : Set (Fin (k + 1) → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by
          ext; simp
        rw [huniv, Measure.pi_pi]
        simp
      simp only [hμ, NNReal.coe_zero, zero_pow (Nat.succ_ne_zero k), mul_zero, zero_div,
        ENNReal.ofReal_zero, zero_mul]
      rw [hpi0, lintegral_zero_measure, mul_zero, mul_zero]
  · have hmass_pos : (0 : ℝ) < (μ.mass : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hμ)
    have hnorm : (μ.mass : ℝ≥0∞) • (μ.normalize : Measure ℝ) = (μ : Measure ℝ) := by
      ext s _
      rw [smul_apply, smul_eq_mul]
      have hself := μ.self_eq_mass_mul_normalize s
      have hcoe : ((μ s : ℝ≥0) : ℝ≥0∞) = ((μ.mass * μ.normalize s : ℝ≥0) : ℝ≥0∞) :=
        congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) hself
      rw [ENNReal.coe_mul, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hcoe
      exact hcoe.symm
    have hpi : Measure.pi (fun _ : Fin n => (μ : Measure ℝ)) =
        ((μ.mass : ℝ≥0∞) ^ n) • Measure.pi (fun _ : Fin n => (μ.normalize : Measure ℝ)) := by
      rw [← hnorm, measure_pi_smul_const (μ.mass : ℝ≥0∞) ENNReal.coe_ne_top
        (μ.normalize : Measure ℝ) n]
    rw [hpi, lintegral_smul_measure, smul_eq_mul]
    have hcoeff :
        ENNReal.ofReal (Real.exp (-(μ.mass : ℝ)) * (μ.mass : ℝ) ^ n / (Nat.factorial n : ℝ)) =
          ENNReal.ofReal (Real.exp (-(μ.mass : ℝ))) *
            ((Nat.factorial n : ℝ≥0∞))⁻¹ * ((μ.mass : ℝ≥0∞) ^ n) := by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (pow_nonneg hmass_pos.le n)),
        ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow hmass_pos.le,
        ENNReal.ofReal_coe_nnreal]
      have hfac : ENNReal.ofReal ((Nat.factorial n : ℝ)⁻¹) = ((Nat.factorial n : ℝ≥0∞))⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))]
        simp
      rw [hfac]
      ring
    rw [hcoeff]
    ring

lemma lintegral_pi_finSuccAbove (ν : Measure ℝ) [SigmaFinite ν] {n : ℕ} (i : Fin (n + 1))
    (g : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x : Fin (n + 1) → ℝ, g x ∂(Measure.pi (fun _ : Fin (n + 1) => ν)) =
      ∫⁻ u : ℝ, (∫⁻ y : Fin n → ℝ, g (i.insertNth u y) ∂(Measure.pi (fun _ : Fin n => ν))) ∂ν := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) i).symm
  rw [← hmp.lintegral_comp_emb
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm.measurableEmbedding g]
  have hmeas_comp : Measurable (fun p : ℝ × (Fin n → ℝ) =>
      g ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm p)) :=
    hg.comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm.measurable
  rw [lintegral_prod _ hmeas_comp.aemeasurable]
  refine lintegral_congr (fun u => lintegral_congr (fun y => ?_))
  rfl

lemma lintegral_pi_finSucc (ν : Measure ℝ) [SigmaFinite ν] (n : ℕ)
    (g : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x : Fin (n + 1) → ℝ, g x ∂(Measure.pi (fun _ : Fin (n + 1) => ν)) =
      ∫⁻ u : ℝ, (∫⁻ y : Fin n → ℝ, g (Fin.cons u y) ∂(Measure.pi (fun _ : Fin n => ν))) ∂ν := by
  simpa [Fin.insertNth_zero] using lintegral_pi_finSuccAbove ν 0 g hg

lemma lintegral_pi_add_weightedEmpirical (μ₁ μ₂ : Measure ℝ)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    ∀ (n : ℕ) (f : FiniteMeasure ℝ → ℝ≥0∞), Measurable f →
      ∫⁻ x : Fin n → ℝ, f (weightedEmpirical n x)
        ∂(Measure.pi (fun _ : Fin n => μ₁ + μ₂)) =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ≥0∞) *
          ∫⁻ x : Fin k → ℝ,
            (∫⁻ y : Fin (n - k) → ℝ,
              f (weightedEmpirical k x + weightedEmpirical (n - k) y)
              ∂(Measure.pi (fun _ : Fin (n - k) => μ₂)))
            ∂(Measure.pi (fun _ : Fin k => μ₁)) := by
  intro n
  induction n with
  | zero =>
    intro f hf
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
      one_mul, Nat.sub_zero]
    have h0 : ∀ (x y : Fin 0 → ℝ), weightedEmpirical 0 x + weightedEmpirical 0 y =
        weightedEmpirical 0 x := by
      intro x y
      have hwx : weightedEmpirical 0 x = 0 := by unfold weightedEmpirical; exact Finset.sum_empty
      have hwy : weightedEmpirical 0 y = 0 := by unfold weightedEmpirical; exact Finset.sum_empty
      rw [hwx, hwy, add_zero]
    simp_rw [h0]
    have hμ₂_univ : Measure.pi (fun _ : Fin 0 => μ₂) Set.univ = 1 := by
      rw [measure_pi_fin_zero_eq μ₂ (Measure.dirac 0)]
      exact measure_univ
    have hinner0 : ∀ x : Fin 0 → ℝ,
        ∫⁻ _y : Fin 0 → ℝ, f (weightedEmpirical 0 x) ∂(Measure.pi (fun _ : Fin 0 => μ₂)) =
          f (weightedEmpirical 0 x) := fun x => by
      rw [lintegral_const, hμ₂_univ, mul_one]
    simp_rw [hinner0]
    rw [measure_pi_fin_zero_eq (μ₁ + μ₂) μ₁]
  | succ n ih =>
    intro f hf
    rw [lintegral_pi_finSucc (μ₁ + μ₂) n (fun x => f (weightedEmpirical (n + 1) x))
      (hf.comp (measurable_weightedEmpirical (n + 1)))]
    simp_rw [weightedEmpirical_finSucc]
    have hstep : ∀ u : ℝ,
        ∫⁻ y : Fin n → ℝ, f (weightedAtom u + weightedEmpirical n y)
          ∂(Measure.pi (fun _ : Fin n => μ₁ + μ₂)) =
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ≥0∞) *
            ∫⁻ x : Fin k → ℝ,
              (∫⁻ y : Fin (n - k) → ℝ,
                f (weightedAtom u + (weightedEmpirical k x + weightedEmpirical (n - k) y))
                ∂(Measure.pi (fun _ : Fin (n - k) => μ₂)))
              ∂(Measure.pi (fun _ : Fin k => μ₁)) := by
      intro u
      exact ih (fun X => f (weightedAtom u + X))
        (hf.comp (measurable_finiteMeasure_add.comp (measurable_const.prodMk measurable_id)))
    simp_rw [hstep]
    rw [lintegral_add_measure]
    have hinner_meas : ∀ k : ℕ,
        Measurable (fun p : ℝ × (Fin k → ℝ) =>
          ∫⁻ y : Fin (n - k) → ℝ,
            f (weightedAtom p.1 + (weightedEmpirical k p.2 + weightedEmpirical (n - k) y))
            ∂(Measure.pi (fun _ : Fin (n - k) => μ₂))) := by
      intro k
      refine Measurable.lintegral_prod_right'
        (f := fun p : (ℝ × (Fin k → ℝ)) × (Fin (n - k) → ℝ) =>
          f (weightedAtom p.1.1 + (weightedEmpirical k p.1.2 + weightedEmpirical (n - k) p.2))) ?_
      exact hf.comp (measurable_finiteMeasure_add.comp
        ((measurable_weightedAtom.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_finiteMeasure_add.comp
            (((measurable_weightedEmpirical k).comp (measurable_snd.comp measurable_fst)).prodMk
              ((measurable_weightedEmpirical (n - k)).comp measurable_snd)))))
    have houter_meas : ∀ k : ℕ,
        Measurable (fun u : ℝ =>
          ∫⁻ x : Fin k → ℝ,
            (∫⁻ y : Fin (n - k) → ℝ,
              f (weightedAtom u + (weightedEmpirical k x + weightedEmpirical (n - k) y))
              ∂(Measure.pi (fun _ : Fin (n - k) => μ₂)))
            ∂(Measure.pi (fun _ : Fin k => μ₁))) := fun k =>
      Measurable.lintegral_prod_right' (hinner_meas k)
    have hterm_meas : ∀ k ∈ Finset.range (n + 1),
        Measurable (fun u : ℝ =>
          (Nat.choose n k : ℝ≥0∞) *
            ∫⁻ x : Fin k → ℝ,
              (∫⁻ y : Fin (n - k) → ℝ,
                f (weightedAtom u + (weightedEmpirical k x + weightedEmpirical (n - k) y))
                ∂(Measure.pi (fun _ : Fin (n - k) => μ₂)))
              ∂(Measure.pi (fun _ : Fin k => μ₁))) := fun k _ =>
      (houter_meas k).const_mul _
    rw [lintegral_finset_sum_ennreal _ _ hterm_meas, lintegral_finset_sum_ennreal _ _ hterm_meas]
    let I : ℕ → ℕ → ℝ≥0∞ := fun a b =>
      ∫⁻ x : Fin a → ℝ,
        (∫⁻ y : Fin b → ℝ,
          f (weightedEmpirical a x + weightedEmpirical b y)
          ∂(Measure.pi (fun _ : Fin b => μ₂)))
        ∂(Measure.pi (fun _ : Fin a => μ₁))
    have h1_eq : ∀ k ∈ Finset.range (n + 1),
        ∫⁻ u : ℝ,
          (Nat.choose n k : ℝ≥0∞) *
            ∫⁻ x : Fin k → ℝ,
              (∫⁻ y : Fin (n - k) → ℝ,
                f (weightedAtom u + (weightedEmpirical k x + weightedEmpirical (n - k) y))
                ∂(Measure.pi (fun _ : Fin (n - k) => μ₂)))
              ∂(Measure.pi (fun _ : Fin k => μ₁)) ∂μ₁ =
        (Nat.choose n k : ℝ≥0∞) * I (k + 1) (n - k) := by
      intro k _
      rw [lintegral_const_mul _ (houter_meas k)]
      congr 1
      dsimp only [I]
      have hmeas_k1 : Measurable (fun x : Fin (k + 1) → ℝ =>
          ∫⁻ y : Fin (n - k) → ℝ,
            f (weightedEmpirical (k + 1) x + weightedEmpirical (n - k) y)
            ∂(Measure.pi (fun _ : Fin (n - k) => μ₂))) := by
        refine Measurable.lintegral_prod_right'
          (f := fun p : (Fin (k + 1) → ℝ) × (Fin (n - k) → ℝ) =>
            f (weightedEmpirical (k + 1) p.1 + weightedEmpirical (n - k) p.2)) ?_
        exact hf.comp (measurable_finiteMeasure_add.comp
          (((measurable_weightedEmpirical (k + 1)).comp measurable_fst).prodMk
            ((measurable_weightedEmpirical (n - k)).comp measurable_snd)))
      rw [lintegral_pi_finSucc μ₁ k _ hmeas_k1]
      refine lintegral_congr (fun u => lintegral_congr (fun x => lintegral_congr (fun y => ?_)))
      rw [weightedEmpirical_finSucc, add_assoc]
    have h2_eq : ∀ k ∈ Finset.range (n + 1),
        ∫⁻ u : ℝ,
          (Nat.choose n k : ℝ≥0∞) *
            ∫⁻ x : Fin k → ℝ,
              (∫⁻ y : Fin (n - k) → ℝ,
                f (weightedAtom u + (weightedEmpirical k x + weightedEmpirical (n - k) y))
                ∂(Measure.pi (fun _ : Fin (n - k) => μ₂)))
              ∂(Measure.pi (fun _ : Fin k => μ₁)) ∂μ₂ =
        (Nat.choose n k : ℝ≥0∞) * I k (n - k + 1) := by
      intro k _
      rw [lintegral_const_mul _ (houter_meas k)]
      congr 1
      dsimp only [I]
      rw [lintegral_lintegral_swap (hinner_meas k).aemeasurable]
      refine lintegral_congr (fun x => ?_)
      have hmeas_nk1 : Measurable (fun y : Fin (n - k + 1) → ℝ =>
          f (weightedEmpirical k x + weightedEmpirical (n - k + 1) y)) :=
        hf.comp (measurable_finiteMeasure_add.comp
          (measurable_const.prodMk (measurable_weightedEmpirical (n - k + 1))))
      rw [lintegral_pi_finSucc μ₂ (n - k) _ hmeas_nk1]
      refine lintegral_congr (fun u => lintegral_congr (fun y => ?_))
      rw [weightedEmpirical_finSucc, ← add_assoc, add_comm (weightedAtom u) (weightedEmpirical k x),
        add_assoc]
    rw [Finset.sum_congr rfl h1_eq, Finset.sum_congr rfl h2_eq]
    have hsum1 : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ≥0∞) * I (k + 1) (n - k) =
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ≥0∞) * I (k + 1) (n + 1 - (k + 1)) := by
      refine Finset.sum_congr rfl (fun k _ => by simp [Nat.succ_sub_succ_eq_sub])
    have hsum2 : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ≥0∞) * I k (n - k + 1) =
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ≥0∞) * I k (n + 1 - k) := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Nat.sub_add_comm hkn]
    rw [hsum1, hsum2]
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun k => (Nat.choose n k : ℝ≥0∞) * I k (n + 1 - k))]
    have hleft_zero : (Nat.choose n 0 : ℝ≥0∞) * I 0 (n + 1 - 0) =
        (Nat.choose (n + 1) 0 : ℝ≥0∞) * I 0 (n + 1 - 0) := by simp
    have hright_top : (Nat.choose n n : ℝ≥0∞) * I (n + 1) (n + 1 - (n + 1)) =
        (Nat.choose (n + 1) (n + 1) : ℝ≥0∞) * I (n + 1) (n + 1 - (n + 1)) := by simp
    rw [Finset.sum_range_succ (fun k => (Nat.choose (n + 1) k : ℝ≥0∞) * I k (n + 1 - k)),
      Finset.sum_range_succ' (fun k => (Nat.choose (n + 1) k : ℝ≥0∞) * I k (n + 1 - k))]
    rw [← hleft_zero, ← hright_top]
    have hmid :
        (∑ k ∈ Finset.range n, (Nat.choose n k : ℝ≥0∞) * I (k + 1) (n + 1 - (k + 1))) +
        (∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : ℝ≥0∞) * I (k + 1) (n + 1 - (k + 1))) =
        ∑ k ∈ Finset.range n, (Nat.choose (n + 1) (k + 1) : ℝ≥0∞) * I (k + 1) (n + 1 - (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← add_mul, Nat.choose_succ_succ, Nat.cast_add]
    calc
      ((∑ k ∈ Finset.range n, (Nat.choose n k : ℝ≥0∞) * I (k + 1) (n + 1 - (k + 1))) +
          (Nat.choose n n : ℝ≥0∞) * I (n + 1) (n + 1 - (n + 1))) +
        ((∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : ℝ≥0∞) * I (k + 1) (n + 1 - (k + 1))) +
          (Nat.choose n 0 : ℝ≥0∞) * I 0 (n + 1 - 0))
        = ((∑ k ∈ Finset.range n, (Nat.choose n k : ℝ≥0∞) * I (k + 1) (n + 1 - (k + 1))) +
            (∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : ℝ≥0∞) * I (k + 1) (n + 1 - (k + 1)))) +
          (Nat.choose n 0 : ℝ≥0∞) * I 0 (n + 1 - 0) +
          (Nat.choose n n : ℝ≥0∞) * I (n + 1) (n + 1 - (n + 1)) := by ac_rfl
      _ = (∑ k ∈ Finset.range n, (Nat.choose (n + 1) (k + 1) : ℝ≥0∞) * I (k + 1) (n + 1 - (k + 1))) +
          (Nat.choose n 0 : ℝ≥0∞) * I 0 (n + 1 - 0) +
          (Nat.choose n n : ℝ≥0∞) * I (n + 1) (n + 1 - (n + 1)) := by rw [hmid]

lemma measurable_tsum_ennreal {α : Type*} [MeasurableSpace α]
    (g : ℕ → α → ℝ≥0∞) (hg : ∀ n, Measurable (g n)) :
    Measurable (fun x => ∑' n, g n x) := by
  have heq : (fun x => ∑' n, g n x) = fun x => ⨆ N : ℕ, ∑ n ∈ Finset.range N, g n x := by
    ext x
    exact ENNReal.tsum_eq_iSup_nat
  rw [heq]
  exact Measurable.iSup (fun N => Finset.measurable_sum _ (fun n _ => hg n))

lemma tsum_nat_prod_eq_antidiag (J : ℕ → ℕ → ℝ≥0∞) :
    (∑' n₁ : ℕ, ∑' n₂ : ℕ,
      ((Nat.factorial n₁ : ℝ≥0∞))⁻¹ * (((Nat.factorial n₂ : ℝ≥0∞))⁻¹ * J n₁ n₂)) =
    ∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ *
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ≥0∞) * J k (n - k) := by
  let g : ℕ × ℕ → ℝ≥0∞ := fun p =>
    ((Nat.factorial p.1 : ℝ≥0∞))⁻¹ * (((Nat.factorial p.2 : ℝ≥0∞))⁻¹ * J p.1 p.2)
  change (∑' n₁ : ℕ, ∑' n₂ : ℕ, g (n₁, n₂)) = _
  rw [← tsum_prod']
  let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun s => (s.2.val, s.1 - s.2.val)
      invFun := fun p => ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
      left_inv := fun ⟨n, ⟨k, hk⟩⟩ => by
        have hkn : k ≤ n := Nat.lt_succ_iff.mp hk
        refine Sigma.ext (Nat.add_sub_of_le hkn) ?_
        refine (Fin.heq_ext_iff ?_).mpr rfl
        dsimp only; omega
      right_inv := fun ⟨a, b⟩ => by simp }
  rw [← e.tsum_eq g, tsum_sigma']
  refine tsum_congr (fun n => ?_)
  rw [tsum_fintype, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  change ((Nat.factorial k.val : ℝ≥0∞))⁻¹ * (((Nat.factorial (n - k.val) : ℝ≥0∞))⁻¹ * J k.val (n - k.val)) =
    ((Nat.factorial n : ℝ≥0∞))⁻¹ * ((Nat.choose n k.val : ℝ≥0∞) * J k.val (n - k.val))
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  have hkn : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
  have hchoose : (Nat.choose n k.val : ℝ≥0∞) * ((Nat.factorial k.val : ℝ≥0∞) * (Nat.factorial (n - k.val) : ℝ≥0∞)) =
      (Nat.factorial n : ℝ≥0∞) := by
    rw [← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hfk : (Nat.factorial k.val : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k.val)
  have hfnk : (Nat.factorial (n - k.val) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k.val))
  have hprod_ne_zero : (Nat.factorial k.val : ℝ≥0∞) * (Nat.factorial (n - k.val) : ℝ≥0∞) ≠ 0 :=
    mul_ne_zero hfk hfnk
  have hprod_ne_top : (Nat.factorial k.val : ℝ≥0∞) * (Nat.factorial (n - k.val) : ℝ≥0∞) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  rw [← ENNReal.mul_inv (Or.inl hfk) (Or.inl (ENNReal.natCast_ne_top _))]
  rw [← hchoose, ENNReal.mul_inv (Or.inr hprod_ne_top) (Or.inr hprod_ne_zero)]
  have hch_ne_zero : (Nat.choose n k.val : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  rw [mul_assoc, mul_comm ((Nat.factorial k.val * Nat.factorial (n - k.val) : ℝ≥0∞)⁻¹),
    ← mul_assoc, ENNReal.inv_mul_cancel hch_ne_zero (ENNReal.natCast_ne_top _), one_mul]

lemma finitePoissonLaw_add_lintegral (μ₁ μ₂ : FiniteMeasure ℝ)
    (f : FiniteMeasure ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p : FiniteMeasure ℝ × FiniteMeasure ℝ, f (p.1 + p.2)
      ∂((finitePoissonLaw μ₁).prod (finitePoissonLaw μ₂)) =
    ∫⁻ X, f X ∂(finitePoissonLaw (μ₁ + μ₂)) := by
  have hcomp : Measurable (fun p : FiniteMeasure ℝ × FiniteMeasure ℝ => f (p.1 + p.2)) :=
    hf.comp measurable_finiteMeasure_add
  rw [lintegral_prod _ hcomp.aemeasurable]
  have hinner : ∀ X₁ : FiniteMeasure ℝ,
      ∫⁻ X₂, f (X₁ + X₂) ∂(finitePoissonLaw μ₂) =
        ENNReal.ofReal (Real.exp (-(μ₂.mass : ℝ))) *
          ∑' n₂ : ℕ, ((Nat.factorial n₂ : ℝ≥0∞))⁻¹ *
            ∫⁻ y : Fin n₂ → ℝ, f (X₁ + weightedEmpirical n₂ y)
              ∂(Measure.pi (fun _ : Fin n₂ => (μ₂ : Measure ℝ))) := fun X₁ =>
    finitePoissonLaw_lintegral_unnormalized μ₂ (fun X₂ => f (X₁ + X₂))
      (hf.comp (measurable_finiteMeasure_add.comp (measurable_const.prodMk measurable_id)))
  simp_rw [hinner]
  have hmeas_sum : Measurable (fun X₁ : FiniteMeasure ℝ =>
      ∑' n₂ : ℕ, ((Nat.factorial n₂ : ℝ≥0∞))⁻¹ *
        ∫⁻ y : Fin n₂ → ℝ, f (X₁ + weightedEmpirical n₂ y)
          ∂(Measure.pi (fun _ : Fin n₂ => (μ₂ : Measure ℝ)))) := by
    refine measurable_tsum_ennreal _ (fun n₂ => ?_)
    refine Measurable.const_mul ?_ _
    refine Measurable.lintegral_prod_right'
      (f := fun p : FiniteMeasure ℝ × (Fin n₂ → ℝ) => f (p.1 + weightedEmpirical n₂ p.2)) ?_
    exact hf.comp (measurable_finiteMeasure_add.comp
      (measurable_fst.prodMk ((measurable_weightedEmpirical n₂).comp measurable_snd)))
  rw [lintegral_const_mul _ hmeas_sum]
  rw [finitePoissonLaw_lintegral_unnormalized μ₁ _ hmeas_sum]
  rw [finitePoissonLaw_lintegral_unnormalized (μ₁ + μ₂) f hf]
  have hexp : ENNReal.ofReal (Real.exp (-(μ₂.mass : ℝ))) *
      ENNReal.ofReal (Real.exp (-(μ₁.mass : ℝ))) =
      ENNReal.ofReal (Real.exp (-((μ₁ + μ₂).mass : ℝ))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    have hmass_enn : ((μ₁ + μ₂).mass : ℝ≥0∞) = ((μ₁.mass + μ₂.mass : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_add, FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass,
        FiniteMeasure.ennreal_mass, FiniteMeasure.toMeasure_add]
      exact add_apply _ _ Set.univ
    have hmass_nn : (μ₁ + μ₂).mass = μ₁.mass + μ₂.mass := ENNReal.coe_inj.mp hmass_enn
    have hmass : ((μ₁ + μ₂).mass : ℝ) = (μ₁.mass : ℝ) + (μ₂.mass : ℝ) := by
      rw [hmass_nn, NNReal.coe_add]
    linarith
  rw [← mul_assoc, hexp]
  refine congrArg (ENNReal.ofReal (Real.exp (-((μ₁ + μ₂).mass : ℝ))) * ·) ?_
  have hlhs : ∀ n₁ : ℕ,
      ∫⁻ x : Fin n₁ → ℝ,
        (∑' n₂ : ℕ, ((Nat.factorial n₂ : ℝ≥0∞))⁻¹ *
          ∫⁻ y : Fin n₂ → ℝ, f (weightedEmpirical n₁ x + weightedEmpirical n₂ y)
            ∂(Measure.pi (fun _ : Fin n₂ => (μ₂ : Measure ℝ))))
        ∂(Measure.pi (fun _ : Fin n₁ => (μ₁ : Measure ℝ))) =
      ∑' n₂ : ℕ, ((Nat.factorial n₂ : ℝ≥0∞))⁻¹ *
        ∫⁻ x : Fin n₁ → ℝ,
          (∫⁻ y : Fin n₂ → ℝ, f (weightedEmpirical n₁ x + weightedEmpirical n₂ y)
            ∂(Measure.pi (fun _ : Fin n₂ => (μ₂ : Measure ℝ))))
          ∂(Measure.pi (fun _ : Fin n₁ => (μ₁ : Measure ℝ))) := by
    intro n₁
    have hterm : ∀ n₂ : ℕ, Measurable (fun x : Fin n₁ → ℝ =>
        ∫⁻ y : Fin n₂ → ℝ, f (weightedEmpirical n₁ x + weightedEmpirical n₂ y)
          ∂(Measure.pi (fun _ : Fin n₂ => (μ₂ : Measure ℝ)))) := by
      intro n₂
      refine Measurable.lintegral_prod_right'
        (f := fun p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) =>
          f (weightedEmpirical n₁ p.1 + weightedEmpirical n₂ p.2)) ?_
      exact hf.comp (measurable_finiteMeasure_add.comp
        (((measurable_weightedEmpirical n₁).comp measurable_fst).prodMk
          ((measurable_weightedEmpirical n₂).comp measurable_snd)))
    rw [lintegral_tsum (fun n₂ => ((hterm n₂).const_mul _).aemeasurable)]
    refine tsum_congr (fun n₂ => ?_)
    rw [lintegral_const_mul _ (hterm n₂)]
  have hlhs2 : (∑' n₁ : ℕ, ((Nat.factorial n₁ : ℝ≥0∞))⁻¹ * ∫⁻ x : Fin n₁ → ℝ, (∑' n₂ : ℕ, ((Nat.factorial n₂ : ℝ≥0∞))⁻¹ * ∫⁻ y : Fin n₂ → ℝ, f (weightedEmpirical n₁ x + weightedEmpirical n₂ y) ∂(Measure.pi (fun _ : Fin n₂ => (μ₂ : Measure ℝ)))) ∂(Measure.pi (fun _ : Fin n₁ => (μ₁ : Measure ℝ)))) = ∑' n₁ : ℕ, ∑' n₂ : ℕ, ((Nat.factorial n₁ : ℝ≥0∞))⁻¹ * (((Nat.factorial n₂ : ℝ≥0∞))⁻¹ * ∫⁻ x : Fin n₁ → ℝ, (∫⁻ y : Fin n₂ → ℝ, f (weightedEmpirical n₁ x + weightedEmpirical n₂ y) ∂(Measure.pi (fun _ : Fin n₂ => (μ₂ : Measure ℝ)))) ∂(Measure.pi (fun _ : Fin n₁ => (μ₁ : Measure ℝ)))) := by
    refine tsum_congr (fun n₁ => ?_)
    rw [hlhs n₁, ← ENNReal.tsum_mul_left]
  rw [hlhs2]
  rw [tsum_nat_prod_eq_antidiag (fun a b =>
    ∫⁻ x : Fin a → ℝ,
      (∫⁻ y : Fin b → ℝ, f (weightedEmpirical a x + weightedEmpirical b y)
        ∂(Measure.pi (fun _ : Fin b => (μ₂ : Measure ℝ))))
      ∂(Measure.pi (fun _ : Fin a => (μ₁ : Measure ℝ))))]
  refine tsum_congr (fun n => ?_)
  refine congrArg (((Nat.factorial n : ℝ≥0∞))⁻¹ * ·) ?_
  have hcoe : ((μ₁ + μ₂ : FiniteMeasure ℝ) : Measure ℝ) = (μ₁ : Measure ℝ) + (μ₂ : Measure ℝ) :=
    FiniteMeasure.toMeasure_add μ₁ μ₂
  rw [hcoe, lintegral_pi_add_weightedEmpirical (μ₁ : Measure ℝ) (μ₂ : Measure ℝ) n f hf]

lemma finitePoissonLaw_add (μ₁ μ₂ : FiniteMeasure ℝ) :
    Measure.map (fun p : FiniteMeasure ℝ × FiniteMeasure ℝ => p.1 + p.2)
      ((finitePoissonLaw μ₁).prod (finitePoissonLaw μ₂)) =
    finitePoissonLaw (μ₁ + μ₂) := by
  ext s hs
  rw [Measure.map_apply measurable_finiteMeasure_add hs]
  have h1 := finitePoissonLaw_add_lintegral μ₁ μ₂ (s.indicator 1) (measurable_const.indicator hs)
  rw [lintegral_indicator_one hs] at h1
  have h2 : ∫⁻ p : FiniteMeasure ℝ × FiniteMeasure ℝ, s.indicator 1 (p.1 + p.2)
      ∂((finitePoissonLaw μ₁).prod (finitePoissonLaw μ₂)) =
      ((finitePoissonLaw μ₁).prod (finitePoissonLaw μ₂))
        ((fun p : FiniteMeasure ℝ × FiniteMeasure ℝ => p.1 + p.2) ⁻¹' s) := by
    rw [← lintegral_indicator_one (measurable_finiteMeasure_add hs)]
    refine lintegral_congr (fun p => ?_)
    by_cases hp : p.1 + p.2 ∈ s <;> simp [hp]
  rw [← h2, h1]

end PrimeGap186


namespace PrimeGap186

lemma ae_pi_of_ae (μ : Measure ℝ) [IsFiniteMeasure μ] {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂μ, P t) (hPm : MeasurableSet {t : ℝ | P t}) (n : ℕ) :
    ∀ᵐ x : Fin n → ℝ ∂(Measure.pi (fun _ : Fin n => μ)), ∀ i : Fin n, P (x i) := by
  induction n with
  | zero =>
    exact Filter.Eventually.of_forall (fun _ i => Fin.elim0 i)
  | succ n ih =>
    have hset : MeasurableSet {x : Fin (n + 1) → ℝ | ∀ i : Fin (n + 1), P (x i)} := by
      have heq : {x : Fin (n + 1) → ℝ | ∀ i : Fin (n + 1), P (x i)} =
          ⋂ i : Fin (n + 1), (fun x : Fin (n + 1) → ℝ => x i) ⁻¹' {t : ℝ | P t} := by
        ext x; simp
      rw [heq]
      exact MeasurableSet.iInter (fun i => hPm.preimage (measurable_pi_apply i))
    rw [ae_iff]
    have hind : Measure.pi (fun _ : Fin (n + 1) => μ) {x | ¬ ∀ i, P (x i)} =
        ∫⁻ x : Fin (n + 1) → ℝ, {x | ¬ ∀ i, P (x i)}.indicator 1 x
          ∂(Measure.pi (fun _ : Fin (n + 1) => μ)) :=
      (lintegral_indicator_one hset.compl).symm
    rw [hind, lintegral_pi_finSucc μ n (fun x => {x : Fin (n + 1) → ℝ | ¬ ∀ i, P (x i)}.indicator 1 x) (measurable_const.indicator hset.compl)]
    have hzero : (fun u : ℝ => ∫⁻ y : Fin n → ℝ, {x : Fin (n + 1) → ℝ | ¬ ∀ i, P (x i)}.indicator 1 (Fin.cons (α := fun _ => ℝ) u y)
          ∂(Measure.pi (fun _ : Fin n => μ))) =ᵐ[μ] (fun _ => (0 : ℝ≥0∞)) := by
      filter_upwards [hP] with u hu
      have hzero_y : (fun y : Fin n → ℝ => {x : Fin (n + 1) → ℝ | ¬ ∀ i, P (x i)}.indicator 1 (Fin.cons (α := fun _ => ℝ) u y))
          =ᵐ[Measure.pi (fun _ : Fin n => μ)] (fun _ => (0 : ℝ≥0∞)) := by
        filter_upwards [ih] with y hy
        have hall : ∀ i : Fin (n + 1), P (Fin.cons (α := fun _ => ℝ) u y i) := by
          intro i
          cases i using Fin.cases with
          | zero => exact hu
          | succ j => exact hy j
        simp [hall]
      rw [lintegral_congr_ae hzero_y, lintegral_zero]
    rw [lintegral_congr_ae hzero, lintegral_zero]

noncomputable def unweightedCount (X : FiniteMeasure ℝ) : Measure ℝ :=
  ((X : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).withDensity
    (fun t : ℝ => ENNReal.ofReal t⁻¹)

lemma unweightedCount_zero : unweightedCount 0 = 0 := by
  unfold unweightedCount
  simp

lemma unweightedCount_add (X Y : FiniteMeasure ℝ) :
    unweightedCount (X + Y) = unweightedCount X + unweightedCount Y := by
  unfold unweightedCount
  rw [FiniteMeasure.toMeasure_add, Measure.restrict_add, withDensity_add_measure]

lemma unweightedCount_weightedAtom {u : ℝ} (hu : 0 < u) :
    unweightedCount (weightedAtom u) = Measure.dirac u := by
  unfold unweightedCount weightedAtom
  ext s hs
  rw [withDensity_apply _ hs]
  let atom : FiniteMeasure ℝ := ⟨Measure.dirac u, inferInstance⟩
  have hcoe : ((u.toNNReal • atom : FiniteMeasure ℝ) : Measure ℝ) =
      (ENNReal.ofReal u) • Measure.dirac u := by
    ext t _
    rw [FiniteMeasure.toMeasure_smul, smul_apply, smul_apply, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
    simp [atom, ENNReal.ofReal]
  change (∫⁻ a in s, ENNReal.ofReal a⁻¹ ∂((u.toNNReal • atom : FiniteMeasure ℝ) : Measure ℝ).restrict (Set.Ioi 0)) = _
  classical
  have hinv : Measurable (fun a : ℝ => ENNReal.ofReal a⁻¹) := measurable_id.inv.ennreal_ofReal
  rw [hcoe, Measure.restrict_smul, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    Measure.restrict_restrict hs, setLIntegral_dirac' hinv (hs.inter measurableSet_Ioi)]
  have hmem : u ∈ s ∩ Set.Ioi (0 : ℝ) ↔ u ∈ s := ⟨fun h => h.1, fun h => ⟨h, hu⟩⟩
  by_cases hus : u ∈ s
  · rw [ite_eq_left_iff.mpr (fun h => (h (hmem.mpr hus)).elim), Measure.dirac_apply' _ hs,
      Set.indicator_of_mem hus, Pi.one_apply, ← ENNReal.ofReal_mul hu.le,
      mul_inv_cancel₀ hu.ne', ENNReal.ofReal_one]
  · rw [ite_eq_right_iff.mpr (fun h => (hus (hmem.mp h)).elim), mul_zero,
      Measure.dirac_apply' _ hs, Set.indicator_of_notMem hus]

lemma unweightedCount_weightedEmpirical {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    unweightedCount (weightedEmpirical n x) = ∑ i : Fin n, Measure.dirac (x i) := by
  induction n with
  | zero =>
    have hw : weightedEmpirical 0 x = 0 := by unfold weightedEmpirical; exact Finset.sum_empty
    rw [hw, unweightedCount_zero]
    exact Finset.sum_empty.symm
  | succ n ih =>
    have hcons : x = Fin.cons (x 0) (fun i : Fin n => x i.succ) := by
      ext i
      cases i using Fin.cases with
      | zero => simp
      | succ j => simp
    rw [hcons, weightedEmpirical_finSucc, unweightedCount_add,
      unweightedCount_weightedAtom (hx 0), ih (fun i => hx i.succ), Fin.sum_univ_succ]
    simp

lemma unweightedCount_weightedEmpirical_real_Ioi_zero {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) :
    (unweightedCount (weightedEmpirical n x)).real (Set.Ioi (0 : ℝ)) = (n : ℝ) := by
  rw [unweightedCount_weightedEmpirical hx, Measure.real]
  have hsum : (∑ i : Fin n, Measure.dirac (x i)) (Set.Ioi (0 : ℝ)) = (n : ℝ≥0∞) := by
    rw [← Measure.sum_fintype, Measure.sum_apply _ measurableSet_Ioi, tsum_fintype]
    have h1 : ∀ i : Fin n, Measure.dirac (x i) (Set.Ioi (0 : ℝ)) = 1 := fun i => by
      rw [Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_of_mem (hx i), Pi.one_apply]
    simp [h1]
  rw [hsum, ENNReal.toReal_natCast]

lemma physicalSourceCountMeasure_eq_sum {d : ℕ} (X : Fin d → FiniteMeasure ℝ) :
    physicalSourceCountMeasure X = ∑ i : Fin d, unweightedCount (X i) := by
  unfold physicalSourceCountMeasure unweightedCount
  induction d with
  | zero =>
    simp
  | succ d ih =>
    rw [Fin.sum_univ_succ, Measure.restrict_add, withDensity_add_measure, Fin.sum_univ_succ]
    congr 1
    exact ih (fun i => X i.succ)

lemma measurable_lintegral_finiteMeasure_prod (G : FiniteMeasure ℝ × ℝ → ℝ≥0∞)
    (hG : Measurable G) :
    Measurable (fun X : FiniteMeasure ℝ => ∫⁻ q, G (X, q) ∂(X : Measure ℝ)) := by
  let S : ℕ → Set (FiniteMeasure ℝ) := fun n =>
    {X | (n : ℝ≥0) ≤ X.mass ∧ X.mass < (n + 1 : ℝ≥0)}
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := by
    intro n
    have hmass : Measurable (fun X : FiniteMeasure ℝ => X.mass) := by
      have heq : (fun X : FiniteMeasure ℝ => X.mass) =
          fun X : FiniteMeasure ℝ => ((X : Measure ℝ) Set.univ).toNNReal := by
        ext X
        rw [← FiniteMeasure.ennreal_mass, ENNReal.toNNReal_coe]
      rw [heq]
      exact ((Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe).ennreal_toNNReal
    exact (measurableSet_Ici.preimage hmass).inter (measurableSet_Iio.preimage hmass)
  let κn : ℕ → ProbabilityTheory.Kernel (FiniteMeasure ℝ) ℝ := fun n =>
    ⟨fun X => if X ∈ S n then (X : Measure ℝ) else 0, by
      refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
      have hfun : (fun X : FiniteMeasure ℝ => (if X ∈ S n then (X : Measure ℝ) else 0) s) =
          (S n).indicator (fun X => (X : Measure ℝ) s) := by
        ext X; by_cases hX : X ∈ S n <;> simp [hX]
      rw [hfun]
      exact ((Measure.measurable_coe hs).comp measurable_subtype_coe).indicator (hS_meas n)⟩
  have hfin : ∀ n : ℕ, ProbabilityTheory.IsFiniteKernel (κn n) := fun n => by
    refine ⟨n + 1, ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top n, ENNReal.one_lt_top⟩, fun X => ?_⟩
    show (if X ∈ S n then (X : Measure ℝ) else 0) Set.univ ≤ (n : ℝ≥0∞) + 1
    by_cases hX : X ∈ S n
    · rw [ite_eq_left_iff.mpr (fun h => (h hX).elim), ← FiniteMeasure.ennreal_mass]
      have hlt : X.mass < (n + 1 : ℝ≥0) := hX.2
      have hle : (X.mass : ℝ≥0∞) ≤ ((n + 1 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hlt.le
      simpa using hle
    · simp [hX]
  let κ : ProbabilityTheory.Kernel (FiniteMeasure ℝ) ℝ := ProbabilityTheory.Kernel.sum κn
  have hκ_eq : ∀ X : FiniteMeasure ℝ, κ X = (X : Measure ℝ) := by
    intro X
    let m : ℕ := ⌊(X.mass : ℝ)⌋₊
    have hm_mem : X ∈ S m := by
      refine ⟨?_, ?_⟩
      · exact_mod_cast Nat.floor_le (NNReal.coe_nonneg X.mass)
      · exact_mod_cast Nat.lt_floor_add_one (X.mass : ℝ)
    have hother : ∀ n : ℕ, n ≠ m → κn n X = 0 := by
      intro n hne
      have hnot : X ∉ S n := by
        intro hmem
        have h1 : (n : ℝ) ≤ (X.mass : ℝ) := by exact_mod_cast hmem.1
        have h2 : (X.mass : ℝ) < (n : ℝ) + 1 := by exact_mod_cast hmem.2
        have h3 : (m : ℝ) ≤ (X.mass : ℝ) := by exact_mod_cast hm_mem.1
        have h4 : (X.mass : ℝ) < (m : ℝ) + 1 := by exact_mod_cast hm_mem.2
        have hnm : n = m := by
          have hnm1 : n < m + 1 := by exact_mod_cast lt_of_le_of_lt h1 h4
          have hnm2 : m < n + 1 := by exact_mod_cast lt_of_le_of_lt h3 h2
          omega
        exact hne hnm
      show (if X ∈ S n then (X : Measure ℝ) else 0) = 0
      rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim)]
    ext s hs
    rw [ProbabilityTheory.Kernel.sum_apply, Measure.sum_apply _ hs]
    rw [tsum_eq_single m (fun n hne => by rw [hother n hne]; rfl)]
    show (if X ∈ S m then (X : Measure ℝ) else 0) s = (X : Measure ℝ) s
    rw [ite_eq_left_iff.mpr (fun h => (h hm_mem).elim)]
  have heq : (fun X : FiniteMeasure ℝ => ∫⁻ q, G (X, q) ∂(X : Measure ℝ)) =
      fun X : FiniteMeasure ℝ => ∫⁻ q, G (X, q) ∂(κ X) := by
    ext X; rw [hκ_eq X]
  rw [heq]
  exact Measurable.lintegral_kernel_prod_right' (κ := κ) hG

lemma measurable_lintegral_unweightedCount (F : FiniteMeasure ℝ → ℝ → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun X : FiniteMeasure ℝ => ∫⁻ q, F X q ∂(unweightedCount X)) := by
  have heq : (fun X : FiniteMeasure ℝ => ∫⁻ q, F X q ∂(unweightedCount X)) =
      fun X : FiniteMeasure ℝ =>
        ∫⁻ q, {p : FiniteMeasure ℝ × ℝ | p.2 ∈ Set.Ioi (0 : ℝ)}.indicator
          (fun p => ENNReal.ofReal p.2⁻¹ * F p.1 p.2) (X, q) ∂(X : Measure ℝ) := by
    ext X
    unfold unweightedCount
    have hinv : Measurable (fun t : ℝ => ENNReal.ofReal t⁻¹) := measurable_id.inv.ennreal_ofReal
    have hFX : Measurable (fun q : ℝ => F X q) := hF.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_withDensity_eq_lintegral_mul _ hinv hFX]
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr (fun q => ?_)
    by_cases hq : q ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hq,
        Set.indicator_of_mem (show (X, q) ∈ {p : FiniteMeasure ℝ × ℝ | p.2 ∈ Set.Ioi (0 : ℝ)} from hq)]
      rfl
    · rw [Set.indicator_of_notMem hq,
        Set.indicator_of_notMem (show (X, q) ∉ {p : FiniteMeasure ℝ × ℝ | p.2 ∈ Set.Ioi (0 : ℝ)} from hq)]
  rw [heq]
  have hset : MeasurableSet {p : FiniteMeasure ℝ × ℝ | p.2 ∈ Set.Ioi (0 : ℝ)} :=
    measurableSet_Ioi.preimage measurable_snd
  exact measurable_lintegral_finiteMeasure_prod _
    (((measurable_snd.inv.ennreal_ofReal).mul hF).indicator hset)

lemma finitePoissonLaw_mecke_one (μ : FiniteMeasure ℝ)
    (hμ_pos : (μ : Measure ℝ) (Set.Iic (0 : ℝ)) = 0)
    (F : FiniteMeasure ℝ → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    ∫⁻ X, (∫⁻ q, F X q ∂(unweightedCount X)) ∂(finitePoissonLaw μ) =
      ∫⁻ q, (∫⁻ X, F (X + weightedAtom q) q ∂(finitePoissonLaw μ)) ∂(μ : Measure ℝ) := by
  rw [finitePoissonLaw_lintegral_unnormalized μ _ (measurable_lintegral_unweightedCount F hF)]
  have hinner_rhs : ∀ q : ℝ,
      ∫⁻ X, F (X + weightedAtom q) q ∂(finitePoissonLaw μ) =
        ENNReal.ofReal (Real.exp (-(μ.mass : ℝ))) *
          ∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ *
            ∫⁻ x : Fin n → ℝ, F (weightedEmpirical n x + weightedAtom q) q
              ∂(Measure.pi (fun _ : Fin n => (μ : Measure ℝ))) := fun q =>
    finitePoissonLaw_lintegral_unnormalized μ (fun X => F (X + weightedAtom q) q)
      (hF.comp ((measurable_finiteMeasure_add.comp (measurable_id.prodMk measurable_const)).prodMk measurable_const))
  simp_rw [hinner_rhs]
  have hmeas_q : ∀ n : ℕ, Measurable (fun q : ℝ =>
      ∫⁻ x : Fin n → ℝ, F (weightedEmpirical n x + weightedAtom q) q
        ∂(Measure.pi (fun _ : Fin n => (μ : Measure ℝ)))) := by
    intro n
    refine Measurable.lintegral_prod_right'
      (f := fun p : ℝ × (Fin n → ℝ) => F (weightedEmpirical n p.2 + weightedAtom p.1) p.1) ?_
    exact hF.comp ((measurable_finiteMeasure_add.comp
      (((measurable_weightedEmpirical n).comp measurable_snd).prodMk
        (measurable_weightedAtom.comp measurable_fst))).prodMk measurable_fst)
  rw [lintegral_const_mul _ (measurable_tsum_ennreal _ (fun n => (hmeas_q n).const_mul _))]
  refine congrArg (ENNReal.ofReal (Real.exp (-(μ.mass : ℝ))) * ·) ?_
  rw [lintegral_tsum (fun n => ((hmeas_q n).const_mul _).aemeasurable)]
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  have hzero : ((Nat.factorial 0 : ℝ≥0∞))⁻¹ *
      ∫⁻ x : Fin 0 → ℝ, (∫⁻ q, F (weightedEmpirical 0 x) q ∂(unweightedCount (weightedEmpirical 0 x)))
        ∂(Measure.pi (fun _ : Fin 0 => (μ : Measure ℝ))) = 0 := by
    have h0 : ∀ x : Fin 0 → ℝ, weightedEmpirical 0 x = 0 := fun x => by
      unfold weightedEmpirical; exact Finset.sum_empty
    simp_rw [h0, unweightedCount_zero, lintegral_zero_measure]
    simp
  rw [hzero, zero_add]
  refine tsum_congr (fun n => ?_)
  rw [lintegral_const_mul _ (hmeas_q n)]
  have hcoord : ∀ᵐ t : ℝ ∂(μ : Measure ℝ), 0 < t := by
    rw [ae_iff]
    have hset : {t : ℝ | ¬ 0 < t} = Set.Iic (0 : ℝ) := by ext t; simp
    rw [hset]
    exact hμ_pos
  have hae_pos : ∀ᵐ x : Fin (n + 1) → ℝ ∂(Measure.pi (fun _ : Fin (n + 1) => (μ : Measure ℝ))),
      ∀ i : Fin (n + 1), 0 < x i :=
    ae_pi_of_ae (μ : Measure ℝ) hcoord measurableSet_Ioi (n + 1)
  have hcongr :
      ∫⁻ x : Fin (n + 1) → ℝ,
        (∫⁻ q, F (weightedEmpirical (n + 1) x) q ∂(unweightedCount (weightedEmpirical (n + 1) x)))
        ∂(Measure.pi (fun _ : Fin (n + 1) => (μ : Measure ℝ))) =
      ∫⁻ x : Fin (n + 1) → ℝ,
        (∑ i : Fin (n + 1), F (weightedEmpirical (n + 1) x) (x i))
        ∂(Measure.pi (fun _ : Fin (n + 1) => (μ : Measure ℝ))) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae_pos] with x hx
    rw [unweightedCount_weightedEmpirical hx, ← Measure.sum_fintype, lintegral_sum_measure, tsum_fintype]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact lintegral_dirac' _ (hF.comp (measurable_const.prodMk measurable_id))
  rw [hcongr]
  have hterm_meas : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
      Measurable (fun x : Fin (n + 1) → ℝ => F (weightedEmpirical (n + 1) x) (x i)) := fun i _ =>
    hF.comp ((measurable_weightedEmpirical (n + 1)).prodMk (measurable_pi_apply i))
  rw [lintegral_finset_sum_ennreal _ _ hterm_meas]
  have hterm_eq : ∀ i : Fin (n + 1),
      ∫⁻ x : Fin (n + 1) → ℝ, F (weightedEmpirical (n + 1) x) (x i)
        ∂(Measure.pi (fun _ : Fin (n + 1) => (μ : Measure ℝ))) =
      ∫⁻ q : ℝ, (∫⁻ y : Fin n → ℝ, F (weightedEmpirical n y + weightedAtom q) q
        ∂(Measure.pi (fun _ : Fin n => (μ : Measure ℝ)))) ∂(μ : Measure ℝ) := by
    intro i
    rw [lintegral_pi_finSuccAbove (μ : Measure ℝ) i _ (hterm_meas i (Finset.mem_univ i))]
    refine lintegral_congr (fun q => lintegral_congr (fun y => ?_))
    rw [weightedEmpirical_finSuccAbove, Fin.insertNth_apply_same, add_comm]
  simp_rw [hterm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc]
  refine congrArg (· * ∫⁻ q : ℝ, (∫⁻ y : Fin n → ℝ, F (weightedEmpirical n y + weightedAtom q) q
    ∂(Measure.pi (fun _ : Fin n => (μ : Measure ℝ)))) ∂(μ : Measure ℝ)) ?_
  rw [Nat.factorial_succ, Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
    (Or.inl (ENNReal.natCast_ne_top _)), mul_comm (((n.succ : ℕ) : ℝ≥0∞)⁻¹), mul_assoc]
  have hsucc : ((n + 1 : ℕ) : ℝ≥0∞) = ((n.succ : ℕ) : ℝ≥0∞) := rfl
  rw [hsucc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) (ENNReal.natCast_ne_top _),
    mul_one]

lemma measurable_unweightedCount_real_Ioi_zero :
    Measurable (fun X : FiniteMeasure ℝ => (unweightedCount X).real (Set.Ioi (0 : ℝ))) := by
  have heq : (fun X : FiniteMeasure ℝ => (unweightedCount X).real (Set.Ioi (0 : ℝ))) =
      fun X : FiniteMeasure ℝ => (∫⁻ q, (Set.Ioi (0 : ℝ)).indicator 1 q ∂(unweightedCount X)).toReal := by
    ext X
    rw [lintegral_indicator_one measurableSet_Ioi, Measure.real]
  rw [heq]
  have h1 : Measurable (fun X : FiniteMeasure ℝ => ∫⁻ q, (Set.Ioi (0 : ℝ)).indicator 1 q ∂(unweightedCount X)) :=
    measurable_lintegral_unweightedCount (fun _ q => (Set.Ioi (0 : ℝ)).indicator 1 q)
      ((measurable_const.indicator measurableSet_Ioi).comp measurable_snd)
  exact h1.ennreal_toReal

lemma lintegral_pi_finAdd (ν : Measure ℝ) [SigmaFinite ν] (m k : ℕ)
    (g : (Fin (m + k) → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x : Fin (m + k) → ℝ, g x ∂(Measure.pi (fun _ : Fin (m + k) => ν)) =
      ∫⁻ u : Fin m → ℝ, (∫⁻ y : Fin k → ℝ, g (Fin.append u y)
        ∂(Measure.pi (fun _ : Fin k => ν))) ∂(Measure.pi (fun _ : Fin m => ν)) := by
  induction m with
  | zero =>
    have hprob : Measure.pi (fun _ : Fin 0 => ν) Set.univ = 1 := by
      rw [measure_pi_fin_zero_eq ν (Measure.dirac 0)]
      exact measure_univ
    have hcast : ∀ (u : Fin 0 → ℝ) (y : Fin k → ℝ),
        Fin.append u y = fun i : Fin (0 + k) => y (Fin.cast (Nat.zero_add k) i) := by
      intro u y; ext ⟨i, hi⟩
      simp [Fin.append, Fin.addCases]
    have hconst : ∀ u : Fin 0 → ℝ,
        ∫⁻ y : Fin k → ℝ, g (Fin.append u y) ∂(Measure.pi (fun _ : Fin k => ν)) =
        ∫⁻ x : Fin (0 + k) → ℝ, g x ∂(Measure.pi (fun _ : Fin (0 + k) => ν)) := by
      intro u
      simp_rw [hcast u]
      let e : Fin (0 + k) ≃ Fin k := finCongr (Nat.zero_add k)
      have hmp := measurePreserving_piCongrLeft (fun _ : Fin (0 + k) => ν) e.symm
      rw [← hmp.lintegral_comp_emb
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (0 + k) => ℝ) e.symm).measurableEmbedding g]
      refine lintegral_congr (fun y => ?_)
      congr 1
    simp_rw [hconst, lintegral_const, hprob, mul_one]
  | succ m ih =>
    have hcast_eq : m + 1 + k = (m + k) + 1 := by omega
    let e : Fin (m + 1 + k) ≃ Fin (m + k + 1) := finCongr hcast_eq
    have hstep1 :
        ∫⁻ x : Fin (m + 1 + k) → ℝ, g x ∂(Measure.pi (fun _ : Fin (m + 1 + k) => ν)) =
        ∫⁻ a : ℝ, (∫⁻ z : Fin (m + k) → ℝ,
          g (fun i : Fin (m + 1 + k) =>
            (Fin.cons (α := fun _ => ℝ) a z) (Fin.cast hcast_eq i))
          ∂(Measure.pi (fun _ : Fin (m + k) => ν))) ∂ν := by
      have hmp := measurePreserving_piCongrLeft (fun _ : Fin (m + 1 + k) => ν) e.symm
      rw [← hmp.lintegral_comp_emb
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1 + k) => ℝ) e.symm).measurableEmbedding g]
      have hg' : Measurable (fun x : Fin (m + k + 1) → ℝ =>
          g ((MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1 + k) => ℝ) e.symm) x)) :=
        hg.comp (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1 + k) => ℝ) e.symm).measurable
      rw [lintegral_pi_finSucc ν (m + k) _ hg']
      refine lintegral_congr (fun a => lintegral_congr (fun z => ?_))
      congr 1
    rw [hstep1]
    have hmeas_u : Measurable (fun u : Fin (m + 1) → ℝ =>
        ∫⁻ y : Fin k → ℝ, g (Fin.append u y) ∂(Measure.pi (fun _ : Fin k => ν))) := by
      refine Measurable.lintegral_prod_right'
        (f := fun p : (Fin (m + 1) → ℝ) × (Fin k → ℝ) => g (Fin.append p.1 p.2)) ?_
      have happ : Measurable (fun p : (Fin (m + 1) → ℝ) × (Fin k → ℝ) => Fin.append p.1 p.2) := by
        refine Measurable.of_eval (fun i => ?_)
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · convert (measurable_pi_apply j).comp measurable_fst using 1
          ext p; exact Fin.append_left p.1 p.2 j
        · convert (measurable_pi_apply j).comp measurable_snd using 1
          ext p; exact Fin.append_right p.1 p.2 j
      exact hg.comp happ
    rw [lintegral_pi_finSucc ν m _ hmeas_u]
    refine lintegral_congr (fun a => ?_)
    have hinner_meas : Measurable (fun z : Fin (m + k) → ℝ =>
        g (fun i : Fin (m + 1 + k) =>
          (Fin.cons (α := fun _ => ℝ) a z) (Fin.cast hcast_eq i))) := by
      refine hg.comp (Measurable.of_eval (fun i => ?_))
      set j : Fin (m + k + 1) := Fin.cast hcast_eq i
      cases j using Fin.cases with
      | zero => simp [measurable_const]
      | succ j' => simp [measurable_pi_apply]
    rw [ih _ hinner_meas]
    refine lintegral_congr (fun u => lintegral_congr (fun y => ?_))
    congr 1
    ext ⟨i, hi⟩
    by_cases h0 : i = 0
    · subst h0
      simp [Fin.append, Fin.addCases, Fin.cons]
      rfl
    · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      by_cases hlt : i' < m
      · have hlt1 : i' + 1 < m + 1 := Nat.succ_lt_succ hlt
        have hlt2 : i' < m + k := lt_of_lt_of_le hlt (Nat.le_add_right m k)
        simp [Fin.append, Fin.addCases, Fin.cons, hlt, hlt1]
      · have hge1 : ¬ (i' + 1 < m + 1) := fun h => hlt (Nat.lt_of_succ_lt_succ h)
        have hsub : i' + 1 - (m + 1) = i' - m := Nat.succ_sub_succ_eq_sub i' m
        simp [Fin.append, Fin.addCases, Fin.cons, hlt, hge1, hsub]

lemma finitePoissonLaw_factorial_moment (μ : FiniteMeasure ℝ)
    (hμ_pos : (μ : Measure ℝ) (Set.Iic (0 : ℝ)) = 0)
    (m : ℕ) (f : FiniteMeasure ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ X, (Nat.choose ⌊(unweightedCount X).real (Set.Ioi (0 : ℝ))⌋₊ m : ℝ≥0∞) * f X
        ∂(finitePoissonLaw μ) =
      ((Nat.factorial m : ℝ≥0∞))⁻¹ *
        ∫⁻ u : Fin m → ℝ,
          (∫⁻ X, f (X + weightedEmpirical m u) ∂(finitePoissonLaw μ))
          ∂(Measure.pi (fun _ : Fin m => (μ : Measure ℝ))) := by
  have hch_meas : Measurable (fun X : FiniteMeasure ℝ =>
      (Nat.choose ⌊(unweightedCount X).real (Set.Ioi (0 : ℝ))⌋₊ m : ℝ≥0∞) * f X) := by
    have hfl : Measurable (fun X : FiniteMeasure ℝ =>
        (Nat.choose ⌊(unweightedCount X).real (Set.Ioi (0 : ℝ))⌋₊ m : ℝ≥0∞)) :=
      (measurable_from_top (f := fun k : ℕ => (Nat.choose k m : ℝ≥0∞))).comp
        (Nat.measurable_floor.comp measurable_unweightedCount_real_Ioi_zero)
    exact hfl.mul hf
  rw [finitePoissonLaw_lintegral_unnormalized μ _ hch_meas]
  have hinner_rhs : ∀ u : Fin m → ℝ,
      ∫⁻ X, f (X + weightedEmpirical m u) ∂(finitePoissonLaw μ) =
        ENNReal.ofReal (Real.exp (-(μ.mass : ℝ))) *
          ∑' k : ℕ, ((Nat.factorial k : ℝ≥0∞))⁻¹ *
            ∫⁻ y : Fin k → ℝ, f (weightedEmpirical k y + weightedEmpirical m u)
              ∂(Measure.pi (fun _ : Fin k => (μ : Measure ℝ))) := fun u =>
    finitePoissonLaw_lintegral_unnormalized μ (fun X => f (X + weightedEmpirical m u))
      (hf.comp (measurable_finiteMeasure_add.comp (measurable_id.prodMk measurable_const)))
  simp_rw [hinner_rhs]
  have hmeas_u : ∀ k : ℕ, Measurable (fun u : Fin m → ℝ =>
      ∫⁻ y : Fin k → ℝ, f (weightedEmpirical k y + weightedEmpirical m u)
        ∂(Measure.pi (fun _ : Fin k => (μ : Measure ℝ)))) := by
    intro k
    refine Measurable.lintegral_prod_right'
      (f := fun p : (Fin m → ℝ) × (Fin k → ℝ) => f (weightedEmpirical k p.2 + weightedEmpirical m p.1)) ?_
    exact hf.comp (measurable_finiteMeasure_add.comp
      (((measurable_weightedEmpirical k).comp measurable_snd).prodMk
        ((measurable_weightedEmpirical m).comp measurable_fst)))
  rw [lintegral_const_mul _ (measurable_tsum_ennreal _ (fun k => (hmeas_u k).const_mul _))]
  rw [← mul_assoc, mul_comm (((Nat.factorial m : ℝ≥0∞))⁻¹), mul_assoc]
  refine congrArg (ENNReal.ofReal (Real.exp (-(μ.mass : ℝ))) * ·) ?_
  rw [lintegral_tsum (fun k => ((hmeas_u k).const_mul _).aemeasurable), ← ENNReal.tsum_mul_left]
  have hcoord : ∀ᵐ t : ℝ ∂(μ : Measure ℝ), 0 < t := by
    rw [ae_iff]
    have hset : {t : ℝ | ¬ 0 < t} = Set.Iic (0 : ℝ) := by ext t; simp
    rw [hset]
    exact hμ_pos
  have hlhs_congr : ∀ n : ℕ,
      ∫⁻ x : Fin n → ℝ,
        (Nat.choose ⌊(unweightedCount (weightedEmpirical n x)).real (Set.Ioi (0 : ℝ))⌋₊ m : ℝ≥0∞) *
          f (weightedEmpirical n x)
        ∂(Measure.pi (fun _ : Fin n => (μ : Measure ℝ))) =
      (Nat.choose n m : ℝ≥0∞) *
        ∫⁻ x : Fin n → ℝ, f (weightedEmpirical n x)
          ∂(Measure.pi (fun _ : Fin n => (μ : Measure ℝ))) := by
    intro n
    have hae_pos : ∀ᵐ x : Fin n → ℝ ∂(Measure.pi (fun _ : Fin n => (μ : Measure ℝ))),
        ∀ i : Fin n, 0 < x i :=
      ae_pi_of_ae (μ : Measure ℝ) hcoord measurableSet_Ioi n
    have hfw : Measurable (fun x : Fin n → ℝ => f (weightedEmpirical n x)) := hf.comp (measurable_weightedEmpirical n)
    rw [← lintegral_const_mul _ hfw]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_pos] with x hx
    rw [unweightedCount_weightedEmpirical_real_Ioi_zero hx, Nat.floor_natCast]
  simp_rw [hlhs_congr]
  have hdrop : (∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞))⁻¹ *
      ((Nat.choose n m : ℝ≥0∞) *
        ∫⁻ x : Fin n → ℝ, f (weightedEmpirical n x)
          ∂(Measure.pi (fun _ : Fin n => (μ : Measure ℝ))))) =
      ∑' k : ℕ, ((Nat.factorial (m + k) : ℝ≥0∞))⁻¹ *
        ((Nat.choose (m + k) m : ℝ≥0∞) *
          ∫⁻ x : Fin (m + k) → ℝ, f (weightedEmpirical (m + k) x)
            ∂(Measure.pi (fun _ : Fin (m + k) => (μ : Measure ℝ)))) := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun k => m + k.val) ?_ ?_ ?_
    · intro a b hab
      exact Subtype.ext (Nat.add_left_cancel hab)
    · intro n hn
      simp only [Function.mem_support, ne_eq] at hn
      have hmn : m ≤ n := by
        by_contra hlt
        have hlt' : n < m := Nat.lt_of_not_ge hlt
        rw [Nat.choose_eq_zero_of_lt hlt', Nat.cast_zero, zero_mul, mul_zero] at hn
        exact hn rfl
      refine ⟨⟨n - m, ?_⟩, Nat.add_sub_of_le hmn⟩
      simp only [Function.mem_support, ne_eq]
      rwa [Nat.add_sub_of_le hmn]
    · intro k; rfl
  rw [hdrop]
  refine tsum_congr (fun k => ?_)
  rw [lintegral_const_mul _ (hmeas_u k)]
  rw [lintegral_pi_finAdd (μ : Measure ℝ) m k (fun x => f (weightedEmpirical (m + k) x))
    (hf.comp (measurable_weightedEmpirical (m + k)))]
  have hswap :
      (∫⁻ u : Fin m → ℝ,
        (∫⁻ y : Fin k → ℝ, f (weightedEmpirical (m + k) (Fin.append u y))
          ∂(Measure.pi (fun _ : Fin k => (μ : Measure ℝ))))
        ∂(Measure.pi (fun _ : Fin m => (μ : Measure ℝ)))) =
      ∫⁻ u : Fin m → ℝ,
        (∫⁻ y : Fin k → ℝ, f (weightedEmpirical k y + weightedEmpirical m u)
          ∂(Measure.pi (fun _ : Fin k => (μ : Measure ℝ))))
        ∂(Measure.pi (fun _ : Fin m => (μ : Measure ℝ))) := by
    refine lintegral_congr (fun u => lintegral_congr (fun y => ?_))
    rw [weightedEmpirical_finAdd, add_comm]
  rw [hswap, ← mul_assoc, ← mul_assoc]
  refine congrArg (· * ∫⁻ u : Fin m → ℝ,
    (∫⁻ y : Fin k → ℝ, f (weightedEmpirical k y + weightedEmpirical m u)
      ∂(Measure.pi (fun _ : Fin k => (μ : Measure ℝ))))
    ∂(Measure.pi (fun _ : Fin m => (μ : Measure ℝ)))) ?_
  have hchoose : (Nat.choose (m + k) m : ℝ≥0∞) *
      ((Nat.factorial m : ℝ≥0∞) * (Nat.factorial k : ℝ≥0∞)) =
      (Nat.factorial (m + k) : ℝ≥0∞) := by
    rw [← mul_assoc]
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m k)
    rw [Nat.add_sub_cancel_left] at h1
    exact_mod_cast h1
  have hfm : (Nat.factorial m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hfk : (Nat.factorial k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hprod_ne_zero : (Nat.factorial m : ℝ≥0∞) * (Nat.factorial k : ℝ≥0∞) ≠ 0 :=
    mul_ne_zero hfm hfk
  have hprod_ne_top : (Nat.factorial m : ℝ≥0∞) * (Nat.factorial k : ℝ≥0∞) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  have hch_ne_zero : (Nat.choose (m + k) m : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right m k)).ne'
  rw [← hchoose, ENNReal.mul_inv (Or.inr hprod_ne_top) (Or.inr hprod_ne_zero),
    mul_assoc, mul_comm ((Nat.factorial m * Nat.factorial k : ℝ≥0∞)⁻¹),
    ← mul_assoc, ENNReal.inv_mul_cancel hch_ne_zero (ENNReal.natCast_ne_top _), one_mul,
    ENNReal.mul_inv (Or.inl hfm) (Or.inl (ENNReal.natCast_ne_top _))]

end PrimeGap186


namespace PrimeGap186

lemma isFiniteMeasure_logIntensity_aux (a c : ℝ) (ha : 0 < a) :
    IsFiniteMeasure ((volume.restrict (Set.Ioc a c)).withDensity
      (fun u : ℝ => ENNReal.ofReal (1 / u))) := by
  apply isFiniteMeasure_withDensity
  apply ne_of_lt
  calc
    (∫⁻ u, ENNReal.ofReal (1 / u) ∂(volume.restrict (Set.Ioc a c)))
      ≤ ∫⁻ _u, ENNReal.ofReal (1 / a) ∂(volume.restrict (Set.Ioc a c)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le ha hu.1.le)
    _ < ∞ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

noncomputable def logIntensity (a c : ℝ) : FiniteMeasure ℝ :=
  if ha : 0 < a then
    ⟨(volume.restrict (Set.Ioc a c)).withDensity (fun u : ℝ => ENNReal.ofReal (1 / u)),
      isFiniteMeasure_logIntensity_aux a c ha⟩
  else 0

lemma logIntensity_toMeasure {a c : ℝ} (ha : 0 < a) :
    (logIntensity a c : Measure ℝ) =
      (volume.restrict (Set.Ioc a c)).withDensity (fun u : ℝ => ENNReal.ofReal (1 / u)) := by
  unfold logIntensity
  simp only [ha, ↓reduceDIte]
  rfl

lemma logIntensity_compl_Ioc {a c : ℝ} (ha : 0 < a) :
    (logIntensity a c : Measure ℝ) (Set.Ioc a c)ᶜ = 0 := by
  rw [logIntensity_toMeasure ha, withDensity_apply _ measurableSet_Ioc.compl]
  rw [Measure.restrict_restrict measurableSet_Ioc.compl, Set.compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure]

lemma logIntensity_Iic_zero {a c : ℝ} (ha : 0 < a) :
    (logIntensity a c : Measure ℝ) (Set.Iic (0 : ℝ)) = 0 := by
  refine measure_mono_null (fun u hu => ?_) (logIntensity_compl_Ioc ha)
  intro hmem
  exact not_lt_of_ge hu (ha.trans hmem.1)

noncomputable def dyadicLogDiff (a c : ℝ) (k : ℤ) : FiniteMeasure ℝ :=
  ⟨((logIntensity a c : Measure ℝ).restrict (Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)))),
    inferInstance⟩

lemma dyadicLogDiff_toMeasure {a c : ℝ} (ha : 0 < a) (k : ℤ) :
    (dyadicLogDiff a c k : Measure ℝ) =
      ((volume.restrict (Set.Ioc a c)).withDensity (fun u : ℝ => ENNReal.ofReal (1 / u))).restrict
        (Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) := by
  change (logIntensity a c : Measure ℝ).restrict (Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) = _
  rw [logIntensity_toMeasure ha]

lemma cappedDyadicIntensity_eq_add_dyadicLogDiff {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) (k : ℤ) :
    cappedDyadicIntensity c k = cappedDyadicIntensity a k + dyadicLogDiff a c k := by
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_add, cappedDyadicIntensity_toMeasure,
    cappedDyadicIntensity_toMeasure, dyadicLogDiff_toMeasure ha]
  rw [restrict_withDensity measurableSet_Ioc, restrict_withDensity measurableSet_Ioc,
    restrict_withDensity measurableSet_Ioc]
  rw [← withDensity_add_measure]
  congr 1
  rw [Measure.restrict_restrict measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc]
  have hunion : Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ∩ Set.Ioc (0 : ℝ) c =
      (Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ∩ Set.Ioc (0 : ℝ) a) ∪
      (Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ∩ Set.Ioc a c) := by
    rw [← Set.inter_union_distrib_left, Set.Ioc_union_Ioc_eq_Ioc ha.le hac]
  have hdisj : Disjoint (Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ∩ Set.Ioc (0 : ℝ) a)
      (Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ∩ Set.Ioc a c) := by
    rw [Set.disjoint_left]
    intro u h1 h2
    exact not_lt_of_ge h1.2.2 h2.2.1
  rw [hunion, Measure.restrict_union hdisj (measurableSet_Ioc.inter measurableSet_Ioc)]

lemma dyadicLogDiff_eq_zero_of_le_left {a c : ℝ} (ha : 0 < a) {k : ℤ}
    (hk : (2 : ℝ) ^ (k + 1) ≤ a) : dyadicLogDiff a c k = 0 := by
  apply FiniteMeasure.toMeasure_injective
  rw [dyadicLogDiff_toMeasure ha, restrict_withDensity measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc]
  have hempty : Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ∩ Set.Ioc a c = ∅ := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; linarith
  rw [hempty, Measure.restrict_empty, withDensity_zero_left]
  rfl

lemma dyadicLogDiff_eq_zero_of_le_right {a c : ℝ} (ha : 0 < a) {k : ℤ}
    (hk : c ≤ (2 : ℝ) ^ k) : dyadicLogDiff a c k = 0 := by
  apply FiniteMeasure.toMeasure_injective
  rw [dyadicLogDiff_toMeasure ha, restrict_withDensity measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc]
  have hempty : Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ∩ Set.Ioc a c = ∅ := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨h1, _⟩, ⟨_, h2⟩⟩; linarith
  rw [hempty, Measure.restrict_empty, withDensity_zero_left]
  rfl

lemma sum_dyadicLogDiff_eq {a c : ℝ} (ha : 0 < a) {k₀ k₁ : ℤ}
    (hk₀ : (2 : ℝ) ^ k₀ ≤ a) (hk₁ : c ≤ (2 : ℝ) ^ k₁) :
    ∑ k ∈ Finset.Ico k₀ k₁, dyadicLogDiff a c k = logIntensity a c := by
  apply FiniteMeasure.toMeasure_injective
  ext s hs
  rw [finiteMeasure_finset_sum_apply]
  have hdisj : Set.PairwiseDisjoint (Finset.Ico k₀ k₁ : Set ℤ)
      (fun k => Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) := fun i _ j _ hij =>
    dyadic_pairwiseDisjoint hij
  have hsub : Set.Ioc a c ⊆ ⋃ k ∈ (Finset.Ico k₀ k₁ : Set ℤ),
      Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) := by
    intro u hu
    have hu_pos : 0 < u := ha.trans hu.1
    have hmem : u ∈ ⋃ k : ℤ, Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) := by
      rw [dyadic_iUnion_Ioc]; exact hu_pos
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
    refine Set.mem_biUnion ?_ hk
    rw [Finset.mem_coe, Finset.mem_Ico]
    constructor
    · by_contra hlt
      have hle : k + 1 ≤ k₀ := by omega
      have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ k₀ := zpow_le_zpow_right₀ (by norm_num) hle
      linarith [hk.2, hu.1]
    · by_contra hge
      have hle : k₁ ≤ k := by omega
      have hpow : (2 : ℝ) ^ k₁ ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ (by norm_num) hle
      linarith [hk.1, hu.2]
  have hsum_meas : (∑ k ∈ Finset.Ico k₀ k₁, (dyadicLogDiff a c k : Measure ℝ) s) =
      (logIntensity a c : Measure ℝ)
        (s ∩ ⋃ k ∈ (Finset.Ico k₀ k₁ : Set ℤ), Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) := by
    have hterm : ∀ k ∈ Finset.Ico k₀ k₁,
        (dyadicLogDiff a c k : Measure ℝ) s =
          (logIntensity a c : Measure ℝ) (s ∩ Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) := by
      intro k _
      exact Measure.restrict_apply hs
    rw [Finset.sum_congr rfl hterm, Set.inter_iUnion₂]
    have hdisj' : (Finset.Ico k₀ k₁ : Set ℤ).PairwiseDisjoint
        (fun k => s ∩ Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) := fun i hi j hj hij =>
      (hdisj hi hj hij).mono Set.inter_subset_right Set.inter_subset_right
    have hbi := measure_biUnion_finset (μ := (logIntensity a c : Measure ℝ)) hdisj'
      (fun _ _ => hs.inter measurableSet_Ioc)
    simpa only [Finset.mem_coe] using hbi.symm
  rw [hsum_meas]
  let U : Set ℝ := s ∩ ⋃ k ∈ (Finset.Ico k₀ k₁ : Set ℤ), Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))
  have hdiff : (logIntensity a c : Measure ℝ) (s \ U) = 0 := by
    refine measure_mono_null (fun u hu => ?_) (logIntensity_compl_Ioc ha)
    intro hu_ioc
    exact hu.2 ⟨hu.1, hsub hu_ioc⟩
  have hmeas_u : MeasurableSet U :=
    hs.inter (Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Ioc))
  have hsub_s : U ⊆ s := Set.inter_subset_left
  have hunion_s : U ∪ (s \ U) = s := Set.union_sdiff_cancel hsub_s
  have hdisj_u : Disjoint U (s \ U) := disjoint_sdiff_self_right
  have hm_eq := measure_union (μ := (logIntensity a c : Measure ℝ)) hdisj_u (hs.diff hmeas_u)
  rw [hunion_s, hdiff, add_zero] at hm_eq
  exact hm_eq.symm

local instance : MeasurableAdd₂ (FiniteMeasure ℝ) := ⟨measurable_finiteMeasure_add⟩

lemma finitePoissonLaw_finset_sum (S : Finset ℤ) (μ : ℤ → FiniteMeasure ℝ) :
    Measure.map (fun ω : S → FiniteMeasure ℝ => ∑ k : S, ω k)
      (Measure.pi (fun k : S => finitePoissonLaw (μ k))) =
    finitePoissonLaw (∑ k ∈ S, μ k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    ext s hs
    have hmeas : Measurable (fun ω : ↥(∅ : Finset ℤ) → FiniteMeasure ℝ => ∑ k : ↥(∅ : Finset ℤ), ω k) :=
      measurable_const
    rw [Measure.map_apply hmeas hs, Finset.sum_empty, finitePoissonLaw_zero]
    have hconst : (fun ω : ↥(∅ : Finset ℤ) → FiniteMeasure ℝ => ∑ k : ↥(∅ : Finset ℤ), ω k) = fun _ => 0 := by
      ext ω; simp
    rw [hconst]
    by_cases h0 : (0 : FiniteMeasure ℝ) ∈ s
    · rw [Set.preimage_const_of_mem h0, measure_univ, Measure.dirac_apply' _ hs,
        Set.indicator_of_mem h0, Pi.one_apply]
    · rw [Set.preimage_const_of_notMem h0, measure_empty, Measure.dirac_apply' _ hs,
        Set.indicator_of_notMem h0]
  | insert a S ha ih =>
    let e : ↥(insert a S) ≃ Option S :=
      { toFun := fun k =>
          if h : k.val = a then none
          else some ⟨k.val, (Finset.mem_insert.mp k.2).resolve_left h⟩
        invFun := fun o =>
          match o with
          | none => ⟨a, Finset.mem_insert_self a S⟩
          | some k => ⟨k.val, Finset.mem_insert_of_mem k.2⟩
        left_inv := fun ⟨k, hk⟩ => by
          by_cases h : k = a
          · subst h; simp
          · simp [h]
        right_inv := fun o => by
          cases o with
          | none => simp
          | some k =>
            have hne : k.val ≠ a := fun h => ha (h ▸ k.2)
            simp [hne] }
    have hsplit : Measure.pi (fun k : ↥(insert a S) => finitePoissonLaw (μ k)) =
        Measure.map (fun p : FiniteMeasure ℝ × (S → FiniteMeasure ℝ) =>
            fun k : ↥(insert a S) =>
              match e k with
              | none => p.1
              | some j => p.2 j)
          ((finitePoissonLaw (μ a)).prod (Measure.pi (fun k : S => finitePoissonLaw (μ k)))) := by
      have hmeas_f : Measurable (fun p : FiniteMeasure ℝ × (S → FiniteMeasure ℝ) =>
          fun k : ↥(insert a S) =>
            match e k with
            | none => p.1
            | some j => p.2 j) := by
        refine Measurable.of_eval (fun k => ?_)
        cases h : e k with
        | none => exact measurable_fst
        | some j => exact (measurable_pi_apply j).comp measurable_snd
      refine Measure.pi_eq (fun t ht => ?_)
      rw [Measure.map_apply hmeas_f (MeasurableSet.univ_pi ht)]
      have hpre :
          (fun p : FiniteMeasure ℝ × (S → FiniteMeasure ℝ) =>
            fun k : ↥(insert a S) =>
              match e k with
              | none => p.1
              | some j => p.2 j) ⁻¹' Set.univ.pi t =
          t ⟨a, Finset.mem_insert_self a S⟩ ×ˢ
            Set.univ.pi (fun j : S => t ⟨j.val, Finset.mem_insert_of_mem j.2⟩) := by
        ext ⟨x, ω⟩
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
        constructor
        · intro h
          refine ⟨?_, fun j => ?_⟩
          · have h1 := h ⟨a, Finset.mem_insert_self a S⟩
            simpa [e] using h1
          · have h2 := h ⟨j.val, Finset.mem_insert_of_mem j.2⟩
            have hne : j.val ≠ a := fun h => ha (h ▸ j.2)
            simpa [e, hne] using h2
        · rintro ⟨hx, hω⟩ ⟨k, hk⟩
          by_cases hka : k = a
          · subst hka; simpa [e] using hx
          · have hkS : k ∈ S := (Finset.mem_insert.mp hk).resolve_left hka
            simpa [e, hka] using hω ⟨k, hkS⟩
      rw [hpre, Measure.prod_prod, Measure.pi_pi]
      have hbij := Fintype.prod_equiv e (fun k : ↥(insert a S) => finitePoissonLaw (μ k.val) (t k))
        (fun o : Option S => match o with
          | none => finitePoissonLaw (μ a) (t ⟨a, Finset.mem_insert_self a S⟩)
          | some j => finitePoissonLaw (μ j.val) (t ⟨j.val, Finset.mem_insert_of_mem j.2⟩))
        (fun ⟨k, hk⟩ => by
          by_cases hka : k = a
          · subst hka; simp [e]
          · simp [e, hka])
      rw [hbij, Fintype.prod_option]
    have hmeas_sum_ins : Measurable (fun ω : ↥(insert a S) → FiniteMeasure ℝ =>
        ∑ k : ↥(insert a S), ω k) := by
      refine Finset.measurable_sum Finset.univ (fun k _ => measurable_pi_apply k)
    have hmeas_f : Measurable (fun p : FiniteMeasure ℝ × (S → FiniteMeasure ℝ) =>
        fun k : ↥(insert a S) =>
          match e k with
          | none => p.1
          | some j => p.2 j) := by
      refine Measurable.of_eval (fun k => ?_)
      cases h : e k with
      | none => exact measurable_fst
      | some j => exact (measurable_pi_apply j).comp measurable_snd
    rw [hsplit, Measure.map_map hmeas_sum_ins hmeas_f]
    have hcomp : ((fun ω : ↥(insert a S) → FiniteMeasure ℝ =>
        ∑ k : ↥(insert a S), ω k) ∘
        (fun p : FiniteMeasure ℝ × (S → FiniteMeasure ℝ) =>
          fun k : ↥(insert a S) =>
            match e k with
            | none => p.1
            | some j => p.2 j)) =
        (fun p : FiniteMeasure ℝ × FiniteMeasure ℝ => p.1 + p.2) ∘
        (Prod.map id (fun ω : S → FiniteMeasure ℝ => ∑ j : S, ω j)) := by
      ext ⟨x, ω⟩
      dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
      have hbij := Fintype.sum_equiv e
        (fun k : ↥(insert a S) => match e k with | none => x | some j => ω j)
        (fun o : Option S => match o with | none => x | some j => ω j)
        (fun k => by cases e k <;> rfl)
      rw [hbij, Fintype.sum_option]
    rw [hcomp]
    have hmeas_sum_S : Measurable (fun ω : S → FiniteMeasure ℝ => ∑ j : S, ω j) :=
      Finset.measurable_sum Finset.univ (fun j _ => measurable_pi_apply j)
    rw [← Measure.map_map measurable_finiteMeasure_add (measurable_id.prodMap hmeas_sum_S)]
    rw [← Measure.map_prod_map _ _ measurable_id hmeas_sum_S, Measure.map_id, ih,
      finitePoissonLaw_add, Finset.sum_insert ha]

lemma measure_pi_insert_equiv {α : Type*} [MeasurableSpace α]
    (a : ℤ) (S : Finset ℤ) (ha : a ∉ S) (μ : ℤ → Measure α) [∀ k, IsProbabilityMeasure (μ k)] :
    let e : ↥(insert a S) ≃ Option S :=
      { toFun := fun k =>
          if h : k.val = a then none
          else some ⟨k.val, (Finset.mem_insert.mp k.2).resolve_left h⟩
        invFun := fun o =>
          match o with
          | none => ⟨a, Finset.mem_insert_self a S⟩
          | some k => ⟨k.val, Finset.mem_insert_of_mem k.2⟩
        left_inv := fun ⟨k, hk⟩ => by
          by_cases h : k = a
          · subst h; simp
          · simp [h]
        right_inv := fun o => by
          cases o with
          | none => simp
          | some k =>
            have hne : k.val ≠ a := fun h => ha (h ▸ k.2)
            simp [hne] }
    Measure.pi (fun k : ↥(insert a S) => μ k.val) =
      Measure.map (fun p : α × (S → α) =>
          fun k : ↥(insert a S) =>
            match e k with
            | none => p.1
            | some j => p.2 j)
        ((μ a).prod (Measure.pi (fun k : S => μ k.val))) := by
  classical
  intro e
  have hmeas_f : Measurable (fun p : α × (S → α) =>
      fun k : ↥(insert a S) =>
        match e k with
        | none => p.1
        | some j => p.2 j) := by
    refine Measurable.of_eval (fun k => ?_)
    cases h : e k with
    | none => exact measurable_fst
    | some j => exact (measurable_pi_apply j).comp measurable_snd
  refine Measure.pi_eq (fun t ht => ?_)
  rw [Measure.map_apply hmeas_f (MeasurableSet.univ_pi ht)]
  have hpre :
      (fun p : α × (S → α) =>
        fun k : ↥(insert a S) =>
          match e k with
          | none => p.1
          | some j => p.2 j) ⁻¹' Set.univ.pi t =
      t ⟨a, Finset.mem_insert_self a S⟩ ×ˢ
        Set.univ.pi (fun j : S => t ⟨j.val, Finset.mem_insert_of_mem j.2⟩) := by
    ext ⟨x, ω⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨?_, fun j => ?_⟩
      · have h1 := h ⟨a, Finset.mem_insert_self a S⟩
        simpa [e] using h1
      · have h2 := h ⟨j.val, Finset.mem_insert_of_mem j.2⟩
        have hne : j.val ≠ a := fun h => ha (h ▸ j.2)
        simpa [e, hne] using h2
    · rintro ⟨hx, hω⟩ ⟨k, hk⟩
      by_cases hka : k = a
      · subst hka; simpa [e] using hx
      · have hkS : k ∈ S := (Finset.mem_insert.mp hk).resolve_left hka
        simpa [e, hka] using hω ⟨k, hkS⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hbij := Fintype.prod_equiv e (fun k : ↥(insert a S) => μ k.val (t k))
    (fun o : Option S => match o with
      | none => μ a (t ⟨a, Finset.mem_insert_self a S⟩)
      | some j => μ j.val (t ⟨j.val, Finset.mem_insert_of_mem j.2⟩))
    (fun ⟨k, hk⟩ => by
      by_cases hka : k = a
      · subst hka; simp [e]
      · simp [e, hka])
  rw [hbij, Fintype.prod_option]

lemma prod_pi_apply_coordwise {α : Type*} [MeasurableSpace α]
    (s : Finset ℤ) (μ ν : ℤ → Measure α)
    [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)]
    (u : ℤ → Set (α × α)) (hu : ∀ k ∈ s, MeasurableSet (u k)) :
    ((Measure.pi (fun k : s => μ k.val)).prod (Measure.pi (fun k : s => ν k.val)))
      {q : (s → α) × (s → α) | ∀ k : s, (q.1 k, q.2 k) ∈ u k.val} =
    ∏ k ∈ s, ((μ k).prod (ν k)) (u k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have huniv : {q : (↥(∅ : Finset ℤ) → α) × (↥(∅ : Finset ℤ) → α) |
        ∀ k : ↥(∅ : Finset ℤ), (q.1 k, q.2 k) ∈ u k.val} = Set.univ := by
      ext q; simp
    rw [huniv, measure_univ, Finset.prod_empty]
  | insert a S ha ih =>
    have huS : ∀ k ∈ S, MeasurableSet (u k) := fun k hk => hu k (Finset.mem_insert_of_mem hk)
    have hua : MeasurableSet (u a) := hu a (Finset.mem_insert_self a S)
    let e : ↥(insert a S) ≃ Option S :=
      { toFun := fun k =>
          if h : k.val = a then none
          else some ⟨k.val, (Finset.mem_insert.mp k.2).resolve_left h⟩
        invFun := fun o =>
          match o with
          | none => ⟨a, Finset.mem_insert_self a S⟩
          | some k => ⟨k.val, Finset.mem_insert_of_mem k.2⟩
        left_inv := fun ⟨k, hk⟩ => by
          by_cases h : k = a
          · subst h; simp
          · simp [h]
        right_inv := fun o => by
          cases o with
          | none => simp
          | some k =>
            have hne : k.val ≠ a := fun h => ha (h ▸ k.2)
            simp [hne] }
    let φ : α × (S → α) → (↥(insert a S) → α) :=
      fun p k => match e k with | none => p.1 | some j => p.2 j
    have hφ : Measurable φ := by
      refine Measurable.of_eval (fun k => ?_)
      change Measurable (fun p : α × (S → α) => match e k with | none => p.1 | some j => p.2 j)
      cases h : e k with
      | none => exact measurable_fst
      | some j => exact (measurable_pi_apply j).comp measurable_snd
    have hμ_ins := measure_pi_insert_equiv a S ha μ
    have hν_ins := measure_pi_insert_equiv a S ha ν
    change ((Measure.pi (fun k : ↥(insert a S) => μ k.val)).prod
        (Measure.pi (fun k : ↥(insert a S) => ν k.val))) _ = _
    rw [hμ_ins, hν_ins, Measure.map_prod_map _ _ hφ hφ]
    have hset_ins : MeasurableSet
        {q : (↥(insert a S) → α) × (↥(insert a S) → α) |
          ∀ k : ↥(insert a S), (q.1 k, q.2 k) ∈ u k.val} := by
      have heq : {q : (↥(insert a S) → α) × (↥(insert a S) → α) |
          ∀ k : ↥(insert a S), (q.1 k, q.2 k) ∈ u k.val} =
          ⋂ k : ↥(insert a S),
            (fun q : (↥(insert a S) → α) × (↥(insert a S) → α) => (q.1 k, q.2 k)) ⁻¹' u k.val := by
        ext q; simp
      rw [heq]
      exact MeasurableSet.iInter (fun k => (hu k.val k.2).preimage
        (((measurable_pi_apply k).comp measurable_fst).prodMk ((measurable_pi_apply k).comp measurable_snd)))
    rw [Measure.map_apply (hφ.prodMap hφ) hset_ins]
    have hset_S : MeasurableSet
        {q : (S → α) × (S → α) | ∀ k : S, (q.1 k, q.2 k) ∈ u k.val} := by
      have heq : {q : (S → α) × (S → α) | ∀ k : S, (q.1 k, q.2 k) ∈ u k.val} =
          ⋂ k : S, (fun q : (S → α) × (S → α) => (q.1 k, q.2 k)) ⁻¹' u k.val := by
        ext q; simp
      rw [heq]
      exact MeasurableSet.iInter (fun k => (huS k.val k.2).preimage
        (((measurable_pi_apply k).comp measurable_fst).prodMk ((measurable_pi_apply k).comp measurable_snd)))
    have hpre_eq :
        (Prod.map φ φ) ⁻¹' {q | ∀ k : ↥(insert a S), (q.1 k, q.2 k) ∈ u k.val} =
        {p : (α × (S → α)) × (α × (S → α)) |
          (p.1.1, p.2.1) ∈ u a ∧ ∀ k : S, (p.1.2 k, p.2.2 k) ∈ u k.val} := by
      ext ⟨⟨x₁, ω₁⟩, ⟨x₂, ω₂⟩⟩
      simp only [Set.mem_preimage, Prod.map_apply, Set.mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨?_, fun k => ?_⟩
        · have h1 := h ⟨a, Finset.mem_insert_self a S⟩
          simpa [φ, e] using h1
        · have h2 := h ⟨k.val, Finset.mem_insert_of_mem k.2⟩
          have hne : k.val ≠ a := fun h => ha (h ▸ k.2)
          simpa [φ, e, hne] using h2
      · rintro ⟨hx, hω⟩ ⟨k, hk⟩
        by_cases hka : k = a
        · subst hka; simpa [φ, e] using hx
        · have hkS : k ∈ S := (Finset.mem_insert.mp hk).resolve_left hka
          simpa [φ, e, hka] using hω ⟨k, hkS⟩
    rw [hpre_eq]
    have hmeas_lhs : MeasurableSet
        {p : (α × (S → α)) × (α × (S → α)) |
          (p.1.1, p.2.1) ∈ u a ∧ ∀ k : S, (p.1.2 k, p.2.2 k) ∈ u k.val} :=
      (hua.preimage ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).inter
        (hset_S.preimage ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
    rw [← lintegral_indicator_one hmeas_lhs]
    have hind_factor : ∀ p : (α × (S → α)) × (α × (S → α)),
        {p : (α × (S → α)) × (α × (S → α)) |
          (p.1.1, p.2.1) ∈ u a ∧ ∀ k : S, (p.1.2 k, p.2.2 k) ∈ u k.val}.indicator
            (1 : (α × (S → α)) × (α × (S → α)) → ℝ≥0∞) p =
        (u a).indicator (1 : α × α → ℝ≥0∞) (p.1.1, p.2.1) *
          {q : (S → α) × (S → α) | ∀ k : S, (q.1 k, q.2 k) ∈ u k.val}.indicator
            (1 : (S → α) × (S → α) → ℝ≥0∞) (p.1.2, p.2.2) := by
      intro ⟨⟨x₁, ω₁⟩, ⟨x₂, ω₂⟩⟩
      by_cases h1 : (x₁, x₂) ∈ u a <;> by_cases h2 : ∀ k : S, (ω₁ k, ω₂ k) ∈ u k.val
      · have hm1 : ((x₁, ω₁), (x₂, ω₂)) ∈ {p : (α × (S → α)) × (α × (S → α)) |
            (p.1.1, p.2.1) ∈ u a ∧ ∀ k : S, (p.1.2 k, p.2.2 k) ∈ u k.val} := ⟨h1, h2⟩
        have hm2 : (ω₁, ω₂) ∈ {q : (S → α) × (S → α) | ∀ k : S, (q.1 k, q.2 k) ∈ u k.val} := h2
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem h1, Set.indicator_of_mem hm2,
          Pi.one_apply, Pi.one_apply, Pi.one_apply, one_mul]
      · have hn1 : ((x₁, ω₁), (x₂, ω₂)) ∉ {p : (α × (S → α)) × (α × (S → α)) |
            (p.1.1, p.2.1) ∈ u a ∧ ∀ k : S, (p.1.2 k, p.2.2 k) ∈ u k.val} := fun h => h2 h.2
        have hn2 : (ω₁, ω₂) ∉ {q : (S → α) × (S → α) | ∀ k : S, (q.1 k, q.2 k) ∈ u k.val} := h2
        rw [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2, mul_zero]
      · have hn1 : ((x₁, ω₁), (x₂, ω₂)) ∉ {p : (α × (S → α)) × (α × (S → α)) |
            (p.1.1, p.2.1) ∈ u a ∧ ∀ k : S, (p.1.2 k, p.2.2 k) ∈ u k.val} := fun h => h1 h.1
        rw [Set.indicator_of_notMem hn1, Set.indicator_of_notMem h1, zero_mul]
      · have hn1 : ((x₁, ω₁), (x₂, ω₂)) ∉ {p : (α × (S → α)) × (α × (S → α)) |
            (p.1.1, p.2.1) ∈ u a ∧ ∀ k : S, (p.1.2 k, p.2.2 k) ∈ u k.val} := fun h => h1 h.1
        rw [Set.indicator_of_notMem hn1, Set.indicator_of_notMem h1, zero_mul]
    simp_rw [hind_factor]
    have hmeas_fac : Measurable (fun p : (α × (S → α)) × (α × (S → α)) =>
        (u a).indicator (1 : α × α → ℝ≥0∞) (p.1.1, p.2.1) *
          {q : (S → α) × (S → α) | ∀ k : S, (q.1 k, q.2 k) ∈ u k.val}.indicator 1 (p.1.2, p.2.2)) :=
      ((measurable_const.indicator hua).comp
        ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).mul
      ((measurable_const.indicator hset_S).comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
    rw [lintegral_prod _ hmeas_fac.aemeasurable]
    have hstep1 : ∀ p₁ : α × (S → α),
        ∫⁻ p₂ : α × (S → α),
          (u a).indicator 1 (p₁.1, p₂.1) *
            {q : (S → α) × (S → α) | ∀ k : S, (q.1 k, q.2 k) ∈ u k.val}.indicator 1 (p₁.2, p₂.2)
          ∂((ν a).prod (Measure.pi (fun k : S => ν k.val))) =
        (∫⁻ x₂ : α, (u a).indicator 1 (p₁.1, x₂) ∂(ν a)) *
          (∫⁻ ω₂ : S → α, {q : (S → α) × (S → α) | ∀ k : S, (q.1 k, q.2 k) ∈ u k.val}.indicator 1 (p₁.2, ω₂)
            ∂(Measure.pi (fun k : S => ν k.val))) := by
      intro ⟨x₁, ω₁⟩
      have hmeas_p2 : Measurable (fun p₂ : α × (S → α) =>
          (u a).indicator (1 : α × α → ℝ≥0∞) (x₁, p₂.1) *
            {q : (S → α) × (S → α) | ∀ k : S, (q.1 k, q.2 k) ∈ u k.val}.indicator 1 (ω₁, p₂.2)) :=
        ((measurable_const.indicator hua).comp (measurable_const.prodMk measurable_fst)).mul
          ((measurable_const.indicator hset_S).comp (measurable_const.prodMk measurable_snd))
      rw [lintegral_prod _ hmeas_p2.aemeasurable]
      have hconst_out : ∀ x₂ : α,
          ∫⁻ ω₂ : S → α,
            (u a).indicator 1 (x₁, x₂) *
              {q : (S → α) × (S → α) | ∀ k : S, (q.1 k, q.2 k) ∈ u k.val}.indicator 1 (ω₁, ω₂)
            ∂(Measure.pi (fun k : S => ν k.val)) =
          (u a).indicator 1 (x₁, x₂) *
            ∫⁻ ω₂ : S → α,
              {q : (S → α) × (S → α) | ∀ k : S, (q.1 k, q.2 k) ∈ u k.val}.indicator 1 (ω₁, ω₂)
              ∂(Measure.pi (fun k : S => ν k.val)) := fun x₂ =>
        lintegral_const_mul _ ((measurable_const.indicator hset_S).comp (measurable_const.prodMk measurable_id))
      simp_rw [hconst_out]
      exact lintegral_mul_const _ ((measurable_const.indicator hua).comp (measurable_const.prodMk measurable_id))
    simp_rw [hstep1]
    have hmeas_x1 : Measurable (fun x₁ : α => ∫⁻ x₂ : α, (u a).indicator 1 (x₁, x₂) ∂(ν a)) :=
      Measurable.lintegral_prod_right' (measurable_const.indicator hua)
    have hmeas_ω1 : Measurable (fun ω₁ : S → α =>
        ∫⁻ ω₂ : S → α, {q : (S → α) × (S → α) | ∀ k : S, (q.1 k, q.2 k) ∈ u k.val}.indicator 1 (ω₁, ω₂)
          ∂(Measure.pi (fun k : S => ν k.val))) :=
      Measurable.lintegral_prod_right' (measurable_const.indicator hset_S)
    have hmeas_prod_xω : Measurable (fun p : α × (S → α) =>
        (∫⁻ x₂ : α, (u a).indicator 1 (p.1, x₂) ∂(ν a)) *
          (∫⁻ ω₂ : S → α, {q : (S → α) × (S → α) | ∀ k : S, (q.1 k, q.2 k) ∈ u k.val}.indicator 1 (p.2, ω₂)
            ∂(Measure.pi (fun k : S => ν k.val)))) :=
      (hmeas_x1.comp measurable_fst).mul (hmeas_ω1.comp measurable_snd)
    rw [lintegral_prod _ hmeas_prod_xω.aemeasurable]
    have hconst_out2 : ∀ x₁ : α,
        ∫⁻ ω₁ : S → α,
          (∫⁻ x₂ : α, (u a).indicator 1 (x₁, x₂) ∂(ν a)) *
            (∫⁻ ω₂ : S → α, {q : (S → α) × (S → α) | ∀ k : S, (q.1 k, q.2 k) ∈ u k.val}.indicator 1 (ω₁, ω₂)
              ∂(Measure.pi (fun k : S => ν k.val)))
          ∂(Measure.pi (fun k : S => μ k.val)) =
        (∫⁻ x₂ : α, (u a).indicator 1 (x₁, x₂) ∂(ν a)) *
          ∫⁻ ω₁ : S → α,
            (∫⁻ ω₂ : S → α, {q : (S → α) × (S → α) | ∀ k : S, (q.1 k, q.2 k) ∈ u k.val}.indicator 1 (ω₁, ω₂)
              ∂(Measure.pi (fun k : S => ν k.val)))
            ∂(Measure.pi (fun k : S => μ k.val)) := fun x₁ =>
      lintegral_const_mul _ hmeas_ω1
    simp_rw [hconst_out2]
    rw [lintegral_mul_const _ hmeas_x1]
    have hmeas_ua : Measurable ((u a).indicator (1 : α × α → ℝ≥0∞)) :=
      measurable_one.indicator hua
    have hmeas_uS : Measurable ({q : (S → α) × (S → α) | ∀ k : S, (q.1 k, q.2 k) ∈ u k.val}.indicator
        (1 : (S → α) × (S → α) → ℝ≥0∞)) :=
      measurable_one.indicator hset_S
    rw [← lintegral_prod _ hmeas_ua.aemeasurable, lintegral_indicator_one hua]
    rw [← lintegral_prod _ hmeas_uS.aemeasurable, lintegral_indicator_one hset_S]
    rw [ih huS, Finset.prod_insert ha]

lemma infinitePi_map_add (μ ν : ℤ → Measure (FiniteMeasure ℝ))
    [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)] :
    Measure.infinitePi (fun k => Measure.map (fun p : FiniteMeasure ℝ × FiniteMeasure ℝ => p.1 + p.2)
        ((μ k).prod (ν k))) =
    Measure.map (fun p : (ℤ → FiniteMeasure ℝ) × (ℤ → FiniteMeasure ℝ) => fun k => p.1 k + p.2 k)
      ((Measure.infinitePi μ).prod (Measure.infinitePi ν)) := by
  have : ∀ k, IsProbabilityMeasure (Measure.map (fun p : FiniteMeasure ℝ × FiniteMeasure ℝ => p.1 + p.2)
      ((μ k).prod (ν k))) := fun k => by
    refine ⟨?_⟩
    rw [Measure.map_apply measurable_finiteMeasure_add MeasurableSet.univ, Set.preimage_univ]
    exact measure_univ
  have hmeas_add : Measurable (fun p : (ℤ → FiniteMeasure ℝ) × (ℤ → FiniteMeasure ℝ) =>
      fun k : ℤ => p.1 k + p.2 k) :=
    Measurable.of_eval (fun k => by
      change Measurable (fun p : (ℤ → FiniteMeasure ℝ) × (ℤ → FiniteMeasure ℝ) =>
        (fun q : FiniteMeasure ℝ × FiniteMeasure ℝ => q.1 + q.2) (p.1 k, p.2 k))
      exact measurable_finiteMeasure_add.comp
        (((measurable_pi_apply k).comp measurable_fst).prodMk
          ((measurable_pi_apply k).comp measurable_snd)))
  symm
  refine Measure.eq_infinitePi _ (fun s t ht => ?_)
  rw [Measure.map_apply hmeas_add (MeasurableSet.pi s.countable_toSet (fun k _ => ht k))]
  have hpre :
      (fun p : (ℤ → FiniteMeasure ℝ) × (ℤ → FiniteMeasure ℝ) => fun k => p.1 k + p.2 k) ⁻¹'
        (s : Set ℤ).pi t =
      (Prod.map (Finset.restrict s) (Finset.restrict s)) ⁻¹'
        {q : (s → FiniteMeasure ℝ) × (s → FiniteMeasure ℝ) | ∀ k : s, q.1 k + q.2 k ∈ t k.val} := by
    ext ⟨ω₁, ω₂⟩
    simp [Finset.restrict]
  have hset_meas : MeasurableSet
      {q : (s → FiniteMeasure ℝ) × (s → FiniteMeasure ℝ) | ∀ k : s, q.1 k + q.2 k ∈ t k.val} := by
    have heq :
        {q : (s → FiniteMeasure ℝ) × (s → FiniteMeasure ℝ) | ∀ k : s, q.1 k + q.2 k ∈ t k.val} =
        ⋂ k : s, (fun q : (s → FiniteMeasure ℝ) × (s → FiniteMeasure ℝ) => q.1 k + q.2 k) ⁻¹' t k.val := by
      ext q; simp
    rw [heq]
    refine MeasurableSet.iInter (fun k => (ht k.val).preimage ?_)
    change Measurable (fun q : (s → FiniteMeasure ℝ) × (s → FiniteMeasure ℝ) =>
      (fun p : FiniteMeasure ℝ × FiniteMeasure ℝ => p.1 + p.2) (q.1 k, q.2 k))
    exact measurable_finiteMeasure_add.comp
      (((measurable_pi_apply k).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd))
  have hmeas_res : Measurable (Finset.restrict (π := fun _ : ℤ => FiniteMeasure ℝ) s) :=
    Measurable.of_eval (fun k => measurable_pi_apply k.val)
  rw [hpre, ← Measure.map_apply (hmeas_res.prodMap hmeas_res) hset_meas]
  rw [← Measure.map_prod_map _ _ hmeas_res hmeas_res,
    Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
  have hprod_fin := prod_pi_apply_coordwise s μ ν
    (fun k => (fun p : FiniteMeasure ℝ × FiniteMeasure ℝ => p.1 + p.2) ⁻¹' t k)
    (fun k hk => measurable_finiteMeasure_add (ht k))
  change ((Measure.pi (fun k : s => μ k.val)).prod (Measure.pi (fun k : s => ν k.val)))
      {q : (s → FiniteMeasure ℝ) × (s → FiniteMeasure ℝ) |
        ∀ k : s, (q.1 k, q.2 k) ∈ (fun p : FiniteMeasure ℝ × FiniteMeasure ℝ => p.1 + p.2) ⁻¹' t k.val} = _
  rw [hprod_fin]
  refine Finset.prod_congr rfl (fun k hk => ?_)
  rw [Measure.map_apply measurable_finiteMeasure_add (ht k)]

lemma finiteFragments_add_of_isFinite {ω₁ ω₂ : ℤ → FiniteMeasure ℝ}
    (h1 : IsFiniteMeasure (Measure.sum (fun k : ℤ => (ω₁ k : Measure ℝ))))
    (h2 : IsFiniteMeasure (Measure.sum (fun k : ℤ => (ω₂ k : Measure ℝ)))) :
    finiteFragments (fun k => ω₁ k + ω₂ k) = finiteFragments ω₁ + finiteFragments ω₂ := by
  have hsum_eq : Measure.sum (fun k : ℤ => ((ω₁ k + ω₂ k : FiniteMeasure ℝ) : Measure ℝ)) =
      Measure.sum (fun k : ℤ => (ω₁ k : Measure ℝ)) +
        Measure.sum (fun k : ℤ => (ω₂ k : Measure ℝ)) := by
    ext s hs
    rw [Measure.sum_apply _ hs, add_apply, Measure.sum_apply _ hs, Measure.sum_apply _ hs,
      ← tsum_add]
    refine tsum_congr (fun k => ?_)
    rw [FiniteMeasure.toMeasure_add]
    exact add_apply _ _ s
  have h12 : IsFiniteMeasure (Measure.sum (fun k : ℤ => ((ω₁ k + ω₂ k : FiniteMeasure ℝ) : Measure ℝ))) := by
    rw [hsum_eq]; infer_instance
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_add]
  unfold finiteFragments
  simp only [h12, h1, h2, ↓reduceDIte]
  exact hsum_eq

theorem fragmentLaw_split {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    fragmentLaw c =
      Measure.map (fun p : FiniteMeasure ℝ × FiniteMeasure ℝ => p.1 + p.2)
        ((fragmentLaw a).prod (finitePoissonLaw (logIntensity a c))) := by
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ, (2 : ℝ) ^ k₀ ≤ a := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / a)
    refine ⟨-(n : ℤ), ?_⟩
    rw [zpow_neg, zpow_natCast]
    have h2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast Nat.lt_two_pow_self.le
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [inv_le_comm₀ hpos ha]
    linarith [one_div a]
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℤ, c ≤ (2 : ℝ) ^ k₁ := by
    obtain ⟨n, hn⟩ := exists_nat_gt c
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast]
    have h2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    linarith
  let S : Finset ℤ := Finset.Ico k₀ k₁
  let μ₁ : ℤ → Measure (FiniteMeasure ℝ) := fun k => finitePoissonLaw (cappedDyadicIntensity a k)
  let μ₂ : ℤ → Measure (FiniteMeasure ℝ) := fun k => finitePoissonLaw (dyadicLogDiff a c k)
  have hstep : Measure.infinitePi (fun k : ℤ => finitePoissonLaw (cappedDyadicIntensity c k)) =
      Measure.map (fun p : (ℤ → FiniteMeasure ℝ) × (ℤ → FiniteMeasure ℝ) => fun k => p.1 k + p.2 k)
        ((Measure.infinitePi μ₁).prod (Measure.infinitePi μ₂)) := by
    rw [← infinitePi_map_add μ₁ μ₂]
    congr 1
    ext k
    rw [cappedDyadicIntensity_eq_add_dyadicLogDiff ha hac k, finitePoissonLaw_add]
  unfold fragmentLaw
  have hmeas_add_pi : Measurable (fun p : (ℤ → FiniteMeasure ℝ) × (ℤ → FiniteMeasure ℝ) =>
      fun k : ℤ => p.1 k + p.2 k) :=
    Measurable.of_eval (fun k => by
      change Measurable (fun p : (ℤ → FiniteMeasure ℝ) × (ℤ → FiniteMeasure ℝ) =>
        (fun q : FiniteMeasure ℝ × FiniteMeasure ℝ => q.1 + q.2) (p.1 k, p.2 k))
      exact measurable_finiteMeasure_add.comp
        (((measurable_pi_apply k).comp measurable_fst).prodMk
          ((measurable_pi_apply k).comp measurable_snd)))
  rw [hstep, Measure.map_map measurable_finiteFragments hmeas_add_pi]
  -- Show finiteFragments (p.1 + p.2) = finiteFragments p.1 + finiteFragments p.2 a.e.
  have hae₁ : ∀ᵐ ω₁ : ℤ → FiniteMeasure ℝ ∂(Measure.infinitePi μ₁),
      IsFiniteMeasure (Measure.sum (fun k : ℤ => (ω₁ k : Measure ℝ))) :=
    ae_isFiniteMeasure_sum_cappedDyadic a
  have hae₂_supp : ∀ᵐ ω₂ : ℤ → FiniteMeasure ℝ ∂(Measure.infinitePi μ₂),
      ∀ k : ℤ, k ∉ S → ω₂ k = 0 := by
    rw [ae_all_iff]
    intro k
    by_cases hk : k ∈ S
    · exact Filter.Eventually.of_forall (fun _ hnot => (hnot hk).elim)
    · have hd0 : dyadicLogDiff a c k = 0 := by
        simp only [S, Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
        rcases hk with hlt | hge
        · have hle : k + 1 ≤ k₀ := by omega
          exact dyadicLogDiff_eq_zero_of_le_left ha
            ((zpow_le_zpow_right₀ (by norm_num) hle).trans hk₀)
        · exact dyadicLogDiff_eq_zero_of_le_right ha
            (hk₁.trans (zpow_le_zpow_right₀ (by norm_num) hge))
      have hdirac : μ₂ k = Measure.dirac 0 := by
        dsimp only [μ₂]; rw [hd0, finitePoissonLaw_zero]
      have hcoord : ∀ᵐ X : FiniteMeasure ℝ ∂(μ₂ k), X = 0 := by
        have hzero_set : {X : FiniteMeasure ℝ | X = 0} =
            (fun X : FiniteMeasure ℝ => (X : Measure ℝ) Set.univ) ⁻¹' {0} := by
          ext X
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
          constructor
          · intro hX; rw [hX]; rfl
          · intro hX
            apply FiniteMeasure.toMeasure_injective
            exact Measure.measure_univ_eq_zero.mp hX
        have hmeas_zero : MeasurableSet {X : FiniteMeasure ℝ | X = 0} := by
          rw [hzero_set]
          exact (measurableSet_singleton 0).preimage
            ((Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe)
        rw [hdirac, ae_dirac_iff hmeas_zero]
      have heval := (measurePreserving_eval_infinitePi μ₂ k).quasiMeasurePreserving.ae hcoord
      filter_upwards [heval] with ω₂ hω₂ _
      exact hω₂
  have hae₂_fin : ∀ᵐ ω₂ : ℤ → FiniteMeasure ℝ ∂(Measure.infinitePi μ₂),
      IsFiniteMeasure (Measure.sum (fun k : ℤ => (ω₂ k : Measure ℝ))) := by
    filter_upwards [hae₂_supp] with ω₂ hω₂
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ,
      tsum_eq_sum (s := S) (fun k hk => by rw [hω₂ k hk]; rfl)]
    exact ENNReal.sum_lt_top.mpr (fun k _ => measure_lt_top _ _)
  have hae_pair : ∀ᵐ p : (ℤ → FiniteMeasure ℝ) × (ℤ → FiniteMeasure ℝ)
      ∂((Measure.infinitePi μ₁).prod (Measure.infinitePi μ₂)),
      finiteFragments (fun k => p.1 k + p.2 k) = finiteFragments p.1 + finiteFragments p.2 := by
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := Measure.infinitePi μ₁)
      (ν := Measure.infinitePi μ₂)).ae hae₁
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := Measure.infinitePi μ₁)
      (ν := Measure.infinitePi μ₂)).ae hae₂_fin
    filter_upwards [h1, h2] with p hp1 hp2
    exact finiteFragments_add_of_isFinite hp1 hp2
  have hmap_congr :
      Measure.map (fun p : (ℤ → FiniteMeasure ℝ) × (ℤ → FiniteMeasure ℝ) =>
          finiteFragments (fun k => p.1 k + p.2 k))
        ((Measure.infinitePi μ₁).prod (Measure.infinitePi μ₂)) =
      Measure.map (fun p : (ℤ → FiniteMeasure ℝ) × (ℤ → FiniteMeasure ℝ) =>
          finiteFragments p.1 + finiteFragments p.2)
        ((Measure.infinitePi μ₁).prod (Measure.infinitePi μ₂)) :=
    Measure.map_congr hae_pair
  change Measure.map (fun p : (ℤ → FiniteMeasure ℝ) × (ℤ → FiniteMeasure ℝ) =>
      finiteFragments (fun k => p.1 k + p.2 k))
    ((Measure.infinitePi μ₁).prod (Measure.infinitePi μ₂)) = _
  rw [hmap_congr]
  have hcomp_add :
      (fun p : (ℤ → FiniteMeasure ℝ) × (ℤ → FiniteMeasure ℝ) =>
        finiteFragments p.1 + finiteFragments p.2) =
      (fun p : FiniteMeasure ℝ × FiniteMeasure ℝ => p.1 + p.2) ∘
        Prod.map finiteFragments finiteFragments := rfl
  rw [hcomp_add, ← Measure.map_map measurable_finiteMeasure_add
    (measurable_finiteFragments.prodMap measurable_finiteFragments),
    ← Measure.map_prod_map _ _ measurable_finiteFragments measurable_finiteFragments]
  -- Finally identify Measure.map finiteFragments (Measure.infinitePi μ₂) = finitePoissonLaw (logIntensity a c)
  have hlaw₂ : Measure.map finiteFragments (Measure.infinitePi μ₂) =
      finitePoissonLaw (logIntensity a c) := by
    have hae_eq_sum : ∀ᵐ ω₂ : ℤ → FiniteMeasure ℝ ∂(Measure.infinitePi μ₂),
        finiteFragments ω₂ = ∑ k : S, ω₂ k.val := by
      filter_upwards [hae₂_supp, hae₂_fin] with ω₂ hsupp hfin
      apply FiniteMeasure.toMeasure_injective
      ext s hs
      have hff_val : ((finiteFragments ω₂ : FiniteMeasure ℝ) : Measure ℝ) =
          Measure.sum (fun k : ℤ => (ω₂ k : Measure ℝ)) := by
        unfold finiteFragments
        simp only [hfin, ↓reduceDIte]
        rfl
      rw [hff_val, Measure.sum_apply _ hs, finiteMeasure_finset_sum_apply,
        tsum_eq_sum (s := S) (fun k hk => by rw [hsupp k hk]; rfl)]
      exact (Finset.sum_coe_sort S (fun k => (ω₂ k : Measure ℝ) s)).symm
    rw [Measure.map_congr hae_eq_sum]
    have hcomp_S : (fun ω₂ : ℤ → FiniteMeasure ℝ => ∑ k : S, ω₂ k.val) =
        (fun ω : S → FiniteMeasure ℝ => ∑ k : S, ω k) ∘ Finset.restrict S := rfl
    have hmeas_sum_S : Measurable (fun ω : S → FiniteMeasure ℝ => ∑ k : S, ω k) :=
      Finset.measurable_sum Finset.univ (fun k _ => measurable_pi_apply k)
    have hmeas_res : Measurable (Finset.restrict (π := fun _ : ℤ => FiniteMeasure ℝ) S) :=
      Measurable.of_eval (fun k => measurable_pi_apply k.val)
    rw [hcomp_S, ← Measure.map_map hmeas_sum_S hmeas_res, Measure.infinitePi_map_restrict,
      finitePoissonLaw_finset_sum S (dyadicLogDiff a c), sum_dyadicLogDiff_eq ha hk₀ hk₁]
  rw [hlaw₂]

end PrimeGap186
