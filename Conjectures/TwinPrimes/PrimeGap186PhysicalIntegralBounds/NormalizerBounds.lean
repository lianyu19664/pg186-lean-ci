import Conjectures.EmberEdisonNumberTheory.PrimeGap186PhysicalIntegralInterface.Trial

open scoped BigOperators Topology
open MeasureTheory Set Filter

namespace PrimeGap186

section MidpointEulerMaclaurin

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ f' x) (ha : 0 ≤ f a) :
    ∀ x ∈ Set.Icc a b, 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun y hy => (hderiv y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hderiv y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hderiv y (interior_subset hy)).deriv]; exact hnn y (interior_subset hy))
  exact ha.trans (hmono (Set.left_mem_Icc.mpr hab) hx hx.1)

private lemma midpoint_first_order_bounds {f f₁ f₂ : ℝ → ℝ} {c δ M : ℝ} (hδ : 0 < δ)
    (h01 : ∀ x ∈ Set.Icc (c - δ) (c + δ), HasDerivAt f (f₁ x) x)
    (h12 : ∀ x ∈ Set.Icc (c - δ) (c + δ), HasDerivAt f₁ (f₂ x) x)
    (_hf2_cont : ContinuousOn f₂ (Set.Icc (c - δ) (c + δ)))
    (hf2_nn : ∀ x ∈ Set.Icc (c - δ) (c + δ), 0 ≤ f₂ x)
    (hf2_le : ∀ x ∈ Set.Icc (c - δ) (c + δ), f₂ x ≤ M) :
    2 * δ * f c ≤ ∫ t in (c - δ)..(c + δ), f t ∧
      (∫ t in (c - δ)..(c + δ), f t) ≤ 2 * δ * f c + δ ^ 3 / 3 * M := by
  let g : ℝ → ℝ := fun u => f (c + u) + f (c - u) - 2 * f c
  let g₁ : ℝ → ℝ := fun u => f₁ (c + u) - f₁ (c - u)
  let g₂ : ℝ → ℝ := fun u => f₂ (c + u) + f₂ (c - u)
  have hmem_add : ∀ u ∈ Set.Icc (0 : ℝ) δ, c + u ∈ Set.Icc (c - δ) (c + δ) := fun u hu =>
    ⟨by linarith [hu.1, hu.2], by linarith [hu.2]⟩
  have hmem_sub : ∀ u ∈ Set.Icc (0 : ℝ) δ, c - u ∈ Set.Icc (c - δ) (c + δ) := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1, hu.2]⟩
  have hg01 : ∀ u ∈ Set.Icc (0 : ℝ) δ, HasDerivAt g (g₁ u) u := by
    intro u hu
    have h1 := (h01 (c + u) (hmem_add u hu)).comp u ((hasDerivAt_id u).const_add c)
    have h2 := (h01 (c - u) (hmem_sub u hu)).comp u ((hasDerivAt_id u).const_sub c)
    have h3 := (h1.add h2).sub (hasDerivAt_const u (2 * f c))
    convert h3 using 1
    · ext y; simp [g]
    · dsimp [g₁]; ring
  have hg12 : ∀ u ∈ Set.Icc (0 : ℝ) δ, HasDerivAt g₁ (g₂ u) u := by
    intro u hu
    have h1 := (h12 (c + u) (hmem_add u hu)).comp u ((hasDerivAt_id u).const_add c)
    have h2 := (h12 (c - u) (hmem_sub u hu)).comp u ((hasDerivAt_id u).const_sub c)
    have h3 := h1.sub h2
    convert h3 using 1
    · ext y; simp [g₁]
    · dsimp [g₂]; ring
  have hg_nn : ∀ u ∈ Set.Icc (0 : ℝ) δ, 0 ≤ g u := by
    have hg1_nn : ∀ u ∈ Set.Icc (0 : ℝ) δ, 0 ≤ g₁ u :=
      nonneg_of_deriv_nonneg hδ.le hg12
        (fun u hu => add_nonneg (hf2_nn _ (hmem_add u hu)) (hf2_nn _ (hmem_sub u hu)))
        (by dsimp [g₁]; ring_nf; exact le_rfl)
    exact nonneg_of_deriv_nonneg hδ.le hg01 hg1_nn (by dsimp [g]; ring_nf; exact le_rfl)
  have hg_le : ∀ u ∈ Set.Icc (0 : ℝ) δ, g u ≤ M * u ^ 2 := by
    have h1 : ∀ u ∈ Set.Icc (0 : ℝ) δ, 0 ≤ 2 * M * u - g₁ u := by
      refine nonneg_of_deriv_nonneg hδ.le (f' := fun u => 2 * M - g₂ u) (fun u hu => ?_)
        (fun u hu => by
          dsimp [g₂]
          linarith [hf2_le _ (hmem_add u hu), hf2_le _ (hmem_sub u hu)])
        (by dsimp [g₁]; ring_nf; exact le_rfl)
      have hd := ((hasDerivAt_id u).const_mul (2 * M)).sub (hg12 u hu)
      convert hd using 1
      · ext y; simp
      · ring
    have h2 : ∀ u ∈ Set.Icc (0 : ℝ) δ, 0 ≤ M * u ^ 2 - g u := by
      refine nonneg_of_deriv_nonneg hδ.le (f' := fun u => 2 * M * u - g₁ u) (fun u hu => ?_)
        h1 (by dsimp [g]; ring_nf; exact le_rfl)
      have hd := ((hasDerivAt_pow 2 u).const_mul M).sub (hg01 u hu)
      convert hd using 1; ring
    intro u hu; linarith [h2 u hu]
  have hf_cont : ContinuousOn f (Set.Icc (c - δ) (c + δ)) :=
    fun x hx => (h01 x hx).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) δ) :=
    fun u hu => (hg01 u hu).continuousAt.continuousWithinAt
  have hint_g : ∫ u in (0 : ℝ)..δ, g u = (∫ t in (c - δ)..(c + δ), f t) - 2 * δ * f c := by
    have hi1 : IntervalIntegrable (fun u => f (c + u)) volume 0 δ :=
      (hf_cont.comp (continuousOn_const.add continuousOn_id) (fun u hu => hmem_add u (by simpa [Set.uIcc_of_le hδ.le] using hu))).intervalIntegrable_of_Icc hδ.le
    have hi2 : IntervalIntegrable (fun u => f (c - u)) volume 0 δ :=
      (hf_cont.comp (continuousOn_const.sub continuousOn_id) (fun u hu => hmem_sub u (by simpa [Set.uIcc_of_le hδ.le] using hu))).intervalIntegrable_of_Icc hδ.le
    have hi3 : IntervalIntegrable (fun _ : ℝ => 2 * f c) volume 0 δ := intervalIntegrable_const
    dsimp [g]
    rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const]
    have hadd : ∫ u in (0 : ℝ)..δ, f (c + u) = ∫ t in c..(c + δ), f t := by
      have := intervalIntegral.integral_comp_add_left f c (a := (0 : ℝ)) (b := δ)
      simp [this]
    have hsub : ∫ u in (0 : ℝ)..δ, f (c - u) = ∫ t in (c - δ)..c, f t := by
      have := intervalIntegral.integral_comp_sub_left f c (a := (0 : ℝ)) (b := δ)
      simp [this]
    have hcomb : (∫ t in (c - δ)..c, f t) + (∫ t in c..(c + δ), f t) = ∫ t in (c - δ)..(c + δ), f t :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hf_cont.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by linarith))
        ((hf_cont.mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc (by linarith))
    rw [hadd, hsub, add_comm (∫ t in c..(c + δ), f t), hcomb, sub_zero, smul_eq_mul]
    ring
  have hlo : 0 ≤ ∫ u in (0 : ℝ)..δ, g u :=
    intervalIntegral.integral_nonneg hδ.le hg_nn
  have hhi : ∫ u in (0 : ℝ)..δ, g u ≤ ∫ u in (0 : ℝ)..δ, M * u ^ 2 :=
    intervalIntegral.integral_mono_on hδ.le (hg_cont.intervalIntegrable_of_Icc hδ.le)
      ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 δ) hg_le
  have hpow : ∫ u in (0 : ℝ)..δ, M * u ^ 2 = δ ^ 3 / 3 * M := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    ring
  rw [hint_g] at hlo hhi
  rw [hpow] at hhi
  exact ⟨by linarith, by linarith⟩

private lemma midpoint_second_order_bounds {f f₁ f₂ f₃ f₄ : ℝ → ℝ} {c δ M : ℝ} (hδ : 0 < δ)
    (h01 : ∀ x ∈ Set.Icc (c - δ) (c + δ), HasDerivAt f (f₁ x) x)
    (h12 : ∀ x ∈ Set.Icc (c - δ) (c + δ), HasDerivAt f₁ (f₂ x) x)
    (h23 : ∀ x ∈ Set.Icc (c - δ) (c + δ), HasDerivAt f₂ (f₃ x) x)
    (h34 : ∀ x ∈ Set.Icc (c - δ) (c + δ), HasDerivAt f₃ (f₄ x) x)
    (hf4_nn : ∀ x ∈ Set.Icc (c - δ) (c + δ), 0 ≤ f₄ x)
    (hf4_le : ∀ x ∈ Set.Icc (c - δ) (c + δ), f₄ x ≤ M) :
    2 * δ * f c + δ ^ 3 / 3 * f₂ c ≤ ∫ t in (c - δ)..(c + δ), f t ∧
      (∫ t in (c - δ)..(c + δ), f t) ≤ 2 * δ * f c + δ ^ 3 / 3 * f₂ c + δ ^ 5 / 60 * M := by
  let g : ℝ → ℝ := fun u => f (c + u) + f (c - u) - 2 * f c - u ^ 2 * f₂ c
  let g₁ : ℝ → ℝ := fun u => f₁ (c + u) - f₁ (c - u) - 2 * u * f₂ c
  let g₂ : ℝ → ℝ := fun u => f₂ (c + u) + f₂ (c - u) - 2 * f₂ c
  let g₃ : ℝ → ℝ := fun u => f₃ (c + u) - f₃ (c - u)
  let g₄ : ℝ → ℝ := fun u => f₄ (c + u) + f₄ (c - u)
  have hmem_add : ∀ u ∈ Set.Icc (0 : ℝ) δ, c + u ∈ Set.Icc (c - δ) (c + δ) := fun u hu =>
    ⟨by linarith [hu.1, hu.2], by linarith [hu.2]⟩
  have hmem_sub : ∀ u ∈ Set.Icc (0 : ℝ) δ, c - u ∈ Set.Icc (c - δ) (c + δ) := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1, hu.2]⟩
  have hg01 : ∀ u ∈ Set.Icc (0 : ℝ) δ, HasDerivAt g (g₁ u) u := by
    intro u hu
    have h1 := (h01 (c + u) (hmem_add u hu)).comp u ((hasDerivAt_id u).const_add c)
    have h2 := (h01 (c - u) (hmem_sub u hu)).comp u ((hasDerivAt_id u).const_sub c)
    have h3 := ((h1.add h2).sub (hasDerivAt_const u (2 * f c))).sub ((hasDerivAt_pow 2 u).mul_const (f₂ c))
    convert h3 using 1
    · ext y; simp [g]
    · dsimp [g₁]; ring
  have hg12 : ∀ u ∈ Set.Icc (0 : ℝ) δ, HasDerivAt g₁ (g₂ u) u := by
    intro u hu
    have h1 := (h12 (c + u) (hmem_add u hu)).comp u ((hasDerivAt_id u).const_add c)
    have h2 := (h12 (c - u) (hmem_sub u hu)).comp u ((hasDerivAt_id u).const_sub c)
    have h3 := (h1.sub h2).sub (((hasDerivAt_id u).const_mul 2).mul_const (f₂ c))
    convert h3 using 1
    · ext y; simp [g₁]
    · dsimp [g₂]; ring
  have hg23 : ∀ u ∈ Set.Icc (0 : ℝ) δ, HasDerivAt g₂ (g₃ u) u := by
    intro u hu
    have h1 := (h23 (c + u) (hmem_add u hu)).comp u ((hasDerivAt_id u).const_add c)
    have h2 := (h23 (c - u) (hmem_sub u hu)).comp u ((hasDerivAt_id u).const_sub c)
    have h3 := (h1.add h2).sub (hasDerivAt_const u (2 * f₂ c))
    convert h3 using 1
    · ext y; simp [g₂]
    · dsimp [g₃]; ring
  have hg34 : ∀ u ∈ Set.Icc (0 : ℝ) δ, HasDerivAt g₃ (g₄ u) u := by
    intro u hu
    have h1 := (h34 (c + u) (hmem_add u hu)).comp u ((hasDerivAt_id u).const_add c)
    have h2 := (h34 (c - u) (hmem_sub u hu)).comp u ((hasDerivAt_id u).const_sub c)
    have h3 := h1.sub h2
    convert h3 using 1
    · ext y; simp [g₃]
    · dsimp [g₄]; ring
  have hg_nn : ∀ u ∈ Set.Icc (0 : ℝ) δ, 0 ≤ g u := by
    have hg3_nn := nonneg_of_deriv_nonneg hδ.le hg34
      (fun u hu => add_nonneg (hf4_nn _ (hmem_add u hu)) (hf4_nn _ (hmem_sub u hu)))
      (by dsimp [g₃]; ring_nf; exact le_rfl)
    have hg2_nn := nonneg_of_deriv_nonneg hδ.le hg23 hg3_nn (by dsimp [g₂]; ring_nf; exact le_rfl)
    have hg1_nn := nonneg_of_deriv_nonneg hδ.le hg12 hg2_nn (by dsimp [g₁]; ring_nf; exact le_rfl)
    exact nonneg_of_deriv_nonneg hδ.le hg01 hg1_nn (by dsimp [g]; ring_nf; exact le_rfl)
  have hg_le : ∀ u ∈ Set.Icc (0 : ℝ) δ, g u ≤ M / 12 * u ^ 4 := by
    have h3 : ∀ u ∈ Set.Icc (0 : ℝ) δ, 0 ≤ 2 * M * u - g₃ u := by
      refine nonneg_of_deriv_nonneg hδ.le (f' := fun u => 2 * M - g₄ u) (fun u hu => ?_)
        (fun u hu => by dsimp [g₄]; linarith [hf4_le _ (hmem_add u hu), hf4_le _ (hmem_sub u hu)])
        (by dsimp [g₃]; ring_nf; exact le_rfl)
      convert ((hasDerivAt_id u).const_mul (2 * M)).sub (hg34 u hu) using 1
      · ext y; simp
      · ring
    have h2 : ∀ u ∈ Set.Icc (0 : ℝ) δ, 0 ≤ M * u ^ 2 - g₂ u := by
      refine nonneg_of_deriv_nonneg hδ.le (f' := fun u => 2 * M * u - g₃ u) (fun u hu => ?_)
        h3 (by dsimp [g₂]; ring_nf; exact le_rfl)
      convert ((hasDerivAt_pow 2 u).const_mul M).sub (hg23 u hu) using 1; ring
    have h1 : ∀ u ∈ Set.Icc (0 : ℝ) δ, 0 ≤ M / 3 * u ^ 3 - g₁ u := by
      refine nonneg_of_deriv_nonneg hδ.le (f' := fun u => M * u ^ 2 - g₂ u) (fun u hu => ?_)
        h2 (by dsimp [g₁]; ring_nf; exact le_rfl)
      convert ((hasDerivAt_pow 3 u).const_mul (M / 3)).sub (hg12 u hu) using 1; ring
    have h0 : ∀ u ∈ Set.Icc (0 : ℝ) δ, 0 ≤ M / 12 * u ^ 4 - g u := by
      refine nonneg_of_deriv_nonneg hδ.le (f' := fun u => M / 3 * u ^ 3 - g₁ u) (fun u hu => ?_)
        h1 (by dsimp [g]; ring_nf; exact le_rfl)
      convert ((hasDerivAt_pow 4 u).const_mul (M / 12)).sub (hg01 u hu) using 1; ring
    intro u hu; linarith [h0 u hu]
  have hf_cont : ContinuousOn f (Set.Icc (c - δ) (c + δ)) :=
    fun x hx => (h01 x hx).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) δ) :=
    fun u hu => (hg01 u hu).continuousAt.continuousWithinAt
  have hint_g : ∫ u in (0 : ℝ)..δ, g u =
      (∫ t in (c - δ)..(c + δ), f t) - 2 * δ * f c - δ ^ 3 / 3 * f₂ c := by
    have hi1 : IntervalIntegrable (fun u => f (c + u)) volume 0 δ :=
      (hf_cont.comp (continuousOn_const.add continuousOn_id) (fun u hu => hmem_add u (by simpa [Set.uIcc_of_le hδ.le] using hu))).intervalIntegrable_of_Icc hδ.le
    have hi2 : IntervalIntegrable (fun u => f (c - u)) volume 0 δ :=
      (hf_cont.comp (continuousOn_const.sub continuousOn_id) (fun u hu => hmem_sub u (by simpa [Set.uIcc_of_le hδ.le] using hu))).intervalIntegrable_of_Icc hδ.le
    have hi3 : IntervalIntegrable (fun _ : ℝ => 2 * f c) volume 0 δ := intervalIntegrable_const
    have hi4 : IntervalIntegrable (fun u : ℝ => u ^ 2 * f₂ c) volume 0 δ :=
      ((continuous_pow 2).mul continuous_const).intervalIntegrable 0 δ
    dsimp [g]
    rw [intervalIntegral.integral_sub ((hi1.add hi2).sub hi3) hi4,
      intervalIntegral.integral_sub (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const,
      intervalIntegral.integral_mul_const, integral_pow]
    have hadd : ∫ u in (0 : ℝ)..δ, f (c + u) = ∫ t in c..(c + δ), f t := by
      simp [intervalIntegral.integral_comp_add_left]
    have hsub : ∫ u in (0 : ℝ)..δ, f (c - u) = ∫ t in (c - δ)..c, f t := by
      simp [intervalIntegral.integral_comp_sub_left]
    have hcomb : (∫ t in (c - δ)..c, f t) + (∫ t in c..(c + δ), f t) = ∫ t in (c - δ)..(c + δ), f t :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hf_cont.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by linarith))
        ((hf_cont.mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc (by linarith))
    rw [hadd, hsub, add_comm (∫ t in c..(c + δ), f t), hcomb, sub_zero, smul_eq_mul]
    ring
  have hlo : 0 ≤ ∫ u in (0 : ℝ)..δ, g u := intervalIntegral.integral_nonneg hδ.le hg_nn
  have hhi : ∫ u in (0 : ℝ)..δ, g u ≤ ∫ u in (0 : ℝ)..δ, M / 12 * u ^ 4 :=
    intervalIntegral.integral_mono_on hδ.le (hg_cont.intervalIntegrable_of_Icc hδ.le)
      ((continuous_const.mul (continuous_pow 4)).intervalIntegrable 0 δ) hg_le
  have hpow : ∫ u in (0 : ℝ)..δ, M / 12 * u ^ 4 = δ ^ 5 / 60 * M := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; ring
  rw [hint_g] at hlo hhi
  rw [hpow] at hhi
  exact ⟨by linarith, by linarith⟩

end MidpointEulerMaclaurin

section LogSeriesBounds

private lemma log_div_one_add_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (K : ℕ) :
    2 * (∑ m ∈ Finset.range K, x ^ (2 * m + 1) / (2 * m + 1 : ℝ)) ≤
        Real.log ((1 + x) / (1 - x)) ∧
      Real.log ((1 + x) / (1 - x)) ≤
        2 * (∑ m ∈ Finset.range K, x ^ (2 * m + 1) / (2 * m + 1 : ℝ)) +
          2 * x ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - x ^ 2)) := by
  have h1mx : 0 < 1 - x := by linarith
  have h1px : 0 < 1 + x := by linarith
  let h : ℝ → ℝ := fun u =>
    Real.log ((1 + u) / (1 - u)) - 2 * ∑ m ∈ Finset.range K, u ^ (2 * m + 1) / (2 * m + 1 : ℝ)
  have hh0 : h 0 = 0 := by
    dsimp [h]
    simp
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt h (2 * u ^ (2 * K) / (1 - u ^ 2)) u := by
    intro u hu
    have hu1 : u < 1 := lt_of_le_of_lt hu.2 hx1
    have h1mu : 0 < 1 - u := by linarith
    have h1pu : 0 < 1 + u := by linarith [hu.1]
    have hlog : HasDerivAt (fun t => Real.log ((1 + t) / (1 - t))) (2 / (1 - u ^ 2)) u := by
      have hdiv : HasDerivAt (fun t => (1 + t) / (1 - t))
          ((1 * (1 - u) - (1 + u) * (-1)) / (1 - u) ^ 2) u :=
        ((hasDerivAt_id u).const_add 1).div ((hasDerivAt_id u).const_sub 1) h1mu.ne'
      have hcomp := hdiv.log (div_pos h1pu h1mu).ne'
      convert hcomp using 1
      have hne : 1 - u ^ 2 ≠ 0 := by nlinarith
      field_simp [h1mu.ne', h1pu.ne', hne]
      ring
    have hsum : HasDerivAt (fun t => 2 * ∑ m ∈ Finset.range K, t ^ (2 * m + 1) / (2 * m + 1 : ℝ))
        (2 * ∑ m ∈ Finset.range K, u ^ (2 * m)) u := by
      refine HasDerivAt.const_mul 2 ?_
      have hs := HasDerivAt.fun_sum (u := Finset.range K)
        (A := fun m t => t ^ (2 * m + 1) / (2 * m + 1 : ℝ))
        (A' := fun m => u ^ (2 * m)) (x := u) (fun m _ => ?_)
      · exact hs
      · have hp := (hasDerivAt_pow (2 * m + 1) u).div_const (2 * m + 1 : ℝ)
        convert hp using 1
        have hne : (2 * m + 1 : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hne]
    have hsub := hlog.sub hsum
    convert hsub using 1
    have hgeom : (∑ m ∈ Finset.range K, u ^ (2 * m)) * (1 - u ^ 2) = 1 - u ^ (2 * K) := by
      have hpow : ∀ m : ℕ, u ^ (2 * m) = (u ^ 2) ^ m := fun m => by rw [pow_mul]
      simp_rw [hpow]
      have := geom_sum_mul_neg (u ^ 2) K
      simpa [← pow_mul] using this
    have hne : 1 - u ^ 2 ≠ 0 := by nlinarith
    field_simp [hne]
    linarith [hgeom]
  have hlo : 0 ≤ h x := by
    have hnn := nonneg_of_deriv_nonneg hx0 hderiv
      (fun u hu => div_nonneg (by positivity [hu.1]) (by nlinarith [hu.1, hu.2, hx1]))
      (by rw [hh0])
    exact hnn x ⟨hx0, le_rfl⟩
  have hhi : h x ≤ 2 * x ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - x ^ 2)) := by
    have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
    have hle : ∀ u ∈ Set.Icc (0 : ℝ) x,
        0 ≤ 2 * u ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - x ^ 2)) - h u := by
      refine nonneg_of_deriv_nonneg hx0
        (f' := fun u => 2 * u ^ (2 * K) / (1 - x ^ 2) - 2 * u ^ (2 * K) / (1 - u ^ 2))
        (fun u hu => ?_) (fun u hu => ?_) (by rw [hh0]; simp)
      · have hp := ((hasDerivAt_pow (2 * K + 1) u).const_mul 2).div_const ((2 * K + 1 : ℝ) * (1 - x ^ 2))
        have hd := hp.sub (hderiv u hu)
        convert hd using 1
        have hne1 : (2 * K + 1 : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hne1, h1mx2.ne']
      · have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2, hx1]
        have hden : 1 - x ^ 2 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have hdiv : 2 * u ^ (2 * K) / (1 - u ^ 2) ≤ 2 * u ^ (2 * K) / (1 - x ^ 2) :=
          div_le_div_of_nonneg_left (by positivity [hu.1]) h1mx2 hden
        linarith
    linarith [hle x ⟨hx0, le_rfl⟩]
  dsimp [h] at hlo hhi
  exact ⟨by linarith, by linarith⟩

private lemma log_pos_rat_bounds {y : ℝ} (hy : 1 ≤ y) (K : ℕ) :
    let x := (y - 1) / (y + 1)
    2 * (∑ m ∈ Finset.range K, x ^ (2 * m + 1) / (2 * m + 1 : ℝ)) ≤ Real.log y ∧
      Real.log y ≤
        2 * (∑ m ∈ Finset.range K, x ^ (2 * m + 1) / (2 * m + 1 : ℝ)) +
          2 * x ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - x ^ 2)) := by
  intro x
  have hy1 : 0 < y + 1 := by linarith
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hy1.le
  have hx1 : x < 1 := by
    rw [div_lt_one hy1]; linarith
  have heq : (1 + x) / (1 - x) = y := by
    dsimp [x]
    have hne : y + 1 ≠ 0 := hy1.ne'
    field_simp [hne]
    ring
  have hb := log_div_one_add_sub_bounds hx0 hx1 K
  rwa [heq] at hb

end LogSeriesBounds

section ProfileNormalizerBounds

private noncomputable def profA : ℝ := 21 / 200
private noncomputable def profB : ℝ := 179 / 200
private noncomputable def profa : ℝ := 1 / 100
private noncomputable def profb : ℝ := 907 / 5

private noncomputable def profG (k : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * (Nat.factorial k : ℝ) *
    (profA * profa ^ k / (1 + profa * t) ^ (k + 1) +
      profB * profb ^ k / (1 + profb * t) ^ (k + 1))

private noncomputable def profF (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * profG j t * profG (k - j) t

private noncomputable def profAntideriv (t : ℝ) : ℝ :=
  -(profA ^ 2 / (profa * (1 + profa * t))) -
    profB ^ 2 / (profb * (1 + profb * t)) +
    (2 * profA * profB / (profb - profa)) * Real.log ((1 + profb * t) / (1 + profa * t))

private lemma prof_den_a_pos {t : ℝ} (ht : 0 ≤ t) : 0 < 1 + profa * t := by
  unfold profa; linarith

private lemma prof_den_b_pos {t : ℝ} (ht : 0 ≤ t) : 0 < 1 + profb * t := by
  unfold profb; linarith

private lemma profF_zero_eq (t : ℝ) : profF 0 t = trialProfile t ^ 2 := by
  unfold profF profG trialProfile profA profB profa profb
  simp
  ring

private lemma hasDerivAt_profG (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (profG k) (profG (k + 1) t) t := by
  have ha : 0 < 1 + profa * t := prof_den_a_pos ht
  have hb : 0 < 1 + profb * t := prof_den_b_pos ht
  have hterm : ∀ (C c : ℝ), 0 < 1 + c * t →
      HasDerivAt (fun u => C / (1 + c * u) ^ (k + 1))
        (-((k + 1 : ℝ) * C * c) / (1 + c * t) ^ (k + 2)) t := by
    intro C c hpos
    have hlin : HasDerivAt (fun u => 1 + c * u) c t := by
      convert (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul c) using 1
      · ext y; simp
      · ring
    have hpow : HasDerivAt (fun u => (1 + c * u) ^ (k + 1))
        ((k + 1 : ℝ) * (1 + c * t) ^ k * c) t := by
      have := (hasDerivAt_pow (k + 1) (1 + c * t)).comp t hlin
      convert this using 1
      · rfl
      · rw [Nat.add_sub_cancel]; push_cast; rfl
    have hdiv := (hasDerivAt_const t C).div hpow (pow_ne_zero _ hpos.ne')
    convert hdiv using 1
    field_simp [hpos.ne']
    ring
  unfold profG
  have hd := ((hterm (profA * profa ^ k) profa ha).add
    (hterm (profB * profb ^ k) profb hb)).const_mul ((-1 : ℝ) ^ k * (Nat.factorial k : ℝ))
  convert hd using 1
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

private lemma hasDerivAt_profF (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (profF k) (profF (k + 1) t) t := by
  unfold profF
  have hd := HasDerivAt.fun_sum (u := Finset.range (k + 1))
    (A := fun j u => (Nat.choose k j : ℝ) * profG j u * profG (k - j) u)
    (A' := fun j => (Nat.choose k j : ℝ) * (profG (j + 1) t * profG (k - j) t +
      profG j t * profG (k - j + 1) t))
    (x := t) (fun j _ => by
      have h1 := ((hasDerivAt_profG j ht).const_mul (Nat.choose k j : ℝ)).mul
        (hasDerivAt_profG (k - j) ht)
      convert h1 using 1; ring)
  convert hd using 1
  have hsplit : ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℝ) * (profG (j + 1) t * profG (k - j) t + profG j t * profG (k - j + 1) t) =
      (∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * profG (j + 1) t * profG (k - j) t) +
      (∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * profG j t * profG (k - j + 1) t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [hsplit]
  rw [Finset.sum_range_succ' (fun j => (Nat.choose (k + 1) j : ℝ) * profG j t * profG (k + 1 - j) t) (k + 1)]
  rw [Finset.sum_range_succ (fun j => (Nat.choose (k + 1) (j + 1) : ℝ) * profG (j + 1) t * profG (k + 1 - (j + 1)) t) k]
  rw [Finset.sum_range_succ (fun j => (Nat.choose k j : ℝ) * profG (j + 1) t * profG (k - j) t) k]
  rw [Finset.sum_range_succ' (fun j => (Nat.choose k j : ℝ) * profG j t * profG (k - j + 1) t) k]
  have hpascal : ∑ j ∈ Finset.range k,
      (Nat.choose (k + 1) (j + 1) : ℝ) * profG (j + 1) t * profG (k + 1 - (j + 1)) t =
      (∑ j ∈ Finset.range k, (Nat.choose k j : ℝ) * profG (j + 1) t * profG (k - j) t) +
      (∑ j ∈ Finset.range k, (Nat.choose k (j + 1) : ℝ) * profG (j + 1) t * profG (k - (j + 1) + 1) t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjlt : j < k := Finset.mem_range.mp hj
    have hsub1 : k + 1 - (j + 1) = k - j := by omega
    have hsub2 : k - (j + 1) + 1 = k - j := by omega
    rw [hsub1, hsub2, Nat.choose_succ_succ, Nat.cast_add]
    ring
  rw [hpascal]
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero, Nat.cast_one]
  ring

private lemma hasDerivAt_profAntideriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt profAntideriv (profF 0 t) t := by
  rw [profF_zero_eq]
  have ha : 0 < 1 + profa * t := prof_den_a_pos ht
  have hb : 0 < 1 + profb * t := prof_den_b_pos ht
  have h1 : HasDerivAt (fun u => -(profA ^ 2 / (profa * (1 + profa * u))))
      (profA ^ 2 / (1 + profa * t) ^ 2) t := by
    have hlin : HasDerivAt (fun u => profa * (1 + profa * u)) (profa ^ 2) t := by
      convert (((hasDerivAt_id t).const_mul profa).const_add 1).const_mul profa using 1
      · ext y; simp
      · ring
    have hdiv := ((hasDerivAt_const t (profA ^ 2)).div hlin (by unfold profa; positivity)).neg
    convert hdiv using 1
    have hap : profa ≠ 0 := by unfold profa; norm_num
    field_simp [ha.ne', hap]
    ring
  have h2 : HasDerivAt (fun u => profB ^ 2 / (profb * (1 + profb * u)))
      (-(profB ^ 2 / (1 + profb * t) ^ 2)) t := by
    have hlin : HasDerivAt (fun u => profb * (1 + profb * u)) (profb ^ 2) t := by
      convert (((hasDerivAt_id t).const_mul profb).const_add 1).const_mul profb using 1
      · ext y; simp
      · ring
    have hdiv := (hasDerivAt_const t (profB ^ 2)).div hlin (by unfold profb; positivity)
    convert hdiv using 1
    have hbp : profb ≠ 0 := by unfold profb; norm_num
    field_simp [hb.ne', hbp]
    ring
  have h3 : HasDerivAt (fun u => (2 * profA * profB / (profb - profa)) *
        Real.log ((1 + profb * u) / (1 + profa * u)))
      (2 * profA * profB / ((1 + profa * t) * (1 + profb * t))) t := by
    have hna : HasDerivAt (fun u => 1 + profa * u) profa t := by
      convert (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul profa) using 1
      · ext y; simp
      · ring
    have hnb : HasDerivAt (fun u => 1 + profb * u) profb t := by
      convert (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul profb) using 1
      · ext y; simp
      · ring
    have hdiv := (hnb.div hna ha.ne').log (div_pos hb ha).ne'
    have hmul := hdiv.const_mul (2 * profA * profB / (profb - profa))
    convert hmul using 1
    have hba : profb - profa ≠ 0 := by unfold profa profb; norm_num
    dsimp only [Pi.div_apply]
    field_simp [ha.ne', hb.ne', hba]
    ring
  have htot := (h1.sub h2).add h3
  convert htot using 1
  · ext u; unfold profAntideriv; simp
  · unfold trialProfile profA profB profa profb
    field_simp [ha.ne', hb.ne']
    ring

private lemma profF4_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ profF 4 t := by
  have ha : 0 < 1 + profa * t := prof_den_a_pos ht
  have hb : 0 < 1 + profb * t := prof_den_b_pos ht
  have hterm : ∀ j ∈ Finset.range 5,
      0 ≤ (Nat.choose 4 j : ℝ) * profG j t * profG (4 - j) t := by
    intro j hj
    have hjle : j ≤ 4 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (4 - j) = 1 := by
      rw [← pow_add, Nat.add_sub_of_le hjle]; norm_num
    unfold profG
    have hrew : (Nat.choose 4 j : ℝ) *
        ((-1 : ℝ) ^ j * (Nat.factorial j : ℝ) *
          (profA * profa ^ j / (1 + profa * t) ^ (j + 1) + profB * profb ^ j / (1 + profb * t) ^ (j + 1))) *
        ((-1 : ℝ) ^ (4 - j) * (Nat.factorial (4 - j) : ℝ) *
          (profA * profa ^ (4 - j) / (1 + profa * t) ^ (4 - j + 1) + profB * profb ^ (4 - j) / (1 + profb * t) ^ (4 - j + 1))) =
        ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (4 - j)) *
        ((Nat.choose 4 j : ℝ) * (Nat.factorial j : ℝ) * (Nat.factorial (4 - j) : ℝ) *
          (profA * profa ^ j / (1 + profa * t) ^ (j + 1) + profB * profb ^ j / (1 + profb * t) ^ (j + 1)) *
          (profA * profa ^ (4 - j) / (1 + profa * t) ^ (4 - j + 1) + profB * profb ^ (4 - j) / (1 + profb * t) ^ (4 - j + 1))) := by
      ring
    rw [hrew, hsign, one_mul]
    have hA : 0 ≤ profA := by unfold profA; norm_num
    have hB : 0 ≤ profB := by unfold profB; norm_num
    have ha0 : 0 ≤ profa := by unfold profa; norm_num
    have hb0 : 0 ≤ profb := by unfold profb; norm_num
    positivity
  exact Finset.sum_nonneg hterm

private lemma profF4_antitone : AntitoneOn (profF 4) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  have ha1 : 0 < 1 + profa * t₁ := prof_den_a_pos ht₁
  have hb1 : 0 < 1 + profb * t₁ := prof_den_b_pos ht₁
  have ha2 : 0 < 1 + profa * t₂ := prof_den_a_pos ht₂
  have hb2 : 0 < 1 + profb * t₂ := prof_den_b_pos ht₂
  have hda : 1 + profa * t₁ ≤ 1 + profa * t₂ := by unfold profa; linarith
  have hdb : 1 + profb * t₁ ≤ 1 + profb * t₂ := by unfold profb; linarith
  have hA : 0 ≤ profA := by unfold profA; norm_num
  have hB : 0 ≤ profB := by unfold profB; norm_num
  have ha0 : 0 ≤ profa := by unfold profa; norm_num
  have hb0 : 0 ≤ profb := by unfold profb; norm_num
  unfold profF
  refine Finset.sum_le_sum (fun j hj => ?_)
  have hjle : j ≤ 4 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (4 - j) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le hjle]; norm_num
  have hpos_part : ∀ (k : ℕ),
      profA * profa ^ k / (1 + profa * t₂) ^ (k + 1) + profB * profb ^ k / (1 + profb * t₂) ^ (k + 1) ≤
        profA * profa ^ k / (1 + profa * t₁) ^ (k + 1) + profB * profb ^ k / (1 + profb * t₁) ^ (k + 1) := by
    intro k
    refine add_le_add ?_ ?_
    · exact div_le_div_of_nonneg_left (by positivity) (pow_pos ha1 _) (pow_le_pow_left₀ ha1.le hda _)
    · exact div_le_div_of_nonneg_left (by positivity) (pow_pos hb1 _) (pow_le_pow_left₀ hb1.le hdb _)
  have hrew : ∀ (t : ℝ),
      (Nat.choose 4 j : ℝ) * profG j t * profG (4 - j) t =
        (Nat.choose 4 j : ℝ) * (Nat.factorial j : ℝ) * (Nat.factorial (4 - j) : ℝ) *
          (profA * profa ^ j / (1 + profa * t) ^ (j + 1) + profB * profb ^ j / (1 + profb * t) ^ (j + 1)) *
          (profA * profa ^ (4 - j) / (1 + profa * t) ^ (4 - j + 1) + profB * profb ^ (4 - j) / (1 + profb * t) ^ (4 - j + 1)) := by
    intro t; unfold profG
    calc (Nat.choose 4 j : ℝ) * _ * _
        = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (4 - j)) *
            ((Nat.choose 4 j : ℝ) * (Nat.factorial j : ℝ) * (Nat.factorial (4 - j) : ℝ) *
              (profA * profa ^ j / (1 + profa * t) ^ (j + 1) + profB * profb ^ j / (1 + profb * t) ^ (j + 1)) *
              (profA * profa ^ (4 - j) / (1 + profa * t) ^ (4 - j + 1) + profB * profb ^ (4 - j) / (1 + profb * t) ^ (4 - j + 1))) := by ring
      _ = _ := by rw [hsign, one_mul]
  rw [hrew t₂, hrew t₁]
  refine mul_le_mul ?_ (hpos_part (4 - j)) (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left (hpos_part j) (by positivity)

private lemma trialProfileNormalizer_euler_maclaurin :
    let h : ℝ := (trialMesh : ℝ)
    let T : ℝ := (98264 : ℝ) * h
    let I : ℝ := profAntideriv T - profAntideriv 0
    let C1 : ℝ := h ^ 2 / 24 * (profF 1 T - profF 1 0)
    let M4 : ℝ := h * profF 4 0 + profF 3 T - profF 3 0
    I - C1 - h ^ 4 / 1920 * M4 ≤ h * (trialProfileNormalizer : ℝ) ∧
      h * (trialProfileNormalizer : ℝ) ≤ I - C1 + h ^ 4 / 576 * M4 := by
  intro h T I C1 M4
  have hh : 0 < h := by dsimp [h]; unfold trialMesh; norm_num
  have hδ : 0 < h / 2 := half_pos hh
  have hsum_eq : h * (trialProfileNormalizer : ℝ) =
      ∑ j ∈ Finset.range 98264, h * profF 0 (((j : ℝ) + 1 / 2) * h) := by
    unfold trialProfileNormalizer
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [profF_zero_eq, ← trialProfile_midpoint]
    unfold trialCellMidpoint
    push_cast
    rfl
  rw [hsum_eq]
  have hcell_lo : ∀ j ∈ Finset.range 98264,
      (∫ t in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), profF 0 t) -
        h ^ 2 / 24 * (∫ t in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), profF 2 t) -
        h ^ 5 / 1920 * profF 4 ((j : ℝ) * h) ≤
      h * profF 0 (((j : ℝ) + 1 / 2) * h) := by
    intro j _
    set c : ℝ := ((j : ℝ) + 1 / 2) * h
    have hcl : c - h / 2 = (j : ℝ) * h := by dsimp [c]; ring
    have hcr : c + h / 2 = ((j + 1 : ℕ) : ℝ) * h := by dsimp [c]; push_cast; ring
    have hnn_int : ∀ x ∈ Set.Icc (c - h / 2) (c + h / 2), 0 ≤ x := fun x hx => by
      rw [hcl] at hx; exact le_trans (mul_nonneg (Nat.cast_nonneg j) hh.le) hx.1
    have hb2 := midpoint_second_order_bounds hδ
      (f := profF 0) (f₁ := profF 1) (f₂ := profF 2) (f₃ := profF 3) (f₄ := profF 4)
      (c := c) (M := profF 4 ((j : ℝ) * h))
      (fun x hx => hasDerivAt_profF 0 (hnn_int x hx))
      (fun x hx => hasDerivAt_profF 1 (hnn_int x hx))
      (fun x hx => hasDerivAt_profF 2 (hnn_int x hx))
      (fun x hx => hasDerivAt_profF 3 (hnn_int x hx))
      (fun x hx => profF4_nonneg (hnn_int x hx))
      (fun x hx => profF4_antitone (mul_nonneg (Nat.cast_nonneg j) hh.le) (hnn_int x hx) (by rw [← hcl]; exact hx.1))
    have hb1 := midpoint_first_order_bounds hδ
      (f := profF 2) (f₁ := profF 3) (f₂ := profF 4)
      (c := c) (M := profF 4 ((j : ℝ) * h))
      (fun x hx => hasDerivAt_profF 2 (hnn_int x hx))
      (fun x hx => hasDerivAt_profF 3 (hnn_int x hx))
      (fun x hx => (hasDerivAt_profF 4 (hnn_int x hx)).continuousAt.continuousWithinAt)
      (fun x hx => profF4_nonneg (hnn_int x hx))
      (fun x hx => profF4_antitone (mul_nonneg (Nat.cast_nonneg j) hh.le) (hnn_int x hx) (by rw [← hcl]; exact hx.1))
    rw [hcl, hcr] at hb2 hb1
    nlinarith [hb2.2, hb1.1, hh]
  have hcell_hi : ∀ j ∈ Finset.range 98264,
      h * profF 0 (((j : ℝ) + 1 / 2) * h) ≤
      (∫ t in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), profF 0 t) -
        h ^ 2 / 24 * (∫ t in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), profF 2 t) +
        h ^ 5 / 576 * profF 4 ((j : ℝ) * h) := by
    intro j _
    set c : ℝ := ((j : ℝ) + 1 / 2) * h
    have hcl : c - h / 2 = (j : ℝ) * h := by dsimp [c]; ring
    have hcr : c + h / 2 = ((j + 1 : ℕ) : ℝ) * h := by dsimp [c]; push_cast; ring
    have hnn_int : ∀ x ∈ Set.Icc (c - h / 2) (c + h / 2), 0 ≤ x := fun x hx => by
      rw [hcl] at hx; exact le_trans (mul_nonneg (Nat.cast_nonneg j) hh.le) hx.1
    have hb2 := midpoint_second_order_bounds hδ
      (f := profF 0) (f₁ := profF 1) (f₂ := profF 2) (f₃ := profF 3) (f₄ := profF 4)
      (c := c) (M := profF 4 ((j : ℝ) * h))
      (fun x hx => hasDerivAt_profF 0 (hnn_int x hx))
      (fun x hx => hasDerivAt_profF 1 (hnn_int x hx))
      (fun x hx => hasDerivAt_profF 2 (hnn_int x hx))
      (fun x hx => hasDerivAt_profF 3 (hnn_int x hx))
      (fun x hx => profF4_nonneg (hnn_int x hx))
      (fun x hx => profF4_antitone (mul_nonneg (Nat.cast_nonneg j) hh.le) (hnn_int x hx) (by rw [← hcl]; exact hx.1))
    have hb1 := midpoint_first_order_bounds hδ
      (f := profF 2) (f₁ := profF 3) (f₂ := profF 4)
      (c := c) (M := profF 4 ((j : ℝ) * h))
      (fun x hx => hasDerivAt_profF 2 (hnn_int x hx))
      (fun x hx => hasDerivAt_profF 3 (hnn_int x hx))
      (fun x hx => (hasDerivAt_profF 4 (hnn_int x hx)).continuousAt.continuousWithinAt)
      (fun x hx => profF4_nonneg (hnn_int x hx))
      (fun x hx => profF4_antitone (mul_nonneg (Nat.cast_nonneg j) hh.le) (hnn_int x hx) (by rw [← hcl]; exact hx.1))
    rw [hcl, hcr] at hb2 hb1
    nlinarith [hb2.1, hb1.2, hh]
  have htele0 : (∑ j ∈ Finset.range 98264, ∫ t in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), profF 0 t) = I := by
    have hftc : ∀ j : ℕ, (∫ t in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), profF 0 t) =
        profAntideriv (((j + 1 : ℕ) : ℝ) * h) - profAntideriv ((j : ℝ) * h) := fun j =>
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hasDerivAt_profAntideriv (by
          have hle : (j : ℝ) * h ≤ ((j + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
          rw [Set.uIcc_of_le hle] at hx
          exact le_trans (mul_nonneg (Nat.cast_nonneg j) hh.le) hx.1))
        ((ContinuousOn.intervalIntegrable_of_Icc (by push_cast; nlinarith)
          (fun x hx => (hasDerivAt_profF 0 (le_trans (mul_nonneg (Nat.cast_nonneg j) hh.le) hx.1)).continuousAt.continuousWithinAt)))
    simp_rw [hftc]
    rw [Finset.sum_range_sub (fun j => profAntideriv ((j : ℝ) * h)) 98264]
    simp [I, T]
  have htele2 : (∑ j ∈ Finset.range 98264, ∫ t in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), profF 2 t) =
      profF 1 T - profF 1 0 := by
    have hftc : ∀ j : ℕ, (∫ t in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), profF 2 t) =
        profF 1 (((j + 1 : ℕ) : ℝ) * h) - profF 1 ((j : ℝ) * h) := fun j =>
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hasDerivAt_profF 1 (by
          have hle : (j : ℝ) * h ≤ ((j + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
          rw [Set.uIcc_of_le hle] at hx
          exact le_trans (mul_nonneg (Nat.cast_nonneg j) hh.le) hx.1))
        ((ContinuousOn.intervalIntegrable_of_Icc (by push_cast; nlinarith)
          (fun x hx => (hasDerivAt_profF 2 (le_trans (mul_nonneg (Nat.cast_nonneg j) hh.le) hx.1)).continuousAt.continuousWithinAt)))
    simp_rw [hftc]
    rw [Finset.sum_range_sub (fun j => profF 1 ((j : ℝ) * h)) 98264]
    simp [T]
  have hsum4 : h * (∑ j ∈ Finset.range 98264, profF 4 ((j : ℝ) * h)) ≤ M4 := by
    rw [Finset.sum_range_succ', mul_add, Nat.cast_zero, zero_mul]
    have htail : h * (∑ j ∈ Finset.range 98263, profF 4 (((j + 1 : ℕ) : ℝ) * h)) ≤
        profF 3 T - profF 3 0 := by
      rw [Finset.mul_sum]
      have hterm : ∀ j ∈ Finset.range 98263,
          h * profF 4 (((j + 1 : ℕ) : ℝ) * h) ≤
            profF 3 (((j + 1 : ℕ) : ℝ) * h) - profF 3 ((j : ℝ) * h) := by
        intro j _
        have hle : (j : ℝ) * h ≤ ((j + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
        have hftc : (∫ t in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), profF 4 t) =
            profF 3 (((j + 1 : ℕ) : ℝ) * h) - profF 3 ((j : ℝ) * h) :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun x hx => hasDerivAt_profF 3 (by
              rw [Set.uIcc_of_le hle] at hx
              exact le_trans (mul_nonneg (Nat.cast_nonneg j) hh.le) hx.1))
            ((ContinuousOn.intervalIntegrable_of_Icc hle
              (fun x hx => (hasDerivAt_profF 4 (le_trans (mul_nonneg (Nat.cast_nonneg j) hh.le) hx.1)).continuousAt.continuousWithinAt)))
        rw [← hftc]
        have hconst : h * profF 4 (((j + 1 : ℕ) : ℝ) * h) =
            ∫ _ in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), profF 4 (((j + 1 : ℕ) : ℝ) * h) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
        rw [hconst]
        exact intervalIntegral.integral_mono_on hle intervalIntegrable_const
          ((ContinuousOn.intervalIntegrable_of_Icc hle
            (fun x hx => (hasDerivAt_profF 4 (le_trans (mul_nonneg (Nat.cast_nonneg j) hh.le) hx.1)).continuousAt.continuousWithinAt)))
          (fun x hx => profF4_antitone (le_trans (mul_nonneg (Nat.cast_nonneg j) hh.le) hx.1)
            (mul_nonneg (Nat.cast_nonneg _) hh.le) hx.2)
      calc ∑ j ∈ Finset.range 98263, h * profF 4 (((j + 1 : ℕ) : ℝ) * h)
          ≤ ∑ j ∈ Finset.range 98263, (profF 3 (((j + 1 : ℕ) : ℝ) * h) - profF 3 ((j : ℝ) * h)) :=
            Finset.sum_le_sum hterm
        _ = profF 3 ((98263 : ℝ) * h) - profF 3 0 := by
            rw [Finset.sum_range_sub (fun j => profF 3 ((j : ℝ) * h)) 98263]; simp
        _ ≤ profF 3 T - profF 3 0 := by
            have hmono : profF 3 ((98263 : ℝ) * h) ≤ profF 3 T := by
              have h3le : (98263 : ℝ) * h ≤ T := by dsimp [T]; nlinarith
              have hnn := nonneg_of_deriv_nonneg h3le
                (f := fun x => profF 3 x - profF 3 ((98263 : ℝ) * h)) (f' := profF 4)
                (fun x hx => (hasDerivAt_profF 3 (le_trans (by positivity) hx.1)).sub_const _)
                (fun x hx => profF4_nonneg (le_trans (by positivity) hx.1))
                (by ring_nf; exact le_rfl)
              linarith [hnn T ⟨h3le, le_rfl⟩]
            linarith
    dsimp [M4]; linarith
  have hslo := Finset.sum_le_sum hcell_lo
  have hshi := Finset.sum_le_sum hcell_hi
  rw [← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, htele0, htele2] at hslo hshi
  have hpow4 : h ^ 5 = h ^ 4 * h := by ring
  constructor
  · have hstep : h ^ 5 / 1920 * ∑ j ∈ Finset.range 98264, profF 4 ((j : ℝ) * h) ≤ h ^ 4 / 1920 * M4 := by
      have : h ^ 5 / 1920 * ∑ j ∈ Finset.range 98264, profF 4 ((j : ℝ) * h) =
          h ^ 4 / 1920 * (h * ∑ j ∈ Finset.range 98264, profF 4 ((j : ℝ) * h)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hsum4 (by positivity)
    dsimp [C1]; linarith
  · have hstep : h ^ 5 / 576 * ∑ j ∈ Finset.range 98264, profF 4 ((j : ℝ) * h) ≤ h ^ 4 / 576 * M4 := by
      have : h ^ 5 / 576 * ∑ j ∈ Finset.range 98264, profF 4 ((j : ℝ) * h) =
          h ^ 4 / 576 * (h * ∑ j ∈ Finset.range 98264, profF 4 ((j : ℝ) * h)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hsum4 (by positivity)
    dsimp [C1]; linarith

theorem trialMesh_mul_trialProfileNormalizer_bounds :
    (212181325411814 : ℝ) / (10 : ℝ) ^ 16 ≤ (trialMesh : ℝ) * (trialProfileNormalizer : ℝ) ∧
      (trialMesh : ℝ) * (trialProfileNormalizer : ℝ) ≤ (212181325411850 : ℝ) / (10 : ℝ) ^ 16 := by
  have hem := trialProfileNormalizer_euler_maclaurin
  set h : ℝ := (trialMesh : ℝ)
  set T : ℝ := (98264 : ℝ) * h
  set r : ℝ := (1 + profb * T) / (1 + profa * T)
  set rem : ℝ := r * (8 / 9 : ℝ) ^ 44
  have hlog98 := log_pos_rat_bounds (y := (9 / 8 : ℝ)) (by norm_num) 7
  have hrem_ge : (1 : ℝ) ≤ rem := by
    dsimp [rem, r, T, h]; unfold trialMesh profa profb; norm_num
  have hlog_rem := log_pos_rat_bounds (y := rem) hrem_ge 6
  have hr_eq : r = (9 / 8 : ℝ) ^ 44 * rem := by
    dsimp [rem]; ring
  have hlog_r : Real.log r = 44 * Real.log (9 / 8 : ℝ) + Real.log rem := by
    rw [hr_eq, Real.log_mul (by positivity) (by linarith), Real.log_pow]
    push_cast; rfl
  have hlog_lo : (5239144622124697 : ℝ) / (10 : ℝ) ^ 15 ≤ Real.log r := by
    rw [hlog_r]
    have h1 : (5239144622124697 : ℝ) / (10 : ℝ) ^ 15 ≤
        44 * (2 * ∑ m ∈ Finset.range 7, (((9 / 8 : ℝ) - 1) / ((9 / 8 : ℝ) + 1)) ^ (2 * m + 1) / (2 * m + 1 : ℝ)) +
        2 * ∑ m ∈ Finset.range 6, ((rem - 1) / (rem + 1)) ^ (2 * m + 1) / (2 * m + 1 : ℝ) := by
      dsimp [rem, r, T, h]; unfold trialMesh profa profb
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num
    linarith [hlog98.1, hlog_rem.1]
  have hlog_hi : Real.log r ≤ (5239144622124699 : ℝ) / (10 : ℝ) ^ 15 := by
    rw [hlog_r]
    have h1 :
        44 * (2 * (∑ m ∈ Finset.range 7, (((9 / 8 : ℝ) - 1) / ((9 / 8 : ℝ) + 1)) ^ (2 * m + 1) / (2 * m + 1 : ℝ)) +
          2 * (((9 / 8 : ℝ) - 1) / ((9 / 8 : ℝ) + 1)) ^ (2 * 7 + 1) / ((2 * 7 + 1 : ℝ) * (1 - (((9 / 8 : ℝ) - 1) / ((9 / 8 : ℝ) + 1)) ^ 2))) +
        (2 * (∑ m ∈ Finset.range 6, ((rem - 1) / (rem + 1)) ^ (2 * m + 1) / (2 * m + 1 : ℝ)) +
          2 * ((rem - 1) / (rem + 1)) ^ (2 * 6 + 1) / ((2 * 6 + 1 : ℝ) * (1 - ((rem - 1) / (rem + 1)) ^ 2))) ≤
        (5239144622124699 : ℝ) / (10 : ℝ) ^ 15 := by
      dsimp [rem, r, T, h]; unfold trialMesh profa profb
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num
    linarith [hlog98.2, hlog_rem.2]
  have hanti0 : profAntideriv 0 = -(profA ^ 2 / profa) - profB ^ 2 / profb := by
    unfold profAntideriv; simp
  have hantiT : profAntideriv T =
      -(profA ^ 2 / (profa * (1 + profa * T))) - profB ^ 2 / (profb * (1 + profb * T)) +
      (2 * profA * profB / (profb - profa)) * Real.log r := rfl
  have hc_pos : 0 < 2 * profA * profB / (profb - profa) := by
    unfold profA profB profa profb; norm_num
  have hlo_num : (212181325411814 : ℝ) / (10 : ℝ) ^ 16 ≤
      (-(profA ^ 2 / (profa * (1 + profa * T))) - profB ^ 2 / (profb * (1 + profb * T)) +
        (2 * profA * profB / (profb - profa)) * ((5239144622124697 : ℝ) / (10 : ℝ) ^ 15) -
        (-(profA ^ 2 / profa) - profB ^ 2 / profb)) -
      h ^ 2 / 24 * (profF 1 T - profF 1 0) -
      h ^ 4 / 1920 * (h * profF 4 0 + profF 3 T - profF 3 0) := by
    dsimp [T, h]
    unfold profF profG trialMesh profA profB profa profb
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial, Nat.choose]
    norm_num
  have hhi_num :
      (-(profA ^ 2 / (profa * (1 + profa * T))) - profB ^ 2 / (profb * (1 + profb * T)) +
        (2 * profA * profB / (profb - profa)) * ((5239144622124699 : ℝ) / (10 : ℝ) ^ 15) -
        (-(profA ^ 2 / profa) - profB ^ 2 / profb)) -
      h ^ 2 / 24 * (profF 1 T - profF 1 0) +
      h ^ 4 / 576 * (h * profF 4 0 + profF 3 T - profF 3 0) ≤
      (212181325411850 : ℝ) / (10 : ℝ) ^ 16 := by
    dsimp [T, h]
    unfold profF profG trialMesh profA profB profa profb
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial, Nat.choose]
    norm_num
  dsimp only at hem
  rw [hantiT, hanti0] at hem
  exact ⟨by nlinarith [hem.1, hlo_num, hlog_lo, hc_pos],
    by nlinarith [hem.2, hhi_num, hlog_hi, hc_pos]⟩

theorem trialPhysicalNormalizer_bounds :
    ((212181325411814 : ℝ) / (10 : ℝ) ^ 16) ^ 40 ≤ trialPhysicalNormalizer ∧
      trialPhysicalNormalizer ≤ ((212181325411850 : ℝ) / (10 : ℝ) ^ 16) ^ 40 := by
  unfold trialPhysicalNormalizer
  have hb := trialMesh_mul_trialProfileNormalizer_bounds
  have hnn : (0 : ℝ) ≤ (212181325411814 : ℝ) / (10 : ℝ) ^ 16 := by norm_num
  exact ⟨pow_le_pow_left₀ hnn hb.1 40, pow_le_pow_left₀ (hnn.trans hb.1) hb.2 40⟩

theorem trialPhysicalNormalizer_pos : 0 < trialPhysicalNormalizer := by
  have hb := trialPhysicalNormalizer_bounds.1
  have hpos : (0 : ℝ) < ((212181325411814 : ℝ) / (10 : ℝ) ^ 16) ^ 40 := by positivity
  linarith

end ProfileNormalizerBounds

end PrimeGap186
