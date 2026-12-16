import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2Rad
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsVolterraODE
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsKind12

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set PrimeGap186PhysicalIntegralBounds

namespace PrimeGap186

section AbelTail39Engine

/-- Lower bound `‖1 - exp(-σ) * rootOfUnity M ^ m‖ ≥ exp(-σ / 2) * (2 * sin(π * m / M))`
for `σ ≥ 0` and `0 ≤ m ≤ M / 2`. -/
lemma norm_one_sub_exp_neg_root_ge {M m : ℕ} (hM : 0 < M) (hm : 2 * m ≤ M) {σ : ℝ} :
    Real.exp (-σ / 2) * (2 * Real.sin (Real.pi * (m : ℝ) / (M : ℝ))) ≤
      ‖(1 : ℂ) - Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m‖ := by
  set r : ℝ := Real.exp (-σ)
  set θ : ℝ := 2 * Real.pi * (m : ℝ) / (M : ℝ)
  have hr_pos : 0 < r := Real.exp_pos _
  have hθ2 : θ / 2 = Real.pi * (m : ℝ) / (M : ℝ) := by simp only [θ]; ring
  have hsin_nn : 0 ≤ Real.sin (θ / 2) := by
    rw [hθ2]
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    rw [div_le_iff₀ hM_pos]
    have hm' : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show m ≤ M by omega)
    nlinarith [Real.pi_pos]
  have hnorm_sq : ‖(1 : ℂ) - Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m‖ ^ 2 =
      (1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2 := by
    have hz : Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m =
        ((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I := by
      rw [rootOfUnity_pow]
      have h1 : Complex.exp (-(σ : ℂ)) = (r : ℂ) := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
      have h2 : Complex.exp ((m : ℂ) * (2 * ↑Real.pi * Complex.I / (M : ℂ))) =
          Complex.exp ((θ : ℂ) * Complex.I) := by
        congr 1; simp only [θ]; push_cast; ring
      rw [h1, h2, Complex.exp_mul_I]
      simp only [Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    rw [hz, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.one_im,
      Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero, zero_sub]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul' (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2, Real.cos_sq'] at this
      linarith
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    nlinarith [hcos, hcs]
  have hr_half : Real.exp (-σ / 2) ^ 2 = r := by
    rw [sq, ← Real.exp_add]; simp only [r]; congr 1; ring
  have hsq_le : (Real.exp (-σ / 2) * (2 * Real.sin (θ / 2))) ^ 2 ≤
      ‖(1 : ℂ) - Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m‖ ^ 2 := by
    rw [hnorm_sq]
    have hlhs : (Real.exp (-σ / 2) * (2 * Real.sin (θ / 2))) ^ 2 =
        4 * r * Real.sin (θ / 2) ^ 2 := by
      calc _ = Real.exp (-σ / 2) ^ 2 * (4 * Real.sin (θ / 2) ^ 2) := by ring
        _ = r * (4 * Real.sin (θ / 2) ^ 2) := by rw [hr_half]
        _ = 4 * r * Real.sin (θ / 2) ^ 2 := by ring
    rw [hlhs]
    nlinarith [sq_nonneg (1 - r)]
  rw [← hθ2]
  nlinarith [sq_nonneg (‖(1 : ℂ) - Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m‖ -
      Real.exp (-σ / 2) * (2 * Real.sin (θ / 2))),
    norm_nonneg ((1 : ℂ) - Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m),
    mul_nonneg (Real.exp_nonneg (-σ / 2)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hsin_nn)]

/-- Elementary concavity bound: `Real.sin x ≥ (3 / Real.pi) * x` on `[0, Real.pi / 6]`. -/
lemma sin_ge_three_div_pi_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 6) :
    (3 / Real.pi) * x ≤ Real.sin x := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp
  have hpi : 0 < Real.pi := Real.pi_pos
  have htsin : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 6), t * Real.cos t ≤ Real.sin t := by
    have hmono : MonotoneOn (fun t : ℝ => Real.sin t - t * Real.cos t) (Set.Icc 0 (Real.pi / 6)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
      · exact ((Real.differentiable_sin.sub (differentiable_id.mul Real.differentiable_cos)).differentiableOn).mono interior_subset
      · intro t ht
        rw [interior_Icc] at ht
        have hd : HasDerivAt (fun u : ℝ => Real.sin u - u * Real.cos u) (t * Real.sin t) t := by
          have h1 : HasDerivAt (fun u : ℝ => Real.sin u - u * Real.cos u)
              (Real.cos t - (1 * Real.cos t + t * -Real.sin t)) t :=
            (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))
          convert h1 using 1; ring
        rw [hd.deriv]
        exact mul_nonneg ht.1.le (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2, Real.pi_pos]))
    intro t ht
    have h0 := hmono ⟨le_rfl, by positivity⟩ ht ht.1
    simp only [Real.sin_zero, zero_mul, sub_zero] at h0
    linarith
  have hanti : AntitoneOn (fun t : ℝ => Real.sin t / t) (Set.Icc x (Real.pi / 6)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact Real.continuous_sin.continuousOn.div continuousOn_id (fun t ht => (lt_of_lt_of_le hx_pos ht.1).ne')
    · intro t ht
      rw [interior_Icc] at ht
      exact ((Real.hasDerivAt_sin t).div (hasDerivAt_id t) (lt_trans hx_pos ht.1).ne').differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht_pos : 0 < t := lt_trans hx_pos ht.1
      have hd : HasDerivAt (fun u : ℝ => Real.sin u / u)
          ((Real.cos t * t - Real.sin t * 1) / t ^ 2) t :=
        (Real.hasDerivAt_sin t).div (hasDerivAt_id t) ht_pos.ne'
      rw [hd.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg t)
      have hle := htsin t ⟨ht_pos.le, ht.2.le⟩
      linarith
  have hcmp := hanti ⟨le_rfl, hx1⟩ ⟨hx1, le_rfl⟩ hx1
  dsimp only at hcmp
  rw [Real.sin_pi_div_six] at hcmp
  have hlhs : (1 / 2 : ℝ) / (Real.pi / 6) = 3 / Real.pi := by field_simp; ring
  rw [hlhs, le_div_iff₀ hx_pos] at hcmp
  exact hcmp

/-- For `m ≤ (4 * K_oct) / 3`, `2 * sin(π * m / (8 * K_oct)) ≥ 6 * m / (8 * K_oct)`. -/
lemma two_sin_pi_div_ge_linear {K_oct m : ℕ} (hK : 0 < K_oct) (hm : 3 * m ≤ 4 * K_oct) :
    (6 : ℝ) * (m : ℝ) / ((8 * K_oct : ℕ) : ℝ) ≤
      2 * Real.sin (Real.pi * (m : ℝ) / ((8 * K_oct : ℕ) : ℝ)) := by
  have h8K_pos : (0 : ℝ) < ((8 * K_oct : ℕ) : ℝ) := by positivity
  have hx1 : Real.pi * (m : ℝ) / ((8 * K_oct : ℕ) : ℝ) ≤ Real.pi / 6 := by
    rw [div_le_div_iff₀ h8K_pos (by norm_num)]
    have hm' : (3 : ℝ) * (m : ℝ) ≤ 4 * (K_oct : ℝ) := by exact_mod_cast hm
    have hcast : ((8 * K_oct : ℕ) : ℝ) = 8 * (K_oct : ℝ) := by push_cast; ring
    rw [hcast]
    nlinarith [Real.pi_pos]
  have hsin := sin_ge_three_div_pi_mul (by positivity) hx1
  have hlhs : 2 * ((3 / Real.pi) * (Real.pi * (m : ℝ) / ((8 * K_oct : ℕ) : ℝ))) =
      (6 : ℝ) * (m : ℝ) / ((8 * K_oct : ℕ) : ℝ) := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp; ring
  linarith

/-- For `4 * K_oct / 3 < m ≤ 4 * K_oct`, `2 * sin(π * m / (8 * K_oct)) ≥ 1`. -/
lemma two_sin_pi_div_ge_one {K_oct m : ℕ} (hK : 0 < K_oct)
    (hm_lo : 4 * K_oct ≤ 3 * m) (hm_hi : m ≤ 4 * K_oct) :
    (1 : ℝ) ≤ 2 * Real.sin (Real.pi * (m : ℝ) / ((8 * K_oct : ℕ) : ℝ)) := by
  have h8K_pos : (0 : ℝ) < ((8 * K_oct : ℕ) : ℝ) := by positivity
  have hlo : Real.pi / 6 ≤ Real.pi * (m : ℝ) / ((8 * K_oct : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) h8K_pos]
    have hm' : 4 * (K_oct : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hm_lo
    have hcast : ((8 * K_oct : ℕ) : ℝ) = 8 * (K_oct : ℝ) := by push_cast; ring
    rw [hcast]
    nlinarith [Real.pi_pos]
  have hhi : Real.pi * (m : ℝ) / ((8 * K_oct : ℕ) : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ h8K_pos (by norm_num)]
    have hm' : (m : ℝ) ≤ 4 * (K_oct : ℝ) := by exact_mod_cast hm_hi
    have hcast : ((8 * K_oct : ℕ) : ℝ) = 8 * (K_oct : ℝ) := by push_cast; ring
    rw [hcast]
    nlinarith [Real.pi_pos]
  have hmono : Real.sin (Real.pi / 6) ≤ Real.sin (Real.pi * (m : ℝ) / ((8 * K_oct : ℕ) : ℝ)) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hhi hlo
  rw [Real.sin_pi_div_six] at hmono
  linarith

/-- Elementary telescoping bound: for `1 ≤ K ≤ M1`,
`∑ m ∈ Finset.Ico K M1, (1 / (m : ℝ)) ^ 39 ≤ (1 / (K : ℝ)) ^ 39 * (1 + (K : ℝ) / 38)`. -/
lemma sum_inv_pow39_le {K M1 : ℕ} (hK : 1 ≤ K) :
    ∑ m ∈ Finset.Ico K M1, ((1 : ℝ) / (m : ℝ)) ^ 39 ≤
      ((1 : ℝ) / (K : ℝ)) ^ 39 * (1 + (K : ℝ) / 38) := by
  by_cases hKM : K < M1
  · have hsplit : Finset.Ico K M1 = insert K (Finset.Ico (K + 1) M1) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    -- Telescope: for `m ≥ 2`, `1 / m^39 ≤ (1 / 38) * (1 / (m - 1)^38 - 1 / m^38)`
    have hstep : ∀ m ∈ Finset.Ico (K + 1) M1,
        ((1 : ℝ) / (m : ℝ)) ^ 39 ≤
          (1 / 38 : ℝ) * (((1 : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ 38 - ((1 : ℝ) / (m : ℝ)) ^ 38) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        have : 0 < m := by omega
        positivity
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
        have : 1 ≤ m - 1 := by omega
        positivity
      have hm_eq : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        have : m - 1 + 1 = m := by omega
        exact_mod_cast this
      -- By Bernoulli: `(1 + 1 / (m - 1))^38 ≥ 1 + 38 / (m - 1) > 1 + 38 / m`?
      -- Even cleaner: `(m / (m - 1))^38 = (1 + 1 / (m - 1))^38 ≥ 1 + 38 / (m - 1)`
      -- Multiply by `1 / m^38`: `1 / (m - 1)^38 ≥ 1 / m^38 + 38 / ((m - 1) * m^38) ≥ 1 / m^38 + 38 / m^39`!
      have hbern : 1 + 38 * (1 / ((m - 1 : ℕ) : ℝ)) ≤ (1 + 1 / ((m - 1 : ℕ) : ℝ)) ^ 38 := by
        have hnonneg : (0 : ℝ) ≤ 1 / ((m - 1 : ℕ) : ℝ) := by positivity
        have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / ((m - 1 : ℕ) : ℝ) by linarith) 38
        simpa using h
      have hfrac : 1 + 1 / ((m - 1 : ℕ) : ℝ) = (m : ℝ) / ((m - 1 : ℕ) : ℝ) := by
        field_simp [hm1_pos.ne']; linarith
      rw [hfrac, div_pow] at hbern
      have hmul := mul_le_mul_of_nonneg_right hbern (show 0 ≤ ((1 : ℝ) / (m : ℝ)) ^ 38 by positivity)
      have hlhs_simp : (1 + 38 * (1 / ((m - 1 : ℕ) : ℝ))) * ((1 : ℝ) / (m : ℝ)) ^ 38 =
          ((1 : ℝ) / (m : ℝ)) ^ 38 + 38 * ((1 : ℝ) / ((m - 1 : ℕ) : ℝ)) * ((1 : ℝ) / (m : ℝ)) ^ 38 := by
        ring
      have hrhs_simp : ((m : ℝ) ^ 38 / ((m - 1 : ℕ) : ℝ) ^ 38) * ((1 : ℝ) / (m : ℝ)) ^ 38 =
          ((1 : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ 38 := by
        rw [div_pow, one_pow]; field_simp [hm_pos.ne', hm1_pos.ne']
      rw [hlhs_simp, hrhs_simp] at hmul
      have hcmp : ((1 : ℝ) / (m : ℝ)) ^ 39 ≤
          ((1 : ℝ) / ((m - 1 : ℕ) : ℝ)) * ((1 : ℝ) / (m : ℝ)) ^ 38 := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right
          (one_div_le_one_div_of_le hm1_pos (by linarith)) (by positivity)
      linarith
    have htele : ∑ m ∈ Finset.Ico (K + 1) M1,
        (((1 : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ 38 - ((1 : ℝ) / (m : ℝ)) ^ 38) =
        ((1 : ℝ) / (K : ℝ)) ^ 38 - ((1 : ℝ) / ((M1 - 1 : ℕ) : ℝ)) ^ 38 := by
      have hshift : ∑ m ∈ Finset.Ico (K + 1) M1,
          (((1 : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ 38 - ((1 : ℝ) / (m : ℝ)) ^ 38) =
          ∑ j ∈ Finset.Ico K (M1 - 1),
            (((1 : ℝ) / (j : ℝ)) ^ 38 - ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) ^ 38) := by
        refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_Ico] at hm ⊢; omega
        · intro m1 hm1 m2 hm2 h; rw [Finset.mem_Ico] at hm1 hm2; omega
        · intro j hj; rw [Finset.mem_Ico] at hj
          exact ⟨j + 1, Finset.mem_Ico.mpr (by omega), by omega⟩
        · intro m hm; rw [Finset.mem_Ico] at hm
          have : m - 1 + 1 = m := by omega
          rw [this]
      rw [hshift]
      have hneg : ∑ j ∈ Finset.Ico K (M1 - 1),
          (((1 : ℝ) / (j : ℝ)) ^ 38 - ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) ^ 38) =
          -(∑ j ∈ Finset.Ico K (M1 - 1),
            (((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) ^ 38 - ((1 : ℝ) / (j : ℝ)) ^ 38)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [hneg]
      have hsum_sub : ∀ n, ∑ j ∈ Finset.Ico K (K + n),
          (((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) ^ 38 - ((1 : ℝ) / (j : ℝ)) ^ 38) =
          ((1 : ℝ) / ((K + n : ℕ) : ℝ)) ^ 38 - ((1 : ℝ) / (K : ℝ)) ^ 38 := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [show K + (n + 1) = (K + n) + 1 by omega,
            Finset.sum_Ico_succ_top (by omega), ih]
          ring
      have hlen : K + (M1 - 1 - K) = M1 - 1 := by omega
      rw [← hlen, hsum_sub (M1 - 1 - K), hlen]
      ring
    have hsum_le : ∑ m ∈ Finset.Ico (K + 1) M1, ((1 : ℝ) / (m : ℝ)) ^ 39 ≤
        (1 / 38 : ℝ) * ((1 : ℝ) / (K : ℝ)) ^ 38 := by
      calc _ ≤ ∑ m ∈ Finset.Ico (K + 1) M1,
            (1 / 38 : ℝ) * (((1 : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ 38 - ((1 : ℝ) / (m : ℝ)) ^ 38) :=
          Finset.sum_le_sum hstep
        _ = (1 / 38 : ℝ) * (((1 : ℝ) / (K : ℝ)) ^ 38 - ((1 : ℝ) / ((M1 - 1 : ℕ) : ℝ)) ^ 38) := by
          rw [← Finset.mul_sum, htele]
        _ ≤ (1 / 38 : ℝ) * ((1 : ℝ) / (K : ℝ)) ^ 38 := by
          nlinarith [show 0 ≤ ((1 : ℝ) / ((M1 - 1 : ℕ) : ℝ)) ^ 38 by positivity]
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hrhs_eq : ((1 : ℝ) / (K : ℝ)) ^ 39 * (1 + (K : ℝ) / 38) =
        ((1 : ℝ) / (K : ℝ)) ^ 39 + (1 / 38 : ℝ) * ((1 : ℝ) / (K : ℝ)) ^ 38 := by
      rw [mul_add, mul_one, show (39 : ℕ) = 38 + 1 by rfl, pow_succ]
      field_simp [hK_pos.ne']
    linarith
  · have hemp : Finset.Ico K M1 = ∅ := Finset.Ico_eq_empty hKM
    rw [hemp, Finset.sum_empty]
    positivity

/-- Master 39-factor Abel high-frequency tail bound for `inner2_quad_dft_of_blocks`.
Given `C_tail` upper-bounding `∑_{s₁, s₂} L1_Q[s₁, s₂] * C_G[s₁, s₂]` where
`‖genPoly D (S s₁ s₂) z‖ ≤ C_G[s₁, s₂] / ‖1 - z‖^39`, certifies `hhi` via a single `IBox2`
inequality. -/
theorem inner2_abel_tail_39_sound {K_oct K_freq D : ℕ}
    (hK_oct : 0 < K_oct) (hK1 : 1 ≤ K_freq) (hKH : K_freq ≤ 4 * K_oct)
    {σ prefVal : ℝ} (hpref_nn : 0 ≤ prefVal)
    {sigRadNum sigRadDen : ℤ} (hden : 0 < sigRadDen) (hsig_nn : 0 ≤ sigRadNum)
    (S : Fin 11 → Fin 11 → ℕ → ℝ)
    (C_G : Fin 11 → Fin 11 → ℝ) (hCG_nn : ∀ s₁ s₂, 0 ≤ C_G s₁ s₂)
    (hG_abel : ∀ (m : ℕ), K_freq ≤ m → m ≤ 4 * K_oct → ∀ s₁ s₂ : Fin 11,
      let z := Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m
      ‖genPoly D (S s₁ s₂) z‖ ≤ C_G s₁ s₂ / ‖(1 : ℂ) - z‖ ^ 39)
    {C_tail : ℝ}
    (hC_tail : ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
      (((imatGet2 (inner2RadL1Mat sigRadNum sigRadDen) s₁ s₂).hi : ℝ) / (iScale2 : ℝ)) *
        C_G s₁ s₂ ≤ C_tail)
    {hiScaled : ℤ}
    (hhi_check :
      2 * prefVal * C_tail * Real.exp (39 * σ / 2) *
        ((((8 * K_oct : ℕ) : ℝ) / (6 * (K_freq : ℝ))) ^ 39 * (1 + (K_freq : ℝ) / 38) +
          ((4 * K_oct : ℕ) : ℝ)) ≤ (hiScaled : ℝ) / (iScale2 : ℝ)) :
    2 * ∑ m ∈ Finset.Ico K_freq (4 * K_oct),
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            ((prefVal * Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) *
          genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m)‖ +
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            ((prefVal * Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ (4 * K_oct)) *
          genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ (4 * K_oct))‖ ≤
        (hiScaled : ℝ) / (iScale2 : ℝ) := by
  set H : ℕ := 4 * K_oct
  set σ_rad : ℝ := (sigRadNum : ℝ) / (sigRadDen : ℝ)
  -- Per-frequency norm bound `‖F(m)‖ ≤ prefVal * C_tail / ‖1 - z_m‖^39`
  have hFm_bd : ∀ m, K_freq ≤ m → m ≤ H →
      ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
          ((prefVal * Real.exp (σ_rad * (r : ℝ)) *
            (trialKernel012 s₁ r / (10000000000 : ℝ)) *
            (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
            (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) *
        genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m)‖ ≤
      prefVal * C_tail /
        ‖(1 : ℂ) - Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m‖ ^ 39 := by
    intro m hmK hmH
    set z := Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m
    have hnorm_rad : ∀ s₁ s₂ : Fin 11,
        ‖∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
          ((prefVal * Real.exp (σ_rad * (r : ℝ)) *
            (trialKernel012 s₁ r / (10000000000 : ℝ)) *
            (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
            (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m‖ ≤
        prefVal * (((imatGet2 (inner2RadL1Mat sigRadNum sigRadDen) s₁ s₂).hi : ℝ) / (iScale2 : ℝ)) := by
      intro s₁ s₂
      calc _ ≤ ∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            ‖((prefVal * Real.exp (σ_rad * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m‖ := norm_sum_le _ _
        _ = prefVal * ∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            |trialKernel012 s₁ r / (10000000000 : ℝ)| *
            |trialKernel012 s₂ r / (10000000000 : ℝ)| *
            Real.exp (σ_rad * (r : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [norm_mul, norm_pow, norm_zpow, rootOfUnity_norm, one_zpow, one_pow, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg hpref_nn, abs_of_nonneg (Real.exp_nonneg _)]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (inner2RadL1Mat_sound hden hsig_nn s₁ s₂) hpref_nn
    calc _ ≤ ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          ‖(∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            ((prefVal * Real.exp (σ_rad * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) *
            genPoly D (S s₁ s₂) z‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
      _ ≤ ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (prefVal * (((imatGet2 (inner2RadL1Mat sigRadNum sigRadDen) s₁ s₂).hi : ℝ) / (iScale2 : ℝ))) *
            (C_G s₁ s₂ / ‖(1 : ℂ) - z‖ ^ 39) := by
          refine Finset.sum_le_sum (fun s₁ _ => Finset.sum_le_sum (fun s₂ _ => ?_))
          rw [norm_mul]
          exact mul_le_mul (hnorm_rad s₁ s₂) (hG_abel m hmK hmH s₁ s₂) (norm_nonneg _)
            (mul_nonneg hpref_nn ((Finset.sum_nonneg (fun r _ =>
              mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_nonneg _))).trans
              (inner2RadL1Mat_sound hden hsig_nn s₁ s₂)))
      _ = prefVal * (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
            (((imatGet2 (inner2RadL1Mat sigRadNum sigRadDen) s₁ s₂).hi : ℝ) / (iScale2 : ℝ)) *
              C_G s₁ s₂) / ‖(1 : ℂ) - z‖ ^ 39 := by
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl (fun s₁ _ => ?_)
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl (fun s₂ _ => by ring)
      _ ≤ prefVal * C_tail / ‖(1 : ℂ) - z‖ ^ 39 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC_tail hpref_nn)
            (pow_nonneg (norm_nonneg _) _)
  -- Note `0 ≤ C_tail`
  have hC_tail_nn : 0 ≤ C_tail := by
    refine (Finset.sum_nonneg (fun s₁ _ => Finset.sum_nonneg (fun s₂ _ => ?_))).trans hC_tail
    exact mul_nonneg ((Finset.sum_nonneg (fun r _ =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_nonneg _))).trans
      (inner2RadL1Mat_sound hden hsig_nn s₁ s₂)) (hCG_nn s₁ s₂)
  -- Bound `2 * ∑_{m=K}^{H-1} 1 / ‖1 - z_m‖^39 + 1 / ‖1 - z_H‖^39`
  have hexp_inv39 : ∀ x : ℝ, 0 < x →
      1 / (Real.exp (-σ / 2) * x) ^ 39 = Real.exp (39 * σ / 2) * (1 / x) ^ 39 := by
    intro x hx
    rw [mul_pow, div_pow, one_pow, ← Real.exp_nat_mul]
    have hmul : (39 : ℕ) * (-σ / 2) = -(39 * σ / 2) := by push_cast; ring
    rw [hmul, Real.exp_neg]
    field_simp [hx.ne', (Real.exp_pos (39 * σ / 2)).ne']
  set M1 : ℕ := max K_freq (H / 3 + 1)
  have hM1_le : M1 ≤ H + 1 := by omega
  have hsum_inv :
      2 * ∑ m ∈ Finset.Ico K_freq H,
        1 / ‖(1 : ℂ) - Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m‖ ^ 39 +
      1 / ‖(1 : ℂ) - Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ H‖ ^ 39 ≤
      2 * Real.exp (39 * σ / 2) *
        ((((8 * K_oct : ℕ) : ℝ) / (6 * (K_freq : ℝ))) ^ 39 * (1 + (K_freq : ℝ) / 38) +
          (H : ℝ)) := by
    have hlow_sum : ∑ m ∈ Finset.Ico K_freq (min M1 H),
        1 / ‖(1 : ℂ) - Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m‖ ^ 39 ≤
        Real.exp (39 * σ / 2) *
          ((((8 * K_oct : ℕ) : ℝ) / (6 * (K_freq : ℝ))) ^ 39 * (1 + (K_freq : ℝ) / 38)) := by
      have hterm : ∀ m ∈ Finset.Ico K_freq (min M1 H),
          1 / ‖(1 : ℂ) - Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m‖ ^ 39 ≤
          Real.exp (39 * σ / 2) * (((8 * K_oct : ℕ) : ℝ) / 6) ^ 39 * ((1 : ℝ) / (m : ℝ)) ^ 39 := by
        intro m hm
        rw [Finset.mem_Ico] at hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by
          have : 0 < m := by omega
          positivity
        have hlin := two_sin_pi_div_ge_linear hK_oct (show 3 * m ≤ 4 * K_oct by omega)
        have hnorm := norm_one_sub_exp_neg_root_ge (M := 8 * K_oct) (m := m) (by omega) (by omega) (σ := σ)
        have hpos : 0 < (6 : ℝ) * (m : ℝ) / ((8 * K_oct : ℕ) : ℝ) := by positivity
        have hle := (mul_le_mul_of_nonneg_left hlin (Real.exp_nonneg (-σ / 2))).trans hnorm
        have hinv : 1 / ‖(1 : ℂ) - Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m‖ ^ 39 ≤
            1 / (Real.exp (-σ / 2) * ((6 : ℝ) * (m : ℝ) / ((8 * K_oct : ℕ) : ℝ))) ^ 39 :=
          one_div_le_one_div_of_le (pow_pos (mul_pos (Real.exp_pos _) hpos) 39)
            (pow_le_pow_left₀ (mul_nonneg (Real.exp_nonneg _) hpos.le) hle 39)
        rw [hexp_inv39 _ hpos] at hinv
        have hsimp : (1 / ((6 : ℝ) * (m : ℝ) / ((8 * K_oct : ℕ) : ℝ))) ^ 39 =
            (((8 * K_oct : ℕ) : ℝ) / 6) ^ 39 * ((1 : ℝ) / (m : ℝ)) ^ 39 := by
          rw [← mul_pow]; congr 1; field_simp [hm_pos.ne']
        rw [hsimp] at hinv; linarith
      calc _ ≤ ∑ m ∈ Finset.Ico K_freq (min M1 H),
            Real.exp (39 * σ / 2) * (((8 * K_oct : ℕ) : ℝ) / 6) ^ 39 * ((1 : ℝ) / (m : ℝ)) ^ 39 :=
          Finset.sum_le_sum hterm
        _ = Real.exp (39 * σ / 2) * (((8 * K_oct : ℕ) : ℝ) / 6) ^ 39 *
            ∑ m ∈ Finset.Ico K_freq (min M1 H), ((1 : ℝ) / (m : ℝ)) ^ 39 := by
          rw [← Finset.mul_sum]
        _ ≤ Real.exp (39 * σ / 2) * (((8 * K_oct : ℕ) : ℝ) / 6) ^ 39 *
            (((1 : ℝ) / (K_freq : ℝ)) ^ 39 * (1 + (K_freq : ℝ) / 38)) :=
          mul_le_mul_of_nonneg_left (sum_inv_pow39_le hK1) (by positivity)
        _ = Real.exp (39 * σ / 2) *
            ((((8 * K_oct : ℕ) : ℝ) / (6 * (K_freq : ℝ))) ^ 39 * (1 + (K_freq : ℝ) / 38)) := by
          have hmul : (((8 * K_oct : ℕ) : ℝ) / 6) ^ 39 * ((1 : ℝ) / (K_freq : ℝ)) ^ 39 =
              (((8 * K_oct : ℕ) : ℝ) / (6 * (K_freq : ℝ))) ^ 39 := by
            rw [← mul_pow]; congr 1; ring
          calc Real.exp (39 * σ / 2) * (((8 * K_oct : ℕ) : ℝ) / 6) ^ 39 *
                (((1 : ℝ) / (K_freq : ℝ)) ^ 39 * (1 + (K_freq : ℝ) / 38))
              = Real.exp (39 * σ / 2) *
                  (((((8 * K_oct : ℕ) : ℝ) / 6) ^ 39 * ((1 : ℝ) / (K_freq : ℝ)) ^ 39) *
                    (1 + (K_freq : ℝ) / 38)) := by ring
            _ = _ := by rw [hmul]
    have hhi_term : ∀ m, min M1 H ≤ m → m ≤ H →
        1 / ‖(1 : ℂ) - Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m‖ ^ 39 ≤
        Real.exp (39 * σ / 2) := by
      intro m hm_lo hm_hi
      have hge1 := two_sin_pi_div_ge_one hK_oct (show 4 * K_oct ≤ 3 * m by omega) hm_hi
      have hnorm := norm_one_sub_exp_neg_root_ge (M := 8 * K_oct) (m := m) (by omega) (by omega) (σ := σ)
      have hle := (mul_le_mul_of_nonneg_left hge1 (Real.exp_nonneg (-σ / 2))).trans hnorm
      have hinv : 1 / ‖(1 : ℂ) - Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m‖ ^ 39 ≤
          1 / (Real.exp (-σ / 2) * 1) ^ 39 :=
        one_div_le_one_div_of_le (pow_pos (by positivity) 39)
          (pow_le_pow_left₀ (by positivity) hle 39)
      rw [hexp_inv39 1 one_pos] at hinv
      simpa using hinv
    have hsplit_H : ∑ m ∈ Finset.Ico K_freq H,
        1 / ‖(1 : ℂ) - Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m‖ ^ 39 =
        ∑ m ∈ Finset.Ico K_freq (min M1 H),
          1 / ‖(1 : ℂ) - Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m‖ ^ 39 +
        ∑ m ∈ Finset.Ico (min M1 H) H,
          1 / ‖(1 : ℂ) - Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m‖ ^ 39 :=
      (Finset.sum_Ico_consecutive _ (by omega) (min_le_right M1 H)).symm
    have hhi_sum : ∑ m ∈ Finset.Ico (min M1 H) H,
        1 / ‖(1 : ℂ) - Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m‖ ^ 39 ≤
        ((H - min M1 H : ℕ) : ℝ) * Real.exp (39 * σ / 2) := by
      calc _ ≤ ∑ _m ∈ Finset.Ico (min M1 H) H, Real.exp (39 * σ / 2) :=
            Finset.sum_le_sum (fun m hm => hhi_term m (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2.le)
        _ = _ := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hH_term := hhi_term H (min_le_right M1 H) le_rfl
    have hcard_le : 2 * ((H - min M1 H : ℕ) : ℝ) + 1 ≤ 2 * (H : ℝ) := by
      have : 1 ≤ min M1 H := by omega
      have h1 : (H - min M1 H : ℕ) + 1 ≤ H := by omega
      have h1' : ((H - min M1 H : ℕ) : ℝ) + 1 ≤ (H : ℝ) := by exact_mod_cast h1
      linarith
    rw [hsplit_H]
    nlinarith [hlow_sum, hhi_sum, hH_term, hcard_le, Real.exp_pos (39 * σ / 2)]
  calc _ ≤ 2 * ∑ m ∈ Finset.Ico K_freq H,
        (prefVal * C_tail / ‖(1 : ℂ) - Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m‖ ^ 39) +
        (prefVal * C_tail / ‖(1 : ℂ) - Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ H‖ ^ 39) :=
      add_le_add
        (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun m hm => hFm_bd m (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2.le))
          (by norm_num))
        (hFm_bd H hKH le_rfl)
    _ = prefVal * C_tail *
        (2 * ∑ m ∈ Finset.Ico K_freq H,
          1 / ‖(1 : ℂ) - Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m‖ ^ 39 +
          1 / ‖(1 : ℂ) - Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ H‖ ^ 39) := by
      rw [mul_add, ← mul_assoc, mul_comm (prefVal * C_tail) 2, mul_assoc]
      congr 1
      · congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ => by ring)
      · ring
    _ ≤ prefVal * C_tail * (2 * Real.exp (39 * σ / 2) *
        ((((8 * K_oct : ℕ) : ℝ) / (6 * (K_freq : ℝ))) ^ 39 * (1 + (K_freq : ℝ) / 38) +
          (H : ℝ))) :=
      mul_le_mul_of_nonneg_left hsum_inv (mul_nonneg hpref_nn hC_tail_nn)
    _ = 2 * prefVal * C_tail * Real.exp (39 * σ / 2) *
        ((((8 * K_oct : ℕ) : ℝ) / (6 * (K_freq : ℝ))) ^ 39 * (1 + (K_freq : ℝ) / 38) +
          (H : ℝ)) := by ring
    _ ≤ (hiScaled : ℝ) / (iScale2 : ℝ) := hhi_check

end AbelTail39Engine

section Inner2Kind0GMatEngine

/-- Build the `11 × 11` frequency matrix `G(m)` for `kind = 0` (`d = 39`) from
`f0Boxes f1Boxes : List CBox2` (length 13) using `evalOneMarkedBlock2 39`. -/
def evalInner2Kind0GEntry2 (f0Boxes f1Boxes : List CBox2) (s₁ s₂ : Fin 11) : CBox2 :=
  (expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)).foldl
    (fun acc p => acc.add ((evalOneMarkedBlock2 39 f0Boxes f1Boxes p.2).scaleInt (p.1 : ℤ)))
    (CBox2.ofIBox (IBox2.ofInt 0))

def evalInner2Kind0GMat2 (f0Boxes f1Boxes : List CBox2) : List (List CBox2) :=
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      evalInner2Kind0GEntry2 f0Boxes f1Boxes s₁ s₂

/-- Soundness of `evalInner2Kind0GMat2` for any `f0 f1 : ℕ → ℝ` and `z : ℂ`:
encloses the exact degree `39 * N` generating polynomial of the truncated 39-fold convolution. -/
theorem mem_evalInner2Kind0GMat2 {N : ℕ} {f0 f1 : ℕ → ℝ} {z : ℂ}
    {f0Boxes f1Boxes : List CBox2}
    (hlen0 : f0Boxes.length = 13) (hlen1 : f1Boxes.length = 13)
    (hf0 : ∀ e (he : e < 13),
      (f0Boxes[e]'(by omega)).mem (genPoly N (fun n => f0 n * (trialCellMidpoint n : ℝ) ^ e) z))
    (hf1 : ∀ e (he : e < 13),
      (f1Boxes[e]'(by omega)).mem (genPoly N (fun n => f1 n * (trialCellMidpoint n : ℝ) ^ e) z))
    (s₁ s₂ : Fin 11) :
    (cmatGet2 (evalInner2Kind0GMat2 f0Boxes f1Boxes) s₁ s₂).mem
      (genPoly (39 * N + 1) (fun r =>
        ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          p.1 * oneMarkedBlockConv 39 (truncSeq N f0) (truncSeq N f1) p.2 r)).sum) z) := by
  unfold cmatGet2 evalInner2Kind0GMat2
  simp only [List.getD_eq_getElem, List.length_map, List.length_finRange, Fin.is_lt,
    List.getElem_map, List.getElem_finRange]
  unfold evalInner2Kind0GEntry2
  have hf0' : ∀ e, e < f0Boxes.length →
      (f0Boxes.getD e (CBox2.ofIBox (IBox2.ofInt 0))).mem (sourceShellGenPoly N f0 e z) := by
    intro e he
    rw [List.getD_eq_getElem _ _ he]
    exact hf0 e (by omega)
  have hf1' : ∀ e, e < f1Boxes.length →
      (f1Boxes.getD e (CBox2.ofIBox (IBox2.ofInt 0))).mem (sourceShellGenPoly N f1 e z) := by
    intro e he
    rw [List.getD_eq_getElem _ _ he]
    exact hf1 e (by omega)
  have hdeg : ∀ p ∈ expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂),
      p.2.length ≤ 39 ∧ ∀ e ∈ p.2, e < 13 := by
    intro p hp
    have hcheck : (List.finRange 11).all (fun a => (List.finRange 11).all (fun b =>
        (expandSignatureNat 39 (trialAngularList a ++ trialAngularList b)).all (fun q =>
          decide (q.2.length ≤ 39) && q.2.all (fun e => decide (e < 13))))) = true := by
      decide
    have h1 := List.all_eq_true.mp hcheck s₁ (List.mem_finRange s₁)
    have h2 := List.all_eq_true.mp h1 s₂ (List.mem_finRange s₂)
    have h3 := List.all_eq_true.mp h2 p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h3
    exact ⟨h3.1, h3.2⟩
  have hgen_list : ∀ (ps : List (ℕ × List ℕ)) (initB : CBox2) (initC : ℂ),
      initB.mem initC →
      (∀ p ∈ ps, p.2.length ≤ 39 ∧ ∀ e ∈ p.2, e < 13) →
      (ps.foldl (fun acc p => acc.add ((evalOneMarkedBlock2 39 f0Boxes f1Boxes p.2).scaleInt (p.1 : ℤ)))
        initB).mem
      (initC + genPoly (39 * N + 1) (fun r =>
        (ps.map (fun p => (p.1 : ℝ) * oneMarkedBlockConv 39 (truncSeq N f0) (truncSeq N f1) p.2 r)).sum) z) := by
    intro ps
    induction ps with
    | nil =>
        intro initB initC hinit _
        simp [genPoly]
        exact hinit
    | cons p ps' ih =>
        intro initB initC hinit hps
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have hp := hps p List.mem_cons_self
        have hblock0 := mem_evalOneMarkedBlock2 (d := 39) (N := N) (f0 := f0) (f1 := f1) (z := z)
          (by omega) (by omega) (fun e he => by have := hp.2 e he; omega)
          (fun e he => by have := hp.2 e he; omega) hf0' hf1'
        have hblock : (evalOneMarkedBlock2 39 f0Boxes f1Boxes p.2).mem
            (genPoly (39 * N + 1) (oneMarkedBlockConv 39 (truncSeq N f0) (truncSeq N f1) p.2) z) := by
          rw [oneMarkedBlockConv_genPoly_eq (by omega)]
          exact hblock0
        have hsc := CBox2.mem_scaleInt (p.1 : ℤ) hblock
        have hstep := ih _ _ (CBox2.mem_add hinit hsc)
          (fun q hq => hps q (List.mem_cons_of_mem _ hq))
        have hsplit : genPoly (39 * N + 1) (fun r =>
            (p.1 : ℝ) * oneMarkedBlockConv 39 (truncSeq N f0) (truncSeq N f1) p.2 r +
              (ps'.map (fun q => (q.1 : ℝ) * oneMarkedBlockConv 39 (truncSeq N f0) (truncSeq N f1) q.2 r)).sum) z =
            ((p.1 : ℤ) : ℂ) * genPoly (39 * N + 1) (oneMarkedBlockConv 39 (truncSeq N f0) (truncSeq N f1) p.2) z +
            genPoly (39 * N + 1) (fun r =>
              (ps'.map (fun q => (q.1 : ℝ) * oneMarkedBlockConv 39 (truncSeq N f0) (truncSeq N f1) q.2 r)).sum) z := by
          unfold genPoly
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          push_cast; ring
        rw [hsplit]
        simpa [add_assoc] using hstep
  have h0 := hgen_list (expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂))
    (CBox2.ofIBox (IBox2.ofInt 0)) 0 (CBox2.mem_ofIBox (IBox2.mem_ofInt 0)) hdeg
  rw [expandSignature_eq_map_nat]
  simpa [zero_add, List.map_map, Function.comp_def] using h0

/-- Computable `TV` upper bound for `G_{s₁, s₂}(z)` in `kind = 0`:
if `‖genPoly N (f0_e) z‖ ≤ tv0[e] / ‖1 - z‖` and `‖genPoly N (f1_e) z‖ ≤ tv1[e] / ‖1 - z‖`,
then `‖genPoly N (S s₁ s₂) z‖ ≤ evalInner2Kind0TVEntry2 tv0 tv1 s₁ s₂ / ‖1 - z‖^39`. -/
def evalOneMarkedTV2 (tv0 tv1 : List IBox2) (B : List ℕ) : IBox2 :=
  let rem := 39 - B.length
  let g0 := tv0.getD 0 (IBox2.ofInt 0)
  let g1 := tv1.getD 0 (IBox2.ofInt 0)
  let prodB := B.foldl (fun acc e => acc.mulFast (tv0.getD e (IBox2.ofInt 0))) (IBox2.ofInt 1)
  let t1 := ((IBox2.ofInt (rem : ℤ)).mulFast g1).mulFast ((g0.pow (rem - 1)).mulFast prodB)
  let sumMarked := (List.range B.length).foldl (fun acc idx =>
    let prodIdx := (List.range B.length).foldl (fun p j =>
      let e := B.getD j 0
      p.mulFast (if j = idx then tv1.getD e (IBox2.ofInt 0) else tv0.getD e (IBox2.ofInt 0)))
      (IBox2.ofInt 1)
    acc.add prodIdx) (IBox2.ofInt 0)
  t1.add ((g0.pow rem).mulFast sumMarked)

def evalInner2Kind0TVEntry2 (tv0 tv1 : List IBox2) (s₁ s₂ : Fin 11) : IBox2 :=
  (expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)).foldl
    (fun acc p => acc.add ((IBox2.ofInt (p.1 : ℤ)).mulFast (evalOneMarkedTV2 tv0 tv1 p.2)))
    (IBox2.ofInt 0)

/-- Computable `C_tail` upper bound `∑_{s₁, s₂} L1_Q[s₁, s₂] * TV_G[s₁, s₂]`. -/
def evalInner2Kind0CTail2 (sigRadNum sigRadDen : ℤ) (tv0 tv1 : List IBox2) : IBox2 :=
  let L1 := inner2RadL1Mat sigRadNum sigRadDen
  (List.finRange 11).foldl (fun acc1 s₁ =>
    (List.finRange 11).foldl (fun acc2 s₂ =>
      acc2.add ((imatGet2 L1 s₁ s₂).mulFast (evalInner2Kind0TVEntry2 tv0 tv1 s₁ s₂)))
      acc1) (IBox2.ofInt 0)

end Inner2Kind0GMatEngine

section Inner2Kind0RowCertifier

/-- Complete row-level certifier for `innerBaseOrderTwoBounds` `kind = 0` rows (`j = 0..4`):
reduces directly to `inner2_quad_dft_of_blocks` and `inner2_kind0_lintegral_le_scaled_quad_sum`. -/
theorem certify_inner2_kind0_row (j target K_oct K_freq Nt : ℕ)
    (hk0 : physicalSourceComponentKind 2 j = 0)
    (ha : 0 < ((physicalSourceComponentEndpoints 2 j).1 : ℝ))
    (hab : ((physicalSourceComponentEndpoints 2 j).1 : ℝ) ≤
      ((physicalSourceComponentEndpoints 2 j).2 : ℝ))
    (hb_cap : ((physicalSourceComponentEndpoints 2 j).2 : ℝ) ≤ (35265 : ℝ) * (trialMesh : ℝ))
    (hord : ((physicalSourceGroup 2).order : ℝ) = 2)
    (hK_oct : 0 < K_oct) (hK1 : 1 ≤ K_freq) (hKH : K_freq ≤ 4 * K_oct)
    (h87233_M : 87233 < 8 * K_oct) (hNt : 1 ≤ Nt)
    (σ : ℝ) {sigRadNum sigRadDen : ℤ} (hden : 0 < sigRadDen) (hsig_nn : 0 ≤ sigRadNum)
    (hσ_rad : σ + (physicalSourceTheta 2 j : ℝ) * (trialMesh : ℝ) =
      (sigRadNum : ℝ) / (sigRadDen : ℝ))
    {prefBox : IBox2}
    (hpref : prefBox.mem
      (Real.exp ((physicalSourceTheta 2 j : ℝ) *
        (((physicalSourceComponentEndpoints 2 j).2 : ℝ) - ((physicalSourceGroup 2).threshold : ℝ))) /
        (cNorm : ℝ)))
    {freqG : List (ℕ × List (List CBox2))}
    (hfreq_ms : freqG.map Prod.fst = List.range K_freq)
    (hG : ∀ entry ∈ freqG, ∀ s₁ s₂ : Fin 11,
      (cmatGet2 entry.2 s₁ s₂).mem
        (genPoly 87234 (fun r =>
          ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
            p.1 * oneMarkedBlockConv 39
              (inner2NormW0 ((physicalSourceComponentEndpoints 2 j).1 : ℝ) (physicalSourceTheta 2 j : ℝ))
              (inner2NormW1 ((physicalSourceComponentEndpoints 2 j).1 : ℝ)
                ((physicalSourceComponentEndpoints 2 j).2 : ℝ) (physicalSourceTheta 2 j : ℝ))
              p.2 r)).sum)
          (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ entry.1)))
    {blkHi : List ℤ} (hblkHi_len : blkHi.length = 13)
    (hblks : ∀ i (hi : i < 13),
      (evalInner2RadBlockQuad2 (inner2RBlks.getD i inner2RadBlkDef) K_oct Nt
        sigRadNum sigRadDen freqG).hi ≤ blkHi[i]'(by omega))
    {hiScaled : ℤ}
    (hhi : 2 * ∑ m ∈ Finset.Ico K_freq (4 * K_oct),
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            (((Real.exp ((physicalSourceTheta 2 j : ℝ) *
                (((physicalSourceComponentEndpoints 2 j).2 : ℝ) - ((physicalSourceGroup 2).threshold : ℝ))) /
                (cNorm : ℝ)) *
              Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) *
          genPoly 87234 (fun r =>
            ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
              p.1 * oneMarkedBlockConv 39
                (inner2NormW0 ((physicalSourceComponentEndpoints 2 j).1 : ℝ) (physicalSourceTheta 2 j : ℝ))
                (inner2NormW1 ((physicalSourceComponentEndpoints 2 j).1 : ℝ)
                  ((physicalSourceComponentEndpoints 2 j).2 : ℝ) (physicalSourceTheta 2 j : ℝ))
                p.2 r)).sum)
            (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m)‖ +
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            (((Real.exp ((physicalSourceTheta 2 j : ℝ) *
                (((physicalSourceComponentEndpoints 2 j).2 : ℝ) - ((physicalSourceGroup 2).threshold : ℝ))) /
                (cNorm : ℝ)) *
              Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ (4 * K_oct)) *
          genPoly 87234 (fun r =>
            ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
              p.1 * oneMarkedBlockConv 39
                (inner2NormW0 ((physicalSourceComponentEndpoints 2 j).1 : ℝ) (physicalSourceTheta 2 j : ℝ))
                (inner2NormW1 ((physicalSourceComponentEndpoints 2 j).1 : ℝ)
                  ((physicalSourceComponentEndpoints 2 j).2 : ℝ) (physicalSourceTheta 2 j : ℝ))
                p.2 r)).sum)
            (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ (4 * K_oct))‖ ≤
        (hiScaled : ℝ) / (iScale2 : ℝ))
    (hfinal :
      let loBox := prefBox.mulFast ⟨0, max 0 blkHi.sum⟩
      (loBox.hi + hiScaled) * 40 * (10 : ℤ) ^ 22 ≤
        (target : ℤ) * 23685317815 * (8 * (K_oct : ℤ))) :
    ∫⁻ Y : Fin 39 → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover 2 j Y *
        outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2)
      ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure) ≤
    ENNReal.ofReal (sourceTargetBound target) := by
  have hstep := inner2_kind0_lintegral_le_scaled_quad_sum j hk0 ha hab hb_cap hord
  dsimp only at hstep
  refine hstep.trans (ENNReal.ofReal_le_ofReal ?_)
  have hf0_nn : ∀ n, 0 ≤ inner2NormW0 ((physicalSourceComponentEndpoints 2 j).1 : ℝ)
      (physicalSourceTheta 2 j : ℝ) n := fun n =>
    div_nonneg (mul_nonneg (kind0ScaledWeight0_nonneg _ _ _ _) (sq_nonneg _)) cNorm_pos.le
  have hf1_nn : ∀ n, 0 ≤ inner2NormW1 ((physicalSourceComponentEndpoints 2 j).1 : ℝ)
      ((physicalSourceComponentEndpoints 2 j).2 : ℝ) (physicalSourceTheta 2 j : ℝ) n := fun n =>
    div_nonneg (mul_nonneg (kind0ScaledWeight1_nonneg _ _ _ _ _) (sq_nonneg _)) cNorm_pos.le
  have hPSD : ∀ r ∈ Finset.Icc (84931 : ℕ) 87233, ∀ n < 87234,
      0 ≤ ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (trialKernel012 s₁ r / (10000000000 : ℝ)) *
        (trialKernel012 s₂ r / (10000000000 : ℝ)) *
          ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
            p.1 * oneMarkedBlockConv 39
              (inner2NormW0 ((physicalSourceComponentEndpoints 2 j).1 : ℝ) (physicalSourceTheta 2 j : ℝ))
              (inner2NormW1 ((physicalSourceComponentEndpoints 2 j).1 : ℝ)
                ((physicalSourceComponentEndpoints 2 j).2 : ℝ) (physicalSourceTheta 2 j : ℝ))
              p.2 n)).sum :=
    fun r _ n _ => oneMarked_quad_psd 39 (fun s => trialKernel012 s r / (10000000000 : ℝ))
      (inner2NormW0 ((physicalSourceComponentEndpoints 2 j).1 : ℝ) (physicalSourceTheta 2 j : ℝ))
      (inner2NormW1 ((physicalSourceComponentEndpoints 2 j).1 : ℝ)
        ((physicalSourceComponentEndpoints 2 j).2 : ℝ) (physicalSourceTheta 2 j : ℝ))
      hf0_nn hf1_nn n
  have hR_eq : ∀ r ∈ Finset.Icc (84931 : ℕ) 87233,
      inner2Kind0RadWt ((physicalSourceComponentEndpoints 2 j).2 : ℝ)
          ((physicalSourceGroup 2).threshold : ℝ) (physicalSourceTheta 2 j : ℝ) r *
        Real.exp (σ * (r : ℝ)) =
        (Real.exp ((physicalSourceTheta 2 j : ℝ) *
            (((physicalSourceComponentEndpoints 2 j).2 : ℝ) - ((physicalSourceGroup 2).threshold : ℝ))) /
          (cNorm : ℝ)) *
          Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) := by
    intro r _
    unfold inner2Kind0RadWt
    rw [div_mul_eq_mul_div, ← Real.exp_add, div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    rw [← hσ_rad]; ring
  have hdft := inner2_quad_dft_of_blocks (K_oct := K_oct) (K_freq := K_freq) (Nt := Nt)
    (D := 87234) (target := target) hK_oct hK1 hKH h87233_M (by omega) hNt
    σ (inner2Kind0RadWt ((physicalSourceComponentEndpoints 2 j).2 : ℝ)
        ((physicalSourceGroup 2).threshold : ℝ) (physicalSourceTheta 2 j : ℝ))
    (fun r _ => inner2Kind0RadWt_nonneg _ _ _ r)
    hden hsig_nn (div_nonneg (Real.exp_nonneg _) cNorm_pos.le) hpref hR_eq
    (fun s₁ s₂ r => ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
      p.1 * oneMarkedBlockConv 39
        (inner2NormW0 ((physicalSourceComponentEndpoints 2 j).1 : ℝ) (physicalSourceTheta 2 j : ℝ))
        (inner2NormW1 ((physicalSourceComponentEndpoints 2 j).1 : ℝ)
          ((physicalSourceComponentEndpoints 2 j).2 : ℝ) (physicalSourceTheta 2 j : ℝ))
        p.2 r)).sum)
    hPSD hfreq_ms hG hblkHi_len hblks hhi hfinal
  have hmul := mul_le_mul_of_nonneg_left hdft (pow_nonneg cNorm_pos.le 40)
  have htgt_eq : (cNorm : ℝ) ^ 40 * (((target : ℝ) * 23685317815) / (40 * (10 : ℝ) ^ 42)) =
      sourceTargetBound target := by
    unfold sourceTargetBound; exact mul_comm _ _
  rwa [htgt_eq] at hmul

end Inner2Kind0RowCertifier

end PrimeGap186
