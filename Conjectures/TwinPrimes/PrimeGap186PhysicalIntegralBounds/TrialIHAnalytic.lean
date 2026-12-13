import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCore
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHEngine

open scoped BigOperators
open MeasureTheory

namespace PrimeGap186

section HighFreqAndAbelBounds

/-- Fixed closed-form Abel high-frequency tail bound for `m ∈ Ico m_hi (H + 1)` with `M = 2 * H`,
splitting at `m_cut` where `π * (m_cut - 1) / (2 * H) ≤ 1/4 ≤ π * m_cut / (2 * H)`. -/
theorem abel_high_freq_tail_bound' {H C m_hi m_cut : ℕ} (hC : 0 < C)
    (hm_hi : 1 ≤ m_hi) (hcut1 : m_hi ≤ m_cut) (hcut2 : m_cut ≤ H)
    (hcut_pi : Real.pi * ((m_cut - 1 : ℕ) : ℝ) / ((2 * H : ℕ) : ℝ) ≤ 1 / 4)
    (hcut_lo : (1 / 4 : ℝ) ≤ Real.pi * (m_cut : ℝ) / ((2 * H : ℕ) : ℝ) ∨ m_cut = H)
    {σ A_const w0_hi : ℝ} (hσ : 0 ≤ σ)
    (hw0 : normWeight C 0 ≤ w0_hi)
    (hA : w0_hi * ((2 * H : ℕ) : ℝ) / ((95 / 96 : ℝ) * Real.pi) ≤ A_const) :
    2 * (∑ m ∈ Finset.Ico m_hi H,
        ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 34) +
      ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ H)‖ ^ 34 ≤
      2 * (A_const ^ 34 * ((1 / (m_hi : ℝ)) ^ 34 + (1 / (33 : ℝ)) * (1 / (m_hi : ℝ)) ^ 33) +
        ((H - m_cut : ℕ) : ℝ) * (w0_hi / (23 / 100 : ℝ)) ^ 34) +
      (w0_hi / (23 / 100 : ℝ)) ^ 34 := by
  have hHpos : 0 < H := by omega
  have h2Hpos : (0 : ℝ) < ((2 * H : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw0_nn : 0 ≤ w0_hi := (normWeight_nonneg C 0).trans hw0
  have hA_nn : 0 ≤ A_const := le_trans (by positivity) hA
  have hterm_small : ∀ m ∈ Finset.Ico m_hi m_cut,
      ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 34 ≤
        A_const ^ 34 * (1 / (m : ℝ)) ^ 34 := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    have hm_pos : 0 < m := by omega
    have hmr : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hm_le_pred : m ≤ m_cut - 1 := by omega
    have harg0 : 0 ≤ Real.pi * (m : ℝ) / ((2 * H : ℕ) : ℝ) := by positivity
    have harg1 : Real.pi * (m : ℝ) / ((2 * H : ℕ) : ℝ) ≤ 1 / 4 := by
      have hmle : (m : ℝ) ≤ ((m_cut - 1 : ℕ) : ℝ) := by exact_mod_cast hm_le_pred
      calc Real.pi * (m : ℝ) / ((2 * H : ℕ) : ℝ)
          ≤ Real.pi * ((m_cut - 1 : ℕ) : ℝ) / ((2 * H : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmle Real.pi_pos.le) h2Hpos.le
        _ ≤ 1 / 4 := hcut_pi
    have hsin : (95 / 96 : ℝ) * (Real.pi * (m : ℝ) / ((2 * H : ℕ) : ℝ)) ≤
        Real.sin (Real.pi * (m : ℝ) / ((2 * H : ℕ) : ℝ)) :=
      sin_ge_95_96_mul harg0 harg1
    have habel := norm_shellGenPoly_zero_abel_le (M := 2 * H) (C := C) (m := m)
      hC hm_pos (by omega) hσ
    have hbound : ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ≤
        A_const * (1 / (m : ℝ)) := by
      calc ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖
          ≤ normWeight C 0 / Real.sin (Real.pi * (m : ℝ) / ((2 * H : ℕ) : ℝ)) := habel
        _ ≤ w0_hi / ((95 / 96 : ℝ) * (Real.pi * (m : ℝ) / ((2 * H : ℕ) : ℝ))) :=
            div_le_div₀ hw0_nn hw0 (by positivity) hsin
        _ = (w0_hi * ((2 * H : ℕ) : ℝ) / ((95 / 96 : ℝ) * Real.pi)) * (1 / (m : ℝ)) := by
            field_simp [h2Hpos.ne', hmr.ne', Real.pi_ne_zero]
        _ ≤ A_const * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_right hA (by positivity)
    calc ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 34
        ≤ (A_const * (1 / (m : ℝ))) ^ 34 := pow_le_pow_left₀ (norm_nonneg _) hbound 34
      _ = A_const ^ 34 * (1 / (m : ℝ)) ^ 34 := mul_pow _ _ _
  have hterm_large : ∀ m ∈ Finset.Ico m_cut (H + 1),
      ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 34 ≤
        (w0_hi / (23 / 100 : ℝ)) ^ 34 := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    have hm_pos : 0 < m := by omega
    have harg2 : Real.pi * (m : ℝ) / ((2 * H : ℕ) : ℝ) ≤ Real.pi / 2 := by
      have hmle : (m : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : m ≤ H)
      have h2H : ((2 * H : ℕ) : ℝ) = 2 * (H : ℝ) := by push_cast; ring
      rw [h2H]
      have hH_r : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hHpos
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    have harg1 : (1 / 4 : ℝ) ≤ Real.pi * (m : ℝ) / ((2 * H : ℕ) : ℝ) := by
      rcases hcut_lo with hlo | heq
      · have hmle : (m_cut : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
        exact hlo.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmle Real.pi_pos.le) h2Hpos.le)
      · have hmH : m = H := by omega
        rw [hmH]
        have h2H : ((2 * H : ℕ) : ℝ) = 2 * (H : ℝ) := by push_cast; ring
        rw [h2H]
        have hH_r : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hHpos
        have hpi2 : Real.pi * (H : ℝ) / (2 * (H : ℝ)) = Real.pi / 2 := by
          field_simp [hH_r.ne']
        rw [hpi2]; linarith [Real.pi_gt_three]
    have hsin : (23 / 100 : ℝ) ≤ Real.sin (Real.pi * (m : ℝ) / ((2 * H : ℕ) : ℝ)) :=
      sin_ge_23_100 harg1 harg2
    have habel := norm_shellGenPoly_zero_abel_le (M := 2 * H) (C := C) (m := m)
      hC hm_pos (by omega) hσ
    have hbound : ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ≤
        w0_hi / (23 / 100 : ℝ) :=
      habel.trans (div_le_div₀ hw0_nn hw0 (by norm_num) hsin)
    exact pow_le_pow_left₀ (norm_nonneg _) hbound 34
  have hsplit : ∑ m ∈ Finset.Ico m_hi H,
      ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 34 =
      (∑ m ∈ Finset.Ico m_hi m_cut,
        ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 34) +
      (∑ m ∈ Finset.Ico m_cut H,
        ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 34) :=
    (Finset.sum_Ico_consecutive _ hcut1 hcut2).symm
  have hsum1 : ∑ m ∈ Finset.Ico m_hi m_cut,
      ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 34 ≤
      A_const ^ 34 * ((1 / (m_hi : ℝ)) ^ 34 + (1 / (33 : ℝ)) * (1 / (m_hi : ℝ)) ^ 33) := by
    calc ∑ m ∈ Finset.Ico m_hi m_cut,
          ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 34
        ≤ ∑ m ∈ Finset.Ico m_hi m_cut, A_const ^ 34 * (1 / (m : ℝ)) ^ 34 :=
          Finset.sum_le_sum hterm_small
      _ = A_const ^ 34 * ∑ m ∈ Finset.Ico m_hi m_cut, (1 / (m : ℝ)) ^ 34 := by rw [← Finset.mul_sum]
      _ ≤ A_const ^ 34 * ((1 / (m_hi : ℝ)) ^ 34 + (1 / (33 : ℝ)) * (1 / (m_hi : ℝ)) ^ 33) := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hA_nn 34)
          have h := sum_inv_pow_le (m_hi := m_hi) (m_end := m_cut) (p := 34) hm_hi (by decide)
          simpa only [Nat.reduceSub, Nat.cast_ofNat] using h
  have hsum2 : ∑ m ∈ Finset.Ico m_cut H,
      ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 34 ≤
      ((H - m_cut : ℕ) : ℝ) * (w0_hi / (23 / 100 : ℝ)) ^ 34 := by
    calc ∑ m ∈ Finset.Ico m_cut H,
          ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 34
        ≤ ∑ _m ∈ Finset.Ico m_cut H, (w0_hi / (23 / 100 : ℝ)) ^ 34 :=
          Finset.sum_le_sum (fun m hm => hterm_large m (by rw [Finset.mem_Ico] at hm ⊢; omega))
      _ = ((H - m_cut : ℕ) : ℝ) * (w0_hi / (23 / 100 : ℝ)) ^ 34 := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hH_term : ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ H)‖ ^ 34 ≤
      (w0_hi / (23 / 100 : ℝ)) ^ 34 :=
    hterm_large H (by rw [Finset.mem_Ico]; omega)
  rw [hsplit]
  linarith

/-- Elementary total-variation Abel summation bound for any real sequence `a : ℕ → ℝ` and
unit-modulus `z = rootOfUnity M ^ m` with `0 < m < M`. -/
lemma norm_genPoly_tv_le {N M m : ℕ} (hN : 0 < N) (hm0 : 0 < m) (hmM : m < M)
    (a : ℕ → ℝ) (ha_nn : ∀ j, 0 ≤ a j) :
    ‖∑ j ∈ Finset.range N, (a j : ℂ) * (rootOfUnity M ^ m) ^ j‖ ≤
      (a 0 + a (N - 1) + ∑ j ∈ Finset.range (N - 1), |a (j + 1) - a j|) /
        (2 * Real.sin (Real.pi * (m : ℝ) / (M : ℝ))) := by
  set z : ℂ := rootOfUnity M ^ m
  have hMpos : 0 < M := by omega
  have hz_norm : ‖z‖ = 1 := by simp [z, rootOfUnity_norm]
  have h1z_norm : ‖(1 : ℂ) - z‖ = 2 * Real.sin (Real.pi * (m : ℝ) / (M : ℝ)) := by
    have hθ_pos : 0 < Real.pi * (m : ℝ) / (M : ℝ) := by
      have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
      have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
      positivity
    have hθ_lt : Real.pi * (m : ℝ) / (M : ℝ) < Real.pi := by
      have hm_lt : (m : ℝ) < (M : ℝ) := by exact_mod_cast hmM
      have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
      rw [div_lt_iff₀ hM_r]
      exact mul_lt_mul_of_pos_left hm_lt Real.pi_pos
    have hsin_pos : 0 < Real.sin (Real.pi * (m : ℝ) / (M : ℝ)) := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    set θ : ℝ := Real.pi * (m : ℝ) / (M : ℝ)
    have hz_eq : z = Complex.exp ((2 * θ : ℝ) * Complex.I) := by
      dsimp [z, θ]; rw [rootOfUnity_pow]; congr 1; push_cast; ring
    rw [hz_eq]
    have hfac : (1 : ℂ) - Complex.exp ((2 * θ : ℝ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) *
          (Complex.exp ((-(θ : ℝ) : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have h1 : (θ : ℂ) * Complex.I + (-(θ : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
      have h2 : (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, Complex.exp_zero, h2]
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hdiff : Complex.exp ((-(θ : ℝ) : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I) =
        ((-2 * Real.sin θ : ℝ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      have hc : Complex.cos ((-(θ : ℝ) : ℂ)) = Complex.cos (θ : ℂ) := by
        rw [Complex.cos_neg]
      have hs : Complex.sin ((-(θ : ℝ) : ℂ)) = -Complex.sin (θ : ℂ) := by
        rw [Complex.sin_neg]
      rw [hc, hs, ← Complex.ofReal_sin]; push_cast; ring
    rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)]
    ring
  have hsin_pos : 0 < 2 * Real.sin (Real.pi * (m : ℝ) / (M : ℝ)) := by
    have hθ_pos : 0 < Real.pi * (m : ℝ) / (M : ℝ) := by
      have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
      have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
      positivity
    have hθ_lt : Real.pi * (m : ℝ) / (M : ℝ) < Real.pi := by
      have hm_lt : (m : ℝ) < (M : ℝ) := by exact_mod_cast hmM
      have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
      rw [div_lt_iff₀ hM_r]
      exact mul_lt_mul_of_pos_left hm_lt Real.pi_pos
    exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  have habel_eq : ((1 : ℂ) - z) * (∑ j ∈ Finset.range N, (a j : ℂ) * z ^ j) =
      (a 0 : ℂ) - (a (N - 1) : ℂ) * z ^ N +
        ∑ j ∈ Finset.range (N - 1), ((a (j + 1) - a j : ℝ) : ℂ) * z ^ (j + 1) := by
    obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    simp only [Nat.succ_sub_one]
    rw [sub_mul, one_mul, Finset.mul_sum]
    have h1 : ∑ j ∈ Finset.range (K + 1), (a j : ℂ) * z ^ j =
        (a 0 : ℂ) + ∑ j ∈ Finset.range K, (a (j + 1) : ℂ) * z ^ (j + 1) := by
      rw [Finset.sum_range_succ']; simp only [pow_zero, mul_one]; ring
    have h2 : ∑ j ∈ Finset.range (K + 1), z * ((a j : ℂ) * z ^ j) =
        (∑ j ∈ Finset.range K, (a j : ℂ) * z ^ (j + 1)) + (a K : ℂ) * z ^ (K + 1) := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl (fun j _ => ?_); rw [pow_succ]; ring
      · rw [pow_succ]; ring
    rw [h1, h2]
    have h3 : (∑ j ∈ Finset.range K, (a (j + 1) : ℂ) * z ^ (j + 1)) -
        (∑ j ∈ Finset.range K, (a j : ℂ) * z ^ (j + 1)) =
        ∑ j ∈ Finset.range K, ((a (j + 1) - a j : ℝ) : ℂ) * z ^ (j + 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_); push_cast; ring
    have hpowK : z ^ K.succ = z ^ (K + 1) := rfl
    rw [hpowK]
    linear_combination h3
  have hnum_le : ‖((1 : ℂ) - z) * (∑ j ∈ Finset.range N, (a j : ℂ) * z ^ j)‖ ≤
      a 0 + a (N - 1) + ∑ j ∈ Finset.range (N - 1), |a (j + 1) - a j| := by
    rw [habel_eq]
    calc ‖(a 0 : ℂ) - (a (N - 1) : ℂ) * z ^ N +
            ∑ j ∈ Finset.range (N - 1), ((a (j + 1) - a j : ℝ) : ℂ) * z ^ (j + 1)‖
        ≤ ‖(a 0 : ℂ) - (a (N - 1) : ℂ) * z ^ N‖ +
            ‖∑ j ∈ Finset.range (N - 1), ((a (j + 1) - a j : ℝ) : ℂ) * z ^ (j + 1)‖ := norm_add_le _ _
      _ ≤ (‖(a 0 : ℂ)‖ + ‖(a (N - 1) : ℂ) * z ^ N‖) +
            ∑ j ∈ Finset.range (N - 1), ‖((a (j + 1) - a j : ℝ) : ℂ) * z ^ (j + 1)‖ := by
          exact add_le_add (norm_sub_le _ _) (norm_sum_le _ _)
      _ = a 0 + a (N - 1) + ∑ j ∈ Finset.range (N - 1), |a (j + 1) - a j| := by
          simp only [norm_mul, norm_pow, hz_norm, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (ha_nn 0), abs_of_nonneg (ha_nn (N - 1))]
  rw [norm_mul, h1z_norm] at hnum_le
  rwa [le_div_iff₀' hsin_pos]

/-- TV bound for a product `v j * u j` where `v` is nonnegative antitone and `u` is nonnegative. -/
lemma tv_prod_antitone_le {N : ℕ} (hN : 0 < N) (v u : ℕ → ℝ)
    (hv_nn : ∀ j, 0 ≤ v j) (hu_nn : ∀ j, 0 ≤ u j)
    (hv_anti : ∀ j₁ j₂, j₁ ≤ j₂ → v j₂ ≤ v j₁) :
    v 0 * u 0 + v (N - 1) * u (N - 1) +
      ∑ j ∈ Finset.range (N - 1), |v (j + 1) * u (j + 1) - v j * u j| ≤
      2 * (v 0 * u 0) + 2 * ∑ j ∈ Finset.range (N - 1), v (j + 1) * max (u (j + 1) - u j) 0 := by
  have hterm : ∀ j, |v (j + 1) * u (j + 1) - v j * u j| ≤
      2 * (v (j + 1) * max (u (j + 1) - u j) 0) + (v j * u j - v (j + 1) * u (j + 1)) := by
    intro j
    have hdv : 0 ≤ v j - v (j + 1) := sub_nonneg.mpr (hv_anti j (j + 1) (Nat.le_succ j))
    by_cases hdu : u j ≤ u (j + 1)
    · have hmax : max (u (j + 1) - u j) 0 = u (j + 1) - u j := max_eq_left (sub_nonneg.mpr hdu)
      rw [hmax, abs_le]
      have h1 : 0 ≤ (v j - v (j + 1)) * u j := mul_nonneg hdv (hu_nn j)
      have h2 : 0 ≤ v (j + 1) * (u (j + 1) - u j) := mul_nonneg (hv_nn _) (sub_nonneg.mpr hdu)
      constructor <;> linarith
    · have hmax : max (u (j + 1) - u j) 0 = 0 := max_eq_right (by linarith)
      rw [hmax, mul_zero, mul_zero, zero_add]
      have hle : v (j + 1) * u (j + 1) ≤ v j * u j :=
        mul_le_mul (hv_anti j (j + 1) (Nat.le_succ j)) (le_of_not_ge hdu) (hu_nn _) (hv_nn _)
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring_nf; exact le_rfl
  have hsum := Finset.sum_le_sum (s := Finset.range (N - 1)) (fun j _ => hterm j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have htele : ∑ j ∈ Finset.range (N - 1), (v j * u j - v (j + 1) * u (j + 1)) =
      v 0 * u 0 - v (N - 1) * u (N - 1) := by
    obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    simp only [Nat.succ_sub_one]
    clear hsum hN
    induction K with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ih]; ring
  rw [htele] at hsum
  linarith

/-- Unimodality of `u_e(j) = trialCellMidpoint(j)^e * exp(-j / 4000)`:
nonincreasing for `j ≥ 4000 * e` and nondecreasing for `j + 2 ≤ 4000 * e`. -/
lemma midpoint_pow_exp_antitone_ge {e j : ℕ} (hj : 4000 * e ≤ j) :
    (trialCellMidpoint (j + 1) : ℝ) ^ e * Real.exp (-((j + 1 : ℕ) : ℝ) / 4000) ≤
      (trialCellMidpoint j : ℝ) ^ e * Real.exp (-(j : ℝ) / 4000) := by
  unfold trialCellMidpoint
  push_cast
  rw [mul_pow, mul_pow]
  have hh : (0 : ℝ) ≤ (trialMesh : ℝ) ^ e := pow_nonneg trialMesh_pos.le e
  have hexp_split : Real.exp (-((j : ℝ) + 1) / 4000) =
      Real.exp (-(j : ℝ) / 4000) * Real.exp (-(1 : ℝ) / 4000) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split]
  have hcore : ((j : ℝ) + 1 + 1 / 2) ^ e * Real.exp (-(1 : ℝ) / 4000) ≤ ((j : ℝ) + 1 / 2) ^ e := by
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 / 2 := by positivity
    rw [show Real.exp (-(1 : ℝ) / 4000) = (Real.exp ((1 : ℝ) / 4000))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
    rw [mul_inv_le_iff₀ (Real.exp_pos _)]
    have hstep : ((j : ℝ) + 1 + 1 / 2) / ((j : ℝ) + 1 / 2) ≤ Real.exp (1 / ((j : ℝ) + 1 / 2)) := by
      have h1 : ((j : ℝ) + 1 + 1 / 2) / ((j : ℝ) + 1 / 2) = 1 + 1 / ((j : ℝ) + 1 / 2) := by
        field_simp [hj_pos.ne']; ring
      rw [h1]; linarith [Real.add_one_le_exp (1 / ((j : ℝ) + 1 / 2))]
    have hpow := pow_le_pow_left₀ (by positivity) hstep e
    rw [div_pow, ← Real.exp_nat_mul] at hpow
    have hexp_le : Real.exp ((e : ℝ) * (1 / ((j : ℝ) + 1 / 2))) ≤ Real.exp ((1 : ℝ) / 4000) := by
      apply Real.exp_le_exp.mpr
      have hjr : (4000 : ℝ) * (e : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      rw [mul_one_div, div_le_div_iff₀ hj_pos (by norm_num)]
      linarith
    have hcomb := hpow.trans hexp_le
    rw [div_le_iff₀ (pow_pos hj_pos e)] at hcomb
    linarith [mul_comm (Real.exp ((1 : ℝ) / 4000)) (((j : ℝ) + 1 / 2) ^ e)]
  have hmul1 := mul_le_mul_of_nonneg_right hcore hh
  have hmul2 := mul_le_mul_of_nonneg_right hmul1 (Real.exp_pos (-(j : ℝ) / 4000)).le
  linarith

lemma midpoint_pow_exp_monotone_le {e j : ℕ} (hj : j + 2 ≤ 4000 * e) :
    (trialCellMidpoint j : ℝ) ^ e * Real.exp (-(j : ℝ) / 4000) ≤
      (trialCellMidpoint (j + 1) : ℝ) ^ e * Real.exp (-((j + 1 : ℕ) : ℝ) / 4000) := by
  unfold trialCellMidpoint
  push_cast
  rw [mul_pow, mul_pow]
  have hh : (0 : ℝ) ≤ (trialMesh : ℝ) ^ e := pow_nonneg trialMesh_pos.le e
  have hexp_split : Real.exp (-((j : ℝ) + 1) / 4000) =
      Real.exp (-(j : ℝ) / 4000) * Real.exp (-(1 : ℝ) / 4000) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split]
  have hcore : ((j : ℝ) + 1 / 2) ^ e ≤ ((j : ℝ) + 1 + 1 / 2) ^ e * Real.exp (-(1 : ℝ) / 4000) := by
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 + 1 / 2 := by positivity
    have hstep : ((j : ℝ) + 1 / 2) / ((j : ℝ) + 1 + 1 / 2) ≤
        Real.exp (-(1 / ((j : ℝ) + 1 + 1 / 2))) := by
      have h1 : ((j : ℝ) + 1 / 2) / ((j : ℝ) + 1 + 1 / 2) = 1 + (-(1 / ((j : ℝ) + 1 + 1 / 2))) := by
        field_simp [hj1_pos.ne']; ring
      rw [h1]; linarith [Real.add_one_le_exp (-(1 / ((j : ℝ) + 1 + 1 / 2)))]
    have hpow := pow_le_pow_left₀ (by positivity) hstep e
    rw [div_pow, ← Real.exp_nat_mul] at hpow
    have hexp_le : Real.exp ((e : ℝ) * -(1 / ((j : ℝ) + 1 + 1 / 2))) ≤ Real.exp (-(1 : ℝ) / 4000) := by
      apply Real.exp_le_exp.mpr
      have hjr : (j : ℝ) + 2 ≤ (4000 : ℝ) * (e : ℝ) := by exact_mod_cast hj
      rw [mul_neg, mul_one_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by norm_num) hj1_pos]
      linarith
    have hcomb := hpow.trans hexp_le
    rw [div_le_iff₀ (pow_pos hj1_pos e)] at hcomb
    linarith [mul_comm (Real.exp (-(1 : ℝ) / 4000)) (((j : ℝ) + 1 + 1 / 2) ^ e)]
  have hmul1 := mul_le_mul_of_nonneg_right hcore hh
  have hmul2 := mul_le_mul_of_nonneg_right hmul1 (Real.exp_pos (-(j : ℝ) / 4000)).le
  linarith

/-- Piecewise cut sum bound on `∑_{j < 98263} v(j+1) * max(u_e(j+1) - u_e(j), 0)` for `σ = 1/4000`. -/
def cutSumTV (v u : ℕ → ℝ) : List ℕ → ℝ
  | a :: b :: rest => v a * (u b - u a) + cutSumTV v u (b :: rest)
  | _ => 0

lemma sum_Ico_max_le_cutSumTV (v u : ℕ → ℝ)
    (hv_nn : ∀ j, 0 ≤ v j) (hv_anti : ∀ j₁ j₂, j₁ ≤ j₂ → v j₂ ≤ v j₁) :
    ∀ (cuts : List ℕ) (a b : ℕ),
      cuts.head? = some a → cuts.getLast? = some b →
      cuts.Pairwise (· ≤ ·) →
      (∀ j, a ≤ j → j < b → u j ≤ u (j + 1)) →
      ∑ j ∈ Finset.Ico a b, v (j + 1) * max (u (j + 1) - u j) 0 ≤ cutSumTV v u cuts
  | [], _, _, hhead, _, _, _ => by simp at hhead
  | [x], a, b, hhead, hlast, _, _ => by
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hhead; subst hlast
      simp [cutSumTV]
  | x :: y :: rest, a, b, hhead, hlast, hpair, hmono => by
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      rw [List.pairwise_cons] at hpair
      have hxy : x ≤ y := hpair.1 y (by simp)
      have hyb : y ≤ b := by
        cases rest with
        | nil =>
            simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
            omega
        | cons z zs =>
            have hmem : b ∈ y :: z :: zs := List.mem_of_getLast? (by simpa using hlast)
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact le_rfl
            · exact (List.pairwise_cons.mp hpair.2).1 b hmem'
      have hsplit := (Finset.sum_Ico_consecutive
        (fun j => v (j + 1) * max (u (j + 1) - u j) 0) hxy hyb).symm
      rw [hsplit, cutSumTV]
      refine add_le_add ?_ ?_
      · calc ∑ j ∈ Finset.Ico x y, v (j + 1) * max (u (j + 1) - u j) 0
            ≤ ∑ j ∈ Finset.Ico x y, v x * (u (j + 1) - u j) := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              rw [Finset.mem_Ico] at hj
              have hdu : 0 ≤ u (j + 1) - u j := sub_nonneg.mpr (hmono j hj.1 (by omega))
              rw [max_eq_left hdu]
              exact mul_le_mul_of_nonneg_right (hv_anti x (j + 1) (by omega)) hdu
          _ = v x * ∑ j ∈ Finset.Ico x y, (u (j + 1) - u j) := by rw [← Finset.mul_sum]
          _ = v x * (u y - u x) := by
              congr 1
              have htele : ∀ k : ℕ, ∑ j ∈ Finset.Ico x (x + k), (u (j + 1) - u j) = u (x + k) - u x := by
                intro k
                induction k with
                | zero => simp
                | succ m ih =>
                    have hle : x ≤ x + m := Nat.le_add_right x m
                    rw [show x + (m + 1) = (x + m) + 1 by omega, Finset.sum_Ico_succ_top hle, ih]
                    ring
              have hky : y = x + (y - x) := by omega
              rw [hky, htele (y - x)]
      · exact sum_Ico_max_le_cutSumTV v u hv_nn hv_anti (y :: rest) y b
          rfl (by simpa using hlast) hpair.2 (fun j hj1 hj2 => hmono j (by omega) hj2)

/-- Complete elementary TV-Abel bound for `shellGenPoly C e (exp(-1/4000) * ζ^m)` with `e ≥ 1`. -/
theorem norm_shellGenPoly_tv_abel_le {M C e m : ℕ} (hC : 0 < C) (he : 1 ≤ e) (he12 : e ≤ 12)
    (hm0 : 0 < m) (hmM : m < M) (cuts : List ℕ)
    (hhead : cuts.head? = some 0) (hlast : cuts.getLast? = some (4000 * e - 1))
    (hpair : cuts.Pairwise (· ≤ ·)) :
    let v := normWeight C
    let u := fun j : ℕ => (trialCellMidpoint j : ℝ) ^ e * Real.exp (-(j : ℝ) / 4000)
    ‖shellGenPoly C e (Complex.exp (-((1 / 4000 : ℝ) : ℂ)) * rootOfUnity M ^ m)‖ ≤
      (2 * (v 0 * u 0) + 2 * (cutSumTV v u cuts + v (4000 * e) * u (4000 * e))) /
        (2 * Real.sin (Real.pi * (m : ℝ) / (M : ℝ))) := by
  intro v u
  have hgen : shellGenPoly C e (Complex.exp (-((1 / 4000 : ℝ) : ℂ)) * rootOfUnity M ^ m) =
      ∑ j ∈ Finset.range 98264, ((v j * u j : ℝ) : ℂ) * (rootOfUnity M ^ m) ^ j := by
    unfold shellGenPoly genPoly
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_pow, ← Complex.exp_nat_mul]
    have hre : ((Real.exp (-(j : ℝ) / 4000) : ℝ) : ℂ) =
        Complex.exp ((j : ℂ) * -((1 / 4000 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    dsimp [v, u]; push_cast; rw [show (j : ℂ) * -(1 / 4000 : ℂ) = -(j : ℂ) / 4000 by ring]; ring
  rw [hgen]
  have hv_nn : ∀ j, 0 ≤ v j := fun j => normWeight_nonneg C j
  have hu_nn : ∀ j, 0 ≤ u j := fun j => by
    dsimp [u]
    have hmid : (0 : ℚ) ≤ trialCellMidpoint j := by unfold trialCellMidpoint trialMesh; positivity
    exact mul_nonneg (pow_nonneg (by exact_mod_cast hmid) e) (Real.exp_pos _).le
  have hv_anti : ∀ j₁ j₂, j₁ ≤ j₂ → v j₂ ≤ v j₁ := fun j₁ j₂ h => normWeight_antitone hC h
  have htv1 := norm_genPoly_tv_le (N := 98264) (M := M) (m := m) (by decide) hm0 hmM
    (fun j => v j * u j) (fun j => mul_nonneg (hv_nn j) (hu_nn j))
  have htv2 := tv_prod_antitone_le (N := 98264) (by decide) v u hv_nn hu_nn hv_anti
  have hsin_pos : 0 < 2 * Real.sin (Real.pi * (m : ℝ) / (M : ℝ)) := by
    have hMpos : 0 < M := by omega
    have hθ_pos : 0 < Real.pi * (m : ℝ) / (M : ℝ) := by
      have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
      have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
      positivity
    have hθ_lt : Real.pi * (m : ℝ) / (M : ℝ) < Real.pi := by
      have hm_lt : (m : ℝ) < (M : ℝ) := by exact_mod_cast hmM
      have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
      rw [div_lt_iff₀ hM_r]; exact mul_lt_mul_of_pos_left hm_lt Real.pi_pos
    exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  have hsum_le : ∑ j ∈ Finset.range (98264 - 1), v (j + 1) * max (u (j + 1) - u j) 0 ≤
      cutSumTV v u cuts + v (4000 * e) * u (4000 * e) := by
    have hr1 : ∑ j ∈ Finset.range (98264 - 1), v (j + 1) * max (u (j + 1) - u j) 0 =
        ∑ j ∈ Finset.Ico 0 98263, v (j + 1) * max (u (j + 1) - u j) 0 := by
      rw [Nat.Ico_zero_eq_range]
    rw [hr1]
    have hsp1 := (Finset.sum_Ico_consecutive
      (fun j => v (j + 1) * max (u (j + 1) - u j) 0) (by omega : 0 ≤ 4000 * e - 1) (by omega : 4000 * e - 1 ≤ 98263)).symm
    have hsp2 := (Finset.sum_Ico_consecutive
      (fun j => v (j + 1) * max (u (j + 1) - u j) 0) (by omega : 4000 * e - 1 ≤ 4000 * e) (by omega : 4000 * e ≤ 98263)).symm
    rw [hsp1, hsp2]
    have hpart1 : ∑ j ∈ Finset.Ico 0 (4000 * e - 1), v (j + 1) * max (u (j + 1) - u j) 0 ≤
        cutSumTV v u cuts :=
      sum_Ico_max_le_cutSumTV v u hv_nn hv_anti cuts 0 (4000 * e - 1) hhead hlast hpair
        (fun j _ hj2 => midpoint_pow_exp_monotone_le (by omega))
    have hpart2 : ∑ j ∈ Finset.Ico (4000 * e - 1) (4000 * e), v (j + 1) * max (u (j + 1) - u j) 0 ≤
        v (4000 * e) * u (4000 * e) := by
      have hsing : Finset.Ico (4000 * e - 1) (4000 * e) = {4000 * e - 1} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [hsing, Finset.sum_singleton, show 4000 * e - 1 + 1 = 4000 * e by omega]
      refine mul_le_mul_of_nonneg_left ?_ (hv_nn _)
      exact max_le (sub_le_self _ (hu_nn _)) (hu_nn _)
    have hpart3 : ∑ j ∈ Finset.Ico (4000 * e) 98263, v (j + 1) * max (u (j + 1) - u j) 0 = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      rw [Finset.mem_Ico] at hj
      have hdec := midpoint_pow_exp_antitone_ge (e := e) (j := j) hj.1
      rw [max_eq_right (sub_nonpos.mpr hdec), mul_zero]
    linarith
  refine htv1.trans (div_le_div_of_nonneg_right ?_ hsin_pos.le)
  linarith

end HighFreqAndAbelBounds

section DickmanTwoThreePoly

/-- Exact degree-9 telescoping polynomial for `(1 - log(1 + s)) / (2 + s)`. -/
noncomputable def dickmanQPoly (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) + (-3 / 4 : ℝ) * s + (5 / 8 : ℝ) * s ^ 2 + (-23 / 48 : ℝ) * s ^ 3 +
  (35 / 96 : ℝ) * s ^ 4 + (-271 / 960 : ℝ) * s ^ 5 + (431 / 1920 : ℝ) * s ^ 6 +
  (-4937 / 26880 : ℝ) * s ^ 7 + (8297 / 53760 : ℝ) * s ^ 8 + (-42811 / 322560 : ℝ) * s ^ 9

/-- Antiderivative `∫_0^x dickmanQPoly s ds` subtracted from `1 - log 2`. -/
noncomputable def dickmanRhoPoly (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * x + (-3 / 8 : ℝ) * x ^ 2 + (5 / 24 : ℝ) * x ^ 3 + (-23 / 192 : ℝ) * x ^ 4 +
  (7 / 96 : ℝ) * x ^ 5 + (-271 / 5760 : ℝ) * x ^ 6 + (431 / 13440 : ℝ) * x ^ 7 +
  (-4937 / 215040 : ℝ) * x ^ 8 + (8297 / 483840 : ℝ) * x ^ 9 + (-42811 / 3225600 : ℝ) * x ^ 10

lemma dickmanQPoly_mul_identity (s : ℝ) :
    (2 + s) * dickmanQPoly s =
      1 - (∑ k ∈ Finset.range 9, (-1 : ℝ) ^ k * s ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) +
        (-42811 / 322560 : ℝ) * s ^ 10 := by
  unfold dickmanQPoly
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  ring

lemma hasDerivAt_dickmanRhoPoly (x : ℝ) :
    HasDerivAt dickmanRhoPoly (dickmanQPoly x) x := by
  unfold dickmanRhoPoly dickmanQPoly
  have h := (((((((((hasDerivAt_pow 1 x).const_mul (1 / 2 : ℝ)).add
    ((hasDerivAt_pow 2 x).const_mul (-3 / 8 : ℝ))).add
    ((hasDerivAt_pow 3 x).const_mul (5 / 24 : ℝ))).add
    ((hasDerivAt_pow 4 x).const_mul (-23 / 192 : ℝ))).add
    ((hasDerivAt_pow 5 x).const_mul (7 / 96 : ℝ))).add
    ((hasDerivAt_pow 6 x).const_mul (-271 / 5760 : ℝ))).add
    ((hasDerivAt_pow 7 x).const_mul (431 / 13440 : ℝ))).add
    ((hasDerivAt_pow 8 x).const_mul (-4937 / 215040 : ℝ))).add
    (((hasDerivAt_pow 9 x).const_mul (8297 / 483840 : ℝ)).add
    ((hasDerivAt_pow 10 x).const_mul (-42811 / 3225600 : ℝ)))
  convert h using 1
  · funext y; simp only [Pi.add_apply]; ring
  · ring

/-- High-precision polynomial bound for `dickmanRho (2 + x)` on `x ∈ [0, 11/100]`. -/
theorem dickmanRho_poly_on_two_three {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 11 / 100) :
    |dickmanRho (2 + x) - (1 - Real.log 2 - dickmanRhoPoly x)| ≤ (4 : ℝ) / (10 : ℝ) ^ 12 := by
  have hu2 : (2 : ℝ) ≤ 2 + x := by linarith
  have hu3 : 2 + x ≤ 3 := by linarith
  rw [dickmanRho_eq_on_two_three hu2 hu3]
  have hshift : ∫ t in (2 : ℝ)..(2 + x), (1 - Real.log (t - 1)) / t =
      ∫ s in (0 : ℝ)..x, (1 - Real.log (1 + s)) / (2 + s) := by
    have h := intervalIntegral.integral_comp_add_left (fun t : ℝ => (1 - Real.log (t - 1)) / t) 2
      (a := (0 : ℝ)) (b := x)
    simp only [add_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    have heq : 2 + s - 1 = 1 + s := by ring
    rw [heq]
  have hpoly_int : ∫ s in (0 : ℝ)..x, dickmanQPoly s = dickmanRhoPoly x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hasDerivAt_dickmanRhoPoly s)
      ((by unfold dickmanQPoly; fun_prop : Continuous dickmanQPoly).intervalIntegrable 0 x)]
    have h0 : dickmanRhoPoly 0 = 0 := by unfold dickmanRhoPoly; norm_num
    rw [h0, sub_zero]
  have hf_int : IntervalIntegrable (fun s : ℝ => (1 - Real.log (1 + s)) / (2 + s)) volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx0]
    refine ContinuousOn.div ?_ (continuousOn_const.add continuousOn_id)
      (fun s hs => by change (2 : ℝ) + s ≠ 0; linarith [hs.1])
    refine continuousOn_const.sub ?_
    exact ContinuousOn.log (continuousOn_const.add continuousOn_id)
      (fun s hs => by change (1 : ℝ) + s ≠ 0; linarith [hs.1])
  have hq_int : IntervalIntegrable dickmanQPoly volume 0 x :=
    (by unfold dickmanQPoly; fun_prop : Continuous dickmanQPoly).intervalIntegrable 0 x
  have hdiff : (1 - Real.log 2 - ∫ t in (2 : ℝ)..(2 + x), (1 - Real.log (t - 1)) / t) -
      (1 - Real.log 2 - dickmanRhoPoly x) =
      ∫ s in (0 : ℝ)..x, (dickmanQPoly s - (1 - Real.log (1 + s)) / (2 + s)) := by
    rw [hshift, ← hpoly_int, intervalIntegral.integral_sub hq_int hf_int]; ring
  rw [hdiff]
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) x,
      |dickmanQPoly s - (1 - Real.log (1 + s)) / (2 + s)| ≤
        ((1 / 10 : ℝ) * (1 / (1 - (11 / 100 : ℝ))) + (42811 / 322560 : ℝ)) * s ^ 10 / 2 := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s ≤ 11 / 100 := hs.2.trans hx1
    have h2s : (0 : ℝ) < 2 + s := by linarith
    have hident := dickmanQPoly_mul_identity s
    have hlog := log_one_add_sub_taylor_abs_le (x := s) (by rw [abs_of_nonneg hs0]; linarith) 8
    have hnum_eq : dickmanQPoly s - (1 - Real.log (1 + s)) / (2 + s) =
        ((Real.log (1 + s) - ∑ k ∈ Finset.range 9, (-1 : ℝ) ^ k * s ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) +
          (-42811 / 322560 : ℝ) * s ^ 10) / (2 + s) := by
      field_simp [h2s.ne']
      linarith
    rw [hnum_eq, abs_div, abs_of_pos h2s]
    have habs_s : |s| = s := abs_of_nonneg hs0
    rw [habs_s] at hlog
    have hlog_le : |Real.log (1 + s) - ∑ k ∈ Finset.range 9,
        (-1 : ℝ) ^ k * s ^ (k + 1) / ((k + 1 : ℕ) : ℝ)| ≤
        (1 / 10 : ℝ) * (1 / (1 - (11 / 100 : ℝ))) * s ^ 10 := by
      refine hlog.trans ?_
      have h10 : ((8 + 2 : ℕ) : ℝ) = 10 := by norm_num
      rw [h10]
      have hdiv_le : s ^ 10 / (10 * (1 - s)) ≤ s ^ 10 / (10 * (1 - (11 / 100 : ℝ))) :=
        div_le_div_of_nonneg_left (pow_nonneg hs0 10) (by norm_num) (by linarith)
      refine hdiv_le.trans (le_of_eq ?_)
      ring
    have hnum_le : |(Real.log (1 + s) - ∑ k ∈ Finset.range 9,
        (-1 : ℝ) ^ k * s ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) + (-42811 / 322560 : ℝ) * s ^ 10| ≤
        ((1 / 10 : ℝ) * (1 / (1 - (11 / 100 : ℝ))) + (42811 / 322560 : ℝ)) * s ^ 10 := by
      refine (abs_add_le _ _).trans ?_
      have h2 : |(-42811 / 322560 : ℝ) * s ^ 10| = (42811 / 322560 : ℝ) * s ^ 10 := by
        rw [abs_mul, abs_of_neg (by norm_num), abs_of_nonneg (pow_nonneg hs0 10)]; ring
      rw [h2]; linarith
    exact (div_le_div_of_nonneg_right hnum_le h2s.le).trans
      (div_le_div_of_nonneg_left (by positivity) two_pos (by linarith))
  set C0 : ℝ := ((1 / 10 : ℝ) * (1 / (1 - (11 / 100 : ℝ))) + (42811 / 322560 : ℝ)) / 2
  have hC0_int : IntervalIntegrable (fun s : ℝ => C0 * s ^ 10) volume 0 x :=
    (by fun_prop : Continuous _).intervalIntegrable 0 x
  have hC0_neg_int : IntervalIntegrable (fun s : ℝ => -(C0 * s ^ 10)) volume 0 x :=
    (by fun_prop : Continuous _).intervalIntegrable 0 x
  have hlo := intervalIntegral.integral_mono_on hx0 hC0_neg_int (hq_int.sub hf_int)
    (fun s hs => by
      have h := (abs_le.mp (hpt s hs)).1
      dsimp [C0]; linarith)
  have hhi := intervalIntegral.integral_mono_on hx0 (hq_int.sub hf_int) hC0_int
    (fun s hs => by
      have h := (abs_le.mp (hpt s hs)).2
      dsimp [C0]; linarith)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, integral_pow,
    zero_pow (by decide), sub_zero] at hlo
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by decide), sub_zero] at hhi
  have hnum_bd : C0 * (x ^ 11 / 11) ≤ (4 : ℝ) / (10 : ℝ) ^ 12 := by
    have hp := pow_le_pow_left₀ hx0 hx1 11
    have hC0_nn : 0 ≤ C0 := by dsimp [C0]; norm_num
    calc C0 * (x ^ 11 / 11) ≤ C0 * ((11 / 100 : ℝ) ^ 11 / 11) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp (by norm_num)) hC0_nn
      _ ≤ (4 : ℝ) / (10 : ℝ) ^ 12 := by dsimp [C0]; norm_num
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Lipschitz bound on `dickmanQPoly` over `[0, 11/100]`: `|dickmanQPoly x - dickmanQPoly y| ≤ |x - y|`. -/
private lemma dickmanQPoly_lipschitz {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 11 / 100)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 11 / 100) :
    |dickmanQPoly x - dickmanQPoly y| ≤ |x - y| := by
  have hpow : ∀ (k : ℕ), |x ^ (k + 1) - y ^ (k + 1)| ≤ ((k + 1 : ℕ) : ℝ) * (11 / 100 : ℝ) ^ k * |x - y| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hid : x ^ (k + 2) - y ^ (k + 2) = x * (x ^ (k + 1) - y ^ (k + 1)) + y ^ (k + 1) * (x - y) := by ring
        rw [hid]
        calc |x * (x ^ (k + 1) - y ^ (k + 1)) + y ^ (k + 1) * (x - y)|
            ≤ |x * (x ^ (k + 1) - y ^ (k + 1))| + |y ^ (k + 1) * (x - y)| := abs_add_le _ _
          _ = x * |x ^ (k + 1) - y ^ (k + 1)| + y ^ (k + 1) * |x - y| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hx0, abs_of_nonneg (pow_nonneg hy0 _)]
          _ ≤ (11 / 100 : ℝ) * (((k + 1 : ℕ) : ℝ) * (11 / 100 : ℝ) ^ k * |x - y|) +
              (11 / 100 : ℝ) ^ (k + 1) * |x - y| := by
              refine add_le_add ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy0 hy1 _) (abs_nonneg _))
              calc x * |x ^ (k + 1) - y ^ (k + 1)|
                  ≤ (11 / 100 : ℝ) * |x ^ (k + 1) - y ^ (k + 1)| :=
                    mul_le_mul_of_nonneg_right hx1 (abs_nonneg _)
                _ ≤ (11 / 100 : ℝ) * (((k + 1 : ℕ) : ℝ) * (11 / 100 : ℝ) ^ k * |x - y|) :=
                    mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = ((k + 2 : ℕ) : ℝ) * (11 / 100 : ℝ) ^ (k + 1) * |x - y| := by
              push_cast; rw [pow_succ]; ring
  unfold dickmanQPoly
  have hdiff : ((1 / 2 : ℝ) + (-3 / 4 : ℝ) * x + (5 / 8 : ℝ) * x ^ 2 + (-23 / 48 : ℝ) * x ^ 3 +
      (35 / 96 : ℝ) * x ^ 4 + (-271 / 960 : ℝ) * x ^ 5 + (431 / 1920 : ℝ) * x ^ 6 +
      (-4937 / 26880 : ℝ) * x ^ 7 + (8297 / 53760 : ℝ) * x ^ 8 + (-42811 / 322560 : ℝ) * x ^ 9) -
      ((1 / 2 : ℝ) + (-3 / 4 : ℝ) * y + (5 / 8 : ℝ) * y ^ 2 + (-23 / 48 : ℝ) * y ^ 3 +
      (35 / 96 : ℝ) * y ^ 4 + (-271 / 960 : ℝ) * y ^ 5 + (431 / 1920 : ℝ) * y ^ 6 +
      (-4937 / 26880 : ℝ) * y ^ 7 + (8297 / 53760 : ℝ) * y ^ 8 + (-42811 / 322560 : ℝ) * y ^ 9) =
      (-3 / 4 : ℝ) * (x - y) + (5 / 8 : ℝ) * (x ^ 2 - y ^ 2) + (-23 / 48 : ℝ) * (x ^ 3 - y ^ 3) +
      (35 / 96 : ℝ) * (x ^ 4 - y ^ 4) + (-271 / 960 : ℝ) * (x ^ 5 - y ^ 5) +
      (431 / 1920 : ℝ) * (x ^ 6 - y ^ 6) + (-4937 / 26880 : ℝ) * (x ^ 7 - y ^ 7) +
      (8297 / 53760 : ℝ) * (x ^ 8 - y ^ 8) + (-42811 / 322560 : ℝ) * (x ^ 9 - y ^ 9) := by ring
  rw [hdiff]
  have h2 := hpow 1; have h3 := hpow 2; have h4 := hpow 3
  have h5 := hpow 4; have h6 := hpow 5; have h7 := hpow 6; have h8 := hpow 7; have h9 := hpow 8
  have htri : |(-3 / 4 : ℝ) * (x - y) + (5 / 8 : ℝ) * (x ^ 2 - y ^ 2) + (-23 / 48 : ℝ) * (x ^ 3 - y ^ 3) +
      (35 / 96 : ℝ) * (x ^ 4 - y ^ 4) + (-271 / 960 : ℝ) * (x ^ 5 - y ^ 5) +
      (431 / 1920 : ℝ) * (x ^ 6 - y ^ 6) + (-4937 / 26880 : ℝ) * (x ^ 7 - y ^ 7) +
      (8297 / 53760 : ℝ) * (x ^ 8 - y ^ 8) + (-42811 / 322560 : ℝ) * (x ^ 9 - y ^ 9)| ≤
      (3 / 4 : ℝ) * |x - y| + (5 / 8 : ℝ) * |x ^ 2 - y ^ 2| + (23 / 48 : ℝ) * |x ^ 3 - y ^ 3| +
      (35 / 96 : ℝ) * |x ^ 4 - y ^ 4| + (271 / 960 : ℝ) * |x ^ 5 - y ^ 5| +
      (431 / 1920 : ℝ) * |x ^ 6 - y ^ 6| + (4937 / 26880 : ℝ) * |x ^ 7 - y ^ 7| +
      (8297 / 53760 : ℝ) * |x ^ 8 - y ^ 8| + (42811 / 322560 : ℝ) * |x ^ 9 - y ^ 9| := by
    have ha : ∀ a b : ℝ, |a + b| ≤ |a| + |b| := abs_add_le
    have hm : ∀ (c z : ℝ), |c * z| = |c| * |z| := abs_mul
    calc _ ≤ |(-3 / 4 : ℝ) * (x - y) + (5 / 8 : ℝ) * (x ^ 2 - y ^ 2) + (-23 / 48 : ℝ) * (x ^ 3 - y ^ 3) +
              (35 / 96 : ℝ) * (x ^ 4 - y ^ 4) + (-271 / 960 : ℝ) * (x ^ 5 - y ^ 5) +
              (431 / 1920 : ℝ) * (x ^ 6 - y ^ 6) + (-4937 / 26880 : ℝ) * (x ^ 7 - y ^ 7) +
              (8297 / 53760 : ℝ) * (x ^ 8 - y ^ 8)| + |(-42811 / 322560 : ℝ) * (x ^ 9 - y ^ 9)| := ha _ _
      _ ≤ _ := by
          have t1 := ha ((-3 / 4 : ℝ) * (x - y) + (5 / 8 : ℝ) * (x ^ 2 - y ^ 2) + (-23 / 48 : ℝ) * (x ^ 3 - y ^ 3) +
            (35 / 96 : ℝ) * (x ^ 4 - y ^ 4) + (-271 / 960 : ℝ) * (x ^ 5 - y ^ 5) +
            (431 / 1920 : ℝ) * (x ^ 6 - y ^ 6) + (-4937 / 26880 : ℝ) * (x ^ 7 - y ^ 7)) ((8297 / 53760 : ℝ) * (x ^ 8 - y ^ 8))
          have t2 := ha ((-3 / 4 : ℝ) * (x - y) + (5 / 8 : ℝ) * (x ^ 2 - y ^ 2) + (-23 / 48 : ℝ) * (x ^ 3 - y ^ 3) +
            (35 / 96 : ℝ) * (x ^ 4 - y ^ 4) + (-271 / 960 : ℝ) * (x ^ 5 - y ^ 5) +
            (431 / 1920 : ℝ) * (x ^ 6 - y ^ 6)) ((-4937 / 26880 : ℝ) * (x ^ 7 - y ^ 7))
          have t3 := ha ((-3 / 4 : ℝ) * (x - y) + (5 / 8 : ℝ) * (x ^ 2 - y ^ 2) + (-23 / 48 : ℝ) * (x ^ 3 - y ^ 3) +
            (35 / 96 : ℝ) * (x ^ 4 - y ^ 4) + (-271 / 960 : ℝ) * (x ^ 5 - y ^ 5)) ((431 / 1920 : ℝ) * (x ^ 6 - y ^ 6))
          have t4 := ha ((-3 / 4 : ℝ) * (x - y) + (5 / 8 : ℝ) * (x ^ 2 - y ^ 2) + (-23 / 48 : ℝ) * (x ^ 3 - y ^ 3) +
            (35 / 96 : ℝ) * (x ^ 4 - y ^ 4)) ((-271 / 960 : ℝ) * (x ^ 5 - y ^ 5))
          have t5 := ha ((-3 / 4 : ℝ) * (x - y) + (5 / 8 : ℝ) * (x ^ 2 - y ^ 2) + (-23 / 48 : ℝ) * (x ^ 3 - y ^ 3))
            ((35 / 96 : ℝ) * (x ^ 4 - y ^ 4))
          have t6 := ha ((-3 / 4 : ℝ) * (x - y) + (5 / 8 : ℝ) * (x ^ 2 - y ^ 2)) ((-23 / 48 : ℝ) * (x ^ 3 - y ^ 3))
          have t7 := ha ((-3 / 4 : ℝ) * (x - y)) ((5 / 8 : ℝ) * (x ^ 2 - y ^ 2))
          simp only [hm] at t1 t2 t3 t4 t5 t6 t7 ⊢
          norm_num at t1 t2 t3 t4 t5 t6 t7 ⊢
          linarith
  have hsum_c : (3 / 4 : ℝ) * |x - y| +
      (5 / 8 : ℝ) * (((2 : ℕ) : ℝ) * (11 / 100 : ℝ) ^ 1 * |x - y|) +
      (23 / 48 : ℝ) * (((3 : ℕ) : ℝ) * (11 / 100 : ℝ) ^ 2 * |x - y|) +
      (35 / 96 : ℝ) * (((4 : ℕ) : ℝ) * (11 / 100 : ℝ) ^ 3 * |x - y|) +
      (271 / 960 : ℝ) * (((5 : ℕ) : ℝ) * (11 / 100 : ℝ) ^ 4 * |x - y|) +
      (431 / 1920 : ℝ) * (((6 : ℕ) : ℝ) * (11 / 100 : ℝ) ^ 5 * |x - y|) +
      (4937 / 26880 : ℝ) * (((7 : ℕ) : ℝ) * (11 / 100 : ℝ) ^ 6 * |x - y|) +
      (8297 / 53760 : ℝ) * (((8 : ℕ) : ℝ) * (11 / 100 : ℝ) ^ 7 * |x - y|) +
      (42811 / 322560 : ℝ) * (((9 : ℕ) : ℝ) * (11 / 100 : ℝ) ^ 8 * |x - y|) ≤ |x - y| := by
    have hnn : 0 ≤ |x - y| := abs_nonneg _
    nlinarith
  linarith

/-- High-precision midpoint quadrature bound for `rhoBar C j` on `[2, 2.11]`:
error `≤ 4 / 10^12 + 1 / (24 * C^2) ≈ 2.3e-11`. -/
theorem rhoBar_two_three_midpoint_bound {C j : ℕ} (hC : 0 < C)
    (hlo : 2 * C ≤ j) (hhi : 100 * (j + 1) ≤ 211 * C) :
    |rhoBar C j - (1 - Real.log 2 - dickmanRhoPoly (((j : ℝ) + 1 / 2) / (C : ℝ) - 2))| ≤
      (4 : ℝ) / (10 : ℝ) ^ 12 + 1 / (24 * (C : ℝ) ^ 2) := by
  have hCr : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  have ha2 : (2 : ℝ) ≤ (j : ℝ) / (C : ℝ) := by
    rw [le_div_iff₀ hCr]; exact_mod_cast hlo
  have hb211 : ((j + 1 : ℕ) : ℝ) / (C : ℝ) ≤ 211 / 100 := by
    rw [div_le_iff₀ hCr]
    have h : (100 : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ 211 * (C : ℝ) := by exact_mod_cast hhi
    linarith
  set xmid : ℝ := ((j : ℝ) + 1 / 2) / (C : ℝ) - 2
  set hhalf : ℝ := 1 / (2 * (C : ℝ))
  have hhalf_pos : 0 < hhalf := by dsimp [hhalf]; positivity
  have hrho_eq : rhoBar C j = (C : ℝ) * ∫ δ in (-hhalf)..hhalf, dickmanRho (2 + (xmid + δ)) := by
    unfold rhoBar
    have h2 : trialCellWeight ((C : ℝ) * (trialMesh : ℝ)) j =
        (trialMesh : ℝ) * (C : ℝ) *
          ∫ t in ((j : ℝ) / (C : ℝ))..(((j + 1 : ℕ) : ℝ) / (C : ℝ)), dickmanRho t := by
      rw [trialCellWeight_eq_scale (mul_pos hCr trialMesh_pos)]
      have hl : (j : ℝ) * (trialMesh : ℝ) / ((C : ℝ) * (trialMesh : ℝ)) = (j : ℝ) / (C : ℝ) := by
        field_simp [trialMesh_pos.ne']
      have hr : ((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ) / ((C : ℝ) * (trialMesh : ℝ)) =
          ((j + 1 : ℕ) : ℝ) / (C : ℝ) := by
        field_simp [trialMesh_pos.ne']
      rw [hl, hr]; ring
    rw [h2]
    have hcanc : (trialMesh : ℝ) * (C : ℝ) *
        (∫ t in ((j : ℝ) / (C : ℝ))..(((j + 1 : ℕ) : ℝ) / (C : ℝ)), dickmanRho t) / (trialMesh : ℝ) =
        (C : ℝ) * ∫ t in ((j : ℝ) / (C : ℝ))..(((j + 1 : ℕ) : ℝ) / (C : ℝ)), dickmanRho t := by
      field_simp [trialMesh_pos.ne']
    rw [hcanc]
    congr 1
    have hcv := intervalIntegral.integral_comp_add_left dickmanRho (2 + xmid) (a := -hhalf) (b := hhalf)
    have hlo_eq : 2 + xmid + -hhalf = (j : ℝ) / (C : ℝ) := by
      dsimp [xmid, hhalf]; field_simp [hCr.ne']; ring
    have hhi_eq : 2 + xmid + hhalf = ((j + 1 : ℕ) : ℝ) / (C : ℝ) := by
      dsimp [xmid, hhalf]; push_cast; field_simp [hCr.ne']; ring
    rw [hlo_eq, hhi_eq] at hcv
    rw [← hcv]
    refine intervalIntegral.integral_congr (fun δ _ => ?_)
    congr 1; ring
  have hmid_mem : 0 ≤ xmid ∧ xmid ≤ 11 / 100 := by
    dsimp [xmid]
    have h1 : (j : ℝ) / (C : ℝ) ≤ ((j : ℝ) + 1 / 2) / (C : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hCr.le
    have h2 : ((j : ℝ) + 1 / 2) / (C : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (C : ℝ) := by
      apply div_le_div_of_nonneg_right _ hCr.le; push_cast; linarith
    exact ⟨by linarith, by linarith⟩
  have hdelta_mem : ∀ δ ∈ Set.Icc (-hhalf) hhalf, 0 ≤ xmid + δ ∧ xmid + δ ≤ 11 / 100 := by
    intro δ hδ
    have hlo_eq : xmid - hhalf = (j : ℝ) / (C : ℝ) - 2 := by
      dsimp [xmid, hhalf]; field_simp [hCr.ne']; ring
    have hhi_eq : xmid + hhalf = ((j + 1 : ℕ) : ℝ) / (C : ℝ) - 2 := by
      dsimp [xmid, hhalf]; push_cast; field_simp [hCr.ne']; ring
    exact ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  have hpoly_quad : ∀ δ ∈ Set.Icc (-hhalf) hhalf,
      |dickmanRhoPoly (xmid + δ) - (dickmanRhoPoly xmid + dickmanQPoly xmid * δ)| ≤ δ ^ 2 / 2 := by
    intro δ hδ
    have hmem := hdelta_mem δ hδ
    have hftc : dickmanRhoPoly (xmid + δ) - dickmanRhoPoly xmid =
        ∫ u in (0 : ℝ)..δ, dickmanQPoly (xmid + u) := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := xmid) (b := xmid + δ) (fun s _ => hasDerivAt_dickmanRhoPoly s)
        ((by unfold dickmanQPoly; fun_prop : Continuous dickmanQPoly).intervalIntegrable _ _)
      have h2 := intervalIntegral.integral_comp_add_left dickmanQPoly xmid (a := (0 : ℝ)) (b := δ)
      simp only [add_zero] at h2
      rw [← h1, ← h2]
    have hlin : dickmanQPoly xmid * δ = ∫ _u in (0 : ℝ)..δ, dickmanQPoly xmid := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    rw [show dickmanRhoPoly (xmid + δ) - (dickmanRhoPoly xmid + dickmanQPoly xmid * δ) =
        (dickmanRhoPoly (xmid + δ) - dickmanRhoPoly xmid) - dickmanQPoly xmid * δ by ring,
      hftc, hlin, ← intervalIntegral.integral_sub
        ((by unfold dickmanQPoly; fun_prop : Continuous _).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)]
    by_cases hδ0 : 0 ≤ δ
    · have hpt : ∀ u ∈ Set.Icc (0 : ℝ) δ, |dickmanQPoly (xmid + u) - dickmanQPoly xmid| ≤ u := by
        intro u hu
        have hu_mem : 0 ≤ xmid + u ∧ xmid + u ≤ 11 / 100 :=
          ⟨by linarith [hmid_mem.1, hu.1], by linarith [hmem.2, hu.2]⟩
        have hlip := dickmanQPoly_lipschitz hu_mem.1 hu_mem.2 hmid_mem.1 hmid_mem.2
        simpa only [add_sub_cancel_left, abs_of_nonneg hu.1] using hlip
      have hq_cont : Continuous (fun u : ℝ => dickmanQPoly (xmid + u) - dickmanQPoly xmid) := by
        unfold dickmanQPoly; fun_prop
      have h1 := intervalIntegral.integral_mono_on hδ0
        ((by fun_prop : Continuous (fun u : ℝ => -u)).intervalIntegrable (μ := volume) 0 δ)
        (hq_cont.intervalIntegrable (μ := volume) 0 δ)
        (fun u hu => by have h := (abs_le.mp (hpt u hu)).1; linarith)
      have h2 := intervalIntegral.integral_mono_on hδ0
        (hq_cont.intervalIntegrable (μ := volume) 0 δ)
        ((by fun_prop : Continuous (fun u : ℝ => u)).intervalIntegrable (μ := volume) 0 δ)
        (fun u hu => by have h := (abs_le.mp (hpt u hu)).2; linarith)
      rw [intervalIntegral.integral_neg, integral_id, zero_pow (by decide), sub_zero] at h1
      rw [integral_id, zero_pow (by decide), sub_zero] at h2
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    · have hδ_le : δ ≤ 0 := le_of_not_ge hδ0
      rw [intervalIntegral.integral_symm, abs_neg]
      have hpt : ∀ u ∈ Set.Icc δ 0, |dickmanQPoly (xmid + u) - dickmanQPoly xmid| ≤ -u := by
        intro u hu
        have hu_mem : 0 ≤ xmid + u ∧ xmid + u ≤ 11 / 100 :=
          ⟨by linarith [hmem.1, hu.1], by linarith [hmid_mem.2, hu.2]⟩
        have hlip := dickmanQPoly_lipschitz hu_mem.1 hu_mem.2 hmid_mem.1 hmid_mem.2
        simpa only [add_sub_cancel_left, abs_of_nonpos hu.2] using hlip
      have hq_cont : Continuous (fun u : ℝ => dickmanQPoly (xmid + u) - dickmanQPoly xmid) := by
        unfold dickmanQPoly; fun_prop
      have h1 := intervalIntegral.integral_mono_on hδ_le
        ((by fun_prop : Continuous (fun u : ℝ => u)).intervalIntegrable (μ := volume) δ 0)
        (hq_cont.intervalIntegrable (μ := volume) δ 0)
        (fun u hu => by have h := (abs_le.mp (hpt u hu)).1; linarith)
      have h2 := intervalIntegral.integral_mono_on hδ_le
        (hq_cont.intervalIntegrable (μ := volume) δ 0)
        ((by fun_prop : Continuous (fun u : ℝ => -u)).intervalIntegrable (μ := volume) δ 0)
        (fun u hu => by have h := (abs_le.mp (hpt u hu)).2; linarith)
      rw [integral_id, zero_pow (by decide), zero_sub] at h1
      rw [intervalIntegral.integral_neg, integral_id, zero_pow (by decide), zero_sub] at h2
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hpt_all : ∀ δ ∈ Set.Icc (-hhalf) hhalf,
      |dickmanRho (2 + (xmid + δ)) - (1 - Real.log 2 - dickmanRhoPoly xmid - dickmanQPoly xmid * δ)| ≤
        (4 : ℝ) / (10 : ℝ) ^ 12 + δ ^ 2 / 2 := by
    intro δ hδ
    have hm := hdelta_mem δ hδ
    have h1 := dickmanRho_poly_on_two_three hm.1 hm.2
    have h2 := hpoly_quad δ hδ
    have heq : dickmanRho (2 + (xmid + δ)) - (1 - Real.log 2 - dickmanRhoPoly xmid - dickmanQPoly xmid * δ) =
        (dickmanRho (2 + (xmid + δ)) - (1 - Real.log 2 - dickmanRhoPoly (xmid + δ))) -
        (dickmanRhoPoly (xmid + δ) - (dickmanRhoPoly xmid + dickmanQPoly xmid * δ)) := by ring
    rw [heq]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hhh : -hhalf ≤ hhalf := by linarith
  have hint_rho : IntervalIntegrable (fun δ : ℝ => dickmanRho (2 + (xmid + δ))) volume (-hhalf) hhalf := by
    have hanti : AntitoneOn (fun δ : ℝ => dickmanRho (2 + (xmid + δ))) (Set.uIcc (-hhalf) hhalf) := by
      intro a ha b hb hab
      rw [Set.uIcc_of_le hhh] at ha hb
      have hma := hdelta_mem a ha
      exact dickmanRho_anti (by linarith) (by linarith)
    exact hanti.intervalIntegrable
  have hint_lin : IntervalIntegrable
      (fun δ : ℝ => 1 - Real.log 2 - dickmanRhoPoly xmid - dickmanQPoly xmid * δ) volume (-hhalf) hhalf :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_err : IntervalIntegrable (fun δ : ℝ => (4 : ℝ) / (10 : ℝ) ^ 12 + δ ^ 2 / 2) volume (-hhalf) hhalf :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hIlin : ∫ δ in (-hhalf)..hhalf, (1 - Real.log 2 - dickmanRhoPoly xmid - dickmanQPoly xmid * δ) =
      (2 * hhalf) * (1 - Real.log 2 - dickmanRhoPoly xmid) := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul, integral_id]
    ring
  have hIerr : ∫ δ in (-hhalf)..hhalf, ((4 : ℝ) / (10 : ℝ) ^ 12 + δ ^ 2 / 2) =
      (2 * hhalf) * ((4 : ℝ) / (10 : ℝ) ^ 12) + hhalf ^ 3 / 3 := by
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_div, integral_pow]
    ring
  have hint_nerr : IntervalIntegrable (fun δ : ℝ => -((4 : ℝ) / (10 : ℝ) ^ 12 + δ ^ 2 / 2)) volume (-hhalf) hhalf :=
    (by fun_prop : Continuous (fun δ : ℝ => -((4 : ℝ) / (10 : ℝ) ^ 12 + δ ^ 2 / 2))).intervalIntegrable _ _
  have hlo_i := intervalIntegral.integral_mono_on hhh hint_nerr (hint_rho.sub hint_lin)
    (fun δ hδ => by have h := (abs_le.mp (hpt_all δ hδ)).1; linarith)
  have hhi_i := intervalIntegral.integral_mono_on hhh (hint_rho.sub hint_lin) hint_err
    (fun δ hδ => by have h := (abs_le.mp (hpt_all δ hδ)).2; linarith)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_sub hint_rho hint_lin, hIlin, hIerr] at hlo_i
  rw [intervalIntegral.integral_sub hint_rho hint_lin, hIlin, hIerr] at hhi_i
  have hC_hh : (C : ℝ) * (2 * hhalf) = 1 := by dsimp [hhalf]; field_simp [hCr.ne']
  have hC_hh3 : (C : ℝ) * (hhalf ^ 3 / 3) = 1 / (24 * (C : ℝ) ^ 2) := by
    dsimp [hhalf]; field_simp [hCr.ne']; ring
  rw [hrho_eq, abs_le]
  have hlo_m := mul_le_mul_of_nonneg_left hlo_i hCr.le
  have hhi_m := mul_le_mul_of_nonneg_left hhi_i hCr.le
  have hL_hi : (C : ℝ) * ((2 * hhalf) * ((4 : ℝ) / (10 : ℝ) ^ 12) + hhalf ^ 3 / 3) =
      (4 : ℝ) / (10 : ℝ) ^ 12 + 1 / (24 * (C : ℝ) ^ 2) := by
    calc (C : ℝ) * ((2 * hhalf) * ((4 : ℝ) / (10 : ℝ) ^ 12) + hhalf ^ 3 / 3)
        = ((C : ℝ) * (2 * hhalf)) * ((4 : ℝ) / (10 : ℝ) ^ 12) + (C : ℝ) * (hhalf ^ 3 / 3) := by ring
      _ = (4 : ℝ) / (10 : ℝ) ^ 12 + 1 / (24 * (C : ℝ) ^ 2) := by rw [hC_hh, hC_hh3, one_mul]
  have hL_lo : (C : ℝ) * -((2 * hhalf) * ((4 : ℝ) / (10 : ℝ) ^ 12) + hhalf ^ 3 / 3) =
      -((4 : ℝ) / (10 : ℝ) ^ 12 + 1 / (24 * (C : ℝ) ^ 2)) := by
    rw [mul_neg, hL_hi]
  have hR_mid : (C : ℝ) * ((∫ δ in (-hhalf)..hhalf, dickmanRho (2 + (xmid + δ))) -
      (2 * hhalf) * (1 - Real.log 2 - dickmanRhoPoly xmid)) =
      (C : ℝ) * (∫ δ in (-hhalf)..hhalf, dickmanRho (2 + (xmid + δ))) -
        (1 - Real.log 2 - dickmanRhoPoly xmid) := by
    calc (C : ℝ) * ((∫ δ in (-hhalf)..hhalf, dickmanRho (2 + (xmid + δ))) -
          (2 * hhalf) * (1 - Real.log 2 - dickmanRhoPoly xmid))
        = (C : ℝ) * (∫ δ in (-hhalf)..hhalf, dickmanRho (2 + (xmid + δ))) -
          ((C : ℝ) * (2 * hhalf)) * (1 - Real.log 2 - dickmanRhoPoly xmid) := by ring
      _ = _ := by rw [hC_hh, one_mul]
  rw [hL_lo, hR_mid] at hlo_m
  rw [hL_hi, hR_mid] at hhi_m
  exact ⟨hlo_m, hhi_m⟩

end DickmanTwoThreePoly


/-- Weighted real part of the 3-shell DFT sum at frequency `m`. -/
noncomputable def threeShellFreqRe (m : ℕ) : ℝ :=
  (if m = 0 then (1 : ℝ) else 2) *
    (shellFreqTerm 524288 (1 / 4000) 0 89197 68225 m +
     shellFreqTerm 524288 (1 / 4000) 89197 95599 49152 m +
     shellFreqTerm 524288 (1 / 4000) 95599 98264 46580 m).re

end PrimeGap186
