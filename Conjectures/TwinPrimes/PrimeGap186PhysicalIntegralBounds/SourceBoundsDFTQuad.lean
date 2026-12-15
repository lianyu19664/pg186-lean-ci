import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsVolterraPiece
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInnerBase2

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set

namespace PrimeGap186

section ZeroAliasingQuadDFT

/-- Exact finite-sum orthogonality for `rootOfUnity M` (`M > 0`), lifted from `SourceBoundsEngine`. -/
private lemma quad_dft_inner_sum_eq {M D r1 r2 : ℕ} (hM : 0 < M)
    (σ : ℝ) (R_wt : ℕ → ℝ) (K : Fin 11 → ℕ → ℝ) (S : Fin 11 → Fin 11 → ℕ → ℝ) :
    (∑ m ∈ Finset.range M,
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (∑ r ∈ Finset.Icc r1 r2,
          ((R_wt r * K s₁ r * K s₂ r : ℝ) : ℂ) *
            Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity M ^ (-(r : ℤ))) ^ m) *
        genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m)) =
    (M : ℂ) * ∑ r ∈ Finset.Icc r1 r2,
      (R_wt r : ℂ) * ∑ n ∈ Finset.range D,
        if (M : ℤ) ∣ ((n : ℤ) - (r : ℤ)) then
          Complex.exp ((σ : ℂ) * ((r : ℂ) - (n : ℂ))) *
            ((∑ s₁ : Fin 11, ∑ s₂ : Fin 11, K s₁ r * K s₂ r * S s₁ s₂ n : ℝ) : ℂ)
        else 0 := by
  have h1 : ∀ m ∈ Finset.range M,
      (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (∑ r ∈ Finset.Icc r1 r2,
          ((R_wt r * K s₁ r * K s₂ r : ℝ) : ℂ) *
            Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity M ^ (-(r : ℤ))) ^ m) *
        genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m)) =
      ∑ r ∈ Finset.Icc r1 r2, ∑ n ∈ Finset.range D,
        (R_wt r : ℂ) *
          ((∑ s₁ : Fin 11, ∑ s₂ : Fin 11, K s₁ r * K s₂ r * S s₁ s₂ n : ℝ) : ℂ) *
          Complex.exp ((σ : ℂ) * ((r : ℂ) - (n : ℂ))) *
          (rootOfUnity M ^ ((n : ℤ) - (r : ℤ))) ^ m := by
    intro m _
    have hgen : ∀ s₁ s₂ : Fin 11,
        genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m) =
        ∑ n ∈ Finset.range D,
          (S s₁ s₂ n : ℂ) * Complex.exp (-(σ : ℂ) * (n : ℂ)) * (rootOfUnity M ^ (n : ℤ)) ^ m := by
      intro s₁ s₂
      rw [← dft_n_sum_eq_genPoly]
    simp_rw [hgen]
    have hswap1 : ∀ s₁ s₂ : Fin 11,
        (∑ r ∈ Finset.Icc r1 r2,
          ((R_wt r * K s₁ r * K s₂ r : ℝ) : ℂ) *
            Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity M ^ (-(r : ℤ))) ^ m) *
        (∑ n ∈ Finset.range D,
          (S s₁ s₂ n : ℂ) * Complex.exp (-(σ : ℂ) * (n : ℂ)) * (rootOfUnity M ^ (n : ℤ)) ^ m) =
        ∑ r ∈ Finset.Icc r1 r2, ∑ n ∈ Finset.range D,
          (R_wt r : ℂ) * ((K s₁ r * K s₂ r * S s₁ s₂ n : ℝ) : ℂ) *
            Complex.exp ((σ : ℂ) * ((r : ℂ) - (n : ℂ))) *
            (rootOfUnity M ^ ((n : ℤ) - (r : ℤ))) ^ m := by
      intro s₁ s₂
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      have hexp : Complex.exp ((σ : ℂ) * (r : ℂ)) * Complex.exp (-(σ : ℂ) * (n : ℂ)) =
          Complex.exp ((σ : ℂ) * ((r : ℂ) - (n : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; ring
      have hroot : (rootOfUnity M ^ (-(r : ℤ))) ^ m * (rootOfUnity M ^ (n : ℤ)) ^ m =
          (rootOfUnity M ^ ((n : ℤ) - (r : ℤ))) ^ m := by
        rw [← mul_pow, ← zpow_add₀ (rootOfUnity_ne_zero M)]
        congr 2; ring
      push_cast
      calc (R_wt r : ℂ) * (K s₁ r : ℂ) * (K s₂ r : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) *
            (rootOfUnity M ^ (-(r : ℤ))) ^ m *
            ((S s₁ s₂ n : ℂ) * Complex.exp (-(σ : ℂ) * (n : ℂ)) * (rootOfUnity M ^ (n : ℤ)) ^ m)
          = (R_wt r : ℂ) * ((K s₁ r : ℂ) * (K s₂ r : ℂ) * (S s₁ s₂ n : ℂ)) *
            (Complex.exp ((σ : ℂ) * (r : ℂ)) * Complex.exp (-(σ : ℂ) * (n : ℂ))) *
            ((rootOfUnity M ^ (-(r : ℤ))) ^ m * (rootOfUnity M ^ (n : ℤ)) ^ m) := by ring
        _ = (R_wt r : ℂ) * ((K s₁ r : ℂ) * (K s₂ r : ℂ) * (S s₁ s₂ n : ℂ)) *
            Complex.exp ((σ : ℂ) * ((r : ℂ) - (n : ℂ))) *
            (rootOfUnity M ^ ((n : ℤ) - (r : ℤ))) ^ m := by rw [hexp, hroot]
    simp_rw [hswap1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    trans (∑ s₂ : Fin 11, ∑ s₁ : Fin 11, ∑ n ∈ Finset.range D,
        (R_wt r : ℂ) * ((K s₁ r * K s₂ r * S s₁ s₂ n : ℝ) : ℂ) *
          Complex.exp ((σ : ℂ) * ((r : ℂ) - (n : ℂ))) *
          (rootOfUnity M ^ ((n : ℤ) - (r : ℤ))) ^ m)
    · exact Finset.sum_comm
    · rw [Finset.sum_comm]
      trans (∑ n ∈ Finset.range D, ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (R_wt r : ℂ) * ((K s₁ r * K s₂ r * S s₁ s₂ n : ℝ) : ℂ) *
            Complex.exp ((σ : ℂ) * ((r : ℂ) - (n : ℂ))) *
            (rootOfUnity M ^ ((n : ℤ) - (r : ℤ))) ^ m)
      · refine Finset.sum_congr rfl (fun s₁ _ => ?_)
        rw [Finset.sum_comm]
      · refine Finset.sum_congr rfl (fun n _ => ?_)
        simp only [Complex.ofReal_sum]
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun s₁ _ => ?_)
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [← Finset.mul_sum, rootOfUnity_orthogonality hM ((n : ℤ) - (r : ℤ))]
  split_ifs
  · ring
  · ring

/-- Zero-aliasing `11 × 11` Quadratic-Form DFT upper bound: whenever the radial quadratic form
`∑ s₁ s₂, K s₁ r * K s₂ r * S s₁ s₂ n` is non-negative for all `r ∈ Icc r1 r2` and `n < D`
(which holds automatically for any sum of squares times non-negative weights), all `k ≥ 1`
DFT aliasing terms are non-negative and drop out cleanly with ZERO aliasing error. -/
theorem dft_quad_sum_upper_le {H D r1 r2 : ℕ} (hH : 0 < H)
    (hr12 : r1 ≤ r2) (hr2M : r2 < 2 * H) (hr2D : r2 < D)
    (σ : ℝ) (R_wt : ℕ → ℝ) (hR_nn : ∀ r ∈ Finset.Icc r1 r2, 0 ≤ R_wt r)
    (K : Fin 11 → ℕ → ℝ) (S : Fin 11 → Fin 11 → ℕ → ℝ)
    (hPSD : ∀ r ∈ Finset.Icc r1 r2, ∀ n < D,
      0 ≤ ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, K s₁ r * K s₂ r * S s₁ s₂ n) :
    ∑ r ∈ Finset.Icc r1 r2, R_wt r * (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, K s₁ r * K s₂ r * S s₁ s₂ r) ≤
      ((∑ m ∈ Finset.range (2 * H),
        ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc r1 r2,
            ((R_wt r * K s₁ r * K s₂ r : ℝ) : ℂ) *
              Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity (2 * H) ^ (-(r : ℤ))) ^ m) *
          genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)).re) /
      ((2 * H : ℕ) : ℝ) := by
  have hMpos : 0 < 2 * H := by omega
  have h2Hpos : (0 : ℝ) < ((2 * H : ℕ) : ℝ) := Nat.cast_pos.mpr hMpos
  have hid := quad_dft_inner_sum_eq (M := 2 * H) (D := D) (r1 := r1) (r2 := r2) hMpos σ R_wt K S
  rw [hid]
  have hre : (((2 * H : ℕ) : ℂ) * ∑ r ∈ Finset.Icc r1 r2,
      (R_wt r : ℂ) * ∑ n ∈ Finset.range D,
        if ((2 * H : ℕ) : ℤ) ∣ ((n : ℤ) - (r : ℤ)) then
          Complex.exp ((σ : ℂ) * ((r : ℂ) - (n : ℂ))) *
            ((∑ s₁ : Fin 11, ∑ s₂ : Fin 11, K s₁ r * K s₂ r * S s₁ s₂ n : ℝ) : ℂ)
        else 0).re =
      ((2 * H : ℕ) : ℝ) * ∑ r ∈ Finset.Icc r1 r2,
        R_wt r * ∑ n ∈ Finset.range D,
          if ((2 * H : ℕ) : ℤ) ∣ ((n : ℤ) - (r : ℤ)) then
            Real.exp (σ * ((r : ℝ) - (n : ℝ))) *
              (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, K s₁ r * K s₂ r * S s₁ s₂ n)
          else 0 := by
    have hcast : ∀ r n : ℕ,
        Complex.exp ((σ : ℂ) * ((r : ℂ) - (n : ℂ))) =
        ((Real.exp (σ * ((r : ℝ) - (n : ℝ))) : ℝ) : ℂ) := by
      intro r n
      rw [Complex.ofReal_exp]
      push_cast; rfl
    simp_rw [hcast]
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl (fun n _ => ?_)
    split_ifs <;> simp [← Complex.ofReal_mul]
  rw [hre, mul_div_cancel_left₀ _ h2Hpos.ne']
  refine Finset.sum_le_sum (fun r hr => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (hR_nn r hr)
  have hrD : r ∈ Finset.range D := Finset.mem_range.mpr (lt_of_le_of_lt (Finset.mem_Icc.mp hr).2 hr2D)
  have hsingle : (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, K s₁ r * K s₂ r * S s₁ s₂ r) =
      if ((2 * H : ℕ) : ℤ) ∣ ((r : ℤ) - (r : ℤ)) then
        Real.exp (σ * ((r : ℝ) - (r : ℝ))) *
          (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, K s₁ r * K s₂ r * S s₁ s₂ r)
      else 0 := by
    simp
  rw [hsingle]
  refine Finset.single_le_sum (fun n hn => ?_) hrD
  split_ifs
  · exact mul_nonneg (Real.exp_nonneg _) (hPSD r hr n (Finset.mem_range.mp hn))
  · exact le_rfl

/-- Exact conjugate symmetry for the `11 × 11` quadratic-form frequency term `F(m)`. -/
lemma dft_quad_conj_symm {H D r1 r2 : ℕ} (hH : 0 < H)
    (σ : ℝ) (R_wt : ℕ → ℝ) (K : Fin 11 → ℕ → ℝ) (S : Fin 11 → Fin 11 → ℕ → ℝ)
    {m : ℕ} (hm1 : 1 ≤ m) (hmH : m < H) :
    (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
      (∑ r ∈ Finset.Icc r1 r2,
        ((R_wt r * K s₁ r * K s₂ r : ℝ) : ℂ) *
          Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity (2 * H) ^ (-(r : ℤ))) ^ (2 * H - m)) *
      genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ (2 * H - m))) =
    star (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
      (∑ r ∈ Finset.Icc r1 r2,
        ((R_wt r * K s₁ r * K s₂ r : ℝ) : ℂ) *
          Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity (2 * H) ^ (-(r : ℤ))) ^ m) *
      genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)) := by
  have hmle : m ≤ 2 * H := by omega
  have hroot_neg : ∀ k : ℤ,
      (rootOfUnity (2 * H) ^ k) ^ (2 * H - m) = star ((rootOfUnity (2 * H) ^ k) ^ m) := by
    intro k
    rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
    rw [rootOfUnity_zpow, rootOfUnity_zpow]
    rw [Complex.star_def, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I * ((k * (m : ℤ) : ℤ) : ℂ) / ((2 * H : ℕ) : ℂ)) =
        -(2 * Real.pi * Complex.I * ((k * (m : ℤ) : ℤ) : ℂ) / ((2 * H : ℕ) : ℂ)) := by
      simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj]
    have hdiff : 2 * Real.pi * Complex.I * ((k * ((2 * H - m : ℕ) : ℤ) : ℤ) : ℂ) / ((2 * H : ℕ) : ℂ) =
        -(2 * Real.pi * Complex.I * ((k * (m : ℤ) : ℤ) : ℂ) / ((2 * H : ℕ) : ℂ)) +
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
      have hsub : ((2 * H - m : ℕ) : ℂ) = ((2 * H : ℕ) : ℂ) - (m : ℂ) := by
        exact_mod_cast Nat.cast_sub hmle
      have h2Hne : ((2 * H : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast [hsub]
      field_simp [h2Hne]
      ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [star_sum]
  refine Finset.sum_congr rfl (fun s₁ _ => ?_)
  rw [star_sum]
  refine Finset.sum_congr rfl (fun s₂ _ => ?_)
  rw [star_mul, mul_comm]
  congr 1
  · rw [star_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have hexp_star : star (Complex.exp ((σ : ℂ) * (r : ℂ))) = Complex.exp ((σ : ℂ) * (r : ℂ)) := by
      have hreal : Complex.exp ((σ : ℂ) * (r : ℂ)) = ((Real.exp (σ * (r : ℝ)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; push_cast; rfl
      rw [hreal, Complex.star_def, Complex.conj_ofReal]
    rw [star_mul, star_mul, hexp_star, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
      ← hroot_neg (-(r : ℤ))]
    ring
  · unfold genPoly
    rw [star_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, mul_pow, mul_pow, star_mul]
    have hexp_star : star (Complex.exp (-(σ : ℂ)) ^ n) = Complex.exp (-(σ : ℂ)) ^ n := by
      have hreal : Complex.exp (-(σ : ℂ)) ^ n = ((Real.exp (-σ) ^ n : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow, Complex.ofReal_exp]; push_cast; rfl
      rw [hreal, Complex.star_def, Complex.conj_ofReal]
    have hroot_n : (rootOfUnity (2 * H) ^ (2 * H - m)) ^ n = star ((rootOfUnity (2 * H) ^ m) ^ n) := by
      have h1 : (rootOfUnity (2 * H) ^ (2 * H - m)) ^ n = (rootOfUnity (2 * H) ^ (n : ℤ)) ^ (2 * H - m) := by
        rw [← pow_mul, mul_comm, pow_mul, zpow_natCast]
      have h2 : (rootOfUnity (2 * H) ^ m) ^ n = (rootOfUnity (2 * H) ^ (n : ℤ)) ^ m := by
        rw [← pow_mul, mul_comm, pow_mul, zpow_natCast]
      rw [h1, h2]
      exact hroot_neg (n : ℤ)
    rw [hexp_star, ← hroot_n]
    ring

/-- Computable 3-region zero-aliasing `11 × 11` DFT upper-bound verifier against
`((target : ℝ) * 23685317815) / (40 * 10^42)`. -/
def checkSourceQuadDFT2 (H : ℕ) (f0 : CBox2) (fRest fMid : List CBox2)
    (hiScaled : ℤ) (target : ℕ) : Bool :=
  let lowRe := dftLowReUpper2 f0 fRest
  let midNorm := dftMidNormUpper2 fMid
  let totalScaled := lowRe + midNorm + hiScaled
  decide (0 < H ∧ totalScaled * 40 * (10 : ℤ) ^ 22 ≤ (target : ℤ) * 23685317815 * (2 * (H : ℤ)))

/-- Soundness of `checkSourceQuadDFT2`: proves the exact `((target * 23685317815) / (40 * 10^42))`
upper bound on the `11 × 11` quadratic radial sum with ZERO aliasing error. -/
theorem checkSourceQuadDFT2_sound {H K m_hi D r1 r2 target : ℕ}
    (hK1 : 1 ≤ K) (hKm : K ≤ m_hi) (hmH : m_hi ≤ H)
    (hr12 : r1 ≤ r2) (hr2M : r2 < 2 * H) (hr2D : r2 < D)
    (σ : ℝ) (R_wt : ℕ → ℝ) (hR_nn : ∀ r ∈ Finset.Icc r1 r2, 0 ≤ R_wt r)
    (K_rad : Fin 11 → ℕ → ℝ) (S : Fin 11 → Fin 11 → ℕ → ℝ)
    (hPSD : ∀ r ∈ Finset.Icc r1 r2, ∀ n < D,
      0 ≤ ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, K_rad s₁ r * K_rad s₂ r * S s₁ s₂ n)
    {f0 : CBox2} {fRest fMid : List CBox2} {hiScaled : ℤ}
    (hchk : checkSourceQuadDFT2 H f0 fRest fMid hiScaled target = true)
    (hlenRest : fRest.length = K - 1)
    (hlenMid : fMid.length = m_hi - K)
    (hf0 : f0.mem
      (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (∑ r ∈ Finset.Icc r1 r2,
          ((R_wt r * K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
            Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity (2 * H) ^ (-(r : ℤ))) ^ 0) *
        genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ 0)))
    (hfRest : ∀ j (hj : j < fRest.length),
      (fRest[j]'hj).mem
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc r1 r2,
            ((R_wt r * K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
              Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity (2 * H) ^ (-(r : ℤ))) ^ (1 + j)) *
          genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ (1 + j))))
    (hfMid : ∀ j (hj : j < fMid.length),
      (fMid[j]'hj).mem
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc r1 r2,
            ((R_wt r * K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
              Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity (2 * H) ^ (-(r : ℤ))) ^ (K + j)) *
          genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ (K + j))))
    (hhi : 2 * ∑ m ∈ Finset.Ico m_hi H,
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc r1 r2,
            ((R_wt r * K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
              Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity (2 * H) ^ (-(r : ℤ))) ^ m) *
          genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ +
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc r1 r2,
            ((R_wt r * K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
              Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity (2 * H) ^ (-(r : ℤ))) ^ H) *
          genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ H)‖ ≤
        (hiScaled : ℝ) / (iScale2 : ℝ)) :
    ∑ r ∈ Finset.Icc r1 r2, R_wt r * (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, K_rad s₁ r * K_rad s₂ r * S s₁ s₂ r) ≤
      ((target : ℝ) * 23685317815) / (40 * (10 : ℝ) ^ 42) := by
  unfold checkSourceQuadDFT2 at hchk
  dsimp only at hchk
  rw [decide_eq_true_eq] at hchk
  rcases hchk with ⟨hH, hle⟩
  let F : ℕ → ℂ := fun m =>
    ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
      (∑ r ∈ Finset.Icc r1 r2,
        ((R_wt r * K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
          Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity (2 * H) ^ (-(r : ℤ))) ^ m) *
      genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)
  have hquad := dft_quad_sum_upper_le hH hr12 hr2M hr2D σ R_wt hR_nn K_rad S hPSD
  have hconj : ∀ m, 1 ≤ m → m < H → F (2 * H - m) = star (F m) := fun m hm1 hmH =>
    dft_quad_conj_symm hH σ R_wt K_rad S hm1 hmH
  have hlo : (F 0).re + 2 * ∑ m ∈ Finset.Ico 1 K, (F m).re ≤
      (dftLowReUpper2 f0 fRest : ℝ) / (iScale2 : ℝ) := by
    have h0le : (F 0).re ≤ (f0.re.hi : ℝ) / (iScale2 : ℝ) := hf0.1.2
    -- Use same foldl upper bound on `fRest`
    have hrest : ∑ m ∈ Finset.Ico 1 K, (F m).re ≤
        ((fRest.foldl (fun acc b => acc + b.re.hi) 0 : ℤ) : ℝ) / (iScale2 : ℝ) := by
      have haux : ∀ (L : List CBox2) (base : ℕ) (acc : ℤ),
          (∀ j (hj : j < L.length), (L[j]'hj).mem (F (base + j))) →
          (acc : ℝ) / (iScale2 : ℝ) + ∑ m ∈ Finset.Ico base (base + L.length), (F m).re ≤
            ((L.foldl (fun a b => a + b.re.hi) acc : ℤ) : ℝ) / (iScale2 : ℝ) := by
        intro L
        induction L with
        | nil => intro base acc _; simp
        | cons b tl ih =>
            intro base acc hL
            simp only [List.length_cons, List.foldl_cons]
            have h0 := hL 0 (by simp)
            have htl : ∀ j (hj : j < tl.length), (tl[j]'hj).mem (F (base + 1 + j)) := by
              intro j hj
              have h := hL (j + 1) (by simp; omega)
              have heq : base + (j + 1) = base + 1 + j := by omega
              simpa [heq] using h
            have hih := ih (base + 1) (acc + b.re.hi) htl
            have hsplit : Finset.Ico base (base + (tl.length + 1)) =
                insert base (Finset.Ico (base + 1) (base + 1 + tl.length)) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp)]
            have hb_re : (F base).re ≤ (b.re.hi : ℝ) / (iScale2 : ℝ) := by
              simpa using h0.1.2
            push_cast at hih ⊢
            rw [add_div] at hih
            linarith
      have h := haux fRest 1 0 hfRest
      rw [hlenRest, show 1 + (K - 1) = K by omega] at h
      simpa using h
    unfold dftLowReUpper2
    push_cast
    rw [add_div, mul_div_assoc]
    linarith
  have hmid : 2 * ∑ m ∈ Finset.Ico K m_hi, ‖F m‖ ≤
      (dftMidNormUpper2 fMid : ℝ) / (iScale2 : ℝ) := by
    have haux : ∀ (L : List CBox2) (base : ℕ) (acc : ℤ),
        (∀ j (hj : j < L.length), (L[j]'hj).mem (F (base + j))) →
        (acc : ℝ) / (iScale2 : ℝ) + ∑ m ∈ Finset.Ico base (base + L.length), ‖F m‖ ≤
          ((L.foldl (fun a b => a + b.absUpper) acc : ℤ) : ℝ) / (iScale2 : ℝ) := by
      intro L
      induction L with
      | nil => intro base acc _; simp
      | cons b tl ih =>
          intro base acc hL
          simp only [List.length_cons, List.foldl_cons]
          have h0 := hL 0 (by simp)
          have htl : ∀ j (hj : j < tl.length), (tl[j]'hj).mem (F (base + 1 + j)) := by
            intro j hj
            have h := hL (j + 1) (by simp; omega)
            have heq : base + (j + 1) = base + 1 + j := by omega
            simpa [heq] using h
          have hih := ih (base + 1) (acc + b.absUpper) htl
          have hsplit : Finset.Ico base (base + (tl.length + 1)) =
              insert base (Finset.Ico (base + 1) (base + 1 + tl.length)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp)]
          have hb_norm : ‖F base‖ ≤ (b.absUpper : ℝ) / (iScale2 : ℝ) := by
            simpa using CBox2.mem_absUpper h0
          push_cast at hih ⊢
          rw [add_div] at hih
          linarith
    have h := haux fMid K 0 hfMid
    rw [hlenMid, show K + (m_hi - K) = m_hi by omega] at h
    unfold dftMidNormUpper2
    push_cast
    rw [mul_div_assoc]
    linarith
  have h3 := dft_three_region_upper_le hH hK1 hKm hmH F hconj hlo hmid hhi
  have h2Hpos : (0 : ℝ) < ((2 * H : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hscPos : (0 : ℝ) < (iScale2 : ℝ) := iScale2_pos
  have hcomb :
      ((dftLowReUpper2 f0 fRest : ℝ) / (iScale2 : ℝ) +
          (dftMidNormUpper2 fMid : ℝ) / (iScale2 : ℝ) +
          (hiScaled : ℝ) / (iScale2 : ℝ)) / ((2 * H : ℕ) : ℝ) =
      ((dftLowReUpper2 f0 fRest + dftMidNormUpper2 fMid + hiScaled : ℤ) : ℝ) /
        (((2 * H : ℕ) : ℝ) * (iScale2 : ℝ)) := by
    push_cast
    field_simp [h2Hpos.ne', hscPos.ne']
  have hfinal :
      ((dftLowReUpper2 f0 fRest + dftMidNormUpper2 fMid + hiScaled : ℤ) : ℝ) /
        (((2 * H : ℕ) : ℝ) * (iScale2 : ℝ)) ≤
      ((target : ℝ) * 23685317815) / (40 * (10 : ℝ) ^ 42) := by
    have hdenL : (0 : ℝ) < ((2 * H : ℕ) : ℝ) * (iScale2 : ℝ) := mul_pos h2Hpos hscPos
    have hdenR : (0 : ℝ) < 40 * (10 : ℝ) ^ 42 := by positivity
    rw [div_le_div_iff₀ hdenL hdenR]
    have hleR : ((dftLowReUpper2 f0 fRest + dftMidNormUpper2 fMid + hiScaled : ℤ) : ℝ) * 40 * (10 : ℝ) ^ 22 ≤
        (target : ℝ) * 23685317815 * (2 * (H : ℝ)) := by exact_mod_cast hle
    have hiSc : (iScale2 : ℝ) = (10 : ℝ) ^ 20 := by unfold iScale2; norm_num
    rw [hiSc]
    have h2H : ((2 * H : ℕ) : ℝ) = 2 * (H : ℝ) := by push_cast; ring
    rw [h2H]
    have hmul : ((dftLowReUpper2 f0 fRest + dftMidNormUpper2 fMid + hiScaled : ℤ) : ℝ) * (40 * (10 : ℝ) ^ 42) =
        (((dftLowReUpper2 f0 fRest + dftMidNormUpper2 fMid + hiScaled : ℤ) : ℝ) * 40 * (10 : ℝ) ^ 22) * (10 : ℝ) ^ 20 := by ring
    have hrhs : (target : ℝ) * 23685317815 * (2 * (H : ℝ) * (10 : ℝ) ^ 20) =
        ((target : ℝ) * 23685317815 * (2 * (H : ℝ))) * (10 : ℝ) ^ 20 := by ring
    rw [hmul, hrhs]
    exact mul_le_mul_of_nonneg_right hleR (by positivity)
  have hdiv : (∑ m ∈ Finset.range (2 * H), F m).re / ((2 * H : ℕ) : ℝ) ≤
      ((dftLowReUpper2 f0 fRest : ℝ) / (iScale2 : ℝ) +
        (dftMidNormUpper2 fMid : ℝ) / (iScale2 : ℝ) +
        (hiScaled : ℝ) / (iScale2 : ℝ)) / ((2 * H : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right h3 h2Hpos.le
  exact hquad.trans (hdiv.trans (by rw [hcomb]; exact hfinal))


/-- PSD property of the `11 × 11` `oneMarkedBlockConv` quadratic form at ANY fixed kernel
vector `c : Fin 11 → ℝ` and ANY index `n : ℕ`, for any non-negative `f0, f1`. -/
lemma oneMarked_quad_psd (d : ℕ) (c : Fin 11 → ℝ) (f0 f1 : ℕ → ℝ)
    (hf0 : ∀ j, 0 ≤ f0 j) (hf1 : ∀ j, 0 ≤ f1 j) (n : ℕ) :
    0 ≤ ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
      c s₁ * c s₂ *
        ((expandSignature d (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          p.1 * oneMarkedBlockConv d f0 f1 p.2 n)).sum := by
  have heq :
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        c s₁ * c s₂ *
          ((expandSignature d (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
            p.1 * oneMarkedBlockConv d f0 f1 p.2 n)).sum =
      ∑ idx : Fin d → Fin (n + 1),
        if (∑ l : Fin d, (idx l).val) = n then
          (∑ s : Fin 11, c s * trialAngularCell (trialAngularSignature s) (fun l => (idx l).val)) ^ 2 *
            (∑ k : Fin d, ∏ l : Fin d, if l = k then f1 (idx l).val else f0 (idx l).val)
        else 0 := by
    have hinner : ∀ s₁ s₂ : Fin 11,
        ((expandSignature d (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          p.1 * oneMarkedBlockConv d f0 f1 p.2 n)).sum =
        ∑ idx : Fin d → Fin (n + 1),
          if (∑ l : Fin d, (idx l).val) = n then
            (trialAngularCell (trialAngularSignature s₁) (fun l => (idx l).val) *
              trialAngularCell (trialAngularSignature s₂) (fun l => (idx l).val)) *
              (∑ k : Fin d, ∏ l : Fin d, if l = k then f1 (idx l).val else f0 (idx l).val)
          else 0 := by
      intro s₁ s₂
      -- Expand via `oneMarkedBlockConv_eq_sum` and `expandSignature_correct`
      have hterm : ∀ B : List ℕ,
          oneMarkedBlockConv d f0 f1 B n =
          ∑ idx : Fin d → Fin (n + 1),
            if (∑ l : Fin d, (idx l).val) = n then
              orderedBlockMonomial d B (fun l => (idx l).val) *
                (∑ k : Fin d, ∏ l : Fin d, if l = k then f1 (idx l).val else f0 (idx l).val)
            else 0 := fun B => oneMarkedBlockConv_eq_sum d f0 f1 B n
      simp_rw [hterm]
      have hlist_swap : ∀ (L : List (ℝ × List ℕ)) (g : (ℝ × List ℕ) → (Fin d → Fin (n + 1)) → ℝ),
          (L.map (fun p => ∑ idx : Fin d → Fin (n + 1), g p idx)).sum =
            ∑ idx : Fin d → Fin (n + 1), (L.map (fun p => g p idx)).sum := by
        intro L g
        induction L with
        | nil => simp
        | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
      have hmul_in : (expandSignature d (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          p.1 * ∑ idx : Fin d → Fin (n + 1),
            if (∑ l : Fin d, (idx l).val) = n then
              orderedBlockMonomial d p.2 (fun l => (idx l).val) *
                (∑ k : Fin d, ∏ l : Fin d, if l = k then f1 (idx l).val else f0 (idx l).val)
            else 0) =
          (expandSignature d (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          ∑ idx : Fin d → Fin (n + 1),
            p.1 * (if (∑ l : Fin d, (idx l).val) = n then
              orderedBlockMonomial d p.2 (fun l => (idx l).val) *
                (∑ k : Fin d, ∏ l : Fin d, if l = k then f1 (idx l).val else f0 (idx l).val)
            else 0)) := by
        refine List.map_congr_left (fun p _ => Finset.mul_sum _ _ _)
      rw [hmul_in, hlist_swap]
      refine Finset.sum_congr rfl (fun idx _ => ?_)
      have hite : ∀ (p : ℝ × List ℕ),
          p.1 * (if (∑ l : Fin d, (idx l).val) = n then
            orderedBlockMonomial d p.2 (fun l => (idx l).val) *
              (∑ k : Fin d, ∏ l : Fin d, if l = k then f1 (idx l).val else f0 (idx l).val)
          else 0) =
          if (∑ l : Fin d, (idx l).val) = n then
            p.1 * (orderedBlockMonomial d p.2 (fun l => (idx l).val) *
              (∑ k : Fin d, ∏ l : Fin d, if l = k then f1 (idx l).val else f0 (idx l).val))
          else 0 := fun p => by split_ifs <;> ring
      simp_rw [hite]
      split_ifs
      · have hexp := expandSignature_correct d (trialAngularList s₁ ++ trialAngularList s₂) (fun l => (idx l).val)
        have hang : trialAngularCell (trialAngularSignature s₁) (fun l => (idx l).val) *
            trialAngularCell (trialAngularSignature s₂) (fun l => (idx l).val) =
            trialAngularCell ((trialAngularList s₁ ++ trialAngularList s₂ : List ℕ) : Multiset ℕ)
              (fun l => (idx l).val) := by
          unfold trialAngularCell angularMonomial
          rw [trialAngularSignature_eq_coe s₁, trialAngularSignature_eq_coe s₂,
            ← Multiset.coe_add, Multiset.map_add, Multiset.prod_add]
        rw [← hang] at hexp
        have hsum_eq : ((expandSignature d (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
            p.1 * (orderedBlockMonomial d p.2 (fun l => (idx l).val) *
              (∑ k : Fin d, ∏ l : Fin d, if l = k then f1 (idx l).val else f0 (idx l).val)))).sum =
            ((expandSignature d (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
              p.1 * orderedBlockMonomial d p.2 (fun l => (idx l).val))).sum *
              (∑ k : Fin d, ∏ l : Fin d, if l = k then f1 (idx l).val else f0 (idx l).val) := by
          rw [← List.sum_map_mul_right, List.map_map]
          refine congrArg List.sum (List.map_congr_left (fun p _ => by simp only [Function.comp_def]; ring))
        rw [hsum_eq, ← hexp]
      · simp
    simp_rw [hinner, Finset.mul_sum]
    rw [Finset.sum_comm]
    trans (∑ idx : Fin d → Fin (n + 1), ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        c s₁ * c s₂ *
          (if (∑ l : Fin d, (idx l).val) = n then
            (trialAngularCell (trialAngularSignature s₁) (fun l => (idx l).val) *
              trialAngularCell (trialAngularSignature s₂) (fun l => (idx l).val)) *
              (∑ k : Fin d, ∏ l : Fin d, if l = k then f1 (idx l).val else f0 (idx l).val)
          else 0))
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_comm)
    · refine Finset.sum_congr rfl (fun idx _ => ?_)
      split_ifs
      · rw [sq, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun s₁ _ => ?_)
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun s₂ _ => by ring)
      · simp
  rw [heq]
  refine Finset.sum_nonneg (fun idx _ => ?_)
  split_ifs
  · exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun k _ =>
      Finset.prod_nonneg (fun l _ => by split_ifs; exact hf1 _; exact hf0 _)))
  · exact le_rfl

end ZeroAliasingQuadDFT

section InnerBase2ScaledBridge

/-- Normalized `cNorm`-scaled `kind = 0` weights `g0, g1` for `g = 2` (`cap = 44781 * h`). -/
noncomputable def inner2NormW0 (a θ : ℝ) (n : ℕ) : ℝ :=
  kind0ScaledWeight0 a ((44781 : ℝ) * (trialMesh : ℝ)) θ n *
    (trialProfileValue n : ℝ) ^ 2 / (cNorm : ℝ)

noncomputable def inner2NormW1 (a b θ : ℝ) (n : ℕ) : ℝ :=
  kind0ScaledWeight1 a b ((44781 : ℝ) * (trialMesh : ℝ)) θ n *
    (trialProfileValue n : ℝ) ^ 2 / (cNorm : ℝ)

/-- Radial exponential prefactor `exp(θ * (b - thr + r * h)) / cNorm` for `innerBaseOrderTwoBounds`
`kind = 0` rows `j ∈ {0, 1, 2, 3, 4}`. -/
noncomputable def inner2Kind0RadWt (b thr θ : ℝ) (r : ℕ) : ℝ :=
  Real.exp (θ * (b - thr + (r : ℝ) * (trialMesh : ℝ))) / (cNorm : ℝ)

lemma inner2Kind0RadWt_nonneg (b thr θ : ℝ) (r : ℕ) : 0 ≤ inner2Kind0RadWt b thr θ r :=
  div_nonneg (Real.exp_nonneg _) cNorm_pos.le

/-- Exact reduction of `innerBaseOrderTwoBounds` `kind = 0` rows `j ∈ {0..4}` to the normalized
zero-aliasing `11 × 11` quadratic radial sum at constant cap `44781 * h`, ready for
`checkSourceQuadDFT2_sound`. -/
theorem inner2_kind0_lintegral_le_scaled_quad_sum (j : ℕ)
    (hk0 : physicalSourceComponentKind 2 j = 0)
    (ha : 0 < ((physicalSourceComponentEndpoints 2 j).1 : ℝ))
    (hab : ((physicalSourceComponentEndpoints 2 j).1 : ℝ) ≤
      ((physicalSourceComponentEndpoints 2 j).2 : ℝ))
    (hb_cap : ((physicalSourceComponentEndpoints 2 j).2 : ℝ) ≤ (35265 : ℝ) * (trialMesh : ℝ))
    (hord : ((physicalSourceGroup 2).order : ℝ) = 2) :
    let a : ℝ := ((physicalSourceComponentEndpoints 2 j).1 : ℝ)
    let b : ℝ := ((physicalSourceComponentEndpoints 2 j).2 : ℝ)
    let thr : ℝ := ((physicalSourceGroup 2).threshold : ℝ)
    let θ : ℝ := (physicalSourceTheta 2 j : ℝ)
    ∫⁻ Y : Fin 39 → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover 2 j Y *
        outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2)
      ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure) ≤
    ENNReal.ofReal ((cNorm : ℝ) ^ 40 *
      ∑ r ∈ Finset.Icc 84931 87233,
        inner2Kind0RadWt b thr θ r *
          ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
            (trialKernel012 s₁ r / (10000000000 : ℝ)) *
            (trialKernel012 s₂ r / (10000000000 : ℝ)) *
              ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
                p.1 * oneMarkedBlockConv 39 (inner2NormW0 a θ) (inner2NormW1 a b θ) p.2 r)).sum) := by
  dsimp only
  set a : ℝ := ((physicalSourceComponentEndpoints 2 j).1 : ℝ)
  set b : ℝ := ((physicalSourceComponentEndpoints 2 j).2 : ℝ)
  set thr : ℝ := ((physicalSourceGroup 2).threshold : ℝ)
  set θ : ℝ := (physicalSourceTheta 2 j : ℝ)
  have hbc : ∀ r ∈ Finset.Icc 84931 87233,
      b ≤ (physicalSourceAlignedCapIndex 2 r : ℝ) * (trialMesh : ℝ) := by
    intro r hr
    have hlo : (35265 : ℝ) ≤ (physicalSourceAlignedCapIndex 2 r : ℝ) := by
      exact_mod_cast (inner2_cap_bounds hr).1
    exact hb_cap.trans (mul_le_mul_of_nonneg_right hlo trialMesh_pos.le)
  have hstep := kind0_lintegral_le_radial_sum (d := 39) 2 j 84931 87233 hk0
    (inner2_mask_eq_zero_outside j)
    (fun idx => outerShellPrefix 2 idx ^ 2)
    (fun idx => sq_nonneg _) ha hab hbc
  refine hstep.trans (ENNReal.ofReal_le_ofReal ?_)
  -- Step 1: monotonicity in cap `c_r ≤ 44781 * h` BEFORE expanding `outerShellPrefix 2 ^ 2`
  have hmono_cap :
      ∑ r ∈ Finset.Icc 84931 87233,
        ∑ idx : Fin 39 → Fin (r + 1),
          (if (∑ l : Fin 39, (idx l).val) = r then
            outerShellPrefix 2 (fun l => (idx l).val) ^ 2 *
              ∑ k : Fin 39, ∏ l : Fin 39,
                if l = k then
                  kind0Weight1 a b ((physicalSourceAlignedCapIndex 2 r : ℝ) * (trialMesh : ℝ)) θ (idx l).val
                else
                  kind0Weight0 a ((physicalSourceAlignedCapIndex 2 r : ℝ) * (trialMesh : ℝ)) θ (idx l).val
          else 0) ≤
      ∑ r ∈ Finset.Icc 84931 87233,
        ∑ idx : Fin 39 → Fin (r + 1),
          (if (∑ l : Fin 39, (idx l).val) = r then
            outerShellPrefix 2 (fun l => (idx l).val) ^ 2 *
              ∑ k : Fin 39, ∏ l : Fin 39,
                if l = k then
                  kind0Weight1 a b ((44781 : ℝ) * (trialMesh : ℝ)) θ (idx l).val
                else
                  kind0Weight0 a ((44781 : ℝ) * (trialMesh : ℝ)) θ (idx l).val
          else 0) := by
    refine Finset.sum_le_sum (fun r hr => Finset.sum_le_sum (fun idx _ => ?_))
    split_ifs
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ => ?_)) (sq_nonneg _)
      have hcap_le : (physicalSourceAlignedCapIndex 2 r : ℝ) * (trialMesh : ℝ) ≤
          (44781 : ℝ) * (trialMesh : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (inner2_cap_bounds hr).2) trialMesh_pos.le
      refine Finset.prod_le_prod (fun l _ => ?_) (fun l _ => ?_)
      · split_ifs
        · exact kind0Weight1_nonneg _ _ _ _ _
        · exact kind0Weight0_nonneg _ _ _ _
      · split_ifs
        · exact kind0Weight1_mono_c ha hcap_le (idx l).val
        · exact kind0Weight0_mono_c hcap_le (idx l).val
    · exact le_rfl
  calc Real.exp (θ * ((((physicalSourceGroup 2).order : ℝ) - 1) * b - thr)) *
        ∑ r ∈ Finset.Icc 84931 87233, _
      ≤ Real.exp (θ * (b - thr)) *
        ∑ r ∈ Finset.Icc 84931 87233,
          ∑ idx : Fin 39 → Fin (r + 1),
            (if (∑ l : Fin 39, (idx l).val) = r then
              outerShellPrefix 2 (fun l => (idx l).val) ^ 2 *
                ∑ k : Fin 39, ∏ l : Fin 39,
                  if l = k then
                    kind0Weight1 a b ((44781 : ℝ) * (trialMesh : ℝ)) θ (idx l).val
                  else
                    kind0Weight0 a ((44781 : ℝ) * (trialMesh : ℝ)) θ (idx l).val
            else 0) := by
        rw [hord]
        have hsub : (2 - 1 : ℝ) * b - thr = b - thr := by ring
        rw [hsub]
        exact mul_le_mul_of_nonneg_left hmono_cap (Real.exp_nonneg _)
    _ = (cNorm : ℝ) ^ 40 *
        ∑ r ∈ Finset.Icc 84931 87233,
          inner2Kind0RadWt b thr θ r *
            ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) *
                ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
                  p.1 * oneMarkedBlockConv 39 (inner2NormW0 a θ) (inner2NormW1 a b θ) p.2 r)).sum := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [innerMass_oneMarked_eq_sum
          (kind0Weight0 a ((44781 : ℝ) * (trialMesh : ℝ)) θ)
          (kind0Weight1 a b ((44781 : ℝ) * (trialMesh : ℝ)) θ) r]
        have hf0_eq : (fun n => kind0Weight0 a ((44781 : ℝ) * (trialMesh : ℝ)) θ n * (trialProfileValue n : ℝ) ^ 2) =
            (fun n => Real.exp (θ * (trialMesh : ℝ) * (n : ℝ)) * ((cNorm : ℝ) * inner2NormW0 a θ n)) := by
          funext n
          unfold inner2NormW0 kind0ScaledWeight0
          have hcne : (cNorm : ℝ) ≠ 0 := cNorm_pos.ne'
          field_simp [hcne]
          rw [← mul_assoc, ← Real.exp_add]
          have h0 : θ * (trialMesh : ℝ) * (n : ℝ) + -θ * ((n : ℝ) * (trialMesh : ℝ)) = 0 := by ring
          rw [h0, Real.exp_zero, one_mul]
        have hf1_eq : (fun n => kind0Weight1 a b ((44781 : ℝ) * (trialMesh : ℝ)) θ n * (trialProfileValue n : ℝ) ^ 2) =
            (fun n => Real.exp (θ * (trialMesh : ℝ) * (n : ℝ)) * ((cNorm : ℝ) * inner2NormW1 a b θ n)) := by
          funext n
          unfold inner2NormW1 kind0ScaledWeight1
          have hcne : (cNorm : ℝ) ≠ 0 := cNorm_pos.ne'
          field_simp [hcne]
          rw [← mul_assoc, ← Real.exp_add]
          have h0 : θ * (trialMesh : ℝ) * (n : ℝ) + -θ * ((n : ℝ) * (trialMesh : ℝ)) = 0 := by ring
          rw [h0, Real.exp_zero, one_mul]
        have hconv_scale : ∀ B : List ℕ,
            oneMarkedBlockConv 39
              (fun n => kind0Weight0 a ((44781 : ℝ) * (trialMesh : ℝ)) θ n * (trialProfileValue n : ℝ) ^ 2)
              (fun n => kind0Weight1 a b ((44781 : ℝ) * (trialMesh : ℝ)) θ n * (trialProfileValue n : ℝ) ^ 2) B r =
            Real.exp (θ * (trialMesh : ℝ) * (r : ℝ)) * (cNorm : ℝ) ^ 39 *
              oneMarkedBlockConv 39 (inner2NormW0 a θ) (inner2NormW1 a b θ) B r := by
          intro B
          rw [hf0_eq, hf1_eq, oneMarkedBlockConv_exp_extract]
          have hc_pow : oneMarkedBlockConv 39 (fun n => (cNorm : ℝ) * inner2NormW0 a θ n)
              (fun n => (cNorm : ℝ) * inner2NormW1 a b θ n) B r =
              (cNorm : ℝ) ^ 39 * oneMarkedBlockConv 39 (inner2NormW0 a θ) (inner2NormW1 a b θ) B r := by
            -- Pull out `cNorm` via `exp (log cNorm * 1)`? Even simpler: direct scaling on `oneMarkedBlockConv`!
            have hlog : ∀ x : ℝ, (cNorm : ℝ) * x = Real.exp (Real.log (cNorm : ℝ)) * x := by
              intro x; rw [Real.exp_log cNorm_pos]
            -- Actually `cNorm` is constant in `n`, so `blockConv` scales by `cNorm ^ d`
            have hdc : ∀ (c : ℝ) (f g : ℕ → ℝ) (k : ℕ),
                discreteConv (fun n => c * f n) g k = c * discreteConv f g k := by
              intro c f g k; unfold discreteConv; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j _ => by ring)
            have hdcR : ∀ (c : ℝ) (f g : ℕ → ℝ) (k : ℕ),
                discreteConv f (fun n => c * g n) k = c * discreteConv f g k := by
              intro c f g k; unfold discreteConv; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j _ => by ring)
            have hpow : ∀ (c : ℝ) (f : ℕ → ℝ) (k m : ℕ),
                discreteConvPow (fun n => c * f n) k m = c ^ k * discreteConvPow f k m := by
              intro c f k
              induction k with
              | zero => intro m; unfold discreteConvPow; simp
              | succ k ih =>
                  intro m; simp only [discreteConvPow]
                  have h1 : discreteConvPow (fun n => c * f n) k = fun n => c ^ k * discreteConvPow f k n := by
                    funext n; exact ih n
                  rw [h1, hdc, hdcR]; ring
            have hbc_sc : ∀ (B' : List ℕ) (d' m : ℕ),
                blockConv d' (fun n => (cNorm : ℝ) * inner2NormW0 a θ n) B' m =
                  (cNorm : ℝ) ^ d' * blockConv d' (inner2NormW0 a θ) B' m := by
              intro B'
              induction B' with
              | nil => intro d' m; unfold blockConv; exact hpow (cNorm : ℝ) (inner2NormW0 a θ) d' m
              | cons e rest ih =>
                  intro d' m
                  cases d' with
                  | zero => unfold blockConv; simp
                  | succ d' =>
                      unfold blockConv
                      have h1 : blockConv d' (fun n => (cNorm : ℝ) * inner2NormW0 a θ n) rest =
                          fun n => (cNorm : ℝ) ^ d' * blockConv d' (inner2NormW0 a θ) rest n := by
                        funext n; exact ih d' n
                      have h2 : (fun j => (cNorm : ℝ) * inner2NormW0 a θ j * (trialCellMidpoint j : ℝ) ^ e) =
                          fun j => (cNorm : ℝ) * (inner2NormW0 a θ j * (trialCellMidpoint j : ℝ) ^ e) := by
                        funext j; ring
                      rw [h1, h2, hdc, hdcR]; ring
            unfold oneMarkedBlockConv
            by_cases hB : B.length ≤ 39
            · simp only [hB, ↓reduceIte]
              have ht1 : discreteConv (fun n => (cNorm : ℝ) * inner2NormW1 a b θ n)
                  (blockConv 38 (fun n => (cNorm : ℝ) * inner2NormW0 a θ n) B) r =
                  (cNorm : ℝ) ^ 39 * discreteConv (inner2NormW1 a b θ) (blockConv 38 (inner2NormW0 a θ) B) r := by
                have h1 : blockConv 38 (fun n => (cNorm : ℝ) * inner2NormW0 a θ n) B =
                    fun n => (cNorm : ℝ) ^ 38 * blockConv 38 (inner2NormW0 a θ) B n := by
                  funext n; exact hbc_sc B 38 n
                rw [h1, hdc, hdcR]; ring
              have ht2 : ((List.finRange B.length).map (fun idx =>
                  discreteConv (fun j => (cNorm : ℝ) * inner2NormW1 a b θ j * (trialCellMidpoint j : ℝ) ^ (B.get idx))
                    (blockConv 38 (fun n => (cNorm : ℝ) * inner2NormW0 a θ n) (B.eraseIdx idx.val)) r)).sum =
                  (cNorm : ℝ) ^ 39 * ((List.finRange B.length).map (fun idx =>
                    discreteConv (fun j => inner2NormW1 a b θ j * (trialCellMidpoint j : ℝ) ^ (B.get idx))
                      (blockConv 38 (inner2NormW0 a θ) (B.eraseIdx idx.val)) r)).sum := by
                rw [← List.sum_map_mul_left]
                congr 1
                rw [List.map_map]
                refine List.map_congr_left (fun idx _ => ?_)
                simp only [Function.comp_def]
                have h1 : blockConv 38 (fun n => (cNorm : ℝ) * inner2NormW0 a θ n) (B.eraseIdx idx.val) =
                    fun n => (cNorm : ℝ) ^ 38 * blockConv 38 (inner2NormW0 a θ) (B.eraseIdx idx.val) n := by
                  funext n; exact hbc_sc (B.eraseIdx idx.val) 38 n
                have h2 : (fun j => (cNorm : ℝ) * inner2NormW1 a b θ j * (trialCellMidpoint j : ℝ) ^ (B.get idx)) =
                    fun j => (cNorm : ℝ) * (inner2NormW1 a b θ j * (trialCellMidpoint j : ℝ) ^ (B.get idx)) := by
                  funext j; ring
                rw [h1, h2, hdc, hdcR]; ring
              rw [ht1, ht2]; ring
            · simp [hB]
          rw [hc_pow]; ring
        simp_rw [hconv_scale]
        have hexp_comb : Real.exp (θ * (b - thr)) * Real.exp (θ * (trialMesh : ℝ) * (r : ℝ)) =
            Real.exp (θ * (b - thr + (r : ℝ) * (trialMesh : ℝ))) := by
          rw [← Real.exp_add]; congr 1; ring
        have hc40 : (cNorm : ℝ) ^ 40 * (inner2Kind0RadWt b thr θ r) =
            (cNorm : ℝ) ^ 39 * Real.exp (θ * (b - thr + (r : ℝ) * (trialMesh : ℝ))) := by
          unfold inner2Kind0RadWt
          have hcne : (cNorm : ℝ) ≠ 0 := cNorm_pos.ne'
          field_simp [hcne]
          ring
        rw [← mul_assoc, hc40, ← hexp_comb]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s₁ _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s₂ _ => ?_)
        have hlist : ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
            p.1 * (Real.exp (θ * (trialMesh : ℝ) * (r : ℝ)) * (cNorm : ℝ) ^ 39 *
              oneMarkedBlockConv 39 (inner2NormW0 a θ) (inner2NormW1 a b θ) p.2 r))).sum =
            Real.exp (θ * (trialMesh : ℝ) * (r : ℝ)) * (cNorm : ℝ) ^ 39 *
            ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
              p.1 * oneMarkedBlockConv 39 (inner2NormW0 a θ) (inner2NormW1 a b θ) p.2 r)).sum := by
          rw [← List.sum_map_mul_left]
          congr 1
          rw [List.map_map]
          refine List.map_congr_left (fun p _ => ?_)
          simp only [Function.comp_def]; ring
        rw [hlist]
        ring

end InnerBase2ScaledBridge

end PrimeGap186
