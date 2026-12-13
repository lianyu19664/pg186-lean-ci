import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsReduction
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHEngine

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set

namespace PrimeGap186

section NormalizerAndRatioBridge

/-- Lower bound constant for `trialIH` from `Tables.lean` / `PhysicalBounds.lean`. -/
def sourceIHLo : ℝ := (23685317816 : ℝ) / (10 : ℝ) ^ 24

/-- Certified lower bound on `trialPhysicalNormalizer` from `NormalizerBounds.lean`. -/
def sourceNormLo40 : ℝ := ((212181325411814 : ℝ) / (10 : ℝ) ^ 16) ^ 40

lemma sourceIHLo_pos : 0 < sourceIHLo := by
  unfold sourceIHLo
  norm_num

lemma sourceNormLo40_pos : 0 < sourceNormLo40 := by
  unfold sourceNormLo40
  positivity

lemma sourceNormLo40_le_trialPhysicalNormalizer :
    sourceNormLo40 ≤ trialPhysicalNormalizer :=
  trialPhysicalNormalizer_bounds.1

/-- Convert an unnormalized single-coordinate upper bound `B` into the normalized target bound
`V / ((23685317816 : ℝ) / 10^24) ≤ (target : ℝ) / 10^18`. -/
lemma source_ratio_le_of_unnormalized {V B : ℝ} {target : ℕ}
    (hB : 0 ≤ B)
    (hV : V ≤ (40 * B) / trialPhysicalNormalizer)
    (hnum : 40 * B ≤ ((target : ℝ) / (10 : ℝ) ^ 18) * sourceIHLo * sourceNormLo40) :
    V / ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤ (target : ℝ) / (10 : ℝ) ^ 18 := by
  change V / sourceIHLo ≤ (target : ℝ) / (10 : ℝ) ^ 18
  have hIH : 0 < sourceIHLo := sourceIHLo_pos
  have hN : 0 < trialPhysicalNormalizer := trialPhysicalNormalizer_pos
  have hNlo : sourceNormLo40 ≤ trialPhysicalNormalizer := sourceNormLo40_le_trialPhysicalNormalizer
  have hB40 : 0 ≤ 40 * B := by linarith
  have hstep1 : V ≤ (40 * B) / sourceNormLo40 :=
    hV.trans (div_le_div_of_nonneg_left hB40 sourceNormLo40_pos hNlo)
  rw [div_le_iff₀ hIH]
  calc V ≤ (40 * B) / sourceNormLo40 := hstep1
    _ ≤ (((target : ℝ) / (10 : ℝ) ^ 18) * sourceIHLo * sourceNormLo40) / sourceNormLo40 :=
      div_le_div_of_nonneg_right hnum sourceNormLo40_pos.le
    _ = ((target : ℝ) / (10 : ℝ) ^ 18) * sourceIHLo := by
      field_simp [sourceNormLo40_pos.ne']

/-- Exact integer-to-real rational comparison helper for table targets. -/
lemma rat_div_le_target_div {num den target : ℕ} (hden : 0 < den)
    (hle : num * 10 ^ 18 ≤ target * den) :
    (num : ℝ) / (den : ℝ) ≤ (target : ℝ) / (10 : ℝ) ^ 18 := by
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have h18 : (0 : ℝ) < (10 : ℝ) ^ 18 := by positivity
  rw [div_le_div_iff₀ hdenR h18]
  exact_mod_cast hle

end NormalizerAndRatioBridge

section MarkedAndPartitionConvolutions

/-- Truncated weighted shell generating polynomial for source bounds. -/
noncomputable def sourceShellGenPoly (N_tr : ℕ) (f : ℕ → ℝ) (e : ℕ) (z : ℂ) : ℂ :=
  genPoly N_tr (fun j => f j * (trialCellMidpoint j : ℝ) ^ e) z

lemma sourceShellGenPoly_conj {M : ℕ} (hM : 0 < M) (σ : ℝ) (N_tr : ℕ) (f : ℕ → ℝ) (e : ℕ)
    {m : ℕ} (hm : m ≤ M) :
    sourceShellGenPoly N_tr f e (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ (M - m)) =
      star (sourceShellGenPoly N_tr f e (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m)) := by
  unfold sourceShellGenPoly genPoly
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_mul, Complex.star_def, Complex.conj_ofReal, map_pow, map_mul]
  have hexp : star (Complex.exp (-(σ : ℂ))) = Complex.exp (-(σ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_neg, Complex.conj_ofReal]
  have hrot : rootOfUnity M ^ (M - m) = star (rootOfUnity M ^ m) := by
    have h := rootOfUnity_zpow_conj hM 1 hm
    simp only [zpow_one, one_mul, zpow_natCast] at h
    exact h
  rw [Complex.star_def] at hexp hrot
  rw [hexp, hrot]

/-- 1-marked discrete convolution for a block tuple `B` in dimension `d`:
one coordinate carries `f1` and the remaining `d - 1` coordinates carry `f0`,
summed over which coordinate (either one of the `B.length` block coordinates or
one of the `d - B.length` unmarked coordinates) receives `f1`. -/
def oneMarkedBlockConv (d : ℕ) (f0 f1 : ℕ → ℝ) (B : List ℕ) (r : ℕ) : ℝ :=
  if B.length ≤ d then
    ((d - B.length : ℕ) : ℝ) *
      discreteConv f1 (blockConv (d - 1) f0 B) r +
    ((List.finRange B.length).map (fun idx =>
      discreteConv (fun j => f1 j * (trialCellMidpoint j : ℝ) ^ (B.get idx))
        (blockConv (d - 1) f0 (B.eraseIdx idx.val)) r)).sum
  else 0

/-- Generating polynomial corresponding to `oneMarkedBlockConv d (truncSeq N f0) (truncSeq N f1) B`. -/
noncomputable def oneMarkedBlockGenPoly (d N_tr : ℕ) (f0 f1 : ℕ → ℝ) (B : List ℕ) (z : ℂ) : ℂ :=
  if B.length ≤ d then
    ((d - B.length : ℕ) : ℂ) * sourceShellGenPoly N_tr f1 0 z *
      (B.map (fun e => sourceShellGenPoly N_tr f0 e z)).prod *
      (sourceShellGenPoly N_tr f0 0 z) ^ (d - 1 - B.length) +
    ((List.finRange B.length).map (fun idx =>
      sourceShellGenPoly N_tr f1 (B.get idx) z *
        ((B.eraseIdx idx.val).map (fun e => sourceShellGenPoly N_tr f0 e z)).prod *
        (sourceShellGenPoly N_tr f0 0 z) ^ (d - B.length))).sum
  else 0

lemma sourceShellGenPoly_zero (N_tr : ℕ) (f : ℕ → ℝ) (z : ℂ) :
    sourceShellGenPoly N_tr f 0 z = genPoly N_tr f z := by
  unfold sourceShellGenPoly genPoly
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [pow_zero, mul_one]

/-- Conjugate symmetry of `oneMarkedBlockGenPoly` under `m ↦ M - m`. -/
lemma oneMarkedBlockGenPoly_conj {M : ℕ} (hM : 0 < M) (σ : ℝ) (d N_tr : ℕ)
    (f0 f1 : ℕ → ℝ) (B : List ℕ) {m : ℕ} (hm : m ≤ M) :
    oneMarkedBlockGenPoly d N_tr f0 f1 B (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ (M - m)) =
      star (oneMarkedBlockGenPoly d N_tr f0 f1 B (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m)) := by
  unfold oneMarkedBlockGenPoly
  split_ifs with hB
  · rw [map_add, map_mul, map_mul, map_mul, map_pow,
      sourceShellGenPoly_conj hM σ N_tr f1 0 hm, sourceShellGenPoly_conj hM σ N_tr f0 0 hm]
    have hnat : star ((d - B.length : ℕ) : ℂ) = ((d - B.length : ℕ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_natCast]
    have hprod_conj : ∀ (L : List ℕ),
        (L.map (fun e => sourceShellGenPoly N_tr f0 e (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ (M - m)))).prod =
          star ((L.map (fun e => sourceShellGenPoly N_tr f0 e (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m))).prod) := by
      intro L
      induction L with
      | nil => simp
      | cons e rest ih =>
        simp only [List.map_cons, List.prod_cons, map_mul, sourceShellGenPoly_conj hM σ N_tr f0 e hm, ih]
    rw [hnat, hprod_conj B]
    congr 1
    rw [map_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left (fun idx _ => ?_))
    simp only [Function.comp_def, map_mul, map_pow,
      sourceShellGenPoly_conj hM σ N_tr f1 (B.get idx) hm,
      sourceShellGenPoly_conj hM σ N_tr f0 0 hm, hprod_conj (B.eraseIdx idx.val)]
  · simp

/-- 3-partition discrete convolution for `kind = 2` (`Nat.choose (∑ N_i) 3`) in dimension `d`:
combines the three partitions `(3)`, `(2, 1)`, and `(1, 1, 1)` of 3 across `d` coordinates. -/
def threePartitionConv (d : ℕ) (w0 w1 w2 w3 : ℕ → ℝ) (r : ℕ) : ℝ :=
  (d : ℝ) * discreteConv w3 (discreteConvPow w0 (d - 1)) r +
  ((d * (d - 1) : ℕ) : ℝ) * discreteConv w2 (discreteConv w1 (discreteConvPow w0 (d - 2))) r +
  ((d * (d - 1) * (d - 2) / 6 : ℕ) : ℝ) *
    discreteConv w1 (discreteConv w1 (discreteConv w1 (discreteConvPow w0 (d - 3)))) r

/-- Generating polynomial corresponding to `threePartitionConv d` with truncation `N_tr`. -/
noncomputable def threePartitionGenPoly (d N_tr : ℕ) (w0 w1 w2 w3 : ℕ → ℝ) (z : ℂ) : ℂ :=
  (d : ℂ) * genPoly N_tr w3 z * (genPoly N_tr w0 z) ^ (d - 1) +
  ((d * (d - 1) : ℕ) : ℂ) * genPoly N_tr w2 z * genPoly N_tr w1 z * (genPoly N_tr w0 z) ^ (d - 2) +
  ((d * (d - 1) * (d - 2) / 6 : ℕ) : ℂ) * (genPoly N_tr w1 z) ^ 3 * (genPoly N_tr w0 z) ^ (d - 3)

lemma threePartitionConv_nonneg {d : ℕ} {w0 w1 w2 w3 : ℕ → ℝ}
    (h0 : ∀ n, 0 ≤ w0 n) (h1 : ∀ n, 0 ≤ w1 n) (h2 : ∀ n, 0 ≤ w2 n) (h3 : ∀ n, 0 ≤ w3 n) (r : ℕ) :
    0 ≤ threePartitionConv d w0 w1 w2 w3 r := by
  have hconv : ∀ (f g : ℕ → ℝ), (∀ n, 0 ≤ f n) → (∀ n, 0 ≤ g n) → ∀ k, 0 ≤ discreteConv f g k := by
    intro f g hf hg k
    unfold discreteConv
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hf j) (hg (k - j)))
  have hpow : ∀ (n k : ℕ), 0 ≤ discreteConvPow w0 n k := by
    intro n
    induction n with
    | zero => intro k; unfold discreteConvPow; split_ifs <;> norm_num
    | succ m ih => intro k; exact hconv w0 (discreteConvPow w0 m) h0 ih k
  unfold threePartitionConv
  have t1 : 0 ≤ (d : ℝ) * discreteConv w3 (discreteConvPow w0 (d - 1)) r :=
    mul_nonneg (Nat.cast_nonneg d) (hconv w3 _ h3 (hpow (d - 1)) r)
  have t2 : 0 ≤ ((d * (d - 1) : ℕ) : ℝ) * discreteConv w2 (discreteConv w1 (discreteConvPow w0 (d - 2))) r :=
    mul_nonneg (Nat.cast_nonneg _) (hconv w2 _ h2 (hconv w1 _ h1 (hpow (d - 2))) r)
  have t3 : 0 ≤ ((d * (d - 1) * (d - 2) / 6 : ℕ) : ℝ) *
      discreteConv w1 (discreteConv w1 (discreteConv w1 (discreteConvPow w0 (d - 3)))) r :=
    mul_nonneg (Nat.cast_nonneg _)
      (hconv w1 _ h1 (hconv w1 _ h1 (hconv w1 _ h1 (hpow (d - 3)))) r)
  linarith

/-- Conjugate symmetry of `threePartitionGenPoly` under `m ↦ M - m`. -/
lemma threePartitionGenPoly_conj {M : ℕ} (hM : 0 < M) (σ : ℝ) (d N_tr : ℕ)
    (w0 w1 w2 w3 : ℕ → ℝ) {m : ℕ} (hm : m ≤ M) :
    threePartitionGenPoly d N_tr w0 w1 w2 w3 (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ (M - m)) =
      star (threePartitionGenPoly d N_tr w0 w1 w2 w3 (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m)) := by
  have hgp : ∀ f : ℕ → ℝ,
      genPoly N_tr f (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ (M - m)) =
        star (genPoly N_tr f (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m)) := by
    intro f
    rw [← sourceShellGenPoly_zero, ← sourceShellGenPoly_zero]
    exact sourceShellGenPoly_conj hM σ N_tr f 0 hm
  have hnat : ∀ k : ℕ, star (k : ℂ) = (k : ℂ) := fun k => by
    rw [Complex.star_def, Complex.conj_natCast]
  unfold threePartitionGenPoly
  simp only [map_add, map_mul, map_pow, hnat, hgp]

end MarkedAndPartitionConvolutions

section TiltedChernoffAndDFTEngine

/-- Pure `m = 0` tilted Chernoff upper bound for any radial sum `∑ r ∈ Icc r1 r2, R r * c r`
with nonnegative convolution coefficients `c n ≥ 0` and tilt `σ ≥ 0`. -/
theorem chernoff_radial_sum_le {r1 r2 D : ℕ} (hr2 : r2 < D) {σ R_max M_val : ℝ}
    (hR_nn : 0 ≤ R_max) (R c : ℕ → ℝ)
    (hc_nn : ∀ n, 0 ≤ c n)
    (hR : ∀ r ∈ Finset.Icc r1 r2, R r * Real.exp (σ * (r : ℝ)) ≤ R_max)
    (hM : ∑ n ∈ Finset.range D, c n * Real.exp (-σ * (n : ℝ)) ≤ M_val) :
    ∑ r ∈ Finset.Icc r1 r2, R r * c r ≤ R_max * M_val := by
  have hstep1 : ∑ r ∈ Finset.Icc r1 r2, R r * c r ≤
      ∑ r ∈ Finset.Icc r1 r2, R_max * (c r * Real.exp (-σ * (r : ℝ))) := by
    refine Finset.sum_le_sum (fun r hr => ?_)
    have hexp_mul : Real.exp (σ * (r : ℝ)) * Real.exp (-σ * (r : ℝ)) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hmul : R r * c r = (R r * Real.exp (σ * (r : ℝ))) * (c r * Real.exp (-σ * (r : ℝ))) := by
      calc R r * c r = R r * c r * 1 := (mul_one _).symm
        _ = R r * c r * (Real.exp (σ * (r : ℝ)) * Real.exp (-σ * (r : ℝ))) := by rw [hexp_mul]
        _ = (R r * Real.exp (σ * (r : ℝ))) * (c r * Real.exp (-σ * (r : ℝ))) := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right (hR r hr) (mul_nonneg (hc_nn r) (Real.exp_nonneg _))
  have hsub : Finset.Icc r1 r2 ⊆ Finset.range D := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [Finset.mem_range]
    omega
  calc ∑ r ∈ Finset.Icc r1 r2, R r * c r
      ≤ ∑ r ∈ Finset.Icc r1 r2, R_max * (c r * Real.exp (-σ * (r : ℝ))) := hstep1
    _ = R_max * ∑ r ∈ Finset.Icc r1 r2, c r * Real.exp (-σ * (r : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ R_max * ∑ n ∈ Finset.range D, c n * Real.exp (-σ * (n : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ hR_nn
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ =>
        mul_nonneg (hc_nn n) (Real.exp_nonneg _))
    _ ≤ R_max * M_val := mul_le_mul_of_nonneg_left hM hR_nn

/-- Tilted DFT upper bound for any radial sum `∑ r ∈ Icc r1 r2, R r * c r`, combining
`dft_radial_identity` and `dft_aliasing_abs_le` from `ConvolutionCert.lean`. -/
theorem dft_radial_sum_upper_le {M D r1 r2 : ℕ} (hM : 0 < M) (hr12 : r1 ≤ r2)
    (hr2M : r2 < M) (hr2D : r2 < D) {σ : ℝ} (hσ : 0 ≤ σ)
    (R c : ℕ → ℝ) (hc_nn : ∀ n, 0 ≤ c n) :
    ∑ r ∈ Finset.Icc r1 r2, R r * c r ≤
      (1 / (M : ℝ)) * (∑ m ∈ Finset.range M,
        (∑ r ∈ Finset.Icc r1 r2,
          (R r : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity M ^ (-(r : ℤ))) ^ m) *
        (∑ n ∈ Finset.range D,
          (c n : ℂ) * Complex.exp ((-(σ : ℂ)) * (n : ℂ)) * (rootOfUnity M ^ (n : ℤ)) ^ m)).re +
      (∑ r ∈ Finset.Icc r1 r2, |R r| * Real.exp (σ * (r : ℝ))) *
        Real.exp (-σ * (M : ℝ)) * ∑ n ∈ Finset.range D, c n := by
  have hid := dft_radial_identity (D := D) hM σ (r1 := r1) (r2 := r2) R c
  have hal := dft_aliasing_abs_le (D := D) hM (σ' := 0) hσ (r1 := r1) (r2 := r2) hr2M hr2D R c hc_nn
  simp only [sub_zero, neg_zero, zero_mul, Real.exp_zero, mul_one] at hal
  have hle := (abs_sub_le_iff.mp hal).2
  linarith

/-- Three-region DFT real-part upper bound for conjugate-symmetric frequency terms `F`:
splits `∑ m ∈ Finset.range M, F m` into exact low modes `0..K₁`, norm-bounded mid modes `K₁+1..K₂`,
and high-frequency tail `K₂+1..M/2`. -/
theorem dft_three_region_upper_le {M K₁ K₂ : ℕ} (hM : 0 < M)
    (hK12 : K₁ ≤ K₂) (hK2M : 2 * K₂ < M)
    (F : ℕ → ℂ)
    (hconj : ∀ m, 1 ≤ m → m ≤ M / 2 → F (M - m) = star (F m))
    {loUpper midUpper hiUpper : ℝ}
    (hlo : (F 0).re + 2 * ∑ m ∈ Finset.Icc 1 K₁, (F m).re ≤ loUpper)
    (hmid : 2 * ∑ m ∈ Finset.Icc (K₁ + 1) K₂, ‖F m‖ ≤ midUpper)
    (hhi : 2 * ∑ m ∈ Finset.Icc (K₂ + 1) (M / 2), ‖F m‖ ≤ hiUpper) :
    (1 / (M : ℝ)) * (∑ m ∈ Finset.range M, F m).re ≤
      (loUpper + midUpper + hiUpper) / (M : ℝ) := by
  have hsplit := dft_sum_re_three_region hM hK12 hK2M F hconj
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsum_le : (∑ m ∈ Finset.range M, F m).re ≤ loUpper + midUpper + hiUpper := by
    have hmid_re : ∑ m ∈ Finset.Icc (K₁ + 1) K₂, (F m).re ≤
        ∑ m ∈ Finset.Icc (K₁ + 1) K₂, ‖F m‖ :=
      Finset.sum_le_sum (fun m _ => Complex.re_le_norm (F m))
    have hhi_re : ∑ m ∈ Finset.Icc (K₂ + 1) (M / 2), (F m).re ≤
        ∑ m ∈ Finset.Icc (K₂ + 1) (M / 2), ‖F m‖ :=
      Finset.sum_le_sum (fun m _ => Complex.re_le_norm (F m))
    by_cases heven : Even M
    · have hhalf_le : (F (M / 2)).re ≤ ‖F (M / 2)‖ := Complex.re_le_norm _
      have hhi_even : 2 * ∑ m ∈ Finset.Icc (K₂ + 1) (M / 2 - 1), (F m).re + (F (M / 2)).re ≤
          2 * ∑ m ∈ Finset.Icc (K₂ + 1) (M / 2), ‖F m‖ := by
        have hlt : K₂ + 1 ≤ M / 2 := by omega
        have hIcc : Finset.Icc (K₂ + 1) (M / 2) =
            insert (M / 2) (Finset.Icc (K₂ + 1) (M / 2 - 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : M / 2 ∉ Finset.Icc (K₂ + 1) (M / 2 - 1) := by
          simp only [Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_insert hnotmem]
        have hsub_le : ∑ m ∈ Finset.Icc (K₂ + 1) (M / 2 - 1), (F m).re ≤
            ∑ m ∈ Finset.Icc (K₂ + 1) (M / 2 - 1), ‖F m‖ :=
          Finset.sum_le_sum (fun m _ => Complex.re_le_norm (F m))
        linarith [norm_nonneg (F (M / 2))]
      rw [hsplit, if_pos heven]
      linarith
    · rw [hsplit, if_neg heven]
      linarith
  rw [one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hsum_le hMpos.le

end TiltedChernoffAndDFTEngine

section ElementaryIntegralBounds

/-- Upper bound on `∫ u in Ioc a b, Real.exp (α * u) / u` for `0 < a ≤ b` and `α ≤ 0`:
since `u ↦ exp(α * u) / u` is antitone on `(0, ∞)`, it is bounded above by `exp(α * a) * log(b / a)`. -/
lemma int_exp_neg_div_le_mul_log {a b α : ℝ} (ha : 0 < a) (hab : a ≤ b) (hα : α ≤ 0) :
    ∫ u in Set.Ioc a b, Real.exp (α * u) / u ≤ Real.exp (α * a) * Real.log (b / a) := by
  have hb : 0 < b := ha.trans_le hab
  have hint_lhs : IntegrableOn (fun u : ℝ => Real.exp (α * u) / u) (Set.Ioc a b) := by
    have hcont : ContinuousOn (fun u : ℝ => Real.exp (α * u) / u) (Set.Icc a b) :=
      (Continuous.continuousOn (Real.continuous_exp.comp (continuous_const.mul continuous_id))).div
        continuousOn_id (fun u hu => (ha.trans_le hu.1).ne')
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_rhs : IntegrableOn (fun u : ℝ => Real.exp (α * a) * u⁻¹) (Set.Ioc a b) := by
    have hcont : ContinuousOn (fun u : ℝ => Real.exp (α * a) * u⁻¹) (Set.Icc a b) :=
      continuousOn_const.mul (continuousOn_inv₀.mono (fun u hu => (ha.trans_le hu.1).ne'))
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hle : ∫ u in Set.Ioc a b, Real.exp (α * u) / u ≤
      ∫ u in Set.Ioc a b, Real.exp (α * a) * u⁻¹ := by
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc (fun u hu => ?_)
    have hu_pos : 0 < u := ha.trans hu.1
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr hu_pos.le)
    nlinarith [hu.1]
  refine hle.trans (le_of_eq ?_)
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha hb]

/-- Elementary lower bound on `Ein(x) = ∫ v in Ioc 0 x, (1 - exp(-v)) / v` for `0 ≤ x`:
since `(1 - exp(-v)) / v ≥ exp(-x)` on `v ∈ (0, x]`, `Ein(x) ≥ x * exp(-x)` (and `≥ 0`). -/
lemma ein_nonneg (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ ∫ v in Set.Ioc (0 : ℝ) x, (1 - Real.exp (-v)) / v := by
  refine setIntegral_nonneg measurableSet_Ioc (fun v hv => ?_)
  have hv0 : 0 < v := hv.1
  have hexp : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact div_nonneg (by linarith) hv0.le

end ElementaryIntegralBounds

end PrimeGap186
