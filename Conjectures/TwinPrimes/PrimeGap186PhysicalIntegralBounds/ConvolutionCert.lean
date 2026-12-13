import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.DickmanBounds

set_option maxHeartbeats 4000000

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators

namespace PrimeGap186

section DFTAlgebra

/-- Fundamental `M`-th root of unity `exp(2πi / M)`. -/
noncomputable def rootOfUnity (M : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))

lemma rootOfUnity_pow (M : ℕ) (k : ℕ) :
    rootOfUnity M ^ k = Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I / (M : ℂ))) := by
  unfold rootOfUnity
  rw [← Complex.exp_nat_mul]

lemma rootOfUnity_zpow (M : ℕ) (k : ℤ) :
    rootOfUnity M ^ k = Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I / (M : ℂ))) := by
  unfold rootOfUnity
  rw [← Complex.exp_int_mul]

lemma rootOfUnity_pow_M {M : ℕ} (hM : 0 < M) :
    rootOfUnity M ^ M = 1 := by
  rw [rootOfUnity_pow]
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have harg : (M : ℂ) * (2 * Real.pi * Complex.I / (M : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hM0]
  rw [harg, Complex.exp_two_pi_mul_I]

lemma rootOfUnity_norm (M : ℕ) : ‖rootOfUnity M‖ = 1 := by
  unfold rootOfUnity
  have harg : 2 * Real.pi * Complex.I / (M : ℂ) = ((2 * Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

lemma rootOfUnity_zpow_eq_one_iff {M : ℕ} (hM : 0 < M) (k : ℤ) :
    rootOfUnity M ^ k = 1 ↔ (M : ℤ) ∣ k := by
  rw [rootOfUnity_zpow, Complex.exp_eq_one_iff]
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hpi0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h1 : ((k : ℂ) / (M : ℂ)) * (2 * Real.pi * Complex.I) =
        (n : ℂ) * (2 * Real.pi * Complex.I) := by
      calc ((k : ℂ) / (M : ℂ)) * (2 * Real.pi * Complex.I)
          = (k : ℂ) * (2 * Real.pi * Complex.I / (M : ℂ)) := by ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
    have h2 : (k : ℂ) / (M : ℂ) = (n : ℂ) := mul_right_cancel₀ hpi0 h1
    rw [div_eq_iff hM0] at h2
    have h3 : (k : ℂ) = (M : ℂ) * (n : ℂ) := by rw [h2, mul_comm]
    exact_mod_cast h3
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    field_simp [hM0]

/-- Discrete orthogonality of `M`-th roots of unity. -/
lemma sum_rootOfUnity_zpow {M : ℕ} (hM : 0 < M) (k : ℤ) :
    ∑ m ∈ Finset.range M, (rootOfUnity M ^ k) ^ m =
      if (M : ℤ) ∣ k then (M : ℂ) else 0 := by
  by_cases hdvd : (M : ℤ) ∣ k
  · simp only [↓reduceIte, hdvd]
    have h1 : rootOfUnity M ^ k = 1 := (rootOfUnity_zpow_eq_one_iff hM k).mpr hdvd
    simp [h1]
  · simp only [↓reduceIte, hdvd]
    have hne : rootOfUnity M ^ k ≠ 1 := fun h => hdvd ((rootOfUnity_zpow_eq_one_iff hM k).mp h)
    rw [geom_sum_eq hne]
    have hpow : (rootOfUnity M ^ k) ^ M = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        rootOfUnity_pow_M hM, one_zpow]
    rw [hpow, sub_self, zero_div]

/-- Generating polynomial of a real sequence `f : ℕ → ℝ` truncated to `Finset.range N`. -/
def genPoly (N : ℕ) (f : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range N, (f j : ℂ) * z ^ j

/-- Truncated sequence zeroed outside `Finset.range N`. -/
def truncSeq (N : ℕ) (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j < N then f j else 0

lemma genPoly_eq_of_support {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) (f : ℕ → ℝ) (z : ℂ) :
    genPoly N₁ f z = genPoly N₂ (truncSeq N₁ f) z := by
  unfold genPoly truncSeq
  rw [← Finset.sum_subset (Finset.range_mono h)]
  · refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    simp only [↓reduceIte, hj]
  · intro j _ hj
    rw [Finset.mem_range] at hj
    simp only [↓reduceIte, hj, Complex.ofReal_zero, zero_mul]

lemma genPoly_mul_eq_discreteConv {N₁ N₂ : ℕ} (f g : ℕ → ℝ) (z : ℂ) :
    genPoly N₁ f z * genPoly N₂ g z =
      genPoly (N₁ + N₂) (discreteConv (truncSeq N₁ f) (truncSeq N₂ g)) z := by
  unfold genPoly discreteConv truncSeq
  rw [Finset.sum_mul_sum]
  have hL : ∑ a ∈ Finset.range N₁, ∑ b ∈ Finset.range N₂, (f a : ℂ) * z ^ a * ((g b : ℂ) * z ^ b) =
      ∑ p ∈ Finset.range N₁ ×ˢ Finset.range N₂, ((f p.1 * g p.2 : ℝ) : ℂ) * z ^ (p.1 + p.2) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    push_cast; rw [pow_add]; ring
  rw [hL]
  have hR : ∑ r ∈ Finset.range (N₁ + N₂),
      ((∑ j ∈ Finset.range (r + 1),
        (if j < N₁ then f j else 0) * (if r - j < N₂ then g (r - j) else 0) : ℝ) : ℂ) * z ^ r =
      ∑ p ∈ (Finset.range (N₁ + N₂)).sigma (fun r => Finset.range (r + 1)),
        (((if p.2 < N₁ then f p.2 else 0) *
          (if p.1 - p.2 < N₂ then g (p.1 - p.2) else 0) : ℝ) : ℂ) * z ^ p.1 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    push_cast
    rw [Finset.sum_mul]
  rw [hR]
  let S := (Finset.range (N₁ + N₂)).sigma (fun r => Finset.range (r + 1))
  let S' := S.filter (fun p => p.2 < N₁ ∧ p.1 - p.2 < N₂)
  have hfilt : ∑ p ∈ S,
      (((if p.2 < N₁ then f p.2 else 0) *
        (if p.1 - p.2 < N₂ then g (p.1 - p.2) else 0) : ℝ) : ℂ) * z ^ p.1 =
      ∑ p ∈ S', ((f p.2 * g (p.1 - p.2) : ℝ) : ℂ) * z ^ p.1 := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun p : (r : ℕ) × ℕ => p.2 < N₁ ∧ p.1 - p.2 < N₂) S)]
    · refine Finset.sum_congr rfl (fun p hp => ?_)
      rw [Finset.mem_filter] at hp
      simp only [↓reduceIte, hp.2.1, ite_eq_left hp.2.2]
    · intro p hp hnot
      rw [Finset.mem_filter] at hnot
      have h0 : ¬ (p.2 < N₁ ∧ p.1 - p.2 < N₂) := fun h => hnot ⟨hp, h⟩
      by_cases h1 : p.2 < N₁
      · have h2 : ¬ (p.1 - p.2 < N₂) := fun h => h0 ⟨h1, h⟩
        simp only [↓reduceIte, h2, mul_zero, Complex.ofReal_zero, zero_mul]
      · simp only [↓reduceIte, h1, zero_mul, Complex.ofReal_zero, zero_mul]
  rw [hfilt]
  refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    simp only [S', S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, hp.1, by omega⟩
  · intro p₁ _ p₂ _ heq
    have h1 : p₁.1 = p₂.1 := congrArg Sigma.snd heq
    have h2 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := congrArg Sigma.fst heq
    exact Prod.ext h1 (by omega)
  · intro q hq
    simp only [S', S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨(q.2, q.1 - q.2), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨hq.2.1, hq.2.2⟩
    · ext
      · dsimp; omega
      · rfl
  · intro p _
    dsimp
    rw [Nat.add_sub_cancel_left]

/-- Product of `d` generating polynomials equals the generating polynomial of `multiConv`. -/
lemma prod_genPoly_eq_multiConv {d N : ℕ} (a : Fin d → ℕ → ℝ) (z : ℂ) :
    (∏ i : Fin d, genPoly N (a i) z) =
      genPoly (d * N + 1) (multiConv (fun i => truncSeq N (a i))) z := by
  induction d with
  | zero =>
      simp [genPoly, multiConv]
  | succ k ih =>
      rw [Fin.prod_univ_succ, ih (fun i => a i.succ)]
      have hmul := genPoly_mul_eq_discreteConv (N₁ := N) (N₂ := k * N + 1)
        (a 0) (multiConv (fun i : Fin k => truncSeq N (a i.succ))) z
      have hsupp : ∀ r, k * N + 1 ≤ r → multiConv (fun i : Fin k => truncSeq N (a i.succ)) r = 0 := by
        intro r hr
        rw [← sum_prod_eq_multiConv]
        refine Finset.sum_eq_zero (fun j _ => ?_)
        split_ifs with hsum
        · by_contra hne
          have hlt : ∀ i : Fin k, (j i).val < N := by
            intro i
            by_contra hge
            have hz : truncSeq N (a i.succ) (j i).val = 0 := by
              unfold truncSeq; simp only [hge, ↓reduceIte]
            exact hne (Finset.prod_eq_zero (Finset.mem_univ i) hz)
          have hsum_le : ∑ i : Fin k, (j i).val ≤ k * N := by
            calc ∑ i : Fin k, (j i).val ≤ ∑ _i : Fin k, N :=
                  Finset.sum_le_sum (fun i _ => (hlt i).le)
              _ = k * N := by simp
          omega
        · rfl
      have htrunc : truncSeq (k * N + 1) (multiConv (fun i : Fin k => truncSeq N (a i.succ))) =
          multiConv (fun i : Fin k => truncSeq N (a i.succ)) := by
        funext r
        by_cases hr : r < k * N + 1
        · unfold truncSeq; simp only [hr, ↓reduceIte]
        · unfold truncSeq; simp only [hr, ↓reduceIte]; exact (hsupp r (not_lt.mp hr)).symm
      rw [htrunc] at hmul
      have hlen : N + (k * N + 1) = (k + 1) * N + 1 := by ring
      rw [hmul, hlen]
      rfl

/-- Exact discrete Fourier inversion identity with explicit aliasing tail. -/
lemma dft_radial_identity {M D : ℕ} (hM : 0 < M) (σ : ℝ)
    {r1 r2 : ℕ} (R c : ℕ → ℝ) :
    ((1 / (M : ℝ)) * (∑ m ∈ Finset.range M,
      (∑ r ∈ Finset.Icc r1 r2,
        (R r : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity M ^ (-(r : ℤ))) ^ m) *
      (∑ n ∈ Finset.range D,
        (c n : ℂ) * Complex.exp ((-(σ : ℂ)) * (n : ℂ)) * (rootOfUnity M ^ (n : ℤ)) ^ m)).re) =
    ∑ r ∈ Finset.Icc r1 r2, R r *
      ∑ n ∈ Finset.range D,
        if (M : ℤ) ∣ ((n : ℤ) - (r : ℤ)) then c n * Real.exp (σ * ((r : ℝ) - (n : ℝ))) else 0 := by
  -- Expand the double sum inside the m-sum and swap the order of summation
  have hcomplex :
      (∑ m ∈ Finset.range M,
        (∑ r ∈ Finset.Icc r1 r2,
          (R r : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity M ^ (-(r : ℤ))) ^ m) *
        (∑ n ∈ Finset.range D,
          (c n : ℂ) * Complex.exp ((-(σ : ℂ)) * (n : ℂ)) * (rootOfUnity M ^ (n : ℤ)) ^ m)) =
      (M : ℂ) * ∑ r ∈ Finset.Icc r1 r2, (R r : ℂ) *
        ∑ n ∈ Finset.range D,
          if (M : ℤ) ∣ ((n : ℤ) - (r : ℤ))
          then (c n : ℂ) * Complex.exp ((σ : ℂ) * ((r : ℂ) - (n : ℂ)))
          else 0 := by
    have h1 : ∀ m ∈ Finset.range M,
        (∑ r ∈ Finset.Icc r1 r2,
          (R r : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity M ^ (-(r : ℤ))) ^ m) *
        (∑ n ∈ Finset.range D,
          (c n : ℂ) * Complex.exp ((-(σ : ℂ)) * (n : ℂ)) * (rootOfUnity M ^ (n : ℤ)) ^ m) =
        ∑ r ∈ Finset.Icc r1 r2, ∑ n ∈ Finset.range D,
          (R r : ℂ) * (c n : ℂ) * Complex.exp ((σ : ℂ) * ((r : ℂ) - (n : ℂ))) *
            (rootOfUnity M ^ ((n : ℤ) - (r : ℤ))) ^ m := by
      intro m _
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun n _ => ?_))
      have hexp : Complex.exp ((σ : ℂ) * (r : ℂ)) * Complex.exp ((-(σ : ℂ)) * (n : ℂ)) =
          Complex.exp ((σ : ℂ) * ((r : ℂ) - (n : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; ring
      have hroot : (rootOfUnity M ^ (-(r : ℤ))) ^ m * (rootOfUnity M ^ (n : ℤ)) ^ m =
          (rootOfUnity M ^ ((n : ℤ) - (r : ℤ))) ^ m := by
        rw [← mul_pow, ← zpow_add₀ (by
          unfold rootOfUnity; exact Complex.exp_ne_zero _)]
        congr 2; omega
      calc (R r : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity M ^ (-(r : ℤ))) ^ m *
            ((c n : ℂ) * Complex.exp ((-(σ : ℂ)) * (n : ℂ)) * (rootOfUnity M ^ (n : ℤ)) ^ m)
          = (R r : ℂ) * (c n : ℂ) *
              (Complex.exp ((σ : ℂ) * (r : ℂ)) * Complex.exp ((-(σ : ℂ)) * (n : ℂ))) *
              ((rootOfUnity M ^ (-(r : ℤ))) ^ m * (rootOfUnity M ^ (n : ℤ)) ^ m) := by ring
        _ = (R r : ℂ) * (c n : ℂ) * Complex.exp ((σ : ℂ) * ((r : ℂ) - (n : ℂ))) *
              (rootOfUnity M ^ ((n : ℤ) - (r : ℤ))) ^ m := by rw [hexp, hroot]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.range M) (t := Finset.range D)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [← Finset.mul_sum, sum_rootOfUnity_zpow hM ((n : ℤ) - (r : ℤ))]
    split_ifs <;> ring
  rw [hcomplex]
  have hreal : ((M : ℂ) * ∑ r ∈ Finset.Icc r1 r2, (R r : ℂ) *
      ∑ n ∈ Finset.range D,
        if (M : ℤ) ∣ ((n : ℤ) - (r : ℤ))
        then (c n : ℂ) * Complex.exp ((σ : ℂ) * ((r : ℂ) - (n : ℂ)))
        else 0) =
      (((M : ℝ) * ∑ r ∈ Finset.Icc r1 r2, R r *
        ∑ n ∈ Finset.range D,
          if (M : ℤ) ∣ ((n : ℤ) - (r : ℤ))
          then c n * Real.exp (σ * ((r : ℝ) - (n : ℝ)))
          else 0 : ℝ) : ℂ) := by
    push_cast
    congr 1
    refine Finset.sum_congr rfl (fun r _ => ?_)
    congr 1
    refine Finset.sum_congr rfl (fun n _ => ?_)
    split_ifs
    · rw [Complex.ofReal_mul, Complex.ofReal_exp]; push_cast; ring
    · simp
  rw [hreal, Complex.ofReal_re]
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp [hM0]

/-- Chernoff aliasing bound: for `0 ≤ c` and `σ' ≤ σ`, the aliasing error in `dft_radial_identity`
is bounded by `(∑ r ∈ Icc r1 r2, |R r| * exp(σ r)) * exp(-(σ - σ') M) * ∑ n ∈ range D, c n * exp(-σ' n)`. -/
lemma dft_aliasing_abs_le {M D : ℕ} (hM : 0 < M) {σ σ' : ℝ} (hσ : σ' ≤ σ)
    {r1 r2 : ℕ} (hr2 : r2 < M) (hD : r2 < D) (R c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) :
    |(∑ r ∈ Finset.Icc r1 r2, R r *
        ∑ n ∈ Finset.range D,
          if (M : ℤ) ∣ ((n : ℤ) - (r : ℤ)) then c n * Real.exp (σ * ((r : ℝ) - (n : ℝ))) else 0) -
      ∑ r ∈ Finset.Icc r1 r2, R r * c r| ≤
      (∑ r ∈ Finset.Icc r1 r2, |R r| * Real.exp (σ * (r : ℝ))) *
        Real.exp (-(σ - σ') * (M : ℝ)) *
        (∑ n ∈ Finset.range D, c n * Real.exp (-σ' * (n : ℝ))) := by
  have hdiff : ∀ r ∈ Finset.Icc r1 r2,
      (∑ n ∈ Finset.range D,
        if (M : ℤ) ∣ ((n : ℤ) - (r : ℤ)) then c n * Real.exp (σ * ((r : ℝ) - (n : ℝ))) else 0) - c r =
      ∑ n ∈ (Finset.range D).erase r,
        if (M : ℤ) ∣ ((n : ℤ) - (r : ℤ)) then c n * Real.exp (σ * ((r : ℝ) - (n : ℝ))) else 0 := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hrD : r ∈ Finset.range D := Finset.mem_range.mpr (lt_of_le_of_lt hr.2 hD)
    rw [← Finset.add_sum_erase _ _ hrD]
    simp
  have hrew : (∑ r ∈ Finset.Icc r1 r2, R r *
        ∑ n ∈ Finset.range D,
          if (M : ℤ) ∣ ((n : ℤ) - (r : ℤ)) then c n * Real.exp (σ * ((r : ℝ) - (n : ℝ))) else 0) -
      ∑ r ∈ Finset.Icc r1 r2, R r * c r =
      ∑ r ∈ Finset.Icc r1 r2, R r *
        ∑ n ∈ (Finset.range D).erase r,
          if (M : ℤ) ∣ ((n : ℤ) - (r : ℤ)) then c n * Real.exp (σ * ((r : ℝ) - (n : ℝ))) else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [← mul_sub, hdiff r hr]
  rw [hrew]
  calc |∑ r ∈ Finset.Icc r1 r2, R r *
          ∑ n ∈ (Finset.range D).erase r,
            if (M : ℤ) ∣ ((n : ℤ) - (r : ℤ)) then c n * Real.exp (σ * ((r : ℝ) - (n : ℝ))) else 0|
      ≤ ∑ r ∈ Finset.Icc r1 r2, |R r *
          ∑ n ∈ (Finset.range D).erase r,
            if (M : ℤ) ∣ ((n : ℤ) - (r : ℤ)) then c n * Real.exp (σ * ((r : ℝ) - (n : ℝ))) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.Icc r1 r2, |R r| *
          (Real.exp (σ * (r : ℝ)) * Real.exp (-(σ - σ') * (M : ℝ)) *
            ∑ n ∈ Finset.range D, c n * Real.exp (-σ' * (n : ℝ))) := by
        refine Finset.sum_le_sum (fun r hr => ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [Finset.mem_Icc] at hr
        have hnn_sum : 0 ≤ ∑ n ∈ (Finset.range D).erase r,
            if (M : ℤ) ∣ ((n : ℤ) - (r : ℤ)) then c n * Real.exp (σ * ((r : ℝ) - (n : ℝ))) else 0 :=
          Finset.sum_nonneg (fun n _ => by split_ifs; exact mul_nonneg (hc n) (Real.exp_pos _).le; rfl)
        rw [abs_of_nonneg hnn_sum, Finset.mul_sum]
        calc ∑ n ∈ (Finset.range D).erase r,
              (if (M : ℤ) ∣ ((n : ℤ) - (r : ℤ)) then c n * Real.exp (σ * ((r : ℝ) - (n : ℝ))) else 0)
            ≤ ∑ n ∈ (Finset.range D).erase r,
              Real.exp (σ * (r : ℝ)) * Real.exp (-(σ - σ') * (M : ℝ)) * (c n * Real.exp (-σ' * (n : ℝ))) := by
              refine Finset.sum_le_sum (fun n hn => ?_)
              split_ifs with hdvd
              · have hne : n ≠ r := (Finset.mem_erase.mp hn).1
                have hrM : r < M := lt_of_le_of_lt hr.2 hr2
                -- Since r < M, n ≠ r, and M ∣ (n - r), we must have n ≥ M
                have hnM : M ≤ n := by
                  rcases hdvd with ⟨k, hk⟩
                  have hMi : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
                  have hri : (r : ℤ) < (M : ℤ) := by exact_mod_cast hrM
                  have hni : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
                  have hk_pos : (1 : ℤ) ≤ k := by
                    by_contra hk_le
                    have hk0 : k ≤ 0 := by omega
                    rcases eq_or_lt_of_le hk0 with rfl | hk_neg
                    · simp at hk
                      exact hne (by omega)
                    · have hmk : (M : ℤ) * k ≤ -(M : ℤ) := by nlinarith
                      linarith
                  have hmk : (M : ℤ) ≤ (M : ℤ) * k := by nlinarith
                  have hle : (M : ℤ) ≤ (n : ℤ) := by linarith
                  exact_mod_cast hle
                have hexp_eq : Real.exp (σ * ((r : ℝ) - (n : ℝ))) =
                    Real.exp (σ * (r : ℝ)) * Real.exp (-(σ - σ') * (n : ℝ)) * Real.exp (-σ' * (n : ℝ)) := by
                  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
                rw [hexp_eq]
                have hmono : Real.exp (-(σ - σ') * (n : ℝ)) ≤ Real.exp (-(σ - σ') * (M : ℝ)) := by
                  refine Real.exp_le_exp.mpr ?_
                  have h1 : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnM
                  nlinarith
                have h1 : c n * (Real.exp (σ * (r : ℝ)) * Real.exp (-(σ - σ') * (n : ℝ)) *
                    Real.exp (-σ' * (n : ℝ))) ≤
                    c n * (Real.exp (σ * (r : ℝ)) * Real.exp (-(σ - σ') * (M : ℝ)) *
                    Real.exp (-σ' * (n : ℝ))) := by
                  refine mul_le_mul_of_nonneg_left ?_ (hc n)
                  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                  exact mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
                linarith
              · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
                  (mul_nonneg (hc n) (Real.exp_pos _).le)
          _ ≤ ∑ n ∈ Finset.range D,
              Real.exp (σ * (r : ℝ)) * Real.exp (-(σ - σ') * (M : ℝ)) * (c n * Real.exp (-σ' * (n : ℝ))) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset r _) (fun n _ _ =>
                mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
                  (mul_nonneg (hc n) (Real.exp_pos _).le))
    _ = (∑ r ∈ Finset.Icc r1 r2, |R r| * Real.exp (σ * (r : ℝ))) *
          Real.exp (-(σ - σ') * (M : ℝ)) *
          (∑ n ∈ Finset.range D, c n * Real.exp (-σ' * (n : ℝ))) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun r _ => by ring)

end DFTAlgebra

section AbelTail

/-- Exact norm identity `‖1 - exp (I * θ)‖ = 2 * sin (θ / 2)` for `0 ≤ θ ≤ 2π`. -/
lemma norm_one_sub_exp_I_mul {θ : ℝ} (h0 : 0 ≤ θ) (h2pi : θ ≤ 2 * Real.pi) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ = 2 * Real.sin (θ / 2) := by
  have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) = Complex.cos θ + Complex.sin θ * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
  have hre : ((1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))).re = 1 - Real.cos θ := by
    rw [h1]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have him : ((1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))).im = -Real.sin θ := by
    rw [h1]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [Complex.norm_def, Complex.normSq_apply, hre, him]
  have htrig : (1 - Real.cos θ) * (1 - Real.cos θ) + -Real.sin θ * -Real.sin θ =
      (2 * Real.sin (θ / 2)) ^ 2 := by
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at h
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hsin : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    nlinarith
  rw [htrig, Real.sqrt_sq (by linarith)]

private lemma sum_Ico_sub_succ {a : ℕ → ℝ} {J K : ℕ} (h : J ≤ K) :
    ∑ j ∈ Finset.Ico J K, (a j - a (j + 1)) = a J - a K := by
  induction K, h using Nat.le_induction with
  | base => simp
  | succ k hjk ih =>
      rw [Finset.sum_Ico_succ_top hjk, ih]
      ring

/-- Abel summation-by-parts bound for a nonnegative antitone sequence weighted by `exp(i j θ)`. -/
lemma norm_sum_antitone_exp_I_le {J N : ℕ} (hJN : J ≤ N) {a : ℕ → ℝ}
    (hnn : ∀ j, J ≤ j → j < N → 0 ≤ a j)
    (hanti : ∀ j, J ≤ j → j + 1 < N → a (j + 1) ≤ a j)
    {θ : ℝ} (h0 : 0 < θ) (h2pi : θ < 2 * Real.pi) :
    ‖∑ j ∈ Finset.Ico J N, (a j : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ))‖ ≤
      if J < N then a J / Real.sin (θ / 2) else 0 := by
  by_cases hlt : J < N
  · simp only [↓reduceIte, hlt]
    set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have hz_norm : ‖z‖ = 1 := by
      have harg : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
      dsimp [z]; rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hsin_pos : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h1z_norm : ‖(1 : ℂ) - z‖ = 2 * Real.sin (θ / 2) :=
      norm_one_sub_exp_I_mul h0.le h2pi.le
    have hexp_pow : ∀ j : ℕ, Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ)) = z ^ j := by
      intro j; dsimp [z]; rw [← Complex.exp_nat_mul]; ring_nf
    simp_rw [hexp_pow]
    set S : ℂ := ∑ j ∈ Finset.Ico J N, (a j : ℂ) * z ^ j
    have htele : ((1 : ℂ) - z) * S =
        (a J : ℂ) * z ^ J - (a (N - 1) : ℂ) * z ^ N +
          ∑ j ∈ Finset.Ico J (N - 1), ((a (j + 1) - a j : ℝ) : ℂ) * z ^ (j + 1) := by
      have hsplit1 : ((1 : ℂ) - z) * S =
          (∑ j ∈ Finset.Ico J N, (a j : ℂ) * z ^ j) -
          (∑ j ∈ Finset.Ico J N, (a j : ℂ) * z ^ (j + 1)) := by
        dsimp [S]
        rw [sub_mul, one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [pow_succ]; ring
      have hN1 : J ≤ N - 1 := Nat.le_sub_one_of_lt hlt
      have hN_eq : N = (N - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_of_lt hlt)).symm
      have hA : ∑ j ∈ Finset.Ico J N, (a j : ℂ) * z ^ j =
          (a J : ℂ) * z ^ J + ∑ j ∈ Finset.Ico J (N - 1), (a (j + 1) : ℂ) * z ^ (j + 1) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
        congr 1
        rw [Finset.sum_Ico_add' (fun j => (a j : ℂ) * z ^ j) J (N - 1) 1]
        have h1 : N - 1 + 1 = N := Nat.sub_add_cancel (Nat.one_le_of_lt hlt)
        rw [h1]
      have hB : ∑ j ∈ Finset.Ico J N, (a j : ℂ) * z ^ (j + 1) =
          (∑ j ∈ Finset.Ico J (N - 1), (a j : ℂ) * z ^ (j + 1)) + (a (N - 1) : ℂ) * z ^ N := by
        conv_lhs => rw [hN_eq]
        rw [Finset.sum_Ico_succ_top hN1, ← hN_eq]
      rw [hsplit1, hA, hB]
      have hdiff : (∑ j ∈ Finset.Ico J (N - 1), (a (j + 1) : ℂ) * z ^ (j + 1)) -
          (∑ j ∈ Finset.Ico J (N - 1), (a j : ℂ) * z ^ (j + 1)) =
          ∑ j ∈ Finset.Ico J (N - 1), ((a (j + 1) - a j : ℝ) : ℂ) * z ^ (j + 1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        push_cast; ring
      linear_combination hdiff
    have hnorm_tele : ‖((1 : ℂ) - z) * S‖ ≤ 2 * a J := by
      rw [htele]
      have htri1 := norm_add_le ((a J : ℂ) * z ^ J - (a (N - 1) : ℂ) * z ^ N)
        (∑ j ∈ Finset.Ico J (N - 1), ((a (j + 1) - a j : ℝ) : ℂ) * z ^ (j + 1))
      have htri2 := norm_sub_le ((a J : ℂ) * z ^ J) ((a (N - 1) : ℂ) * z ^ N)
      have htri3 := norm_sum_le (Finset.Ico J (N - 1))
        (fun j => ((a (j + 1) - a j : ℝ) : ℂ) * z ^ (j + 1))
      have haJ_nn : 0 ≤ a J := hnn J (le_refl _) hlt
      have haN_nn : 0 ≤ a (N - 1) := hnn (N - 1) (Nat.le_sub_one_of_lt hlt) (by omega)
      have hn1 : ‖(a J : ℂ) * z ^ J‖ = a J := by
        rw [norm_mul, norm_pow, hz_norm, one_pow, mul_one, Complex.norm_real,
          Real.norm_of_nonneg haJ_nn]
      have hn2 : ‖(a (N - 1) : ℂ) * z ^ N‖ = a (N - 1) := by
        rw [norm_mul, norm_pow, hz_norm, one_pow, mul_one, Complex.norm_real,
          Real.norm_of_nonneg haN_nn]
      have hsum_eq : ∑ j ∈ Finset.Ico J (N - 1), ‖((a (j + 1) - a j : ℝ) : ℂ) * z ^ (j + 1)‖ =
          a J - a (N - 1) := by
        have hterm : ∀ j ∈ Finset.Ico J (N - 1),
            ‖((a (j + 1) - a j : ℝ) : ℂ) * z ^ (j + 1)‖ = a j - a (j + 1) := by
          intro j hj
          rw [Finset.mem_Ico] at hj
          have hle : a (j + 1) ≤ a j := hanti j hj.1 (by omega)
          rw [norm_mul, norm_pow, hz_norm, one_pow, mul_one, Complex.norm_real,
            Real.norm_of_nonpos (sub_nonpos.mpr hle)]
          ring
        rw [Finset.sum_congr rfl hterm, sum_Ico_sub_succ (Nat.le_sub_one_of_lt hlt)]
      linarith
    rw [norm_mul, h1z_norm] at hnorm_tele
    rw [le_div_iff₀ hsin_pos]
    linarith
  · simp only [↓reduceIte, hlt]
    have hEq : J = N := le_antisymm hJN (not_lt.mp hlt)
    subst hEq
    simp

/-- Split-Abel bound: split `∑ j ∈ range N, a j * exp(i θ j)` at `J ≤ N`, bounding the prefix
by its triangle-inequality sum and the tail by Abel summation by parts. -/
lemma norm_sum_split_abel_le {J N : ℕ} (hJN : J ≤ N) {a : ℕ → ℝ}
    (hnn : ∀ j < N, 0 ≤ a j)
    (hanti : ∀ j, J ≤ j → j + 1 < N → a (j + 1) ≤ a j)
    {θ : ℝ} (h0 : 0 < θ) (h2pi : θ < 2 * Real.pi) :
    ‖∑ j ∈ Finset.range N, (a j : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ))‖ ≤
      (∑ j ∈ Finset.range J, a j) + (if J < N then a J / Real.sin (θ / 2) else 0) := by
  have hsplit : ∑ j ∈ Finset.range N, (a j : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ)) =
      (∑ j ∈ Finset.range J, (a j : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ))) +
      (∑ j ∈ Finset.Ico J N, (a j : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ))) := by
    rw [← Finset.sum_range_add_sum_Ico _ hJN]
  rw [hsplit]
  have htri := norm_add_le
    (∑ j ∈ Finset.range J, (a j : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ)))
    (∑ j ∈ Finset.Ico J N, (a j : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ)))
  have hpref : ‖∑ j ∈ Finset.range J, (a j : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ))‖ ≤
      ∑ j ∈ Finset.range J, a j := by
    calc ‖∑ j ∈ Finset.range J, (a j : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ))‖
        ≤ ∑ j ∈ Finset.range J, ‖(a j : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ))‖ :=
          norm_sum_le _ _
      _ = ∑ j ∈ Finset.range J, a j := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [Finset.mem_range] at hj
          have harg : Complex.I * (θ : ℂ) * (j : ℂ) = ((θ * (j : ℝ) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (hnn j (lt_of_lt_of_le hj hJN))]
  have htail := norm_sum_antitone_exp_I_le hJN (fun j _ hj => hnn j hj) hanti h0 h2pi
  linarith

end AbelTail

section GeomPowSum

/-- Closed-form power-weighted geometric sum `∑ u ∈ range L, u^p * z^u`. -/
def geomPowSum (p L : ℕ) (z : ℂ) : ℂ :=
  ∑ u ∈ Finset.range L, ((u : ℕ) : ℂ) ^ p * z ^ u

lemma geomPowSum_zero {L : ℕ} {z : ℂ} (hz : z ≠ 1) :
    geomPowSum 0 L z = (z ^ L - 1) / (z - 1) := by
  unfold geomPowSum
  simpa using geom_sum_eq hz L

/-- Recurrence for `geomPowSum (p + 1) L z` in terms of lower powers `0..p` when `z ≠ 1`:
`(1 - z) * S_{p+1} = z * ∑ k ≤ p, C(p+1, k) * S_k - L^{p+1} * z^L`. -/
lemma geomPowSum_succ {p L : ℕ} {z : ℂ} (hz : z ≠ 1) :
    geomPowSum (p + 1) L z =
      (∑ k ∈ Finset.range (p + 1), ((Nat.choose (p + 1) k : ℕ) : ℂ) * z * geomPowSum k L z -
        ((L : ℕ) : ℂ) ^ (p + 1) * z ^ L) / (1 - z) := by
  have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz.symm
  rw [eq_div_iff h1z]
  unfold geomPowSum
  -- Key identity: ∑ u ∈ range L, ((u+1)^{p+1} - u^{p+1}) * z^{u+1}
  -- = L^{p+1} * z^L + (1 - z) * S_{p+1} ... wait: let's check sign!
  -- ∑_{u=0}^{L-1} (u+1)^{p+1} z^{u+1} = ∑_{v=1}^L v^{p+1} z^v = S_{p+1} + L^{p+1} z^L (since 0^{p+1} = 0).
  -- ∑_{u=0}^{L-1} u^{p+1} z^{u+1} = z * S_{p+1}.
  -- Subtracting: ∑_{u=0}^{L-1} ((u+1)^{p+1} - u^{p+1}) z^{u+1} = (1 - z) * S_{p+1} + L^{p+1} * z^L!
  have hA : ∑ u ∈ Finset.range L, (((u + 1 : ℕ) : ℂ) ^ (p + 1)) * z ^ (u + 1) =
      (∑ u ∈ Finset.range L, ((u : ℕ) : ℂ) ^ (p + 1) * z ^ u) +
      ((L : ℕ) : ℂ) ^ (p + 1) * z ^ L := by
    have h1 := Finset.sum_range_succ (fun u : ℕ => ((u : ℕ) : ℂ) ^ (p + 1) * z ^ u) L
    have h2 := Finset.sum_range_succ' (fun u : ℕ => ((u : ℕ) : ℂ) ^ (p + 1) * z ^ u) L
    rw [h2] at h1
    simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero p), zero_mul, add_zero] at h1
    exact h1
  have hB : ∑ u ∈ Finset.range L, ((u : ℕ) : ℂ) ^ (p + 1) * z ^ (u + 1) =
      z * ∑ u ∈ Finset.range L, ((u : ℕ) : ℂ) ^ (p + 1) * z ^ u := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [pow_succ]; ring
  have hC : ∑ u ∈ Finset.range L,
      ((((u + 1 : ℕ) : ℂ) ^ (p + 1) - ((u : ℕ) : ℂ) ^ (p + 1)) * z ^ (u + 1)) =
      ∑ k ∈ Finset.range (p + 1),
        ((Nat.choose (p + 1) k : ℕ) : ℂ) * z *
          ∑ u ∈ Finset.range L, ((u : ℕ) : ℂ) ^ k * z ^ u := by
    have hbinom : ∀ u : ℕ,
        (((u + 1 : ℕ) : ℂ) ^ (p + 1) - ((u : ℕ) : ℂ) ^ (p + 1)) * z ^ (u + 1) =
        ∑ k ∈ Finset.range (p + 1),
          ((Nat.choose (p + 1) k : ℕ) : ℂ) * z * (((u : ℕ) : ℂ) ^ k * z ^ u) := by
      intro u
      have hb : (((u + 1 : ℕ) : ℂ) ^ (p + 1)) =
          ∑ k ∈ Finset.range (p + 2),
            ((u : ℕ) : ℂ) ^ k * 1 ^ (p + 1 - k) * ((Nat.choose (p + 1) k : ℕ) : ℂ) := by
        push_cast
        exact add_pow ((u : ℕ) : ℂ) (1 : ℂ) (p + 1)
      rw [Finset.sum_range_succ] at hb
      simp only [Nat.choose_self, Nat.cast_one, one_pow, mul_one] at hb
      have hsub : (((u + 1 : ℕ) : ℂ) ^ (p + 1) - ((u : ℕ) : ℂ) ^ (p + 1)) =
          ∑ k ∈ Finset.range (p + 1),
            ((u : ℕ) : ℂ) ^ k * ((Nat.choose (p + 1) k : ℕ) : ℂ) := by
        rw [hb]; ring_nf
      rw [hsub, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [pow_succ]; ring
    simp_rw [hbinom]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]
  have hsubAB : ∑ u ∈ Finset.range L,
      ((((u + 1 : ℕ) : ℂ) ^ (p + 1) - ((u : ℕ) : ℂ) ^ (p + 1)) * z ^ (u + 1)) =
      (∑ u ∈ Finset.range L, (((u + 1 : ℕ) : ℂ) ^ (p + 1)) * z ^ (u + 1)) -
      (∑ u ∈ Finset.range L, ((u : ℕ) : ℂ) ^ (p + 1) * z ^ (u + 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun u _ => by ring)
  linear_combination hC - hsubAB - hA + hB

/-- Block-polynomial approximation error bound for exponential sums over `Finset.Ico a (a + L)`. -/
lemma norm_block_poly_approx_le {a L P : ℕ} (f : ℕ → ℝ) (c : Fin (P + 1) → ℝ) (ε : ℝ) (z : ℂ)
    (herr : ∀ u < L, |f (a + u) - ∑ p : Fin (P + 1), c p * ((u : ℕ) : ℝ) ^ (p : ℕ)| ≤ ε) :
    ‖(∑ j ∈ Finset.Ico a (a + L), (f j : ℂ) * z ^ j) -
      z ^ a * ∑ p : Fin (P + 1), (c p : ℂ) * geomPowSum p L z‖ ≤
      ε * ∑ u ∈ Finset.range L, ‖z‖ ^ (a + u) := by
  have hshift : ∑ j ∈ Finset.Ico a (a + L), (f j : ℂ) * z ^ j =
      ∑ u ∈ Finset.range L, (f (a + u) : ℂ) * z ^ (a + u) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
  have hpoly : z ^ a * ∑ p : Fin (P + 1), (c p : ℂ) * geomPowSum p L z =
      ∑ u ∈ Finset.range L,
        ((∑ p : Fin (P + 1), c p * ((u : ℕ) : ℝ) ^ (p : ℕ) : ℝ) : ℂ) * z ^ (a + u) := by
    unfold geomPowSum
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [pow_add]; ring
  rw [hshift, hpoly, ← Finset.sum_sub_distrib, Finset.mul_sum]
  calc ‖∑ u ∈ Finset.range L,
          ((f (a + u) : ℂ) * z ^ (a + u) -
            ((∑ p : Fin (P + 1), c p * ((u : ℕ) : ℝ) ^ (p : ℕ) : ℝ) : ℂ) * z ^ (a + u))‖
      ≤ ∑ u ∈ Finset.range L,
          ‖(f (a + u) : ℂ) * z ^ (a + u) -
            ((∑ p : Fin (P + 1), c p * ((u : ℕ) : ℝ) ^ (p : ℕ) : ℝ) : ℂ) * z ^ (a + u)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ u ∈ Finset.range L, ε * ‖z‖ ^ (a + u) := by
        refine Finset.sum_le_sum (fun u hu => ?_)
        rw [Finset.mem_range] at hu
        rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          norm_pow]
        exact mul_le_mul_of_nonneg_right (herr u hu) (pow_nonneg (norm_nonneg z) _)

end GeomPowSum


section IntervalEngine

/-- Fixed-point scale `10^18` for certified real and complex interval arithmetic. -/
def iScale : ℤ := 1000000000000000000

lemma iScale_pos : (0 : ℝ) < (iScale : ℝ) := by
  unfold iScale; norm_num

lemma iScale_int_pos : (0 : ℤ) < iScale := by
  unfold iScale; decide

/-- Ceiling division of `a : ℤ` by `d : ℤ` (for `d > 0`): `⌈a / d⌉ = -((-a) / d)` using floor `ediv`. -/
def intDivFloor (a d : ℤ) : ℤ := a / d

def intDivCeil (a d : ℤ) : ℤ := -((-a) / d)

lemma intDivFloor_le (a : ℤ) {d : ℤ} (hd : 0 < d) :
    ((intDivFloor a d : ℤ) : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  unfold intDivFloor
  have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hd_r]
  have h : a / d * d ≤ a := Int.ediv_mul_le a hd.ne'
  exact_mod_cast h

lemma le_intDivCeil (a : ℤ) {d : ℤ} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ ((intDivCeil a d : ℤ) : ℝ) := by
  unfold intDivCeil
  have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hd_r]
  have h : -a / d * d ≤ -a := Int.ediv_mul_le (-a) hd.ne'
  have h2 : a ≤ -((-a) / d) * d := by linarith
  exact_mod_cast h2

/-- Certified real interval `[lo / iScale, hi / iScale]`. -/
structure IBox where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq

/-- Membership predicate `x ∈ [b.lo / iScale, b.hi / iScale]`. -/
def IBox.mem (x : ℝ) (b : IBox) : Prop :=
  (b.lo : ℝ) / (iScale : ℝ) ≤ x ∧ x ≤ (b.hi : ℝ) / (iScale : ℝ)

def IBox.ofInt (n : ℤ) : IBox := ⟨n * iScale, n * iScale⟩

lemma IBox.mem_ofInt (n : ℤ) : (IBox.ofInt n).mem (n : ℝ) := by
  unfold IBox.mem IBox.ofInt
  have hs : (iScale : ℝ) ≠ 0 := iScale_pos.ne'
  push_cast
  rw [mul_div_cancel_right₀ _ hs]
  exact ⟨le_refl _, le_refl _⟩

def IBox.ofRat (num den : ℤ) : IBox :=
  ⟨intDivFloor (num * iScale) den, intDivCeil (num * iScale) den⟩

lemma IBox.mem_ofRat (num : ℤ) {den : ℤ} (hden : 0 < den) :
    (IBox.ofRat num den).mem ((num : ℝ) / (den : ℝ)) := by
  unfold IBox.mem IBox.ofRat
  have hs : (0 : ℝ) < (iScale : ℝ) := iScale_pos
  have hd : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  constructor
  · rw [div_le_iff₀ hs]
    have h := intDivFloor_le (num * iScale) hden
    push_cast at h
    calc ((intDivFloor (num * iScale) den : ℤ) : ℝ)
        ≤ (num : ℝ) * (iScale : ℝ) / (den : ℝ) := h
      _ = (num : ℝ) / (den : ℝ) * (iScale : ℝ) := by ring
  · rw [le_div_iff₀ hs]
    have h := le_intDivCeil (num * iScale) hden
    push_cast at h
    calc (num : ℝ) / (den : ℝ) * (iScale : ℝ)
        = (num : ℝ) * (iScale : ℝ) / (den : ℝ) := by ring
      _ ≤ ((intDivCeil (num * iScale) den : ℤ) : ℝ) := h

def IBox.add (a b : IBox) : IBox := ⟨a.lo + b.lo, a.hi + b.hi⟩

lemma IBox.mem_add {x y : ℝ} {a b : IBox} (hx : a.mem x) (hy : b.mem y) :
    (a.add b).mem (x + y) := by
  unfold IBox.mem IBox.add at *
  push_cast
  rw [add_div, add_div]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

def IBox.neg (a : IBox) : IBox := ⟨-a.hi, -a.lo⟩

lemma IBox.mem_neg {x : ℝ} {a : IBox} (hx : a.mem x) :
    a.neg.mem (-x) := by
  unfold IBox.mem IBox.neg at *
  push_cast
  rw [neg_div, neg_div]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

def IBox.sub (a b : IBox) : IBox := a.add b.neg

lemma IBox.mem_sub {x y : ℝ} {a b : IBox} (hx : a.mem x) (hy : b.mem y) :
    (a.sub b).mem (x - y) := by
  rw [sub_eq_add_neg]
  exact IBox.mem_add hx (IBox.mem_neg hy)

def IBox.mul (a b : IBox) : IBox :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  let mn := min (min p1 p2) (min p3 p4)
  let mx := max (max p1 p2) (max p3 p4)
  ⟨intDivFloor mn iScale, intDivCeil mx iScale⟩

private lemma mul_mem_corners {x y a1 a2 b1 b2 : ℝ}
    (hx1 : a1 ≤ x) (hx2 : x ≤ a2) (hy1 : b1 ≤ y) (hy2 : y ≤ b2) :
    min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ x * y ∧
    x * y ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
  have hx_lo : min (x * b1) (x * b2) ≤ x * y := by
    by_cases h : 0 ≤ x
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy1 h)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy2 (le_of_not_ge h))
  have hx_hi : x * y ≤ max (x * b1) (x * b2) := by
    by_cases h : 0 ≤ x
    · exact le_trans (mul_le_mul_of_nonneg_left hy2 h) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left hy1 (le_of_not_ge h)) (le_max_left _ _)
  have hb1_lo : min (a1 * b1) (a2 * b1) ≤ x * b1 := by
    by_cases h : 0 ≤ b1
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx1 h)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx2 (le_of_not_ge h))
  have hb2_lo : min (a1 * b2) (a2 * b2) ≤ x * b2 := by
    by_cases h : 0 ≤ b2
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx1 h)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx2 (le_of_not_ge h))
  have hb1_hi : x * b1 ≤ max (a1 * b1) (a2 * b1) := by
    by_cases h : 0 ≤ b1
    · exact le_trans (mul_le_mul_of_nonneg_right hx2 h) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_right hx1 (le_of_not_ge h)) (le_max_left _ _)
  have hb2_hi : x * b2 ≤ max (a1 * b2) (a2 * b2) := by
    by_cases h : 0 ≤ b2
    · exact le_trans (mul_le_mul_of_nonneg_right hx2 h) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_right hx1 (le_of_not_ge h)) (le_max_left _ _)
  constructor
  · exact le_trans (le_min (le_min (le_trans (min_le_left _ _) (min_le_left _ _))
      (le_trans (min_le_right _ _) (min_le_left _ _)))
      (le_min (le_trans (min_le_left _ _) (min_le_right _ _))
      (le_trans (min_le_right _ _) (min_le_right _ _))))
      (le_trans (min_le_min hb1_lo hb2_lo) hx_lo)
  · exact le_trans hx_hi (le_trans (max_le_max hb1_hi hb2_hi)
      (max_le (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_left _ _) (le_max_right _ _)))
      (max_le (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _)))))

lemma IBox.mem_mul {x y : ℝ} {a b : IBox} (hx : a.mem x) (hy : b.mem y) :
    (a.mul b).mem (x * y) := by
  unfold IBox.mem IBox.mul at *
  have hs : (0 : ℝ) < (iScale : ℝ) := iScale_pos
  have hc := mul_mem_corners hx.1 hx.2 hy.1 hy.2
  have hcast_min : ((min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) : ℤ) : ℝ) /
      ((iScale : ℝ) * (iScale : ℝ)) =
      min (min ((a.lo : ℝ) / iScale * ((b.lo : ℝ) / iScale)) ((a.lo : ℝ) / iScale * ((b.hi : ℝ) / iScale)))
          (min ((a.hi : ℝ) / iScale * ((b.lo : ℝ) / iScale)) ((a.hi : ℝ) / iScale * ((b.hi : ℝ) / iScale))) := by
    have hinv : 0 ≤ ((iScale : ℝ) * (iScale : ℝ))⁻¹ := inv_nonneg.mpr (mul_nonneg hs.le hs.le)
    simp only [Int.cast_min, Int.cast_mul, div_eq_mul_inv, min_mul_of_nonneg _ _ hinv]
    congr 1 <;> congr 1 <;> ring
  have hcast_max : ((max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) : ℤ) : ℝ) /
      ((iScale : ℝ) * (iScale : ℝ)) =
      max (max ((a.lo : ℝ) / iScale * ((b.lo : ℝ) / iScale)) ((a.lo : ℝ) / iScale * ((b.hi : ℝ) / iScale)))
          (max ((a.hi : ℝ) / iScale * ((b.lo : ℝ) / iScale)) ((a.hi : ℝ) / iScale * ((b.hi : ℝ) / iScale))) := by
    have hinv : 0 ≤ ((iScale : ℝ) * (iScale : ℝ))⁻¹ := inv_nonneg.mpr (mul_nonneg hs.le hs.le)
    simp only [Int.cast_max, Int.cast_mul, div_eq_mul_inv, max_mul_of_nonneg _ _ hinv]
    congr 1 <;> congr 1 <;> ring
  constructor
  · have hfl := intDivFloor_le (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))) iScale_int_pos
    have hfl' := div_le_div_of_nonneg_right hfl hs.le
    rw [div_div, hcast_min] at hfl'
    exact hfl'.trans hc.1
  · have hcl := le_intDivCeil (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))) iScale_int_pos
    have hcl' := div_le_div_of_nonneg_right hcl hs.le
    rw [div_div, hcast_max] at hcl'
    exact hc.2.trans hcl'

def IBox.invPos (a : IBox) : IBox :=
  ⟨intDivFloor (iScale * iScale) a.hi, intDivCeil (iScale * iScale) a.lo⟩

lemma IBox.mem_invPos {x : ℝ} {a : IBox} (hx : a.mem x) (hpos : 0 < a.lo) :
    a.invPos.mem x⁻¹ := by
  unfold IBox.mem IBox.invPos at *
  have hs : (0 : ℝ) < (iScale : ℝ) := iScale_pos
  have halo : (0 : ℝ) < (a.lo : ℝ) := by exact_mod_cast hpos
  have hxpos : 0 < x := lt_of_lt_of_le (div_pos halo hs) hx.1
  have hahi : (0 : ℝ) < (a.hi : ℝ) := by
    have : (a.lo : ℝ) / (iScale : ℝ) ≤ (a.hi : ℝ) / (iScale : ℝ) := hx.1.trans hx.2
    have hle : (a.lo : ℝ) ≤ (a.hi : ℝ) := (div_le_div_iff_of_pos_right hs).mp this
    linarith
  have hahi_int : (0 : ℤ) < a.hi := by exact_mod_cast hahi
  constructor
  · have hfl := intDivFloor_le (iScale * iScale) hahi_int
    have hfl' := div_le_div_of_nonneg_right hfl hs.le
    have hsimp : ((iScale * iScale : ℤ) : ℝ) / (a.hi : ℝ) / (iScale : ℝ) = ((a.hi : ℝ) / (iScale : ℝ))⁻¹ := by
      push_cast; field_simp [hs.ne', hahi.ne']
    rw [hsimp] at hfl'
    exact hfl'.trans ((inv_le_inv₀ (div_pos hahi hs) hxpos).mpr hx.2)
  · have hcl := le_intDivCeil (iScale * iScale) hpos
    have hcl' := div_le_div_of_nonneg_right hcl hs.le
    have hsimp : ((iScale * iScale : ℤ) : ℝ) / (a.lo : ℝ) / (iScale : ℝ) = ((a.lo : ℝ) / (iScale : ℝ))⁻¹ := by
      push_cast; field_simp [hs.ne', halo.ne']
    rw [hsimp] at hcl'
    exact ((inv_le_inv₀ hxpos (div_pos halo hs)).mpr hx.1).trans hcl'

def IBox.divPos (a b : IBox) : IBox := a.mul b.invPos

lemma IBox.mem_divPos {x y : ℝ} {a b : IBox} (hx : a.mem x) (hy : b.mem y) (hpos : 0 < b.lo) :
    (a.divPos b).mem (x / y) := by
  rw [div_eq_mul_inv]
  exact IBox.mem_mul hx (IBox.mem_invPos hy hpos)

/-- Certified complex rectangle `re + I * im`. -/
structure CBox where
  re : IBox
  im : IBox
  deriving DecidableEq

def CBox.mem (z : ℂ) (b : CBox) : Prop :=
  b.re.mem z.re ∧ b.im.mem z.im

def CBox.ofIBox (a : IBox) : CBox := ⟨a, IBox.ofInt 0⟩

lemma CBox.mem_ofIBox {x : ℝ} {a : IBox} (hx : a.mem x) :
    (CBox.ofIBox a).mem (x : ℂ) :=
  ⟨by simpa [CBox.ofIBox] using hx, by simpa [CBox.ofIBox] using IBox.mem_ofInt 0⟩

def CBox.add (a b : CBox) : CBox := ⟨a.re.add b.re, a.im.add b.im⟩

lemma CBox.mem_add {z w : ℂ} {a b : CBox} (hz : a.mem z) (hw : b.mem w) :
    (a.add b).mem (z + w) :=
  ⟨IBox.mem_add hz.1 hw.1, IBox.mem_add hz.2 hw.2⟩

def CBox.sub (a b : CBox) : CBox := ⟨a.re.sub b.re, a.im.sub b.im⟩

lemma CBox.mem_sub {z w : ℂ} {a b : CBox} (hz : a.mem z) (hw : b.mem w) :
    (a.sub b).mem (z - w) :=
  ⟨IBox.mem_sub hz.1 hw.1, IBox.mem_sub hz.2 hw.2⟩

def CBox.mul (a b : CBox) : CBox :=
  ⟨(a.re.mul b.re).sub (a.im.mul b.im), (a.re.mul b.im).add (a.im.mul b.re)⟩

lemma CBox.mem_mul {z w : ℂ} {a b : CBox} (hz : a.mem z) (hw : b.mem w) :
    (a.mul b).mem (z * w) :=
  ⟨IBox.mem_sub (IBox.mem_mul hz.1 hw.1) (IBox.mem_mul hz.2 hw.2),
   IBox.mem_add (IBox.mem_mul hz.1 hw.2) (IBox.mem_mul hz.2 hw.1)⟩

def CBox.pow (a : CBox) : ℕ → CBox
  | 0 => CBox.ofIBox (IBox.ofInt 1)
  | n + 1 =>
      if (n + 1) % 2 = 0 then
        let h := CBox.pow a ((n + 1) / 2)
        h.mul h
      else
        a.mul (CBox.pow a n)

lemma CBox.mem_pow {z : ℂ} {a : CBox} (hz : a.mem z) (n : ℕ) :
    (a.pow n).mem (z ^ n) := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
      cases k with
      | zero =>
          simpa [CBox.pow] using CBox.mem_ofIBox (IBox.mem_ofInt 1)
      | succ m =>
          unfold CBox.pow
          split_ifs with heven
          · have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
            have hhalf := ih ((m + 1) / 2) hlt
            have hmul := CBox.mem_mul hhalf hhalf
            have hpow : z ^ ((m + 1) / 2) * z ^ ((m + 1) / 2) = z ^ (m + 1) := by
              rw [← pow_add]
              congr 1
              omega
            rwa [hpow] at hmul
          · have hprev := ih m (Nat.lt_succ_self m)
            have hmul := CBox.mem_mul hz hprev
            rwa [← pow_succ'] at hmul

def CBox.inv (a : CBox) : CBox :=
  let ns := (a.re.mul a.re).add (a.im.mul a.im)
  ⟨a.re.divPos ns, a.im.neg.divPos ns⟩

lemma CBox.mem_inv {z : ℂ} {a : CBox} (hz : a.mem z)
    (hpos : 0 < ((a.re.mul a.re).add (a.im.mul a.im)).lo) :
    a.inv.mem z⁻¹ := by
  have hns : ((a.re.mul a.re).add (a.im.mul a.im)).mem (Complex.normSq z) := by
    rw [Complex.normSq_apply]
    exact IBox.mem_add (IBox.mem_mul hz.1 hz.1) (IBox.mem_mul hz.2 hz.2)
  refine ⟨?_, ?_⟩
  · rw [Complex.inv_re]
    exact IBox.mem_divPos hz.1 hns hpos
  · rw [Complex.inv_im]
    exact IBox.mem_divPos (IBox.mem_neg hz.2) hns hpos

def CBox.div (a b : CBox) : CBox := a.mul b.inv

lemma CBox.mem_div {z w : ℂ} {a b : CBox} (hz : a.mem z) (hw : b.mem w)
    (hpos : 0 < ((b.re.mul b.re).add (b.im.mul b.im)).lo) :
    (a.div b).mem (z / w) := by
  rw [div_eq_mul_inv]
  exact CBox.mem_mul hz (CBox.mem_inv hw hpos)

end IntervalEngine


section ElementaryEnclosures

/-- Certified enclosure of `Real.pi` at scale `10^18`. -/
def IBox.pi : IBox := ⟨3141592653589793238, 3141592653589793239⟩

lemma IBox.mem_pi : IBox.pi.mem Real.pi := by
  unfold IBox.mem IBox.pi iScale
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

/-- Widen an `IBox` symmetrically by `eps` scaled units (`eps / iScale`). -/
def IBox.widen (a : IBox) (eps : ℤ) : IBox := ⟨a.lo - eps, a.hi + eps⟩

lemma IBox.mem_widen {x y : ℝ} {a : IBox} {eps : ℤ}
    (hy : a.mem y) (hdist : |x - y| ≤ (eps : ℝ) / (iScale : ℝ)) :
    (a.widen eps).mem x := by
  unfold IBox.mem IBox.widen at *
  rw [abs_le] at hdist
  push_cast
  rw [sub_div, add_div]
  constructor <;> linarith [hy.1, hy.2, hdist.1, hdist.2]

/-- Binary exponentiation for `IBox`. -/
def IBox.pow (a : IBox) : ℕ → IBox
  | 0 => IBox.ofInt 1
  | n + 1 =>
      if (n + 1) % 2 = 0 then
        let h := IBox.pow a ((n + 1) / 2)
        h.mul h
      else
        a.mul (IBox.pow a n)

lemma IBox.mem_pow {x : ℝ} {a : IBox} (hx : a.mem x) (n : ℕ) :
    (a.pow n).mem (x ^ n) := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
      cases k with
      | zero => simpa [IBox.pow] using IBox.mem_ofInt 1
      | succ m =>
          unfold IBox.pow
          split_ifs with heven
          · have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
            have hhalf := ih ((m + 1) / 2) hlt
            have hmul := IBox.mem_mul hhalf hhalf
            have hpow : x ^ ((m + 1) / 2) * x ^ ((m + 1) / 2) = x ^ (m + 1) := by
              rw [← pow_add]; congr 1; omega
            rwa [hpow] at hmul
          · have hprev := ih m (Nat.lt_succ_self m)
            have hmul := IBox.mem_mul hx hprev
            rwa [← pow_succ'] at hmul

/-- Degree-6 Taylor polynomial for `exp x` on `|x| ≤ 1/1000`, accurate to `< 10^-21` (1 scaled unit). -/
def IBox.expTiny (a : IBox) : IBox :=
  let a2 := a.mul a
  let a3 := a2.mul a
  let a4 := a2.mul a2
  let a5 := a4.mul a
  let a6 := a4.mul a2
  let s := (((((IBox.ofInt 1).add a).add (a2.mul (IBox.ofRat 1 2))).add
    (a3.mul (IBox.ofRat 1 6))).add (a4.mul (IBox.ofRat 1 24))).add
    ((a5.mul (IBox.ofRat 1 120)).add (a6.mul (IBox.ofRat 1 720)))
  s.widen 1

lemma IBox.mem_expTiny {x : ℝ} {a : IBox} (hx : a.mem x) (hsmall : |x| ≤ 1 / 1000) :
    a.expTiny.mem (Real.exp x) := by
  have hx1 : |x| ≤ 1 := hsmall.trans (by norm_num)
  have hbd := Real.exp_bound hx1 (n := 7) (by decide)
  have hsum : ∑ m ∈ Finset.range 7, x ^ m / (m.factorial : ℝ) =
      1 + x + x ^ 2 * (1 / 2) + x ^ 3 * (1 / 6) + x ^ 4 * (1 / 24) +
        (x ^ 5 * (1 / 120) + x ^ 6 * (1 / 720)) := by
    simp [Finset.sum_range_succ, Nat.factorial]
    ring
  have herr : |x| ^ 7 * ((8 : ℝ) / ((Nat.factorial 7 : ℝ) * 7)) ≤ (1 : ℝ) / (iScale : ℝ) := by
    have hpow : |x| ^ 7 ≤ (1 / 1000 : ℝ) ^ 7 := pow_le_pow_left₀ (abs_nonneg x) hsmall 7
    have hconst : (1 / 1000 : ℝ) ^ 7 * ((8 : ℝ) / ((Nat.factorial 7 : ℝ) * 7)) ≤ (1 : ℝ) / (iScale : ℝ) := by
      unfold iScale; norm_num [Nat.factorial]
    have hc_nn : (0 : ℝ) ≤ (8 : ℝ) / ((Nat.factorial 7 : ℝ) * 7) := by positivity
    exact (mul_le_mul_of_nonneg_right hpow hc_nn).trans hconst
  have hdist : |Real.exp x - (1 + x + x ^ 2 * (1 / 2) + x ^ 3 * (1 / 6) + x ^ 4 * (1 / 24) +
      (x ^ 5 * (1 / 120) + x ^ 6 * (1 / 720)))| ≤ ((1 : ℤ) : ℝ) / (iScale : ℝ) := by
    rw [← hsum]
    simpa [Nat.succ_eq_add_one] using hbd.trans herr
  have hpoly : ((((((IBox.ofInt 1).add a).add ((a.mul a).mul (IBox.ofRat 1 2))).add
      (((a.mul a).mul a).mul (IBox.ofRat 1 6))).add (((a.mul a).mul (a.mul a)).mul (IBox.ofRat 1 24))).add
      (((((a.mul a).mul (a.mul a)).mul a).mul (IBox.ofRat 1 120)).add
        ((((a.mul a).mul (a.mul a)).mul (a.mul a)).mul (IBox.ofRat 1 720)))).mem
      (1 + x + x ^ 2 * (1 / 2) + x ^ 3 * (1 / 6) + x ^ 4 * (1 / 24) +
        (x ^ 5 * (1 / 120) + x ^ 6 * (1 / 720))) := by
    have h2 : (a.mul a).mem (x ^ 2) := by rw [sq]; exact IBox.mem_mul hx hx
    have h3 : ((a.mul a).mul a).mem (x ^ 3) := by rw [pow_succ]; exact IBox.mem_mul h2 hx
    have h4 : ((a.mul a).mul (a.mul a)).mem (x ^ 4) := by
      have : x ^ 4 = x ^ 2 * x ^ 2 := by ring
      rw [this]; exact IBox.mem_mul h2 h2
    have h5 : (((a.mul a).mul (a.mul a)).mul a).mem (x ^ 5) := by rw [pow_succ]; exact IBox.mem_mul h4 hx
    have h6 : (((a.mul a).mul (a.mul a)).mul (a.mul a)).mem (x ^ 6) := by
      have : x ^ 6 = x ^ 4 * x ^ 2 := by ring
      rw [this]; exact IBox.mem_mul h4 h2
    refine IBox.mem_add (IBox.mem_add (IBox.mem_add (IBox.mem_add (IBox.mem_add
      (by simpa using IBox.mem_ofInt 1) hx)
      (IBox.mem_mul h2 (by simpa using IBox.mem_ofRat 1 (den := 2) (by decide))))
      (IBox.mem_mul h3 (by simpa using IBox.mem_ofRat 1 (den := 6) (by decide))))
      (IBox.mem_mul h4 (by simpa using IBox.mem_ofRat 1 (den := 24) (by decide))))
      (IBox.mem_add
        (IBox.mem_mul h5 (by simpa using IBox.mem_ofRat 1 (den := 120) (by decide)))
        (IBox.mem_mul h6 (by simpa using IBox.mem_ofRat 1 (den := 720) (by decide))))
  exact IBox.mem_widen hpoly hdist

/-- Elementary Taylor remainder bounds for `cos` and `sin` on `0 ≤ x`. -/
lemma cos_taylor4_bound {x : ℝ} (hx : 0 ≤ x) :
    |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)| ≤ x ^ 6 / 720 := by
  have hcos1 : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := fun t _ => Real.one_sub_sq_div_two_le_cos
  have hsin2 : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 / 6 ≤ Real.sin t := by
    intro t ht
    have h := intervalIntegral.integral_mono_on ht
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 t)
      (Continuous.intervalIntegrable (μ := volume) Real.continuous_cos 0 t)
      (fun u hu => hcos1 u hu.1)
    rw [intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (μ := volume) continuous_const 0 t)
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 t),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
      intervalIntegral.integral_div, integral_pow, integral_cos, Real.sin_zero, sub_zero] at h
    norm_num at h; linarith
  have hcos2 : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
    intro t ht
    have h := intervalIntegral.integral_mono_on ht
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 t)
      (Continuous.intervalIntegrable (μ := volume) Real.continuous_sin 0 t)
      (fun u hu => hsin2 u hu.1)
    rw [intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (μ := volume) continuous_id' 0 t)
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 t),
      integral_id, intervalIntegral.integral_div, integral_pow, integral_sin, Real.cos_zero] at h
    norm_num at h; linarith
  have hsin3 : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
    intro t ht
    have h := intervalIntegral.integral_mono_on ht
      (Continuous.intervalIntegrable (μ := volume) Real.continuous_cos 0 t)
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 t)
      (fun u hu => hcos2 u hu.1)
    rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 t)
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 t),
      intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (μ := volume) continuous_const 0 t)
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 t),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
      intervalIntegral.integral_div, intervalIntegral.integral_div,
      integral_pow, integral_pow, integral_cos, Real.sin_zero, sub_zero] at h
    norm_num at h; linarith
  have hcos3 : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
    have h := intervalIntegral.integral_mono_on hx
      (Continuous.intervalIntegrable (μ := volume) Real.continuous_sin 0 x)
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 x)
      (fun u hu => hsin3 u hu.1)
    rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 x)
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 x),
      intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (μ := volume) continuous_id' 0 x)
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 x),
      integral_id, intervalIntegral.integral_div, intervalIntegral.integral_div,
      integral_pow, integral_pow, integral_sin, Real.cos_zero] at h
    norm_num at h; linarith
  rw [abs_le]
  have hup := hcos2 x hx
  have hnn : 0 ≤ x ^ 6 / 720 := by positivity
  constructor <;> linarith

lemma sin_taylor5_bound {x : ℝ} (hx : 0 ≤ x) :
    |Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120)| ≤ x ^ 7 / 5040 := by
  have hlo : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := by
    intro t ht; have h := (abs_le.mp (cos_taylor4_bound ht)).1; linarith
  have hhi : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
    intro t ht
    have h1 : ∀ u : ℝ, 0 ≤ u → u - u ^ 3 / 6 ≤ Real.sin u := by
      intro u hu
      have hi := intervalIntegral.integral_mono_on hu
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 u)
        (Continuous.intervalIntegrable (μ := volume) Real.continuous_cos 0 u)
        (fun s _ => Real.one_sub_sq_div_two_le_cos)
      rw [intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (μ := volume) continuous_const 0 u)
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 u),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
        intervalIntegral.integral_div, integral_pow, integral_cos, Real.sin_zero, sub_zero] at hi
      norm_num at hi; linarith
    have hi := intervalIntegral.integral_mono_on ht
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 t)
      (Continuous.intervalIntegrable (μ := volume) Real.continuous_sin 0 t)
      (fun u hu => h1 u hu.1)
    rw [intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (μ := volume) continuous_id' 0 t)
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 t),
      integral_id, intervalIntegral.integral_div, integral_pow, integral_sin, Real.cos_zero] at hi
    norm_num at hi; linarith
  have hint_lo := intervalIntegral.integral_mono_on hx
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 x)
    (Continuous.intervalIntegrable (μ := volume) Real.continuous_cos 0 x)
    (fun t ht => hlo t ht.1)
  have hint_hi := intervalIntegral.integral_mono_on hx
    (Continuous.intervalIntegrable (μ := volume) Real.continuous_cos 0 x)
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 x)
    (fun t ht => hhi t ht.1)
  rw [intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 x)
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 x),
    intervalIntegral.integral_add
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 x)
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 x),
    intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (μ := volume) continuous_const 0 x)
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 x),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
    intervalIntegral.integral_div, intervalIntegral.integral_div, intervalIntegral.integral_div,
    integral_pow, integral_pow, integral_pow, integral_cos, Real.sin_zero, sub_zero] at hint_lo
  rw [intervalIntegral.integral_add
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 x)
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 x),
    intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (μ := volume) continuous_const 0 x)
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 x),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    integral_pow, integral_pow, integral_cos, Real.sin_zero, sub_zero] at hint_hi
  norm_num at hint_lo hint_hi
  rw [abs_le]
  have hnn : 0 ≤ x ^ 7 / 5040 := by positivity
  constructor <;> linarith

/-- Exact algebraic geometric-series expansion of `1 / (1 + x)` for `x ≠ -1`. -/
lemma inv_one_add_eq_geom_sum {x : ℝ} (hx : 1 + x ≠ 0) (P : ℕ) :
    (1 + x)⁻¹ = (∑ k ∈ Finset.range (P + 1), (-x) ^ k) + (-x) ^ (P + 1) / (1 + x) := by
  have hgeom : (∑ k ∈ Finset.range (P + 1), (-x) ^ k) * (1 + x) = 1 - (-x) ^ (P + 1) := by
    have h := geom_sum_mul_neg (-x) (P + 1)
    have h1 : 1 - (-x) = 1 + x := by ring
    rw [h1] at h
    exact h
  field_simp [hx]
  linarith

/-- Exact Taylor expansion of `Real.log (1 + x)` for `|x| < 1`. -/
lemma log_one_add_sub_taylor_abs_le {x : ℝ} (hx : |x| < 1) (P : ℕ) :
    |Real.log (1 + x) - ∑ k ∈ Finset.range (P + 1), (-1 : ℝ) ^ k * x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)| ≤
      |x| ^ (P + 2) / (((P + 2 : ℕ) : ℝ) * (1 - |x|)) := by
  have hpos : ∀ t ∈ Set.uIcc (0 : ℝ) x, 0 < 1 + t := by
    intro t ht
    rw [Set.mem_uIcc] at ht
    have hlt := abs_lt.mp hx
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hlog : Real.log (1 + x) = ∫ t in (0 : ℝ)..x, (1 + t)⁻¹ := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun u => Real.log (1 + u)) (1 + t)⁻¹ t := by
      intro t ht
      have h1 := ((hasDerivAt_id' t).const_add (1 : ℝ)).log (hpos t ht).ne'
      rw [one_div] at h1
      exact h1
    have hc : ContinuousOn (fun t : ℝ => (1 + t)⁻¹) (Set.uIcc (0 : ℝ) x) :=
      ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) (fun t ht => (hpos t ht).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable, add_zero, Real.log_one, sub_zero]
  have hpoly : ∀ n : ℕ, ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (k + 1) / ((k + 1 : ℕ) : ℝ) =
      ∫ t in (0 : ℝ)..x, ∑ k ∈ Finset.range n, (-t) ^ k := by
    intro n; induction n with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, intervalIntegral.integral_zero]
    | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have hterm : (-1 : ℝ) ^ m * x ^ (m + 1) / ((m + 1 : ℕ) : ℝ) =
            ∫ t in (0 : ℝ)..x, (-t) ^ m := by
          have hneg : ∀ t : ℝ, (-t) ^ m = (-1 : ℝ) ^ m * t ^ m := fun t => by
            rw [neg_eq_neg_one_mul, mul_pow]
          rw [show (fun t : ℝ => (-t) ^ m) = (fun t : ℝ => (-1 : ℝ) ^ m * t ^ m) from funext hneg,
            intervalIntegral.integral_const_mul, integral_pow]
          rw [zero_pow (Nat.succ_ne_zero m), sub_zero, mul_div_assoc]; push_cast; rfl
        rw [hterm, ← intervalIntegral.integral_add
          (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 x)
          (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 x)]
        refine intervalIntegral.integral_congr (fun t _ => ?_)
        rw [Finset.sum_range_succ]
  have hrem : Real.log (1 + x) -
      ∑ k ∈ Finset.range (P + 1), (-1 : ℝ) ^ k * x ^ (k + 1) / ((k + 1 : ℕ) : ℝ) =
      ∫ t in (0 : ℝ)..x, (-t) ^ (P + 1) / (1 + t) := by
    rw [hlog, hpoly (P + 1), ← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr (fun t ht => ?_)
      have heq := inv_one_add_eq_geom_sum (hpos t ht).ne' P
      linarith
    · exact (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id)
        (fun t ht => (hpos t ht).ne')).intervalIntegrable
    · exact Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 x
  rw [hrem]
  have h1mx : 0 < 1 - |x| := by linarith
  by_cases hx0 : 0 ≤ x
  · have hbd : ∀ t ∈ Set.Ioc (0 : ℝ) x, ‖(-t) ^ (P + 1) / (1 + t)‖ ≤ t ^ (P + 1) / (1 - |x|) := by
      intro t ht
      have ht_cc : t ∈ Set.uIcc (0 : ℝ) x := by rw [Set.uIcc_of_le hx0]; exact ⟨ht.1.le, ht.2⟩
      have hden : 1 - |x| ≤ 1 + t := by linarith [ht.1, abs_nonneg x]
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_pos ht.1, abs_of_pos (hpos t ht_cc)]
      exact div_le_div_of_nonneg_left (pow_nonneg ht.1.le _) h1mx hden
    have hint := intervalIntegral.norm_integral_le_of_norm_le hx0
      (Filter.Eventually.of_forall hbd)
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 x)
    rw [Real.norm_eq_abs, intervalIntegral.integral_div, integral_pow,
      zero_pow (Nat.succ_ne_zero _), sub_zero, div_div] at hint
    rw [abs_of_nonneg hx0] at hint ⊢
    convert hint using 2
    push_cast; ring
  · push Not at hx0
    rw [intervalIntegral.integral_symm, abs_neg]
    have hbd : ∀ t ∈ Set.Ioc x (0 : ℝ), ‖(-t) ^ (P + 1) / (1 + t)‖ ≤ (-t) ^ (P + 1) / (1 - |x|) := by
      intro t ht
      have ht_cc : t ∈ Set.uIcc (0 : ℝ) x := by rw [Set.uIcc_of_ge hx0.le]; exact ⟨ht.1.le, ht.2⟩
      have hden : 1 - |x| ≤ 1 + t := by rw [abs_of_neg hx0]; linarith [ht.1]
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_nonpos ht.2, abs_of_pos (hpos t ht_cc)]
      exact div_le_div_of_nonneg_left (pow_nonneg (by linarith [ht.2]) _) h1mx hden
    have hint := intervalIntegral.norm_integral_le_of_norm_le hx0.le
      (Filter.Eventually.of_forall hbd)
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) x 0)
    rw [Real.norm_eq_abs, intervalIntegral.integral_div] at hint
    have hcomp := intervalIntegral.integral_comp_neg (f := fun u : ℝ => u ^ (P + 1)) (a := x) (b := 0)
    rw [neg_zero] at hcomp
    rw [hcomp, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, div_div] at hint
    rw [abs_of_neg hx0] at hint ⊢
    convert hint using 2
    push_cast; ring

end ElementaryEnclosures



section KernelFastInterval

/-- Kernel-native `Int` comparison returning `Bool` without typeclass overhead. -/
def intLeB (a b : ℤ) : Bool :=
  match Int.decLe a b with
  | isTrue _ => true
  | isFalse _ => false

lemma intLeB_eq_true_iff (a b : ℤ) : intLeB a b = true ↔ a ≤ b := by
  unfold intLeB
  cases Int.decLe a b with
  | isTrue h => simp [h]
  | isFalse h => simp [h]

def intMinFast (a b : ℤ) : ℤ := if intLeB a b then a else b
def intMaxFast (a b : ℤ) : ℤ := if intLeB a b then b else a

lemma intMinFast_eq (a b : ℤ) : intMinFast a b = min a b := by
  unfold intMinFast
  by_cases h : a ≤ b
  · have hb : intLeB a b = true := (intLeB_eq_true_iff a b).mpr h
    simp only [hb, ↓reduceIte, min_eq_left h]
  · have hb : intLeB a b = false := by
      cases hc : intLeB a b
      · rfl
      · exact (h ((intLeB_eq_true_iff a b).mp hc)).elim
    simp only [hb, Bool.false_eq_true, ↓reduceIte, min_eq_right (le_of_not_ge h)]

lemma intMaxFast_eq (a b : ℤ) : intMaxFast a b = max a b := by
  unfold intMaxFast
  by_cases h : a ≤ b
  · have hb : intLeB a b = true := (intLeB_eq_true_iff a b).mpr h
    simp only [hb, ↓reduceIte, max_eq_right h]
  · have hb : intLeB a b = false := by
      cases hc : intLeB a b
      · rfl
      · exact (h ((intLeB_eq_true_iff a b).mp hc)).elim
    simp only [hb, Bool.false_eq_true, ↓reduceIte, max_eq_left (le_of_not_ge h)]

/-- Kernel-native floor division `⌊a / d⌋` using `Nat.div` for `d : ℕ`. -/
def fdivNat (a : ℤ) (d : ℕ) : ℤ :=
  match a with
  | Int.ofNat n => Int.ofNat (Nat.div n d)
  | Int.negSucc n => Int.negSucc (Nat.div n d)

def cdivNat (a : ℤ) (d : ℕ) : ℤ := Int.neg (fdivNat (Int.neg a) d)

lemma fdivNat_eq_ediv (a : ℤ) {d : ℕ} (hd : 0 < d) : fdivNat a d = a / (d : ℤ) := by
  cases a with
  | ofNat n => rfl
  | negSucc n =>
      unfold fdivNat
      have hd0 : (d : ℤ) > 0 := by exact_mod_cast hd
      have h1 : (n / d) * d ≤ n := Nat.div_mul_le_self n d
      have h2 : n < (n / d) * d + d := by
        have := Nat.lt_div_mul_add hd (a := n)
        linarith
      have h1z : ((n / d : ℕ) : ℤ) * (d : ℤ) ≤ (n : ℤ) := by exact_mod_cast h1
      have h2z : (n : ℤ) < ((n / d : ℕ) : ℤ) * (d : ℤ) + (d : ℤ) := by exact_mod_cast h2
      have hle : Int.negSucc (n / d) * (d : ℤ) ≤ Int.negSucc n := by
        simp only [Int.negSucc_eq]; nlinarith
      have hlt : Int.negSucc n < (Int.negSucc (n / d) + 1) * (d : ℤ) := by
        simp only [Int.negSucc_eq]; nlinarith
      have heq : Int.negSucc n / (d : ℤ) = Int.negSucc (n / d) := by
        have hlo : Int.negSucc (n / d) ≤ Int.negSucc n / (d : ℤ) :=
          (Int.le_ediv_iff_mul_le hd0).mpr hle
        have hhi : Int.negSucc n / (d : ℤ) < Int.negSucc (n / d) + 1 :=
          (Int.ediv_lt_iff_lt_mul hd0).mpr hlt
        omega
      exact heq.symm

lemma cdivNat_eq_intDivCeil (a : ℤ) {d : ℕ} (hd : 0 < d) : cdivNat a d = intDivCeil a (d : ℤ) := by
  unfold cdivNat intDivCeil
  rw [fdivNat_eq_ediv (Int.neg a) hd]
  rfl

/-- Fast scale as `ℕ` for `fdivNat`/`cdivNat`. -/
def iScaleNat : ℕ := 1000000000000000000

lemma iScaleNat_pos : 0 < iScaleNat := by decide

lemma iScaleNat_cast : (iScaleNat : ℤ) = iScale := rfl

/-- Kernel-fast `IBox` multiplication, equal to `IBox.mul` on values. -/
def IBox.mulFast (a b : IBox) : IBox :=
  let p1 := Int.mul a.lo b.lo
  let p2 := Int.mul a.lo b.hi
  let p3 := Int.mul a.hi b.lo
  let p4 := Int.mul a.hi b.hi
  ⟨fdivNat (intMinFast (intMinFast p1 p2) (intMinFast p3 p4)) iScaleNat,
   cdivNat (intMaxFast (intMaxFast p1 p2) (intMaxFast p3 p4)) iScaleNat⟩

lemma IBox.mulFast_eq (a b : IBox) : a.mulFast b = a.mul b := by
  unfold IBox.mulFast IBox.mul
  simp only [intMinFast_eq, intMaxFast_eq,
    fdivNat_eq_ediv _ iScaleNat_pos, cdivNat_eq_intDivCeil _ iScaleNat_pos, iScaleNat_cast]
  rfl

lemma IBox.mem_mulFast {x y : ℝ} {a b : IBox} (hx : a.mem x) (hy : b.mem y) :
    (a.mulFast b).mem (x * y) := by
  rw [IBox.mulFast_eq]
  exact IBox.mem_mul hx hy

/-- Kernel-fast `CBox` multiplication using `IBox.mulFast`. -/
def CBox.mulFast (a b : CBox) : CBox :=
  ⟨(a.re.mulFast b.re).sub (a.im.mulFast b.im),
   (a.re.mulFast b.im).add (a.im.mulFast b.re)⟩

lemma CBox.mulFast_eq (a b : CBox) : a.mulFast b = a.mul b := by
  unfold CBox.mulFast CBox.mul
  rw [IBox.mulFast_eq, IBox.mulFast_eq, IBox.mulFast_eq, IBox.mulFast_eq]

lemma CBox.mem_mulFast {z w : ℂ} {a b : CBox} (hz : a.mem z) (hw : b.mem w) :
    (a.mulFast b).mem (z * w) := by
  rw [CBox.mulFast_eq]
  exact CBox.mem_mul hz hw

/-- Tree-folded sum of a list of `CBox`es (logarithmic kernel WHNF stack depth). -/
def cboxSumTree : ℕ → List CBox → CBox
  | 0, xs => xs.foldl CBox.add (CBox.ofIBox (IBox.ofInt 0))
  | _, [] => CBox.ofIBox (IBox.ofInt 0)
  | _, [x] => x
  | fuel + 1, xs =>
      let mid := xs.length / 2
      CBox.add (cboxSumTree fuel (xs.take mid)) (cboxSumTree fuel (xs.drop mid))

lemma cboxSumTree_mem : ∀ (fuel : ℕ) (zs : List ℂ) (bs : List CBox) (hlen : zs.length = bs.length),
    (∀ i (hi : i < zs.length), (bs[i]'(by rw [← hlen]; exact hi)).mem (zs[i]'hi)) →
    (cboxSumTree fuel bs).mem zs.sum
  | 0, zs, bs, hlen, hmem => by
      have hfold : ∀ (acc_z : ℂ) (acc_b : CBox), acc_b.mem acc_z →
          ∀ (l1 : List ℂ) (l2 : List CBox) (hl : l1.length = l2.length),
          (∀ i (hi : i < l1.length), (l2[i]'(by rw [← hl]; exact hi)).mem (l1[i]'hi)) →
          (l2.foldl CBox.add acc_b).mem (acc_z + l1.sum) := by
        intro acc_z acc_b hacc l1
        induction l1 generalizing acc_z acc_b with
        | nil =>
            intro l2 hl _
            cases l2 with
            | nil => simpa using hacc
            | cons _ _ => simp at hl
        | cons x xs ih =>
            intro l2 hl hm
            cases l2 with
            | nil => simp at hl
            | cons b bs' =>
                simp only [List.foldl_cons, List.sum_cons]
                have h1 : (acc_b.add b).mem (acc_z + x) :=
                  CBox.mem_add hacc (hm 0 (by simp))
                have h2 := ih (acc_z + x) (acc_b.add b) h1 bs' (by simpa using hl)
                  (fun i hi => hm (i + 1) (by simpa using hi))
                simpa [add_assoc] using h2
      have h0 := hfold 0 (CBox.ofIBox (IBox.ofInt 0))
        (by simpa using CBox.mem_ofIBox (IBox.mem_ofInt 0)) zs bs hlen hmem
      simpa [cboxSumTree] using h0
  | fuel + 1, zs, bs, hlen, hmem => by
      cases bs with
      | nil =>
          cases zs with
          | nil => simpa [cboxSumTree] using CBox.mem_ofIBox (IBox.mem_ofInt 0)
          | cons _ _ => simp at hlen
      | cons b bs' =>
          cases bs' with
          | nil =>
              cases zs with
              | nil => simp at hlen
              | cons z zs' =>
                  cases zs' with
                  | nil => simpa [cboxSumTree] using hmem 0 (by simp)
                  | cons _ _ => simp at hlen
          | cons b2 bs'' =>
              unfold cboxSumTree
              set mid := (b :: b2 :: bs'').length / 2
              have hsplit : zs.sum = (zs.take mid).sum + (zs.drop mid).sum := by
                rw [← List.sum_append, List.take_append_drop]
              rw [hsplit]
              refine CBox.mem_add ?_ ?_
              · refine cboxSumTree_mem fuel (zs.take mid) ((b :: b2 :: bs'').take mid)
                  (by simp [hlen]) (fun i hi => ?_)
                have hi' : i < zs.length := by
                  simp only [List.length_take] at hi; omega
                have hib : i < (b :: b2 :: bs'').length := by rw [← hlen]; exact hi'
                have htake_z : (zs.take mid)[i]'hi = zs[i]'hi' := List.getElem_take
                have htake_b : ((b :: b2 :: bs'').take mid)[i]'(by simp [hlen] at hi ⊢; exact hi) =
                    (b :: b2 :: bs'')[i]'hib := List.getElem_take
                rw [htake_z, htake_b]
                exact hmem i hi'
              · refine cboxSumTree_mem fuel (zs.drop mid) ((b :: b2 :: bs'').drop mid)
                  (by simp [hlen]) (fun i hi => ?_)
                have hi' : mid + i < zs.length := by
                  simp only [List.length_drop] at hi; omega
                have hib : mid + i < (b :: b2 :: bs'').length := by rw [← hlen]; exact hi'
                have hdrop_z : (zs.drop mid)[i]'hi = zs[mid + i]'hi' := List.getElem_drop
                have hdrop_b : ((b :: b2 :: bs'').drop mid)[i]'(by simp [hlen] at hi ⊢; exact hi) =
                    (b :: b2 :: bs'')[mid + i]'hib := List.getElem_drop
                rw [hdrop_z, hdrop_b]
                exact hmem (mid + i) hi'

end KernelFastInterval

section DFTConjugateSymmetry

/-- Conjugate symmetry of `rootOfUnity M`: `(rootOfUnity M ^ k) ^ (M - m) = star ((rootOfUnity M ^ k) ^ m)`. -/
lemma rootOfUnity_zpow_conj {M : ℕ} (hM : 0 < M) (k : ℤ) {m : ℕ} (hm : m ≤ M) :
    (rootOfUnity M ^ k) ^ (M - m) = star ((rootOfUnity M ^ k) ^ m) := by
  have hunit : (rootOfUnity M ^ k) ^ m * star ((rootOfUnity M ^ k) ^ m) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, norm_zpow,
      rootOfUnity_norm, one_zpow, one_pow, one_pow, Complex.ofReal_one]
  have hprod : (rootOfUnity M ^ k) ^ m * (rootOfUnity M ^ k) ^ (M - m) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le hm, ← zpow_natCast, ← zpow_mul, mul_comm,
      zpow_mul, zpow_natCast, rootOfUnity_pow_M hM, one_zpow]
  have hne : (rootOfUnity M ^ k) ^ m ≠ 0 := by
    refine pow_ne_zero m (zpow_ne_zero k ?_)
    unfold rootOfUnity; exact Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (hprod.trans hunit.symm)

/-- Conjugate-symmetric split of a DFT sum `∑ m ∈ range M, f m` at cutoff `K` (`1 ≤ K`, `2 * K ≤ M`). -/
lemma dft_sum_re_split {M K : ℕ} (hK1 : 1 ≤ K) (h2K : 2 * K ≤ M)
    (f : ℕ → ℂ) (hconj : ∀ m, 1 ≤ m → m < K → f (M - m) = star (f m)) :
    (∑ m ∈ Finset.range M, f m).re =
      (f 0).re + 2 * (∑ m ∈ Finset.Ico 1 K, (f m).re) +
        (∑ m ∈ Finset.Ico K (M - K + 1), (f m).re) := by
  have h0M : 0 < M := by omega
  have h1 : ∑ m ∈ Finset.range M, f m =
      f 0 + ∑ m ∈ Finset.Ico 1 M, f m := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot h0M]
  have h2 : ∑ m ∈ Finset.Ico 1 M, f m =
      (∑ m ∈ Finset.Ico 1 K, f m) + (∑ m ∈ Finset.Ico K (M - K + 1), f m) +
      (∑ m ∈ Finset.Ico (M - K + 1) M, f m) := by
    rw [Finset.sum_Ico_consecutive _ hK1 (by omega : K ≤ M - K + 1),
      Finset.sum_Ico_consecutive _ (by omega : 1 ≤ M - K + 1) (by omega : M - K + 1 ≤ M)]
  have h3 : (∑ m ∈ Finset.Ico (M - K + 1) M, f m).re = (∑ m ∈ Finset.Ico 1 K, f m).re := by
    have hbij : ∑ m ∈ Finset.Ico (M - K + 1) M, f m =
        ∑ m ∈ Finset.Ico 1 K, f (M - m) := by
      refine Finset.sum_bij (fun m _ => M - m) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Ico] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_Ico] at hm₁ hm₂; omega
      · intro m hm; rw [Finset.mem_Ico] at hm
        refine ⟨M - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm; rw [Finset.mem_Ico] at hm; congr 1; omega
    rw [hbij]
    have hstar : ∑ m ∈ Finset.Ico 1 K, f (M - m) = ∑ m ∈ Finset.Ico 1 K, star (f m) :=
      Finset.sum_congr rfl (fun m hm => hconj m (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2)
    rw [hstar, Complex.re_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun m _ => Complex.conj_re (f m))
  rw [h1, h2]
  simp only [Complex.add_re]
  rw [h3, Complex.re_sum, Complex.re_sum]
  ring

end DFTConjugateSymmetry

section TrialIHBridge

/-- Normalized cell weight `rhoBar C j = trialCellWeight (C * h) j / h`, independent of `h`. -/
noncomputable def rhoBar (C j : ℕ) : ℝ :=
  trialCellWeight ((C : ℝ) * (trialMesh : ℝ)) j / (trialMesh : ℝ)

lemma trialCellWeight_eq_mesh_mul_rhoBar (C j : ℕ) :
    trialCellWeight ((C : ℝ) * (trialMesh : ℝ)) j = (trialMesh : ℝ) * rhoBar C j := by
  unfold rhoBar
  have hh : (trialMesh : ℝ) ≠ 0 := trialMesh_pos.ne'
  field_simp [hh]

lemma rhoBar_nonneg (C j : ℕ) : 0 ≤ rhoBar C j :=
  div_nonneg (trialCellWeight_nonneg _ _) trialMesh_pos.le

lemma rhoBar_le_one (C j : ℕ) : rhoBar C j ≤ 1 :=
  (div_le_one trialMesh_pos).mpr (trialCellWeight_le_mesh _ _)

lemma rhoBar_eq_one_of_lt {C j : ℕ} (hC : 0 < C) (hj : j < C) : rhoBar C j = 1 := by
  unfold rhoBar
  have hh : (0 : ℝ) < (trialMesh : ℝ) := trialMesh_pos
  have hle : ((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ) ≤ (C : ℝ) * (trialMesh : ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh.le
  rw [trialCellWeight_eq_mesh (mul_pos (by exact_mod_cast hC) hh) hle, div_self hh.ne']

/-- Single-coordinate shell weight `w_k(j) = rhoBar C j * profile(j)^2 * midpoint(j)^k`. -/
noncomputable def shellCoordWeight (C : ℕ) (k j : ℕ) : ℝ :=
  rhoBar C j * (trialProfileValue j : ℝ) ^ 2 * (trialCellMidpoint j : ℝ) ^ k

lemma shellCoordWeight_zero (C j : ℕ) :
    shellCoordWeight C 0 j = rhoBar C j * (trialProfileValue j : ℝ) ^ 2 := by
  unfold shellCoordWeight; simp

lemma shellCoordWeight_nonneg (C k j : ℕ) : 0 ≤ shellCoordWeight C k j := by
  unfold shellCoordWeight
  have hmid : (0 : ℝ) ≤ (trialCellMidpoint j : ℝ) := by
    unfold trialCellMidpoint
    push_cast
    exact mul_nonneg (by positivity) trialMesh_pos.le
  exact mul_nonneg (mul_nonneg (rhoBar_nonneg C j) (sq_nonneg _)) (pow_nonneg hmid k)

/-- Support bound for `discreteConvPow (truncSeq N f) d`. -/
lemma discreteConvPow_truncSeq_eq_zero {N : ℕ} (f : ℕ → ℝ) :
    ∀ (d r : ℕ), d * N + 1 ≤ r → discreteConvPow (truncSeq N f) d r = 0
  | 0, r, hr => by
      simp only [discreteConvPow]
      have hr0 : r ≠ 0 := by omega
      simp [hr0]
  | d + 1, r, hr => by
      simp only [discreteConvPow]
      unfold discreteConv
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hjr : j ≤ r := Finset.mem_range_succ_iff.mp hj
      by_cases hjN : j < N
      · have hmul : (d + 1) * N = d * N + N := by ring
        have hge : d * N + 1 ≤ r - j := by omega
        rw [discreteConvPow_truncSeq_eq_zero f d (r - j) hge, mul_zero]
      · simp [truncSeq, hjN]

/-- Support bound for `blockConv d (truncSeq N f) B`. -/
lemma blockConv_truncSeq_eq_zero {N : ℕ} (f : ℕ → ℝ) :
    ∀ (B : List ℕ) (d r : ℕ), B.length ≤ d → d * N + 1 ≤ r →
      blockConv d (truncSeq N f) B r = 0
  | [], d, r, _, hr => by
      simp only [blockConv]
      exact discreteConvPow_truncSeq_eq_zero f d r hr
  | _ :: _, 0, _, hB, _ => by simp at hB
  | e :: rest, d + 1, r, hB, hr => by
      simp only [blockConv, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      unfold discreteConv
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hjr : j ≤ r := Finset.mem_range_succ_iff.mp hj
      by_cases hjN : j < N
      · have hmul : (d + 1) * N = d * N + N := by ring
        have hge : d * N + 1 ≤ r - j := by omega
        rw [blockConv_truncSeq_eq_zero f rest d (r - j) (by simp at hB; omega) hge, mul_zero]
      · simp [truncSeq, hjN]

/-- Generating polynomial of `discreteConvPow (truncSeq N f) d` equals `(genPoly N f z) ^ d`. -/
lemma genPoly_discreteConvPow {N : ℕ} (f : ℕ → ℝ) (z : ℂ) :
    ∀ d : ℕ, genPoly (d * N + 1) (discreteConvPow (truncSeq N f) d) z = (genPoly N f z) ^ d
  | 0 => by
      simp [discreteConvPow, genPoly]
  | d + 1 => by
      have hstep : discreteConvPow (truncSeq N f) (d + 1) =
          discreteConv (truncSeq N f) (discreteConvPow (truncSeq N f) d) := rfl
      have hsupp : ∀ r, d * N + 1 ≤ r → discreteConvPow (truncSeq N f) d r = 0 :=
        fun r hr => discreteConvPow_truncSeq_eq_zero f d r hr
      have hmul := genPoly_mul_eq_discreteConv (N₁ := N) (N₂ := d * N + 1)
        (f := truncSeq N f) (g := discreteConvPow (truncSeq N f) d) z
      have htr : truncSeq N (truncSeq N f) = truncSeq N f := by
        funext n; unfold truncSeq; split_ifs <;> rfl
      have htr2 : truncSeq (d * N + 1) (discreteConvPow (truncSeq N f) d) =
          discreteConvPow (truncSeq N f) d := by
        funext n; unfold truncSeq
        by_cases hn : n < d * N + 1
        · simp [hn]
        · simp only [hn, ↓reduceIte]; exact (hsupp n (by omega)).symm
      have hgen_tr : genPoly N (truncSeq N f) z = genPoly N f z := by
        unfold genPoly
        refine Finset.sum_congr rfl (fun n hn => ?_)
        simp [truncSeq, Finset.mem_range.mp hn]
      have hmul' : genPoly N (truncSeq N f) z *
          genPoly (d * N + 1) (discreteConvPow (truncSeq N f) d) z =
          genPoly ((d + 1) * N + 1) (discreteConv (truncSeq N f) (discreteConvPow (truncSeq N f) d)) z := by
        have h1 : N + (d * N + 1) = (d + 1) * N + 1 := by ring
        rw [htr, htr2, h1] at hmul
        exact hmul
      rw [hstep, ← hmul', hgen_tr, genPoly_discreteConvPow f z d, pow_succ']

/-- Generating polynomial of `blockConv d (truncSeq N f) B` equals the product of generating polynomials. -/
lemma genPoly_blockConv {N : ℕ} (f : ℕ → ℝ) (z : ℂ) :
    ∀ (d : ℕ) (B : List ℕ), B.length ≤ d →
    genPoly (d * N + 1) (blockConv d (truncSeq N f) B) z =
      (B.map (fun e => genPoly N (fun j => f j * (trialCellMidpoint j : ℝ) ^ e) z)).prod *
        (genPoly N f z) ^ (d - B.length)
  | d, [], _ => by
      simp only [blockConv, List.map_nil, List.prod_nil, one_mul, List.length_nil, Nat.sub_zero]
      exact genPoly_discreteConvPow f z d
  | 0, _ :: _, hB => by simp at hB
  | d + 1, e :: rest, hB => by
      have hrest : rest.length ≤ d := by simp at hB; omega
      simp only [blockConv, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, List.map_cons, List.prod_cons, List.length_cons, Nat.add_sub_add_right]
      have hsupp : ∀ r, d * N + 1 ≤ r → blockConv d (truncSeq N f) rest r = 0 :=
        fun r hr => blockConv_truncSeq_eq_zero f rest d r hrest hr
      have hfe : (fun j => truncSeq N f j * (trialCellMidpoint j : ℝ) ^ e) =
          truncSeq N (fun j => f j * (trialCellMidpoint j : ℝ) ^ e) := by
        funext j; unfold truncSeq; split_ifs <;> simp
      rw [hfe]
      have hmul := genPoly_mul_eq_discreteConv (N₁ := N) (N₂ := d * N + 1)
        (f := truncSeq N (fun j => f j * (trialCellMidpoint j : ℝ) ^ e))
        (g := blockConv d (truncSeq N f) rest) z
      have htr1 : truncSeq N (truncSeq N (fun j => f j * (trialCellMidpoint j : ℝ) ^ e)) =
          truncSeq N (fun j => f j * (trialCellMidpoint j : ℝ) ^ e) := by
        funext n; unfold truncSeq; split_ifs <;> rfl
      have htr2 : truncSeq (d * N + 1) (blockConv d (truncSeq N f) rest) =
          blockConv d (truncSeq N f) rest := by
        funext n; unfold truncSeq
        by_cases hn : n < d * N + 1
        · simp [hn]
        · simp only [hn, ↓reduceIte]; exact (hsupp n (by omega)).symm
      rw [htr1, htr2] at hmul
      have hgen1 : genPoly N (truncSeq N (fun j => f j * (trialCellMidpoint j : ℝ) ^ e)) z =
          genPoly N (fun j => f j * (trialCellMidpoint j : ℝ) ^ e) z := by
        unfold genPoly
        refine Finset.sum_congr rfl (fun n hn => ?_)
        simp [truncSeq, Finset.mem_range.mp hn]
      have h1 : N + (d * N + 1) = (d + 1) * N + 1 := by ring
      have hlhs : genPoly ((d + 1) * N + 1)
          (discreteConv (truncSeq N (fun j => f j * (trialCellMidpoint j : ℝ) ^ e))
            (blockConv d (truncSeq N f) rest)) z =
          genPoly N (fun j => f j * (trialCellMidpoint j : ℝ) ^ e) z *
          genPoly (d * N + 1) (blockConv d (truncSeq N f) rest) z := by
        rw [h1] at hmul
        exact hmul.symm.trans (by rw [hgen1])
      rw [hlhs, genPoly_blockConv f z d rest hrest]
      ring

end TrialIHBridge

section MomentTaylorEngine

/-- Exact Taylor identity for `1 / (1 + x)^2` with closed-form remainder. -/
lemma inv_one_add_sq_eq_sum {x : ℝ} (hx : 1 + x ≠ 0) (D : ℕ) :
    (1 + x)⁻¹ ^ 2 =
      (∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) * x ^ k) +
      (-1 : ℝ) ^ (D + 1) * (((D + 2 : ℕ) : ℝ) * x ^ (D + 1) + ((D + 1 : ℕ) : ℝ) * x ^ (D + 2)) /
        (1 + x) ^ 2 := by
  have hx2 : (1 + x) ^ 2 ≠ 0 := pow_ne_zero 2 hx
  suffices h : (∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) * x ^ k) *
      (1 + x) ^ 2 +
      (-1 : ℝ) ^ (D + 1) * (((D + 2 : ℕ) : ℝ) * x ^ (D + 1) + ((D + 1 : ℕ) : ℝ) * x ^ (D + 2)) = 1 by
    have h1 : (1 + x)⁻¹ ^ 2 = 1 / (1 + x) ^ 2 := by rw [inv_pow, one_div]
    rw [h1]
    field_simp [hx2]
    linarith
  induction D with
  | zero =>
      simp only [Finset.sum_range_one, pow_zero, Nat.cast_one, mul_one, one_mul,
        zero_add, pow_one, Nat.cast_ofNat]
      ring
  | succ D ih =>
      rw [Finset.sum_range_succ, add_mul]
      have hstep : (-1 : ℝ) ^ (D + 1) * (((D + 1 + 1 : ℕ) : ℝ) * x ^ (D + 1)) * (1 + x) ^ 2 +
          (-1 : ℝ) ^ (D + 1 + 1) * (((D + 1 + 2 : ℕ) : ℝ) * x ^ (D + 1 + 1) +
            ((D + 1 + 1 : ℕ) : ℝ) * x ^ (D + 1 + 2)) =
          (-1 : ℝ) ^ (D + 1) * (((D + 2 : ℕ) : ℝ) * x ^ (D + 1) +
            ((D + 1 : ℕ) : ℝ) * x ^ (D + 2)) := by
        push_cast
        ring
      linarith

/-- Remainder bound for `1 / (1 + x)^2` when `|x| ≤ r < 1`. -/
lemma inv_one_add_sq_sub_taylor_abs_le {x r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hx : |x| ≤ r)
    (D : ℕ) :
    |(1 + x)⁻¹ ^ 2 -
      ∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) * x ^ k| ≤
      (((D + 2 : ℕ) : ℝ) * r ^ (D + 1) + ((D + 1 : ℕ) : ℝ) * r ^ (D + 2)) / (1 - r) ^ 2 := by
  have h1x : 1 - r ≤ 1 + x := by linarith [(abs_le.mp hx).1]
  have h1r : 0 < 1 - r := by linarith
  have hxne : 1 + x ≠ 0 := by linarith
  rw [inv_one_add_sq_eq_sum hxne D, add_sub_cancel_left]
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow]
  have hden : (1 - r) ^ 2 ≤ |1 + x| ^ 2 := by
    have hab : 1 - r ≤ |1 + x| := h1x.trans (le_abs_self _)
    exact pow_le_pow_left₀ h1r.le hab 2
  have hnum : |((D + 2 : ℕ) : ℝ) * x ^ (D + 1) + ((D + 1 : ℕ) : ℝ) * x ^ (D + 2)| ≤
      ((D + 2 : ℕ) : ℝ) * r ^ (D + 1) + ((D + 1 : ℕ) : ℝ) * r ^ (D + 2) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx _) (Nat.cast_nonneg _)
    · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx _) (Nat.cast_nonneg _)
  exact div_le_div₀ (by positivity) hnum (pow_pos h1r 2) hden

/-- Exact 4-term partial-fraction decomposition of `trialProfile t ^ 2` for `0 ≤ t`. -/
lemma trialProfile_sq_partial_fraction {t : ℝ} (ht : 0 ≤ t) :
    trialProfile t ^ 2 =
      (441 / 40000 : ℝ) * (1 + (1 / 100 : ℝ) * t)⁻¹ ^ 2 +
      (32041 / 40000 : ℝ) * (1 + (907 / 5 : ℝ) * t)⁻¹ ^ 2 +
      (-3759 / 362780000 : ℝ) * (1 + (1 / 100 : ℝ) * t)⁻¹ +
      (3409413 / 18139000 : ℝ) * (1 + (907 / 5 : ℝ) * t)⁻¹ := by
  unfold trialProfile
  have h1 : (1 : ℝ) + t / 100 ≠ 0 := by positivity
  have h2 : (1 : ℝ) + (907 / 5 : ℝ) * t ≠ 0 := by positivity
  have h1' : (1 : ℝ) + (1 / 100 : ℝ) * t ≠ 0 := by positivity
  have heq : (1 : ℝ) + t / 100 = 1 + (1 / 100 : ℝ) * t := by ring
  rw [heq]
  field_simp [h1', h2]
  ring

/-- Binary-splitting computation of exact integer power sums `[∑_{j<L} j^0, ..., ∑_{j<L} j^P]`
in `O(log L)` steps. -/
def powSumStep (P : ℕ) (k : ℕ) (prev : List ℕ) : List ℕ :=
  (List.range (P + 1)).map (fun p =>
    let cur := prev.getD p 0
    let shifted := (List.range (p + 1)).foldl
      (fun acc r => acc + Nat.choose p r * (k ^ (p - r)) * (prev.getD r 0)) 0
    cur + shifted)

def powSumAddOne (P : ℕ) (m : ℕ) (prev : List ℕ) : List ℕ :=
  (List.range (P + 1)).map (fun p => prev.getD p 0 + m ^ p)

def powSumRec (P : ℕ) : ℕ → List ℕ
  | 0 => List.replicate (P + 1) 0
  | L + 1 =>
      let n := L + 1
      if n % 2 = 0 then
        powSumStep P (n / 2) (powSumRec P (n / 2))
      else
        powSumAddOne P (n - 1) (powSumRec P (n - 1))
termination_by L => L
decreasing_by
  · omega
  · omega

lemma powSumRec_length (P : ℕ) : ∀ L, (powSumRec P L).length = P + 1 := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
      cases L with
      | zero => simp [powSumRec]
      | succ L' =>
          rw [powSumRec]
          split_ifs
          · simp [powSumStep]
          · simp [powSumAddOne]

lemma powSumRec_getD (P : ℕ) : ∀ L p, p ≤ P →
    (powSumRec P L).getD p 0 = ∑ j ∈ Finset.range L, j ^ p := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
      intro p hp
      cases L with
      | zero =>
          simp only [powSumRec, Finset.range_zero, Finset.sum_empty]
          have hlt : p < (List.replicate (P + 1) 0).length := by simp; omega
          rw [List.getD_eq_getElem _ _ hlt]
          simp
      | succ L' =>
          rw [powSumRec]
          set n := L' + 1
          split_ifs with heven
          · -- Even case: n = 2 * k
            set k := n / 2
            have hk_lt : k < n := by omega
            have h2k : n = k + k := by omega
            unfold powSumStep
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
            dsimp only
            rw [ih k hk_lt p hp]
            have hfold : ∀ (m : ℕ), m ≤ p + 1 →
                (List.range m).foldl
                  (fun acc r => acc + Nat.choose p r * k ^ (p - r) * (powSumRec P k).getD r 0) 0 =
                ∑ r ∈ Finset.range m, Nat.choose p r * k ^ (p - r) * (∑ j ∈ Finset.range k, j ^ r) := by
              intro m
              induction m with
              | zero => intro _; simp
              | succ m ihm =>
                  intro hm
                  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
                    Finset.sum_range_succ, ihm (by omega), ih k hk_lt m (by omega)]
            rw [hfold (p + 1) le_rfl]
            have hbin : ∀ j ∈ Finset.range k,
                (k + j) ^ p = ∑ r ∈ Finset.range (p + 1), Nat.choose p r * k ^ (p - r) * j ^ r := by
              intro j _
              rw [add_comm, add_pow]
              refine Finset.sum_congr rfl (fun r _ => ?_)
              simp only [Nat.cast_id]; ring
            have hrhs : ∑ j ∈ Finset.range n, j ^ p =
                (∑ j ∈ Finset.range k, j ^ p) + ∑ j ∈ Finset.range k, (k + j) ^ p := by
              rw [h2k, Finset.sum_range_add]
            rw [hrhs]
            congr 1
            rw [Finset.sum_congr rfl hbin, Finset.sum_comm]
            refine Finset.sum_congr rfl (fun r _ => ?_)
            rw [Finset.mul_sum]
          · -- Odd case: n = (n - 1) + 1
            unfold powSumAddOne
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
            have hsub : n - 1 = L' := by omega
            rw [hsub, ih L' (by omega) p hp, Finset.sum_range_succ]

/-- Moment-Taylor approximation bound on a block `Finset.Ico a b` centered at `jc` with
scale `W > 0` (`|j - jc| ≤ W` for all `j ∈ Ico a b`). -/
lemma block_exp_taylor_bound {a b jc W Nt : ℕ} (hW : 0 < W)
    (hdist : ∀ j ∈ Finset.Ico a b, |(j : ℝ) - (jc : ℝ)| ≤ (W : ℝ))
    (g : ℕ → ℝ) (w : ℂ)
    (hbound : ∀ z : ℂ, ‖z‖ ≤ ‖w‖ * (W : ℝ) →
      ‖Complex.exp z - ∑ n ∈ Finset.range Nt, z ^ n / (Nat.factorial n : ℂ)‖ ≤
        (‖w‖ * (W : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (W : ℝ))) :
    ‖(∑ j ∈ Finset.Ico a b, (g j : ℂ) * Complex.exp (w * (j : ℂ))) -
      Complex.exp (w * (jc : ℂ)) *
        ∑ n ∈ Finset.range Nt,
          ((∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n : ℝ) : ℂ) *
            ((w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ))‖ ≤
      Real.exp (w.re * (jc : ℝ)) * (∑ j ∈ Finset.Ico a b, |g j|) *
        ((‖w‖ * (W : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (W : ℝ))) := by
  have hWne : (W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
  have hrew : Complex.exp (w * (jc : ℂ)) *
      ∑ n ∈ Finset.range Nt,
        ((∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n : ℝ) : ℂ) *
          ((w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ)) =
      ∑ j ∈ Finset.Ico a b, (g j : ℂ) * Complex.exp (w * (jc : ℂ)) *
        ∑ n ∈ Finset.range Nt, (w * ((j : ℂ) - (jc : ℂ))) ^ n / (Nat.factorial n : ℂ) := by
    rw [Finset.mul_sum]
    have hswap : ∑ n ∈ Finset.range Nt,
        Complex.exp (w * (jc : ℂ)) *
          (((∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n : ℝ) : ℂ) *
            ((w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ))) =
        ∑ j ∈ Finset.Ico a b, ∑ n ∈ Finset.range Nt,
          Complex.exp (w * (jc : ℂ)) *
            ((g j : ℂ) * ((((j : ℝ) - (jc : ℝ)) / (W : ℝ) : ℝ) : ℂ) ^ n *
              ((w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ))) := by
      trans ∑ n ∈ Finset.range Nt, ∑ j ∈ Finset.Ico a b,
          Complex.exp (w * (jc : ℂ)) *
            ((g j : ℂ) * ((((j : ℝ) - (jc : ℝ)) / (W : ℝ) : ℝ) : ℂ) ^ n *
              ((w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ)))
      · refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        push_cast; ring
      · exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    have hpow : ((((j : ℝ) - (jc : ℝ)) / (W : ℝ) : ℝ) : ℂ) ^ n * (w * (W : ℂ)) ^ n =
        (w * ((j : ℂ) - (jc : ℂ))) ^ n := by
      rw [← mul_pow]
      congr 1
      push_cast
      field_simp [hWne]
    calc Complex.exp (w * (jc : ℂ)) *
          ((g j : ℂ) * ((((j : ℝ) - (jc : ℝ)) / (W : ℝ) : ℝ) : ℂ) ^ n *
            ((w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ)))
        = (g j : ℂ) * Complex.exp (w * (jc : ℂ)) *
            (((((j : ℝ) - (jc : ℝ)) / (W : ℝ) : ℝ) : ℂ) ^ n * (w * (W : ℂ)) ^ n /
              (Nat.factorial n : ℂ)) := by ring
      _ = (g j : ℂ) * Complex.exp (w * (jc : ℂ)) *
            ((w * ((j : ℂ) - (jc : ℂ))) ^ n / (Nat.factorial n : ℂ)) := by rw [hpow]
  rw [hrew, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j ∈ Finset.Ico a b,
      ‖(g j : ℂ) * Complex.exp (w * (j : ℂ)) -
        (g j : ℂ) * Complex.exp (w * (jc : ℂ)) *
          ∑ n ∈ Finset.range Nt, (w * ((j : ℂ) - (jc : ℂ))) ^ n / (Nat.factorial n : ℂ)‖ ≤
      |g j| * Real.exp (w.re * (jc : ℝ)) *
        ((‖w‖ * (W : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (W : ℝ))) := by
    intro j hj
    have hexp : Complex.exp (w * (j : ℂ)) =
        Complex.exp (w * (jc : ℂ)) * Complex.exp (w * ((j : ℂ) - (jc : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hfac : (g j : ℂ) * Complex.exp (w * (j : ℂ)) -
        (g j : ℂ) * Complex.exp (w * (jc : ℂ)) *
          ∑ n ∈ Finset.range Nt, (w * ((j : ℂ) - (jc : ℂ))) ^ n / (Nat.factorial n : ℂ) =
        (g j : ℂ) * Complex.exp (w * (jc : ℂ)) *
          (Complex.exp (w * ((j : ℂ) - (jc : ℂ))) -
            ∑ n ∈ Finset.range Nt, (w * ((j : ℂ) - (jc : ℂ))) ^ n / (Nat.factorial n : ℂ)) := by
      rw [hexp]; ring
    rw [hfac, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (w * (jc : ℂ)).re = w.re * (jc : ℝ) := by simp
    rw [hre]
    have hzn : ‖w * ((j : ℂ) - (jc : ℂ))‖ ≤ ‖w‖ * (W : ℝ) := by
      rw [norm_mul]
      have hd : ‖(j : ℂ) - (jc : ℂ)‖ = |(j : ℝ) - (jc : ℝ)| := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
      rw [hd]
      exact mul_le_mul_of_nonneg_left (hdist j hj) (norm_nonneg w)
    exact mul_le_mul_of_nonneg_left (hbound _ hzn) (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
  calc ∑ j ∈ Finset.Ico a b,
        ‖(g j : ℂ) * Complex.exp (w * (j : ℂ)) -
          (g j : ℂ) * Complex.exp (w * (jc : ℂ)) *
            ∑ n ∈ Finset.range Nt, (w * ((j : ℂ) - (jc : ℂ))) ^ n / (Nat.factorial n : ℂ)‖
      ≤ ∑ j ∈ Finset.Ico a b,
          |g j| * Real.exp (w.re * (jc : ℝ)) *
            ((‖w‖ * (W : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (W : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = Real.exp (w.re * (jc : ℝ)) * (∑ j ∈ Finset.Ico a b, |g j|) *
          ((‖w‖ * (W : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (W : ℝ))) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]; ring

/-- Complex exponential Taylor remainder bound for any `z : ℂ` with `‖z‖ ≤ R` and `Nt : ℕ`. -/
lemma complex_exp_sub_sum_le {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (Nt : ℕ) :
    ‖Complex.exp z - ∑ n ∈ Finset.range Nt, z ^ n / (Nat.factorial n : ℂ)‖ ≤
      R ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp R := by
  have hR0 : 0 ≤ R := (norm_nonneg z).trans hz
  have hsum : HasSum (fun n : ℕ => z ^ n / (Nat.factorial n : ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  have htail : HasSum (fun k : ℕ => z ^ (k + Nt) / (Nat.factorial (k + Nt) : ℂ))
      (Complex.exp z - ∑ n ∈ Finset.range Nt, z ^ n / (Nat.factorial n : ℂ)) := by
    exact (hasSum_nat_add_iff' Nt).mpr hsum
  have hdom : HasSum (fun k : ℕ => (R ^ Nt / (Nat.factorial Nt : ℝ)) * (R ^ k / (Nat.factorial k : ℝ)))
      ((R ^ Nt / (Nat.factorial Nt : ℝ)) * Real.exp R) := by
    have he : HasSum (fun k : ℕ => R ^ k / (Nat.factorial k : ℝ)) (Real.exp R) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp R
    exact he.mul_left _
  refine le_of_tendsto_of_tendsto'
    (htail.tendsto_sum_nat.norm) (hdom.tendsto_sum_nat) (fun K => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
  rw [norm_div, norm_pow, Complex.norm_natCast]
  have hfac : (Nat.factorial Nt : ℝ) * (Nat.factorial k : ℝ) ≤ (Nat.factorial (k + Nt) : ℝ) := by
    have h1 : Nat.factorial Nt * Nat.factorial k ≤ Nat.factorial (Nt + k) := by
      have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right Nt k)
      have hpos : 1 ≤ Nat.choose (Nt + k) Nt :=
        Nat.choose_pos (Nat.le_add_right Nt k)
      calc Nat.factorial Nt * Nat.factorial k
          = 1 * (Nat.factorial Nt * Nat.factorial k) := (one_mul _).symm
        _ ≤ Nat.choose (Nt + k) Nt * (Nat.factorial Nt * Nat.factorial k) :=
            Nat.mul_le_mul_right _ hpos
        _ = Nat.factorial (Nt + k) := by
            simpa [Nat.add_sub_cancel_left, mul_assoc] using hc
    rw [add_comm k Nt]
    exact_mod_cast h1
  have hpow : ‖z‖ ^ (k + Nt) ≤ R ^ Nt * R ^ k := by
    rw [add_comm k Nt, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz Nt)
      (pow_le_pow_left₀ (norm_nonneg z) hz k) (pow_nonneg (norm_nonneg z) k) (pow_nonneg hR0 Nt)
  calc ‖z‖ ^ (k + Nt) / (Nat.factorial (k + Nt) : ℝ)
      ≤ (R ^ Nt * R ^ k) / ((Nat.factorial Nt : ℝ) * (Nat.factorial k : ℝ)) := by
        exact div_le_div₀ (by positivity) hpow (by positivity) hfac
    _ = R ^ Nt / (Nat.factorial Nt : ℝ) * (R ^ k / (Nat.factorial k : ℝ)) := by ring

/-- Unscaled multiplication of a `CBox` by a known integer `c : ℤ` (output at scale `iScale^2`). -/
def CBox.scaleIntUnscaled (c : ℤ) (g : CBox) : CBox :=
  if intLeB 0 c then
    ⟨⟨Int.mul c g.re.lo, Int.mul c g.re.hi⟩, ⟨Int.mul c g.im.lo, Int.mul c g.im.hi⟩⟩
  else
    ⟨⟨Int.mul c g.re.hi, Int.mul c g.re.lo⟩, ⟨Int.mul c g.im.hi, Int.mul c g.im.lo⟩⟩

/-- Scale down an unscaled `CBox` (at scale `iScale^2`) back to scale `iScale`. -/
def CBox.divScale (g : CBox) : CBox :=
  ⟨⟨fdivNat g.re.lo iScaleNat, cdivNat g.re.hi iScaleNat⟩,
   ⟨fdivNat g.im.lo iScaleNat, cdivNat g.im.hi iScaleNat⟩⟩

lemma CBox.mem_divScale_sum (cs : List ℤ) (gs : List CBox) (zs : List ℂ)
    (h1 : cs.length = gs.length) (h2 : gs.length = zs.length)
    (hmem : ∀ i (hi : i < zs.length), (gs[i]'(by omega)).mem (zs[i]'hi)) :
    let acc := cboxSumTree 12 (List.zipWith CBox.scaleIntUnscaled cs gs)
    (acc.divScale).mem
      (∑ i : Fin zs.length, (((cs[i.val]'(by omega) : ℝ) / (iScale : ℝ)) : ℂ) * zs[i.val]) := by
  intro acc
  -- First show acc.re.lo / iScale^2 ≤ (∑ ...).re ≤ acc.re.hi / iScale^2
  -- Equivalently, acc.mem (iScale * ∑ ...)
  have hzip_len : (List.zipWith CBox.scaleIntUnscaled cs gs).length = zs.length := by
    simp [h1, h2]
  let scaledZs : List ℂ := (List.finRange zs.length).map (fun i => ((cs[i.val]'(by rw [h1, h2]; exact i.isLt) : ℤ) : ℂ) * zs[i.val])
  have hscaled_len : scaledZs.length = (List.zipWith CBox.scaleIntUnscaled cs gs).length := by
    simp [scaledZs, hzip_len]
  have hacc : acc.mem scaledZs.sum := by
    refine cboxSumTree_mem 12 scaledZs (List.zipWith CBox.scaleIntUnscaled cs gs) hscaled_len ?_
    intro i hi
    have hiz : i < zs.length := by simpa [scaledZs] using hi
    have hmem_i := hmem i hiz
    have hget_z : scaledZs[i]'hi = ((cs[i]'(by omega) : ℤ) : ℂ) * zs[i]'hiz := by
      simp [scaledZs]
    have hget_b : (List.zipWith CBox.scaleIntUnscaled cs gs)[i]'(by rw [← hscaled_len]; exact hi) =
        CBox.scaleIntUnscaled (cs[i]'(by omega)) (gs[i]'(by omega)) := by
      simp [List.getElem_zipWith]
    rw [hget_z, hget_b]
    unfold CBox.scaleIntUnscaled CBox.mem IBox.mem at hmem_i ⊢
    have hre_mul : ((cs[i]'(by omega) : ℂ) * zs[i]'hiz).re =
        (cs[i]'(by omega) : ℝ) * (zs[i]'hiz).re := by simp
    have him_mul : ((cs[i]'(by omega) : ℂ) * zs[i]'hiz).im =
        (cs[i]'(by omega) : ℝ) * (zs[i]'hiz).im := by simp
    rw [hre_mul, him_mul]
    have hmul_int : ∀ x y : ℤ, ((Int.mul x y : ℤ) : ℝ) = (x : ℝ) * (y : ℝ) := fun x y => by
      change ((x * y : ℤ) : ℝ) = (x : ℝ) * (y : ℝ)
      exact Int.cast_mul x y
    by_cases hc : 0 ≤ cs[i]'(by omega)
    · have hb : intLeB 0 (cs[i]'(by omega)) = true := (intLeB_eq_true_iff _ _).mpr hc
      have hcr : (0 : ℝ) ≤ (cs[i]'(by omega) : ℝ) := by exact_mod_cast hc
      simp only [hb, ↓reduceIte, hmul_int]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hmem_i.1.1 hcr
      · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hmem_i.1.2 hcr
      · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hmem_i.2.1 hcr
      · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hmem_i.2.2 hcr
    · have hb : intLeB 0 (cs[i]'(by omega)) = false := by
        cases hq : intLeB 0 (cs[i]'(by omega))
        · rfl
        · exact (hc ((intLeB_eq_true_iff _ _).mp hq)).elim
      have hcr : (cs[i]'(by omega) : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hc
      simp only [hb, Bool.false_eq_true, ↓reduceIte, hmul_int]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hmem_i.1.2 hcr
      · rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hmem_i.1.1 hcr
      · rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hmem_i.2.2 hcr
      · rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hmem_i.2.1 hcr
  have hsum_eq : scaledZs.sum =
      (iScale : ℂ) * ∑ i : Fin zs.length, (((cs[i.val]'(by omega) : ℝ) / (iScale : ℝ)) : ℂ) * zs[i.val] := by
    have h1s : scaledZs.sum = ∑ i : Fin zs.length, ((cs[i.val]'(by omega) : ℤ) : ℂ) * zs[i.val] := by
      unfold scaledZs
      rw [← Fin.sum_univ_def]
    rw [h1s, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hne : (iScale : ℂ) ≠ 0 := by
      exact_mod_cast iScale_pos.ne'
    push_cast
    field_simp [hne]
  rw [hsum_eq] at hacc
  unfold CBox.divScale
  unfold CBox.mem IBox.mem at hacc ⊢
  have hspos : (0 : ℝ) < (iScale : ℝ) := by exact_mod_cast iScale_pos
  have hre_s : ((iScale : ℂ) * ∑ i : Fin zs.length,
      (((cs[i.val]'(by omega) : ℝ) / (iScale : ℝ)) : ℂ) * zs[i.val]).re =
      (iScale : ℝ) * (∑ i : Fin zs.length,
        (((cs[i.val]'(by omega) : ℝ) / (iScale : ℝ)) : ℂ) * zs[i.val]).re := by
    have : (iScale : ℂ) = ((iScale : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
  have him_s : ((iScale : ℂ) * ∑ i : Fin zs.length,
      (((cs[i.val]'(by omega) : ℝ) / (iScale : ℝ)) : ℂ) * zs[i.val]).im =
      (iScale : ℝ) * (∑ i : Fin zs.length,
        (((cs[i.val]'(by omega) : ℝ) / (iScale : ℝ)) : ℂ) * zs[i.val]).im := by
    have : (iScale : ℂ) = ((iScale : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.im_ofReal_mul]
  rw [hre_s] at hacc
  rw [him_s] at hacc
  have hisc_ne : (iScale : ℤ) ≠ 0 := by decide
  have hfdiv_le : ∀ a : ℤ, ((fdivNat a iScaleNat : ℤ) : ℝ) / (iScale : ℝ) ≤ (a : ℝ) / (iScale : ℝ) / (iScale : ℝ) := by
    intro a
    rw [fdivNat_eq_ediv a iScaleNat_pos, iScaleNat_cast]
    have hle : ((a / iScale : ℤ) : ℝ) * (iScale : ℝ) ≤ (a : ℝ) := by
      exact_mod_cast Int.ediv_mul_le a hisc_ne
    rw [div_div, div_le_div_iff₀ hspos (mul_pos hspos hspos)]
    nlinarith
  have hcdiv_ge : ∀ a : ℤ, (a : ℝ) / (iScale : ℝ) / (iScale : ℝ) ≤ ((cdivNat a iScaleNat : ℤ) : ℝ) / (iScale : ℝ) := by
    intro a
    rw [cdivNat_eq_intDivCeil a iScaleNat_pos, iScaleNat_cast]
    have hge : (a : ℝ) ≤ ((intDivCeil a iScale : ℤ) : ℝ) * (iScale : ℝ) := by
      unfold intDivCeil
      have h1 := Int.ediv_mul_le (-a) hisc_ne
      have h1r : (((-a) / iScale : ℤ) : ℝ) * (iScale : ℝ) ≤ (-a : ℝ) := by exact_mod_cast h1
      push_cast; linarith
    rw [div_div, div_le_div_iff₀ (mul_pos hspos hspos) hspos]
    nlinarith
  have hre1 : (acc.re.lo : ℝ) / (iScale : ℝ) / (iScale : ℝ) ≤
      (∑ i : Fin zs.length, (((cs[i.val]'(by omega) : ℝ) / (iScale : ℝ)) : ℂ) * zs[i.val]).re := by
    rw [div_le_iff₀ hspos]; linarith [hacc.1.1]
  have hre2 : (∑ i : Fin zs.length, (((cs[i.val]'(by omega) : ℝ) / (iScale : ℝ)) : ℂ) * zs[i.val]).re ≤
      (acc.re.hi : ℝ) / (iScale : ℝ) / (iScale : ℝ) := by
    rw [le_div_iff₀ hspos]; linarith [hacc.1.2]
  have him1 : (acc.im.lo : ℝ) / (iScale : ℝ) / (iScale : ℝ) ≤
      (∑ i : Fin zs.length, (((cs[i.val]'(by omega) : ℝ) / (iScale : ℝ)) : ℂ) * zs[i.val]).im := by
    rw [div_le_iff₀ hspos]; linarith [hacc.2.1]
  have him2 : (∑ i : Fin zs.length, (((cs[i.val]'(by omega) : ℝ) / (iScale : ℝ)) : ℂ) * zs[i.val]).im ≤
      (acc.im.hi : ℝ) / (iScale : ℝ) / (iScale : ℝ) := by
    rw [le_div_iff₀ hspos]; linarith [hacc.2.2]
  exact ⟨⟨(hfdiv_le _).trans hre1, hre2.trans (hcdiv_ge _)⟩,
         ⟨(hfdiv_le _).trans him1, him2.trans (hcdiv_ge _)⟩⟩

end MomentTaylorEngine

end PrimeGap186
