import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJReduction

open scoped BigOperators

namespace PrimeGap186

section TrialJDFTBridge

/-- Generating polynomial of `f j * midpoint(j)^e` truncated to `N_tr`. -/
noncomputable def shellGenPolyN (N_tr : ℕ) (f : ℕ → ℝ) (e : ℕ) (z : ℂ) : ℂ :=
  genPoly N_tr (fun j => f j * (trialCellMidpoint j : ℝ) ^ e) z

/-- Generating polynomial of a block tuple `B` in dimension 39 for weight `f` truncated to `N_tr`. -/
noncomputable def blockGenPoly39 (N_tr : ℕ) (f : ℕ → ℝ) (B : List ℕ) (z : ℂ) : ℂ :=
  (B.map (fun e => shellGenPolyN N_tr f e z)).prod * (shellGenPolyN N_tr f 0 z) ^ (39 - B.length)

lemma blockGenPoly39_perm (N_tr : ℕ) (f : ℕ → ℝ) {B₁ B₂ : List ℕ} (hp : B₁.Perm B₂) (z : ℂ) :
    blockGenPoly39 N_tr f B₁ z = blockGenPoly39 N_tr f B₂ z := by
  unfold blockGenPoly39
  rw [(hp.map (fun e => shellGenPolyN N_tr f e z)).prod_eq, hp.length_eq]

lemma blockGenPoly39_sortNatList (N_tr : ℕ) (f : ℕ → ℝ) (B : List ℕ) (z : ℂ) :
    blockGenPoly39 N_tr f (sortNatList B) z = blockGenPoly39 N_tr f B z :=
  blockGenPoly39_perm N_tr f (sortNatList_perm B) z

lemma shellGenPolyN_conj {M : ℕ} (hM : 0 < M) (σ : ℝ) (N_tr : ℕ) (f : ℕ → ℝ) (e : ℕ)
    {m : ℕ} (hm : m ≤ M) :
    shellGenPolyN N_tr f e (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ (M - m)) =
      star (shellGenPolyN N_tr f e (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m)) := by
  unfold shellGenPolyN genPoly
  rw [Complex.star_def, map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_mul, Complex.conj_ofReal, map_pow, map_mul]
  have hexp : star (Complex.exp (-(σ : ℂ))) = Complex.exp (-(σ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_neg, Complex.conj_ofReal]
  have hrot : rootOfUnity M ^ (M - m) = star (rootOfUnity M ^ m) := by
    have h := rootOfUnity_zpow_conj hM 1 hm
    simp only [zpow_one] at h
    exact h
  rw [Complex.star_def] at hexp hrot
  rw [hexp, hrot]

lemma blockGenPoly39_conj {M : ℕ} (hM : 0 < M) (σ : ℝ) (N_tr : ℕ) (f : ℕ → ℝ) (B : List ℕ)
    {m : ℕ} (hm : m ≤ M) :
    blockGenPoly39 N_tr f B (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ (M - m)) =
      star (blockGenPoly39 N_tr f B (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m)) := by
  unfold blockGenPoly39
  rw [Complex.star_def, map_mul, map_pow, ← Complex.star_def, ← Complex.star_def,
    shellGenPolyN_conj hM σ N_tr f 0 hm]
  congr 1
  induction B with
  | nil => simp
  | cons e rest ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
        Complex.star_def, map_mul, ← Complex.star_def, ← Complex.star_def,
        shellGenPolyN_conj hM σ N_tr f e hm, ih]

lemma blockGenPoly39_eq_genPoly_blockConv (N_tr : ℕ) (f : ℕ → ℝ) (B : List ℕ) (hB : B.length ≤ 39)
    (z : ℂ) :
    blockGenPoly39 N_tr f B z =
      genPoly (39 * N_tr + 1) (blockConv 39 (truncSeq N_tr f) B) z := by
  have haux := genPoly_blockConv (N := N_tr) f z 39 B hB
  rw [haux]
  unfold blockGenPoly39 shellGenPolyN
  have h0 : genPoly N_tr (fun j => f j * (trialCellMidpoint j : ℝ) ^ 0) z = genPoly N_tr f z := by
    unfold genPoly
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [pow_zero, mul_one]
  rw [h0]
  congr 1
  induction B with
  | nil => simp
  | cons e rest ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [ih]

/-- Positive-real evaluation identity: `∑ n < 39*N_tr+1, blockConv 39 (truncSeq N_tr f) B n * exp(-σ'*n)`
equals `(blockGenPoly39 N_tr f B (exp(-σ'))).re`. -/
lemma blockConv_exp_sum_eq_blockGenPoly39 (N_tr : ℕ) (f : ℕ → ℝ) (B : List ℕ) (hB : B.length ≤ 39)
    (σ' : ℝ) :
    (∑ n ∈ Finset.range (39 * N_tr + 1),
      blockConv 39 (truncSeq N_tr f) B n * Real.exp (-σ' * (n : ℝ))) =
    (blockGenPoly39 N_tr f B (Complex.exp (-(σ' : ℂ)))).re := by
  rw [blockGenPoly39_eq_genPoly_blockConv N_tr f B hB]
  unfold genPoly
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [← Complex.exp_nat_mul]
  have hexp : Complex.exp ((n : ℂ) * -(σ' : ℂ)) = ((Real.exp (-σ' * (n : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    refine congrArg Complex.exp ?_
    push_cast; ring
  rw [hexp, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Tilted radial DFT weight for a general 11×11 radial-angular weight matrix `W` on `[0, N_tr)`. -/
noncomputable def jRadialDFT (M : ℕ) (σ : ℝ) (N_tr : ℕ) (W : Fin 11 → Fin 11 → ℕ → ℝ)
    (s₁ s₂ : Fin 11) (m : ℕ) : ℂ :=
  ∑ r ∈ Finset.range N_tr,
    ((W s₁ s₂ r : ℝ) : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity M ^ (-(r : ℤ))) ^ m

lemma jRadialDFT_conj {M : ℕ} (hM : 0 < M) (σ : ℝ) (N_tr : ℕ) (W : Fin 11 → Fin 11 → ℕ → ℝ)
    (s₁ s₂ : Fin 11) {m : ℕ} (hm : m ≤ M) :
    jRadialDFT M σ N_tr W s₁ s₂ (M - m) = star (jRadialDFT M σ N_tr W s₁ s₂ m) := by
  unfold jRadialDFT
  rw [Complex.star_def, map_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [map_mul, map_mul, Complex.conj_ofReal]
  have hexp : star (Complex.exp ((σ : ℂ) * (r : ℂ))) = Complex.exp ((σ : ℂ) * (r : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_natCast]
  have hrot : (rootOfUnity M ^ (-(r : ℤ))) ^ (M - m) = star ((rootOfUnity M ^ (-(r : ℤ))) ^ m) :=
    rootOfUnity_zpow_conj hM (-(r : ℤ)) hm
  rw [Complex.star_def] at hexp hrot
  rw [hexp, hrot]

/-- Frequency-`m` DFT term for a 39-dimensional single-cap sum `jCapSum N_tr f W`. -/
noncomputable def jFreqTerm (M : ℕ) (σ : ℝ) (N_tr : ℕ) (f : ℕ → ℝ)
    (W : Fin 11 → Fin 11 → ℕ → ℝ) (m : ℕ) : ℂ :=
  ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
    jRadialDFT M σ N_tr W s₁ s₂ m *
      ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
        (p.1 : ℂ) * blockGenPoly39 N_tr f p.2 (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m))).sum

lemma jFreqTerm_conj {M : ℕ} (hM : 0 < M) (σ : ℝ) (N_tr : ℕ) (f : ℕ → ℝ)
    (W : Fin 11 → Fin 11 → ℕ → ℝ) {m : ℕ} (hm : m ≤ M) :
    jFreqTerm M σ N_tr f W (M - m) = star (jFreqTerm M σ N_tr f W m) := by
  unfold jFreqTerm
  rw [Complex.star_def, map_sum]
  refine Finset.sum_congr rfl (fun s₁ _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun s₂ _ => ?_)
  rw [map_mul, ← Complex.star_def, ← Complex.star_def, jRadialDFT_conj hM σ N_tr W s₁ s₂ hm]
  congr 1
  have hlist : ∀ (L : List (ℝ × List ℕ)),
      (L.map (fun p => (p.1 : ℂ) * blockGenPoly39 N_tr f p.2
        (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ (M - m)))).sum =
      star (L.map (fun p => (p.1 : ℂ) * blockGenPoly39 N_tr f p.2
        (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m))).sum := by
    intro L
    induction L with
    | nil => simp
    | cons p ps ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
          Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
          ← Complex.star_def, ← Complex.star_def,
          blockGenPoly39_conj hM σ N_tr f p.2 hm, ih]
  exact hlist _

private lemma jFreqTerm_eq_genPoly (M : ℕ) (σ : ℝ) (N_tr D : ℕ) (hN : 0 < N_tr)
    (hD_eq : 39 * N_tr + 1 = D) (f : ℕ → ℝ) (W : Fin 11 → Fin 11 → ℕ → ℝ) (m : ℕ) :
    jFreqTerm M σ N_tr f W m =
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (∑ r ∈ Finset.Icc 0 (N_tr - 1),
          ((W s₁ s₂ r : ℝ) : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) *
            (rootOfUnity M ^ (-(r : ℤ))) ^ m) *
        ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          (p.1 : ℂ) * ∑ n ∈ Finset.range D,
            (blockConv 39 (truncSeq N_tr f) p.2 n : ℂ) *
              Complex.exp ((-(σ : ℂ)) * (n : ℂ)) * (rootOfUnity M ^ (n : ℤ)) ^ m)).sum := by
  have hrange : Finset.range N_tr = Finset.Icc 0 (N_tr - 1) := by
    ext r; simp only [Finset.mem_range, Finset.mem_Icc]; omega
  unfold jFreqTerm jRadialDFT
  refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₂ _ => ?_))
  refine congrArg₂ (· * ·) (by rw [hrange]) ?_
  refine congrArg List.sum (List.map_congr_left (fun p hp => ?_))
  have hlen : p.2.length ≤ 39 := expandSignature_length_le 39 _ p hp
  have hbg := blockGenPoly39_eq_genPoly_blockConv N_tr f p.2 hlen (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m)
  rw [hD_eq] at hbg
  rw [hbg]
  refine congrArg (_ * ·) ?_
  unfold genPoly
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [mul_pow, ← Complex.exp_nat_mul, ← rootOfUnity_pos_comm]
  have hexp : (n : ℂ) * -(σ : ℂ) = (-(σ : ℂ)) * (n : ℂ) := by ring
  rw [hexp]
  ring

private lemma jCapSum_eq_expanded (N_tr : ℕ) (hN : 0 < N_tr) (f : ℕ → ℝ)
    (W : Fin 11 → Fin 11 → ℕ → ℝ) :
    jCapSum N_tr f W =
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          p.1 * ∑ r ∈ Finset.Icc 0 (N_tr - 1),
            W s₁ s₂ r * blockConv 39 (truncSeq N_tr f) p.2 r)).sum := by
  have hrange : Finset.range N_tr = Finset.Icc 0 (N_tr - 1) := by
    ext r; simp only [Finset.mem_range, Finset.mem_Icc]; omega
  unfold jCapSum
  rw [hrange, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s₁ _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s₂ _ => ?_)
  have hcm : ∀ r ∈ Finset.Icc 0 (N_tr - 1),
      W s₁ s₂ r * cellMoment 39 (truncSeq N_tr f) (trialAngularSignature s₁ + trialAngularSignature s₂) r =
      ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
        p.1 * (W s₁ s₂ r * blockConv 39 (truncSeq N_tr f) p.2 r))).sum := by
    intro r _
    rw [trialAngularSignature_eq_coe, trialAngularSignature_eq_coe]
    have hcoe : (trialAngularList s₁ : Multiset ℕ) + (trialAngularList s₂ : Multiset ℕ) =
        ((trialAngularList s₁ ++ trialAngularList s₂ : List ℕ) : Multiset ℕ) :=
      (Multiset.coe_add _ _).symm
    rw [hcoe, cellMoment_eq_sum_blockConv]
    have hlmul : ∀ (c : ℝ) (L : List (ℝ × List ℕ)),
        c * (L.map (fun p => p.1 * blockConv 39 (truncSeq N_tr f) p.2 r)).sum =
        (L.map (fun p => p.1 * (c * blockConv 39 (truncSeq N_tr f) p.2 r))).sum := by
      intro c L; induction L with
      | nil => simp only [List.map_nil, List.sum_nil, mul_zero]
      | cons p ps ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]; ring
    exact hlmul _ _
  rw [Finset.sum_congr rfl hcm]
  have hswap_list : ∀ (L : List (ℝ × List ℕ)),
      ∑ r ∈ Finset.Icc 0 (N_tr - 1),
        (L.map (fun p => p.1 * (W s₁ s₂ r * blockConv 39 (truncSeq N_tr f) p.2 r))).sum =
      (L.map (fun p => p.1 * ∑ r ∈ Finset.Icc 0 (N_tr - 1),
        W s₁ s₂ r * blockConv 39 (truncSeq N_tr f) p.2 r)).sum := by
    intro L; induction L with
    | nil => simp only [List.map_nil, List.sum_nil, Finset.sum_const_zero]
    | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
  exact hswap_list _

private lemma jDFT_eq_expanded {M : ℕ} (hMpos : 0 < M) (σ : ℝ) (N_tr D : ℕ) (hN : 0 < N_tr)
    (hD_eq : 39 * N_tr + 1 = D) (f : ℕ → ℝ) (W : Fin 11 → Fin 11 → ℕ → ℝ) :
    (1 / (M : ℝ)) * (∑ m ∈ Finset.range M, jFreqTerm M σ N_tr f W m).re =
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          p.1 * ∑ r ∈ Finset.Icc 0 (N_tr - 1),
            W s₁ s₂ r *
            ∑ n ∈ Finset.range D,
              if (M : ℤ) ∣ ((n : ℤ) - (r : ℤ)) then
                blockConv 39 (truncSeq N_tr f) p.2 n * Real.exp (σ * ((r : ℝ) - (n : ℝ)))
              else 0)).sum := by
  have hfreq_rew : ∀ m ∈ Finset.range M,
      jFreqTerm M σ N_tr f W m =
        ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc 0 (N_tr - 1),
            ((W s₁ s₂ r : ℝ) : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) *
              (rootOfUnity M ^ (-(r : ℤ))) ^ m) *
          ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
            (p.1 : ℂ) * ∑ n ∈ Finset.range D,
              (blockConv 39 (truncSeq N_tr f) p.2 n : ℂ) *
                Complex.exp ((-(σ : ℂ)) * (n : ℂ)) * (rootOfUnity M ^ (n : ℤ)) ^ m)).sum :=
    fun m _ => jFreqTerm_eq_genPoly M σ N_tr D hN hD_eq f W m
  rw [Finset.sum_congr rfl hfreq_rew, Finset.sum_comm, Complex.re_sum, Finset.mul_sum]
  clear hfreq_rew
  refine Finset.sum_congr rfl (fun s₁ _ => ?_)
  rw [Finset.sum_comm, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s₂ _ => ?_)
  set R_fn : ℕ → ℝ := fun r => W s₁ s₂ r
  have hswap_m : ∀ (L : List (ℝ × List ℕ)),
      (1 / (M : ℝ)) * (∑ m ∈ Finset.range M,
        (∑ r ∈ Finset.Icc 0 (N_tr - 1),
          (R_fn r : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity M ^ (-(r : ℤ))) ^ m) *
        (L.map (fun p => (p.1 : ℂ) * ∑ n ∈ Finset.range D,
          (blockConv 39 (truncSeq N_tr f) p.2 n : ℂ) *
            Complex.exp ((-(σ : ℂ)) * (n : ℂ)) * (rootOfUnity M ^ (n : ℤ)) ^ m)).sum).re =
      (L.map (fun p => p.1 * ∑ r ∈ Finset.Icc 0 (N_tr - 1), R_fn r *
        ∑ n ∈ Finset.range D,
          if (M : ℤ) ∣ ((n : ℤ) - (r : ℤ)) then
            blockConv 39 (truncSeq N_tr f) p.2 n * Real.exp (σ * ((r : ℝ) - (n : ℝ)))
          else 0)).sum := by
    intro L; induction L with
    | nil => simp only [List.map_nil, List.sum_nil, mul_zero, Finset.sum_const_zero, Complex.zero_re]
    | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, Complex.add_re, ih]
        refine congrArg (· + _) ?_
        have hpull : (∑ m ∈ Finset.range M,
            (∑ r ∈ Finset.Icc 0 (N_tr - 1),
              (R_fn r : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity M ^ (-(r : ℤ))) ^ m) *
            ((p.1 : ℂ) * ∑ n ∈ Finset.range D,
              (blockConv 39 (truncSeq N_tr f) p.2 n : ℂ) *
                Complex.exp ((-(σ : ℂ)) * (n : ℂ)) * (rootOfUnity M ^ (n : ℤ)) ^ m)) =
            (p.1 : ℂ) * ∑ m ∈ Finset.range M,
              (∑ r ∈ Finset.Icc 0 (N_tr - 1),
                (R_fn r : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity M ^ (-(r : ℤ))) ^ m) *
              (∑ n ∈ Finset.range D,
                (blockConv 39 (truncSeq N_tr f) p.2 n : ℂ) *
                  Complex.exp ((-(σ : ℂ)) * (n : ℂ)) * (rootOfUnity M ^ (n : ℤ)) ^ m) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          ring
        rw [hpull, Complex.re_ofReal_mul]
        have hid := dft_radial_identity (D := D) hMpos σ (r1 := 0) (r2 := N_tr - 1)
          R_fn (blockConv 39 (truncSeq N_tr f) p.2)
        rw [← hid]
        ring
  exact hswap_m _

/-- Exact DFT-minus-aliasing bound for `jCapSum N_tr f W` with general `σ' ≤ σ`. -/
theorem jCapSum_sub_dft_abs_le {M : ℕ} (hMpos : 0 < M) {σ σ' : ℝ} (hσ' : σ' ≤ σ)
    {N_tr : ℕ} (hN_pos : 0 < N_tr) (hNM : N_tr ≤ M)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j) (W : Fin 11 → Fin 11 → ℕ → ℝ) :
    |(1 / (M : ℝ)) * (∑ m ∈ Finset.range M, jFreqTerm M σ N_tr f W m).re -
      jCapSum N_tr f W| ≤
      Real.exp (-(σ - σ') * (M : ℝ)) *
        ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.range N_tr, |W s₁ s₂ r| * Real.exp (σ * (r : ℝ))) *
          ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
            |p.1| * (blockGenPoly39 N_tr f p.2 (Complex.exp (-(σ' : ℂ)))).re)).sum := by
  have hrange : Finset.range N_tr = Finset.Icc 0 (N_tr - 1) := by
    ext r; simp only [Finset.mem_range, Finset.mem_Icc]; omega
  generalize hD_eq : 39 * N_tr + 1 = D
  rw [jDFT_eq_expanded hMpos σ N_tr D hN_pos hD_eq f W, jCapSum_eq_expanded N_tr hN_pos f W,
    ← Finset.sum_sub_distrib]
  have hsub : ∀ s₁ : Fin 11,
      (∑ s₂ : Fin 11, ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
        p.1 * ∑ r ∈ Finset.Icc 0 (N_tr - 1), W s₁ s₂ r *
          ∑ n ∈ Finset.range D,
            if (M : ℤ) ∣ ((n : ℤ) - (r : ℤ)) then
              blockConv 39 (truncSeq N_tr f) p.2 n * Real.exp (σ * ((r : ℝ) - (n : ℝ)))
            else 0)).sum) -
      (∑ s₂ : Fin 11, ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
        p.1 * ∑ r ∈ Finset.Icc 0 (N_tr - 1), W s₁ s₂ r *
          blockConv 39 (truncSeq N_tr f) p.2 r)).sum) =
      ∑ s₂ : Fin 11, ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
        p.1 * ((∑ r ∈ Finset.Icc 0 (N_tr - 1), W s₁ s₂ r *
          ∑ n ∈ Finset.range D,
            if (M : ℤ) ∣ ((n : ℤ) - (r : ℤ)) then
              blockConv 39 (truncSeq N_tr f) p.2 n * Real.exp (σ * ((r : ℝ) - (n : ℝ)))
            else 0) -
          ∑ r ∈ Finset.Icc 0 (N_tr - 1), W s₁ s₂ r *
            blockConv 39 (truncSeq N_tr f) p.2 r))).sum := by
    intro s₁
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun s₂ _ => ?_)
    have hsub_list : ∀ (L : List (ℝ × List ℕ)) (g₁ g₂ : ℝ × List ℕ → ℝ),
        (L.map g₁).sum - (L.map g₂).sum = (L.map (fun p => g₁ p - g₂ p)).sum := by
      intro L g₁ g₂; induction L with
      | nil => simp only [List.map_nil, List.sum_nil, sub_self]
      | cons p ps ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring
    rw [hsub_list]
    refine congrArg List.sum (List.map_congr_left (fun p _ => ?_))
    rw [← mul_sub]
  simp_rw [hsub]
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun s₁ _ => ?_))
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun s₂ _ => ?_))
  set R_fn : ℕ → ℝ := fun r => W s₁ s₂ r
  set E_M : ℝ := Real.exp (-(σ - σ') * (M : ℝ))
  set R_sum : ℝ := ∑ r ∈ Finset.range N_tr, |R_fn r| * Real.exp (σ * (r : ℝ))
  have hlist_abs : ∀ (L : List (ℝ × List ℕ)),
      (∀ p ∈ L, p.2.length ≤ 39) →
      |(L.map (fun p => p.1 * ((∑ r ∈ Finset.Icc 0 (N_tr - 1), R_fn r *
          ∑ n ∈ Finset.range D,
            if (M : ℤ) ∣ ((n : ℤ) - (r : ℤ)) then
              blockConv 39 (truncSeq N_tr f) p.2 n * Real.exp (σ * ((r : ℝ) - (n : ℝ)))
            else 0) -
        ∑ r ∈ Finset.Icc 0 (N_tr - 1), R_fn r * blockConv 39 (truncSeq N_tr f) p.2 r))).sum| ≤
      E_M * (R_sum * (L.map (fun p => |p.1| * (blockGenPoly39 N_tr f p.2 (Complex.exp (-(σ' : ℂ)))).re)).sum) := by
    intro L hL
    induction L with
    | nil => simp only [List.map_nil, List.sum_nil, abs_zero, mul_zero, le_rfl]
    | cons p ps ih =>
        have hp_len : p.2.length ≤ 39 := hL p (by simp)
        have hps_len : ∀ q ∈ ps, q.2.length ≤ 39 := fun q hq => hL q (by simp [hq])
        simp only [List.map_cons, List.sum_cons, mul_add]
        refine (abs_add_le _ _).trans (add_le_add ?_ (ih hps_len))
        rw [abs_mul]
        have hal := dft_aliasing_abs_le (D := D) hMpos hσ'
          (r1 := 0) (r2 := N_tr - 1) (by omega) (by omega)
          R_fn (blockConv 39 (truncSeq N_tr f) p.2)
          (fun n => blockConv_nonneg (truncSeq_nonneg hf_nn) 39 p.2 n)
        rw [← hrange] at hal
        have hbg : ∑ n ∈ Finset.range D, blockConv 39 (truncSeq N_tr f) p.2 n * Real.exp (-σ' * (n : ℝ)) =
            (blockGenPoly39 N_tr f p.2 (Complex.exp (-(σ' : ℂ)))).re := by
          rw [← hD_eq]
          exact blockConv_exp_sum_eq_blockGenPoly39 N_tr f p.2 hp_len σ'
        rw [hbg] at hal
        refine (mul_le_mul_of_nonneg_left hal (abs_nonneg p.1)).trans_eq ?_
        dsimp only [E_M, R_sum]
        ring
  exact hlist_abs _ (expandSignature_length_le 39 _)

/-- Maximum block length in `expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)` is 6. -/
lemma expandSignature39_trial_length_le_6 (s₁ s₂ : Fin 11) :
    ∀ p ∈ expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂), p.2.length ≤ 6 := by
  have haux : ∀ (d : ℕ) (L acc : List ℕ) (p : ℝ × List ℕ),
      p ∈ expandFrom d acc L → p.2.length ≤ L.length + acc.length := by
    intro d L
    induction L with
    | nil =>
        intro acc p hp
        simp only [expandFrom, List.mem_singleton] at hp
        subst hp; simp
    | cons e rest ih =>
        intro acc p hp
        simp only [expandFrom, List.mem_append, List.mem_flatMap] at hp
        rcases hp with hp1 | ⟨idx, _, hq⟩
        · split_ifs at hp1
          · rw [List.mem_map] at hp1
            rcases hp1 with ⟨q, hq, rfl⟩
            have h := ih (e :: acc) q hq
            simp only [List.length_cons] at h ⊢; omega
          · simp at hp1
        · have h := ih (acc.set idx.val (acc.get idx + e)) p hq
          simp only [List.length_set, List.length_cons] at h ⊢; omega
  intro p hp
  have h1 := haux 39 (trialAngularList s₁ ++ trialAngularList s₂) [] p hp
  have hs : ∀ s : Fin 11, (trialAngularList s).length ≤ 3 := by
    intro s; fin_cases s <;> decide
  have hlen : (trialAngularList s₁ ++ trialAngularList s₂).length ≤ 6 := by
    rw [List.length_append]
    have := hs s₁; have := hs s₂; omega
  simp only [List.length_nil, add_zero] at h1
  omega

/-- General `|P_0(z_m)|^33` tail bound for `‖jFreqTerm M σ N_tr f W m‖`. -/
theorem norm_jFreqTerm_le_of_P0_33 {M N_tr m : ℕ} {σ : ℝ}
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j) (W : Fin 11 → Fin 11 → ℕ → ℝ)
    {R_bd : Fin 11 → Fin 11 → ℝ} {P_bd : ℕ → ℝ}
    (hR : ∀ s₁ s₂, ∑ r ∈ Finset.range N_tr, |W s₁ s₂ r| * Real.exp (σ * (r : ℝ)) ≤ R_bd s₁ s₂)
    (hP_nn : ∀ e, 0 ≤ P_bd e)
    (hP : ∀ e, ∑ j ∈ Finset.range N_tr, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-σ * (j : ℝ)) ≤ P_bd e) :
    ‖jFreqTerm M σ N_tr f W m‖ ≤
      (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, R_bd s₁ s₂ *
        ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          |p.1| * (p.2.map P_bd).prod * (P_bd 0) ^ (6 - p.2.length))).sum) *
      ‖shellGenPolyN N_tr f 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m)‖ ^ 33 := by
  set z : ℂ := Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m
  have hrad_norm : ∀ s₁ s₂ : Fin 11, ‖jRadialDFT M σ N_tr W s₁ s₂ m‖ ≤ R_bd s₁ s₂ := by
    intro s₁ s₂
    refine le_trans ?_ (hR s₁ s₂)
    unfold jRadialDFT
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r _ => ?_))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
      norm_zpow, rootOfUnity_norm, one_zpow, one_pow, mul_one]
    have hexp : ‖Complex.exp ((σ : ℂ) * (r : ℂ))‖ = Real.exp (σ * (r : ℝ)) := by
      have harg : (σ : ℂ) * (r : ℂ) = ((σ * (r : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [harg, Complex.norm_exp_ofReal]
    rw [hexp]
  have hP_norm : ∀ e : ℕ, ‖shellGenPolyN N_tr f e z‖ ≤ P_bd e := by
    intro e
    refine le_trans ?_ (hP e)
    unfold shellGenPolyN genPoly
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    have hz_norm : ‖z‖ = Real.exp (-σ) := by
      dsimp [z]
      rw [norm_mul, norm_pow, rootOfUnity_norm, one_pow, mul_one]
      have harg : -(σ : ℂ) = ((-σ : ℝ) : ℂ) := by push_cast; rfl
      rw [harg, Complex.norm_exp_ofReal]
    rw [hz_norm, ← Real.exp_nat_mul]
    have hnn : 0 ≤ f j * (trialCellMidpoint j : ℝ) ^ e := by
      have hm : 0 ≤ (trialCellMidpoint j : ℝ) := by
        have hh := trialMesh_pos.le
        unfold trialCellMidpoint; push_cast; positivity
      exact mul_nonneg (hf_nn j) (pow_nonneg hm e)
    rw [abs_of_nonneg hnn]
    have hmul : (j : ℝ) * -σ = -σ * (j : ℝ) := by ring
    rw [hmul]
  have hR_nn : ∀ s₁ s₂, 0 ≤ R_bd s₁ s₂ := fun s₁ s₂ => (norm_nonneg _).trans (hrad_norm s₁ s₂)
  unfold jFreqTerm
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s₁ _ => ?_))
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s₂ _ => ?_))
  rw [norm_mul, mul_assoc]
  refine mul_le_mul (hrad_norm s₁ s₂) ?_ (norm_nonneg _) (hR_nn s₁ s₂)
  have hlist : ∀ (L : List (ℝ × List ℕ)),
      (∀ p ∈ L, p.2.length ≤ 6) →
      ‖(L.map (fun p => (p.1 : ℂ) * blockGenPoly39 N_tr f p.2 z)).sum‖ ≤
        (L.map (fun p => |p.1| * (p.2.map P_bd).prod * (P_bd 0) ^ (6 - p.2.length))).sum *
        ‖shellGenPolyN N_tr f 0 z‖ ^ 33 := by
    intro L hL
    induction L with
    | nil => simp
    | cons p ps ih =>
        have hp6 : p.2.length ≤ 6 := hL p (by simp)
        have hps6 : ∀ q ∈ ps, q.2.length ≤ 6 := fun q hq => hL q (by simp [hq])
        simp only [List.map_cons, List.sum_cons, add_mul]
        refine (norm_add_le _ _).trans (add_le_add ?_ (ih hps6))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        unfold blockGenPoly39
        rw [norm_mul, norm_pow]
        have hsplit : 39 - p.2.length = (6 - p.2.length) + 33 := by omega
        rw [hsplit, pow_add]
        have hprod : ‖(p.2.map (fun e => shellGenPolyN N_tr f e z)).prod‖ ≤ (p.2.map P_bd).prod := by
          clear hL hp6 hps6 hsplit
          induction p.2 with
          | nil => simp
          | cons e rest ihB =>
              simp only [List.map_cons, List.prod_cons, norm_mul]
              exact mul_le_mul (hP_norm e) ihB (norm_nonneg _) (hP_nn e)
        have hpow : ‖shellGenPolyN N_tr f 0 z‖ ^ (6 - p.2.length) ≤ (P_bd 0) ^ (6 - p.2.length) :=
          pow_le_pow_left₀ (norm_nonneg _) (hP_norm 0) _
        have h1 : ‖(p.2.map (fun e => shellGenPolyN N_tr f e z)).prod‖ *
            ‖shellGenPolyN N_tr f 0 z‖ ^ (6 - p.2.length) ≤
            (p.2.map P_bd).prod * (P_bd 0) ^ (6 - p.2.length) :=
          mul_le_mul hprod hpow (pow_nonneg (norm_nonneg _) _)
            (List.prod_nonneg (by intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨e, _, rfl⟩; exact hP_nn e))
        calc |p.1| * (‖(p.2.map (fun e => shellGenPolyN N_tr f e z)).prod‖ *
                (‖shellGenPolyN N_tr f 0 z‖ ^ (6 - p.2.length) * ‖shellGenPolyN N_tr f 0 z‖ ^ 33))
            = |p.1| * (‖(p.2.map (fun e => shellGenPolyN N_tr f e z)).prod‖ *
                ‖shellGenPolyN N_tr f 0 z‖ ^ (6 - p.2.length)) * ‖shellGenPolyN N_tr f 0 z‖ ^ 33 := by ring
          _ ≤ |p.1| * ((p.2.map P_bd).prod * (P_bd 0) ^ (6 - p.2.length)) *
                ‖shellGenPolyN N_tr f 0 z‖ ^ 33 := by
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) 33)
              exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ = |p.1| * (p.2.map P_bd).prod * (P_bd 0) ^ (6 - p.2.length) *
                ‖shellGenPolyN N_tr f 0 z‖ ^ 33 := by ring
  exact hlist _ (expandSignature39_trial_length_le_6 s₁ s₂)

/-- Abel summation bound for `‖shellGenPolyN N_tr f 0 (exp(-σ) * rootOfUnity M ^ m)‖`
for any nonnegative antitone weight `f`. -/
theorem norm_shellGenPolyN_zero_abel_le {M N_tr m : ℕ} (hN : 0 < N_tr)
    (hm0 : 0 < m) (hmM : m < M) {σ : ℝ} (hσ : 0 ≤ σ)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j) (hf_anti : ∀ j₁ j₂, j₁ ≤ j₂ → f j₂ ≤ f j₁) :
    ‖shellGenPolyN N_tr f 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m)‖ ≤
      f 0 / Real.sin (Real.pi * (m : ℝ) / (M : ℝ)) := by
  have hMpos : 0 < M := lt_trans hm0 hmM
  have hMr_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  set θ : ℝ := 2 * Real.pi * (m : ℝ) / (M : ℝ)
  have hθ0 : 0 < θ := by
    dsimp [θ]
    have hmr : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
    positivity
  have hθ2pi : θ < 2 * Real.pi := by
    dsimp [θ]
    rw [div_lt_iff₀ hMr_pos]
    have hlt : (m : ℝ) < (M : ℝ) := Nat.cast_lt.mpr hmM
    nlinarith only [hlt, Real.pi_pos]
  set a : ℕ → ℝ := fun j => f j * Real.exp (-σ * (j : ℝ))
  have ha_nn : ∀ j, 0 ≤ j → j < N_tr → 0 ≤ a j := fun j _ _ =>
    mul_nonneg (hf_nn j) (Real.exp_nonneg _)
  have ha_anti : ∀ j, 0 ≤ j → j + 1 < N_tr → a (j + 1) ≤ a j := by
    intro j _ _
    dsimp [a]
    have hf1 : f (j + 1) ≤ f j := hf_anti j (j + 1) (Nat.le_succ j)
    have hexp : Real.exp (-σ * ((j + 1 : ℕ) : ℝ)) ≤ Real.exp (-σ * (j : ℝ)) := by
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith only [hσ]
    exact mul_le_mul hf1 hexp (Real.exp_nonneg _) (hf_nn j)
  have hrew : shellGenPolyN N_tr f 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m) =
      ∑ j ∈ Finset.Ico 0 N_tr, (a j : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ)) := by
    unfold shellGenPolyN genPoly
    rw [← Finset.range_eq_Ico]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [pow_zero, mul_one]
    rw [mul_pow, ← Complex.exp_nat_mul, ← pow_mul, rootOfUnity_pow]
    dsimp [a, θ]
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
    have hexp1 : Complex.exp ((j : ℂ) * -(σ : ℂ)) = Complex.exp ((-σ * (j : ℝ) : ℝ) : ℂ) := by
      refine congrArg Complex.exp ?_; push_cast; ring
    have hexp2 : Complex.exp ((↑(m * j) : ℂ) * (2 * ↑Real.pi * Complex.I / ↑M)) =
        Complex.exp (Complex.I * ↑(2 * Real.pi * (m : ℝ) / (M : ℝ)) * (j : ℂ)) := by
      refine congrArg Complex.exp ?_; push_cast; ring
    rw [hexp1, hexp2]
    ring
  rw [hrew]
  have hbound := norm_sum_antitone_exp_I_le (Nat.zero_le N_tr) ha_nn ha_anti hθ0 hθ2pi
  simp only [hN, ↓reduceIte] at hbound
  have ha0 : a 0 = f 0 := by simp [a]
  have hhalf : θ / 2 = Real.pi * (m : ℝ) / (M : ℝ) := by dsimp [θ]; ring
  rw [ha0, hhalf] at hbound
  exact hbound

/-- Closed-form Abel high-frequency tail bound (exponent 33) for `m ∈ Ico m_hi (H + 1)` with `M = 2 * H`. -/
theorem abel_high_freq_tail_bound_33 {H N_tr m_hi m_cut : ℕ} (hN : 0 < N_tr)
    (hm_hi : 1 ≤ m_hi) (hcut1 : m_hi ≤ m_cut) (hcut2 : m_cut ≤ H)
    (hcut_pi : Real.pi * ((m_cut - 1 : ℕ) : ℝ) / ((2 * H : ℕ) : ℝ) ≤ 1 / 4)
    (hcut_lo : (1 / 4 : ℝ) ≤ Real.pi * (m_cut : ℝ) / ((2 * H : ℕ) : ℝ) ∨ m_cut = H)
    {σ A_const w0_hi : ℝ} (hσ : 0 ≤ σ)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j) (hf_anti : ∀ j₁ j₂, j₁ ≤ j₂ → f j₂ ≤ f j₁)
    (hw0 : f 0 ≤ w0_hi)
    (hA : w0_hi * ((2 * H : ℕ) : ℝ) / ((95 / 96 : ℝ) * Real.pi) ≤ A_const) :
    2 * (∑ m ∈ Finset.Ico m_hi H,
        ‖shellGenPolyN N_tr f 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 33) +
      ‖shellGenPolyN N_tr f 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ H)‖ ^ 33 ≤
      2 * (A_const ^ 33 * ((1 / (m_hi : ℝ)) ^ 33 + (1 / (32 : ℝ)) * (1 / (m_hi : ℝ)) ^ 32) +
        ((H - m_cut : ℕ) : ℝ) * (w0_hi / (23 / 100 : ℝ)) ^ 33) +
      (w0_hi / (23 / 100 : ℝ)) ^ 33 := by
  have hHpos : 0 < H := by omega
  have h2Hpos : (0 : ℝ) < ((2 * H : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw0_nn : 0 ≤ w0_hi := (hf_nn 0).trans hw0
  have hA_nn : 0 ≤ A_const := le_trans (by positivity) hA
  have hterm_small : ∀ m ∈ Finset.Ico m_hi m_cut,
      ‖shellGenPolyN N_tr f 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 33 ≤
        A_const ^ 33 * (1 / (m : ℝ)) ^ 33 := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    have hm_pos : 0 < m := by omega
    have hmr : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have habel := norm_shellGenPolyN_zero_abel_le (M := 2 * H) hN hm_pos (by omega) hσ hf_nn hf_anti
    set x : ℝ := Real.pi * (m : ℝ) / ((2 * H : ℕ) : ℝ)
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    have hx1 : x ≤ 1 / 4 := by
      refine le_trans ?_ hcut_pi
      dsimp [x]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) Real.pi_pos.le) h2Hpos.le
    have hsin : (95 / 96 : ℝ) * x ≤ Real.sin x := sin_ge_95_96_mul hx0 hx1
    have hsin_pos : 0 < (95 / 96 : ℝ) * x := by dsimp [x]; positivity
    have hdiv : f 0 / Real.sin x ≤ A_const * (1 / (m : ℝ)) := by
      calc f 0 / Real.sin x
          ≤ w0_hi / ((95 / 96 : ℝ) * x) := div_le_div₀ hw0_nn hw0 hsin_pos hsin
        _ = (w0_hi * ((2 * H : ℕ) : ℝ) / ((95 / 96 : ℝ) * Real.pi)) * (1 / (m : ℝ)) := by
            dsimp [x]; field_simp [h2Hpos.ne', Real.pi_ne_zero, hmr.ne']
        _ ≤ A_const * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_right hA (by positivity)
    calc ‖shellGenPolyN N_tr f 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 33
        ≤ (A_const * (1 / (m : ℝ))) ^ 33 := pow_le_pow_left₀ (norm_nonneg _) (habel.trans hdiv) 33
      _ = A_const ^ 33 * (1 / (m : ℝ)) ^ 33 := mul_pow _ _ _
  have hterm_far : ∀ m, m_cut ≤ m → m ≤ H → m_cut < H →
      ‖shellGenPolyN N_tr f 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 33 ≤
        (w0_hi / (23 / 100 : ℝ)) ^ 33 := by
    intro m hm1 hm2 _
    have hm_pos : 0 < m := by omega
    have habel := norm_shellGenPolyN_zero_abel_le (M := 2 * H) hN hm_pos (by omega) hσ hf_nn hf_anti
    set x : ℝ := Real.pi * (m : ℝ) / ((2 * H : ℕ) : ℝ)
    have hx1 : 1 / 4 ≤ x := by
      rcases hcut_lo with hlo | heq
      · refine hlo.trans ?_
        dsimp [x]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm1) Real.pi_pos.le) h2Hpos.le
      · omega
    have hx2 : x ≤ Real.pi / 2 := by
      dsimp [x]
      rw [div_le_div_iff₀ h2Hpos (by norm_num : (0 : ℝ) < 2)]
      have hmr : (m : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr hm2
      have h2H_cast : ((2 * H : ℕ) : ℝ) = 2 * (H : ℝ) := by push_cast; ring
      rw [h2H_cast]; nlinarith only [hmr, Real.pi_pos]
    have hsin : (23 / 100 : ℝ) ≤ Real.sin x := sin_ge_23_100 hx1 hx2
    have hdiv : f 0 / Real.sin x ≤ w0_hi / (23 / 100 : ℝ) :=
      div_le_div₀ hw0_nn hw0 (by norm_num) hsin
    exact pow_le_pow_left₀ (norm_nonneg _) (habel.trans hdiv) 33
  have hH_term : ‖shellGenPolyN N_tr f 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ H)‖ ^ 33 ≤
      (w0_hi / (23 / 100 : ℝ)) ^ 33 := by
    have habel := norm_shellGenPolyN_zero_abel_le (M := 2 * H) hN hHpos (by omega) hσ hf_nn hf_anti
    have hx : Real.pi * (H : ℝ) / ((2 * H : ℕ) : ℝ) = Real.pi / 2 := by
      have h2H_cast : ((2 * H : ℕ) : ℝ) = 2 * (H : ℝ) := by push_cast; ring
      have hHr : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hHpos.ne'
      rw [h2H_cast]; field_simp [hHr]
    rw [hx, Real.sin_pi_div_two] at habel
    have hdiv : f 0 / 1 ≤ w0_hi / (23 / 100 : ℝ) :=
      div_le_div₀ hw0_nn hw0 (by norm_num) (by norm_num)
    exact pow_le_pow_left₀ (norm_nonneg _) (habel.trans hdiv) 33
  have hsplit_sum : ∑ m ∈ Finset.Ico m_hi H,
      ‖shellGenPolyN N_tr f 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 33 =
      (∑ m ∈ Finset.Ico m_hi m_cut,
        ‖shellGenPolyN N_tr f 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 33) +
      (∑ m ∈ Finset.Ico m_cut H,
        ‖shellGenPolyN N_tr f 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 33) :=
    (Finset.sum_Ico_consecutive _ hcut1 hcut2).symm
  have h1 : ∑ m ∈ Finset.Ico m_hi m_cut,
      ‖shellGenPolyN N_tr f 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 33 ≤
      A_const ^ 33 * ((1 / (m_hi : ℝ)) ^ 33 + (1 / (32 : ℝ)) * (1 / (m_hi : ℝ)) ^ 32) := by
    calc ∑ m ∈ Finset.Ico m_hi m_cut,
          ‖shellGenPolyN N_tr f 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 33
        ≤ ∑ m ∈ Finset.Ico m_hi m_cut, A_const ^ 33 * (1 / (m : ℝ)) ^ 33 :=
          Finset.sum_le_sum hterm_small
      _ = A_const ^ 33 * ∑ m ∈ Finset.Ico m_hi m_cut, (1 / (m : ℝ)) ^ 33 := by rw [← Finset.mul_sum]
      _ ≤ A_const ^ 33 * ((1 / (m_hi : ℝ)) ^ 33 + (1 / ((33 - 1 : ℕ) : ℝ)) * (1 / (m_hi : ℝ)) ^ (33 - 1)) :=
          mul_le_mul_of_nonneg_left (sum_inv_pow_le hm_hi (by omega)) (pow_nonneg hA_nn 33)
      _ = A_const ^ 33 * ((1 / (m_hi : ℝ)) ^ 33 + (1 / (32 : ℝ)) * (1 / (m_hi : ℝ)) ^ 32) := by norm_num
  have h2 : ∑ m ∈ Finset.Ico m_cut H,
      ‖shellGenPolyN N_tr f 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 33 ≤
      ((H - m_cut : ℕ) : ℝ) * (w0_hi / (23 / 100 : ℝ)) ^ 33 := by
    by_cases hlt : m_cut < H
    · calc ∑ m ∈ Finset.Ico m_cut H,
            ‖shellGenPolyN N_tr f 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 33
          ≤ ∑ _m ∈ Finset.Ico m_cut H, (w0_hi / (23 / 100 : ℝ)) ^ 33 :=
            Finset.sum_le_sum (fun m hm => by rw [Finset.mem_Ico] at hm; exact hterm_far m hm.1 hm.2.le hlt)
        _ = ((H - m_cut : ℕ) : ℝ) * (w0_hi / (23 / 100 : ℝ)) ^ 33 := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    · have heq : m_cut = H := by omega
      subst heq
      simp only [Finset.Ico_self, Finset.sum_empty, Nat.sub_self, Nat.cast_zero, zero_mul, le_refl]
  linarith only [hsplit_sum, h1, h2, hH_term]

/-- One-shot three-region DFT lower bound for `jCapSum N_tr f W` at even `M = 2 * H`. -/
theorem jCapSum_lower_of_three_region {H K m_hi N_tr : ℕ}
    (hK1 : 1 ≤ K) (hKm : K ≤ m_hi) (hmH : m_hi ≤ H)
    (hN_pos : 0 < N_tr) (hNM : N_tr ≤ 2 * H)
    {σ σ' : ℝ} (hσ' : σ' ≤ σ)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j) (W : Fin 11 → Fin 11 → ℕ → ℝ)
    {main_lo mid_hi hi_hi alias_hi : ℝ}
    (hmain : main_lo ≤ (1 / ((2 * H : ℕ) : ℝ)) *
      ((jFreqTerm (2 * H) σ N_tr f W 0).re +
        2 * ∑ m ∈ Finset.Ico 1 K, (jFreqTerm (2 * H) σ N_tr f W m).re))
    (hmid : (1 / ((2 * H : ℕ) : ℝ)) *
      (2 * ∑ m ∈ Finset.Ico K m_hi, ‖jFreqTerm (2 * H) σ N_tr f W m‖) ≤ mid_hi)
    (hhi : (1 / ((2 * H : ℕ) : ℝ)) *
      (2 * (∑ m ∈ Finset.Ico m_hi H, ‖jFreqTerm (2 * H) σ N_tr f W m‖) +
        ‖jFreqTerm (2 * H) σ N_tr f W H‖) ≤ hi_hi)
    (halias : Real.exp (-(σ - σ') * ((2 * H : ℕ) : ℝ)) *
        ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.range N_tr, |W s₁ s₂ r| * Real.exp (σ * (r : ℝ))) *
          ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
            |p.1| * (blockGenPoly39 N_tr f p.2 (Complex.exp (-(σ' : ℂ)))).re)).sum ≤ alias_hi) :
    main_lo - mid_hi - hi_hi - alias_hi ≤ jCapSum N_tr f W := by
  have h2H_pos : 0 < 2 * H := by omega
  have h2Hr_pos : (0 : ℝ) < ((2 * H : ℕ) : ℝ) := Nat.cast_pos.mpr h2H_pos
  have hinv_nn : (0 : ℝ) ≤ 1 / ((2 * H : ℕ) : ℝ) := by positivity
  have hal := (jCapSum_sub_dft_abs_le h2H_pos hσ' hN_pos hNM hf_nn W).trans halias
  have hsplit := dft_sum_re_three_region hK1 hKm hmH (jFreqTerm (2 * H) σ N_tr f W)
    (fun m _ hmH' => jFreqTerm_conj h2H_pos σ N_tr f W (by omega))
  have hre_ge_neg_norm : ∀ z : ℂ, -‖z‖ ≤ z.re := fun z => by
    have h := Complex.abs_re_le_norm z
    linarith only [(abs_le.mp h).1]
  have hmid_lb : -(2 * ∑ m ∈ Finset.Ico K m_hi, ‖jFreqTerm (2 * H) σ N_tr f W m‖) ≤
      2 * ∑ m ∈ Finset.Ico K m_hi, (jFreqTerm (2 * H) σ N_tr f W m).re := by
    have hsum : ∑ m ∈ Finset.Ico K m_hi, -‖jFreqTerm (2 * H) σ N_tr f W m‖ ≤
        ∑ m ∈ Finset.Ico K m_hi, (jFreqTerm (2 * H) σ N_tr f W m).re :=
      Finset.sum_le_sum (fun m _ => hre_ge_neg_norm _)
    rw [Finset.sum_neg_distrib] at hsum
    linarith only [hsum]
  have hhi_lb : -(2 * (∑ m ∈ Finset.Ico m_hi H, ‖jFreqTerm (2 * H) σ N_tr f W m‖) +
      ‖jFreqTerm (2 * H) σ N_tr f W H‖) ≤
      2 * (∑ m ∈ Finset.Ico m_hi H, (jFreqTerm (2 * H) σ N_tr f W m).re) +
      (jFreqTerm (2 * H) σ N_tr f W H).re := by
    have hsum : ∑ m ∈ Finset.Ico m_hi H, -‖jFreqTerm (2 * H) σ N_tr f W m‖ ≤
        ∑ m ∈ Finset.Ico m_hi H, (jFreqTerm (2 * H) σ N_tr f W m).re :=
      Finset.sum_le_sum (fun m _ => hre_ge_neg_norm _)
    rw [Finset.sum_neg_distrib] at hsum
    have hH := hre_ge_neg_norm (jFreqTerm (2 * H) σ N_tr f W H)
    linarith only [hsum, hH]
  have hdft_lb : main_lo - mid_hi - hi_hi ≤
      (1 / ((2 * H : ℕ) : ℝ)) * (∑ m ∈ Finset.range (2 * H), jFreqTerm (2 * H) σ N_tr f W m).re := by
    rw [hsplit]
    have h1 : (1 / ((2 * H : ℕ) : ℝ)) * (-(2 * ∑ m ∈ Finset.Ico K m_hi, ‖jFreqTerm (2 * H) σ N_tr f W m‖)) ≤
        (1 / ((2 * H : ℕ) : ℝ)) * (2 * ∑ m ∈ Finset.Ico K m_hi, (jFreqTerm (2 * H) σ N_tr f W m).re) :=
      mul_le_mul_of_nonneg_left hmid_lb hinv_nn
    have h2 : (1 / ((2 * H : ℕ) : ℝ)) *
        (-(2 * (∑ m ∈ Finset.Ico m_hi H, ‖jFreqTerm (2 * H) σ N_tr f W m‖) +
          ‖jFreqTerm (2 * H) σ N_tr f W H‖)) ≤
        (1 / ((2 * H : ℕ) : ℝ)) *
        (2 * (∑ m ∈ Finset.Ico m_hi H, (jFreqTerm (2 * H) σ N_tr f W m).re) +
          (jFreqTerm (2 * H) σ N_tr f W H).re) :=
      mul_le_mul_of_nonneg_left hhi_lb hinv_nn
    linarith only [hmain, hmid, hhi, h1, h2]
  have habs := abs_le.mp hal
  linarith only [hdft_lb, habs.2]

end TrialJDFTBridge

end PrimeGap186
