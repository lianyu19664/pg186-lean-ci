import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJKernelEngine

open scoped BigOperators
open Real Complex

namespace PrimeGap186

section TrialJCertEngine

/-- Certify `⟨lo, hi⟩.mem (Real.log x)` for `x > 0` by checking `exp(lo) ≤ x ≤ exp(hi)` via `IBox.expHalve`. -/
theorem IBox.mem_log_of_expHalve {x : ℝ} (hx : 0 < x) {lo hi : ℤ} {k : ℕ}
    (hlo_small : |((lo : ℝ) / (iScale : ℝ)) / ((2 ^ k : ℕ) : ℝ)| ≤ 1 / 1000)
    (hhi_small : |((hi : ℝ) / (iScale : ℝ)) / ((2 ^ k : ℕ) : ℝ)| ≤ 1 / 1000)
    (hlo_exp : (((⟨lo, lo⟩ : IBox).expHalve k).hi : ℝ) / (iScale : ℝ) ≤ x)
    (hhi_exp : x ≤ (((⟨hi, hi⟩ : IBox).expHalve k).lo : ℝ) / (iScale : ℝ)) :
    (⟨lo, hi⟩ : IBox).mem (Real.log x) := by
  have h1 : (⟨lo, lo⟩ : IBox).mem ((lo : ℝ) / (iScale : ℝ)) := ⟨le_rfl, le_rfl⟩
  have h2 : (⟨hi, hi⟩ : IBox).mem ((hi : ℝ) / (iScale : ℝ)) := ⟨le_rfl, le_rfl⟩
  have he1 := IBox.mem_expHalve k h1 hlo_small
  have he2 := IBox.mem_expHalve k h2 hhi_small
  have hle1 : Real.exp ((lo : ℝ) / (iScale : ℝ)) ≤ x := he1.2.trans hlo_exp
  have hle2 : x ≤ Real.exp ((hi : ℝ) / (iScale : ℝ)) := hhi_exp.trans he2.1
  constructor
  · rw [← Real.exp_le_exp, Real.exp_log hx]; exact hle1
  · rw [← Real.exp_le_exp, Real.exp_log hx]; exact hle2

/-- Fast binary exponentiation for `CBox` using `CBox.mulFast`. -/
def CBox.powFast (a : CBox) : ℕ → CBox
  | 0 => CBox.ofIBox (IBox.ofInt 1)
  | n + 1 =>
      let h := a.powFast ((n + 1) / 2)
      let sq := h.mulFast h
      if (n + 1) % 2 = 0 then sq else sq.mulFast a

lemma CBox.mem_powFast {z : ℂ} {a : CBox} (hz : a.mem z) :
    ∀ n : ℕ, (a.powFast n).mem (z ^ n)
  | 0 => by
      simpa only [CBox.powFast, pow_zero, Int.cast_one, Complex.ofReal_one] using
        CBox.mem_ofIBox (IBox.mem_ofInt 1)
  | n + 1 => by
      have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
      have ih := CBox.mem_powFast hz ((n + 1) / 2)
      have hsq : ((a.powFast ((n + 1) / 2)).mulFast (a.powFast ((n + 1) / 2))).mem
          (z ^ ((n + 1) / 2) * z ^ ((n + 1) / 2)) := CBox.mem_mulFast ih ih
      unfold CBox.powFast
      dsimp only
      split_ifs with heven
      · have hpow : z ^ ((n + 1) / 2) * z ^ ((n + 1) / 2) = z ^ (n + 1) := by
          rw [← pow_add]
          congr 1; omega
        rwa [hpow] at hsq
      · have hmul := CBox.mem_mulFast hsq hz
        have hpow : z ^ ((n + 1) / 2) * z ^ ((n + 1) / 2) * z = z ^ (n + 1) := by
          rw [← pow_add, ← pow_succ]
          congr 1; omega
        rwa [hpow] at hmul
termination_by n => n

/-- Evaluate `blockGenPoly39 N_tr f B z` as a `CBox` from `P_boxes` (`e = 0..12`) and `p0_33` (`P_0^33`). -/
def evalBlockGenPoly39Box (P_boxes : List CBox) (p0_33 : CBox) (B : List ℕ) : CBox :=
  let p0 := P_boxes.getD 0 (CBox.ofIBox (IBox.ofInt 0))
  let prodB := B.foldl (fun acc e => acc.mulFast (P_boxes.getD e (CBox.ofIBox (IBox.ofInt 0))))
    (CBox.ofIBox (IBox.ofInt 1))
  let p0Rem := p0.powFast (6 - B.length)
  (prodB.mulFast p0Rem).mulFast p0_33

lemma mem_evalBlockGenPoly39Box {N_tr : ℕ} {f : ℕ → ℝ} {z : ℂ}
    {P_boxes : List CBox} {p0_33 : CBox}
    (hP : ∀ e, e < 13 → (P_boxes.getD e (CBox.ofIBox (IBox.ofInt 0))).mem (shellGenPolyN N_tr f e z))
    (hp33 : p0_33.mem (shellGenPolyN N_tr f 0 z ^ 33))
    {B : List ℕ} (hB_len : B.length ≤ 6) (hB_lt : ∀ e ∈ B, e < 13) :
    (evalBlockGenPoly39Box P_boxes p0_33 B).mem (blockGenPoly39 N_tr f B z) := by
  unfold evalBlockGenPoly39Box blockGenPoly39
  dsimp only
  have hprod : ∀ (L : List ℕ) (acc : CBox) (accVal : ℂ),
      (∀ e ∈ L, e < 13) →
      acc.mem accVal →
      (L.foldl (fun a e => a.mulFast (P_boxes.getD e (CBox.ofIBox (IBox.ofInt 0)))) acc).mem
        (accVal * (L.map (fun e => shellGenPolyN N_tr f e z)).prod) := by
    intro L
    induction L with
    | nil =>
        intro acc accVal _ hacc
        simpa only [List.foldl_nil, List.map_nil, List.prod_nil, mul_one] using hacc
    | cons e rest ih =>
        intro acc accVal hL hacc
        simp only [List.foldl_cons, List.map_cons, List.prod_cons]
        have he := hP e (hL e (by simp))
        have hstep := ih (acc.mulFast (P_boxes.getD e (CBox.ofIBox (IBox.ofInt 0))))
          (accVal * shellGenPolyN N_tr f e z)
          (fun x hx => hL x (by simp [hx])) (CBox.mem_mulFast hacc he)
        simpa only [mul_assoc] using hstep
  have h1 := hprod B (CBox.ofIBox (IBox.ofInt 1)) 1 hB_lt
    (by simpa only [Int.cast_one, Complex.ofReal_one] using CBox.mem_ofIBox (IBox.mem_ofInt 1))
  rw [one_mul] at h1
  have h2 := CBox.mem_powFast (hP 0 (by decide)) (6 - B.length)
  have h3 := CBox.mem_mulFast (CBox.mem_mulFast h1 h2) hp33
  have hexp : 39 - B.length = (6 - B.length) + 33 := by omega
  rw [hexp, pow_add, ← mul_assoc]
  exact h3

/-- Evaluate the angular sum `∑_{(c, B) ∈ pairTuples39 s₁ s₂} c * blockGenPoly39(B, z)` as a `CBox`. -/
def evalPairAngularBox (P_boxes : List CBox) (p0_33 : CBox) (s₁ s₂ : Fin 11) : CBox :=
  (pairTuples39 s₁ s₂).foldl (fun acc p =>
    let term := (CBox.ofIBox (IBox.ofInt (p.1 : ℤ))).mulFast (evalBlockGenPoly39Box P_boxes p0_33 p.2)
    acc.add term) (CBox.ofIBox (IBox.ofInt 0))

private lemma pairTuples39_valid (s₁ s₂ : Fin 11) :
    ∀ p ∈ pairTuples39 s₁ s₂, p.2.length ≤ 6 ∧ ∀ e ∈ p.2, e < 13 := by
  revert s₁ s₂; decide +kernel

theorem mem_evalPairAngularBox {N_tr : ℕ} {f : ℕ → ℝ} {z : ℂ}
    {P_boxes : List CBox} {p0_33 : CBox}
    (hP : ∀ e, e < 13 → (P_boxes.getD e (CBox.ofIBox (IBox.ofInt 0))).mem (shellGenPolyN N_tr f e z))
    (hp33 : p0_33.mem (shellGenPolyN N_tr f 0 z ^ 33))
    (s₁ s₂ : Fin 11) :
    (evalPairAngularBox P_boxes p0_33 s₁ s₂).mem
      (((pairTuples39 s₁ s₂).map (fun p =>
        (p.1 : ℂ) * blockGenPoly39 N_tr f p.2 z)).sum) := by
  unfold evalPairAngularBox
  have hfold : ∀ (L : List (ℕ × List ℕ)) (acc : CBox) (accVal : ℂ),
      (∀ p ∈ L, p.2.length ≤ 6 ∧ ∀ e ∈ p.2, e < 13) →
      acc.mem accVal →
      (L.foldl (fun a p =>
        a.add ((CBox.ofIBox (IBox.ofInt (p.1 : ℤ))).mulFast (evalBlockGenPoly39Box P_boxes p0_33 p.2))) acc).mem
        (accVal + (L.map (fun p => (p.1 : ℂ) * blockGenPoly39 N_tr f p.2 z)).sum) := by
    intro L
    induction L with
    | nil =>
        intro acc accVal _ hacc
        simpa only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero] using hacc
    | cons p ps ih =>
        intro acc accVal hL hacc
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have hp := hL p (by simp)
        have hbg := mem_evalBlockGenPoly39Box hP hp33 hp.1 hp.2
        have hc : (CBox.ofIBox (IBox.ofInt (p.1 : ℤ))).mem (p.1 : ℂ) := by
          simpa only [Int.cast_natCast, Complex.ofReal_natCast] using
            CBox.mem_ofIBox (IBox.mem_ofInt (p.1 : ℤ))
        have hstep := ih (acc.add ((CBox.ofIBox (IBox.ofInt (p.1 : ℤ))).mulFast
            (evalBlockGenPoly39Box P_boxes p0_33 p.2)))
          (accVal + (p.1 : ℂ) * blockGenPoly39 N_tr f p.2 z)
          (fun q hq => hL q (by simp [hq]))
          (CBox.mem_add hacc (CBox.mem_mulFast hc hbg))
        simpa only [add_assoc] using hstep
  have h0 := hfold (pairTuples39 s₁ s₂) (CBox.ofIBox (IBox.ofInt 0)) 0
    (pairTuples39_valid s₁ s₂)
    (by simpa only [Int.cast_zero, Complex.ofReal_zero] using CBox.mem_ofIBox (IBox.mem_ofInt 0))
  simpa only [zero_add] using h0

/-- General norm bound for `‖jFreqTerm M σ N_tr f W m‖` using per-exponent bounds `‖P_e(z_m)‖ ≤ B_e`
(`e = 0..12`) and `R_bd s₁ s₂`. Eliminates `jRadialDFT` completely on mid-frequencies `[K, K_mid)`. -/
theorem norm_jFreqTerm_le_of_Pe {M N_tr m : ℕ} {σ : ℝ}
    (f : ℕ → ℝ) (W : Fin 11 → Fin 11 → ℕ → ℝ)
    {R_bd : Fin 11 → Fin 11 → ℝ} {B_e : ℕ → ℝ}
    (hR : ∀ s₁ s₂, ∑ r ∈ Finset.range N_tr, |W s₁ s₂ r| * Real.exp (σ * (r : ℝ)) ≤ R_bd s₁ s₂)
    (hB_nn : ∀ e, 0 ≤ B_e e)
    (hB : ∀ e, e < 13 → ‖shellGenPolyN N_tr f e (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m)‖ ≤ B_e e) :
    ‖jFreqTerm M σ N_tr f W m‖ ≤
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, R_bd s₁ s₂ *
        ((pairTuples39 s₁ s₂).map (fun p =>
          (p.1 : ℝ) * (p.2.map B_e).prod * (B_e 0) ^ (39 - p.2.length))).sum := by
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
  have hR_nn : ∀ s₁ s₂, 0 ≤ R_bd s₁ s₂ := fun s₁ s₂ => (norm_nonneg _).trans (hrad_norm s₁ s₂)
  unfold jFreqTerm
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s₁ _ => ?_))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s₂ _ => ?_))
  rw [norm_mul]
  refine mul_le_mul (hrad_norm s₁ s₂) ?_ (norm_nonneg _) (hR_nn s₁ s₂)
  rw [expandSignature39_eq_pairTuples39 N_tr f s₁ s₂ z]
  have hlist : ∀ L : List (ℕ × List ℕ),
      (∀ p ∈ L, ∀ e ∈ p.2, e < 13) →
      ‖(L.map (fun p => (p.1 : ℂ) * blockGenPoly39 N_tr f p.2 z)).sum‖ ≤
        (L.map (fun p => (p.1 : ℝ) * (p.2.map B_e).prod * (B_e 0) ^ (39 - p.2.length))).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons]
        refine (norm_add_le _ _).trans (add_le_add ?_ (ih (fun q hq => hL q (by simp [hq]))))
        rw [norm_mul, Complex.norm_natCast]
        unfold blockGenPoly39
        rw [norm_mul, norm_pow]
        have hprod_aux : ∀ B : List ℕ, (∀ e ∈ B, e < 13) →
            ‖(B.map (fun e => shellGenPolyN N_tr f e z)).prod‖ ≤ (B.map B_e).prod := by
          intro B
          induction B with
          | nil => intro _; simp
          | cons e rest ihB =>
              intro hBlt
              simp only [List.map_cons, List.prod_cons, norm_mul]
              exact mul_le_mul (hB e (hBlt e (by simp))) (ihB (fun x hx => hBlt x (by simp [hx])))
                (norm_nonneg _) (hB_nn e)
        have hprod := hprod_aux p.2 (hL p (by simp))
        have hpow : ‖shellGenPolyN N_tr f 0 z‖ ^ (39 - p.2.length) ≤ (B_e 0) ^ (39 - p.2.length) :=
          pow_le_pow_left₀ (norm_nonneg _) (hB 0 (by decide)) _
        have hmul : ‖(p.2.map (fun e => shellGenPolyN N_tr f e z)).prod‖ *
            ‖shellGenPolyN N_tr f 0 z‖ ^ (39 - p.2.length) ≤
            (p.2.map B_e).prod * (B_e 0) ^ (39 - p.2.length) :=
          mul_le_mul hprod hpow (pow_nonneg (norm_nonneg _) _)
            (List.prod_nonneg (by intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨e, _, rfl⟩; exact hB_nn e))
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg p.1)
  exact hlist (pairTuples39 s₁ s₂) (fun p hp => (pairTuples39_valid s₁ s₂ p hp).2)

/-- Four-region DFT lower bound for `jCapSum N_tr f W` at even `M = 2 * H`:
`[0, K)` explicit `jFreqTerm`, `[K, K_mid)` per-exponent `‖P_e‖` bound,
`[K_mid, m_hi)` shared `‖P_0‖^33` bound, `[m_hi, H]` Abel-33 tail bound. -/
theorem jCapSum_lower_of_four_region {H K K_mid m_hi N_tr : ℕ}
    (hK1 : 1 ≤ K) (hKKm : K ≤ K_mid) (hKmm : K_mid ≤ m_hi) (hmH : m_hi ≤ H)
    (hN_pos : 0 < N_tr) (hNM : N_tr ≤ 2 * H)
    {σ σ' : ℝ} (hσ' : σ' ≤ σ)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j) (W : Fin 11 → Fin 11 → ℕ → ℝ)
    {main_lo mid1_hi mid2_hi hi_hi alias_hi : ℝ}
    (hmain : main_lo ≤ (1 / ((2 * H : ℕ) : ℝ)) *
      ((jFreqTerm (2 * H) σ N_tr f W 0).re +
        2 * ∑ m ∈ Finset.Ico 1 K, (jFreqTerm (2 * H) σ N_tr f W m).re))
    (hmid1 : (1 / ((2 * H : ℕ) : ℝ)) *
      (2 * ∑ m ∈ Finset.Ico K K_mid, ‖jFreqTerm (2 * H) σ N_tr f W m‖) ≤ mid1_hi)
    (hmid2 : (1 / ((2 * H : ℕ) : ℝ)) *
      (2 * ∑ m ∈ Finset.Ico K_mid m_hi, ‖jFreqTerm (2 * H) σ N_tr f W m‖) ≤ mid2_hi)
    (hhi : (1 / ((2 * H : ℕ) : ℝ)) *
      (2 * (∑ m ∈ Finset.Ico m_hi H, ‖jFreqTerm (2 * H) σ N_tr f W m‖) +
        ‖jFreqTerm (2 * H) σ N_tr f W H‖) ≤ hi_hi)
    (halias : Real.exp (-(σ - σ') * ((2 * H : ℕ) : ℝ)) *
        ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.range N_tr, |W s₁ s₂ r| * Real.exp (σ * (r : ℝ))) *
          ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
            |p.1| * (blockGenPoly39 N_tr f p.2 (Complex.exp (-(σ' : ℂ)))).re)).sum ≤ alias_hi) :
    main_lo - mid1_hi - mid2_hi - hi_hi - alias_hi ≤ jCapSum N_tr f W := by
  have hmid : (1 / ((2 * H : ℕ) : ℝ)) *
      (2 * ∑ m ∈ Finset.Ico K m_hi, ‖jFreqTerm (2 * H) σ N_tr f W m‖) ≤ mid1_hi + mid2_hi := by
    rw [← Finset.sum_Ico_consecutive _ hKKm hKmm]
    linarith only [hmid1, hmid2]
  have h3 := jCapSum_lower_of_three_region hK1 (le_trans hKKm hKmm) hmH hN_pos hNM hσ' hf_nn W
    hmain hmid hhi halias
  linarith only [h3]

/-- `CBox` enclosure of `w * W` for `w = -σ + 2*π*i*m/M`. -/
def expArgNegBox (M m W : ℕ) (sigmaNum sigmaDen : ℤ) : CBox :=
  let reBox := IBox.ofRat (-sigmaNum * (W : ℤ)) sigmaDen
  let imBox := IBox.pi.mulFast (IBox.ofRat (2 * (m : ℤ) * (W : ℤ)) (M : ℤ))
  ⟨reBox, imBox⟩

lemma mem_expArgNegBox {M m W : ℕ} (hM : 0 < M) {sigmaNum sigmaDen : ℤ} (hden : 0 < sigmaDen) :
    (expArgNegBox M m W sigmaNum sigmaDen).mem
      ((-(((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ) +
        (2 * Real.pi * (m : ℝ) / (M : ℝ) : ℝ) * Complex.I) * (W : ℂ)) := by
  unfold expArgNegBox
  dsimp only
  set σ : ℝ := (sigmaNum : ℝ) / (sigmaDen : ℝ)
  have hre : (IBox.ofRat (-sigmaNum * (W : ℤ)) sigmaDen).mem (-σ * (W : ℝ)) := by
    have h1 := IBox.mem_ofRat (-sigmaNum * (W : ℤ)) hden
    have heq : ((-sigmaNum * (W : ℤ) : ℤ) : ℝ) / (sigmaDen : ℝ) = -σ * (W : ℝ) := by
      dsimp [σ]; push_cast; ring
    rwa [heq] at h1
  have him : (IBox.pi.mulFast (IBox.ofRat (2 * (m : ℤ) * (W : ℤ)) (M : ℤ))).mem
      (2 * Real.pi * (m : ℝ) / (M : ℝ) * (W : ℝ)) := by
    have hM_int : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
    have h1 := IBox.mem_ofRat (2 * (m : ℤ) * (W : ℤ)) hM_int
    have heq : ((2 * (m : ℤ) * (W : ℤ) : ℤ) : ℝ) / ((M : ℤ) : ℝ) =
        2 * (m : ℝ) * (W : ℝ) / (M : ℝ) := by push_cast; ring
    rw [heq] at h1
    have h2 := IBox.mem_mulFast IBox.mem_pi h1
    have heq2 : Real.pi * (2 * (m : ℝ) * (W : ℝ) / (M : ℝ)) =
        2 * Real.pi * (m : ℝ) / (M : ℝ) * (W : ℝ) := by ring
    rwa [heq2] at h2
  constructor
  · have hre_c : ((-(((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ) +
        (2 * Real.pi * (m : ℝ) / (M : ℝ) : ℝ) * Complex.I) * (W : ℂ)).re = -σ * (W : ℝ) := by
      simp [σ]
    rwa [hre_c]
  · have him_c : ((-(((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ) +
        (2 * Real.pi * (m : ℝ) / (M : ℝ) : ℝ) * Complex.I) * (W : ℂ)).im =
        2 * Real.pi * (m : ℝ) / (M : ℝ) * (W : ℝ) := by
      simp
    rwa [him_c]

/-- `CBox` enclosure of `w * W` for `w = σ - 2*π*i*m/M` (used for `jRadialDFT`). -/
def expArgPosBox (M m W : ℕ) (sigmaNum sigmaDen : ℤ) : CBox :=
  let reBox := IBox.ofRat (sigmaNum * (W : ℤ)) sigmaDen
  let imBox := (IBox.pi.mulFast (IBox.ofRat (2 * (m : ℤ) * (W : ℤ)) (M : ℤ))).neg
  ⟨reBox, imBox⟩

lemma mem_expArgPosBox {M m W : ℕ} (hM : 0 < M) {sigmaNum sigmaDen : ℤ} (hden : 0 < sigmaDen) :
    (expArgPosBox M m W sigmaNum sigmaDen).mem
      (((((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ) +
        (-(2 * Real.pi * (m : ℝ) / (M : ℝ)) : ℝ) * Complex.I) * (W : ℂ)) := by
  unfold expArgPosBox
  dsimp only
  set σ : ℝ := (sigmaNum : ℝ) / (sigmaDen : ℝ)
  have hre : (IBox.ofRat (sigmaNum * (W : ℤ)) sigmaDen).mem (σ * (W : ℝ)) := by
    have h1 := IBox.mem_ofRat (sigmaNum * (W : ℤ)) hden
    have heq : ((sigmaNum * (W : ℤ) : ℤ) : ℝ) / (sigmaDen : ℝ) = σ * (W : ℝ) := by
      dsimp [σ]; push_cast; ring
    rwa [heq] at h1
  have him : (IBox.pi.mulFast (IBox.ofRat (2 * (m : ℤ) * (W : ℤ)) (M : ℤ))).neg.mem
      (-(2 * Real.pi * (m : ℝ) / (M : ℝ)) * (W : ℝ)) := by
    have hM_int : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
    have h1 := IBox.mem_ofRat (2 * (m : ℤ) * (W : ℤ)) hM_int
    have heq : ((2 * (m : ℤ) * (W : ℤ) : ℤ) : ℝ) / ((M : ℤ) : ℝ) =
        2 * (m : ℝ) * (W : ℝ) / (M : ℝ) := by push_cast; ring
    rw [heq] at h1
    have h2 := IBox.mem_neg (IBox.mem_mulFast IBox.mem_pi h1)
    have heq2 : -(Real.pi * (2 * (m : ℝ) * (W : ℝ) / (M : ℝ))) =
        -(2 * Real.pi * (m : ℝ) / (M : ℝ)) * (W : ℝ) := by ring
    rwa [heq2] at h2
  constructor
  · have hre_c : (((((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ) +
        (-(2 * Real.pi * (m : ℝ) / (M : ℝ)) : ℝ) * Complex.I) * (W : ℂ)).re = σ * (W : ℝ) := by
      simp [σ]
    rwa [hre_c]
  · have him_c : (((((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ) +
        (-(2 * Real.pi * (m : ℝ) / (M : ℝ)) : ℝ) * Complex.I) * (W : ℂ)).im =
        -(2 * Real.pi * (m : ℝ) / (M : ℝ)) * (W : ℝ) := by
      simp
    rwa [him_c]

/-- Helper connecting `(exp(-σ) * rootOfUnity M ^ m) ^ j` to `exp(w * j)` for `mem_evalExpBlock`. -/
lemma exp_neg_root_pow_eq (M m j : ℕ) (σ : ℝ) :
    (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m) ^ j =
      Complex.exp ((-((σ : ℂ)) + (2 * Real.pi * (m : ℝ) / (M : ℝ) : ℝ) * Complex.I) * (j : ℂ)) := by
  rw [mul_pow, ← Complex.exp_nat_mul, ← pow_mul, rootOfUnity_pow, ← Complex.exp_add]
  refine congrArg Complex.exp ?_
  push_cast; ring

/-- Helper connecting `exp(σ * r) * rootOfUnity M ^ (-(m * r : ℤ))` to `exp(w * r)` for `mem_evalExpBlock`. -/
lemma exp_pos_conj_root_eq (M m r : ℕ) (σ : ℝ) :
    Complex.exp ((σ : ℂ) * (r : ℂ)) * rootOfUnity M ^ (-((m * r : ℕ) : ℤ)) =
      Complex.exp (((σ : ℂ) + (-(2 * Real.pi * (m : ℝ) / (M : ℝ)) : ℝ) * Complex.I) * (r : ℂ)) := by
  rw [zpow_neg, zpow_natCast, rootOfUnity_pow, ← Complex.exp_neg, ← Complex.exp_add]
  refine congrArg Complex.exp ?_
  push_cast; ring

/-- Decidable contiguity predicate for a list of half-open index intervals `[p.1, p.2)`. -/
def blocksChained : List (ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | p :: q :: rest => decide (p.1 ≤ p.2 ∧ p.2 = q.1) && blocksChained (q :: rest)

/-- Chain-splitting identity: sum over `Finset.Ico a b` across a contiguous list of blocks. -/
lemma sum_Ico_blocks {α : Type*} [AddCommMonoid α] (g : ℕ → α) :
    ∀ (blocks : List (ℕ × ℕ)) (a b : ℕ),
      (match blocks with
        | [] => a = b
        | (a0, _) :: _ => a = a0) →
      (blocksChained blocks = true) →
      (match blocks.getLast? with
        | none => True
        | some (al, bl) => al ≤ bl ∧ bl = b) →
      ∑ j ∈ Finset.Ico a b, g j =
        (blocks.map (fun p => ∑ j ∈ Finset.Ico p.1 p.2, g j)).sum
  | [], a, b, hstart, _, _ => by
      subst hstart; simp
  | [(a0, b0)], a, b, hstart, _, hlast => by
      dsimp only at hstart hlast
      subst hstart
      rcases hlast with ⟨_, rfl⟩
      simp
  | (a0, b0) :: (a1, b1) :: rest, a, b, hstart, hchain, hlast => by
      dsimp only at hstart
      subst hstart
      simp only [blocksChained, Bool.and_eq_true, decide_eq_true_eq] at hchain
      rcases hchain with ⟨⟨hle0, heq01⟩, hchain_rest⟩
      subst heq01
      have hlast_rest : match ((b0, b1) :: rest).getLast? with
          | none => True
          | some (al, bl) => al ≤ bl ∧ bl = b := by
        simpa only [List.getLast?_cons_cons] using hlast
      have ih := sum_Ico_blocks g ((b0, b1) :: rest) b0 b rfl hchain_rest hlast_rest
      have hle_b0_b : b0 ≤ b := by
        clear ih hle0 hstart
        induction rest generalizing b0 b1 with
        | nil =>
            simp only [List.getLast?_singleton] at hlast_rest
            exact hlast_rest.2 ▸ hlast_rest.1
        | cons p ps ihp =>
            simp only [blocksChained, Bool.and_eq_true, decide_eq_true_eq] at hchain_rest
            have hlast_p : match (p :: ps).getLast? with
                | none => True
                | some (al, bl) => al ≤ bl ∧ bl = b := by
              simpa only [List.getLast?_cons_cons] using hlast_rest
            have h1 := ihp p.1 p.2 hchain_rest.2 hlast_p
            omega
      rw [← Finset.sum_Ico_consecutive g hle0 hle_b0_b, ih]
      simp only [List.map_cons, List.sum_cons]

end TrialJCertEngine

end PrimeGap186
