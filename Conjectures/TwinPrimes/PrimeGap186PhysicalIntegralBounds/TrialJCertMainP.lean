import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertShells

open scoped BigOperators

namespace PrimeGap186

section TrialJCertMainP

private lemma PolyMem.take : ∀ {bs : List IBox} {xs : List ℝ},
    PolyMem bs xs → ∀ n : ℕ, PolyMem (bs.take n) (xs.take n)
  | _, _, _, 0 => trivial
  | [], [], _, _ + 1 => trivial
  | _ :: _, _ :: _, h, n + 1 => ⟨h.1, PolyMem.take h.2 n⟩

private lemma list_sum_set_add : ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length) (e : ℕ),
    (l.set i (l[i]'hi + e)).sum = l.sum + e
  | _ :: _, 0, _, e => by simp only [List.set_cons_zero, List.sum_cons, List.getElem_cons_zero]; omega
  | _ :: t, i + 1, hi, e => by
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
      rw [list_sum_set_add t i (by simpa using hi) e]; omega

private lemma expandFrom_mem_le_sum (d : ℕ) : ∀ (L blocks : List ℕ) (q : ℝ × List ℕ),
    q ∈ expandFrom d blocks L → ∀ x ∈ q.2, x ≤ blocks.sum + L.sum
  | [], blocks, q, hq, x, hx => by
      simp only [expandFrom, List.mem_singleton] at hq
      subst hq; simp only [List.sum_nil, add_zero]
      exact List.le_sum_of_mem hx
  | e :: rest, blocks, q, hq, x, hx => by
      simp only [expandFrom, List.mem_append, List.mem_flatMap] at hq
      rcases hq with h1 | ⟨idx, _, h2⟩
      · split_ifs at h1 with hlt
        · rw [List.mem_map] at h1
          rcases h1 with ⟨p, hp, rfl⟩
          have h := expandFrom_mem_le_sum d rest (e :: blocks) p hp x hx
          simp only [List.sum_cons] at h ⊢; omega
        · simp at h1
      · have h := expandFrom_mem_le_sum d rest (blocks.set idx.val (blocks.get idx + e)) q h2 x hx
        have hset : (blocks.set idx.val (blocks.get idx + e)).sum = blocks.sum + e :=
          list_sum_set_add blocks idx.val idx.isLt e
        simp only [List.sum_cons] at h ⊢; omega

/-- High-accuracy `D = 13` blocks covering `[0, 35265)` for main-band `8 * P_e(z_m)`. -/
def mainPCommonBlocks : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 72, 36, 36),
  (72, 154, 113, 41),
  (154, 246, 200, 46),
  (246, 352, 299, 53),
  (352, 472, 412, 60),
  (472, 608, 540, 68),
  (608, 764, 686, 78),
  (764, 942, 853, 89),
  (942, 1144, 1043, 101),
  (1144, 1374, 1259, 115),
  (1374, 1636, 1505, 131),
  (1636, 1934, 1785, 149),
  (1934, 2274, 2104, 170),
  (2274, 2662, 2468, 194),
  (2662, 3104, 2883, 221),
  (3104, 3606, 3355, 251),
  (3606, 4178, 3892, 286),
  (4178, 4830, 4504, 326),
  (4830, 5572, 5201, 371),
  (5572, 6418, 5995, 423),
  (6418, 7382, 6900, 482),
  (7382, 8480, 7931, 549),
  (8480, 9730, 9105, 625),
  (9730, 11154, 10442, 712),
  (11154, 12776, 11965, 811),
  (12776, 14624, 13700, 924),
  (14624, 16728, 15676, 1052),
  (16728, 19124, 17926, 1198),
  (19124, 21854, 20489, 1365),
  (21854, 24654, 23254, 1400),
  (24654, 27454, 26054, 1400),
  (27454, 30254, 28854, 1400),
  (30254, 33054, 31654, 1400),
  (33054, 35265, 34159, 1105)
]

lemma mainPCommonBlocks_chain :
    (List.range (mainPCommonBlocks.length - 1)).all (fun i =>
      (mainPCommonBlocks.getD i (0, 0, 0, 0)).2.1 == (mainPCommonBlocks.getD (i + 1) (0, 0, 0, 0)).1) = true := by
  decide

lemma mainPCommonBlocks_bounds :
    (mainPCommonBlocks.getD 0 (0, 0, 0, 0)).1 = 0 ∧
    (mainPCommonBlocks.getD (mainPCommonBlocks.length - 1) (0, 0, 0, 0)).2.1 = 35265 ∧
    mainPCommonBlocks.all (fun blk =>
      decide (blk.1 < blk.2.1 ∧ 0 < blk.2.2.2 ∧
        blk.2.2.1 ≤ blk.1 + blk.2.2.2 ∧ blk.2.1 ≤ blk.2.2.1 + blk.2.2.2 + 1)) = true := by
  decide

/-- Certified tail bound on `[85000, N_tr)` for any cap `C` and `e < 13`:
`‖∑ j ∈ Finset.Ico 85000 N_tr, (8 * f j) * mid(j)^e * exp(-7/20000 * j) * ω^(m*j)‖ ≤ 4 / 10^14`. -/
theorem mainPTail85000_le {C N_tr e m : ℕ} (hN1 : 85000 ≤ N_tr) (hN2 : N_tr ≤ 98264) (he : e < 13)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j) (hf_le : ∀ j, f j ≤ normWeight C j) :
    ‖∑ j ∈ Finset.Ico 85000 N_tr,
        (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))‖ ≤
      4 / (100000000000000 : ℝ) := by
  have hmid_le : ∀ j ∈ Finset.Ico 85000 N_tr, (trialCellMidpoint j : ℝ) ^ e ≤ 2 := by
    intro j hj
    have hj_lt : j < 98264 := lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hN2
    have hm_nn : 0 ≤ (trialCellMidpoint j : ℝ) := by unfold trialCellMidpoint trialMesh; positivity
    have hm_le : (trialCellMidpoint j : ℝ) ≤ 105 / 100 := by
      unfold trialCellMidpoint trialMesh
      have hjr : (j : ℝ) ≤ 98264 := by exact_mod_cast le_of_lt hj_lt
      norm_num; linarith only [hjr]
    calc (trialCellMidpoint j : ℝ) ^ e ≤ (105 / 100 : ℝ) ^ e := pow_le_pow_left₀ hm_nn hm_le e
      _ ≤ (105 / 100 : ℝ) ^ 12 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ 2 := by norm_num
  have hnorm : ‖∑ j ∈ Finset.Ico 85000 N_tr,
        (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))‖ ≤
      16 * ∑ j ∈ Finset.Ico 85000 N_tr,
        normWeight C j * Real.exp (-(7 / 20000 : ℝ) * (j : ℝ)) := by
    calc ‖∑ j ∈ Finset.Ico 85000 N_tr,
            (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
              (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))‖
        ≤ ∑ j ∈ Finset.Ico 85000 N_tr,
            ‖(((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
              (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Ico 85000 N_tr,
            16 * (normWeight C j * Real.exp (-(7 / 20000 : ℝ) * (j : ℝ))) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_exp,
            norm_pow, rootOfUnity_norm jM, one_pow, mul_one]
          have hre : (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)).re = -(7 / 20000 : ℝ) * (j : ℝ) := by simp
          rw [hre]
          have hm_nn : 0 ≤ (trialCellMidpoint j : ℝ) ^ e :=
            pow_nonneg (by unfold trialCellMidpoint trialMesh; positivity) e
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hf_nn j)) hm_nn)]
          have h1 : 8 * f j * (trialCellMidpoint j : ℝ) ^ e ≤ 16 * normWeight C j := by
            have hle1 : f j ≤ normWeight C j := hf_le j
            have hle2 : (trialCellMidpoint j : ℝ) ^ e ≤ 2 := hmid_le j hj
            nlinarith [hf_nn j, hm_nn]
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = 16 * ∑ j ∈ Finset.Ico 85000 N_tr,
            normWeight C j * Real.exp (-(7 / 20000 : ℝ) * (j : ℝ)) := by rw [← Finset.mul_sum]
  by_cases hlt : 85000 < N_tr
  swap
  · have hemp : Finset.Ico 85000 N_tr = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, norm_zero]; positivity
  have hgeom0 := normWeight_finite_geom_le (C := C) (N₀ := 85000) (N₁ := N_tr) (e := 0) hlt
    (σ := 7 / 20000) (by norm_num)
  simp only [pow_zero, mul_one] at hgeom0
  have hgeom : ∑ j ∈ Finset.Ico 85000 N_tr, normWeight C j * Real.exp (-(7 / 20000 : ℝ) * (j : ℝ)) ≤
      ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue 85000 : ℝ) ^ 2 *
        (Real.exp (-(7 / 20000 : ℝ) * (85000 : ℝ)) / (1 - Real.exp (-(7 / 20000 : ℝ)))) := by
    have h1 : 1 - Real.exp (-(7 / 20000 : ℝ) * ((N_tr - 85000 : ℕ) : ℝ)) ≤ 1 := by
      linarith [Real.exp_pos (-(7 / 20000 : ℝ) * ((N_tr - 85000 : ℕ) : ℝ))]
    have hden_pos : 0 < 1 - Real.exp (-(7 / 20000 : ℝ)) := by
      linarith [Real.exp_lt_one_iff.mpr (by norm_num : -(7 / 20000 : ℝ) < 0)]
    have h2 : Real.exp (-(7 / 20000 : ℝ) * (85000 : ℝ)) *
        (1 - Real.exp (-(7 / 20000 : ℝ) * ((N_tr - 85000 : ℕ) : ℝ))) / (1 - Real.exp (-(7 / 20000 : ℝ))) ≤
        Real.exp (-(7 / 20000 : ℝ) * (85000 : ℝ)) / (1 - Real.exp (-(7 / 20000 : ℝ))) :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right (Real.exp_nonneg _) h1) hden_pos.le
    have heq_pre : ((trialMesh : ℝ) * (trialProfileValue 85000 : ℝ) ^ 2 / (cNorm : ℝ)) =
        ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue 85000 : ℝ) ^ 2 := by ring
    rw [heq_pre] at hgeom0
    exact hgeom0.trans (mul_le_mul_of_nonneg_left h2 (by have := trialMesh_pos; have := cNorm_pos; positivity))
  -- Bound (trialMesh / cNorm) * (trialProfileValue 85000)^2 * exp(-7/20000 * 85000) / (1 - exp(-7/20000))
  have hexp_hi : Real.exp (-(7 / 20000 : ℝ) * (85000 : ℝ)) ≤ 1 / (8000000000000 : ℝ) := by
    have h1 : (-(7 / 20000 : ℝ) * (85000 : ℝ)) = -(119 / 4 : ℝ) := by norm_num
    rw [h1, Real.exp_neg]
    have h2 : (8000000000000 : ℝ) ≤ Real.exp (119 / 4 : ℝ) := by
      have hbox : (IBox.expHalve 16 (IBox.ofRat 119 4)).mem (Real.exp (119 / 4 : ℝ)) := by
        have hrat := IBox.mem_ofRat 119 (by decide : (0 : ℤ) < 4)
        have hsm : |(119 / 4 : ℝ) / ((2 ^ 16 : ℕ) : ℝ)| ≤ 1 / 1000 := by norm_num
        exact IBox.mem_expHalve 16 (by simpa using hrat) hsm
      have hchk : (8000000000000 : ℤ) * iScale ≤ (IBox.expHalve 16 (IBox.ofRat 119 4)).lo := by decide +kernel
      have hle : (8000000000000 : ℝ) ≤ ((IBox.expHalve 16 (IBox.ofRat 119 4)).lo : ℝ) / (iScale : ℝ) := by
        rw [le_div_iff₀ iScale_pos]; exact_mod_cast hchk
      exact hle.trans hbox.1
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hden_lo : (1 / 3000 : ℝ) ≤ 1 - Real.exp (-(7 / 20000 : ℝ)) := by
    have hbox : (IBox.expTiny (IBox.ofRat (-7) 20000)).mem (Real.exp (-(7 / 20000 : ℝ))) := by
      have hrat := IBox.mem_ofRat (-7) (by decide : (0 : ℤ) < 20000)
      have heq : ((-7 : ℤ) : ℝ) / ((20000 : ℤ) : ℝ) = -(7 / 20000 : ℝ) := by norm_num
      rw [heq] at hrat
      exact IBox.mem_expTiny hrat (by norm_num)
    have hchk : (IBox.expTiny (IBox.ofRat (-7) 20000)).hi * 3000 ≤ 2999 * iScale := by decide
    have hhi : Real.exp (-(7 / 20000 : ℝ)) ≤ 2999 / 3000 := by
      have h1 : ((IBox.expTiny (IBox.ofRat (-7) 20000)).hi : ℝ) / (iScale : ℝ) ≤ 2999 / 3000 := by
        rw [div_le_div_iff₀ iScale_pos (by norm_num : (0 : ℝ) < 3000)]; exact_mod_cast hchk
      exact hbox.2.trans h1
    linarith only [hhi]
  have hprof_le : (trialProfileValue 85000 : ℝ) ≤ 11 / 100 := by
    unfold trialProfileValue trialProfile trialCellMidpoint trialMesh
    norm_num
  have hw85_le : ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue 85000 : ℝ) ^ 2 ≤ 61 / 10000000 := by
    have hp2 : (trialProfileValue 85000 : ℝ) ^ 2 ≤ (11 / 100 : ℝ) ^ 2 := by
      have hnn : 0 ≤ (trialProfileValue 85000 : ℝ) := by unfold trialProfileValue trialProfile trialCellMidpoint trialMesh; positivity
      nlinarith only [hprof_le, hnn]
    have htm : (trialMesh : ℝ) / (cNorm : ℝ) ≤ 501 / 1000000 := by
      unfold trialMesh cNorm; norm_num
    have hmul := mul_le_mul htm hp2 (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 501 / 1000000)
    linarith only [hmul]
  have hstep : ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue 85000 : ℝ) ^ 2 *
      (Real.exp (-(7 / 20000 : ℝ) * (85000 : ℝ)) / (1 - Real.exp (-(7 / 20000 : ℝ)))) ≤
      (61 / 10000000 : ℝ) * ((1 / 8000000000000 : ℝ) / (1 / 3000 : ℝ)) := by
    refine mul_le_mul hw85_le (div_le_div₀ (by positivity) hexp_hi (by norm_num) hden_lo) ?_ (by positivity)
    exact div_nonneg (Real.exp_nonneg _) (by linarith only [hden_lo])
  have hcomb := hnorm.trans (mul_le_mul_of_nonneg_left (hgeom.trans hstep) (by positivity))
  have hfin : 16 * ((61 / 10000000 : ℝ) * ((1 / 8000000000000 : ℝ) / (1 / 3000 : ℝ))) ≤
      4 / (100000000000000 : ℝ) := by norm_num
  exact hcomb.trans hfin

/-- One-shot 4-region cap lower bound combining `jCapSum_lower_of_four_region`, `jMidSum_le_of_R_bd`,
`jHiSum_le_of_C_tail`, `jAlias_le_of_R_bd`, and `shellGenPolyN_m0_le`. -/
theorem jCapSum_lower_of_four_region_cert {C K1 N_tr : ℕ}
    (hC : 35265 ≤ C) (hK1 : 1 ≤ K1) (hK1_le : K1 ≤ 112)
    (hN1 : 20444 ≤ N_tr) (hN2 : N_tr ≤ 98264)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j) (hf_anti : ∀ j₁ j₂, j₁ ≤ j₂ → f j₂ ≤ f j₁)
    (hw0 : f 0 ≤ (jW0Hi : ℝ)) (hf_le : ∀ j, f j ≤ normWeight C j)
    (hf_lt : ∀ j < 35265, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)
    (W : Fin 11 → Fin 11 → ℕ → ℝ) {R_bd : Fin 11 → Fin 11 → ℝ}
    (hR : ∀ s₁ s₂, ∑ r ∈ Finset.range N_tr, |W s₁ s₂ r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤ R_bd s₁ s₂)
    {main_lo mid1_hi mid2_hi hi_hi alias_hi : ℝ}
    (hmain : main_lo ≤ (1 / ((2 * jH : ℕ) : ℝ)) *
      ((jFreqTerm (2 * jH) (7 / 20000) N_tr f W 0).re +
        2 * ∑ m ∈ Finset.Ico 1 K1, (jFreqTerm (2 * jH) (7 / 20000) N_tr f W m).re))
    (hmid1 : (1 / ((2 * jH : ℕ) : ℝ)) *
      (2 * ∑ m ∈ Finset.Ico K1 112, ‖jFreqTerm (2 * jH) (7 / 20000) N_tr f W m‖) ≤ mid1_hi)
    (hmid2 : (1 / ((2 * jH : ℕ) : ℝ)) *
      (2 * ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, R_bd s₁ s₂ *
        ((pairTuples39 s₁ s₂).map (fun p =>
          (p.1 : ℝ) * (p.2.map (fun e => ((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ))).prod *
            (((jMidPowSumInts.getD (6 - p.2.length) 0 : ℤ) : ℝ) /
              ((16 : ℝ) ^ (39 - p.2.length) * (iScale : ℝ))))).sum) ≤ mid2_hi)
    (hhi : (1 / ((2 * jH : ℕ) : ℝ)) *
      (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, R_bd s₁ s₂ *
        ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          |p.1| * (p.2.map (fun e => ((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ))).prod *
            (((jPeM0HiInts.getD 0 0 : ℤ) : ℝ) / (iScale : ℝ)) ^ (6 - p.2.length))).sum) * (jAbel33Hi : ℝ) ≤ hi_hi)
    (halias : (jAliasExpHi : ℝ) *
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, R_bd s₁ s₂ *
        ((pairTuples39 s₁ s₂).map (fun p =>
          (p.1 : ℝ) * (p.2.map (fun e => ((jPeSigpHiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ))).prod *
            (((jPeSigpHiInts.getD 0 0 : ℤ) : ℝ) / (iScale : ℝ)) ^ (39 - p.2.length))).sum ≤ alias_hi) :
    main_lo - mid1_hi - mid2_hi - hi_hi - alias_hi ≤ jCapSum N_tr f W := by
  set Pm0 : ℕ → ℝ := fun e => ((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ)
  have hPm0_nn : ∀ e, 0 ≤ Pm0 e := by
    intro e; dsimp [Pm0]
    have hall : jPeM0HiInts.all (fun x => decide (0 ≤ x)) = true := by decide
    by_cases he : e < jPeM0HiInts.length
    · rw [List.getD_eq_getElem _ _ he]
      have hge := of_decide_eq_true (List.all_eq_true.mp hall _ (List.getElem_mem he))
      exact div_nonneg (by exact_mod_cast hge) iScale_pos.le
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt he)]; simp
  have hPm0 : ∀ e < 13, ∑ j ∈ Finset.range N_tr, f j * (trialCellMidpoint j : ℝ) ^ e *
      Real.exp (-(7 / 20000 : ℝ) * (j : ℝ)) ≤ Pm0 e :=
    fun e he => shellGenPolyN_m0_le hN2 he hf_nn hf_le hf_lt
  have hPm0_all : ∀ e, ∑ j ∈ Finset.range N_tr, f j * (trialCellMidpoint j : ℝ) ^ e *
      Real.exp (-(7 / 20000 : ℝ) * (j : ℝ)) ≤
      (if e < 13 then Pm0 e else ∑ j ∈ Finset.range N_tr, f j * (trialCellMidpoint j : ℝ) ^ e *
        Real.exp (-(7 / 20000 : ℝ) * (j : ℝ))) := by
    intro e; split_ifs with he
    · exact hPm0 e he
    · exact le_rfl
  have hmid2' := (jMidSum_le_of_R_bd hC hN1 hN2 hf_nn hf_le hf_lt W hR hPm0_nn hPm0).trans hmid2
  have hhi' : (1 / ((2 * jH : ℕ) : ℝ)) *
      (2 * (∑ m ∈ Finset.Ico jMHi jH, ‖jFreqTerm (2 * jH) (7 / 20000) N_tr f W m‖) +
        ‖jFreqTerm (2 * jH) (7 / 20000) N_tr f W jH‖) ≤ hi_hi := by
    have h1 := jHiSum_le_of_C_tail (by omega : 0 < N_tr) hf_nn hf_anti hw0 W hR
      (fun e => by
        split_ifs with he
        · exact hPm0_nn e
        · exact Finset.sum_nonneg (fun j _ => mul_nonneg (mul_nonneg (hf_nn j)
            (pow_nonneg (by unfold trialCellMidpoint trialMesh; positivity) e)) (Real.exp_nonneg _)))
      hPm0_all
    have heq_sum : (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, R_bd s₁ s₂ *
        ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          |p.1| * (p.2.map (fun e => if e < 13 then Pm0 e else
            ∑ j ∈ Finset.range N_tr, f j * (trialCellMidpoint j : ℝ) ^ e *
              Real.exp (-(7 / 20000 : ℝ) * (j : ℝ)))).prod *
            (if 0 < 13 then Pm0 0 else
              ∑ j ∈ Finset.range N_tr, f j * (trialCellMidpoint j : ℝ) ^ 0 *
                Real.exp (-(7 / 20000 : ℝ) * (j : ℝ))) ^ (6 - p.2.length))).sum) =
      (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, R_bd s₁ s₂ *
        ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          |p.1| * (p.2.map Pm0).prod * (Pm0 0) ^ (6 - p.2.length))).sum) := by
      refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₂ _ => ?_))
      congr 1; congr 1
      refine List.map_congr_left (fun p hp => ?_)
      have h0 : (0 : ℕ) < 13 := by decide
      simp only [h0, ↓reduceIte]
      have hlt : ∀ e ∈ p.2, e < 13 := fun e he => by
        have hsum := expandFrom_mem_le_sum 39 (trialAngularList s₁ ++ trialAngularList s₂) [] p hp e he
        have hall : (List.finRange 11).all (fun a => decide ((trialAngularList a).sum ≤ 6)) = true := by decide
        have hs1 := of_decide_eq_true (List.all_eq_true.mp hall s₁ (List.mem_finRange s₁))
        have hs2 := of_decide_eq_true (List.all_eq_true.mp hall s₂ (List.mem_finRange s₂))
        simp only [List.sum_nil, zero_add, List.sum_append] at hsum
        omega
      have hmap : p.2.map (fun e => if e < 13 then Pm0 e else
          ∑ j ∈ Finset.range N_tr, f j * (trialCellMidpoint j : ℝ) ^ e *
            Real.exp (-(7 / 20000 : ℝ) * (j : ℝ))) = p.2.map Pm0 :=
        List.map_congr_left (fun e he => by simp only [hlt e he, ↓reduceIte])
      rw [hmap]
    rw [heq_sum] at h1
    exact h1.trans hhi
  have halias' := (jAlias_le_of_R_bd hN2 hf_nn hf_le hf_lt W hR).trans halias
  exact jCapSum_lower_of_four_region hK1 hK1_le (by decide : 112 ≤ jMHi) (by decide : jMHi ≤ jH)
    (by omega) (by dsimp [jH]; omega) (by norm_num : (1 / 12500 : ℝ) ≤ 7 / 20000)
    hf_nn W hmain hmid1 hmid2' hhi' halias'

/-- Product polynomial approximation error helper: if `|f₁ - evalPoly p₁ u| ≤ e₁` and
`|f₂ - evalPoly p₂ u| ≤ e₂` on `|u| ≤ 1`, then `|f₁ * f₂ - evalPoly ((polyMul p₁ p₂).take len) u|`
is bounded by `e₁ * (‖p₂‖₁ + e₂) + ‖p₁‖₁ * e₂ + tail(len)`. -/
def polyProdTruncBox (p₁ p₂ : List IBox) (e₁ e₂ : ℤ) (len : ℕ) : List IBox × ℤ :=
  let prod := polyMulBox p₁ p₂
  let n1 : ℤ := (p₁.map IBox.absHi).sum
  let n2 : ℤ := (p₂.map IBox.absHi).sum
  let tail : ℤ := polyTruncErrHi prod len
  let errMain : ℤ := ((IBox.mk 0 e₁).mulFast (IBox.mk 0 (n2 + e₂))).hi +
    ((IBox.mk 0 n1).mulFast (IBox.mk 0 e₂)).hi
  (prod.take len, errMain + tail)

lemma mem_polyProdTruncBox {p₁Box p₂Box : List IBox} {p₁ p₂ : List ℝ}
    (hp₁ : PolyMem p₁Box p₁) (hp₂ : PolyMem p₂Box p₂)
    {e₁ e₂ : ℤ} (he₁_nn : 0 ≤ e₁) (he₂_nn : 0 ≤ e₂)
    {f₁ f₂ u : ℝ} (hu : |u| ≤ 1)
    (hf₁ : |f₁ - evalPoly p₁ u| ≤ (e₁ : ℝ) / (iScale : ℝ))
    (hf₂ : |f₂ - evalPoly p₂ u| ≤ (e₂ : ℝ) / (iScale : ℝ)) (len : ℕ) :
    PolyMem (polyProdTruncBox p₁Box p₂Box e₁ e₂ len).1 ((polyMul p₁ p₂).take len) ∧
    |f₁ * f₂ - evalPoly ((polyMul p₁ p₂).take len) u| ≤
      ((polyProdTruncBox p₁Box p₂Box e₁ e₂ len).2 : ℝ) / (iScale : ℝ) := by
  have hisc : (0 : ℝ) < (iScale : ℝ) := iScale_pos
  have hprod_pm : PolyMem (polyMulBox p₁Box p₂Box) (polyMul p₁ p₂) := PolyMem.mul hp₁ hp₂
  have htake_pm : PolyMem ((polyMulBox p₁Box p₂Box).take len) ((polyMul p₁ p₂).take len) :=
    PolyMem.take hprod_pm len
  refine ⟨htake_pm, ?_⟩
  set n1 : ℤ := (p₁Box.map IBox.absHi).sum
  set n2 : ℤ := (p₂Box.map IBox.absHi).sum
  have hp1_le : |evalPoly p₁ u| ≤ (n1 : ℝ) / (iScale : ℝ) := by
    have h1 := evalPoly_take_sub_abs_le (p := p₁) hu 0
    simp only [List.take_zero, List.drop_zero, evalPoly, sub_zero] at h1
    have h2 := polyTruncErrHi_ge hp₁ 0
    simpa [polyTruncErrHi, n1] using h1.trans h2
  have hp2_le : |evalPoly p₂ u| ≤ (n2 : ℝ) / (iScale : ℝ) := by
    have h1 := evalPoly_take_sub_abs_le (p := p₂) hu 0
    simp only [List.take_zero, List.drop_zero, evalPoly, sub_zero] at h1
    have h2 := polyTruncErrHi_ge hp₂ 0
    simpa [polyTruncErrHi, n2] using h1.trans h2
  have hf2_le : |f₂| ≤ ((n2 + e₂ : ℤ) : ℝ) / (iScale : ℝ) := by
    have htri : |f₂| ≤ |f₂ - evalPoly p₂ u| + |evalPoly p₂ u| := by
      simpa using abs_add_le (f₂ - evalPoly p₂ u) (evalPoly p₂ u)
    have hadd : (e₂ : ℝ) / (iScale : ℝ) + (n2 : ℝ) / (iScale : ℝ) = ((n2 + e₂ : ℤ) : ℝ) / (iScale : ℝ) := by
      push_cast; ring
    linarith only [htri, hf₂, hp2_le, hadd]
  have hmul_err : |f₁ * f₂ - evalPoly (polyMul p₁ p₂) u| ≤
      ((e₁ : ℝ) / (iScale : ℝ)) * (((n2 + e₂ : ℤ) : ℝ) / (iScale : ℝ)) +
      ((n1 : ℝ) / (iScale : ℝ)) * ((e₂ : ℝ) / (iScale : ℝ)) := by
    rw [evalPoly_polyMul]
    have h := abs_mul_sub_mul_le hf₂ hf₁ hf2_le hp1_le
    rw [mul_comm f₂ f₁, mul_comm (evalPoly p₂ u) (evalPoly p₁ u)] at h
    linarith only [h]
  have htail_err : |evalPoly (polyMul p₁ p₂) u - evalPoly ((polyMul p₁ p₂).take len) u| ≤
      (polyTruncErrHi (polyMulBox p₁Box p₂Box) len : ℝ) / (iScale : ℝ) :=
    (evalPoly_take_sub_abs_le hu len).trans (polyTruncErrHi_ge hprod_pm len)
  have hm1 : ((IBox.mk 0 e₁).mulFast (IBox.mk 0 (n2 + e₂))).mem
      (((e₁ : ℝ) / (iScale : ℝ)) * (((n2 + e₂ : ℤ) : ℝ) / (iScale : ℝ))) :=
    IBox.mem_mulFast ⟨by simp; positivity, le_rfl⟩
      ⟨by simpa using (abs_nonneg f₂).trans hf2_le, le_rfl⟩
  have hm2 : ((IBox.mk 0 n1).mulFast (IBox.mk 0 e₂)).mem
      (((n1 : ℝ) / (iScale : ℝ)) * ((e₂ : ℝ) / (iScale : ℝ))) :=
    IBox.mem_mulFast ⟨by simp; exact (abs_nonneg _).trans hp1_le, le_rfl⟩
      ⟨by simp; positivity, le_rfl⟩
  have htri : |f₁ * f₂ - evalPoly ((polyMul p₁ p₂).take len) u| ≤
      |f₁ * f₂ - evalPoly (polyMul p₁ p₂) u| +
      |evalPoly (polyMul p₁ p₂) u - evalPoly ((polyMul p₁ p₂).take len) u| := by
    have := abs_add_le (f₁ * f₂ - evalPoly (polyMul p₁ p₂) u)
      (evalPoly (polyMul p₁ p₂) u - evalPoly ((polyMul p₁ p₂).take len) u)
    simpa using this
  dsimp [polyProdTruncBox]
  push_cast
  rw [add_div, add_div]
  linarith only [htri, hmul_err, htail_err, hm1.2, hm2.2]

/-- Certified `IBox` upper bound on `|z|` for `z` enclosed in `b : CBox`:
`(|z.re| + |z.im|) ≤ (b.re.absHi + b.im.absHi) / iScale`. -/
def CBox.normL1Hi (b : CBox) : ℤ := b.re.absHi + b.im.absHi

lemma CBox.norm_le_normL1Hi {z : ℂ} {b : CBox} (hz : b.mem z) :
    ‖z‖ ≤ (b.normL1Hi : ℝ) / (iScale : ℝ) := by
  have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
  have h2 := IBox.abs_le_absHi hz.1
  have h3 := IBox.abs_le_absHi hz.2
  unfold CBox.normL1Hi
  push_cast; rw [add_div]
  linarith only [h1, h2, h3]

/-- Certified upper bound on `‖jFreqTerm (2 * jH) (7 / 20000) N_tr f W m‖` from `R_bd` and
scaled `8 * P_e(z_m)` norm bounds `pe8Hi : ℕ → ℤ`. -/
theorem norm_jFreqTerm_le_of_Pe8 {N_tr m : ℕ} {f : ℕ → ℝ} (W : Fin 11 → Fin 11 → ℕ → ℝ)
    {R_bd : Fin 11 → Fin 11 → ℝ}
    (hR : ∀ s₁ s₂, ∑ r ∈ Finset.range N_tr, |W s₁ s₂ r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤ R_bd s₁ s₂)
    {pe8Hi : ℕ → ℤ} (hpe_nn : ∀ e < 13, 0 ≤ pe8Hi e)
    (hpe : ∀ e < 13, ‖shellGenPolyN N_tr (fun j => 8 * f j) e
        (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m)‖ ≤
      (pe8Hi e : ℝ) / (iScale : ℝ)) :
    ‖jFreqTerm (2 * jH) (7 / 20000) N_tr f W m‖ ≤
      (1 / (8 : ℝ) ^ 39) * ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, R_bd s₁ s₂ *
        ((pairTuples39 s₁ s₂).map (fun p =>
          (p.1 : ℝ) * (p.2.map (fun e => (pe8Hi e : ℝ) / (iScale : ℝ))).prod *
            ((pe8Hi 0 : ℝ) / (iScale : ℝ)) ^ (39 - p.2.length))).sum := by
  have h2H_eq : 2 * jH = jM := by decide
  rw [h2H_eq]
  have hsc := jFreqTerm_scale jM (7 / 20000) N_tr f W (S := 8) (T := 1)
    (by norm_num) (by norm_num) m
  have hW1 : (fun a b r => W a b r / (1 : ℝ)) = W := by ext a b r; simp
  rw [hW1] at hsc
  rw [hsc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (8 : ℝ) ^ 39)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set B : ℕ → ℝ := fun e => if e < 13 then (pe8Hi e : ℝ) / (iScale : ℝ) else 0
  have hB_nn : ∀ e, 0 ≤ B e := fun e => by
    dsimp [B]; split_ifs with he
    · exact div_nonneg (by exact_mod_cast hpe_nn e he) iScale_pos.le
    · exact le_rfl
  have hB : ∀ e < 13, ‖shellGenPolyN N_tr (fun j => 8 * f j) e
      (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m)‖ ≤ B e := fun e he => by
    simpa [B, he] using hpe e he
  have h1 := norm_jFreqTerm_le_of_Pe (M := jM) (σ := 7 / 20000) (N_tr := N_tr)
    (f := fun j => 8 * f j) W (m := m) hR hB_nn hB
  refine h1.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₂ _ => ?_))
  congr 1; congr 1
  refine List.map_congr_left (fun p hp => ?_)
  have h0 : (0 : ℕ) < 13 := by decide
  have hlt : ∀ e ∈ p.2, e < 13 := fun e he => by
    have hall : (List.finRange 11).all (fun a => (List.finRange 11).all (fun b =>
        (pairTuples39 a b).all (fun q => q.2.all (fun x => decide (x < 13))))) = true := by decide +kernel
    have h1' := List.all_eq_true.mp hall s₁ (List.mem_finRange s₁)
    have h2' := List.all_eq_true.mp h1' s₂ (List.mem_finRange s₂)
    have h3' := List.all_eq_true.mp h2' p hp
    exact of_decide_eq_true (List.all_eq_true.mp h3' e he)
  have hmap : p.2.map B = p.2.map (fun e => (pe8Hi e : ℝ) / (iScale : ℝ)) :=
    List.map_congr_left (fun e he => by dsimp [B]; rw [if_pos (hlt e he)])
  rw [hmap]
  simp [B, h0]

/-- Midpoint power polynomial `(trialCellMidpoint (N₀ + t))^q` as a polynomial in `u = t / W`. -/
noncomputable def midPowPolyReal (N₀ W q : ℕ) : List ℝ :=
  (List.range q).foldl
    (fun acc _ => polyMul acc [(trialCellMidpoint N₀ : ℝ), (W : ℝ) * (trialMesh : ℝ)]) [1]

lemma evalPoly_midPowPolyReal {N₀ W q : ℕ} (hW : 0 < W) (t : ℕ) :
    evalPoly (midPowPolyReal N₀ W q) ((t : ℝ) / (W : ℝ)) = (trialCellMidpoint (N₀ + t) : ℝ) ^ q := by
  have hlin : evalPoly [(trialCellMidpoint N₀ : ℝ), (W : ℝ) * (trialMesh : ℝ)] ((t : ℝ) / (W : ℝ)) =
      (trialCellMidpoint (N₀ + t) : ℝ) := by
    simp only [evalPoly, mul_zero, add_zero]
    have hWr : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold trialCellMidpoint trialMesh
    push_cast; field_simp [hWr]; ring
  unfold midPowPolyReal
  induction q with
  | zero => simp [evalPoly]
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        evalPoly_polyMul, ih, hlin, pow_succ]

/-- `IBox` version of `midPowPolyReal N₀ W q`. -/
def midPowPolyBox (N₀ W q : ℕ) : List IBox :=
  let lin : List IBox :=
    [IBox.ofRat ((2 * (N₀ : ℤ) + 1) * 2742997) (2 * 258046918656),
     IBox.ofRat ((W : ℤ) * 2742997) 258046918656]
  (List.range q).foldl (fun acc _ => polyMulBox acc lin) [IBox.ofInt 1]

lemma PolyMem_midPowPolyBox (N₀ W q : ℕ) :
    PolyMem (midPowPolyBox N₀ W q) (midPowPolyReal N₀ W q) := by
  have h0 : (IBox.ofRat ((2 * (N₀ : ℤ) + 1) * 2742997) (2 * 258046918656)).mem (trialCellMidpoint N₀ : ℝ) := by
    have h1 := IBox.mem_ofRat ((2 * (N₀ : ℤ) + 1) * 2742997) (by decide : (0 : ℤ) < 2 * 258046918656)
    have heq : (((2 * (N₀ : ℤ) + 1) * 2742997 : ℤ) : ℝ) / ((2 * 258046918656 : ℤ) : ℝ) = (trialCellMidpoint N₀ : ℝ) := by
      unfold trialCellMidpoint trialMesh; push_cast; ring
    rwa [heq] at h1
  have h1 : (IBox.ofRat ((W : ℤ) * 2742997) 258046918656).mem ((W : ℝ) * (trialMesh : ℝ)) := by
    have h1' := IBox.mem_ofRat ((W : ℤ) * 2742997) (by decide : (0 : ℤ) < 258046918656)
    have heq : (((W : ℤ) * 2742997 : ℤ) : ℝ) / ((258046918656 : ℤ) : ℝ) = (W : ℝ) * (trialMesh : ℝ) := by
      unfold trialMesh; push_cast; ring
    rwa [heq] at h1'
  have hlin : PolyMem [IBox.ofRat ((2 * (N₀ : ℤ) + 1) * 2742997) (2 * 258046918656),
      IBox.ofRat ((W : ℤ) * 2742997) 258046918656]
      [(trialCellMidpoint N₀ : ℝ), (W : ℝ) * (trialMesh : ℝ)] :=
    ⟨h0, h1, trivial⟩
  unfold midPowPolyBox midPowPolyReal
  induction q with
  | zero => exact ⟨by simpa using IBox.mem_ofInt 1, trivial⟩
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact PolyMem.mul ih hlin

/-- Degree-`≤ 10` polynomial approximation to `margWeight C_sh (N₀ + t) * (trialCellMidpoint (N₀ + t))^q`
on `t ∈ [0, W)` when `N₀ + W ≤ C_sh` (so `rhoBar C_sh = 1`). -/
def margIntegrandLtCPolyBox (N₀ W q : ℕ) : List IBox :=
  let base := polyScaleBox (IBox.ofRat 2742997 258046918656) (profPolyBox N₀ W 11)
  (polyMulBox base (midPowPolyBox N₀ W q)).take 11

lemma margIntegrandLtC_approx {C_sh N₀ W q : ℕ} (hW : 0 < W) (hNC : N₀ + W ≤ C_sh)
    (hB2 : ((907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ))) < 1 + (907 / 5 : ℝ) * (trialCellMidpoint N₀ : ℝ))
    (hA1 : 0 < ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (N₀ : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 1 100))).lo)
    (hA2 : 0 < ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (N₀ : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).lo)
    {t : ℕ} (ht : t ∈ Finset.range W) :
    let pReal := (polyMul (polyScale (trialMesh : ℝ) (profPoly N₀ W 11)) (midPowPolyReal N₀ W q)).take 11
    |margWeight C_sh (N₀ + t) * (trialCellMidpoint (N₀ + t) : ℝ) ^ q -
      evalPoly pReal ((t : ℝ) / (W : ℝ))| ≤
      (trialMesh : ℝ) * profPolyErr N₀ W 11 * (trialCellMidpoint (N₀ + W) : ℝ) ^ q +
      (polyTruncErrHi (polyMulBox (polyScaleBox (IBox.ofRat 2742997 258046918656) (profPolyBox N₀ W 11))
        (midPowPolyBox N₀ W q)) 11 : ℝ) / (iScale : ℝ) := by
  have ht_lt : t < W := Finset.mem_range.mp ht
  have hC_pos : 0 < C_sh := by omega
  have hWr : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  have hu : |(t : ℝ) / (W : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one hWr]
    exact_mod_cast le_of_lt ht_lt
  have hdist : |((N₀ + t : ℕ) : ℝ) - (N₀ : ℝ)| ≤ (W : ℝ) := by
    push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg t)]
    exact_mod_cast le_of_lt ht_lt
  have hprof := trialProfileValue_poly_approx (D := 11) hW hB2 hdist
  have hdiff_u : (((N₀ + t : ℕ) : ℝ) - (N₀ : ℝ)) / (W : ℝ) = (t : ℝ) / (W : ℝ) := by
    push_cast; ring
  rw [hdiff_u] at hprof
  have hmw : margWeight C_sh (N₀ + t) = (trialMesh : ℝ) * (trialProfileValue (N₀ + t) : ℝ) := by
    unfold margWeight
    rw [rhoBar_eq_one_of_lt hC_pos (by omega : N₀ + t < C_sh), mul_one]
  set fullP : List ℝ := polyMul (polyScale (trialMesh : ℝ) (profPoly N₀ W 11)) (midPowPolyReal N₀ W q)
  have hpm_full : PolyMem (polyMulBox (polyScaleBox (IBox.ofRat 2742997 258046918656) (profPolyBox N₀ W 11))
      (midPowPolyBox N₀ W q)) fullP := by
    refine PolyMem.mul (PolyMem.scale ?_ (mem_profPolyBox N₀ W 11 hA1 hA2)) (PolyMem_midPowPolyBox N₀ W q)
    have htm := IBox.mem_ofRat 2742997 (by decide : (0 : ℤ) < 258046918656)
    have heq : ((2742997 : ℤ) : ℝ) / ((258046918656 : ℤ) : ℝ) = (trialMesh : ℝ) := by
      unfold trialMesh; norm_num
    rwa [heq] at htm
  have htrunc := (evalPoly_take_sub_abs_le (p := fullP) hu 11).trans (polyTruncErrHi_ge hpm_full 11)
  have hfull_err : |margWeight C_sh (N₀ + t) * (trialCellMidpoint (N₀ + t) : ℝ) ^ q -
      evalPoly fullP ((t : ℝ) / (W : ℝ))| ≤
      (trialMesh : ℝ) * profPolyErr N₀ W 11 * (trialCellMidpoint (N₀ + W) : ℝ) ^ q := by
    rw [hmw, evalPoly_polyMul, evalPoly_polyScale, evalPoly_midPowPolyReal hW t]
    have hfac : (trialMesh : ℝ) * (trialProfileValue (N₀ + t) : ℝ) * (trialCellMidpoint (N₀ + t) : ℝ) ^ q -
        (trialMesh : ℝ) * evalPoly (profPoly N₀ W 11) ((t : ℝ) / (W : ℝ)) * (trialCellMidpoint (N₀ + t) : ℝ) ^ q =
        (trialMesh : ℝ) * ((trialProfileValue (N₀ + t) : ℝ) - evalPoly (profPoly N₀ W 11) ((t : ℝ) / (W : ℝ))) *
          (trialCellMidpoint (N₀ + t) : ℝ) ^ q := by ring
    rw [hfac, abs_mul, abs_mul, abs_of_pos trialMesh_pos]
    have hm_nn : 0 ≤ (trialCellMidpoint (N₀ + t) : ℝ) := by unfold trialCellMidpoint trialMesh; positivity
    rw [abs_of_nonneg (pow_nonneg hm_nn q)]
    have hm_le : (trialCellMidpoint (N₀ + t) : ℝ) ≤ (trialCellMidpoint (N₀ + W) : ℝ) := by
      unfold trialCellMidpoint; push_cast
      have : ((N₀ + t : ℕ) : ℝ) ≤ ((N₀ + W : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ + t ≤ N₀ + W)
      push_cast at this
      nlinarith only [this, trialMesh_pos]
    have h1 := mul_le_mul_of_nonneg_left hprof trialMesh_pos.le
    exact mul_le_mul h1 (pow_le_pow_left₀ hm_nn hm_le q) (pow_nonneg hm_nn q)
      (mul_nonneg trialMesh_pos.le ((abs_nonneg _).trans hprof))
  have htri : |margWeight C_sh (N₀ + t) * (trialCellMidpoint (N₀ + t) : ℝ) ^ q -
      evalPoly (fullP.take 11) ((t : ℝ) / (W : ℝ))| ≤
      |margWeight C_sh (N₀ + t) * (trialCellMidpoint (N₀ + t) : ℝ) ^ q - evalPoly fullP ((t : ℝ) / (W : ℝ))| +
      |evalPoly fullP ((t : ℝ) / (W : ℝ)) - evalPoly (fullP.take 11) ((t : ℝ) / (W : ℝ))| := by
    have := abs_add_le
      (margWeight C_sh (N₀ + t) * (trialCellMidpoint (N₀ + t) : ℝ) ^ q - evalPoly fullP ((t : ℝ) / (W : ℝ)))
      (evalPoly fullP ((t : ℝ) / (W : ℝ)) - evalPoly (fullP.take 11) ((t : ℝ) / (W : ℝ)))
    simpa using this
  exact htri.trans (add_le_add hfull_err htrunc)

end TrialJCertMainP

end PrimeGap186
