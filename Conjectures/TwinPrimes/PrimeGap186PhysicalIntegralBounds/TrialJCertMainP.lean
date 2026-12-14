import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertShells

open scoped BigOperators

namespace PrimeGap186

section TrialJCertMainP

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
`‖∑ j ∈ Finset.Ico 85000 N_tr, (8 * f j) * mid(j)^e * exp(-7/20000 * j) * ω^(m*j)‖ ≤ 1 / 10^15`. -/
theorem mainPTail85000_le {C N_tr e m : ℕ} (hN1 : 85000 ≤ N_tr) (hN2 : N_tr ≤ 98264) (he : e < 13)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j) (hf_le : ∀ j, f j ≤ normWeight C j) :
    ‖∑ j ∈ Finset.Ico 85000 N_tr,
        (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))‖ ≤
      1 / (1000000000000000 : ℝ) := by
  have hmid_le : ∀ j ∈ Finset.Ico 85000 N_tr, (trialCellMidpoint j : ℝ) ^ e ≤ (2 : ℝ) ^ 12 := by
    intro j hj
    have hj_lt : j < 98264 := lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hN2
    have hm_nn : 0 ≤ (trialCellMidpoint j : ℝ) := by unfold trialCellMidpoint trialMesh; positivity
    have hm_le2 : (trialCellMidpoint j : ℝ) ≤ 2 := by
      unfold trialCellMidpoint trialMesh
      have hjr : (j : ℝ) ≤ 98264 := by exact_mod_cast le_of_lt hj_lt
      norm_num; linarith only [hjr]
    calc (trialCellMidpoint j : ℝ) ^ e ≤ (2 : ℝ) ^ e := pow_le_pow_left₀ hm_nn hm_le2 e
      _ ≤ (2 : ℝ) ^ 12 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hnorm : ‖∑ j ∈ Finset.Ico 85000 N_tr,
        (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))‖ ≤
      (8 * (2 : ℝ) ^ 12) * ∑ j ∈ Finset.Ico 85000 N_tr,
        normWeight C j * Real.exp (-(7 / 20000 : ℝ) * (j : ℝ)) := by
    calc ‖∑ j ∈ Finset.Ico 85000 N_tr,
            (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
              (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))‖
        ≤ ∑ j ∈ Finset.Ico 85000 N_tr,
            ‖(((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
              (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Ico 85000 N_tr,
            (8 * (2 : ℝ) ^ 12) * (normWeight C j * Real.exp (-(7 / 20000 : ℝ) * (j : ℝ))) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_exp,
            norm_pow, norm_rootOfUnity (by decide : 0 < jM), one_pow, mul_one]
          have hre : (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)).re = -(7 / 20000 : ℝ) * (j : ℝ) := by simp
          rw [hre]
          have hm_nn : 0 ≤ (trialCellMidpoint j : ℝ) ^ e :=
            pow_nonneg (by unfold trialCellMidpoint trialMesh; positivity) e
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hf_nn j)) hm_nn)]
          have h1 : 8 * f j * (trialCellMidpoint j : ℝ) ^ e ≤ (8 * (2 : ℝ) ^ 12) * normWeight C j := by
            have hle1 : f j ≤ normWeight C j := hf_le j
            have hle2 : (trialCellMidpoint j : ℝ) ^ e ≤ (2 : ℝ) ^ 12 := hmid_le j hj
            nlinarith [hf_nn j, hm_nn]
          exact mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = (8 * (2 : ℝ) ^ 12) * ∑ j ∈ Finset.Ico 85000 N_tr,
            normWeight C j * Real.exp (-(7 / 20000 : ℝ) * (j : ℝ)) := by rw [← Finset.mul_sum]
  have hgeom := normWeight_finite_geom_le (C := C) (a := 85000) (b := N_tr) hN1
    (σ := 7 / 20000) (by norm_num)
  -- Bound (trialMesh / cNorm) * (trialProfileValue 85000)^2 * exp(-7/20000 * 85000) / (1 - exp(-7/20000))
  have hexp_hi : Real.exp (-(7 / 20000 : ℝ) * (85000 : ℝ)) ≤ 1 / (1000000000000 : ℝ) := by
    have h1 : (-(7 / 20000 : ℝ) * (85000 : ℝ)) = -(119 / 4 : ℝ) := by norm_num
    rw [h1, Real.exp_neg]
    have h2 : (1000000000000 : ℝ) ≤ Real.exp (119 / 4 : ℝ) := by
      have hbox : (expHalve 16 (IBox.ofRat 119 4)).mem (Real.exp (119 / 4 : ℝ)) := by
        have hrat := IBox.mem_ofRat 119 (by decide : (0 : ℤ) < 4)
        have hsm : |(119 / 4 : ℝ) / ((2 ^ 16 : ℕ) : ℝ)| ≤ 1 / 1000 := by norm_num
        exact mem_expHalve 16 (by simpa using hrat) hsm
      have hchk : (1000000000000 : ℤ) * iScale ≤ (expHalve 16 (IBox.ofRat 119 4)).lo := by decide
      have hle : (1000000000000 : ℝ) ≤ ((expHalve 16 (IBox.ofRat 119 4)).lo : ℝ) / (iScale : ℝ) := by
        rw [le_div_iff₀ iScale_pos]; exact_mod_cast hchk
      exact hle.trans hbox.1
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hden_lo : (1 / 3000 : ℝ) ≤ 1 - Real.exp (-(7 / 20000 : ℝ)) := by
    have hbox : (IBox.expTiny (IBox.ofRat (-7) 20000)).mem (Real.exp (-(7 / 20000 : ℝ))) := by
      have hrat := IBox.mem_ofRat (-7) (by decide : (0 : ℤ) < 20000)
      have heq : ((-7 : ℤ) : ℝ) / (20000 : ℝ) = -(7 / 20000 : ℝ) := by norm_num
      rw [heq] at hrat
      exact IBox.mem_expTiny hrat (by norm_num)
    have hchk : (IBox.expTiny (IBox.ofRat (-7) 20000)).hi * 3000 ≤ 2999 * iScale := by decide
    have hhi : Real.exp (-(7 / 20000 : ℝ)) ≤ 2999 / 3000 := by
      have h1 : ((IBox.expTiny (IBox.ofRat (-7) 20000)).hi : ℝ) / (iScale : ℝ) ≤ 2999 / 3000 := by
        rw [div_le_div_iff₀ iScale_pos (by norm_num : (0 : ℝ) < 3000)]; exact_mod_cast hchk
      exact hbox.2.trans h1
    linarith only [hhi]
  have hprof_le : (trialProfileValue 85000 : ℝ) ≤ 1 / 8 := by
    unfold trialProfileValue trialProfile trialCellMidpoint trialMesh
    norm_num
  have hw85_le : ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue 85000 : ℝ) ^ 2 ≤ 1 / 10000000 := by
    have hp2 : (trialProfileValue 85000 : ℝ) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      have hnn : 0 ≤ (trialProfileValue 85000 : ℝ) := by unfold trialProfileValue trialProfile trialCellMidpoint trialMesh; positivity
      nlinarith only [hprof_le, hnn]
    have htm : (trialMesh : ℝ) / (cNorm : ℝ) ≤ 1 / 200000 := by
      unfold trialMesh cNorm; norm_num
    nlinarith only [hp2, htm, trialMesh_pos, cNorm_pos]
  have hstep : ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue 85000 : ℝ) ^ 2 *
      (Real.exp (-(7 / 20000 : ℝ) * (85000 : ℝ)) / (1 - Real.exp (-(7 / 20000 : ℝ)))) ≤
      (1 / 10000000 : ℝ) * ((1 / 1000000000000 : ℝ) / (1 / 3000 : ℝ)) := by
    refine mul_le_mul hw85_le (div_le_div₀ (by positivity) hexp_hi (by norm_num) hden_lo) ?_ (by positivity)
    exact div_nonneg (Real.exp_nonneg _) (by linarith only [hden_lo])
  have hcomb := hnorm.trans (mul_le_mul_of_nonneg_left (hgeom.trans hstep) (by positivity))
  have hfin : (8 * (2 : ℝ) ^ 12) * ((1 / 10000000 : ℝ) * ((1 / 1000000000000 : ℝ) / (1 / 3000 : ℝ))) ≤
      1 / (1000000000000000 : ℝ) := by norm_num
  exact hcomb.trans hfin

/-- Symmetric `CBox` evaluation of the scaled frequency term
`jFreqTerm jM (7/20000) N_tr (8 * f) (W / 10^32) m` from `rBox` and `peBox`. -/
def evalScaledFreqBox (rBox : Fin 11 → Fin 11 → CBox) (peBox : ℕ → CBox) : CBox :=
  (List.finRange 11).foldl (fun acc₁ s₁ =>
    (List.finRange 11).foldl (fun acc₂ s₂ =>
      acc₂.add ((rBox s₁ s₂).mulFast (evalPairAngularBox peBox s₁ s₂))) acc₁)
    (CBox.ofIBox (IBox.ofInt 0))

private lemma foldl_cbox_add_fin {α : Type*} (L : List α) (f : α → CBox) (g : α → ℂ)
    (hfg : ∀ x ∈ L, (f x).mem (g x)) (init : CBox) (z0 : ℂ) (h0 : init.mem z0) :
    (L.foldl (fun acc x => acc.add (f x)) init).mem (z0 + (L.map g).sum) := by
  induction L generalizing init z0 with
  | nil => simpa using h0
  | cons a t ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have ha := hfg a (by simp)
      have h1 := ih (fun x hx => hfg x (by simp [hx])) (init.add (f a)) (z0 + g a) (CBox.mem_add h0 ha)
      have heq : z0 + g a + (t.map g).sum = z0 + (g a + (t.map g).sum) := by ring
      rwa [heq] at h1

theorem mem_evalScaledFreqBox {N_tr m : ℕ} {f : ℕ → ℝ} {W : Fin 11 → Fin 11 → ℕ → ℝ}
    {rBox : Fin 11 → Fin 11 → CBox} {peBox : ℕ → CBox}
    (hr : ∀ s₁ s₂ : Fin 11,
      (rBox s₁ s₂).mem (jRadialDFT jM (7 / 20000) N_tr (fun a b r => W a b r / (10 : ℝ) ^ 32) s₁ s₂ m))
    (hpe : ∀ e < 13, (peBox e).mem (shellGenPolyN N_tr (fun j => 8 * f j) e
      (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m))) :
    (evalScaledFreqBox rBox peBox).mem
      (jFreqTerm jM (7 / 20000) N_tr (fun j => 8 * f j) (fun a b r => W a b r / (10 : ℝ) ^ 32) m) := by
  set z : ℂ := Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m
  have hinner : ∀ s₁ : Fin 11, ∀ init : CBox, ∀ z0 : ℂ, init.mem z0 →
      ((List.finRange 11).foldl (fun acc₂ s₂ =>
        acc₂.add ((rBox s₁ s₂).mulFast (evalPairAngularBox peBox s₁ s₂))) init).mem
        (z0 + ∑ s₂ : Fin 11,
          jRadialDFT jM (7 / 20000) N_tr (fun a b r => W a b r / (10 : ℝ) ^ 32) s₁ s₂ m *
          ((pairTuples39 s₁ s₂).map (fun p => (p.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) p.2 z)).sum) := by
    intro s₁ init z0 h0
    have h1 := foldl_cbox_add_fin (List.finRange 11)
      (fun s₂ => (rBox s₁ s₂).mulFast (evalPairAngularBox peBox s₁ s₂))
      (fun s₂ => jRadialDFT jM (7 / 20000) N_tr (fun a b r => W a b r / (10 : ℝ) ^ 32) s₁ s₂ m *
        ((pairTuples39 s₁ s₂).map (fun p => (p.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) p.2 z)).sum)
      (fun s₂ _ => CBox.mem_mulFast (hr s₁ s₂) (mem_evalPairAngularBox hpe s₁ s₂))
      init z0 h0
    have hsum_eq : ((List.finRange 11).map (fun s₂ =>
        jRadialDFT jM (7 / 20000) N_tr (fun a b r => W a b r / (10 : ℝ) ^ 32) s₁ s₂ m *
        ((pairTuples39 s₁ s₂).map (fun p => (p.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) p.2 z)).sum)).sum =
      ∑ s₂ : Fin 11,
        jRadialDFT jM (7 / 20000) N_tr (fun a b r => W a b r / (10 : ℝ) ^ 32) s₁ s₂ m *
        ((pairTuples39 s₁ s₂).map (fun p => (p.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) p.2 z)).sum := by
      rw [← Finset.sum_toList]
      have hnd : (List.finRange 11).Nodup := List.nodup_finRange 11
      have hperm : (Finset.univ : Finset (Fin 11)).toList.Perm (List.finRange 11) := by
        rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnd]
        intro x; simp
      exact (hperm.symm.map _).sum_eq
    rwa [hsum_eq] at h1
  have houter : ∀ (L : List (Fin 11)) (init : CBox) (z0 : ℂ), init.mem z0 →
      (L.foldl (fun acc₁ s₁ =>
        (List.finRange 11).foldl (fun acc₂ s₂ =>
          acc₂.add ((rBox s₁ s₂).mulFast (evalPairAngularBox peBox s₁ s₂))) acc₁) init).mem
        (z0 + (L.map (fun s₁ => ∑ s₂ : Fin 11,
          jRadialDFT jM (7 / 20000) N_tr (fun a b r => W a b r / (10 : ℝ) ^ 32) s₁ s₂ m *
          ((pairTuples39 s₁ s₂).map (fun p => (p.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) p.2 z)).sum)).sum) := by
    intro L
    induction L with
    | nil => intro init z0 h0; simpa using h0
    | cons a t ih =>
        intro init z0 h0
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have h1 := hinner a init z0 h0
        have h2 := ih _ _ h1
        have heq : z0 + (∑ s₂ : Fin 11,
            jRadialDFT jM (7 / 20000) N_tr (fun a_1 b r => W a_1 b r / (10 : ℝ) ^ 32) a s₂ m *
            ((pairTuples39 a s₂).map (fun p => (p.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) p.2 z)).sum) +
          (t.map (fun s₁ => ∑ s₂ : Fin 11,
            jRadialDFT jM (7 / 20000) N_tr (fun a_1 b r => W a_1 b r / (10 : ℝ) ^ 32) s₁ s₂ m *
            ((pairTuples39 s₁ s₂).map (fun p => (p.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) p.2 z)).sum)).sum =
          z0 + ((∑ s₂ : Fin 11,
            jRadialDFT jM (7 / 20000) N_tr (fun a_1 b r => W a_1 b r / (10 : ℝ) ^ 32) a s₂ m *
            ((pairTuples39 a s₂).map (fun p => (p.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) p.2 z)).sum) +
          (t.map (fun s₁ => ∑ s₂ : Fin 11,
            jRadialDFT jM (7 / 20000) N_tr (fun a_1 b r => W a_1 b r / (10 : ℝ) ^ 32) s₁ s₂ m *
            ((pairTuples39 s₁ s₂).map (fun p => (p.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) p.2 z)).sum)).sum) := by ring
        rwa [heq] at h2
  have hfull := houter (List.finRange 11) (CBox.ofIBox (IBox.ofInt 0)) 0
    (CBox.mem_ofIBox (by simpa using IBox.mem_ofInt 0))
  have hsum_eq : (0 : ℂ) + ((List.finRange 11).map (fun s₁ => ∑ s₂ : Fin 11,
      jRadialDFT jM (7 / 20000) N_tr (fun a b r => W a b r / (10 : ℝ) ^ 32) s₁ s₂ m *
      ((pairTuples39 s₁ s₂).map (fun p => (p.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) p.2 z)).sum)).sum =
    jFreqTerm jM (7 / 20000) N_tr (fun j => 8 * f j) (fun a b r => W a b r / (10 : ℝ) ^ 32) m := by
    rw [zero_add, jFreqTerm_eq_sym_sum]
    rw [← Finset.sum_toList]
    have hnd : (List.finRange 11).Nodup := List.nodup_finRange 11
    have hperm : (Finset.univ : Finset (Fin 11)).toList.Perm (List.finRange 11) := by
      rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnd]
      intro x; simp
    exact (hperm.symm.map _).sum_eq
  rwa [hsum_eq] at hfull

/-- Unscaled real lower bound on `(jFreqTerm jM (7/20000) N_tr f W m).re` from `evalScaledFreqBox`. -/
theorem jFreqTerm_re_ge_of_scaled {N_tr m : ℕ} {f : ℕ → ℝ} {W : Fin 11 → Fin 11 → ℕ → ℝ}
    {rBox : Fin 11 → Fin 11 → CBox} {peBox : ℕ → CBox}
    (hr : ∀ s₁ s₂ : Fin 11,
      (rBox s₁ s₂).mem (jRadialDFT jM (7 / 20000) N_tr (fun a b r => W a b r / (10 : ℝ) ^ 32) s₁ s₂ m))
    (hpe : ∀ e < 13, (peBox e).mem (shellGenPolyN N_tr (fun j => 8 * f j) e
      (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m))) :
    ((10 : ℝ) ^ 32 / (8 : ℝ) ^ 39) * (((evalScaledFreqBox rBox peBox).re.lo : ℝ) / (iScale : ℝ)) ≤
      (jFreqTerm jM (7 / 20000) N_tr f W m).re := by
  have hsc := jFreqTerm_scale jM (7 / 20000) N_tr f W (S := 8) (T := (10 : ℝ) ^ 32)
    (by norm_num) (by positivity) m
  have hre : (jFreqTerm jM (7 / 20000) N_tr f W m).re =
      ((10 : ℝ) ^ 32 / (8 : ℝ) ^ 39) *
        (jFreqTerm jM (7 / 20000) N_tr (fun j => 8 * f j) (fun a b r => W a b r / (10 : ℝ) ^ 32) m).re := by
    rw [hsc]; simp
  rw [hre]
  exact mul_le_mul_of_nonneg_left (mem_evalScaledFreqBox hr hpe).1.1 (by positivity)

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
      exact div_nonneg (Int.cast_nonneg.mpr hge) iScale_pos.le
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
        -- Every exponent in expandSignature of trialAngularList is ≤ 12
        have hall : (List.finRange 11).all (fun a => (List.finRange 11).all (fun b =>
            (expandSignature 39 (trialAngularList a ++ trialAngularList b)).all (fun q =>
              q.2.all (fun x => decide (x < 13))))) = true := by decide
        have h1' := List.all_eq_true.mp hall s₁ (List.mem_finRange s₁)
        have h2' := List.all_eq_true.mp h1' s₂ (List.mem_finRange s₂)
        have h3' := List.all_eq_true.mp h2' p hp
        exact of_decide_eq_true (List.all_eq_true.mp h3' e he)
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
  have htake_pm : PolyMem ((polyMulBox p₁Box p₂Box).take len) ((polyMul p₁ p₂).take len) := by
    refine ⟨by simp [hprod_pm.1], fun i hi => ?_⟩
    simp only [List.getElem_take]
    have hlt : i < (polyMulBox p₁Box p₂Box).length :=
      lt_of_lt_of_le (by simpa using hi) (List.length_take_le len _)
    exact hprod_pm.2 i hlt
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
    have h := abs_mul_sub_mul_le f₁ (evalPoly p₁ u) f₂ (evalPoly p₂ u)
    have h1 : |f₁ - evalPoly p₁ u| * |f₂| ≤ ((e₁ : ℝ) / (iScale : ℝ)) * (((n2 + e₂ : ℤ) : ℝ) / (iScale : ℝ)) :=
      mul_le_mul hf₁ hf2_le (abs_nonneg _) (div_nonneg (Int.cast_nonneg.mpr he₁_nn) hisc.le)
    have h2 : |evalPoly p₁ u| * |f₂ - evalPoly p₂ u| ≤ ((n1 : ℝ) / (iScale : ℝ)) * ((e₂ : ℝ) / (iScale : ℝ)) :=
      mul_le_mul hp1_le hf₂ (abs_nonneg _) ((abs_nonneg _).trans hp1_le)
    linarith only [h, h1, h2]
  have htail_err : |evalPoly (polyMul p₁ p₂) u - evalPoly ((polyMul p₁ p₂).take len) u| ≤
      (polyTruncErrHi (polyMulBox p₁Box p₂Box) len : ℝ) / (iScale : ℝ) :=
    (evalPoly_take_sub_abs_le hu len).trans (polyTruncErrHi_ge hprod_pm len)
  have hm1 : ((IBox.mk 0 e₁).mulFast (IBox.mk 0 (n2 + e₂))).mem
      (((e₁ : ℝ) / (iScale : ℝ)) * (((n2 + e₂ : ℤ) : ℝ) / (iScale : ℝ))) :=
    IBox.mem_mulFast ⟨by simp; positivity, le_rfl⟩
      ⟨by simp; exact (abs_nonneg f₂).trans hf2_le, le_rfl⟩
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
    · exact div_nonneg (Int.cast_nonneg.mpr (hpe_nn e he)) iScale_pos.le
    · exact le_rfl
  have hB : ∀ e < 13, ‖shellGenPolyN N_tr (fun j => 8 * f j) e
      (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m)‖ ≤ B e := fun e he => by
    simpa [B, he] using hpe e he
  have h1 := norm_jFreqTerm_le_of_Pe (M := jM) (σ := 7 / 20000) (N_tr := N_tr)
    (f := fun j => 8 * f j) W (m := m) (by decide) hR hB_nn hB
  refine h1.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₂ _ => ?_))
  congr 1; congr 1
  refine List.map_congr_left (fun p hp => ?_)
  have h0 : (0 : ℕ) < 13 := by decide
  have hlt := (pairTuples39_valid s₁ s₂ p hp).2
  have hmap : p.2.map B = p.2.map (fun e => (pe8Hi e : ℝ) / (iScale : ℝ)) :=
    List.map_congr_left (fun e he => by dsimp [B]; rw [if_pos (hlt e he)])
  rw [hmap]
  simp [B, h0]

/-- Evaluate a single block `[a, b)` of `8 * shellGenPolyN N_tr f e (exp(-7/20000) * ω^m)`
when `b ≤ C` (where `f j = (trialMesh / cNorm) * (trialProfileValue j)^2`). -/
def evalMainPeBlockLtC (a b jc W D Nt e m : ℕ) (errInt : ℤ) : CBox :=
  let expJc := CBox.expNegRoot jM m jc 14 8 jSigmaNum jSigmaDen
  let uBox := expArgNegBox jM m W jSigmaNum jSigmaDen
  let pBox := polyScaleBox (IBox.ofInt 8) (normWeightLtCPolyBox jc W D)
  let sps := shiftedPowSums a b jc (D + e + Nt)
  let moms := (List.range Nt).map (fun n => liftMidpointMomentBox jc W e n pBox sps)
  evalExpBlock expJc uBox moms errInt

private lemma length_polyAddBox (p q : List IBox) : (polyAddBox p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [polyAddBox]
  | cons a t ih =>
      cases q with
      | nil => simp [polyAddBox]
      | cons b s => simp [polyAddBox, ih s]

theorem mem_evalMainPeBlockLtC {C a b jc W D Nt e m : ℕ}
    (hab : a ≤ b) (hW : 0 < W) (hjc : jc ≤ 98264) (hbC : b ≤ C)
    (hB2 : ((907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ))) < 1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ))
    (hdist : ∀ j ∈ Finset.Ico a b, |(j : ℝ) - (jc : ℝ)| ≤ (W : ℝ))
    (hA1 : 0 < ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 1 100))).lo)
    (hA2 : 0 < ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).lo)
    {f : ℕ → ℝ} (hf : ∀ j ∈ Finset.Ico a b, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)
    {errInt : ℤ}
    (herr : let w : ℂ := (-((7 / 20000 : ℝ)) : ℝ) + ((2 * Real.pi * (m : ℝ) / (jM : ℝ)) : ℝ) * Complex.I
      Real.exp (w.re * (jc : ℝ)) * (∑ j ∈ Finset.Ico a b, |evalPoly (polyScale 8 (polyScale ((trialMesh : ℝ) / (cNorm : ℝ)) (profSqPoly jc W D))) (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) * (trialCellMidpoint j : ℝ) ^ e|) *
        ((‖w‖ * (W : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (W : ℝ))) ≤
      (errInt : ℝ) / (iScale : ℝ))
    {errPoly : ℤ}
    (herrPoly : (∑ j ∈ Finset.Ico a b, 8 * ((trialMesh : ℝ) / (cNorm : ℝ)) * profSqPolyErr jc W D * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-(7 / 20000 : ℝ) * (j : ℝ))) ≤
      (errPoly : ℝ) / (iScale : ℝ)) :
    ((evalMainPeBlockLtC a b jc W D Nt e m errInt).widen errPoly).mem
      (∑ j ∈ Finset.Ico a b, (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
        (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) := by
  set w : ℂ := (-((7 / 20000 : ℝ)) : ℝ) + ((2 * Real.pi * (m : ℝ) / (jM : ℝ)) : ℝ) * Complex.I
  set pReal : List ℝ := polyScale 8 (polyScale ((trialMesh : ℝ) / (cNorm : ℝ)) (profSqPoly jc W D))
  have hpm : PolyMem (polyScaleBox (IBox.ofInt 8) (normWeightLtCPolyBox jc W D)) pReal :=
    PolyMem.scale (by simpa using IBox.mem_ofInt 8) (mem_normWeightLtCPolyBox jc W D hA1 hA2)
  have hjc_small : |(((jSigmaNum : ℝ) / (jSigmaDen : ℝ)) * (jc : ℝ)) / ((2 ^ 14 : ℕ) : ℝ)| ≤ 1 / 1000 := by
    dsimp [jSigmaNum, jSigmaDen]; rw [abs_of_nonneg (by positivity)]
    have hjcr : (jc : ℝ) ≤ 98264 := by exact_mod_cast hjc
    norm_num; linarith only [hjcr]
  have hexp := CBox.mem_expNegRoot (M := jM) (m := m) (jc := jc) (k_exp := 14) (k_trig := 8) (by decide) (by decide) hjc_small
  have hexp_eq : Complex.exp (-(((jSigmaNum : ℝ) / (jSigmaDen : ℝ)) : ℂ) * (jc : ℂ)) * rootOfUnity jM ^ (m * jc) =
      Complex.exp (w * (jc : ℂ)) := by
    simpa only [jSigmaNum, jSigmaDen, w] using exp_neg_root_pow_eq jM m jc (7 / 20000 : ℝ)
  rw [hexp_eq] at hexp
  have hu := mem_expArgNegBox (M := jM) (m := m) (W := W) (by decide) (sigmaNum := jSigmaNum) (sigmaDen := jSigmaDen) (by decide)
  have hu_eq : ((-((jSigmaNum : ℝ) / (jSigmaDen : ℝ)) : ℝ) +
      ((2 * Real.pi * (m : ℝ) / (jM : ℝ)) : ℝ) * Complex.I) * (W : ℂ) = w * (W : ℂ) := by
    dsimp [w, jSigmaNum, jSigmaDen]; push_cast; rfl
  rw [hu_eq] at hu
  have hplen : pReal.length ≤ D + 1 := by
    have h1 : (polyScaleBox (IBox.ofInt 8) (normWeightLtCPolyBox jc W D)).length = pReal.length := hpm.1
    rw [← h1]
    simp [polyScaleBox, normWeightLtCPolyBox, length_polyAddBox, invLinSqCoeffsBox, invLinCoeffsBox]
  have hmoms : ∀ n (hn : n < Nt),
      (((List.range Nt).map (fun n => liftMidpointMomentBox jc W e n
        (polyScaleBox (IBox.ofInt 8) (normWeightLtCPolyBox jc W D))
        (shiftedPowSums a b jc (D + e + Nt))))[n]'(by simp [hn])).mem
        (∑ j ∈ Finset.Ico a b, (evalPoly pReal (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) * (trialCellMidpoint j : ℝ) ^ e) *
          (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n) := by
    intro n hn
    simp only [List.getElem_map, List.getElem_range]
    exact mem_liftMidpointMomentBox hab hW hpm (by omega)
  have hblk := mem_evalExpBlock hW hdist
    (fun j => evalPoly pReal (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) * (trialCellMidpoint j : ℝ) ^ e)
    w hexp hu (by simp) hmoms herr
  -- Triangle inequality between actual sum and polynomial sum
  have hsum_eq : ∑ j ∈ Finset.Ico a b,
        (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j)) =
      ∑ j ∈ Finset.Ico a b,
        (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) * Complex.exp (w * (j : ℂ)) :=
    Finset.sum_congr rfl (fun j _ => by rw [exp_neg_root_pow_eq])
  rw [hsum_eq]
  have hdiff : ‖(∑ j ∈ Finset.Ico a b, (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) * Complex.exp (w * (j : ℂ))) -
      (∑ j ∈ Finset.Ico a b, ((evalPoly pReal (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
        Complex.exp (w * (j : ℂ)))‖ ≤ (errPoly : ℝ) / (iScale : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ j ∈ Finset.Ico a b, _‖
        ≤ ∑ j ∈ Finset.Ico a b, ‖(((8 * f j - evalPoly pReal (((j : ℝ) - (jc : ℝ)) / (W : ℝ))) *
            (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) * Complex.exp (w * (j : ℂ))‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => le_of_eq ?_))
          congr 1; push_cast; ring
      _ ≤ ∑ j ∈ Finset.Ico a b, 8 * ((trialMesh : ℝ) / (cNorm : ℝ)) * profSqPolyErr jc W D *
            (trialCellMidpoint j : ℝ) ^ e * Real.exp (-(7 / 20000 : ℝ) * (j : ℝ)) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
          have hre : (w * (j : ℂ)).re = -(7 / 20000 : ℝ) * (j : ℝ) := by dsimp [w]; simp
          rw [hre, abs_mul]
          have hm_nn : 0 ≤ (trialCellMidpoint j : ℝ) ^ e :=
            pow_nonneg (by unfold trialCellMidpoint trialMesh; positivity) e
          rw [abs_of_nonneg hm_nn]
          have hpsq := trialProfileValue_sq_poly_approx hW hB2 (hdist j hj)
          have hpeq : 8 * f j - evalPoly pReal (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) =
              8 * ((trialMesh : ℝ) / (cNorm : ℝ)) *
                ((trialProfileValue j : ℝ) ^ 2 - evalPoly (profSqPoly jc W D) (((j : ℝ) - (jc : ℝ)) / (W : ℝ))) := by
            rw [hf j hj]; dsimp [pReal]; rw [evalPoly_polyScale, evalPoly_polyScale]; ring
          rw [hpeq, abs_mul, abs_of_pos (by have := trialMesh_pos; have := cNorm_pos; positivity)]
          have h1 := mul_le_mul_of_nonneg_left hpsq (by have := trialMesh_pos; have := cNorm_pos; positivity : 0 ≤ 8 * ((trialMesh : ℝ) / (cNorm : ℝ)))
          have h2 := mul_le_mul_of_nonneg_right h1 hm_nn
          exact mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
      _ ≤ (errPoly : ℝ) / (iScale : ℝ) := herrPoly
  exact CBox.mem_widen hblk hdiff

/-- General polynomial-approximated block evaluator for `8 * shellGenPolyN`:
given `pBox` enclosing a real polynomial `pReal` approximating `8 * f j` on `j ∈ [a, b)` with
error `≤ errF / iScale`, returns a `CBox` enclosing
`∑ j ∈ Finset.Ico a b, (8 * f j * mid(j)^e) * exp(-7/20000 * j) * ω^(m*j)`. -/
def evalMainPeBlockPoly (a b jc W Nt e m : ℕ) (pBox : List IBox) (errTaylor errPoly : ℤ) : CBox :=
  let expJc := CBox.expNegRoot jM m jc 14 8 jSigmaNum jSigmaDen
  let uBox := expArgNegBox jM m W jSigmaNum jSigmaDen
  let sps := shiftedPowSums a b jc (pBox.length + e + Nt)
  let moms := (List.range Nt).map (fun n => liftMidpointMomentBox jc W e n pBox sps)
  (evalExpBlock expJc uBox moms errTaylor).widen errPoly

theorem mem_evalMainPeBlockPoly {a b jc W Nt e m : ℕ}
    (hab : a ≤ b) (hW : 0 < W) (hjc : jc ≤ 98264)
    (hdist : ∀ j ∈ Finset.Ico a b, |(j : ℝ) - (jc : ℝ)| ≤ (W : ℝ))
    {pBox : List IBox} {pReal : List ℝ} (hpm : PolyMem pBox pReal)
    {f : ℕ → ℝ} {errTaylor errPoly : ℤ}
    (herr : let w : ℂ := (-((7 / 20000 : ℝ)) : ℝ) + ((2 * Real.pi * (m : ℝ) / (jM : ℝ)) : ℝ) * Complex.I
      Real.exp (w.re * (jc : ℝ)) * (∑ j ∈ Finset.Ico a b, |evalPoly pReal (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) * (trialCellMidpoint j : ℝ) ^ e|) *
        ((‖w‖ * (W : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (W : ℝ))) ≤
      (errTaylor : ℝ) / (iScale : ℝ))
    (herrPoly : ∑ j ∈ Finset.Ico a b,
        |8 * f j - evalPoly pReal (((j : ℝ) - (jc : ℝ)) / (W : ℝ))| *
          (trialCellMidpoint j : ℝ) ^ e * Real.exp (-(7 / 20000 : ℝ) * (j : ℝ)) ≤
      (errPoly : ℝ) / (iScale : ℝ)) :
    (evalMainPeBlockPoly a b jc W Nt e m pBox errTaylor errPoly).mem
      (∑ j ∈ Finset.Ico a b, (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
        (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) := by
  set w : ℂ := (-((7 / 20000 : ℝ)) : ℝ) + ((2 * Real.pi * (m : ℝ) / (jM : ℝ)) : ℝ) * Complex.I
  have hjc_small : |(((jSigmaNum : ℝ) / (jSigmaDen : ℝ)) * (jc : ℝ)) / ((2 ^ 14 : ℕ) : ℝ)| ≤ 1 / 1000 := by
    dsimp [jSigmaNum, jSigmaDen]; rw [abs_of_nonneg (by positivity)]
    have hjcr : (jc : ℝ) ≤ 98264 := by exact_mod_cast hjc
    norm_num; linarith only [hjcr]
  have hexp := CBox.mem_expNegRoot (M := jM) (m := m) (jc := jc) (k_exp := 14) (k_trig := 8) (by decide) (by decide) hjc_small
  have hexp_eq : Complex.exp (-(((jSigmaNum : ℝ) / (jSigmaDen : ℝ)) : ℂ) * (jc : ℂ)) * rootOfUnity jM ^ (m * jc) =
      Complex.exp (w * (jc : ℂ)) := by
    simpa only [jSigmaNum, jSigmaDen, w] using exp_neg_root_pow_eq jM m jc (7 / 20000 : ℝ)
  rw [hexp_eq] at hexp
  have hu := mem_expArgNegBox (M := jM) (m := m) (W := W) (by decide) (sigmaNum := jSigmaNum) (sigmaDen := jSigmaDen) (by decide)
  have hu_eq : ((-((jSigmaNum : ℝ) / (jSigmaDen : ℝ)) : ℝ) +
      ((2 * Real.pi * (m : ℝ) / (jM : ℝ)) : ℝ) * Complex.I) * (W : ℂ) = w * (W : ℂ) := by
    dsimp [w, jSigmaNum, jSigmaDen]; push_cast; rfl
  rw [hu_eq] at hu
  have hmoms : ∀ n (hn : n < Nt),
      (((List.range Nt).map (fun n => liftMidpointMomentBox jc W e n pBox
        (shiftedPowSums a b jc (pBox.length + e + Nt))))[n]'(by simp [hn])).mem
        (∑ j ∈ Finset.Ico a b, (evalPoly pReal (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) * (trialCellMidpoint j : ℝ) ^ e) *
          (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n) := by
    intro n hn
    simp only [List.getElem_map, List.getElem_range]
    exact mem_liftMidpointMomentBox hab hW hpm (by rw [← hpm.1]; omega)
  have hblk := mem_evalExpBlock hW hdist
    (fun j => evalPoly pReal (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) * (trialCellMidpoint j : ℝ) ^ e)
    w hexp hu (by simp) hmoms herr
  have hsum_eq : ∑ j ∈ Finset.Ico a b,
        (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j)) =
      ∑ j ∈ Finset.Ico a b,
        (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) * Complex.exp (w * (j : ℂ)) :=
    Finset.sum_congr rfl (fun j _ => by rw [exp_neg_root_pow_eq])
  rw [hsum_eq]
  have hdiff : ‖(∑ j ∈ Finset.Ico a b, (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) * Complex.exp (w * (j : ℂ))) -
      (∑ j ∈ Finset.Ico a b, ((evalPoly pReal (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
        Complex.exp (w * (j : ℂ)))‖ ≤ (errPoly : ℝ) / (iScale : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ j ∈ Finset.Ico a b, _‖
        ≤ ∑ j ∈ Finset.Ico a b, ‖(((8 * f j - evalPoly pReal (((j : ℝ) - (jc : ℝ)) / (W : ℝ))) *
            (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) * Complex.exp (w * (j : ℂ))‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => le_of_eq ?_))
          congr 1; push_cast; ring
      _ = ∑ j ∈ Finset.Ico a b, |8 * f j - evalPoly pReal (((j : ℝ) - (jc : ℝ)) / (W : ℝ))| *
            (trialCellMidpoint j : ℝ) ^ e * Real.exp (-(7 / 20000 : ℝ) * (j : ℝ)) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
          have hre : (w * (j : ℂ)).re = -(7 / 20000 : ℝ) * (j : ℝ) := by dsimp [w]; simp
          rw [hre, abs_mul]
          have hm_nn : 0 ≤ (trialCellMidpoint j : ℝ) ^ e :=
            pow_nonneg (by unfold trialCellMidpoint trialMesh; positivity) e
          rw [abs_of_nonneg hm_nn]
      _ ≤ (errPoly : ℝ) / (iScale : ℝ) := herrPoly
  exact CBox.mem_widen hblk hdiff

/-- Midpoint power polynomial `(trialCellMidpoint (N₀ + t))^q` as a polynomial in `u = t / W`. -/
def midPowPolyReal (N₀ W q : ℕ) : List ℝ :=
  (List.range q).foldl
    (fun acc _ => polyMul acc [(trialCellMidpoint N₀ : ℝ), (W : ℝ) * (trialMesh : ℝ)]) [1]

lemma evalPoly_midPowPolyReal {N₀ W q : ℕ} (hW : 0 < W) (t : ℕ) :
    evalPoly (midPowPolyReal N₀ W q) ((t : ℝ) / (W : ℝ)) = (trialCellMidpoint (N₀ + t) : ℝ) ^ q := by
  unfold midPowPolyReal
  rw [evalPoly_pow_foldl]
  congr 1
  simp only [evalPoly, mul_zero, add_zero]
  have hWr : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold trialCellMidpoint trialMesh
  push_cast; field_simp [hWr]; ring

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
    have heq : (((W : ℤ) * 2742997 : ℤ) : ℝ) / (258046918656 : ℝ) = (W : ℝ) * (trialMesh : ℝ) := by
      unfold trialMesh; push_cast; ring
    rwa [heq] at h1'
  have hlin : PolyMem [IBox.ofRat ((2 * (N₀ : ℤ) + 1) * 2742997) (2 * 258046918656),
      IBox.ofRat ((W : ℤ) * 2742997) 258046918656]
      [(trialCellMidpoint N₀ : ℝ), (W : ℝ) * (trialMesh : ℝ)] := by
    refine ⟨rfl, fun i hi => ?_⟩
    cases i with
    | zero => exact h0
    | succ k =>
        cases k with
        | zero => exact h1
        | succ _ => exact absurd hi (by simp)
  unfold midPowPolyBox midPowPolyReal
  induction q with
  | zero =>
      refine ⟨rfl, fun i hi => ?_⟩
      cases i with
      | zero => simpa using IBox.mem_ofInt 1
      | succ _ => exact absurd hi (by simp)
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
  have hprof := trialProfileValue_poly_approx hW hB2 hdist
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
    simpa [trialMesh] using IBox.mem_ofRat 2742997 (by decide : (0 : ℤ) < 258046918656)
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
      unfold trialCellMidpoint
      have : ((N₀ + t : ℕ) : ℝ) ≤ ((N₀ + W : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ + t ≤ N₀ + W)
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
