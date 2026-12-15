import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertMidChecksB

open scoped BigOperators
open Real Complex

namespace PrimeGap186

section TrialJCertMid

def jMidPowSumInts : List ℤ := [
  2858157180697104731269467933,
  5066032963761413026191232802,
  8987673248117627147301749873,
  15958822320460320291102238039,
  28360089104765649423987369868,
  50436872550178815389848027814,
  89764513802936141807492278976
]

def computeMidPowSumBox (d : ℕ) : IBox :=
  p0MidHiInts.foldl (fun acc r =>
    let rt := r + 19000000000000
    let b : IBox := ⟨16 * rt, 16 * rt⟩
    acc.add (b.pow d)) (IBox.ofInt 0)

lemma jMidPowSum_ok_33 : (computeMidPowSumBox 33).hi ≤ jMidPowSumInts.getD 0 0 := by decide +kernel
lemma jMidPowSum_ok_34 : (computeMidPowSumBox 34).hi ≤ jMidPowSumInts.getD 1 0 := by decide +kernel
lemma jMidPowSum_ok_35 : (computeMidPowSumBox 35).hi ≤ jMidPowSumInts.getD 2 0 := by decide +kernel
lemma jMidPowSum_ok_36 : (computeMidPowSumBox 36).hi ≤ jMidPowSumInts.getD 3 0 := by decide +kernel
lemma jMidPowSum_ok_37 : (computeMidPowSumBox 37).hi ≤ jMidPowSumInts.getD 4 0 := by decide +kernel
lemma jMidPowSum_ok_38 : (computeMidPowSumBox 38).hi ≤ jMidPowSumInts.getD 5 0 := by decide +kernel
lemma jMidPowSum_ok_39 : (computeMidPowSumBox 39).hi ≤ jMidPowSumInts.getD 6 0 := by decide +kernel

/-- Certified cap-independent upper bounds on `P_e(exp(-σ))` (`e = 0..12`, scale `iScale`). -/
def jPeM0HiInts : List ℤ := [
  241188375654164625, 2861240605793613, 102733191171565, 7139536887689,
  772721397223, 119338898708, 24743482999, 6424211647,
  1952907902, 662349795, 244108349, 97037166,
  42051544
]

/-- Certified cap-independent upper bounds on `P_e(exp(-σ'))` (`e = 0..12`, scale `iScale`). -/
def jPeSigpHiInts : List ℤ := [
  388029699198850887, 18164472234104923, 3716256839513582, 1374167011540835,
  693925458050955, 426440828296025, 299214272047361, 230258052691274,
  189252043833005, 163202465877819, 145877127962330, 134007981210113,
  125753438983410
]

private lemma common35_chain :
    blocksChained ((commonJBlocks.take 35).map (fun t => (t.1, t.2.1))) = true := by decide

private lemma common35_endpoints :
    ((commonJBlocks.take 35).map (fun t => (t.1, t.2.1))).head? = some (0, 108) ∧
    ((commonJBlocks.take 35).map (fun t => (t.1, t.2.1))).getLast? = some (19744, 20444) := by decide

/-- Soundness of `midBlockErrInt`: bounds the `evalExpBlock` Taylor remainder for `m < 440` and `jc ≤ 20444`. -/
lemma le_midBlockErrInt {jc W nt m : ℕ} {m0Hi : ℤ} {S_abs : ℝ}
    (hjc : jc ≤ 20444) (hW : W ≤ 350) (hm : m < 440)
    (hS0 : 0 ≤ S_abs) (hSm : S_abs ≤ (m0Hi : ℝ) / (iScale : ℝ)) :
    let w : ℂ := -((7 / 20000 : ℝ) : ℂ) + (2 * Real.pi * (m : ℝ) / (jM : ℝ) : ℝ) * Complex.I
    Real.exp (w.re * (jc : ℝ)) * S_abs *
      ((‖w‖ * (W : ℝ)) ^ nt / (Nat.factorial nt : ℝ) * Real.exp (‖w‖ * (W : ℝ))) ≤
    (midBlockErrInt jc W m0Hi m nt : ℝ) / (iScale : ℝ) := by
  dsimp only
  set w : ℂ := -((7 / 20000 : ℝ) : ℂ) + (2 * Real.pi * (m : ℝ) / (jM : ℝ) : ℝ) * Complex.I
  have hu_mem := mem_expArgNegBox (M := jM) (m := m) (W := W) (by decide) (sigmaNum := jSigmaNum) (sigmaDen := jSigmaDen) (by decide)
  set uBox := expArgNegBox jM m W jSigmaNum jSigmaDen
  have hw_eq : (-(((jSigmaNum : ℝ) / (jSigmaDen : ℝ) : ℝ) : ℂ) +
      (2 * Real.pi * (m : ℝ) / (jM : ℝ) : ℝ) * Complex.I) * (W : ℂ) = w * (W : ℂ) := by
    dsimp [w, jSigmaNum, jSigmaDen]; push_cast; rfl
  rw [hw_eq] at hu_mem
  have hre_le : |(w * (W : ℂ)).re| ≤ (uBox.re.absUpper : ℝ) / (iScale : ℝ) :=
    IBox.abs_le_absUpper hu_mem.1
  have him_le : |(w * (W : ℂ)).im| ≤ (uBox.im.absUpper : ℝ) / (iScale : ℝ) :=
    IBox.abs_le_absUpper hu_mem.2
  have hnorm_le : ‖w‖ * (W : ℝ) ≤ ((uBox.re.absUpper + uBox.im.absUpper : ℤ) : ℝ) / (iScale : ℝ) := by
    have h1 : ‖w‖ * (W : ℝ) = ‖w * (W : ℂ)‖ := by rw [norm_mul, Complex.norm_natCast]
    rw [h1]
    have h2 : ‖w * (W : ℂ)‖ ≤ |(w * (W : ℂ)).re| + |(w * (W : ℂ)).im| := Complex.norm_le_abs_re_add_abs_im _
    push_cast; rw [add_div]; linarith only [h2, hre_le, him_le]
  have huNorm_mem : (⟨0, uBox.re.absUpper + uBox.im.absUpper⟩ : IBox).mem (‖w‖ * (W : ℝ)) := by
    refine ⟨?_, hnorm_le⟩
    simp only [Int.cast_zero, zero_div]; positivity
  have hu_small : |(‖w‖ * (W : ℝ)) / ((2 ^ 13 : ℕ) : ℝ)| ≤ 1 / 1000 := by
    rw [abs_of_nonneg (by positivity)]
    have hpi : Real.pi ≤ 315 / 100 := by
      have := IBox.mem_pi.2; simp only [IBox.pi, iScale, Int.cast_ofNat] at this; linarith
    have hre : |w.re| ≤ 7 / 20000 := by dsimp [w]; norm_num
    have him : |w.im| ≤ 11 / 1000 := by
      dsimp [w]; simp only [Complex.ofReal_im, neg_zero, zero_add,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero]
      rw [abs_of_nonneg (by positivity)]
      have hm' : (m : ℝ) ≤ 440 := by exact_mod_cast hm.le
      unfold jM; nlinarith only [hpi, hm']
    have hwn : ‖w‖ ≤ 227 / 20000 := by
      have := Complex.norm_le_abs_re_add_abs_im w; linarith only [this, hre, him]
    have hWr : (W : ℝ) ≤ 350 := by exact_mod_cast hW
    have hmul : ‖w‖ * (W : ℝ) ≤ (227 / 20000 : ℝ) * 350 := mul_le_mul hwn hWr (Nat.cast_nonneg W) (by norm_num)
    norm_num at hmul ⊢; linarith only [hmul]
  have hexpU := IBox.mem_expHalve 13 huNorm_mem hu_small
  have hjc_arg : (IBox.ofRat (-jSigmaNum * (jc : ℤ)) jSigmaDen).mem (w.re * (jc : ℝ)) := by
    have h1 := IBox.mem_ofRat (-jSigmaNum * (jc : ℤ)) (by decide : (0 : ℤ) < jSigmaDen)
    have heq : ((-jSigmaNum * (jc : ℤ) : ℤ) : ℝ) / (jSigmaDen : ℝ) = w.re * (jc : ℝ) := by
      dsimp [w, jSigmaNum, jSigmaDen]; simp; ring
    rwa [heq] at h1
  have hjc_small : |(w.re * (jc : ℝ)) / ((2 ^ 13 : ℕ) : ℝ)| ≤ 1 / 1000 := by
    have hwre : w.re = -(7 / 20000 : ℝ) := by dsimp [w]; simp
    rw [hwre, abs_div, abs_mul, abs_of_neg (by norm_num : -(7 / 20000 : ℝ) < 0),
      abs_of_nonneg (Nat.cast_nonneg jc), abs_of_pos (by norm_num : (0 : ℝ) < ((2 ^ 13 : ℕ) : ℝ))]
    have hjcr : (jc : ℝ) ≤ 20444 := by exact_mod_cast hjc
    norm_num; linarith only [hjcr]
  have hexpJc := IBox.mem_expHalve 13 hjc_arg hjc_small
  have hS_mem : (⟨0, m0Hi⟩ : IBox).mem S_abs := ⟨by simp [hS0], hSm⟩
  have hfact : (IBox.ofRat 1 (Nat.factorial nt : ℤ)).mem (1 / (Nat.factorial nt : ℝ)) := by
    have h1 := IBox.mem_ofRat 1 (Int.natCast_pos.mpr (Nat.factorial_pos nt))
    simpa only [Int.cast_one, Int.cast_natCast] using h1
  have hprod := IBox.mem_mulFast (IBox.mem_mulFast hexpJc hS_mem)
    (IBox.mem_mulFast (IBox.mem_mulFast (IBox.mem_pow huNorm_mem nt) hfact) hexpU)
  have heq_val : Real.exp (w.re * (jc : ℝ)) * S_abs *
      ((‖w‖ * (W : ℝ)) ^ nt * (1 / (Nat.factorial nt : ℝ)) * Real.exp (‖w‖ * (W : ℝ))) =
      Real.exp (w.re * (jc : ℝ)) * S_abs *
      ((‖w‖ * (W : ℝ)) ^ nt / (Nat.factorial nt : ℝ) * Real.exp (‖w‖ * (W : ℝ))) := by ring
  rw [heq_val] at hprod
  exact hprod.2

/-- Soundness of `evalCommon35P0Box m` for `112 ≤ m < 440`. -/
theorem mem_evalCommon35P0Box {m : ℕ} (hm1 : 112 ≤ m) (hm2 : m < 440)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j)
    (hf : ∀ j < 35265, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2) :
    (evalCommon35P0Box m).mem
      (∑ j ∈ Finset.Ico 0 20444, (f j : ℂ) * (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m) ^ j) := by
  set nt : ℕ := if m < 260 then 14 else 18
  have hnt_le : nt ≤ 18 := by dsimp [nt]; split_ifs <;> omega
  set w : ℂ := -((7 / 20000 : ℝ) : ℂ) + (2 * Real.pi * (m : ℝ) / (jM : ℝ) : ℝ) * Complex.I
  have hsplit : ∑ j ∈ Finset.Ico 0 20444, (f j : ℂ) * (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m) ^ j =
      ((commonJBlocks.take 35).map (fun blk =>
        ∑ j ∈ Finset.Ico blk.1 blk.2.1, (f j : ℂ) * Complex.exp (w * (j : ℂ)))).sum := by
    have h1 := sum_Ico_blocks (fun j => (f j : ℂ) * (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m) ^ j)
      ((commonJBlocks.take 35).map (fun t => (t.1, t.2.1))) 0 20444
      (by have := common35_endpoints.1; rcases h : (commonJBlocks.take 35).map (fun t => (t.1, t.2.1)) with _ | ⟨p, ps⟩ <;> simp_all)
      common35_chain
      (by rw [common35_endpoints.2]; omega)
    rw [h1, List.map_map]
    exact congrArg List.sum (List.map_congr_left (fun blk _ => Finset.sum_congr rfl (fun j _ => by
      rw [exp_neg_root_pow_eq])))
  rw [hsplit]
  have hstep : ∀ idx (hidx : idx < 35),
      let blk := commonJBlocks.getD idx (0, 0, 0, 1)
      let moms := (common35P0Moms.getD idx []).take nt
      let m0Hi := (moms.getD 0 (IBox.ofInt 0)).hi
      let expJc := CBox.expNegRoot jM m blk.2.2.1 13 8 jSigmaNum jSigmaDen
      let uBox := expArgNegBox jM m blk.2.2.2 jSigmaNum jSigmaDen
      let eInt := midBlockErrInt blk.2.2.1 blk.2.2.2 m0Hi m nt
      (evalExpBlock expJc uBox moms eInt).mem
        (∑ j ∈ Finset.Ico blk.1 blk.2.1, (f j : ℂ) * Complex.exp (w * (j : ℂ))) := by
    intro idx hidx
    have hidx57 : idx < 57 := by omega
    have hidx_len : idx < commonJBlocks.length := by have := commonJBlocks_len_eq; omega
    have hbd_all := List.all_eq_true.mp commonJBlocks_bounds
    have hbd := of_decide_eq_true (hbd_all (commonJBlocks[idx]'hidx_len) (List.getElem_mem hidx_len))
    set blk := commonJBlocks.getD idx (0, 0, 0, 1)
    have hblk_eq : blk = commonJBlocks[idx]'hidx_len := List.getD_eq_getElem _ _ hidx_len
    rw [← hblk_eq] at hbd
    have hjc_le : blk.2.2.1 ≤ 20444 := by
      have hall35 : (commonJBlocks.take 35).all (fun t => decide (t.2.2.1 ≤ 20444 ∧ t.2.2.2 ≤ 350)) = true := by decide
      have hmem : blk ∈ commonJBlocks.take 35 := by
        rw [hblk_eq]; have hlt35 : idx < (commonJBlocks.take 35).length := by simp; omega
        simpa only [List.getElem_take] using List.getElem_mem hlt35
      exact (of_decide_eq_true (List.all_eq_true.mp hall35 blk hmem)).1
    have hW_le : blk.2.2.2 ≤ 350 := by
      have hall35 : (commonJBlocks.take 35).all (fun t => decide (t.2.2.1 ≤ 20444 ∧ t.2.2.2 ≤ 350)) = true := by decide
      have hmem : blk ∈ commonJBlocks.take 35 := by
        rw [hblk_eq]; have hlt35 : idx < (commonJBlocks.take 35).length := by simp; omega
        simpa only [List.getElem_take] using List.getElem_mem hlt35
      exact (of_decide_eq_true (List.all_eq_true.mp hall35 blk hmem)).2
    have hdist : ∀ j ∈ Finset.Ico blk.1 blk.2.1, |(j : ℝ) - (blk.2.2.1 : ℝ)| ≤ (blk.2.2.2 : ℝ) := by
      intro j hj; rw [Finset.mem_Ico] at hj; rw [abs_le]; constructor
      · have : (blk.2.2.1 : ℝ) ≤ (j : ℝ) + (blk.2.2.2 : ℝ) := by exact_mod_cast (by omega : blk.2.2.1 ≤ j + blk.2.2.2)
        linarith
      · have : (j : ℝ) ≤ (blk.2.2.1 : ℝ) + (blk.2.2.2 : ℝ) := by exact_mod_cast (by omega : j ≤ blk.2.2.1 + blk.2.2.2)
        linarith
    have hmoms_full := mem_commonBlockMoms (idx := idx) (Nt := 18) hidx57 hf
    have heq_moms := common35P0Moms_eq idx hidx
    have hlen_nt : ((common35P0Moms.getD idx []).take nt).length = nt := by
      rw [heq_moms, List.length_take, hmoms_full.1]; omega
    have hmoms_nt : ∀ n (hn : n < nt), (((common35P0Moms.getD idx []).take nt)[n]'(by omega)).mem
        (∑ j ∈ Finset.Ico blk.1 blk.2.1, f j * (((j : ℝ) - (blk.2.2.1 : ℝ)) / (blk.2.2.2 : ℝ)) ^ n) := by
      intro n hn
      have h1 := hmoms_full.2 n (by omega)
      simpa only [heq_moms, List.getElem_take] using h1
    have hexp_small : |(-((jSigmaNum : ℝ) / (jSigmaDen : ℝ)) * (blk.2.2.1 : ℝ)) / ((2 ^ 13 : ℕ) : ℝ)| ≤ 1 / 1000 := by
      have hjcr : (blk.2.2.1 : ℝ) ≤ 20444 := by exact_mod_cast hjc_le
      have hval : (-((jSigmaNum : ℝ) / (jSigmaDen : ℝ)) * (blk.2.2.1 : ℝ)) / ((2 ^ 13 : ℕ) : ℝ) =
          -(7 / 20000 / 8192 : ℝ) * (blk.2.2.1 : ℝ) := by
        dsimp [jSigmaNum, jSigmaDen]; push_cast; ring
      rw [hval, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 20000 / 8192),
        abs_of_nonneg (Nat.cast_nonneg _)]
      linarith
    have hexp := CBox.mem_expNegRoot (M := jM) (m := m) (jc := blk.2.2.1) (k_exp := 13) (k_trig := 8) (by decide) (by decide) hexp_small
    have hexp_eq : Complex.exp ((-((jSigmaNum : ℝ) / (jSigmaDen : ℝ)) : ℂ) * (blk.2.2.1 : ℂ)) * (rootOfUnity jM ^ m) ^ blk.2.2.1 =
        Complex.exp (w * (blk.2.2.1 : ℂ)) := by
      have h1 := exp_neg_root_pow_eq jM m blk.2.2.1 (7 / 20000 : ℝ)
      rw [mul_pow, ← Complex.exp_nat_mul] at h1
      have hsig : (-((jSigmaNum : ℝ) / (jSigmaDen : ℝ)) : ℂ) = -((7 / 20000 : ℝ) : ℂ) := by
        dsimp [jSigmaNum, jSigmaDen]; push_cast; ring
      rw [hsig, mul_comm (-((7 / 20000 : ℝ) : ℂ)) (blk.2.2.1 : ℂ)]
      exact h1
    rw [hexp_eq] at hexp
    have hu := mem_expArgNegBox (M := jM) (m := m) (W := blk.2.2.2) (by decide) (sigmaNum := jSigmaNum) (sigmaDen := jSigmaDen) (by decide)
    have hu_eq : (-(((jSigmaNum : ℝ) / (jSigmaDen : ℝ) : ℝ) : ℂ) +
        (2 * Real.pi * (m : ℝ) / (jM : ℝ) : ℝ) * Complex.I) * (blk.2.2.2 : ℂ) = w * (blk.2.2.2 : ℂ) := by
      dsimp [w, jSigmaNum, jSigmaDen]; push_cast; rfl
    rw [hu_eq] at hu
    have hnt_pos : 0 < nt := by dsimp [nt]; split_ifs <;> omega
    have hm0 := hmoms_nt 0 hnt_pos
    have hm0_eq : ∑ j ∈ Finset.Ico blk.1 blk.2.1, |f j| =
        ∑ j ∈ Finset.Ico blk.1 blk.2.1, f j * (((j : ℝ) - (blk.2.2.1 : ℝ)) / (blk.2.2.2 : ℝ)) ^ 0 := by
      refine Finset.sum_congr rfl (fun j _ => by rw [pow_zero, mul_one, abs_of_nonneg (hf_nn j)])
    have hm0_getD : ((common35P0Moms.getD idx []).take nt).getD 0 (IBox.ofInt 0) =
        ((common35P0Moms.getD idx []).take nt)[0]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    have hSm : ∑ j ∈ Finset.Ico blk.1 blk.2.1, |f j| ≤
        ((((common35P0Moms.getD idx []).take nt).getD 0 (IBox.ofInt 0)).hi : ℝ) / (iScale : ℝ) := by
      rw [hm0_eq, hm0_getD]; exact hm0.2
    have herr := le_midBlockErrInt (nt := nt) hjc_le hW_le hm2 (Finset.sum_nonneg (fun j _ => abs_nonneg (f j))) hSm
    exact mem_evalExpBlock hbd.2.2.1 hdist f w hexp hu hlen_nt hmoms_nt herr
  -- Combine all 35 blocks via foldl induction
  have hfold : ∀ k (hk : k ≤ 35),
      ((List.range k).foldl (fun acc idx =>
        let blk := commonJBlocks.getD idx (0, 0, 0, 1)
        let moms := (common35P0Moms.getD idx []).take nt
        let m0Hi := (moms.getD 0 (IBox.ofInt 0)).hi
        let expJc := CBox.expNegRoot jM m blk.2.2.1 13 8 jSigmaNum jSigmaDen
        let uBox := expArgNegBox jM m blk.2.2.2 jSigmaNum jSigmaDen
        let eInt := midBlockErrInt blk.2.2.1 blk.2.2.2 m0Hi m nt
        acc.add (evalExpBlock expJc uBox moms eInt)) (CBox.ofIBox (IBox.ofInt 0))).mem
      (((commonJBlocks.take k).map (fun blk =>
        ∑ j ∈ Finset.Ico blk.1 blk.2.1, (f j : ℂ) * Complex.exp (w * (j : ℂ)))).sum) := by
    intro k hk
    induction k with
    | zero => simpa using CBox.mem_ofIBox (IBox.mem_ofInt 0)
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have htk : commonJBlocks.take (k + 1) = commonJBlocks.take k ++ [commonJBlocks.getD k (0, 0, 0, 1)] := by
          have hk_len : k < commonJBlocks.length := by have := commonJBlocks_len_eq; omega
          rw [List.take_succ_eq_append_getElem hk_len, List.getD_eq_getElem _ _ hk_len]
        rw [htk, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        exact CBox.mem_add (ih (by omega)) (hstep k (by omega))
  exact hfold 35 (le_refl 35)

/-- Certified upper bound on `‖shellGenPolyN N_tr f 0 (z_m)‖` for `112 ≤ m < 440` and any cap `C ≥ 35265`. -/
theorem norm_shellGenPolyN_mid_le {C N_tr m : ℕ} (hC : 35265 ≤ C) (hN1 : 20444 ≤ N_tr) (hN2 : N_tr ≤ 98264)
    (hm1 : 112 ≤ m) (hm2 : m < 440)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j) (hf_le : ∀ j, f j ≤ normWeight C j)
    (hf_lt : ∀ j < 35265, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2) :
    ‖shellGenPolyN N_tr f 0 (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m)‖ ≤
      ((p0MidHiInts.getD (m - 112) 0 + 19000000000000 : ℤ) : ℝ) / (iScale : ℝ) := by
  set z : ℂ := Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m
  have hsplit : shellGenPolyN N_tr f 0 z =
      (∑ j ∈ Finset.Ico 0 20444, (f j : ℂ) * z ^ j) +
      (∑ j ∈ Finset.Ico 20444 N_tr, (f j : ℂ) * z ^ j) := by
    unfold shellGenPolyN genPoly
    simp only [pow_zero, mul_one]
    rw [Finset.range_eq_Ico]
    exact (Finset.sum_Ico_consecutive (fun j => (f j : ℂ) * z ^ j) (Nat.zero_le 20444) hN1).symm
  rw [hsplit]
  have hhead : ‖∑ j ∈ Finset.Ico 0 20444, (f j : ℂ) * z ^ j‖ ≤
      ((p0MidHiInts.getD (m - 112) 0 : ℤ) : ℝ) / (iScale : ℝ) := by
    have hmem := mem_evalCommon35P0Box hm1 hm2 hf_nn hf_lt
    have hchk := checkP0MidAt_all hm1 hm2
    simp only [checkP0MidAt, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact CBox.norm_le_of_sq hmem hchk.1 hchk.2
  have htail : ‖∑ j ∈ Finset.Ico 20444 N_tr, (f j : ℂ) * z ^ j‖ ≤ (19 : ℝ) / 1000000 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => ?_)).trans (commonTail20444_le (C := C) hN1 hN2))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf_nn j), norm_pow, pow_zero, mul_one]
    have hzn : ‖z‖ = Real.exp (-(7 / 20000 : ℝ)) := by
      dsimp [z]; rw [norm_mul, norm_pow, rootOfUnity_norm, one_pow, mul_one]
      have harg : -((7 / 20000 : ℝ) : ℂ) = ((-(7 / 20000 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [harg, Complex.norm_exp_ofReal]
    rw [hzn, ← Real.exp_nat_mul]
    have harg2 : (j : ℝ) * -(7 / 20000 : ℝ) = -(7 / 20000 : ℝ) * (j : ℝ) := by ring
    rw [harg2]
    exact mul_le_mul_of_nonneg_right (hf_le j) (Real.exp_nonneg _)
  have h19 : (19 : ℝ) / 1000000 = ((19000000000000 : ℤ) : ℝ) / (iScale : ℝ) := by unfold iScale; norm_num
  refine (norm_add_le _ _).trans ?_
  rw [Int.cast_add, add_div, ← h19]
  exact add_le_add hhead htail

/-- Certified power-sum bound `∑_{m=112}^{439} ‖P_0(z_m)‖^(33 + k) ≤ jMidPowSumInts[k] / (16^(33+k) * iScale)`. -/
theorem sum_p0Mid_pow_le {C N_tr : ℕ} (hC : 35265 ≤ C) (hN1 : 20444 ≤ N_tr) (hN2 : N_tr ≤ 98264)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j) (hf_le : ∀ j, f j ≤ normWeight C j)
    (hf_lt : ∀ j < 35265, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)
    (k : Fin 7) :
    ∑ m ∈ Finset.Ico 112 440,
        ‖shellGenPolyN N_tr f 0 (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m)‖ ^ (33 + k.val) ≤
      ((jMidPowSumInts.getD k.val 0 : ℤ) : ℝ) / ((16 : ℝ) ^ (33 + k.val) * (iScale : ℝ)) := by
  set d : ℕ := 33 + k.val
  have hterm : ∀ m ∈ Finset.Ico 112 440,
      (16 : ℝ) ^ d * ‖shellGenPolyN N_tr f 0 (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m)‖ ^ d ≤
      (((16 * (p0MidHiInts.getD (m - 112) 0 + 19000000000000) : ℤ) : ℝ) / (iScale : ℝ)) ^ d := by
    intro m hm; rw [Finset.mem_Ico] at hm
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have h1 := norm_shellGenPolyN_mid_le hC hN1 hN2 hm.1 hm.2 hf_nn hf_le hf_lt
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 16)
    convert h2 using 1; push_cast; ring
  have hfold_mem : (computeMidPowSumBox d).mem
      (∑ m ∈ Finset.Ico 112 440, (((16 * (p0MidHiInts.getD (m - 112) 0 + 19000000000000) : ℤ) : ℝ) / (iScale : ℝ)) ^ d) := by
    have hlen : p0MidHiInts.length = 328 := by decide +kernel
    have haux : ∀ (L : List ℤ) (acc : IBox) (accVal : ℝ), acc.mem accVal →
        (L.foldl (fun a r => let rt := r + 19000000000000; let b : IBox := ⟨16 * rt, 16 * rt⟩; a.add (b.pow d)) acc).mem
        (accVal + (L.map (fun r => (((16 * (r + 19000000000000) : ℤ) : ℝ) / (iScale : ℝ)) ^ d)).sum) := by
      intro L; induction L with
      | nil => intro acc accVal ha; simpa using ha
      | cons r rs ih =>
          intro acc accVal ha
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          have hb : (⟨16 * (r + 19000000000000), 16 * (r + 19000000000000)⟩ : IBox).mem
              (((16 * (r + 19000000000000) : ℤ) : ℝ) / (iScale : ℝ)) := ⟨le_refl _, le_refl _⟩
          have hnext := IBox.mem_add ha (IBox.mem_pow hb d)
          have hres := ih _ _ hnext
          simpa only [add_assoc] using hres
    have h1 := haux p0MidHiInts (IBox.ofInt 0) 0 (by simpa using IBox.mem_ofInt 0)
    rw [zero_add] at h1
    have hlist_range : ∀ (L : List ℤ) (g : ℤ → ℝ),
        (L.map g).sum = ∑ i ∈ Finset.range L.length, g (L.getD i 0) := by
      intro L g
      induction L with
      | nil => simp
      | cons x xs ih =>
          rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
          simp only [List.getD_cons_zero, List.getD_cons_succ, add_comm]
    have hsum_eq : (p0MidHiInts.map (fun r => (((16 * (r + 19000000000000) : ℤ) : ℝ) / (iScale : ℝ)) ^ d)).sum =
        ∑ m ∈ Finset.Ico 112 440, (((16 * (p0MidHiInts.getD (m - 112) 0 + 19000000000000) : ℤ) : ℝ) / (iScale : ℝ)) ^ d := by
      rw [hlist_range, hlen]
      refine Finset.sum_bij (fun i _ => 112 + i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
      · intro i₁ _ i₂ _ h; omega
      · intro m hm; rw [Finset.mem_Ico] at hm; exact ⟨m - 112, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _; simp only [Nat.add_sub_cancel_left]
    rw [← hsum_eq]; exact h1
  have hhi : (computeMidPowSumBox d).hi ≤ jMidPowSumInts.getD k.val 0 := by
    fin_cases k
    · exact jMidPowSum_ok_33
    · exact jMidPowSum_ok_34
    · exact jMidPowSum_ok_35
    · exact jMidPowSum_ok_36
    · exact jMidPowSum_ok_37
    · exact jMidPowSum_ok_38
    · exact jMidPowSum_ok_39
  have hmul_le : (16 : ℝ) ^ d * ∑ m ∈ Finset.Ico 112 440,
      ‖shellGenPolyN N_tr f 0 (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m)‖ ^ d ≤
      ((jMidPowSumInts.getD k.val 0 : ℤ) : ℝ) / (iScale : ℝ) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hterm).trans (hfold_mem.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hhi) iScale_pos.le))
  rw [mul_comm ((16 : ℝ) ^ d), div_mul_eq_div_div, le_div_iff₀ (by positivity : (0 : ℝ) < (16 : ℝ) ^ d), mul_comm]
  exact hmul_le

/-- Master high-frequency Abel-33 bound for any cap `C > 0` (`f` antitone, `f 0 ≤ jW0Hi`). -/
theorem jHiSum_le_of_C_tail {N_tr : ℕ} (hN : 0 < N_tr)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j) (hf_anti : ∀ j₁ j₂, j₁ ≤ j₂ → f j₂ ≤ f j₁)
    (hw0 : f 0 ≤ (jW0Hi : ℝ)) (W : Fin 11 → Fin 11 → ℕ → ℝ)
    {R_bd : Fin 11 → Fin 11 → ℝ} {P_bd : ℕ → ℝ}
    (hR : ∀ s₁ s₂, ∑ r ∈ Finset.range N_tr, |W s₁ s₂ r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤ R_bd s₁ s₂)
    (hP_nn : ∀ e, 0 ≤ P_bd e)
    (hP : ∀ e, ∑ j ∈ Finset.range N_tr, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-(7 / 20000 : ℝ) * (j : ℝ)) ≤ P_bd e) :
    (1 / ((2 * jH : ℕ) : ℝ)) *
      (2 * (∑ m ∈ Finset.Ico jMHi jH, ‖jFreqTerm (2 * jH) (7 / 20000) N_tr f W m‖) +
        ‖jFreqTerm (2 * jH) (7 / 20000) N_tr f W jH‖) ≤
    (1 / ((2 * jH : ℕ) : ℝ)) *
      (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, R_bd s₁ s₂ *
        ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          |p.1| * (p.2.map P_bd).prod * (P_bd 0) ^ (6 - p.2.length))).sum) * (jAbel33Hi : ℝ) := by
  set C_t : ℝ := ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, R_bd s₁ s₂ *
    ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
      |p.1| * (p.2.map P_bd).prod * (P_bd 0) ^ (6 - p.2.length))).sum
  have hCt_nn : 0 ≤ C_t := by
    refine Finset.sum_nonneg (fun s₁ _ => Finset.sum_nonneg (fun s₂ _ => mul_nonneg ?_ ?_))
    · exact (Finset.sum_nonneg (fun r _ => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))).trans (hR s₁ s₂)
    · refine List.sum_nonneg (fun x hx => by
        rw [List.mem_map] at hx; rcases hx with ⟨p, _, rfl⟩
        exact mul_nonneg (mul_nonneg (abs_nonneg _) (List.prod_nonneg (fun y hy => by
          rw [List.mem_map] at hy; rcases hy with ⟨e, _, rfl⟩; exact hP_nn e))) (pow_nonneg (hP_nn 0) _))
  have hterm : ∀ m, ‖jFreqTerm (2 * jH) (7 / 20000) N_tr f W m‖ ≤
      C_t * ‖shellGenPolyN N_tr f 0 (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity (2 * jH) ^ m)‖ ^ 33 :=
    fun m => norm_jFreqTerm_le_of_P0_33 hf_nn W hR hP_nn hP
  have hsum : 2 * (∑ m ∈ Finset.Ico jMHi jH, ‖jFreqTerm (2 * jH) (7 / 20000) N_tr f W m‖) +
      ‖jFreqTerm (2 * jH) (7 / 20000) N_tr f W jH‖ ≤
      C_t * (2 * (∑ m ∈ Finset.Ico jMHi jH,
        ‖shellGenPolyN N_tr f 0 (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity (2 * jH) ^ m)‖ ^ 33) +
        ‖shellGenPolyN N_tr f 0 (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity (2 * jH) ^ jH)‖ ^ 33) := by
    have h1 := Finset.sum_le_sum (s := Finset.Ico jMHi jH) (fun m _ => hterm m)
    rw [← Finset.mul_sum] at h1
    have h2 := hterm jH
    linarith only [h1, h2]
  have habel := abel_high_freq_tail_bound_33 (H := jH) (N_tr := N_tr) (m_hi := jMHi) (m_cut := jMCut)
    hN (by decide) (by decide) (by decide) jMCut_pi_le (Or.inl jMCut_pi_ge)
    (by norm_num : (0 : ℝ) ≤ 7 / 20000) hf_nn hf_anti hw0 jAConst_ge
  have htot := hsum.trans (mul_le_mul_of_nonneg_left (habel.trans jAbel33_closed_le) hCt_nn)
  have hdiv := mul_le_mul_of_nonneg_left htot (by unfold jH; positivity : (0 : ℝ) ≤ 1 / ((2 * jH : ℕ) : ℝ))
  linarith only [hdiv]

/-- Certified `IBox` upper bound on `∑_{j ∈ [a, b)} f j * exp(-σ * j)` on common block `idx < 35`. -/
def evalCommonBlkRealBox (idx : ℕ) (sNum sDen : ℤ) : IBox :=
  let blk := commonJBlocks.getD idx (0, 0, 0, 1)
  let jc := blk.2.2.1; let W := blk.2.2.2
  let moms := (common35P0Moms.getD idx []).take 8
  let m0Hi := (moms.getD 0 (IBox.ofInt 0)).hi
  let expJcR := (IBox.ofRat (-sNum * (jc : ℤ)) sDen).expHalve 13
  let uR := IBox.ofRat (-sNum * (W : ℤ)) sDen
  let uNormBox : IBox := ⟨0, uR.absUpper⟩
  let expU := uNormBox.expHalve 13
  let eInt := ((expJcR.mulFast ⟨0, m0Hi⟩).mulFast (((uNormBox.pow 8).mulFast (IBox.ofRat 1 40320)).mulFast expU)).hi
  (evalExpBlock (CBox.ofIBox expJcR) (CBox.ofIBox uR) moms eInt).re

/-- Certified `IBox` upper bound on the finite geometric factor on `[u, v)` at decay `sNum / sDen`. -/
def finiteGeomTailBox (u v : ℕ) (sNum sDen : ℤ) : IBox :=
  let sc := IBox.ofRat (2742997 * 10000000000000000) (258046918656 * 212181325411832)
  let tu := IBox.ofRat ((2 * (u : ℤ) + 1) * 2742997) (2 * 258046918656)
  let p1 := (IBox.ofRat 21 200).mulFast ((IBox.ofInt 1).add (tu.mulFast (IBox.ofRat 1 100))).invPos
  let p2 := (IBox.ofRat 179 200).mulFast ((IBox.ofInt 1).add (tu.mulFast (IBox.ofRat 907 5))).invPos
  let pu := p1.add p2
  let wu := sc.mulFast (pu.mulFast pu)
  let stepE := (IBox.ofRat (-sNum) sDen).expHalve 0
  let invOneMStep := ((IBox.ofInt 1).sub stepE).invPos
  let teU := (IBox.ofRat (-sNum * (u : ℤ)) sDen).expHalve 16
  let teLen := (IBox.ofRat (-sNum * ((v - u : ℕ) : ℤ)) sDen).expHalve 16
  wu.mulFast ((teU.mulFast ((IBox.ofInt 1).sub teLen)).mulFast invOneMStep)

def tailIntervalsSig : List (ℕ × ℕ) := [(20444, 26000), (26000, 35265), (35265, 45000), (45000, 55000), (55000, 65000), (65000, 98264)]
def tailIntervalsSigp : List (ℕ × ℕ) := [(20444, 23000), (23000, 26000), (26000, 29000), (29000, 32000), (32000, 35265), (35265, 39000), (39000, 43000), (43000, 48000), (48000, 54000), (54000, 61000), (61000, 69000), (69000, 78000), (78000, 88000), (88000, 98264)]

def computePeUpperInt (sNum sDen : ℤ) (tails : List (ℕ × ℕ)) (e : ℕ) : ℤ :=
  let acc1 := (List.range 35).foldl (fun acc idx =>
    let b := (commonJBlocks.getD idx (0, 0, 0, 1)).2.1
    let tb := IBox.ofRat ((2 * ((b - 1 : ℕ) : ℤ) + 1) * 2742997) (2 * 258046918656)
    let bh := (evalCommonBlkRealBox idx sNum sDen).hi
    acc.add ((tb.pow e).mulFast ⟨0, bh⟩)) (IBox.ofInt 0)
  let acc2 := tails.foldl (fun acc uv =>
    let tv := IBox.ofRat ((2 * ((uv.2 - 1 : ℕ) : ℤ) + 1) * 2742997) (2 * 258046918656)
    let vh := (finiteGeomTailBox uv.1 uv.2 sNum sDen).hi
    acc.add ((tv.pow e).mulFast ⟨0, vh⟩)) acc1
  acc2.hi

private lemma checkPeSig_ok : (List.range 13).all (fun e => decide (computePeUpperInt 7 20000 tailIntervalsSig e ≤ jPeM0HiInts.getD e 0)) = true := by decide +kernel
private lemma checkPeSigp_ok : (List.range 13).all (fun e => decide (computePeUpperInt 1 12500 tailIntervalsSigp e ≤ jPeSigpHiInts.getD e 0)) = true := by decide +kernel
private lemma jPeM0Hi_nonneg : jPeM0HiInts.all (fun x => decide (0 ≤ x)) = true := by decide
private lemma jPeSigpHi_nonneg : jPeSigpHiInts.all (fun x => decide (0 ≤ x)) = true := by decide

/-- Soundness of `evalCommonBlkRealBox` for `sNum / sDen ∈ {7/20000, 1/12500}` and `idx < 35`. -/
lemma mem_evalCommonBlkRealBox {idx : ℕ} (hidx : idx < 35) {sNum sDen : ℤ} (hden : 0 < sDen)
    (hs_pos : 0 < sNum) (hs_le : (sNum : ℝ) / (sDen : ℝ) ≤ 4 / 10000)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j)
    (hf : ∀ j < 35265, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2) :
    let blk := commonJBlocks.getD idx (0, 0, 0, 1)
    (evalCommonBlkRealBox idx sNum sDen).mem
      (∑ j ∈ Finset.Ico blk.1 blk.2.1, f j * Real.exp (-((sNum : ℝ) / (sDen : ℝ)) * (j : ℝ))) := by
  set blk := commonJBlocks.getD idx (0, 0, 0, 1)
  set σ : ℝ := (sNum : ℝ) / (sDen : ℝ)
  have hσ_pos : 0 < σ := div_pos (Int.cast_pos.mpr hs_pos) (Int.cast_pos.mpr hden)
  have hidx_len : idx < commonJBlocks.length := by have := commonJBlocks_len_eq; omega
  have hblk_eq : blk = commonJBlocks[idx]'hidx_len := List.getD_eq_getElem _ _ hidx_len
  have hbd_all := List.all_eq_true.mp commonJBlocks_bounds
  have hbd := of_decide_eq_true (hbd_all (commonJBlocks[idx]'hidx_len) (List.getElem_mem hidx_len))
  rw [← hblk_eq] at hbd
  have hall35 : (commonJBlocks.take 35).all (fun t => decide (t.2.2.1 ≤ 20444 ∧ t.2.2.2 ≤ 350)) = true := by decide
  have hmem35 : blk ∈ commonJBlocks.take 35 := by
    rw [hblk_eq]; have hlt35 : idx < (commonJBlocks.take 35).length := by simp; omega
    simpa only [List.getElem_take] using List.getElem_mem hlt35
  have hjcW := of_decide_eq_true (List.all_eq_true.mp hall35 blk hmem35)
  have hdist : ∀ j ∈ Finset.Ico blk.1 blk.2.1, |(j : ℝ) - (blk.2.2.1 : ℝ)| ≤ (blk.2.2.2 : ℝ) := by
    intro j hj; rw [Finset.mem_Ico] at hj; rw [abs_le]; constructor
    · have h1 : (blk.2.2.1 : ℝ) ≤ (j : ℝ) + (blk.2.2.2 : ℝ) := by exact_mod_cast (by omega : blk.2.2.1 ≤ j + blk.2.2.2)
      linarith only [h1]
    · have h1 : (j : ℝ) ≤ (blk.2.2.1 : ℝ) + (blk.2.2.2 : ℝ) := by exact_mod_cast (by omega : j ≤ blk.2.2.1 + blk.2.2.2)
      linarith only [h1]
  have hmoms_full := mem_commonBlockMoms (idx := idx) (Nt := 18) (by omega) hf
  have heq_moms := common35P0Moms_eq idx hidx
  have hlen8 : ((common35P0Moms.getD idx []).take 8).length = 8 := by
    rw [heq_moms, List.length_take, hmoms_full.1]; omega
  have hmoms8 : ∀ n (hn : n < 8), (((common35P0Moms.getD idx []).take 8)[n]'(by omega)).mem
      (∑ j ∈ Finset.Ico blk.1 blk.2.1, f j * (((j : ℝ) - (blk.2.2.1 : ℝ)) / (blk.2.2.2 : ℝ)) ^ n) := by
    intro n hn; simpa only [heq_moms, List.getElem_take] using hmoms_full.2 n (by omega)
  have hjc_arg : (IBox.ofRat (-sNum * (blk.2.2.1 : ℤ)) sDen).mem (-σ * (blk.2.2.1 : ℝ)) := by
    have h1 := IBox.mem_ofRat (-sNum * (blk.2.2.1 : ℤ)) hden
    have heq : ((-sNum * (blk.2.2.1 : ℤ) : ℤ) : ℝ) / (sDen : ℝ) = -σ * (blk.2.2.1 : ℝ) := by dsimp [σ]; push_cast; ring
    rwa [heq] at h1
  have hjc_small : |(-σ * (blk.2.2.1 : ℝ)) / ((2 ^ 13 : ℕ) : ℝ)| ≤ 1 / 1000 := by
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hσ_pos, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos (by norm_num : (0 : ℝ) < ((2 ^ 13 : ℕ) : ℝ))]
    have hjcr : (blk.2.2.1 : ℝ) ≤ 20444 := by exact_mod_cast hjcW.1
    have hmul : σ * (blk.2.2.1 : ℝ) ≤ (4 / 10000 : ℝ) * 20444 := mul_le_mul hs_le hjcr (Nat.cast_nonneg _) (by norm_num)
    norm_num at hmul ⊢; linarith only [hmul]
  have hexpR := IBox.mem_expHalve 13 hjc_arg hjc_small
  have hexpC : (CBox.ofIBox ((IBox.ofRat (-sNum * (blk.2.2.1 : ℤ)) sDen).expHalve 13)).mem
      (Complex.exp ((-(σ : ℂ)) * (blk.2.2.1 : ℂ))) := by
    have h1 := CBox.mem_ofIBox hexpR
    have heq : ((Real.exp (-σ * (blk.2.2.1 : ℝ)) : ℝ) : ℂ) = Complex.exp ((-(σ : ℂ)) * (blk.2.2.1 : ℂ)) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rwa [heq] at h1
  have huR_mem : (IBox.ofRat (-sNum * (blk.2.2.2 : ℤ)) sDen).mem (-σ * (blk.2.2.2 : ℝ)) := by
    have h1 := IBox.mem_ofRat (-sNum * (blk.2.2.2 : ℤ)) hden
    have heq : ((-sNum * (blk.2.2.2 : ℤ) : ℤ) : ℝ) / (sDen : ℝ) = -σ * (blk.2.2.2 : ℝ) := by dsimp [σ]; push_cast; ring
    rwa [heq] at h1
  have huC : (CBox.ofIBox (IBox.ofRat (-sNum * (blk.2.2.2 : ℤ)) sDen)).mem ((-(σ : ℂ)) * (blk.2.2.2 : ℂ)) := by
    have h1 := CBox.mem_ofIBox huR_mem
    have heq : ((-σ * (blk.2.2.2 : ℝ) : ℝ) : ℂ) = (-(σ : ℂ)) * (blk.2.2.2 : ℂ) := by push_cast; ring
    rwa [heq] at h1
  have huNorm_mem : (⟨0, (IBox.ofRat (-sNum * (blk.2.2.2 : ℤ)) sDen).absUpper⟩ : IBox).mem (‖-(σ : ℂ)‖ * (blk.2.2.2 : ℝ)) := by
    have hwn : ‖-(σ : ℂ)‖ * (blk.2.2.2 : ℝ) = |-σ * (blk.2.2.2 : ℝ)| := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le, abs_mul, abs_neg, abs_of_pos hσ_pos, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hwn]
    exact ⟨by simp only [Int.cast_zero, zero_div]; exact abs_nonneg _, IBox.abs_le_absUpper huR_mem⟩
  have hu_small : |(‖-(σ : ℂ)‖ * (blk.2.2.2 : ℝ)) / ((2 ^ 13 : ℕ) : ℝ)| ≤ 1 / 1000 := by
    rw [abs_of_nonneg (by positivity), norm_neg, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le]
    have hWr : (blk.2.2.2 : ℝ) ≤ 350 := by exact_mod_cast hjcW.2
    have hmul : σ * (blk.2.2.2 : ℝ) ≤ (4 / 10000 : ℝ) * 350 := mul_le_mul hs_le hWr (Nat.cast_nonneg _) (by norm_num)
    norm_num at hmul ⊢; linarith only [hmul]
  have hexpU := IBox.mem_expHalve 13 huNorm_mem hu_small
  have hm0 := hmoms8 0 (by decide)
  have hm0_getD : ((common35P0Moms.getD idx []).take 8).getD 0 (IBox.ofInt 0) = ((common35P0Moms.getD idx []).take 8)[0]'(by omega) :=
    List.getD_eq_getElem _ _ (by omega)
  have hSm : (⟨0, (((common35P0Moms.getD idx []).take 8).getD 0 (IBox.ofInt 0)).hi⟩ : IBox).mem (∑ j ∈ Finset.Ico blk.1 blk.2.1, |f j|) := by
    refine ⟨by simp [Finset.sum_nonneg (fun j _ => abs_nonneg (f j))], ?_⟩
    rw [hm0_getD]
    have heq : ∑ j ∈ Finset.Ico blk.1 blk.2.1, |f j| = ∑ j ∈ Finset.Ico blk.1 blk.2.1, f j * (((j : ℝ) - (blk.2.2.1 : ℝ)) / (blk.2.2.2 : ℝ)) ^ 0 :=
      Finset.sum_congr rfl (fun j _ => by rw [pow_zero, mul_one, abs_of_nonneg (hf_nn j)])
    rw [heq]; exact hm0.2
  have hfact : (IBox.ofRat 1 40320).mem (1 / (Nat.factorial 8 : ℝ)) := by
    simpa [Nat.factorial] using IBox.mem_ofRat 1 (by decide : (0 : ℤ) < 40320)
  have herr_mem := IBox.mem_mulFast (IBox.mem_mulFast hexpR hSm) (IBox.mem_mulFast (IBox.mem_mulFast (IBox.mem_pow huNorm_mem 8) hfact) hexpU)
  have herr : Real.exp ((-(σ : ℂ)).re * (blk.2.2.1 : ℝ)) * (∑ j ∈ Finset.Ico blk.1 blk.2.1, |f j|) *
      ((‖-(σ : ℂ)‖ * (blk.2.2.2 : ℝ)) ^ 8 / (Nat.factorial 8 : ℝ) * Real.exp (‖-(σ : ℂ)‖ * (blk.2.2.2 : ℝ))) ≤
      (((((IBox.ofRat (-sNum * (blk.2.2.1 : ℤ)) sDen).expHalve 13).mulFast ⟨0, (((common35P0Moms.getD idx []).take 8).getD 0 (IBox.ofInt 0)).hi⟩).mulFast (((({ lo := 0, hi := (IBox.ofRat (-sNum * (blk.2.2.2 : ℤ)) sDen).absUpper } : IBox).pow 8).mulFast (IBox.ofRat 1 40320)).mulFast (({ lo := 0, hi := (IBox.ofRat (-sNum * (blk.2.2.2 : ℤ)) sDen).absUpper } : IBox).expHalve 13))).hi : ℝ) / (iScale : ℝ) := by
    have heq_re : (-(σ : ℂ)).re = -σ := by simp
    rw [heq_re]
    have hval : Real.exp (-σ * (blk.2.2.1 : ℝ)) * (∑ j ∈ Finset.Ico blk.1 blk.2.1, |f j|) *
        ((‖-(σ : ℂ)‖ * (blk.2.2.2 : ℝ)) ^ 8 / (Nat.factorial 8 : ℝ) * Real.exp (‖-(σ : ℂ)‖ * (blk.2.2.2 : ℝ))) =
        Real.exp (-σ * (blk.2.2.1 : ℝ)) * (∑ j ∈ Finset.Ico blk.1 blk.2.1, |f j|) *
        ((‖-(σ : ℂ)‖ * (blk.2.2.2 : ℝ)) ^ 8 * (1 / (Nat.factorial 8 : ℝ)) * Real.exp (‖-(σ : ℂ)‖ * (blk.2.2.2 : ℝ))) := by ring
    rw [hval]
    exact herr_mem.2
  have hblk := mem_evalExpBlock hbd.2.2.1 hdist f (-(σ : ℂ)) hexpC huC hlen8 hmoms8 herr
  have hre_eq : (∑ j ∈ Finset.Ico blk.1 blk.2.1, (f j : ℂ) * Complex.exp ((-(σ : ℂ)) * (j : ℂ))).re =
      ∑ j ∈ Finset.Ico blk.1 blk.2.1, f j * Real.exp (-σ * (j : ℝ)) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have heq : (-(σ : ℂ)) * (j : ℂ) = ((-σ * (j : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [heq, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  simpa only [evalCommonBlkRealBox, hre_eq] using hblk.1

/-- Master mid-region `[112, 440)` bound for ANY cap `C ≥ 35265` using only `R_bd`, `jPeM0Hi`, and `jMidPowSum`. -/
theorem jMidSum_le_of_R_bd {C N_tr : ℕ} (hC : 35265 ≤ C) (hN1 : 20444 ≤ N_tr) (hN2 : N_tr ≤ 98264)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j) (hf_le : ∀ j, f j ≤ normWeight C j)
    (hf_lt : ∀ j < 35265, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)
    (W : Fin 11 → Fin 11 → ℕ → ℝ) {R_bd : Fin 11 → Fin 11 → ℝ}
    (hR : ∀ s₁ s₂, ∑ r ∈ Finset.range N_tr, |W s₁ s₂ r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤ R_bd s₁ s₂)
    {P_bd : ℕ → ℝ} (hP_nn : ∀ e, 0 ≤ P_bd e)
    (hP : ∀ e < 13, ∑ j ∈ Finset.range N_tr, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-(7 / 20000 : ℝ) * (j : ℝ)) ≤ P_bd e) :
    (1 / ((2 * jH : ℕ) : ℝ)) *
      (2 * ∑ m ∈ Finset.Ico 112 jMHi, ‖jFreqTerm (2 * jH) (7 / 20000) N_tr f W m‖) ≤
    (1 / ((2 * jH : ℕ) : ℝ)) *
      (2 * ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, R_bd s₁ s₂ *
        ((pairTuples39 s₁ s₂).map (fun p =>
          (p.1 : ℝ) * (p.2.map P_bd).prod *
            (((jMidPowSumInts.getD (6 - p.2.length) 0 : ℤ) : ℝ) /
              ((16 : ℝ) ^ (39 - p.2.length) * (iScale : ℝ))))).sum) := by
  have h2H_eq : 2 * jH = jM := by decide
  have hMHi_eq : jMHi = 440 := rfl
  have hR_nn : ∀ s₁ s₂, 0 ≤ R_bd s₁ s₂ := fun s₁ s₂ =>
    (Finset.sum_nonneg (fun r _ => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))).trans (hR s₁ s₂)
  have hterm : ∀ m ∈ Finset.Ico 112 440,
      ‖jFreqTerm jM (7 / 20000) N_tr f W m‖ ≤
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, R_bd s₁ s₂ *
        ((pairTuples39 s₁ s₂).map (fun p =>
          (p.1 : ℝ) * (p.2.map P_bd).prod *
            ‖shellGenPolyN N_tr f 0 (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m)‖ ^ (39 - p.2.length))).sum := by
    intro m hm
    set z : ℂ := Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m
    set B_e : ℕ → ℝ := fun e => if e = 0 then ‖shellGenPolyN N_tr f 0 z‖ else P_bd e
    have hB : ∀ e < 13, ‖shellGenPolyN N_tr f e z‖ ≤ B_e e := by
      intro e he
      by_cases he0 : e = 0
      · subst he0; simp [B_e]
      · simp only [B_e, he0, ↓reduceIte]
        unfold shellGenPolyN
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => ?_)).trans (hP e he))
        rw [norm_mul, Complex.norm_real, norm_pow]
        have hmid_nn : 0 ≤ (trialCellMidpoint j : ℝ) := by unfold trialCellMidpoint trialMesh; positivity
        rw [Real.norm_of_nonneg (mul_nonneg (hf_nn j) (pow_nonneg hmid_nn e))]
        have hzn : ‖z‖ = Real.exp (-(7 / 20000 : ℝ)) := by
          dsimp [z]; rw [norm_mul, norm_pow, rootOfUnity_norm, one_pow, mul_one]
          have harg : -((7 / 20000 : ℝ) : ℂ) = ((-(7 / 20000 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
          rw [harg, Complex.norm_exp_ofReal]
        rw [hzn, ← Real.exp_nat_mul]
        have harg2 : (j : ℝ) * -(7 / 20000 : ℝ) = -(7 / 20000 : ℝ) * (j : ℝ) := by ring
        rw [harg2]
    have hB_nn : ∀ e, 0 ≤ B_e e := fun e => by dsimp [B_e]; split_ifs; exact norm_nonneg _; exact hP_nn e
    have hbound := norm_jFreqTerm_le_of_Pe (M := jM) (N_tr := N_tr) (m := m) (σ := 7 / 20000) f W hR hB_nn hB
    refine hbound.trans (Finset.sum_le_sum (fun s₁ _ => Finset.sum_le_sum (fun s₂ _ => ?_)))
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (hR_nn s₁ s₂)
    congr 1
    refine List.map_congr_left (fun p hp => ?_)
    simp only [B_e, ite_true]
    congr 2
    refine congrArg List.prod (List.map_congr_left (fun e he => ?_))
    have hne : e ≠ 0 := by
      have hge2 : ∀ s₁ s₂ : Fin 11, ∀ p ∈ pairTuples39 s₁ s₂, ∀ e ∈ p.2, 2 ≤ e := by decide +kernel
      have := hge2 s₁ s₂ p hp e he; omega
    simp [hne]
  rw [h2H_eq, hMHi_eq]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)) (by unfold jM; positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun s₁ _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun s₂ _ => ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hR_nn s₁ s₂)
  have hswap : ∀ (L : List (ℕ × List ℕ)),
      (∀ p ∈ L, p.2.length ≤ 6) →
      ∑ m ∈ Finset.Ico 112 440,
        (L.map (fun p => (p.1 : ℝ) * (p.2.map P_bd).prod *
          ‖shellGenPolyN N_tr f 0 (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m)‖ ^ (39 - p.2.length))).sum ≤
      (L.map (fun p => (p.1 : ℝ) * (p.2.map P_bd).prod *
        (((jMidPowSumInts.getD (6 - p.2.length) 0 : ℤ) : ℝ) /
          ((16 : ℝ) ^ (39 - p.2.length) * (iScale : ℝ))))).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
        refine add_le_add ?_ (ih (fun q hq => hL q (by simp [hq])))
        rw [← Finset.mul_sum]
        have hplen : p.2.length ≤ 6 := hL p (by simp)
        have hcoef_nn : 0 ≤ (p.1 : ℝ) * (p.2.map P_bd).prod :=
          mul_nonneg (Nat.cast_nonneg _) (List.prod_nonneg (by intro y hy; rw [List.mem_map] at hy; rcases hy with ⟨e, _, rfl⟩; exact hP_nn e))
        refine mul_le_mul_of_nonneg_left ?_ hcoef_nn
        have hk := sum_p0Mid_pow_le hC hN1 hN2 hf_nn hf_le hf_lt ⟨6 - p.2.length, by omega⟩
        have heq_exp : 33 + (6 - p.2.length) = 39 - p.2.length := by omega
        simpa only [heq_exp] using hk
  have hlen6 : ∀ s₁ s₂ : Fin 11, ∀ p ∈ pairTuples39 s₁ s₂, p.2.length ≤ 6 := by decide +kernel
  exact hswap (pairTuples39 s₁ s₂) (fun p hp => hlen6 s₁ s₂ p hp)

end TrialJCertMid

end PrimeGap186
