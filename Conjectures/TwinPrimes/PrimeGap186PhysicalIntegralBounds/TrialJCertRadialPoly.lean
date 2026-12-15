import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertMargPref30Sound
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCapRunner

open scoped BigOperators

namespace PrimeGap186

section TrialJCertRadialPoly

/-! ### High-Precision `IBox30` Unified `margPref` Radial Block Polynomial Builder -/

/-- Shell cap constant `C_sh` indexed by `shId ∈ {0, 1, 2}`. -/
def shellCapOfId (shId : ℕ) : ℕ :=
  if shId == 0 then 68225 else if shId == 1 then 49152 else 46580

/-- Compose `prefixIntegratePoly30` with the radial affine map `r ↦ (X - r - N₀) / W_b`. -/
def margPrefOnRadialBox30 (mp0 : IBox30) (N₀ N₁ X rc W_r : ℕ) (cs : List IBox30) : List IBox30 :=
  let W_b := N₁ - N₀
  let pref := prefixIntegratePoly30 mp0 W_b cs
  let c0 := IBox30.ofRat ((X : ℤ) - (rc : ℤ) - (N₀ : ℤ)) (W_b : ℤ)
  let c1 := IBox30.ofRat (-(W_r : ℤ)) (W_b : ℤ)
  p30ComposeAffine pref c0 c1

/-- Build `(pBox30, errInt30)` approximating `margPref (shellCapOfId shId) q (X - r)` on `r ∈ [a, b)`
in `IBox30` precision, where `tag = 0` means `X ≤ a` (zero), `tag = 1` means `margPrefCommonBlocks[idx]`,
`tag = 2` means `shellTailBlocks30 shId [idx]`, and `tag = 3` means constant `≥ 93160` for `C_sh = 46580`. -/
def mpRadialEval30 (shId tag idx X rc W_r q : ℕ) : List IBox30 × ℤ :=
  if tag == 0 then
    ([IBox30.ofInt 0], 0)
  else if tag == 1 then
    let blk := margPrefCommonBlocks.getD idx (0, 0)
    let N₀ := blk.1
    let N₁ := blk.2
    let W_b := N₁ - N₀
    let mp0 := (mpCommonEnds30.getD idx []).getD q (IBox30.ofInt 0)
    let res := margLtCBlockPoly30 N₀ W_b q
    (margPrefOnRadialBox30 mp0 N₀ N₁ X rc W_r res.1, res.2)
  else if tag == 2 then
    let C_sh := shellCapOfId shId
    let blk := (shellTailBlocks30 shId).getD idx (0, 0, 0, 0)
    let N₀ := blk.1
    let N₁ := blk.2.1
    let logLo := blk.2.2.1
    let logHi := blk.2.2.2
    let W_b := N₁ - N₀
    let mp0 := ((shellTailEnds30 shId).getD idx []).getD q (IBox30.ofInt 0)
    let res :=
      if N₁ ≤ C_sh then margLtCBlockPoly30 N₀ W_b q
      else margMidBlockPoly30 C_sh N₀ W_b (IBox30.mk logLo logHi) q
    (margPrefOnRadialBox30 mp0 N₀ N₁ X rc W_r res.1, res.2)
  else
    ([(mpTailEnds30_2.getD 14 []).getD q (IBox30.ofInt 0)], 125000000000000000000000000000)

/-- Boolean side-condition checker for `mpRadialEval30`. -/
def checkMpRadialEval (shId tag idx X a b : ℕ) : Bool :=
  if tag == 0 then
    decide (X ≤ a)
  else if tag == 1 then
    let blk := margPrefCommonBlocks.getD idx (0, 0)
    decide (idx < 44 ∧ a < b ∧ blk.1 < blk.2 ∧ blk.1 + b ≤ X + 1 ∧ X ≤ blk.2 + a)
  else if tag == 2 then
    let n := if shId == 0 then 13 else if shId == 1 then 15 else 14
    let blk := (shellTailBlocks30 shId).getD idx (0, 0, 0, 0)
    decide (shId < 3 ∧ idx < n ∧ a < b ∧ blk.1 < blk.2.1 ∧ blk.1 + b ≤ X + 1 ∧ X ≤ blk.2.1 + a)
  else
    decide (shId == 2 ∧ a < b ∧ 93160 + b ≤ X + 1 ∧ X ≤ 98264)

private lemma margPref_sub_93160_le {q N : ℕ} (hq : q < 13) (hN : 93160 ≤ N) (hN98 : N ≤ 98264) :
    |margPref 46580 q N - margPref 46580 q 93160| ≤
      (125000000000000000000000000000 : ℝ) / (iScale30 : ℝ) := by
  have hdiff : margPref 46580 q N - margPref 46580 q 93160 =
      ∑ j ∈ Finset.Ico 93160 N, margWeight 46580 j * (trialCellMidpoint j : ℝ) ^ q := by
    unfold margPref
    have hsplit : Finset.range N = Finset.range 93160 ∪ Finset.Ico 93160 N := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range 93160) (Finset.Ico 93160 N) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      rw [Finset.mem_range] at hj1; rw [Finset.mem_Ico] at hj2; omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [hdiff]
  have hnn : 0 ≤ ∑ j ∈ Finset.Ico 93160 N, margWeight 46580 j * (trialCellMidpoint j : ℝ) ^ q := by
    refine Finset.sum_nonneg (fun j _ => mul_nonneg (margWeight_nonneg 46580 j) (pow_nonneg ?_ q))
    unfold trialCellMidpoint; push_cast; exact mul_nonneg (by positivity) trialMesh_pos.le
  rw [abs_of_nonneg hnn]
  have hmesh : (trialMesh : ℝ) ≤ 1065 / 100000000 := by
    unfold trialMesh; push_cast; norm_num
  have hterm : ∀ j ∈ Finset.Ico 93160 N,
      margWeight 46580 j * (trialCellMidpoint j : ℝ) ^ q ≤ (22 / 1000000 : ℝ) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hmid_nn : 0 ≤ (trialCellMidpoint j : ℝ) := by
      unfold trialCellMidpoint; push_cast; exact mul_nonneg (by positivity) trialMesh_pos.le
    have hprof_le : (trialProfileValue j : ℝ) ≤ 1 := by
      have hp : (trialProfileValue j : ℝ) = trialProfile (trialCellMidpoint j : ℝ) := by
        unfold trialProfileValue trialProfile; push_cast; rfl
      rw [hp]; unfold trialProfile
      have h1 : (21 / 200 : ℝ) / (1 + (trialCellMidpoint j : ℝ) / 100) ≤ 21 / 200 :=
        div_le_self (by norm_num) (by linarith)
      have h2 : (179 / 200 : ℝ) / (1 + 907 / 5 * (trialCellMidpoint j : ℝ)) ≤ 179 / 200 :=
        div_le_self (by norm_num) (by linarith)
      linarith
    have hprof_nn : 0 ≤ (trialProfileValue j : ℝ) := by
      have hp : (trialProfileValue j : ℝ) = trialProfile (trialCellMidpoint j : ℝ) := by
        unfold trialProfileValue trialProfile; push_cast; rfl
      rw [hp]; exact trialProfile_nonneg hmid_nn
    have hmw : margWeight 46580 j ≤ (11 / 1000000 : ℝ) := by
      unfold margWeight
      have h1 : (trialMesh : ℝ) * rhoBar 46580 j ≤ (1065 / 100000000 : ℝ) * 1 :=
        mul_le_mul hmesh (rhoBar_le_one 46580 j) (rhoBar_nonneg 46580 j) (by norm_num)
      have h2 : (trialMesh : ℝ) * rhoBar 46580 j * (trialProfileValue j : ℝ) ≤
          ((1065 / 100000000 : ℝ) * 1) * 1 :=
        mul_le_mul h1 hprof_le hprof_nn (by norm_num)
      linarith
    have hmid_le : (trialCellMidpoint j : ℝ) ≤ 21 / 20 := by
      unfold trialCellMidpoint; push_cast
      have hjr : (j : ℝ) ≤ 98263 := by exact_mod_cast (by omega : j ≤ 98263)
      have h1 : ((j : ℝ) + 1 / 2) * (trialMesh : ℝ) ≤ (98263 + 1 / 2) * (1065 / 100000000 : ℝ) :=
        mul_le_mul (by linarith) hmesh trialMesh_pos.le (by norm_num)
      have h2 : (98263 + 1 / 2 : ℝ) * (1065 / 100000000 : ℝ) ≤ 21 / 20 := by norm_num
      linarith
    have hpow : (trialCellMidpoint j : ℝ) ^ q ≤ 2 := by
      have hp1 : (trialCellMidpoint j : ℝ) ^ q ≤ (21 / 20 : ℝ) ^ q :=
        pow_le_pow_left₀ hmid_nn hmid_le q
      have hp2 : (21 / 20 : ℝ) ^ q ≤ (21 / 20 : ℝ) ^ 12 :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 21 / 20) (by omega)
      have hp3 : (21 / 20 : ℝ) ^ 12 ≤ (2 : ℝ) := by norm_num
      linarith
    have hmul := mul_le_mul hmw hpow (pow_nonneg hmid_nn q) (by norm_num)
    linarith
  have hsum_le : ∑ j ∈ Finset.Ico 93160 N, margWeight 46580 j * (trialCellMidpoint j : ℝ) ^ q ≤
      ∑ _j ∈ Finset.Ico 93160 N, (22 / 1000000 : ℝ) := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum_le
  have hcard : ((N - 93160 : ℕ) : ℝ) ≤ 5104 := by exact_mod_cast (by omega : N - 93160 ≤ 5104)
  have hnum : (5104 : ℝ) * (22 / 1000000 : ℝ) ≤ (125000000000000000000000000000 : ℝ) / (iScale30 : ℝ) := by
    unfold iScale30; push_cast; norm_num
  linarith [mul_le_mul_of_nonneg_right hcard (by norm_num : (0 : ℝ) ≤ 22 / 1000000)]

lemma mem_mpRadialEval30 {shId tag idx X a b rc W_r q : ℕ}
    (hW_r : 0 < W_r) (hq : q < 13)
    (hok : checkMpRadialEval shId tag idx X a b = true) :
    let res := mpRadialEval30 shId tag idx X rc W_r q
    ∃ p : List ℝ,
      PolyMem30 res.1 p ∧ 0 ≤ res.2 ∧
      ∀ r ∈ Finset.Ico a b,
        |margPref (shellCapOfId shId) q (X - r) -
          evalPoly p (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| ≤ (res.2 : ℝ) / (iScale30 : ℝ) := by
  unfold mpRadialEval30 checkMpRadialEval at *
  by_cases ht0 : (tag == 0) = true
  · simp only [ht0, ↓reduceIte] at hok ⊢
    have hXa : X ≤ a := of_decide_eq_true hok
    refine ⟨[0], PolyMem30.cons (by simpa using IBox30.mem_ofInt 0) PolyMem30.nil, le_rfl, fun r hr => ?_⟩
    rw [Finset.mem_Ico] at hr
    have hsub : X - r = 0 := by omega
    rw [hsub]; simp [margPref, evalPoly]
  · simp only [ht0, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases ht1 : (tag == 1) = true
    · simp only [ht1, ↓reduceIte] at hok ⊢
      rcases of_decide_eq_true hok with ⟨hidx, hab, hN, hlo, hhi⟩
      set blk := margPrefCommonBlocks.getD idx (0, 0)
      have hside := mpCommon30_side_at hidx
      have hC46 : 46580 ≤ shellCapOfId shId := by unfold shellCapOfId; split_ifs <;> omega
      have hmp0 := mem_mpCommonEnds30 (C_sh := shellCapOfId shId) hC46 idx (by omega) q hq
      rw [← hside.2.1] at hmp0
      have hblk2 : blk.2 ≤ 46580 := hside.2.2.2
      have hlt := mem_margLtCBlockPoly30 (C_sh := shellCapOfId shId) (N₀ := blk.1) (W := blk.2 - blk.1) (q := q)
        (by omega) hside.1
      rcases hlt with ⟨cs, hcs, hlen, herr_nn, hap⟩
      have hWb : 0 < blk.2 - blk.1 := by omega
      have hWbr : (0 : ℝ) < ((blk.2 - blk.1 : ℕ) : ℝ) := Nat.cast_pos.mpr hWb
      have hWrr : (0 : ℝ) < (W_r : ℝ) := Nat.cast_pos.mpr hW_r
      have hpInt := mem_prefixIntegratePoly30 hWb hcs hlen hmp0
      set c0r : ℝ := ((X : ℝ) - (rc : ℝ) - (blk.1 : ℝ)) / ((blk.2 - blk.1 : ℕ) : ℝ)
      set c1r : ℝ := -(W_r : ℝ) / ((blk.2 - blk.1 : ℕ) : ℝ)
      have hc0 : (IBox30.ofRat ((X : ℤ) - (rc : ℤ) - (blk.1 : ℤ)) ((blk.2 - blk.1 : ℕ) : ℤ)).mem c0r := by
        have h1 := IBox30.mem_ofRat ((X : ℤ) - (rc : ℤ) - (blk.1 : ℤ)) (by omega : (0 : ℤ) < ((blk.2 - blk.1 : ℕ) : ℤ))
        convert h1 using 1; dsimp [c0r]; push_cast; ring
      have hc1 : (IBox30.ofRat (-(W_r : ℤ)) ((blk.2 - blk.1 : ℕ) : ℤ)).mem c1r := by
        have h1 := IBox30.mem_ofRat (-(W_r : ℤ)) (by omega : (0 : ℤ) < ((blk.2 - blk.1 : ℕ) : ℤ))
        convert h1 using 1; dsimp [c1r]; push_cast; ring
      refine ⟨polyComposeAffineReal (prefixIntegratePolyReal (margPref (shellCapOfId shId) q blk.1) (blk.2 - blk.1) cs) c0r c1r,
        hpInt.composeAffine hc0 hc1, herr_nn, fun r hr => ?_⟩
      rw [Finset.mem_Ico] at hr
      have hN0 : blk.1 ≤ X - r := by omega
      have hN1 : X - r ≤ blk.2 := by omega
      have hps := prefix_sum_poly_approx26 hWb (fun j => margWeight (shellCapOfId shId) j * (trialCellMidpoint j : ℝ) ^ q) cs
        (by rw [← hcs.1]; exact hlen) hap hN0 hN1
      rw [evalPoly_polyComposeAffineReal]
      have harg : c0r + c1r * (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) =
          (((X - r - blk.1 : ℕ) : ℝ)) / ((blk.2 - blk.1 : ℕ) : ℝ) := by
        have hXge : blk.1 + r ≤ X := by omega
        have hcast : ((X - r - blk.1 : ℕ) : ℝ) = (X : ℝ) - (r : ℝ) - (blk.1 : ℝ) := by
          have : (X - r - blk.1 : ℕ) + (blk.1 + r) = X := by omega
          have h2 : ((X - r - blk.1 : ℕ) : ℝ) + ((blk.1 + r : ℕ) : ℝ) = (X : ℝ) := by exact_mod_cast this
          push_cast at h2; linarith
        rw [hcast]; dsimp [c0r, c1r]; field_simp [hWbr.ne', hWrr.ne']; ring
      rw [harg, evalPoly_prefixIntegratePolyReal hWb]
      have hbd : ((X - r - blk.1 : ℕ) : ℝ) * (((margLtCBlockPoly30 blk.1 (blk.2 - blk.1) q).2 : ℝ) /
          (((blk.2 - blk.1 : ℕ) : ℝ) * (iScale30 : ℝ))) ≤
          ((margLtCBlockPoly30 blk.1 (blk.2 - blk.1) q).2 : ℝ) / (iScale30 : ℝ) := by
        have hle : ((X - r - blk.1 : ℕ) : ℝ) ≤ ((blk.2 - blk.1 : ℕ) : ℝ) := by exact_mod_cast (by omega : X - r - blk.1 ≤ blk.2 - blk.1)
        have hs : (0 : ℝ) < (iScale30 : ℝ) := by exact_mod_cast iScale30_pos
        have he_nn : (0 : ℝ) ≤ ((margLtCBlockPoly30 blk.1 (blk.2 - blk.1) q).2 : ℝ) := by exact_mod_cast herr_nn
        calc ((X - r - blk.1 : ℕ) : ℝ) * (((margLtCBlockPoly30 blk.1 (blk.2 - blk.1) q).2 : ℝ) /
              (((blk.2 - blk.1 : ℕ) : ℝ) * (iScale30 : ℝ)))
            ≤ ((blk.2 - blk.1 : ℕ) : ℝ) * (((margLtCBlockPoly30 blk.1 (blk.2 - blk.1) q).2 : ℝ) /
              (((blk.2 - blk.1 : ℕ) : ℝ) * (iScale30 : ℝ))) :=
              mul_le_mul_of_nonneg_right hle (by positivity)
          _ = ((margLtCBlockPoly30 blk.1 (blk.2 - blk.1) q).2 : ℝ) / (iScale30 : ℝ) := by field_simp [hWbr.ne']
      exact hps.trans hbd
    · simp only [ht1, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      by_cases ht2 : (tag == 2) = true
      · simp only [ht2, ↓reduceIte] at hok ⊢
        rcases of_decide_eq_true hok with ⟨hsh, hidx, hab, hN, hlo, hhi⟩
        set C_sh := shellCapOfId shId
        set blk := (shellTailBlocks30 shId).getD idx (0, 0, 0, 0)
        have hside := mpTail30_side_at hsh hidx
        have hmp0 := mem_shellTailEnds30 shId idx hsh (by omega) q hq
        have hCeq : C_sh = (if shId == 0 then 68225 else if shId == 1 then 49152 else 46580) := rfl
        rw [← hCeq, ← hside.1] at hmp0
        have hWb : 0 < blk.2.1 - blk.1 := by omega
        have hWbr : (0 : ℝ) < ((blk.2.1 - blk.1 : ℕ) : ℝ) := Nat.cast_pos.mpr hWb
        have hWrr : (0 : ℝ) < (W_r : ℝ) := Nat.cast_pos.mpr hW_r
        have hblkPoly : ∃ cs : List ℝ,
            PolyMem30 (if blk.2.1 ≤ C_sh then margLtCBlockPoly30 blk.1 (blk.2.1 - blk.1) q
              else margMidBlockPoly30 C_sh blk.1 (blk.2.1 - blk.1) (IBox30.mk blk.2.2.1 blk.2.2.2) q).1 cs ∧
            (if blk.2.1 ≤ C_sh then margLtCBlockPoly30 blk.1 (blk.2.1 - blk.1) q
              else margMidBlockPoly30 C_sh blk.1 (blk.2.1 - blk.1) (IBox30.mk blk.2.2.1 blk.2.2.2) q).1.length ≤ 26 ∧
            0 ≤ (if blk.2.1 ≤ C_sh then margLtCBlockPoly30 blk.1 (blk.2.1 - blk.1) q
              else margMidBlockPoly30 C_sh blk.1 (blk.2.1 - blk.1) (IBox30.mk blk.2.2.1 blk.2.2.2) q).2 ∧
            ∀ t ∈ Finset.range (blk.2.1 - blk.1),
              |margWeight C_sh (blk.1 + t) * (trialCellMidpoint (blk.1 + t) : ℝ) ^ q -
                evalPoly cs ((t : ℝ) / ((blk.2.1 - blk.1 : ℕ) : ℝ))| ≤
                ((if blk.2.1 ≤ C_sh then margLtCBlockPoly30 blk.1 (blk.2.1 - blk.1) q
                  else margMidBlockPoly30 C_sh blk.1 (blk.2.1 - blk.1) (IBox30.mk blk.2.2.1 blk.2.2.2) q).2 : ℝ) /
                  (((blk.2.1 - blk.1 : ℕ) : ℝ) * (iScale30 : ℝ)) := by
          by_cases hleC : blk.2.1 ≤ C_sh
          · simp only [hleC, ↓reduceIte]
            have hleC' : ((shellTailBlocks30 shId).getD idx (0, 0, 0, 0)).2.1 ≤ C_sh := hleC
            have hs2 := hside.2.2
            simp only [← hCeq, hleC', ↓reduceIte] at hs2
            exact mem_margLtCBlockPoly30 (by omega) hs2
          · simp only [hleC, ↓reduceIte]
            have hleC' : ¬ ((shellTailBlocks30 shId).getD idx (0, 0, 0, 0)).2.1 ≤ C_sh := hleC
            have hs2 := hside.2.2
            simp only [← hCeq, hleC', ↓reduceIte] at hs2
            exact mem_margMidBlockPoly30 hs2.2 hs2.1
        rcases hblkPoly with ⟨cs, hcs, hlen, herr_nn, hap⟩
        have hpInt := mem_prefixIntegratePoly30 hWb hcs hlen hmp0
        set c0r : ℝ := ((X : ℝ) - (rc : ℝ) - (blk.1 : ℝ)) / ((blk.2.1 - blk.1 : ℕ) : ℝ)
        set c1r : ℝ := -(W_r : ℝ) / ((blk.2.1 - blk.1 : ℕ) : ℝ)
        have hc0 : (IBox30.ofRat ((X : ℤ) - (rc : ℤ) - (blk.1 : ℤ)) ((blk.2.1 - blk.1 : ℕ) : ℤ)).mem c0r := by
          have h1 := IBox30.mem_ofRat ((X : ℤ) - (rc : ℤ) - (blk.1 : ℤ)) (by omega : (0 : ℤ) < ((blk.2.1 - blk.1 : ℕ) : ℤ))
          convert h1 using 1; dsimp [c0r]; push_cast; ring
        have hc1 : (IBox30.ofRat (-(W_r : ℤ)) ((blk.2.1 - blk.1 : ℕ) : ℤ)).mem c1r := by
          have h1 := IBox30.mem_ofRat (-(W_r : ℤ)) (by omega : (0 : ℤ) < ((blk.2.1 - blk.1 : ℕ) : ℤ))
          convert h1 using 1; dsimp [c1r]; push_cast; ring
        refine ⟨polyComposeAffineReal (prefixIntegratePolyReal (margPref C_sh q blk.1) (blk.2.1 - blk.1) cs) c0r c1r,
          hpInt.composeAffine hc0 hc1, herr_nn, fun r hr => ?_⟩
        rw [Finset.mem_Ico] at hr
        have hN0 : blk.1 ≤ X - r := by omega
        have hN1 : X - r ≤ blk.2.1 := by omega
        have hps := prefix_sum_poly_approx26 hWb (fun j => margWeight C_sh j * (trialCellMidpoint j : ℝ) ^ q) cs
          (by rw [← hcs.1]; exact hlen) hap hN0 hN1
        rw [evalPoly_polyComposeAffineReal]
        have harg : c0r + c1r * (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) =
            (((X - r - blk.1 : ℕ) : ℝ)) / ((blk.2.1 - blk.1 : ℕ) : ℝ) := by
          have hcast : ((X - r - blk.1 : ℕ) : ℝ) = (X : ℝ) - (r : ℝ) - (blk.1 : ℝ) := by
            have : (X - r - blk.1 : ℕ) + (blk.1 + r) = X := by omega
            have h2 : ((X - r - blk.1 : ℕ) : ℝ) + ((blk.1 + r : ℕ) : ℝ) = (X : ℝ) := by exact_mod_cast this
            push_cast at h2; linarith
          rw [hcast]; dsimp [c0r, c1r]; field_simp [hWbr.ne', hWrr.ne']; ring
        rw [harg, evalPoly_prefixIntegratePolyReal hWb]
        set errZ := (if blk.2.1 ≤ C_sh then margLtCBlockPoly30 blk.1 (blk.2.1 - blk.1) q
          else margMidBlockPoly30 C_sh blk.1 (blk.2.1 - blk.1) (IBox30.mk blk.2.2.1 blk.2.2.2) q).2
        have hbd : ((X - r - blk.1 : ℕ) : ℝ) * ((errZ : ℝ) /
            (((blk.2.1 - blk.1 : ℕ) : ℝ) * (iScale30 : ℝ))) ≤ (errZ : ℝ) / (iScale30 : ℝ) := by
          have hle : ((X - r - blk.1 : ℕ) : ℝ) ≤ ((blk.2.1 - blk.1 : ℕ) : ℝ) := by exact_mod_cast (by omega : X - r - blk.1 ≤ blk.2.1 - blk.1)
          have hs : (0 : ℝ) < (iScale30 : ℝ) := by exact_mod_cast iScale30_pos
          have he_nn : (0 : ℝ) ≤ (errZ : ℝ) := by exact_mod_cast herr_nn
          calc ((X - r - blk.1 : ℕ) : ℝ) * ((errZ : ℝ) / (((blk.2.1 - blk.1 : ℕ) : ℝ) * (iScale30 : ℝ)))
              ≤ ((blk.2.1 - blk.1 : ℕ) : ℝ) * ((errZ : ℝ) / (((blk.2.1 - blk.1 : ℕ) : ℝ) * (iScale30 : ℝ))) :=
                mul_le_mul_of_nonneg_right hle (by positivity)
            _ = (errZ : ℝ) / (iScale30 : ℝ) := by field_simp [hWbr.ne']
        exact hps.trans hbd
      · simp only [ht2, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        rcases of_decide_eq_true hok with ⟨hsh2, hab, h93, hX98⟩
        have hshEq : shId = 2 := by simpa using hsh2
        subst hshEq
        have hm14 := mem_shellTailEnds30 2 14 (by omega) (by decide) q hq
        have hlast : (mpTailBlocks30_2.getD 13 (0, 0, 0, 0)).2.1 = 93160 := by decide
        have hm93 : ((mpTailEnds30_2.getD 14 []).getD q (IBox30.ofInt 0)).mem (margPref 46580 q 93160) := by
          dsimp only [shellTailEnds30, shellTailBlocks30] at hm14
          simp only [show (2 == 0) = false by decide, show (2 == 1) = false by decide,
            Bool.false_eq_true, show (14 = 0) = False by decide, ↓reduceIte,
            show 14 - 1 = 13 by rfl] at hm14
          rwa [hlast] at hm14
        refine ⟨[margPref 46580 q 93160], PolyMem30.cons hm93 PolyMem30.nil, by decide, fun r hr => ?_⟩
        rw [Finset.mem_Ico] at hr
        have hge : 93160 ≤ X - r := by omega
        have hle98 : X - r ≤ 98264 := by omega
        have hcap : shellCapOfId 2 = 46580 := by decide
        rw [hcap]
        simpa [evalPoly] using margPref_sub_93160_le hq hge hle98

/-! ### Exact Shifted `radialU r - trialMesh / 2` Shell Kernel Polynomial Builder in `IBox30` -/

def shellKernelPolyBox30 (s : Fin 11) (rc W : ℕ) (mpDiffs : ℕ → List IBox30) : List IBox30 :=
  let uPoly : List IBox30 :=
    [IBox30.ofRat (5 * (2 * (rc : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656),
     IBox30.ofRat ((W : ℤ) * 2742997) 258046918656]
  let init : List IBox30 × List IBox30 := ([], [IBox30.ofInt 1])
  ((List.range 7).foldl (fun st a =>
    let qSum := (List.range 13).foldl (fun qAcc q =>
      let c := shellKernelCoeff s a q
      if c == 0 then qAcc
      else p30Add qAcc (p30Scale (IBox30.ofRat c 10000000000) (mpDiffs q))) []
    (p30Add st.1 (p30Mul st.2 qSum), p30Mul st.2 uPoly)) init).1

noncomputable def shellKernelPolyReal30 (s : Fin 11) (rc W : ℕ) (mpDiffs : ℕ → List ℝ) : List ℝ :=
  let uPoly : List ℝ := [radialU rc - (trialMesh : ℝ) / 2, (W : ℝ) * (trialMesh : ℝ)]
  let init : List ℝ × List ℝ := ([], [1])
  ((List.range 7).foldl (fun st a =>
    let qSum := (List.range 13).foldl (fun qAcc q =>
      let c := shellKernelCoeff s a q
      if c == 0 then qAcc
      else polyAdd qAcc (polyScale ((c : ℝ) / 10000000000) (mpDiffs q))) []
    (polyAdd st.1 (polyMul st.2 qSum), polyMul st.2 uPoly)) init).1

private lemma mem_uPoly30 (rc W : ℕ) :
    PolyMem30
      [IBox30.ofRat (5 * (2 * (rc : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656),
       IBox30.ofRat ((W : ℤ) * 2742997) 258046918656]
      [radialU rc - (trialMesh : ℝ) / 2, (W : ℝ) * (trialMesh : ℝ)] := by
  have h0 : (IBox30.ofRat (5 * (2 * (rc : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656)).mem
      (radialU rc - (trialMesh : ℝ) / 2) := by
    have h1 := IBox30.mem_ofRat (5 * (2 * (rc : ℤ) + 39) * 2742997 - 9 * 258046918656)
      (by decide : (0 : ℤ) < 10 * 258046918656)
    convert h1 using 1; unfold radialU trialMesh; push_cast; ring
  have h1 : (IBox30.ofRat ((W : ℤ) * 2742997) 258046918656).mem ((W : ℝ) * (trialMesh : ℝ)) := by
    have h2 := IBox30.mem_ofRat ((W : ℤ) * 2742997) (by decide : (0 : ℤ) < 258046918656)
    convert h2 using 1; unfold trialMesh; push_cast; ring
  exact PolyMem30.cons h0 (PolyMem30.cons h1 PolyMem30.nil)

private lemma mem_shellKernelPolyBox30 (s : Fin 11) (rc W : ℕ)
    {mpB : ℕ → List IBox30} {mpR : ℕ → List ℝ} (hmp : ∀ q < 13, PolyMem30 (mpB q) (mpR q)) :
    PolyMem30 (shellKernelPolyBox30 s rc W mpB) (shellKernelPolyReal30 s rc W mpR) := by
  unfold shellKernelPolyBox30 shellKernelPolyReal30
  have hu := mem_uPoly30 rc W
  have hqSum : ∀ a : ℕ, PolyMem30
      ((List.range 13).foldl (fun qAcc q =>
        let c := shellKernelCoeff s a q
        if c == 0 then qAcc
        else p30Add qAcc (p30Scale (IBox30.ofRat c 10000000000) (mpB q))) [])
      ((List.range 13).foldl (fun qAcc q =>
        let c := shellKernelCoeff s a q
        if c == 0 then qAcc
        else polyAdd qAcc (polyScale ((c : ℝ) / 10000000000) (mpR q))) []) := by
    intro a
    have haux : ∀ (n : ℕ) (hn : n ≤ 13), PolyMem30
        ((List.range n).foldl (fun qAcc q =>
          let c := shellKernelCoeff s a q
          if c == 0 then qAcc
          else p30Add qAcc (p30Scale (IBox30.ofRat c 10000000000) (mpB q))) [])
        ((List.range n).foldl (fun qAcc q =>
          let c := shellKernelCoeff s a q
          if c == 0 then qAcc
          else polyAdd qAcc (polyScale ((c : ℝ) / 10000000000) (mpR q))) []) := by
      intro n
      induction n with
      | zero => intro _; exact PolyMem30.nil
      | succ n ih =>
          intro hn
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only
          split_ifs
          · exact ih (by omega)
          · have hc := IBox30.mem_ofRat (shellKernelCoeff s a n) (by decide : (0 : ℤ) < 10000000000)
            exact (ih (by omega)).add ((hmp n (by omega)).scale (by simpa using hc))
    exact haux 13 le_rfl
  have houter : ∀ (k : ℕ),
      let stB := (List.range k).foldl (fun st a =>
        let qSum := (List.range 13).foldl (fun qAcc q =>
          let c := shellKernelCoeff s a q
          if c == 0 then qAcc
          else p30Add qAcc (p30Scale (IBox30.ofRat c 10000000000) (mpB q))) []
        (p30Add st.1 (p30Mul st.2 qSum), p30Mul st.2
          [IBox30.ofRat (5 * (2 * (rc : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656),
           IBox30.ofRat ((W : ℤ) * 2742997) 258046918656])) ([], [IBox30.ofInt 1])
      let stR := (List.range k).foldl (fun st a =>
        let qSum := (List.range 13).foldl (fun qAcc q =>
          let c := shellKernelCoeff s a q
          if c == 0 then qAcc
          else polyAdd qAcc (polyScale ((c : ℝ) / 10000000000) (mpR q))) []
        (polyAdd st.1 (polyMul st.2 qSum), polyMul st.2 [radialU rc - (trialMesh : ℝ) / 2, (W : ℝ) * (trialMesh : ℝ)]))
        ([], [1])
      PolyMem30 stB.1 stR.1 ∧ PolyMem30 stB.2 stR.2 := by
    intro k
    induction k with
    | zero => exact ⟨PolyMem30.nil, PolyMem30.cons (by simpa using IBox30.mem_ofInt 1) PolyMem30.nil⟩
    | succ k ih =>
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact ⟨ih.1.add (ih.2.mul (hqSum k)), ih.2.mul hu⟩
  exact (houter 7).1

private lemma evalPoly_shellKernelPolyReal30 {rc W : ℕ} (hW : 0 < W) (s : Fin 11)
    (mpR : ℕ → List ℝ) (r : ℕ) :
    evalPoly (shellKernelPolyReal30 s rc W mpR) (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) =
      ∑ a ∈ Finset.range 7, (radialU r - (trialMesh : ℝ) / 2) ^ a *
        ∑ q ∈ Finset.range 13, ((shellKernelCoeff s a q : ℝ) / 10000000000) *
          evalPoly (mpR q) (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) := by
  unfold shellKernelPolyReal30
  set x : ℝ := ((r : ℝ) - (rc : ℝ)) / (W : ℝ)
  have hWr : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
  have hu_eval : evalPoly [radialU rc - (trialMesh : ℝ) / 2, (W : ℝ) * (trialMesh : ℝ)] x =
      radialU r - (trialMesh : ℝ) / 2 := by
    simp only [evalPoly, mul_zero, add_zero]
    unfold radialU; dsimp [x]; field_simp [hWr]; ring
  have hq_eval : ∀ a : ℕ,
      evalPoly ((List.range 13).foldl (fun qAcc q =>
        let c := shellKernelCoeff s a q
        if c == 0 then qAcc
        else polyAdd qAcc (polyScale ((c : ℝ) / 10000000000) (mpR q))) []) x =
      ∑ q ∈ Finset.range 13, ((shellKernelCoeff s a q : ℝ) / 10000000000) * evalPoly (mpR q) x := by
    intro a
    have haux : ∀ n : ℕ,
        evalPoly ((List.range n).foldl (fun qAcc q =>
          let c := shellKernelCoeff s a q
          if c == 0 then qAcc
          else polyAdd qAcc (polyScale ((c : ℝ) / 10000000000) (mpR q))) []) x =
        ∑ q ∈ Finset.range n, ((shellKernelCoeff s a q : ℝ) / 10000000000) * evalPoly (mpR q) x := by
      intro n
      induction n with
      | zero => simp [evalPoly]
      | succ n ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
          dsimp only
          by_cases hc : shellKernelCoeff s a n = 0
          · have hcb : (shellKernelCoeff s a n == 0) = true := beq_iff_eq.mpr hc
            simp only [hc, Int.cast_zero, zero_div, zero_mul, add_zero]
            exact ih
          · have hcb : (shellKernelCoeff s a n == 0) = false := beq_false_of_ne hc
            simp only [hcb, Bool.false_eq_true, ↓reduceIte]
            rw [evalPoly_polyAdd, evalPoly_polyScale, ih]
    exact haux 13
  let step : List ℝ × List ℝ → ℕ → List ℝ × List ℝ := fun st a =>
    let qSum := (List.range 13).foldl (fun qAcc q =>
      let c := shellKernelCoeff s a q
      if c == 0 then qAcc
      else polyAdd qAcc (polyScale ((c : ℝ) / 10000000000) (mpR q))) []
    (polyAdd st.1 (polyMul st.2 qSum), polyMul st.2 [radialU rc - (trialMesh : ℝ) / 2, (W : ℝ) * (trialMesh : ℝ)])
  have houter : ∀ k : ℕ,
      evalPoly ((List.range k).foldl step ([], [1])).1 x =
        ∑ a ∈ Finset.range k, (radialU r - (trialMesh : ℝ) / 2) ^ a *
          ∑ q ∈ Finset.range 13, ((shellKernelCoeff s a q : ℝ) / 10000000000) * evalPoly (mpR q) x ∧
      evalPoly ((List.range k).foldl step ([], [1])).2 x = (radialU r - (trialMesh : ℝ) / 2) ^ k := by
    intro k
    induction k with
    | zero => simp [evalPoly]
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        constructor
        · change evalPoly (polyAdd ((List.range k).foldl step ([], [1])).1
            (polyMul ((List.range k).foldl step ([], [1])).2 _)) x = _
          rw [evalPoly_polyAdd, evalPoly_polyMul, ih.1, ih.2, hq_eval k, ← Finset.sum_range_succ]
        · change evalPoly (polyMul ((List.range k).foldl step ([], [1])).2 _) x = _
          rw [evalPoly_polyMul, ih.2, hu_eval, pow_succ]
  exact (houter 7).1

/-- Error accumulator for `shellPolyTruncBox` (factored out to avoid kernel WHNF unrolling). -/
def shellKernelErrAcc (s : Fin 11) (bm : IBox30) (errQ : ℕ → ℤ) : IBox30 :=
  (List.range 7).foldl (fun acc k =>
    let inner := (List.range 13).foldl (fun acc2 q =>
      let c := shellKernelCoeff s k q
      let cAbs : ℤ := if c < 0 then -c else c
      acc2.add ((IBox30.ofRat cAbs 10000000000).mulFast (IBox30.mk 0 (errQ q)))) (IBox30.ofInt 0)
    acc.add ((bm.pow k).mulFast inner)) (IBox30.ofInt 0)

/-- Build truncated `L`-term `IBox` polynomials, truncation/approximation error bounds, and
uniform sup bounds for `trialShellKernel (shellCapOfId shId) A_sh B_sh s r / 10^10` on `r ∈ [a, b)`.
All internal polynomial arithmetic runs in 30-digit `IBox30` before converting the final `L`
coefficients to 18-digit `IBox`. -/
def shellPolyTruncBox (shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L : ℕ) :
    (Fin 11 → List IBox) × (Fin 11 → ℤ) × (Fin 11 → ℤ) :=
  let mpB := fun q => mpRadialEval30 shId tagB idxB B_sh rc W_r q
  let mpA := fun q => mpRadialEval30 shId tagA idxA A_sh rc W_r q
  let diffPolys := fun q => p30Sub (mpB q).1 (mpA q).1
  let errQ := fun q => (mpB q).2 + (mpA q).2
  let uA := IBox30.ofRat (5 * (2 * (a : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656)
  let uB := IBox30.ofRat (5 * (2 * (b : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656)
  let bm : IBox30 := ⟨0, intMaxFast uA.absHi uB.absHi⟩
  let rawPoly := fun s => shellKernelPolyBox30 s rc W_r diffPolys
  let errS30 := fun s =>
    (shellKernelErrAcc s bm errQ).hi + p30TruncErrHi (rawPoly s) L
  let pBoxes := fun s =>
    let p := rawPoly s
    ((p.take L).map IBox30.toIBox) ++ List.replicate (L - p.length) (IBox.ofInt 0)
  let errs := fun s => IBox30.errToIBox (errS30 s)
  let kMaxs := fun s => ((pBoxes s).map IBox.absHi).sum + errs s
  (pBoxes, errs, kMaxs)

private lemma foldl_ibox30_add_mem :
    ∀ (xs : List ℕ) (fB : ℕ → IBox30) (fR : ℕ → ℝ),
      (∀ x ∈ xs, (fB x).mem (fR x)) →
      ∀ {accB : IBox30} {accR : ℝ}, accB.mem accR →
      (xs.foldl (fun acc x => acc.add (fB x)) accB).mem (accR + (xs.map fR).sum)
  | [], _, _, _, _, _, hacc => by simpa using hacc
  | x :: xs, fB, fR, hf, accB, accR, hacc => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hx := hf x (by simp)
      have hrest := foldl_ibox30_add_mem xs fB fR (fun y hy => hf y (by simp [hy]))
        (IBox30.mem_add hacc hx)
      convert hrest using 1; ring

private lemma list_range_map_sum_eq (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, Finset.sum_range_succ, ih]

private lemma shellKernelErrAcc_mem (s : Fin 11) (bm : IBox30) (errQ : ℕ → ℤ)
    (herrQ_nn : ∀ q < 13, 0 ≤ errQ q) {u : ℝ} (hu : bm.mem u) :
    (shellKernelErrAcc s bm errQ).mem
      (∑ k ∈ Finset.range 7, u ^ k *
        ∑ q ∈ Finset.range 13, (|((shellKernelCoeff s k q : ℝ))| / 10000000000) *
          ((errQ q : ℝ) / (iScale30 : ℝ))) := by
  unfold shellKernelErrAcc
  have hs30 : (0 : ℝ) < (iScale30 : ℝ) := by exact_mod_cast iScale30_pos
  have houter := foldl_ibox30_add_mem (List.range 7)
    (fun k =>
      let inner := (List.range 13).foldl (fun acc2 q =>
        let c := shellKernelCoeff s k q
        let cAbs : ℤ := if c < 0 then -c else c
        acc2.add ((IBox30.ofRat cAbs 10000000000).mulFast (IBox30.mk 0 (errQ q)))) (IBox30.ofInt 0)
      (bm.pow k).mulFast inner)
    (fun k => u ^ k *
      ∑ q ∈ Finset.range 13, (|((shellKernelCoeff s k q : ℝ))| / 10000000000) *
        ((errQ q : ℝ) / (iScale30 : ℝ)))
    (fun k _ => by
      have hinner := foldl_ibox30_add_mem (List.range 13)
        (fun q => (IBox30.ofRat (if shellKernelCoeff s k q < 0 then -(shellKernelCoeff s k q)
          else shellKernelCoeff s k q) 10000000000).mulFast (IBox30.mk 0 (errQ q)))
        (fun q => (|((shellKernelCoeff s k q : ℝ))| / 10000000000) * ((errQ q : ℝ) / (iScale30 : ℝ)))
        (fun q hq => by
          have hq' : q < 13 := List.mem_range.mp hq
          have hc : (IBox30.ofRat (if shellKernelCoeff s k q < 0 then -(shellKernelCoeff s k q)
              else shellKernelCoeff s k q) 10000000000).mem (|((shellKernelCoeff s k q : ℝ))| / 10000000000) := by
            have h1 := IBox30.mem_ofRat (if shellKernelCoeff s k q < 0 then -(shellKernelCoeff s k q)
              else shellKernelCoeff s k q) (by decide : (0 : ℤ) < 10000000000)
            have habs : ((if shellKernelCoeff s k q < 0 then -(shellKernelCoeff s k q)
                else shellKernelCoeff s k q : ℤ) : ℝ) = |((shellKernelCoeff s k q : ℝ))| := by
              split_ifs with hlt
              · rw [abs_of_neg (by exact_mod_cast hlt)]; push_cast; rfl
              · rw [abs_of_nonneg (by exact_mod_cast (not_lt.mp hlt))]
            rwa [habs] at h1
          have he : (IBox30.mk 0 (errQ q)).mem ((errQ q : ℝ) / (iScale30 : ℝ)) :=
            ⟨by simp only [Int.cast_zero, zero_div]; exact div_nonneg (by exact_mod_cast (herrQ_nn q hq')) hs30.le, le_rfl⟩
          exact IBox30.mem_mulFast hc he)
        (accB := IBox30.ofInt 0) (accR := 0) (by simpa using IBox30.mem_ofInt 0)
      simp only [zero_add] at hinner
      rw [list_range_map_sum_eq] at hinner
      exact IBox30.mem_mulFast (IBox30.mem_pow hu k) hinner)
    (accB := IBox30.ofInt 0) (accR := 0) (by simpa using IBox30.mem_ofInt 0)
  simp only [zero_add] at houter
  rwa [list_range_map_sum_eq] at houter

private lemma mem_shellPolyTruncBox_at {shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L : ℕ}
    (hAB : A_sh ≤ B_sh) (hB : B_sh ≤ 98264) (hW_r : 0 < W_r)
    (hdist : ∀ r ∈ Finset.Ico a b, |(r : ℝ) - (rc : ℝ)| ≤ (W_r : ℝ))
    (mpDiffR : ℕ → List ℝ)
    (s : Fin 11)
    (hdiff_ap : ∀ q < 13, ∀ r ∈ Finset.Ico a b,
      |(margPref (shellCapOfId shId) q (B_sh - r) - margPref (shellCapOfId shId) q (A_sh - r)) -
        evalPoly (mpDiffR q) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| ≤
        (((mpRadialEval30 shId tagB idxB B_sh rc W_r q).2 +
          (mpRadialEval30 shId tagA idxA A_sh rc W_r q).2 : ℤ) : ℝ) / (iScale30 : ℝ))
    (herrQ_nn : ∀ q < 13, 0 ≤ (mpRadialEval30 shId tagB idxB B_sh rc W_r q).2 +
      (mpRadialEval30 shId tagA idxA A_sh rc W_r q).2)
    (hraw : PolyMem30 (shellKernelPolyBox30 s rc W_r (fun q =>
      p30Sub (mpRadialEval30 shId tagB idxB B_sh rc W_r q).1
        (mpRadialEval30 shId tagA idxA A_sh rc W_r q).1)) (shellKernelPolyReal30 s rc W_r mpDiffR))
    (h0mem : (IBox30.mk 0 (intMaxFast
      (IBox30.ofRat (5 * (2 * (a : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656)).absHi
      (IBox30.ofRat (5 * (2 * (b : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656)).absHi)).mem 0)
    (hbm_mem : ∀ r ∈ Finset.Ico a b, (IBox30.mk 0 (intMaxFast
      (IBox30.ofRat (5 * (2 * (a : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656)).absHi
      (IBox30.ofRat (5 * (2 * (b : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656)).absHi)).mem
      |radialU r - (trialMesh : ℝ) / 2|) :
    let rawR := shellKernelPolyReal30 s rc W_r mpDiffR
    let pTruncS := rawR.take L ++ List.replicate (L - rawR.length) 0
    PolyMem ((shellPolyTruncBox shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L).1 s) pTruncS ∧
    0 ≤ (shellPolyTruncBox shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L).2.1 s ∧
    ∀ r ∈ Finset.Ico a b,
      |trialShellKernel (shellCapOfId shId) A_sh B_sh s r / (10000000000 : ℝ) -
        evalPoly pTruncS (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| ≤
        ((shellPolyTruncBox shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L).2.1 s : ℝ) / (iScale : ℝ) := by
  let errQ : ℕ → ℤ := fun q => (mpRadialEval30 shId tagB idxB B_sh rc W_r q).2 +
    (mpRadialEval30 shId tagA idxA A_sh rc W_r q).2
  let uA := IBox30.ofRat (5 * (2 * (a : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656)
  let uB := IBox30.ofRat (5 * (2 * (b : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656)
  let bm : IBox30 := ⟨0, intMaxFast uA.absHi uB.absHi⟩
  have hs30 : (0 : ℝ) < (iScale30 : ℝ) := by exact_mod_cast iScale30_pos
  have hraw_len : (shellKernelPolyBox30 s rc W_r (fun q =>
      p30Sub (mpRadialEval30 shId tagB idxB B_sh rc W_r q).1
        (mpRadialEval30 shId tagA idxA A_sh rc W_r q).1)).length =
      (shellKernelPolyReal30 s rc W_r mpDiffR).length := hraw.1
  have hpm_trunc : PolyMem ((shellPolyTruncBox shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L).1 s)
      ((shellKernelPolyReal30 s rc W_r mpDiffR).take L ++
        List.replicate (L - (shellKernelPolyReal30 s rc W_r mpDiffR).length) 0) := by
    dsimp only [shellPolyTruncBox]
    rw [hraw_len]
    have h1 : PolyMem (((shellKernelPolyBox30 s rc W_r (fun q =>
        p30Sub (mpRadialEval30 shId tagB idxB B_sh rc W_r q).1
          (mpRadialEval30 shId tagA idxA A_sh rc W_r q).1)).take L).map IBox30.toIBox)
        ((shellKernelPolyReal30 s rc W_r mpDiffR).take L) := (hraw.take L).toIBox
    have h2 : PolyMem (List.replicate (L - (shellKernelPolyReal30 s rc W_r mpDiffR).length) (IBox.ofInt 0))
        (List.replicate (L - (shellKernelPolyReal30 s rc W_r mpDiffR).length) 0) := by
      have haux : ∀ k : ℕ, PolyMem (List.replicate k (IBox.ofInt 0)) (List.replicate k 0) := by
        intro k; induction k with
        | zero => trivial
        | succ k ih => exact ⟨by simpa using IBox.mem_ofInt 0, ih⟩
      exact haux _
    have happ : ∀ {aB bB : List IBox} {aR bR : List ℝ}, PolyMem aB aR → PolyMem bB bR →
        PolyMem (aB ++ bB) (aR ++ bR) := by
      intro aB; induction aB with
      | nil => intro bB aR bR ha hb; cases aR with | nil => exact hb | cons _ _ => exact False.elim ha
      | cons x xs ih => intro bB aR bR ha hb; cases aR with | nil => exact False.elim ha | cons y ys => exact ⟨ha.1, ih ha.2 hb⟩
    exact happ h1 h2
  have hacc_nn : 0 ≤ (shellKernelErrAcc s bm errQ).hi := by
    have houter := shellKernelErrAcc_mem s bm errQ herrQ_nn h0mem
    have hnn : (0 : ℝ) ≤ ∑ k ∈ Finset.range 7, (0 : ℝ) ^ k *
        ∑ q ∈ Finset.range 13, (|((shellKernelCoeff s k q : ℝ))| / 10000000000) *
          ((errQ q : ℝ) / (iScale30 : ℝ)) :=
      Finset.sum_nonneg (fun k _ => mul_nonneg (pow_nonneg le_rfl k)
        (Finset.sum_nonneg (fun q hq => mul_nonneg (div_nonneg (abs_nonneg _) (by norm_num))
          (div_nonneg (by exact_mod_cast (herrQ_nn q (Finset.mem_range.mp hq))) hs30.le))))
    have hle := hnn.trans houter.2
    have : (0 : ℝ) ≤ ((shellKernelErrAcc s bm errQ).hi : ℝ) := by
      by_contra hlt; push_neg at hlt; have := div_neg_of_neg_of_pos hlt hs30; linarith
    exact_mod_cast this
  have herr30_nn : 0 ≤ (shellKernelErrAcc s bm errQ).hi +
      p30TruncErrHi (shellKernelPolyBox30 s rc W_r (fun q =>
        p30Sub (mpRadialEval30 shId tagB idxB B_sh rc W_r q).1
          (mpRadialEval30 shId tagA idxA A_sh rc W_r q).1)) L :=
    add_nonneg hacc_nn (hraw.p30TruncErrHi_nonneg L)
  refine ⟨hpm_trunc, IBox30.errToIBox_nonneg herr30_nn, fun r hr => ?_⟩
  have hu : |(((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| ≤ 1 := by
    have hWrr : (0 : ℝ) < (W_r : ℝ) := Nat.cast_pos.mpr hW_r
    rw [abs_div, abs_of_pos hWrr, div_le_one hWrr]
    exact hdist r hr
  have hpad_eval : evalPoly ((shellKernelPolyReal30 s rc W_r mpDiffR).take L ++
      List.replicate (L - (shellKernelPolyReal30 s rc W_r mpDiffR).length) 0)
      (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) =
      evalPoly ((shellKernelPolyReal30 s rc W_r mpDiffR).take L) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) := by
    have haux : ∀ (xs : List ℝ) (k : ℕ) (x : ℝ), evalPoly (xs ++ List.replicate k 0) x = evalPoly xs x := by
      intro xs k x
      induction xs with
      | nil =>
          simp only [List.nil_append]
          induction k with
          | zero => simp [evalPoly]
          | succ k ih => simp [List.replicate_succ, evalPoly, ih]
      | cons y ys ih => simp [evalPoly, ih]
    exact haux _ _ _
  rw [hpad_eval]
  have hsk_raw : |trialShellKernel (shellCapOfId shId) A_sh B_sh s r / (10000000000 : ℝ) -
      evalPoly (shellKernelPolyReal30 s rc W_r mpDiffR) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| ≤
      ∑ k ∈ Finset.range 7, |radialU r - (trialMesh : ℝ) / 2| ^ k *
        ∑ q ∈ Finset.range 13, (|((shellKernelCoeff s k q : ℝ))| / 10000000000) *
          ((errQ q : ℝ) / (iScale30 : ℝ)) := by
    rw [trialShellKernel_eq_prefix hAB hB s r, evalPoly_shellKernelPolyReal30 hW_r s mpDiffR r,
      Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have hrew : (radialU r - (trialMesh : ℝ) / 2) ^ k *
        (∑ q ∈ Finset.range 13, (shellKernelCoeff s k q : ℝ) *
          (margPref (shellCapOfId shId) q (B_sh - r) - margPref (shellCapOfId shId) q (A_sh - r))) / 10000000000 -
        (radialU r - (trialMesh : ℝ) / 2) ^ k *
        (∑ q ∈ Finset.range 13, ((shellKernelCoeff s k q : ℝ) / 10000000000) *
          evalPoly (mpDiffR q) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) =
        (radialU r - (trialMesh : ℝ) / 2) ^ k *
        (∑ q ∈ Finset.range 13, ((shellKernelCoeff s k q : ℝ) / 10000000000) *
          ((margPref (shellCapOfId shId) q (B_sh - r) - margPref (shellCapOfId shId) q (A_sh - r)) -
            evalPoly (mpDiffR q) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)))) := by
      rw [mul_div_assoc, Finset.sum_div, ← mul_sub, ← Finset.sum_sub_distrib]
      apply congrArg ((radialU r - (trialMesh : ℝ) / 2) ^ k * ·)
      exact Finset.sum_congr rfl fun q _ => by rw [mul_div_right_comm, ← mul_sub]
    rw [hrew, abs_mul, abs_pow]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg _) k)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10000000000)]
    exact mul_le_mul_of_nonneg_left (hdiff_ap q (Finset.mem_range.mp hq) r hr) (by positivity)
  have hacc_mem := shellKernelErrAcc_mem s bm errQ herrQ_nn (hbm_mem r hr)
  have htr := hraw.abs_evalPoly_sub_take_le L hu
  have htri : |trialShellKernel (shellCapOfId shId) A_sh B_sh s r / 10000000000 -
      evalPoly ((shellKernelPolyReal30 s rc W_r mpDiffR).take L) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| ≤
      |trialShellKernel (shellCapOfId shId) A_sh B_sh s r / 10000000000 -
        evalPoly (shellKernelPolyReal30 s rc W_r mpDiffR) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| +
      |evalPoly (shellKernelPolyReal30 s rc W_r mpDiffR) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) -
        evalPoly ((shellKernelPolyReal30 s rc W_r mpDiffR).take L) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| := by
    have := abs_add_le
      (trialShellKernel (shellCapOfId shId) A_sh B_sh s r / 10000000000 -
        evalPoly (shellKernelPolyReal30 s rc W_r mpDiffR) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)))
      (evalPoly (shellKernelPolyReal30 s rc W_r mpDiffR) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) -
        evalPoly ((shellKernelPolyReal30 s rc W_r mpDiffR).take L) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)))
    simpa [sub_add_sub_cancel] using this
  have hle30 : |trialShellKernel (shellCapOfId shId) A_sh B_sh s r / 10000000000 -
      evalPoly ((shellKernelPolyReal30 s rc W_r mpDiffR).take L) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| ≤
      (((shellKernelErrAcc s bm errQ).hi +
        p30TruncErrHi (shellKernelPolyBox30 s rc W_r (fun q =>
          p30Sub (mpRadialEval30 shId tagB idxB B_sh rc W_r q).1
            (mpRadialEval30 shId tagA idxA A_sh rc W_r q).1)) L : ℤ) : ℝ) / (iScale30 : ℝ) := by
    push_cast; rw [add_div]
    exact htri.trans (add_le_add (hsk_raw.trans hacc_mem.2) htr)
  exact hle30.trans (IBox30.errToIBox_ge _)

theorem mem_shellPolyTruncBox {shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L : ℕ}
    (hAB : A_sh ≤ B_sh) (hB : B_sh ≤ 98264) (hW_r : 0 < W_r)
    (hdist : ∀ r ∈ Finset.Ico a b, |(r : ℝ) - (rc : ℝ)| ≤ (W_r : ℝ))
    (hokA : checkMpRadialEval shId tagA idxA A_sh a b = true)
    (hokB : checkMpRadialEval shId tagB idxB B_sh a b = true) :
    let res := shellPolyTruncBox shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L
    ∃ p : Fin 11 → List ℝ,
      (∀ s, (res.1 s).length = L) ∧
      (∀ s, PolyMem (res.1 s) (p s)) ∧
      (∀ s, 0 ≤ res.2.1 s) ∧
      (∀ s, 0 ≤ res.2.2 s) ∧
      (∀ s, ∀ r ∈ Finset.Ico a b,
        |trialShellKernel (shellCapOfId shId) A_sh B_sh s r / (10000000000 : ℝ) -
          evalPoly (p s) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| ≤ (res.2.1 s : ℝ) / (iScale : ℝ)) ∧
      (∀ s, ∀ r ∈ Finset.Ico a b,
        |trialShellKernel (shellCapOfId shId) A_sh B_sh s r / (10000000000 : ℝ)| ≤
          (res.2.2 s : ℝ) / (iScale : ℝ)) := by
  have hA : ∀ q < 13, ∃ pA : List ℝ, PolyMem30 (mpRadialEval30 shId tagA idxA A_sh rc W_r q).1 pA ∧
      0 ≤ (mpRadialEval30 shId tagA idxA A_sh rc W_r q).2 ∧
      ∀ r ∈ Finset.Ico a b, |margPref (shellCapOfId shId) q (A_sh - r) -
        evalPoly pA (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| ≤
        ((mpRadialEval30 shId tagA idxA A_sh rc W_r q).2 : ℝ) / (iScale30 : ℝ) :=
    fun q hq => mem_mpRadialEval30 hW_r hq hokA
  have hB' : ∀ q < 13, ∃ pB : List ℝ, PolyMem30 (mpRadialEval30 shId tagB idxB B_sh rc W_r q).1 pB ∧
      0 ≤ (mpRadialEval30 shId tagB idxB B_sh rc W_r q).2 ∧
      ∀ r ∈ Finset.Ico a b, |margPref (shellCapOfId shId) q (B_sh - r) -
        evalPoly pB (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| ≤
        ((mpRadialEval30 shId tagB idxB B_sh rc W_r q).2 : ℝ) / (iScale30 : ℝ) :=
    fun q hq => mem_mpRadialEval30 hW_r hq hokB
  choose pA hpA_m hpA_nn hpA_ap using hA
  choose pB hpB_m hpB_nn hpB_ap using hB'
  let mpDiffR : ℕ → List ℝ := fun q =>
    if hq : q < 13 then polyAdd (pB q hq) (polyScale (-1) (pA q hq)) else []
  let errQ : ℕ → ℤ := fun q => (mpRadialEval30 shId tagB idxB B_sh rc W_r q).2 +
    (mpRadialEval30 shId tagA idxA A_sh rc W_r q).2
  have hdiff_m : ∀ q < 13, PolyMem30 (p30Sub (mpRadialEval30 shId tagB idxB B_sh rc W_r q).1
      (mpRadialEval30 shId tagA idxA A_sh rc W_r q).1) (mpDiffR q) := by
    intro q hq; simp only [mpDiffR, hq, ↓reduceDIte]
    exact (hpB_m q hq).sub (hpA_m q hq)
  have hdiff_ap : ∀ q < 13, ∀ r ∈ Finset.Ico a b,
      |(margPref (shellCapOfId shId) q (B_sh - r) - margPref (shellCapOfId shId) q (A_sh - r)) -
        evalPoly (mpDiffR q) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| ≤ (errQ q : ℝ) / (iScale30 : ℝ) := by
    intro q hq r hr
    simp only [mpDiffR, hq, ↓reduceDIte]
    rw [evalPoly_polyAdd, evalPoly_polyScale]
    have hsp : (margPref (shellCapOfId shId) q (B_sh - r) - margPref (shellCapOfId shId) q (A_sh - r)) -
        (evalPoly (pB q hq) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) +
          (-1 : ℝ) * evalPoly (pA q hq) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) =
        (margPref (shellCapOfId shId) q (B_sh - r) - evalPoly (pB q hq) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) -
        (margPref (shellCapOfId shId) q (A_sh - r) - evalPoly (pA q hq) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) := by ring
    rw [hsp]
    calc |(margPref (shellCapOfId shId) q (B_sh - r) - evalPoly (pB q hq) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) -
            (margPref (shellCapOfId shId) q (A_sh - r) - evalPoly (pA q hq) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)))|
        ≤ |margPref (shellCapOfId shId) q (B_sh - r) - evalPoly (pB q hq) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| +
          |margPref (shellCapOfId shId) q (A_sh - r) - evalPoly (pA q hq) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| :=
          abs_sub _ _
      _ ≤ ((mpRadialEval30 shId tagB idxB B_sh rc W_r q).2 : ℝ) / (iScale30 : ℝ) +
          ((mpRadialEval30 shId tagA idxA A_sh rc W_r q).2 : ℝ) / (iScale30 : ℝ) :=
          add_le_add (hpB_ap q hq r hr) (hpA_ap q hq r hr)
      _ = (errQ q : ℝ) / (iScale30 : ℝ) := by dsimp [errQ]; push_cast; ring
  have herrQ_nn : ∀ q < 13, 0 ≤ errQ q := fun q hq => add_nonneg (hpB_nn q hq) (hpA_nn q hq)
  have hraw : ∀ s : Fin 11, PolyMem30 (shellKernelPolyBox30 s rc W_r (fun q =>
      p30Sub (mpRadialEval30 shId tagB idxB B_sh rc W_r q).1
        (mpRadialEval30 shId tagA idxA A_sh rc W_r q).1)) (shellKernelPolyReal30 s rc W_r mpDiffR) :=
    fun s => mem_shellKernelPolyBox30 s rc W_r hdiff_m
  let uA := IBox30.ofRat (5 * (2 * (a : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656)
  let uB := IBox30.ofRat (5 * (2 * (b : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656)
  let bm : IBox30 := ⟨0, intMaxFast uA.absHi uB.absHi⟩
  have hs30 : (0 : ℝ) < (iScale30 : ℝ) := by exact_mod_cast iScale30_pos
  have huA : uA.mem (radialU a - (trialMesh : ℝ) / 2) := by
    have h1 := IBox30.mem_ofRat (5 * (2 * (a : ℤ) + 39) * 2742997 - 9 * 258046918656)
      (by decide : (0 : ℤ) < 10 * 258046918656)
    convert h1 using 1; unfold radialU trialMesh; push_cast; ring
  have huB : uB.mem (radialU b - (trialMesh : ℝ) / 2) := by
    have h1 := IBox30.mem_ofRat (5 * (2 * (b : ℤ) + 39) * 2742997 - 9 * 258046918656)
      (by decide : (0 : ℤ) < 10 * 258046918656)
    convert h1 using 1; unfold radialU trialMesh; push_cast; ring
  have hbm_mem : ∀ r ∈ Finset.Ico a b, bm.mem |radialU r - (trialMesh : ℝ) / 2| := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    have hlo : radialU a - (trialMesh : ℝ) / 2 ≤ radialU r - (trialMesh : ℝ) / 2 := by
      unfold radialU; have : (a : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.1
      nlinarith [trialMesh_pos]
    have hhi : radialU r - (trialMesh : ℝ) / 2 ≤ radialU b - (trialMesh : ℝ) / 2 := by
      unfold radialU; have : (r : ℝ) ≤ (b : ℝ) := by exact_mod_cast hr.2.le
      nlinarith [trialMesh_pos]
    have habs_le : |radialU r - (trialMesh : ℝ) / 2| ≤ max |radialU a - (trialMesh : ℝ) / 2| |radialU b - (trialMesh : ℝ) / 2| := by
      rw [abs_le]
      constructor
      · have := neg_abs_le (radialU a - (trialMesh : ℝ) / 2)
        have := le_max_left |radialU a - (trialMesh : ℝ) / 2| |radialU b - (trialMesh : ℝ) / 2|
        linarith
      · exact hhi.trans ((le_abs_self _).trans (le_max_right _ _))
    have hmax_eq : intMaxFast uA.absHi uB.absHi = max uA.absHi uB.absHi := intMaxFast_eq _ _
    constructor
    · simp only [bm, Int.cast_zero, zero_div]; exact abs_nonneg _
    · dsimp [bm]; rw [hmax_eq]
      have ha1 := IBox30.abs_le_absHi huA
      have hb1 := IBox30.abs_le_absHi huB
      have h1 : (uA.absHi : ℝ) / (iScale30 : ℝ) ≤ ((max uA.absHi uB.absHi : ℤ) : ℝ) / (iScale30 : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast le_max_left uA.absHi uB.absHi) hs30.le
      have h2 : (uB.absHi : ℝ) / (iScale30 : ℝ) ≤ ((max uA.absHi uB.absHi : ℤ) : ℝ) / (iScale30 : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast le_max_right uA.absHi uB.absHi) hs30.le
      exact habs_le.trans (max_le (ha1.trans h1) (hb1.trans h2))
  let pTrunc : Fin 11 → List ℝ := fun s =>
    let rawR := shellKernelPolyReal30 s rc W_r mpDiffR
    rawR.take L ++ List.replicate (L - rawR.length) 0
  have h0mem : bm.mem 0 := by
    constructor
    · simp [bm]
    · dsimp [bm]
      have hnn : 0 ≤ intMaxFast uA.absHi uB.absHi := by
        have hleA : uA.lo ≤ uA.hi := by
          have := huA.1.trans huA.2
          exact_mod_cast (div_le_div_iff_of_pos_right hs30).mp this
        have h1 := IBox30.absHi_nonneg hleA
        rw [intMaxFast_eq]; exact le_max_of_le_left h1
      exact div_nonneg (by exact_mod_cast hnn) hs30.le
  have htrunc_all : ∀ s : Fin 11,
      PolyMem ((shellPolyTruncBox shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L).1 s) (pTrunc s) ∧
      0 ≤ (shellPolyTruncBox shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L).2.1 s ∧
      ∀ r ∈ Finset.Ico a b,
        |trialShellKernel (shellCapOfId shId) A_sh B_sh s r / (10000000000 : ℝ) -
          evalPoly (pTrunc s) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| ≤
          ((shellPolyTruncBox shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L).2.1 s : ℝ) / (iScale : ℝ) :=
    fun s => mem_shellPolyTruncBox_at hAB hB hW_r hdist mpDiffR s hdiff_ap herrQ_nn (hraw s) h0mem hbm_mem
  refine ⟨pTrunc,
    fun s => by
      dsimp [shellPolyTruncBox]
      simp only [List.length_append, List.length_map, List.length_take, List.length_replicate]
      omega,
    fun s => (htrunc_all s).1,
    fun s => (htrunc_all s).2.1,
    fun s => ?_,
    fun s => (htrunc_all s).2.2,
    fun s r hr => ?_⟩
  · have hsum_nn : 0 ≤ (((shellPolyTruncBox shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L).1 s).map IBox.absHi).sum := by
      have hs18 : (0 : ℝ) < (iScale : ℝ) := by exact_mod_cast iScale_pos
      have haux : ∀ (pb : List IBox) (pr : List ℝ), PolyMem pb pr → 0 ≤ (pb.map IBox.absHi).sum := by
        intro pb; induction pb with
        | nil => intro pr _; simp
        | cons x t ih =>
            intro pr hm
            cases pr with
            | nil => exact False.elim hm
            | cons y ys =>
                simp only [List.map_cons, List.sum_cons]
                have hxR : (0 : ℝ) ≤ (x.absHi : ℝ) / (iScale : ℝ) :=
                  (abs_nonneg y).trans (IBox.abs_le_absHi hm.1)
                have hx : (0 : ℤ) ≤ x.absHi := by
                  have h0 : (0 : ℝ) ≤ (x.absHi : ℝ) := by
                    by_contra hlt; push_neg at hlt; have := div_neg_of_neg_of_pos hlt hs18; linarith
                  exact_mod_cast h0
                exact add_nonneg hx (ih ys hm.2)
      exact haux _ _ (htrunc_all s).1
    exact add_nonneg hsum_nn (htrunc_all s).2.1
  · have hu : |(((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| ≤ 1 := by
      have hWrr : (0 : ℝ) < (W_r : ℝ) := Nat.cast_pos.mpr hW_r
      rw [abs_div, abs_of_pos hWrr, div_le_one hWrr]
      exact hdist r hr
    have hpe : |evalPoly (pTrunc s) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| ≤
        ((((shellPolyTruncBox shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L).1 s).map IBox.absHi).sum : ℝ) / (iScale : ℝ) := by
      have haux : ∀ (pb : List IBox) (pr : List ℝ), PolyMem pb pr →
          |evalPoly pr (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| ≤ ((pb.map IBox.absHi).sum : ℝ) / (iScale : ℝ) := by
        intro pb pr hm
        induction pb generalizing pr with
        | nil => cases pr with | nil => simp [evalPoly] | cons _ _ => exact False.elim hm
        | cons x xs ih =>
            cases pr with
            | nil => exact False.elim hm
            | cons y ys =>
                simp only [evalPoly, List.map_cons, List.sum_cons]
                calc |y + (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) * evalPoly ys (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))|
                    ≤ |y| + |(((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| * |evalPoly ys (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| := by
                      rw [← abs_mul]; exact abs_add_le _ _
                  _ ≤ (x.absHi : ℝ) / (iScale : ℝ) + ((xs.map IBox.absHi).sum : ℝ) / (iScale : ℝ) := by
                      have h1 := IBox.abs_le_absHi hm.1
                      have h2 := mul_le_mul hu (ih ys hm.2) (abs_nonneg _) zero_le_one
                      rw [one_mul] at h2
                      linarith
                  _ = (((x.absHi + (xs.map IBox.absHi).sum : ℤ) : ℝ)) / (iScale : ℝ) := by push_cast; ring
      exact haux _ _ (htrunc_all s).1
    have htri : |trialShellKernel (shellCapOfId shId) A_sh B_sh s r / (10000000000 : ℝ)| ≤
        |trialShellKernel (shellCapOfId shId) A_sh B_sh s r / (10000000000 : ℝ) -
          evalPoly (pTrunc s) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| +
        |evalPoly (pTrunc s) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| := by
      have := abs_add_le (trialShellKernel (shellCapOfId shId) A_sh B_sh s r / (10000000000 : ℝ) -
        evalPoly (pTrunc s) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)))
        (evalPoly (pTrunc s) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)))
      simpa [sub_add_cancel] using this
    calc |trialShellKernel (shellCapOfId shId) A_sh B_sh s r / (10000000000 : ℝ)|
        ≤ ((shellPolyTruncBox shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L).2.1 s : ℝ) / (iScale : ℝ) +
          ((((shellPolyTruncBox shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L).1 s).map IBox.absHi).sum : ℝ) / (iScale : ℝ) :=
          htri.trans (add_le_add ((htrunc_all s).2.2 r hr) hpe)
      _ = ((shellPolyTruncBox shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L).2.2 s : ℝ) / (iScale : ℝ) := by
          dsimp [shellPolyTruncBox]; push_cast; ring

end TrialJCertRadialPoly

end PrimeGap186
