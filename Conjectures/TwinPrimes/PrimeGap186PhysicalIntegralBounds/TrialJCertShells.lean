import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertMid

open scoped BigOperators
open Real Complex

namespace PrimeGap186

section TrialJCertShells

private lemma pairTuples39_valid_local :
    ∀ s₁ s₂ : Fin 11, ∀ p ∈ pairTuples39 s₁ s₂, p.2.length ≤ 6 ∧ ∀ e ∈ p.2, e < 13 := by
  decide +kernel

private lemma expandFrom_coeff_nonneg (d : ℕ) :
    ∀ (L blocks : List ℕ), ∀ p ∈ expandFrom d blocks L, (0 : ℝ) ≤ p.1
  | [], blocks, p, hp => by
      simp only [expandFrom, List.mem_singleton] at hp
      rw [hp]; norm_num
  | e :: rest, blocks, p, hp => by
      simp only [expandFrom, List.mem_append, List.mem_flatMap] at hp
      rcases hp with h1 | ⟨idx, _, h2⟩
      · split_ifs at h1 with hlt
        · rw [List.mem_map] at h1
          rcases h1 with ⟨q, hq, rfl⟩
          have hsub : (0 : ℝ) ≤ (d : ℝ) - (blocks.length : ℝ) := by
            have : (blocks.length : ℝ) ≤ (d : ℝ) := by exact_mod_cast hlt.le
            linarith
          exact mul_nonneg hsub (expandFrom_coeff_nonneg d rest (e :: blocks) q hq)
        · simp at h1
      · exact expandFrom_coeff_nonneg d rest _ p h2

/-- Soundness of `finiteGeomTailBox u v sNum sDen` for `u < v ≤ 98264` and `0 < σ ≤ 1/2000`. -/
lemma mem_finiteGeomTailBox {u v : ℕ} (huv : u < v) (hv : v ≤ 98264)
    {sNum sDen : ℤ} (hden : 0 < sDen) (hs_pos : 0 < sNum) (hs_le : (sNum : ℝ) / (sDen : ℝ) ≤ 4 / 10000)
    (hstep_pos : 0 < ((IBox.ofInt 1).sub ((IBox.ofRat (-sNum) sDen).expHalve 0)).lo) :
    let σ : ℝ := (sNum : ℝ) / (sDen : ℝ)
    (finiteGeomTailBox u v sNum sDen).mem
      (((trialMesh : ℝ) * (trialProfileValue u : ℝ) ^ 2 / (cNorm : ℝ)) *
        (Real.exp (-σ * (u : ℝ)) * (1 - Real.exp (-σ * ((v - u : ℕ) : ℝ))) / (1 - Real.exp (-σ)))) := by
  set σ : ℝ := (sNum : ℝ) / (sDen : ℝ)
  have hσ_pos : 0 < σ := div_pos (Int.cast_pos.mpr hs_pos) (Int.cast_pos.mpr hden)
  have hsc : (IBox.ofRat (2742997 * 10000000000000000) (258046918656 * 212181325411832)).mem
      ((trialMesh : ℝ) / (cNorm : ℝ)) := by
    have h1 := IBox.mem_ofRat (2742997 * 10000000000000000) (by decide : (0 : ℤ) < 258046918656 * 212181325411832)
    have heq : ((2742997 * 10000000000000000 : ℤ) : ℝ) / ((258046918656 * 212181325411832 : ℤ) : ℝ) =
        (trialMesh : ℝ) / (cNorm : ℝ) := by unfold trialMesh cNorm; norm_num
    rwa [heq] at h1
  have htu : (IBox.ofRat ((2 * (u : ℤ) + 1) * 2742997) (2 * 258046918656)).mem (trialCellMidpoint u : ℝ) := by
    have h1 := IBox.mem_ofRat ((2 * (u : ℤ) + 1) * 2742997) (by decide : (0 : ℤ) < 2 * 258046918656)
    have heq : (((2 * (u : ℤ) + 1) * 2742997 : ℤ) : ℝ) / ((2 * 258046918656 : ℤ) : ℝ) = (trialCellMidpoint u : ℝ) := by
      unfold trialCellMidpoint trialMesh; push_cast; ring
    rwa [heq] at h1
  have h100 : (IBox.ofRat 1 100).mem (1 / 100 : ℝ) := by simpa using IBox.mem_ofRat 1 (by decide : (0 : ℤ) < 100)
  have h907 : (IBox.ofRat 907 5).mem (907 / 5 : ℝ) := by simpa using IBox.mem_ofRat 907 (by decide : (0 : ℤ) < 5)
  have hA1m := IBox.mem_add (by simpa using IBox.mem_ofInt 1) (IBox.mem_mulFast htu h100)
  have hA2m := IBox.mem_add (by simpa using IBox.mem_ofInt 1) (IBox.mem_mulFast htu h907)
  have htu_nn : (0 : ℤ) ≤ (IBox.ofRat ((2 * (u : ℤ) + 1) * 2742997) (2 * 258046918656)).lo := by
    unfold IBox.ofRat intDivFloor iScale; dsimp only; exact Int.ediv_nonneg (by omega) (by decide)
  have htu_hi_nn : (0 : ℤ) ≤ (IBox.ofRat ((2 * (u : ℤ) + 1) * 2742997) (2 * 258046918656)).hi := by
    have hpos : (0 : ℝ) ≤ (trialCellMidpoint u : ℝ) := by unfold trialCellMidpoint trialMesh; positivity
    have hhi : (0 : ℝ) ≤ ((IBox.ofRat ((2 * (u : ℤ) + 1) * 2742997) (2 * 258046918656)).hi : ℝ) / (iScale : ℝ) := hpos.trans htu.2
    have hnum : (0 : ℝ) ≤ ((IBox.ofRat ((2 * (u : ℤ) + 1) * 2742997) (2 * 258046918656)).hi : ℝ) := by
      have := mul_nonneg hhi iScale_pos.le
      rwa [div_mul_cancel₀ _ iScale_pos.ne'] at this
    exact_mod_cast hnum
  have hA1_pos : 0 < ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (u : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 1 100))).lo := by
    have hlo1 : (0 : ℤ) ≤ ((IBox.ofRat ((2 * (u : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 1 100)).lo := by
      have h100_nn : (0 : ℤ) ≤ (IBox.ofRat 1 100).lo := by decide
      have h100_hi : (0 : ℤ) ≤ (IBox.ofRat 1 100).hi := by decide
      unfold IBox.mulFast; dsimp only
      rw [fdivNat_eq_ediv _ (by decide : 0 < iScaleNat), intMinFast_eq, intMinFast_eq, intMinFast_eq]
      apply Int.ediv_nonneg _ (by decide : (0 : ℤ) ≤ (iScaleNat : ℤ))
      simp only [le_min_iff]
      exact ⟨⟨mul_nonneg htu_nn h100_nn, mul_nonneg htu_nn h100_hi⟩, ⟨mul_nonneg htu_hi_nn h100_nn, mul_nonneg htu_hi_nn h100_hi⟩⟩
    unfold IBox.add IBox.ofInt; dsimp only; unfold iScale; omega
  have hA2_pos : 0 < ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (u : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).lo := by
    have hlo2 : (0 : ℤ) ≤ ((IBox.ofRat ((2 * (u : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5)).lo := by
      have h907_nn : (0 : ℤ) ≤ (IBox.ofRat 907 5).lo := by decide
      have h907_hi : (0 : ℤ) ≤ (IBox.ofRat 907 5).hi := by decide
      unfold IBox.mulFast; dsimp only
      rw [fdivNat_eq_ediv _ (by decide : 0 < iScaleNat), intMinFast_eq, intMinFast_eq, intMinFast_eq]
      apply Int.ediv_nonneg _ (by decide : (0 : ℤ) ≤ (iScaleNat : ℤ))
      simp only [le_min_iff]
      exact ⟨⟨mul_nonneg htu_nn h907_nn, mul_nonneg htu_nn h907_hi⟩, ⟨mul_nonneg htu_hi_nn h907_nn, mul_nonneg htu_hi_nn h907_hi⟩⟩
    unfold IBox.add IBox.ofInt; dsimp only; unfold iScale; omega
  have hp1 := IBox.mem_mulFast (by simpa using IBox.mem_ofRat 21 (by decide : (0 : ℤ) < 200)) (IBox.mem_invPos hA1m hA1_pos)
  have hp2 := IBox.mem_mulFast (by simpa using IBox.mem_ofRat 179 (by decide : (0 : ℤ) < 200)) (IBox.mem_invPos hA2m hA2_pos)
  have hpu : (((IBox.ofRat 21 200).mulFast ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (u : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 1 100))).invPos).add
      ((IBox.ofRat 179 200).mulFast ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (u : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).invPos)).mem
      (trialProfileValue u : ℝ) := by
    have h := IBox.mem_add hp1 hp2
    rw [← trialProfile_midpoint u]
    unfold trialProfile
    convert h using 1; ring
  have hwu := IBox.mem_mulFast hsc (IBox.mem_mulFast hpu hpu)
  have hstep_arg : (IBox.ofRat (-sNum) sDen).mem (-σ) := by
    have h := IBox.mem_ofRat (-sNum) hden
    dsimp [σ]; push_cast at h ⊢; convert h using 1; ring
  have hstep_exp := IBox.mem_expHalve 0 hstep_arg (by
    rw [pow_zero, Nat.cast_one, div_one, abs_neg, abs_of_pos hσ_pos]; linarith only [hs_le])
  have h1mstep := IBox.mem_sub (by simpa using IBox.mem_ofInt 1) hstep_exp
  have hinv_step := IBox.mem_invPos h1mstep hstep_pos
  have hu_arg : (IBox.ofRat (-sNum * (u : ℤ)) sDen).mem (-σ * (u : ℝ)) := by
    have h := IBox.mem_ofRat (-sNum * (u : ℤ)) hden
    dsimp [σ]; push_cast at h ⊢; convert h using 1; ring
  have hu_small : |(-σ * (u : ℝ)) / ((2 ^ 16 : ℕ) : ℝ)| ≤ 1 / 1000 := by
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hσ_pos, abs_of_nonneg (Nat.cast_nonneg u),
      abs_of_pos (by norm_num : (0 : ℝ) < ((2 ^ 16 : ℕ) : ℝ))]
    have hur : (u : ℝ) ≤ 98264 := by exact_mod_cast (le_trans huv.le hv)
    have hmul : σ * (u : ℝ) ≤ (4 / 10000 : ℝ) * 98264 := mul_le_mul hs_le hur (Nat.cast_nonneg u) (by norm_num)
    norm_num at hmul ⊢; linarith only [hmul]
  have hteU := IBox.mem_expHalve 16 hu_arg hu_small
  have hlen_arg : (IBox.ofRat (-sNum * ((v - u : ℕ) : ℤ)) sDen).mem (-σ * ((v - u : ℕ) : ℝ)) := by
    have h := IBox.mem_ofRat (-sNum * ((v - u : ℕ) : ℤ)) hden
    dsimp [σ]; push_cast at h ⊢; convert h using 1; ring
  have hlen_small : |(-σ * ((v - u : ℕ) : ℝ)) / ((2 ^ 16 : ℕ) : ℝ)| ≤ 1 / 1000 := by
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hσ_pos, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos (by norm_num : (0 : ℝ) < ((2 ^ 16 : ℕ) : ℝ))]
    have hvr : ((v - u : ℕ) : ℝ) ≤ 98264 := by exact_mod_cast (show v - u ≤ 98264 by omega)
    have hmul : σ * ((v - u : ℕ) : ℝ) ≤ (4 / 10000 : ℝ) * 98264 := mul_le_mul hs_le hvr (Nat.cast_nonneg _) (by norm_num)
    norm_num at hmul ⊢; linarith only [hmul]
  have hteLen := IBox.mem_expHalve 16 hlen_arg hlen_small
  have hgeom := IBox.mem_mulFast (IBox.mem_mulFast hteU (IBox.mem_sub (by simpa using IBox.mem_ofInt 1) hteLen)) hinv_step
  have htot := IBox.mem_mulFast hwu hgeom
  unfold finiteGeomTailBox
  dsimp only at htot ⊢
  convert htot using 1
  simp only [div_eq_mul_inv, sq]
  ring

/-- General real-exponent upper bound on `∑_{j < N_tr} f j * t(j)^e * exp(-σ * j)` via 35 blocks + tail intervals. -/
lemma sum_range_pe_le_compute {C N_tr e : ℕ} (hN2 : N_tr ≤ 98264)
    {sNum sDen : ℤ} (hden : 0 < sDen) (hs_pos : 0 < sNum) (hs_le : (sNum : ℝ) / (sDen : ℝ) ≤ 4 / 10000)
    (hstep_pos : 0 < ((IBox.ofInt 1).sub ((IBox.ofRat (-sNum) sDen).expHalve 0)).lo)
    {tails : List (ℕ × ℕ)}
    (htails_start : match tails with | [] => False | (u0, _) :: _ => u0 = 20444)
    (htails_chain : blocksChained tails = true)
    (htails_last : match tails.getLast? with | none => False | some (ul, vl) => ul ≤ vl ∧ vl = 98264)
    (htails_lt : tails.all (fun p => decide (p.1 < p.2 ∧ p.2 ≤ 98264)) = true)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j) (hf_le : ∀ j, f j ≤ normWeight C j)
    (hf_lt : ∀ j < 35265, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2) :
    ∑ j ∈ Finset.range N_tr, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-((sNum : ℝ) / (sDen : ℝ)) * (j : ℝ)) ≤
      (computePeUpperInt sNum sDen tails e : ℝ) / (iScale : ℝ) := by
  set σ : ℝ := (sNum : ℝ) / (sDen : ℝ)
  have hσ_pos : 0 < σ := div_pos (Int.cast_pos.mpr hs_pos) (Int.cast_pos.mpr hden)
  have hmono : ∑ j ∈ Finset.range N_tr, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-σ * (j : ℝ)) ≤
      ∑ j ∈ Finset.range 98264, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-σ * (j : ℝ)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN2) (fun j _ _ => ?_)
    exact mul_nonneg (mul_nonneg (hf_nn j) (pow_nonneg (by unfold trialCellMidpoint trialMesh; positivity) e)) (Real.exp_nonneg _)
  refine hmono.trans ?_
  have hsplit : ∑ j ∈ Finset.range 98264, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-σ * (j : ℝ)) =
      (∑ j ∈ Finset.Ico 0 20444, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-σ * (j : ℝ))) +
      (∑ j ∈ Finset.Ico 20444 98264, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-σ * (j : ℝ))) := by
    rw [Finset.range_eq_Ico]
    exact (Finset.sum_Ico_consecutive _ (Nat.zero_le 20444) (by decide : 20444 ≤ 98264)).symm
  rw [hsplit]
  have h35_chain : blocksChained ((commonJBlocks.take 35).map (fun t => (t.1, t.2.1))) = true := by decide
  have h35_end : ((commonJBlocks.take 35).map (fun t => (t.1, t.2.1))).head? = some (0, 108) ∧
      ((commonJBlocks.take 35).map (fun t => (t.1, t.2.1))).getLast? = some (19744, 20444) := by decide
  have hhead_split : ∑ j ∈ Finset.Ico 0 20444, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-σ * (j : ℝ)) =
      ((commonJBlocks.take 35).map (fun blk =>
        ∑ j ∈ Finset.Ico blk.1 blk.2.1, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-σ * (j : ℝ)))).sum := by
    have h1 := sum_Ico_blocks (fun j => f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-σ * (j : ℝ)))
      ((commonJBlocks.take 35).map (fun t => (t.1, t.2.1))) 0 20444
      (by have := h35_end.1; rcases h : (commonJBlocks.take 35).map (fun t => (t.1, t.2.1)) with _ | ⟨p, ps⟩ <;> simp_all)
      h35_chain
      (by rw [h35_end.2]; omega)
    rw [List.map_map] at h1; exact h1
  have htail_split : ∑ j ∈ Finset.Ico 20444 98264, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-σ * (j : ℝ)) =
      (tails.map (fun uv => ∑ j ∈ Finset.Ico uv.1 uv.2, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-σ * (j : ℝ)))).sum := by
    exact sum_Ico_blocks _ tails 20444 98264
      (by rcases tails with _ | ⟨⟨u0, v0⟩, rest⟩; exact False.elim htails_start; exact htails_start.symm)
      htails_chain
      (by rcases h : tails.getLast? with _ | ⟨ul, vl⟩; rw [h] at htails_last; exact False.elim htails_last; rw [h] at htails_last; exact htails_last)
  rw [hhead_split, htail_split]
  -- Step 1: foldl upper bound over the 35 blocks
  have hblk_le : ∀ idx (hidx : idx < 35),
      let blk := commonJBlocks.getD idx (0, 0, 0, 1)
      let tb := IBox.ofRat ((2 * ((blk.2.1 - 1 : ℕ) : ℤ) + 1) * 2742997) (2 * 258046918656)
      let bh := (evalCommonBlkRealBox idx sNum sDen).hi
      ∃ v : ℝ, (∑ j ∈ Finset.Ico blk.1 blk.2.1, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-σ * (j : ℝ))) ≤ v ∧
        ((tb.pow e).mulFast ⟨0, bh⟩).mem v := by
    intro idx hidx
    set blk := commonJBlocks.getD idx (0, 0, 0, 1)
    have hidx_len : idx < commonJBlocks.length := by have := commonJBlocks_len_eq; omega
    have hlt_blk : blk.1 < blk.2.1 := by
      have hall : (commonJBlocks.take 35).all (fun t => decide (t.1 < t.2.1)) = true := by decide
      have hmem : blk ∈ commonJBlocks.take 35 := by
        dsimp only [blk]; rw [List.getD_eq_getElem _ _ hidx_len]
        have hlt35 : idx < (commonJBlocks.take 35).length := by simp; omega
        simpa only [List.getElem_take] using List.getElem_mem hlt35
      exact of_decide_eq_true (List.all_eq_true.mp hall blk hmem)
    have htb : (IBox.ofRat ((2 * ((blk.2.1 - 1 : ℕ) : ℤ) + 1) * 2742997) (2 * 258046918656)).mem
        (trialCellMidpoint (blk.2.1 - 1) : ℝ) := by
      have h1 := IBox.mem_ofRat ((2 * ((blk.2.1 - 1 : ℕ) : ℤ) + 1) * 2742997) (by decide : (0 : ℤ) < 2 * 258046918656)
      have heq : (((2 * ((blk.2.1 - 1 : ℕ) : ℤ) + 1) * 2742997 : ℤ) : ℝ) / ((2 * 258046918656 : ℤ) : ℝ) =
          (trialCellMidpoint (blk.2.1 - 1) : ℝ) := by unfold trialCellMidpoint trialMesh; push_cast; ring
      rwa [heq] at h1
    have hmem_s0 := mem_evalCommonBlkRealBox hidx hden hs_pos hs_le hf_nn hf_lt
    set s0 : ℝ := ∑ j ∈ Finset.Ico blk.1 blk.2.1, f j * Real.exp (-σ * (j : ℝ))
    have hs0_nn : 0 ≤ s0 := Finset.sum_nonneg (fun j _ => mul_nonneg (hf_nn j) (Real.exp_nonneg _))
    have hs0_mem : (⟨0, (evalCommonBlkRealBox idx sNum sDen).hi⟩ : IBox).mem s0 := ⟨by simp [hs0_nn], hmem_s0.2⟩
    refine ⟨(trialCellMidpoint (blk.2.1 - 1) : ℝ) ^ e * s0, ?_, IBox.mem_mulFast (IBox.mem_pow htb e) hs0_mem⟩
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j hj => ?_)
    rw [Finset.mem_Ico] at hj
    have ht_le : (trialCellMidpoint j : ℝ) ≤ (trialCellMidpoint (blk.2.1 - 1) : ℝ) := by
      unfold trialCellMidpoint; push_cast
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_le (α := ℝ).mpr (show j ≤ blk.2.1 - 1 by omega)]) trialMesh_pos.le
    have hpow : (trialCellMidpoint j : ℝ) ^ e ≤ (trialCellMidpoint (blk.2.1 - 1) : ℝ) ^ e :=
      pow_le_pow_left₀ (by unfold trialCellMidpoint trialMesh; positivity) ht_le e
    have hfe : 0 ≤ f j * Real.exp (-σ * (j : ℝ)) := mul_nonneg (hf_nn j) (Real.exp_nonneg _)
    calc f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-σ * (j : ℝ))
        = (trialCellMidpoint j : ℝ) ^ e * (f j * Real.exp (-σ * (j : ℝ))) := by ring
      _ ≤ (trialCellMidpoint (blk.2.1 - 1) : ℝ) ^ e * (f j * Real.exp (-σ * (j : ℝ))) :=
          mul_le_mul_of_nonneg_right hpow hfe
  have hfold1 : ∀ k (hk : k ≤ 35),
      ∃ v : ℝ, ((commonJBlocks.take k).map (fun blk =>
        ∑ j ∈ Finset.Ico blk.1 blk.2.1, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-σ * (j : ℝ)))).sum ≤ v ∧
        ((List.range k).foldl (fun acc idx =>
          let b := (commonJBlocks.getD idx (0, 0, 0, 1)).2.1
          let tb := IBox.ofRat ((2 * ((b - 1 : ℕ) : ℤ) + 1) * 2742997) (2 * 258046918656)
          let bh := (evalCommonBlkRealBox idx sNum sDen).hi
          acc.add ((tb.pow e).mulFast ⟨0, bh⟩)) (IBox.ofInt 0)).mem v := by
    intro k hk
    induction k with
    | zero => exact ⟨0, by simp, by simpa using IBox.mem_ofInt 0⟩
    | succ k ih =>
        rcases ih (by omega) with ⟨v1, hv1, hm1⟩
        rcases hblk_le k (by omega) with ⟨v2, hv2, hm2⟩
        refine ⟨v1 + v2, ?_, ?_⟩
        · have hk_len : k < commonJBlocks.length := by have := commonJBlocks_len_eq; omega
          have htk : commonJBlocks.take (k + 1) = commonJBlocks.take k ++ [commonJBlocks.getD k (0, 0, 0, 1)] := by
            rw [List.take_succ_eq_append_getElem hk_len, List.getD_eq_getElem _ _ hk_len]
          rw [htk, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          exact add_le_add hv1 hv2
        · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          exact IBox.mem_add hm1 hm2
  rcases hfold1 35 (le_refl 35) with ⟨v1, hv1, hm1⟩
  -- Step 2: foldl upper bound over the tail intervals
  have hfold2 : ∀ (L : List (ℕ × ℕ)) (acc : IBox) (accVal : ℝ),
      L.all (fun p => decide (p.1 < p.2 ∧ p.2 ≤ 98264)) = true →
      acc.mem accVal →
      ∃ v : ℝ, accVal + (L.map (fun uv => ∑ j ∈ Finset.Ico uv.1 uv.2, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-σ * (j : ℝ)))).sum ≤ v ∧
        (L.foldl (fun a uv =>
          let tv := IBox.ofRat ((2 * ((uv.2 - 1 : ℕ) : ℤ) + 1) * 2742997) (2 * 258046918656)
          let vh := (finiteGeomTailBox uv.1 uv.2 sNum sDen).hi
          a.add ((tv.pow e).mulFast ⟨0, vh⟩)) acc).mem v := by
    intro L
    induction L with
    | nil => intro acc accVal _ ha; exact ⟨accVal, by simp, ha⟩
    | cons uv rest ih =>
        intro acc accVal hall ha
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
        rcases hall with ⟨⟨huv, hv98⟩, hrest⟩
        have htv : (IBox.ofRat ((2 * ((uv.2 - 1 : ℕ) : ℤ) + 1) * 2742997) (2 * 258046918656)).mem
            (trialCellMidpoint (uv.2 - 1) : ℝ) := by
          have h1 := IBox.mem_ofRat ((2 * ((uv.2 - 1 : ℕ) : ℤ) + 1) * 2742997) (by decide : (0 : ℤ) < 2 * 258046918656)
          have heq : (((2 * ((uv.2 - 1 : ℕ) : ℤ) + 1) * 2742997 : ℤ) : ℝ) / ((2 * 258046918656 : ℤ) : ℝ) =
              (trialCellMidpoint (uv.2 - 1) : ℝ) := by unfold trialCellMidpoint trialMesh; push_cast; ring
          rwa [heq] at h1
        have hfg := mem_finiteGeomTailBox huv hv98 hden hs_pos hs_le hstep_pos
        set gval : ℝ := ((trialMesh : ℝ) * (trialProfileValue uv.1 : ℝ) ^ 2 / (cNorm : ℝ)) *
          (Real.exp (-σ * (uv.1 : ℝ)) * (1 - Real.exp (-σ * ((uv.2 - uv.1 : ℕ) : ℝ))) / (1 - Real.exp (-σ)))
        have hgval_nn : 0 ≤ gval := by
          have h1 : 0 ≤ (trialMesh : ℝ) * (trialProfileValue uv.1 : ℝ) ^ 2 / (cNorm : ℝ) :=
            div_nonneg (mul_nonneg trialMesh_pos.le (sq_nonneg _)) cNorm_pos.le
          have h2 : Real.exp (-σ * ((uv.2 - uv.1 : ℕ) : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by
            have : (0 : ℝ) ≤ ((uv.2 - uv.1 : ℕ) : ℝ) := Nat.cast_nonneg _
            nlinarith only [hσ_pos, this])
          have h3 : 0 < 1 - Real.exp (-σ) := by
            have : Real.exp (-σ) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hσ_pos])
            linarith only [this]
          exact mul_nonneg h1 (div_nonneg (mul_nonneg (Real.exp_nonneg _) (by linarith only [h2])) h3.le)
        have hfg_mem : (⟨0, (finiteGeomTailBox uv.1 uv.2 sNum sDen).hi⟩ : IBox).mem gval := ⟨by simp [hgval_nn], hfg.2⟩
        have hterm_mem := IBox.mem_mulFast (IBox.mem_pow htv e) hfg_mem
        have hsum_uv : ∑ j ∈ Finset.Ico uv.1 uv.2, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-σ * (j : ℝ)) ≤
            (trialCellMidpoint (uv.2 - 1) : ℝ) ^ e * gval := by
          have hle1 : ∑ j ∈ Finset.Ico uv.1 uv.2, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-σ * (j : ℝ)) ≤
              ∑ j ∈ Finset.Ico uv.1 uv.2, normWeight C j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-σ * (j : ℝ)) :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hf_le j) (pow_nonneg (by unfold trialCellMidpoint trialMesh; positivity) e))
              (Real.exp_nonneg _))
          have hle2 := normWeight_finite_geom_le (C := C) (e := e) huv hσ_pos
          refine hle1.trans (hle2.trans (le_of_eq ?_))
          dsimp [gval]; ring
        rcases ih _ _ hrest (IBox.mem_add ha hterm_mem) with ⟨vtot, hvtot, hmtot⟩
        refine ⟨vtot, ?_, hmtot⟩
        simp only [List.map_cons, List.sum_cons]
        linarith only [hvtot, hsum_uv]
  rcases hfold2 tails _ v1 htails_lt hm1 with ⟨vtot, hvtot, hmtot⟩
  have hle : ((commonJBlocks.take 35).map (fun blk =>
        ∑ j ∈ Finset.Ico blk.1 blk.2.1, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-σ * (j : ℝ)))).sum +
      (tails.map (fun uv => ∑ j ∈ Finset.Ico uv.1 uv.2, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-σ * (j : ℝ)))).sum ≤ vtot := by
    linarith only [hv1, hvtot]
  exact hle.trans hmtot.2

/-- Certified cap-independent `m = 0` upper bound at `σ = 7/20000` for `e < 13`. -/
theorem shellGenPolyN_m0_le {C N_tr e : ℕ} (hN2 : N_tr ≤ 98264) (he : e < 13)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j) (hf_le : ∀ j, f j ≤ normWeight C j)
    (hf_lt : ∀ j < 35265, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2) :
    ∑ j ∈ Finset.range N_tr, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-(7 / 20000 : ℝ) * (j : ℝ)) ≤
      ((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ) := by
  have h1 := sum_range_pe_le_compute (C := C) (N_tr := N_tr) (e := e) hN2
    (sNum := 7) (sDen := 20000) (by decide) (by decide) (by norm_num) (by decide)
    (tails := tailIntervalsSig) (by simp [tailIntervalsSig]) (by decide) (by simp [tailIntervalsSig]) (by decide) hf_nn hf_le hf_lt
  have hchk : (List.range 13).all (fun e => decide (computePeUpperInt 7 20000 tailIntervalsSig e ≤ jPeM0HiInts.getD e 0)) = true := by decide +kernel
  have hle_int := of_decide_eq_true (List.all_eq_true.mp hchk e (List.mem_range.mpr he))
  have h2 : (computePeUpperInt 7 20000 tailIntervalsSig e : ℝ) / (iScale : ℝ) ≤
      ((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr hle_int) iScale_pos.le
  simpa only [Int.cast_ofNat] using h1.trans h2

/-- Certified cap-independent aliasing upper bound at `σ' = 1/12500` for `e < 13`. -/
theorem shellGenPolyN_sigp_le {C N_tr e : ℕ} (hN2 : N_tr ≤ 98264) (he : e < 13)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j) (hf_le : ∀ j, f j ≤ normWeight C j)
    (hf_lt : ∀ j < 35265, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2) :
    ∑ j ∈ Finset.range N_tr, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-(1 / 12500 : ℝ) * (j : ℝ)) ≤
      ((jPeSigpHiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ) := by
  have h1 := sum_range_pe_le_compute (C := C) (N_tr := N_tr) (e := e) hN2
    (sNum := 1) (sDen := 12500) (by decide) (by decide) (by norm_num) (by decide)
    (tails := tailIntervalsSigp) (by simp [tailIntervalsSigp]) (by decide) (by simp [tailIntervalsSigp]) (by decide) hf_nn hf_le hf_lt
  have hchk : (List.range 13).all (fun e => decide (computePeUpperInt 1 12500 tailIntervalsSigp e ≤ jPeSigpHiInts.getD e 0)) = true := by decide +kernel
  have hle_int := of_decide_eq_true (List.all_eq_true.mp hchk e (List.mem_range.mpr he))
  have h2 : (computePeUpperInt 1 12500 tailIntervalsSigp e : ℝ) / (iScale : ℝ) ≤
      ((jPeSigpHiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr hle_int) iScale_pos.le
  simpa only [Int.cast_one, Int.cast_ofNat] using h1.trans h2

/-- Scaling identity for `shellGenPolyN`: `S` pulls out linearly. -/
lemma shellGenPolyN_scale (N_tr : ℕ) (f : ℕ → ℝ) (S : ℝ) (e : ℕ) (z : ℂ) :
    shellGenPolyN N_tr (fun j => S * f j) e z = (S : ℂ) * shellGenPolyN N_tr f e z := by
  unfold shellGenPolyN genPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => by push_cast; ring)

/-- Scaling identity for `blockGenPoly39`: `S^39` pulls out of every 39-dim monomial. -/
lemma blockGenPoly39_scale (N_tr : ℕ) (f : ℕ → ℝ) (S : ℝ) (B : List ℕ) (hB : B.length ≤ 39) (z : ℂ) :
    blockGenPoly39 N_tr (fun j => S * f j) B z = (S : ℂ) ^ 39 * blockGenPoly39 N_tr f B z := by
  unfold blockGenPoly39
  have hprod : ∀ L : List ℕ,
      (L.map (fun e => shellGenPolyN N_tr (fun j => S * f j) e z)).prod =
      (S : ℂ) ^ L.length * (L.map (fun e => shellGenPolyN N_tr f e z)).prod := by
    intro L; induction L with
    | nil => simp
    | cons e rest ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', ih]
        rw [shellGenPolyN_scale]; ring
  rw [hprod B, shellGenPolyN_scale, mul_pow]
  have hexp : B.length + (39 - B.length) = 39 := Nat.add_sub_of_le hB
  calc (S : ℂ) ^ B.length * (B.map (fun e => shellGenPolyN N_tr f e z)).prod *
        ((S : ℂ) ^ (39 - B.length) * shellGenPolyN N_tr f 0 z ^ (39 - B.length))
      = (S : ℂ) ^ (B.length + (39 - B.length)) *
        ((B.map (fun e => shellGenPolyN N_tr f e z)).prod * shellGenPolyN N_tr f 0 z ^ (39 - B.length)) := by
          rw [pow_add]; ring
    _ = (S : ℂ) ^ 39 * _ := by rw [hexp]

/-- Combined scaling identity for `jFreqTerm`: scale `f` by `S` (e.g. `8`) and `W` by `1/T` (e.g. `10^-12`). -/
theorem jFreqTerm_scale (M : ℕ) (σ : ℝ) (N_tr : ℕ) (f : ℕ → ℝ) (W : Fin 11 → Fin 11 → ℕ → ℝ)
    {S T : ℝ} (hS : S ≠ 0) (hT : T ≠ 0) (m : ℕ) :
    jFreqTerm M σ N_tr f W m =
      ((T / S ^ 39 : ℝ) : ℂ) *
        jFreqTerm M σ N_tr (fun j => S * f j) (fun s₁ s₂ r => W s₁ s₂ r / T) m := by
  have hSc : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have hrad : ∀ s₁ s₂, jRadialDFT M σ N_tr (fun s₁ s₂ r => W s₁ s₂ r / T) s₁ s₂ m =
      (1 / (T : ℂ)) * jRadialDFT M σ N_tr W s₁ s₂ m := by
    intro s₁ s₂
    unfold jRadialDFT
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => by push_cast; ring)
  have hang : ∀ s₁ s₂,
      ((pairTuples39 s₁ s₂).map (fun p => (p.1 : ℂ) * blockGenPoly39 N_tr (fun j => S * f j) p.2
        (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m))).sum =
      (S : ℂ) ^ 39 * ((pairTuples39 s₁ s₂).map (fun p => (p.1 : ℂ) * blockGenPoly39 N_tr f p.2
        (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m))).sum := by
    intro s₁ s₂
    have haux : ∀ L : List (ℕ × List ℕ), (∀ p ∈ L, p.2.length ≤ 39) →
        (L.map (fun p => (p.1 : ℂ) * blockGenPoly39 N_tr (fun j => S * f j) p.2
          (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m))).sum =
        (S : ℂ) ^ 39 * (L.map (fun p => (p.1 : ℂ) * blockGenPoly39 N_tr f p.2
          (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m))).sum := by
      intro L hL; induction L with
      | nil => simp
      | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [blockGenPoly39_scale N_tr f S p.2 (hL p (by simp)), ih (fun q hq => hL q (by simp [hq]))]
          ring
    exact haux (pairTuples39 s₁ s₂) (fun p hp => le_trans (pairTuples39_valid_local s₁ s₂ p hp).1 (by decide))
  unfold jFreqTerm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s₁ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s₂ _ => ?_)
  rw [expandSignature39_eq_pairTuples39, expandSignature39_eq_pairTuples39, hrad s₁ s₂, hang s₁ s₂]
  push_cast
  field_simp [hSc, hTc]

/-- Master aliasing bound for ANY cap `C ≥ 35265` using `jPeSigpHiInts` and `jAliasExp_le`. -/
theorem jAlias_le_of_R_bd {C N_tr : ℕ} (hN2 : N_tr ≤ 98264)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j) (hf_le : ∀ j, f j ≤ normWeight C j)
    (hf_lt : ∀ j < 35265, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)
    (W : Fin 11 → Fin 11 → ℕ → ℝ) {R_bd : Fin 11 → Fin 11 → ℝ}
    (hR : ∀ s₁ s₂, ∑ r ∈ Finset.range N_tr, |W s₁ s₂ r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤ R_bd s₁ s₂) :
    Real.exp (-((7 / 20000 : ℝ) - (1 / 12500 : ℝ)) * ((2 * jH : ℕ) : ℝ)) *
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (∑ r ∈ Finset.range N_tr, |W s₁ s₂ r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ))) *
        ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          |p.1| * (blockGenPoly39 N_tr f p.2 (Complex.exp (-((1 / 12500 : ℝ) : ℂ)))).re)).sum ≤
    (jAliasExpHi : ℝ) *
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, R_bd s₁ s₂ *
        ((pairTuples39 s₁ s₂).map (fun p =>
          (p.1 : ℝ) * (p.2.map (fun e => ((jPeSigpHiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ))).prod *
            (((jPeSigpHiInts.getD 0 0 : ℤ) : ℝ) / (iScale : ℝ)) ^ (39 - p.2.length))).sum := by
  set Psp : ℕ → ℝ := fun e => ((jPeSigpHiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ)
  have hPsp_nn : ∀ e, 0 ≤ Psp e := by
    intro e; dsimp [Psp]
    have hall : jPeSigpHiInts.all (fun x => decide (0 ≤ x)) = true := by decide
    by_cases he : e < jPeSigpHiInts.length
    · rw [List.getD_eq_getElem _ _ he]
      have h0 := of_decide_eq_true (List.all_eq_true.mp hall _ (List.getElem_mem he))
      exact div_nonneg (by exact_mod_cast h0) iScale_pos.le
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt he)]; simp
  have hPe_re : ∀ e < 13,
      (shellGenPolyN N_tr f e (Complex.exp (-((1 / 12500 : ℝ) : ℂ)))).re ≤ Psp e ∧
      0 ≤ (shellGenPolyN N_tr f e (Complex.exp (-((1 / 12500 : ℝ) : ℂ)))).re := by
    intro e he
    have hre : (shellGenPolyN N_tr f e (Complex.exp (-((1 / 12500 : ℝ) : ℂ)))).re =
        ∑ j ∈ Finset.range N_tr, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-(1 / 12500 : ℝ) * (j : ℝ)) := by
      unfold shellGenPolyN genPoly
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hpow : (Complex.exp (-((1 / 12500 : ℝ) : ℂ))) ^ j = ((Real.exp (-(1 / 12500 : ℝ) * (j : ℝ)) : ℝ) : ℂ) := by
        rw [← Complex.exp_nat_mul, Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [hpow]
      have hmul : (f j : ℂ) * ((trialCellMidpoint j : ℝ) : ℂ) ^ e * ((Real.exp (-(1 / 12500 : ℝ) * (j : ℝ)) : ℝ) : ℂ) =
          ((f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-(1 / 12500 : ℝ) * (j : ℝ)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hmul, Complex.ofReal_re]
    rw [hre]
    exact ⟨shellGenPolyN_sigp_le hN2 he hf_nn hf_le hf_lt,
      Finset.sum_nonneg (fun j _ => mul_nonneg (mul_nonneg (hf_nn j) (pow_nonneg (by unfold trialCellMidpoint trialMesh; positivity) e)) (Real.exp_nonneg _))⟩
  have hsum_le : ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (∑ r ∈ Finset.range N_tr, |W s₁ s₂ r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ))) *
        ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          |p.1| * (blockGenPoly39 N_tr f p.2 (Complex.exp (-((1 / 12500 : ℝ) : ℂ)))).re)).sum ≤
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, R_bd s₁ s₂ *
        ((pairTuples39 s₁ s₂).map (fun p =>
          (p.1 : ℝ) * (p.2.map Psp).prod * (Psp 0) ^ (39 - p.2.length))).sum := by
    refine Finset.sum_le_sum (fun s₁ _ => Finset.sum_le_sum (fun s₂ _ => ?_))
    have hR0 : 0 ≤ ∑ r ∈ Finset.range N_tr, |W s₁ s₂ r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) :=
      Finset.sum_nonneg (fun r _ => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
    have hRbd_nn : 0 ≤ R_bd s₁ s₂ := hR0.trans (hR s₁ s₂)
    have hblk_real : ∀ B : List ℕ, (∀ e ∈ B, e < 13) →
        0 ≤ (blockGenPoly39 N_tr f B (Complex.exp (-((1 / 12500 : ℝ) : ℂ)))).re ∧
        (blockGenPoly39 N_tr f B (Complex.exp (-((1 / 12500 : ℝ) : ℂ)))).re ≤
          (B.map Psp).prod * (Psp 0) ^ (39 - B.length) := by
      intro B hB
      have hreal_e : ∀ e : ℕ, ∃ x : ℝ, 0 ≤ x ∧ shellGenPolyN N_tr f e (Complex.exp (-((1 / 12500 : ℝ) : ℂ))) = (x : ℂ) := by
        intro e
        refine ⟨∑ j ∈ Finset.range N_tr, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-(1 / 12500 : ℝ) * (j : ℝ)),
          Finset.sum_nonneg (fun j _ => mul_nonneg (mul_nonneg (hf_nn j) (pow_nonneg (by unfold trialCellMidpoint trialMesh; positivity) e)) (Real.exp_nonneg _)), ?_⟩
        unfold shellGenPolyN genPoly; push_cast
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hpow : (Complex.exp (-(1 / 12500 : ℂ))) ^ j = ((Real.exp (-(1 / 12500 : ℝ) * (j : ℝ)) : ℝ) : ℂ) := by
          rw [← Complex.exp_nat_mul, Complex.ofReal_exp]; congr 1; push_cast; ring
        rw [hpow]; push_cast; ring
      have hprod_re : ∀ L : List ℕ, (∀ e ∈ L, e < 13) →
          ∃ y : ℝ, 0 ≤ y ∧ y ≤ (L.map Psp).prod ∧
            (L.map (fun e => shellGenPolyN N_tr f e (Complex.exp (-((1 / 12500 : ℝ) : ℂ))))).prod = (y : ℂ) := by
        intro L hL; induction L with
        | nil => exact ⟨1, by norm_num, by simp, by simp⟩
        | cons e rest ih =>
            rcases hreal_e e with ⟨xe, hxe0, hxe_eq⟩
            rcases ih (fun x hx => hL x (by simp [hx])) with ⟨yr, hyr0, hyr_le, hyr_eq⟩
            have hxe_le : xe ≤ Psp e := by
              have h1 := (hPe_re e (hL e (by simp))).1
              rw [hxe_eq, Complex.ofReal_re] at h1; exact h1
            refine ⟨xe * yr, mul_nonneg hxe0 hyr0, ?_, ?_⟩
            · simp only [List.map_cons, List.prod_cons]
              exact mul_le_mul hxe_le hyr_le hyr0 (hPsp_nn e)
            · simp only [List.map_cons, List.prod_cons, hxe_eq, hyr_eq]; push_cast; rfl
      rcases hprod_re B hB with ⟨yB, hyB0, hyB_le, hyB_eq⟩
      rcases hreal_e 0 with ⟨x0, hx00, hx0_eq⟩
      have hx0_le : x0 ≤ Psp 0 := by
        have h1 := (hPe_re 0 (by decide)).1
        rw [hx0_eq, Complex.ofReal_re] at h1; exact h1
      unfold blockGenPoly39
      rw [hyB_eq, hx0_eq]
      have hcast : ((yB : ℂ) * (x0 : ℂ) ^ (39 - B.length)).re = yB * x0 ^ (39 - B.length) := by
        have : (yB : ℂ) * (x0 : ℂ) ^ (39 - B.length) = ((yB * x0 ^ (39 - B.length) : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.ofReal_re]
      rw [hcast]
      refine ⟨mul_nonneg hyB0 (pow_nonneg hx00 _),
        mul_le_mul hyB_le (pow_le_pow_left₀ hx00 hx0_le _) (pow_nonneg hx00 _)
          (List.prod_nonneg (by intro z hz; rw [List.mem_map] at hz; rcases hz with ⟨e, _, rfl⟩; exact hPsp_nn e))⟩
    -- Notice expandSignature 39 has nonneg coefficients matching pairTuples39
    have hexp_eq : ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          |p.1| * (blockGenPoly39 N_tr f p.2 (Complex.exp (-((1 / 12500 : ℝ) : ℂ)))).re)).sum =
        ((pairTuples39 s₁ s₂).map (fun p =>
          (p.1 : ℝ) * (blockGenPoly39 N_tr f p.2 (Complex.exp (-((1 / 12500 : ℝ) : ℂ)))).re)).sum := by
      have hc := congrArg Complex.re (expandSignature39_eq_pairTuples39 N_tr f s₁ s₂ (Complex.exp (-((1 / 12500 : ℝ) : ℂ))))
      -- Both sides have strictly positive coefficients since expandSignature 39 only adds Nat multiplicities
      have hpos_exp : ∀ p ∈ expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂), 0 ≤ p.1 :=
        expandFrom_coeff_nonneg 39 (trialAngularList s₁ ++ trialAngularList s₂) []
      have hre_list : ∀ L : List (ℝ × List ℕ),
          ((L.map (fun p => (p.1 : ℂ) * blockGenPoly39 N_tr f p.2 (Complex.exp (-((1 / 12500 : ℝ) : ℂ))))).sum).re =
          (L.map (fun p => p.1 * (blockGenPoly39 N_tr f p.2 (Complex.exp (-((1 / 12500 : ℝ) : ℂ)))).re)).sum := by
        intro L; induction L with
        | nil => simp
        | cons p ps ih => simp [ih]
      have hre_list2 : ∀ L : List (ℕ × List ℕ),
          ((L.map (fun p => (p.1 : ℂ) * blockGenPoly39 N_tr f p.2 (Complex.exp (-((1 / 12500 : ℝ) : ℂ))))).sum).re =
          (L.map (fun p => (p.1 : ℝ) * (blockGenPoly39 N_tr f p.2 (Complex.exp (-((1 / 12500 : ℝ) : ℂ)))).re)).sum := by
        intro L; induction L with
        | nil => simp
        | cons p ps ih => simp [ih]
      rw [hre_list, hre_list2] at hc
      rw [← hc]
      congr 1
      refine List.map_congr_left (fun p hp => by rw [abs_of_nonneg (hpos_exp p hp)])
    rw [hexp_eq]
    have hsum_nn : 0 ≤ ((pairTuples39 s₁ s₂).map (fun p =>
        (p.1 : ℝ) * (blockGenPoly39 N_tr f p.2 (Complex.exp (-((1 / 12500 : ℝ) : ℂ)))).re)).sum := by
      refine List.sum_nonneg (by
        intro z hz; rw [List.mem_map] at hz; rcases hz with ⟨p, hp, rfl⟩
        exact mul_nonneg (Nat.cast_nonneg _) (hblk_real p.2 (pairTuples39_valid_local s₁ s₂ p hp).2).1)
    have hsum_bd : ((pairTuples39 s₁ s₂).map (fun p =>
          (p.1 : ℝ) * (blockGenPoly39 N_tr f p.2 (Complex.exp (-((1 / 12500 : ℝ) : ℂ)))).re)).sum ≤
        ((pairTuples39 s₁ s₂).map (fun p =>
          (p.1 : ℝ) * (p.2.map Psp).prod * (Psp 0) ^ (39 - p.2.length))).sum := by
      have haux : ∀ L : List (ℕ × List ℕ), (∀ p ∈ L, ∀ e ∈ p.2, e < 13) →
          (L.map (fun p => (p.1 : ℝ) * (blockGenPoly39 N_tr f p.2 (Complex.exp (-((1 / 12500 : ℝ) : ℂ)))).re)).sum ≤
          (L.map (fun p => (p.1 : ℝ) * (p.2.map Psp).prod * (Psp 0) ^ (39 - p.2.length))).sum := by
        intro L hL; induction L with
        | nil => simp
        | cons p ps ih =>
            simp only [List.map_cons, List.sum_cons]
            refine add_le_add ?_ (ih (fun q hq => hL q (by simp [hq])))
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (hblk_real p.2 (hL p (by simp))).2 (Nat.cast_nonneg _)
      exact haux (pairTuples39 s₁ s₂) (fun p hp => (pairTuples39_valid_local s₁ s₂ p hp).2)
    exact mul_le_mul (hR s₁ s₂) hsum_bd hsum_nn hRbd_nn
  have hsum_nn_tot : 0 ≤ ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, R_bd s₁ s₂ *
      ((pairTuples39 s₁ s₂).map (fun p => (p.1 : ℝ) * (p.2.map Psp).prod * (Psp 0) ^ (39 - p.2.length))).sum := by
    refine Finset.sum_nonneg (fun s₁ _ => Finset.sum_nonneg (fun s₂ _ => mul_nonneg ?_ ?_))
    · exact (Finset.sum_nonneg (fun r _ => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))).trans (hR s₁ s₂)
    · refine List.sum_nonneg (by
        intro z hz; rw [List.mem_map] at hz; rcases hz with ⟨p, _, rfl⟩
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (List.prod_nonneg (by intro y hy; rw [List.mem_map] at hy; rcases hy with ⟨e, _, rfl⟩; exact hPsp_nn e))) (pow_nonneg (hPsp_nn 0) _))
  have hexp_le : Real.exp (-((7 / 20000 : ℝ) - (1 / 12500 : ℝ)) * ((2 * jH : ℕ) : ℝ)) ≤ (jAliasExpHi : ℝ) := by
    have h := jAliasExp_le
    convert h using 2; ring
  exact (mul_le_mul_of_nonneg_left hsum_le (Real.exp_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hexp_le hsum_nn_tot)

/-- Certified `IBox` polynomial for `profPoly jc W D` (used for `margWeight C_sh jX`). -/
def profPolyBox (jc W D : ℕ) : List IBox :=
  let tc := IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)
  let wh := IBox.ofRat ((W : ℤ) * 2742997) 258046918656
  let A1 := (IBox.ofInt 1).add (tc.mulFast (IBox.ofRat 1 100))
  let B1 := wh.mulFast (IBox.ofRat 1 100)
  let A2 := (IBox.ofInt 1).add (tc.mulFast (IBox.ofRat 907 5))
  let B2 := wh.mulFast (IBox.ofRat 907 5)
  polyAddBox
    (polyScaleBox (IBox.ofRat 21 200) (invLinCoeffsBox A1 B1 D))
    (polyScaleBox (IBox.ofRat 179 200) (invLinCoeffsBox A2 B2 D))

lemma mem_profPolyBox (jc W D : ℕ)
    (hA1 : 0 < ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 1 100))).lo)
    (hA2 : 0 < ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).lo) :
    PolyMem (profPolyBox jc W D) (profPoly jc W D) := by
  have htc : (IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mem (trialCellMidpoint jc : ℝ) := by
    have h1 := IBox.mem_ofRat ((2 * (jc : ℤ) + 1) * 2742997) (by decide : (0 : ℤ) < 2 * 258046918656)
    have heq : (((2 * (jc : ℤ) + 1) * 2742997 : ℤ) : ℝ) / ((2 * 258046918656 : ℤ) : ℝ) = (trialCellMidpoint jc : ℝ) := by
      unfold trialCellMidpoint trialMesh; push_cast; ring
    rwa [heq] at h1
  have hwh : (IBox.ofRat ((W : ℤ) * 2742997) 258046918656).mem ((W : ℝ) * (trialMesh : ℝ)) := by
    have h1 := IBox.mem_ofRat ((W : ℤ) * 2742997) (by decide : (0 : ℤ) < 258046918656)
    have heq : (((W : ℤ) * 2742997 : ℤ) : ℝ) / ((258046918656 : ℤ) : ℝ) = (W : ℝ) * (trialMesh : ℝ) := by
      unfold trialMesh; push_cast; ring
    rwa [heq] at h1
  have h100 : (IBox.ofRat 1 100).mem (1 / 100 : ℝ) := by simpa using IBox.mem_ofRat 1 (by decide : (0 : ℤ) < 100)
  have h907 : (IBox.ofRat 907 5).mem (907 / 5 : ℝ) := by simpa using IBox.mem_ofRat 907 (by decide : (0 : ℤ) < 5)
  have hA1m : ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 1 100))).mem
      (1 + (trialCellMidpoint jc : ℝ) / 100) := by
    have h := IBox.mem_add (by simpa using IBox.mem_ofInt 1) (IBox.mem_mulFast htc h100)
    convert h using 1; ring
  have hB1m : ((IBox.ofRat ((W : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 1 100)).mem
      ((W : ℝ) * (trialMesh : ℝ) / 100) := by
    have h := IBox.mem_mulFast hwh h100; convert h using 1; ring
  have hA2m : ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).mem
      (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ)) := by
    have h := IBox.mem_add (by simpa using IBox.mem_ofInt 1) (IBox.mem_mulFast htc h907)
    convert h using 1; ring
  have hB2m : ((IBox.ofRat ((W : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 907 5)).mem
      ((907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ))) := by
    have h := IBox.mem_mulFast hwh h907; convert h using 1; ring
  unfold profPolyBox profPoly; dsimp only
  refine PolyMem.add ?_ ?_
  · exact PolyMem.scale (by simpa using IBox.mem_ofRat 21 (by decide : (0 : ℤ) < 200)) (PolyMem_invLinCoeffsBox hA1m hB1m hA1 D)
  · exact PolyMem.scale (by simpa using IBox.mem_ofRat 179 (by decide : (0 : ℤ) < 200)) (PolyMem_invLinCoeffsBox hA2m hB2m hA2 D)

/-- Factored radial block DFT basis `E_{blk, d}(m) = ∑_{r ∈ [a, b)} ((r - rc)/W)^d * exp(w_m * r)`
for `w_m = σ - 2πim/M`, computed via `evalExpBlock` on exact rational shifted power sums. -/
def evalRBlockPowBox (a b rc W d Nt m : ℕ) (sps : List ℤ) (errInt : ℤ) : CBox :=
  let expRc := CBox.expPosConjRoot jM m rc 16 8 jSigmaNum jSigmaDen
  let uBox := expArgPosBox jM m W jSigmaNum jSigmaDen
  let moms := (List.range Nt).map (fun n => IBox.ofRat (sps.getD (d + n) 0) ((W : ℤ) ^ (d + n)))
  evalExpBlock expRc uBox moms errInt

lemma mem_evalRBlockPowBox {a b rc W d Nt P m : ℕ} (hab : a ≤ b) (hW : 0 < W) (hrc : rc ≤ 98264)
    (hdist : ∀ r ∈ Finset.Ico a b, |(r : ℝ) - (rc : ℝ)| ≤ (W : ℝ))
    (hP : d + Nt ≤ P + 1)
    {errInt : ℤ}
    (herr : let w : ℂ := ((7 / 20000 : ℝ) : ℂ) + (-(2 * Real.pi * (m : ℝ) / (jM : ℝ)) : ℝ) * Complex.I
      Real.exp (w.re * (rc : ℝ)) * (∑ r ∈ Finset.Ico a b, |(((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d|) *
        ((‖w‖ * (W : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (W : ℝ))) ≤
      (errInt : ℝ) / (iScale : ℝ)) :
    (evalRBlockPowBox a b rc W d Nt m (shiftedPowSums a b rc P) errInt).mem
      (∑ r ∈ Finset.Ico a b, (((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) *
        (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) := by
  set w : ℂ := ((7 / 20000 : ℝ) : ℂ) + (-(2 * Real.pi * (m : ℝ) / (jM : ℝ)) : ℝ) * Complex.I
  have hsum_eq : (∑ r ∈ Finset.Ico a b, (((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) *
        (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) =
      ∑ r ∈ Finset.Ico a b, (((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) * Complex.exp (w * (r : ℂ)) :=
    Finset.sum_congr rfl (fun r _ => by rw [exp_pos_conj_root_eq])
  rw [hsum_eq]
  have hrc_small : |(((jSigmaNum : ℝ) / (jSigmaDen : ℝ)) * (rc : ℝ)) / ((2 ^ 16 : ℕ) : ℝ)| ≤ 1 / 1000 := by
    dsimp [jSigmaNum, jSigmaDen]
    rw [abs_of_nonneg (by positivity)]
    have hrcr : (rc : ℝ) ≤ 98264 := by exact_mod_cast hrc
    norm_num; linarith only [hrcr]
  have hexp := CBox.mem_expPosConjRoot (M := jM) (m := m) (jc := rc) (k_exp := 16) (k_trig := 8) (by decide) (by decide) hrc_small
  have hexp_eq : Complex.exp ((((jSigmaNum : ℝ) / (jSigmaDen : ℝ)) : ℂ) * (rc : ℂ)) * rootOfUnity jM ^ (-((m * rc : ℕ) : ℤ)) =
      Complex.exp (w * (rc : ℂ)) := by
    simpa only [jSigmaNum, jSigmaDen, w] using exp_pos_conj_root_eq jM m rc (7 / 20000 : ℝ)
  rw [hexp_eq] at hexp
  have hu := mem_expArgPosBox (M := jM) (m := m) (W := W) (by decide) (sigmaNum := jSigmaNum) (sigmaDen := jSigmaDen) (by decide)
  have hu_eq : ((((jSigmaNum : ℝ) / (jSigmaDen : ℝ) : ℝ) : ℂ) +
      (-(2 * Real.pi * (m : ℝ) / (jM : ℝ)) : ℝ) * Complex.I) * (W : ℂ) = w * (W : ℂ) := by
    dsimp [w, jSigmaNum, jSigmaDen]; push_cast; rfl
  rw [hu_eq] at hu
  have hmoms : ∀ n (hn : n < Nt),
      (((List.range Nt).map (fun n => IBox.ofRat ((shiftedPowSums a b rc P).getD (d + n) 0) ((W : ℤ) ^ (d + n))))[n]'(by simp [hn])).mem
        (∑ r ∈ Finset.Ico a b, ((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d) * (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ n) := by
    intro n hn
    simp only [List.getElem_map, List.getElem_range]
    have hWpow_pos : (0 : ℤ) < (W : ℤ) ^ (d + n) := pow_pos (Int.natCast_pos.mpr hW) (d + n)
    have hrat := IBox.mem_ofRat ((shiftedPowSums a b rc P).getD (d + n) 0) hWpow_pos
    have hsp := shiftedPowSums_getD a b rc P hab (by omega : d + n ≤ P)
    have heq : (((shiftedPowSums a b rc P).getD (d + n) 0 : ℤ) : ℝ) / (((W : ℤ) ^ (d + n) : ℤ) : ℝ) =
        ∑ r ∈ Finset.Ico a b, ((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d) * (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ n := by
      rw [hsp, Finset.sum_div]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [← pow_add, div_pow]; push_cast; rfl
    rwa [heq] at hrat
  exact mem_evalExpBlock hW hdist (fun r => (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d) w hexp hu (by simp) hmoms herr

/-- Fast multiplication of a `CBox` by a real `IBox` (2 `IBox.mulFast` calls). -/
def CBox.mulIBox (a : IBox) (z : CBox) : CBox :=
  ⟨a.mulFast z.re, a.mulFast z.im⟩

lemma CBox.mem_mulIBox {x : ℝ} {z : ℂ} {a : IBox} {b : CBox}
    (hx : a.mem x) (hz : b.mem z) : (CBox.mulIBox a b).mem ((x : ℂ) * z) := by
  constructor
  · have hre : ((x : ℂ) * z).re = x * z.re := by simp
    rw [hre]; exact IBox.mem_mulFast hx hz.1
  · have him : ((x : ℂ) * z).im = x * z.im := by simp
    rw [him]; exact IBox.mem_mulFast hx hz.2

/-- Integer upper bound on `|x| * iScale` for any `x` enclosed in `a : IBox`. -/
def IBox.absHi (a : IBox) : ℤ := max (-a.lo) a.hi

lemma IBox.abs_le_absHi {x : ℝ} {a : IBox} (hx : a.mem x) :
    |x| ≤ (a.absHi : ℝ) / (iScale : ℝ) := by
  have hisc : (0 : ℝ) < (iScale : ℝ) := by unfold iScale; positivity
  rw [abs_le]
  have h1 : (-a.lo : ℤ) ≤ a.absHi := le_max_left _ _
  have h2 : a.hi ≤ a.absHi := le_max_right _ _
  have h1r : ((-a.lo : ℤ) : ℝ) / (iScale : ℝ) ≤ (a.absHi : ℝ) / (iScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr h1) hisc.le
  have h2r : (a.hi : ℝ) / (iScale : ℝ) ≤ (a.absHi : ℝ) / (iScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr h2) hisc.le
  constructor
  · have hlo : -(a.absHi : ℝ) / (iScale : ℝ) ≤ (a.lo : ℝ) / (iScale : ℝ) := by
      push_cast at h1r; linarith only [h1r]
    linarith only [hx.1, hlo]
  · exact hx.2.trans h2r

/-- Certified `IBox` polynomial for `oneSubLogCoeffs A B D` given `logABox` enclosing `Real.log A`. -/
def oneSubLogCoeffsBox (A B logABox : IBox) (D : ℕ) : List IBox :=
  let q := B.neg.divPos A
  (List.range D).map (fun k =>
    if k = 0 then (IBox.ofInt 1).sub logABox
    else (q.pow k).divPos (IBox.ofInt (k : ℤ)))

lemma PolyMem_oneSubLogCoeffsBox {A B : ℝ} {Ab Bb logAb : IBox}
    (hA : Ab.mem A) (hB : Bb.mem B) (hlogA : logAb.mem (Real.log A))
    (hApos : 0 < Ab.lo) (D : ℕ) :
    PolyMem (oneSubLogCoeffsBox Ab Bb logAb D) (oneSubLogCoeffs A B D) := by
  refine ⟨by simp [oneSubLogCoeffsBox, oneSubLogCoeffs], ?_⟩
  intro k hk
  have hkD : k < D := by simpa [oneSubLogCoeffsBox] using hk
  simp only [oneSubLogCoeffsBox, oneSubLogCoeffs, List.getElem_map, List.getElem_range]
  by_cases h0 : k = 0
  · simp only [h0, ↓reduceIte]
    exact IBox.mem_sub (by simpa using IBox.mem_ofInt 1) hlogA
  · simp only [h0, ↓reduceIte]
    have hq : (Bb.neg.divPos Ab).mem (-B / A) :=
      IBox.mem_divPos (IBox.mem_neg hB) hA hApos
    have hqp : ((Bb.neg.divPos Ab).pow k).mem ((-B / A) ^ k) := IBox.mem_pow hq k
    have hk_pos : (0 : ℤ) < (IBox.ofInt (k : ℤ)).lo := by
      unfold IBox.ofInt iScale
      have hk1 : (1 : ℤ) ≤ (k : ℤ) := by omega
      nlinarith only [hk1]
    have hdiv := IBox.mem_divPos hqp (by simpa using IBox.mem_ofInt (k : ℤ)) hk_pos
    have heq : (-B / A) ^ k / (k : ℝ) = (-1 : ℝ) ^ k * (B / A) ^ k / (k : ℝ) := by
      have : -B / A = (-1 : ℝ) * (B / A) := by ring
      rw [this, mul_pow]
    rwa [heq] at hdiv

/-- Upper bound (in `iScale` units) on `∑_{k ≥ len} |p[k]|` for `PolyMem pBox p`. -/
def polyTruncErrHi (pBox : List IBox) (len : ℕ) : ℤ :=
  ((pBox.drop len).map IBox.absHi).sum

lemma evalPoly_take_sub_abs_le {p : List ℝ} {u : ℝ} (hu : |u| ≤ 1) (len : ℕ) :
    |evalPoly p u - evalPoly (p.take len) u| ≤ ((p.drop len).map (fun c => |c|)).sum := by
  induction p generalizing len with
  | nil => simp [evalPoly]
  | cons a t ih =>
      cases len with
      | zero =>
          simp only [List.take_zero, List.drop_zero, evalPoly, sub_zero, List.map_cons, List.sum_cons]
          have h1 := ih 0
          simp only [List.take_zero, List.drop_zero, evalPoly, sub_zero] at h1
          calc |a + u * evalPoly t u|
              ≤ |a| + |u * evalPoly t u| := abs_add_le _ _
            _ = |a| + |u| * |evalPoly t u| := by rw [abs_mul]
            _ ≤ |a| + 1 * |evalPoly t u| :=
                add_le_add_left (mul_le_mul_of_nonneg_right hu (abs_nonneg _)) _
            _ = |a| + |evalPoly t u| := by ring
            _ ≤ |a| + (t.map (fun c => |c|)).sum := add_le_add_left h1 _
      | succ n =>
          simp only [List.take_succ_cons, List.drop_succ_cons, evalPoly]
          have hsub : (a + u * evalPoly t u) - (a + u * evalPoly (t.take n) u) =
              u * (evalPoly t u - evalPoly (t.take n) u) := by ring
          rw [hsub, abs_mul]
          calc |u| * |evalPoly t u - evalPoly (t.take n) u|
              ≤ 1 * |evalPoly t u - evalPoly (t.take n) u| :=
                mul_le_mul_of_nonneg_right hu (abs_nonneg _)
            _ = |evalPoly t u - evalPoly (t.take n) u| := one_mul _
            _ ≤ ((t.drop n).map (fun c => |c|)).sum := ih n

lemma polyTruncErrHi_ge {pBox : List IBox} {p : List ℝ} (hm : PolyMem pBox p) (len : ℕ) :
    ((p.drop len).map (fun c => |c|)).sum ≤ (polyTruncErrHi pBox len : ℝ) / (iScale : ℝ) := by
  have hisc : (0 : ℝ) < (iScale : ℝ) := by unfold iScale; positivity
  unfold polyTruncErrHi
  have haux : ∀ (bs : List IBox) (xs : List ℝ), PolyMem bs xs →
      (xs.map (fun c => |c|)).sum ≤ ((bs.map IBox.absHi).sum : ℝ) / (iScale : ℝ) := by
    intro bs xs hpm
    induction bs generalizing xs with
    | nil =>
        rcases xs with _ | ⟨x, xs'⟩
        · simp
        · exact absurd hpm.1 (by simp)
    | cons b bs' ih =>
        rcases xs with _ | ⟨x, xs'⟩
        · exact absurd hpm.1 (by simp)
        · have hx : b.mem x := hpm.2 0 (by simp)
          have htl : PolyMem bs' xs' :=
            ⟨by simpa using hpm.1, fun i hi => hpm.2 (i + 1) (by simpa using hi)⟩
          simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div]
          exact add_le_add (IBox.abs_le_absHi hx) (ih xs' htl)
  have hdrop : PolyMem (pBox.drop len) (p.drop len) := by
    refine ⟨by simp [hm.1], fun i hi => ?_⟩
    simp only [List.getElem_drop]
    exact hm.2 (len + i) (by have hlen := List.length_drop (l := pBox) (i := len); omega)
  exact haux (pBox.drop len) (p.drop len) hdrop

/-- Horner evaluation of an `IBox` polynomial at an `IBox` point `u`. -/
def evalPolyBox : List IBox → IBox → IBox
  | [], _ => IBox.ofInt 0
  | a :: t, u => a.add (u.mulFast (evalPolyBox t u))

lemma mem_evalPolyBox {pBox : List IBox} {p : List ℝ} (hm : PolyMem pBox p)
    {uBox : IBox} {u : ℝ} (hu : uBox.mem u) :
    (evalPolyBox pBox uBox).mem (evalPoly p u) := by
  induction pBox generalizing p with
  | nil =>
      rcases p with _ | ⟨a, t⟩
      · simpa [evalPolyBox, evalPoly] using IBox.mem_ofInt 0
      · exact absurd hm.1 (by simp)
  | cons aBox tBox ih =>
      rcases p with _ | ⟨a, t⟩
      · exact absurd hm.1 (by simp)
      · have ha : aBox.mem a := hm.2 0 (by simp)
        have htl : PolyMem tBox t :=
          ⟨by simpa using hm.1, fun i hi => hm.2 (i + 1) (by simpa using hi)⟩
        simpa [evalPolyBox, evalPoly] using IBox.mem_add ha (IBox.mem_mulFast hu (ih htl))

/-- Exact `IBox` polynomials for `faulhaberPoly k` (`k ≤ 10`). -/
def faulhaberPolyBox : ℕ → List IBox
  | 0 => [IBox.ofInt 0, IBox.ofInt 1]
  | 1 => [IBox.ofInt 0, IBox.ofRat (-1) 2, IBox.ofRat 1 2]
  | 2 => [IBox.ofInt 0, IBox.ofRat 1 6, IBox.ofRat (-1) 2, IBox.ofRat 1 3]
  | 3 => [IBox.ofInt 0, IBox.ofInt 0, IBox.ofRat 1 4, IBox.ofRat (-1) 2, IBox.ofRat 1 4]
  | 4 => [IBox.ofInt 0, IBox.ofRat (-1) 30, IBox.ofInt 0, IBox.ofRat 1 3, IBox.ofRat (-1) 2, IBox.ofRat 1 5]
  | 5 => [IBox.ofInt 0, IBox.ofInt 0, IBox.ofRat (-1) 12, IBox.ofInt 0, IBox.ofRat 5 12, IBox.ofRat (-1) 2, IBox.ofRat 1 6]
  | 6 => [IBox.ofInt 0, IBox.ofRat 1 42, IBox.ofInt 0, IBox.ofRat (-1) 6, IBox.ofInt 0, IBox.ofRat 1 2, IBox.ofRat (-1) 2, IBox.ofRat 1 7]
  | 7 => [IBox.ofInt 0, IBox.ofInt 0, IBox.ofRat 1 12, IBox.ofInt 0, IBox.ofRat (-7) 24, IBox.ofInt 0, IBox.ofRat 7 12, IBox.ofRat (-1) 2, IBox.ofRat 1 8]
  | 8 => [IBox.ofInt 0, IBox.ofRat (-1) 30, IBox.ofInt 0, IBox.ofRat 2 9, IBox.ofInt 0, IBox.ofRat (-7) 15, IBox.ofInt 0, IBox.ofRat 2 3, IBox.ofRat (-1) 2, IBox.ofRat 1 9]
  | 9 => [IBox.ofInt 0, IBox.ofInt 0, IBox.ofRat (-3) 20, IBox.ofInt 0, IBox.ofRat 1 2, IBox.ofInt 0, IBox.ofRat (-7) 10, IBox.ofInt 0, IBox.ofRat 3 4, IBox.ofRat (-1) 2, IBox.ofRat 1 10]
  | 10 => [IBox.ofInt 0, IBox.ofRat 5 66, IBox.ofInt 0, IBox.ofRat (-1) 2, IBox.ofInt 0, IBox.ofInt 1, IBox.ofInt 0, IBox.ofInt (-1), IBox.ofInt 0, IBox.ofRat 5 6, IBox.ofRat (-1) 2, IBox.ofRat 1 11]
  | _ => []

private lemma PolyMem_cons {aBox : IBox} {a : ℝ} {tBox : List IBox} {t : List ℝ}
    (ha : aBox.mem a) (ht : PolyMem tBox t) : PolyMem (aBox :: tBox) (a :: t) := by
  refine ⟨by simp [ht.1], fun i hi => ?_⟩
  cases i with
  | zero => exact ha
  | succ n => exact ht.2 n (by simpa using hi)

private lemma PolyMem_nil : PolyMem [] [] := ⟨rfl, fun i hi => absurd hi (by simp)⟩

lemma PolyMem_faulhaberPolyBox {k : ℕ} (hk : k ≤ 10) :
    PolyMem (faulhaberPolyBox k) (faulhaberPoly k) := by
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofInt 1) PolyMem_nil)
  · exact PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofRat (-1) (by decide : (0 : ℤ) < 2))
      (PolyMem_cons (by simpa using IBox.mem_ofRat 1 (by decide : (0 : ℤ) < 2)) PolyMem_nil))
  · exact PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofRat 1 (by decide : (0 : ℤ) < 6))
      (PolyMem_cons (by simpa using IBox.mem_ofRat (-1) (by decide : (0 : ℤ) < 2))
      (PolyMem_cons (by simpa using IBox.mem_ofRat 1 (by decide : (0 : ℤ) < 3)) PolyMem_nil)))
  · exact PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofRat 1 (by decide : (0 : ℤ) < 4))
      (PolyMem_cons (by simpa using IBox.mem_ofRat (-1) (by decide : (0 : ℤ) < 2))
      (PolyMem_cons (by simpa using IBox.mem_ofRat 1 (by decide : (0 : ℤ) < 4)) PolyMem_nil))))
  · exact PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofRat (-1) (by decide : (0 : ℤ) < 30))
      (PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofRat 1 (by decide : (0 : ℤ) < 3))
      (PolyMem_cons (by simpa using IBox.mem_ofRat (-1) (by decide : (0 : ℤ) < 2))
      (PolyMem_cons (by simpa using IBox.mem_ofRat 1 (by decide : (0 : ℤ) < 5)) PolyMem_nil)))))
  · exact PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofRat (-1) (by decide : (0 : ℤ) < 12))
      (PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofRat 5 (by decide : (0 : ℤ) < 12))
      (PolyMem_cons (by simpa using IBox.mem_ofRat (-1) (by decide : (0 : ℤ) < 2))
      (PolyMem_cons (by simpa using IBox.mem_ofRat 1 (by decide : (0 : ℤ) < 6)) PolyMem_nil))))))
  · exact PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofRat 1 (by decide : (0 : ℤ) < 42))
      (PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofRat (-1) (by decide : (0 : ℤ) < 6))
      (PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofRat 1 (by decide : (0 : ℤ) < 2))
      (PolyMem_cons (by simpa using IBox.mem_ofRat (-1) (by decide : (0 : ℤ) < 2))
      (PolyMem_cons (by simpa using IBox.mem_ofRat 1 (by decide : (0 : ℤ) < 7)) PolyMem_nil)))))))
  · exact PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofRat 1 (by decide : (0 : ℤ) < 12))
      (PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofRat (-7) (by decide : (0 : ℤ) < 24))
      (PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofRat 7 (by decide : (0 : ℤ) < 12))
      (PolyMem_cons (by simpa using IBox.mem_ofRat (-1) (by decide : (0 : ℤ) < 2))
      (PolyMem_cons (by simpa using IBox.mem_ofRat 1 (by decide : (0 : ℤ) < 8)) PolyMem_nil))))))))
  · exact PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofRat (-1) (by decide : (0 : ℤ) < 30))
      (PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofRat 2 (by decide : (0 : ℤ) < 9))
      (PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofRat (-7) (by decide : (0 : ℤ) < 15))
      (PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofRat 2 (by decide : (0 : ℤ) < 3))
      (PolyMem_cons (by simpa using IBox.mem_ofRat (-1) (by decide : (0 : ℤ) < 2))
      (PolyMem_cons (by simpa using IBox.mem_ofRat 1 (by decide : (0 : ℤ) < 9)) PolyMem_nil)))))))))
  · exact PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofRat (-3) (by decide : (0 : ℤ) < 20))
      (PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofRat 1 (by decide : (0 : ℤ) < 2))
      (PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofRat (-7) (by decide : (0 : ℤ) < 10))
      (PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofRat 3 (by decide : (0 : ℤ) < 4))
      (PolyMem_cons (by simpa using IBox.mem_ofRat (-1) (by decide : (0 : ℤ) < 2))
      (PolyMem_cons (by simpa using IBox.mem_ofRat 1 (by decide : (0 : ℤ) < 10)) PolyMem_nil))))))))))
  · exact PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofRat 5 (by decide : (0 : ℤ) < 66))
      (PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofRat (-1) (by decide : (0 : ℤ) < 2))
      (PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofInt 1)
      (PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofInt (-1))
      (PolyMem_cons (by simpa using IBox.mem_ofInt 0)
      (PolyMem_cons (by simpa using IBox.mem_ofRat 5 (by decide : (0 : ℤ) < 6))
      (PolyMem_cons (by simpa using IBox.mem_ofRat (-1) (by decide : (0 : ℤ) < 2))
      (PolyMem_cons (by simpa using IBox.mem_ofRat 1 (by decide : (0 : ℤ) < 11)) PolyMem_nil)))))))))))

/-- Certified `IBox` enclosure for `∑ r ∈ Finset.Ico a b, Real.exp ((7 / 20000) * r)` for `a ≤ b ≤ 98264`. -/
def geomSumPosBox (a b : ℕ) : IBox :=
  let eb := expHalve 16 (IBox.ofRat (7 * (b : ℤ)) 20000)
  let ea := expHalve 16 (IBox.ofRat (7 * (a : ℤ)) 20000)
  let e1 := IBox.expTiny (IBox.ofRat 7 20000)
  (eb.sub ea).divPos (e1.sub (IBox.ofInt 1))

lemma mem_geomSumPosBox {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 98264) :
    (geomSumPosBox a b).mem (∑ r ∈ Finset.Ico a b, Real.exp ((7 / 20000 : ℝ) * (r : ℝ))) := by
  set σ : ℝ := 7 / 20000
  have hσ_pos : 0 < σ := by dsimp [σ]; norm_num
  have hgeom : ∑ r ∈ Finset.Ico a b, Real.exp (σ * (r : ℝ)) =
      (Real.exp (σ * (b : ℝ)) - Real.exp (σ * (a : ℝ))) / (Real.exp σ - 1) := by
    have hpow : ∀ r : ℕ, Real.exp (σ * (r : ℝ)) = (Real.exp σ) ^ r := fun r => by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hne : Real.exp σ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr hσ_pos))
    have hmul : (∑ r ∈ Finset.Ico a b, (Real.exp σ) ^ r) * (Real.exp σ - 1) =
        (Real.exp σ) ^ b - (Real.exp σ) ^ a := by
      have hrange : ∀ n : ℕ, (∑ r ∈ Finset.range n, (Real.exp σ) ^ r) * (Real.exp σ - 1) =
          (Real.exp σ) ^ n - 1 := fun n => by
        induction n with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
      have hsplit : ∑ r ∈ Finset.Ico a b, (Real.exp σ) ^ r =
          (∑ r ∈ Finset.range b, (Real.exp σ) ^ r) - (∑ r ∈ Finset.range a, (Real.exp σ) ^ r) := by
        rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
          ← Finset.sum_Ico_consecutive _ (Nat.zero_le a) hab]; ring
      rw [hsplit, sub_mul, hrange b, hrange a]; ring
    have heq : ∑ r ∈ Finset.Ico a b, Real.exp (σ * (r : ℝ)) =
        ∑ r ∈ Finset.Ico a b, (Real.exp σ) ^ r := Finset.sum_congr rfl (fun r _ => hpow r)
    rw [heq, hpow b, hpow a, eq_div_iff hne]
    exact hmul
  rw [hgeom]
  have hsm : ∀ n : ℕ, n ≤ 98264 → |σ * (n : ℝ) / ((2 ^ 16 : ℕ) : ℝ)| ≤ 1 / 1000 := by
    intro n hn
    rw [abs_of_nonneg (by positivity)]
    have hnr : (n : ℝ) ≤ 98264 := by exact_mod_cast hn
    dsimp [σ]; norm_num; linarith only [hnr]
  have heb : (expHalve 16 (IBox.ofRat (7 * (b : ℤ)) 20000)).mem (Real.exp (σ * (b : ℝ))) := by
    have hrat := IBox.mem_ofRat (7 * (b : ℤ)) (by decide : (0 : ℤ) < 20000)
    have heq : ((7 * (b : ℤ) : ℤ) : ℝ) / (20000 : ℝ) = σ * (b : ℝ) := by dsimp [σ]; push_cast; ring
    rw [heq] at hrat
    exact mem_expHalve 16 hrat (hsm b hb)
  have hea : (expHalve 16 (IBox.ofRat (7 * (a : ℤ)) 20000)).mem (Real.exp (σ * (a : ℝ))) := by
    have hrat := IBox.mem_ofRat (7 * (a : ℤ)) (by decide : (0 : ℤ) < 20000)
    have heq : ((7 * (a : ℤ) : ℤ) : ℝ) / (20000 : ℝ) = σ * (a : ℝ) := by dsimp [σ]; push_cast; ring
    rw [heq] at hrat
    exact mem_expHalve 16 hrat (hsm a (le_trans hab hb))
  have he1 : (IBox.expTiny (IBox.ofRat 7 20000)).mem (Real.exp σ) := by
    have hrat := IBox.mem_ofRat 7 (by decide : (0 : ℤ) < 20000)
    have heq : ((7 : ℤ) : ℝ) / (20000 : ℝ) = σ := by dsimp [σ]; norm_num
    rw [heq] at hrat
    exact IBox.mem_expTiny hrat (by dsimp [σ]; norm_num)
  have hden : ((IBox.expTiny (IBox.ofRat 7 20000)).sub (IBox.ofInt 1)).mem (Real.exp σ - 1) :=
    IBox.mem_sub he1 (by simpa using IBox.mem_ofInt 1)
  have hden_pos : 0 < ((IBox.expTiny (IBox.ofRat 7 20000)).sub (IBox.ofInt 1)).lo := by decide
  exact IBox.mem_divPos (IBox.mem_sub heb hea) hden hden_pos

/-- Certified `CBox` for a radial polynomial DFT block `∑_{r ∈ [a, b)} g(r) * exp(σ r) * ω^{-mr}`
given `cs` enclosing a polynomial approximation to `g` on `[a, b)` with error `≤ errG / iScale`. -/
def evalRPolyDFTBox (a b rc W Nt m : ℕ) (sps : List ℤ) (errE : ℤ)
    (cs : List IBox) (errG : ℤ) : CBox :=
  let basis := (List.range cs.length).map (fun d => evalRBlockPowBox a b rc W d Nt m sps errE)
  let main := (cs.zip basis).foldl (fun acc p => acc.add (CBox.mulIBox p.1 p.2))
    (CBox.ofIBox (IBox.ofInt 0))
  let gsum := geomSumPosBox a b
  let radErr := ((IBox.mk 0 errG).mulFast gsum).hi
  main.widen radErr

theorem mem_evalRPolyDFTBox {a b rc W Nt P m : ℕ} (hab : a ≤ b) (hW : 0 < W) (hrc : rc ≤ 98264)
    (hb : b ≤ 98264) (hdist : ∀ r ∈ Finset.Ico a b, |(r : ℝ) - (rc : ℝ)| ≤ (W : ℝ))
    {cs : List IBox} {p : List ℝ} (hpm : PolyMem cs p) (hP : cs.length + Nt ≤ P + 1)
    {errE errG : ℤ} (herrG_nn : 0 ≤ errG)
    (herrE : ∀ d < cs.length,
      let w : ℂ := ((7 / 20000 : ℝ) : ℂ) + (-(2 * Real.pi * (m : ℝ) / (jM : ℝ)) : ℝ) * Complex.I
      Real.exp (w.re * (rc : ℝ)) * (∑ r ∈ Finset.Ico a b, |(((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d|) *
        ((‖w‖ * (W : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (W : ℝ))) ≤
      (errE : ℝ) / (iScale : ℝ))
    {g : ℕ → ℝ}
    (happrox : ∀ r ∈ Finset.Ico a b,
      |g r - evalPoly p (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤ (errG : ℝ) / (iScale : ℝ)) :
    (evalRPolyDFTBox a b rc W Nt m (shiftedPowSums a b rc P) errE cs errG).mem
      (∑ r ∈ Finset.Ico a b, ((g r : ℝ) : ℂ) *
        (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) := by
  set E : ℕ → ℂ := fun d =>
    ∑ r ∈ Finset.Ico a b, (((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) *
      (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))
  set S_poly : ℂ := ∑ r ∈ Finset.Ico a b,
    ((evalPoly p (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) : ℝ) : ℂ) *
      (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))
  have hS_poly_eq : S_poly = ∑ d : Fin p.length, ((p[d.val]'d.isLt : ℝ) : ℂ) * E d.val := by
    dsimp [S_poly, E]
    have h1 : ∀ r ∈ Finset.Ico a b,
        ((evalPoly p (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) : ℝ) : ℂ) *
          (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ))) =
        ∑ d : Fin p.length, ((p[d.val]'d.isLt : ℝ) : ℂ) *
          ((((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d.val : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) := by
      intro r _
      rw [evalPoly_eq_sum]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun d _ => by ring)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [← Finset.mul_sum]
  have hbasis_mem : ∀ d (hd : d < cs.length),
      (evalRBlockPowBox a b rc W d Nt m (shiftedPowSums a b rc P) errE).mem (E d) := fun d hd =>
    mem_evalRBlockPowBox hab hW hrc hdist (by omega) (herrE d hd)
  -- Show foldl over zip encloses S_poly
  have hfold : ∀ (k : ℕ) (hk : k ≤ cs.length),
      (((cs.zip ((List.range cs.length).map
        (fun d => evalRBlockPowBox a b rc W d Nt m (shiftedPowSums a b rc P) errE))).take k).foldl
        (fun acc q => acc.add (CBox.mulIBox q.1 q.2)) (CBox.ofIBox (IBox.ofInt 0))).mem
        (∑ d ∈ Finset.range k, ((p.getD d 0 : ℝ) : ℂ) * E d) := by
    intro k
    induction k with
    | zero =>
        intro _; simpa using CBox.mem_ofIBox (by simpa using IBox.mem_ofInt 0)
    | succ n ih =>
        intro hn
        set L := cs.zip ((List.range cs.length).map
          (fun d => evalRBlockPowBox a b rc W d Nt m (shiftedPowSums a b rc P) errE))
        have hLlen : L.length = cs.length := by simp [L]
        have hn_lt : n < L.length := by omega
        rw [List.take_succ_eq_append_getElem hn_lt, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Finset.sum_range_succ]
        have hprev := ih (by omega)
        have hget : L[n]'hn_lt = (cs[n]'(by omega),
            evalRBlockPowBox a b rc W n Nt m (shiftedPowSums a b rc P) errE) := by
          simp [L]
        rw [hget]
        have hc : (cs[n]'(by omega)).mem (p.getD n 0) := by
          have hpn : n < p.length := by rw [← hpm.1]; omega
          rw [List.getD_eq_getElem _ _ hpn]
          exact hpm.2 n (by omega)
        exact CBox.mem_add hprev (CBox.mem_mulIBox hc (hbasis_mem n (by omega)))
  have hmain_mem : (((cs.zip ((List.range cs.length).map
      (fun d => evalRBlockPowBox a b rc W d Nt m (shiftedPowSums a b rc P) errE))).foldl
      (fun acc q => acc.add (CBox.mulIBox q.1 q.2)) (CBox.ofIBox (IBox.ofInt 0)))).mem S_poly := by
    have hfull := hfold cs.length le_rfl
    have htake : (cs.zip ((List.range cs.length).map
        (fun d => evalRBlockPowBox a b rc W d Nt m (shiftedPowSums a b rc P) errE))).take cs.length =
        cs.zip ((List.range cs.length).map
        (fun d => evalRBlockPowBox a b rc W d Nt m (shiftedPowSums a b rc P) errE)) := by
      apply List.take_of_length_le; simp
    rw [htake] at hfull
    have hsum_eq : ∑ d ∈ Finset.range cs.length, ((p.getD d 0 : ℝ) : ℂ) * E d = S_poly := by
      rw [hS_poly_eq, hpm.1, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [List.getD_eq_getElem _ _ d.isLt]
    rwa [hsum_eq] at hfull
  -- Error bound between actual sum and S_poly
  set gsumR : ℝ := ∑ r ∈ Finset.Ico a b, Real.exp ((7 / 20000 : ℝ) * (r : ℝ))
  have hdiff : ‖(∑ r ∈ Finset.Ico a b, ((g r : ℝ) : ℂ) *
        (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) -
      S_poly‖ ≤ ((errG : ℝ) / (iScale : ℝ)) * gsumR := by
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ r ∈ Finset.Ico a b, (((g r : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ))) -
          ((evalPoly p (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ))))‖
        ≤ ∑ r ∈ Finset.Ico a b, ‖((g r - evalPoly p (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r _ => le_of_eq ?_))
          congr 1; push_cast; ring
      _ ≤ ∑ r ∈ Finset.Ico a b, ((errG : ℝ) / (iScale : ℝ)) * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) := by
          refine Finset.sum_le_sum (fun r hr => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul,
            Complex.norm_exp, norm_zpow, norm_rootOfUnity (by decide : 0 < jM), one_zpow, mul_one]
          have hre : (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)).re = (7 / 20000 : ℝ) * (r : ℝ) := by simp
          rw [hre]
          exact mul_le_mul_of_nonneg_right (happrox r hr) (Real.exp_nonneg _)
      _ = ((errG : ℝ) / (iScale : ℝ)) * gsumR := by rw [← Finset.mul_sum]
  have herr_mem : (IBox.mk 0 errG).mem ((errG : ℝ) / (iScale : ℝ)) := by
    have hisc : (0 : ℝ) < (iScale : ℝ) := by unfold iScale; positivity
    exact ⟨by simp; positivity, le_rfl⟩
  have hprod_mem := IBox.mem_mulFast herr_mem (mem_geomSumPosBox hab hb)
  exact CBox.mem_widen hmain_mem (hdiff.trans hprod_mem.2)

/-- Certified `IBox` upper bound on `∑ r ∈ Finset.Ico a b, |g r| * Real.exp ((7 / 20000) * r)`
from a polynomial approximation `cs` with error `≤ errG / iScale`. -/
def evalRPolyL1Box (a b : ℕ) (cs : List IBox) (errG : ℤ) : IBox :=
  let cSum : ℤ := (cs.map IBox.absHi).sum + errG
  (IBox.mk 0 cSum).mulFast (geomSumPosBox a b)

theorem mem_evalRPolyL1Box {a b rc W : ℕ} (hab : a ≤ b) (hW : 0 < W) (hb : b ≤ 98264)
    (hdist : ∀ r ∈ Finset.Ico a b, |(r : ℝ) - (rc : ℝ)| ≤ (W : ℝ))
    {cs : List IBox} {p : List ℝ} (hpm : PolyMem cs p)
    {errG : ℤ} (herrG_nn : 0 ≤ errG)
    {g : ℕ → ℝ}
    (happrox : ∀ r ∈ Finset.Ico a b,
      |g r - evalPoly p (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤ (errG : ℝ) / (iScale : ℝ)) :
    ∑ r ∈ Finset.Ico a b, |g r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤
      ((evalRPolyL1Box a b cs errG).hi : ℝ) / (iScale : ℝ) := by
  have hisc : (0 : ℝ) < (iScale : ℝ) := by unfold iScale; positivity
  set cSum : ℤ := (cs.map IBox.absHi).sum + errG
  have hg_le : ∀ r ∈ Finset.Ico a b, |g r| ≤ (cSum : ℝ) / (iScale : ℝ) := by
    intro r hr
    have hu : |((r : ℝ) - (rc : ℝ)) / (W : ℝ)| ≤ 1 := by
      have hWr : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
      rw [abs_div, abs_of_pos hWr, div_le_one hWr]; exact hdist r hr
    have hp_le : |evalPoly p (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤
        ((cs.map IBox.absHi).sum : ℝ) / (iScale : ℝ) := by
      have h1 := evalPoly_take_sub_abs_le (p := p) hu 0
      simp only [List.take_zero, List.drop_zero, evalPoly, sub_zero] at h1
      have h2 := polyTruncErrHi_ge hpm 0
      simp only [polyTruncErrHi, List.drop_zero] at h2
      exact h1.trans h2
    have htri : |g r| ≤ |g r - evalPoly p (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| +
        |evalPoly p (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| := by
      have := abs_add_le (g r - evalPoly p (((r : ℝ) - (rc : ℝ)) / (W : ℝ)))
        (evalPoly p (((r : ℝ) - (rc : ℝ)) / (W : ℝ)))
      simpa using this
    have hcSum : ((cs.map IBox.absHi).sum : ℝ) / (iScale : ℝ) + (errG : ℝ) / (iScale : ℝ) =
        (cSum : ℝ) / (iScale : ℝ) := by dsimp [cSum]; push_cast; ring
    linarith only [htri, happrox r hr, hp_le, hcSum]
  have hcSum_nn : 0 ≤ (cSum : ℝ) / (iScale : ℝ) := by
    have h0 : 0 ≤ ((cs.map IBox.absHi).sum : ℝ) / (iScale : ℝ) := by
      have h2 := polyTruncErrHi_ge hpm 0
      simp only [polyTruncErrHi, List.drop_zero] at h2
      have hnn : 0 ≤ (p.map (fun c => |c|)).sum := List.sum_nonneg (by intro x hx; simp at hx; rcases hx with ⟨c, _, rfl⟩; exact abs_nonneg c)
      exact hnn.trans h2
    have he : 0 ≤ (errG : ℝ) / (iScale : ℝ) := div_nonneg (by exact_mod_cast herrG_nn) hisc.le
    dsimp [cSum]; push_cast; rw [add_div]; linarith only [h0, he]
  have hsum_le : ∑ r ∈ Finset.Ico a b, |g r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤
      ((cSum : ℝ) / (iScale : ℝ)) * ∑ r ∈ Finset.Ico a b, Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun r hr => mul_le_mul_of_nonneg_right (hg_le r hr) (Real.exp_nonneg _))
  have hc_mem : (IBox.mk 0 cSum).mem ((cSum : ℝ) / (iScale : ℝ)) :=
    ⟨by simp [hcSum_nn], le_rfl⟩
  have hprod := IBox.mem_mulFast hc_mem (mem_geomSumPosBox hab hb)
  exact hsum_le.trans hprod.2

/-- Affine composition of a real polynomial `p` with `c0 + c1 * u`. -/
def polyComposeAffine (p : List ℝ) (c0 c1 : ℝ) : List ℝ :=
  p.foldr (fun a acc => polyAdd [a] (polyMul [c0, c1] acc)) []

lemma evalPoly_polyComposeAffine (p : List ℝ) (c0 c1 u : ℝ) :
    evalPoly (polyComposeAffine p c0 c1) u = evalPoly p (c0 + c1 * u) := by
  induction p with
  | nil => simp [polyComposeAffine, evalPoly]
  | cons a t ih =>
      simp only [polyComposeAffine, List.foldr_cons]
      rw [evalPoly_polyAdd, evalPoly_polyMul]
      have h1 : evalPoly [a] u = a := by simp [evalPoly]
      have h2 : evalPoly [c0, c1] u = c0 + c1 * u := by simp [evalPoly]; ring
      rw [h1, h2]
      simp only [polyComposeAffine] at ih
      rw [ih, evalPoly]

/-- `IBox` affine composition `pBox(c0 + c1 * u)`. -/
def polyComposeAffineBox (pBox : List IBox) (c0 c1 : IBox) : List IBox :=
  pBox.foldr (fun a acc => polyAddBox [a] (polyMulBox [c0, c1] acc)) []

lemma PolyMem_polyComposeAffineBox {pBox : List IBox} {p : List ℝ} (hm : PolyMem pBox p)
    {c0Box c1Box : IBox} {c0 c1 : ℝ} (hc0 : c0Box.mem c0) (hc1 : c1Box.mem c1) :
    PolyMem (polyComposeAffineBox pBox c0Box c1Box) (polyComposeAffine p c0 c1) := by
  induction pBox generalizing p with
  | nil =>
      rcases p with _ | ⟨a, t⟩
      · exact PolyMem_nil
      · exact absurd hm.1 (by simp)
  | cons aBox tBox ih =>
      rcases p with _ | ⟨a, t⟩
      · exact absurd hm.1 (by simp)
      · have ha : aBox.mem a := hm.2 0 (by simp)
        have htl : PolyMem tBox t :=
          ⟨by simpa using hm.1, fun i hi => hm.2 (i + 1) (by simpa using hi)⟩
        simp only [polyComposeAffineBox, polyComposeAffine, List.foldr_cons]
        refine PolyMem.add (PolyMem_cons ha PolyMem_nil) ?_
        exact PolyMem.mul (PolyMem_cons hc0 (PolyMem_cons hc1 PolyMem_nil)) (ih htl)

/-- Rescale `faulhaberPoly k` for `m = W * v` and divide by `W^k`:
`(1 / W^k) * faulhaberPoly k (W * v)` as a polynomial in `v`. -/
def faulhaberScaled (k W : ℕ) : List ℝ :=
  ((faulhaberPoly k).zipIdx).map (fun p => p.1 * ((W : ℝ) ^ p.2 / (W : ℝ) ^ k))

lemma evalPoly_faulhaberScaled {k W : ℕ} (hW : 0 < W) (v : ℝ) :
    evalPoly (faulhaberScaled k W) v =
      (1 / (W : ℝ) ^ k) * evalPoly (faulhaberPoly k) ((W : ℝ) * v) := by
  have hWr : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  have hWk : (W : ℝ) ^ k ≠ 0 := pow_ne_zero k hWr.ne'
  unfold faulhaberScaled
  rw [evalPoly_eq_sum, evalPoly_eq_sum, Finset.mul_sum]
  have hlen : ((faulhaberPoly k).zipIdx.map (fun p => p.1 * ((W : ℝ) ^ p.2 / (W : ℝ) ^ k))).length =
      (faulhaberPoly k).length := by simp
  refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
    (fun i j _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩) ?_
  intro i _
  simp only [List.getElem_map, List.getElem_zipIdx, zero_add]
  rw [mul_pow]; field_simp [hWk]

/-- `IBox` version of `faulhaberScaled k W`. -/
def faulhaberScaledBox (k W : ℕ) : List IBox :=
  ((faulhaberPolyBox k).zipIdx).map (fun p =>
    if k ≤ p.2 then p.1.mulFast (IBox.ofInt ((W : ℤ) ^ (p.2 - k)))
    else p.1.mulFast (IBox.ofRat 1 ((W : ℤ) ^ (k - p.2))))

lemma PolyMem_faulhaberScaledBox {k W : ℕ} (hk : k ≤ 10) (hW : 0 < W) :
    PolyMem (faulhaberScaledBox k W) (faulhaberScaled k W) := by
  have hWr : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  have hfp := PolyMem_faulhaberPolyBox hk
  refine ⟨by simp [faulhaberScaledBox, faulhaberScaled, hfp.1], fun i hi => ?_⟩
  have hi' : i < (faulhaberPolyBox k).length := by simpa [faulhaberScaledBox] using hi
  simp only [faulhaberScaledBox, faulhaberScaled, List.getElem_map, List.getElem_zipIdx, zero_add]
  have hci := hfp.2 i hi'
  by_cases hki : k ≤ i
  · simp only [hki, ↓reduceIte]
    have hpow : (IBox.ofInt ((W : ℤ) ^ (i - k))).mem ((W : ℝ) ^ i / (W : ℝ) ^ k) := by
      have h1 := IBox.mem_ofInt ((W : ℤ) ^ (i - k))
      have heq : (((W : ℤ) ^ (i - k) : ℤ) : ℝ) = (W : ℝ) ^ i / (W : ℝ) ^ k := by
        push_cast; rw [← pow_sub₀ (W : ℝ) hWr.ne' hki]
      rwa [heq] at h1
    exact IBox.mem_mulFast hci hpow
  · simp only [hki, ↓reduceIte]
    have hpos : (0 : ℤ) < (W : ℤ) ^ (k - i) := pow_pos (Int.natCast_pos.mpr hW) (k - i)
    have hpow : (IBox.ofRat 1 ((W : ℤ) ^ (k - i))).mem ((W : ℝ) ^ i / (W : ℝ) ^ k) := by
      have h1 := IBox.mem_ofRat 1 hpos
      have heq : ((1 : ℤ) : ℝ) / (((W : ℤ) ^ (k - i) : ℤ) : ℝ) = (W : ℝ) ^ i / (W : ℝ) ^ k := by
        push_cast
        have hik : i ≤ k := by omega
        have hsub : (W : ℝ) ^ k = (W : ℝ) ^ i * (W : ℝ) ^ (k - i) := by
          rw [← pow_add, Nat.add_sub_of_le hik]
        rw [hsub]
        have hwi : (W : ℝ) ^ i ≠ 0 := pow_ne_zero i hWr.ne'
        have hwk : (W : ℝ) ^ (k - i) ≠ 0 := pow_ne_zero (k - i) hWr.ne'
        field_simp [hwi, hwk]
      rwa [heq] at h1
    exact IBox.mem_mulFast hci hpow

/-- Integrate a degree-`≤ 10` polynomial `cs` on `[N₀, N₁)` (`W = N₁ - N₀`) into a degree-`≤ 11`
prefix-sum polynomial in `v = (N - N₀) / W`, starting from constant `mp0`. -/
def prefixIntegratePoly (mp0 : ℝ) (W : ℕ) (cs : List ℝ) : List ℝ :=
  (List.range cs.length).foldl
    (fun acc k => polyAdd acc (polyScale (cs.getD k 0) (faulhaberScaled k W)))
    [mp0]

lemma evalPoly_prefixIntegratePoly {W : ℕ} (hW : 0 < W) (mp0 : ℝ) (cs : List ℝ) (v : ℝ) :
    evalPoly (prefixIntegratePoly mp0 W cs) v =
      mp0 + ∑ k : Fin cs.length,
        ((cs[k.val]'k.isLt) / (W : ℝ) ^ k.val) *
          evalPoly (faulhaberPoly k.val) ((W : ℝ) * v) := by
  have haux : ∀ n (hn : n ≤ cs.length),
      evalPoly ((List.range n).foldl
        (fun acc k => polyAdd acc (polyScale (cs.getD k 0) (faulhaberScaled k W))) [mp0]) v =
      mp0 + ∑ k ∈ Finset.range n,
        ((cs.getD k 0) / (W : ℝ) ^ k) * evalPoly (faulhaberPoly k) ((W : ℝ) * v) := by
    intro n
    induction n with
    | zero => intro _; simp [evalPoly]
    | succ m ih =>
        intro hm
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          evalPoly_polyAdd, evalPoly_polyScale, evalPoly_faulhaberScaled hW, ih (by omega),
          Finset.sum_range_succ]
        ring
  unfold prefixIntegratePoly
  rw [haux cs.length le_rfl, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [List.getD_eq_getElem _ _ k.isLt]

/-- `IBox` version of `prefixIntegratePoly`. -/
def prefixIntegratePolyBox (mp0Box : IBox) (W : ℕ) (csBox : List IBox) : List IBox :=
  (List.range csBox.length).foldl
    (fun acc k => polyAddBox acc (polyScaleBox (csBox.getD k (IBox.ofInt 0)) (faulhaberScaledBox k W)))
    [mp0Box]

lemma PolyMem_prefixIntegratePolyBox {mp0Box : IBox} {mp0 : ℝ} (hmp0 : mp0Box.mem mp0)
    {W : ℕ} (hW : 0 < W) {csBox : List IBox} {cs : List ℝ} (hcs : PolyMem csBox cs)
    (hlen : csBox.length ≤ 11) :
    PolyMem (prefixIntegratePolyBox mp0Box W csBox) (prefixIntegratePoly mp0 W cs) := by
  have haux : ∀ n (hn : n ≤ csBox.length),
      PolyMem ((List.range n).foldl
        (fun acc k => polyAddBox acc (polyScaleBox (csBox.getD k (IBox.ofInt 0)) (faulhaberScaledBox k W)))
        [mp0Box])
        ((List.range n).foldl
        (fun acc k => polyAdd acc (polyScale (cs.getD k 0) (faulhaberScaled k W))) [mp0]) := by
    intro n
    induction n with
    | zero => intro _; exact PolyMem_cons hmp0 PolyMem_nil
    | succ m ih =>
        intro hm
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
        refine PolyMem.add (ih (by omega)) (PolyMem.scale ?_ (PolyMem_faulhaberScaledBox (by omega) hW))
        have hm1 : m < csBox.length := by omega
        have hm2 : m < cs.length := by rw [← hcs.1]; exact hm1
        rw [List.getD_eq_getElem _ _ hm1, List.getD_eq_getElem _ _ hm2]
        exact hcs.2 m hm1
  unfold prefixIntegratePolyBox prefixIntegratePoly
  rw [← hcs.1]
  exact haux csBox.length le_rfl

/-- Master soundness lemma: if `g(N₀ + t)` is approximated on `t ∈ [0, N₁ - N₀)` by `evalPoly cs (t / W)`
with `cs.length ≤ 11` and error `err`, then `∑_{j < N} g j` is approximated on `N ∈ [N₀, N₁]` by
`evalPoly (prefixIntegratePoly (∑_{j < N₀} g j) W cs) ((N - N₀) / W)` with error `(N₁ - N₀) * err`. -/
theorem prefix_sum_poly_mem {N₀ N₁ : ℕ} (hN : N₀ < N₁)
    (g : ℕ → ℝ) (cs : List ℝ) (hlen : cs.length ≤ 11) {err : ℝ} (herr : 0 ≤ err)
    (happrox : ∀ t ∈ Finset.range (N₁ - N₀),
      |g (N₀ + t) - evalPoly cs ((t : ℝ) / ((N₁ - N₀ : ℕ) : ℝ))| ≤ err)
    {N : ℕ} (hN0 : N₀ ≤ N) (hN1 : N ≤ N₁) :
    |(∑ j ∈ Finset.range N, g j) -
      evalPoly (prefixIntegratePoly (∑ j ∈ Finset.range N₀, g j) (N₁ - N₀) cs)
        (((N - N₀ : ℕ) : ℝ) / ((N₁ - N₀ : ℕ) : ℝ))| ≤
      ((N₁ - N₀ : ℕ) : ℝ) * err := by
  have hW : 0 < N₁ - N₀ := by omega
  have hWr : ((N₁ - N₀ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := prefix_sum_poly_approx hW g cs hlen happrox hN0 hN1
  rw [evalPoly_prefixIntegratePoly hW]
  have hmul : ((N₁ - N₀ : ℕ) : ℝ) * (((N - N₀ : ℕ) : ℝ) / ((N₁ - N₀ : ℕ) : ℝ)) =
      ((N - N₀ : ℕ) : ℝ) := by field_simp [hWr]
  rw [hmul]
  have hle : ((N - N₀ : ℕ) : ℝ) * err ≤ ((N₁ - N₀ : ℕ) : ℝ) * err :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) herr
  exact h1.trans hle

/-- Master `IBox` endpoint propagation: given `mp0Box` enclosing `∑_{j < N₀} g j`, `csBox` enclosing `cs`
with `csBox.length ≤ 11` and `errHi` bounding `(N₁ - N₀) * err`, returns a certified `IBox` enclosing
`∑_{j < N₁} g j`. -/
def prefixStepEndBox (mp0Box : IBox) (W : ℕ) (csBox : List IBox) (errHi : ℤ) : IBox :=
  (evalPolyBox (prefixIntegratePolyBox mp0Box W csBox) (IBox.ofInt 1)).widen errHi

theorem mem_prefixStepEndBox {N₀ N₁ : ℕ} (hN : N₀ < N₁)
    (g : ℕ → ℝ) {mp0Box : IBox} (hmp0 : mp0Box.mem (∑ j ∈ Finset.range N₀, g j))
    {csBox : List IBox} {cs : List ℝ} (hcs : PolyMem csBox cs) (hlen : csBox.length ≤ 11)
    {err : ℝ} (herr : 0 ≤ err)
    (happrox : ∀ t ∈ Finset.range (N₁ - N₀),
      |g (N₀ + t) - evalPoly cs ((t : ℝ) / ((N₁ - N₀ : ℕ) : ℝ))| ≤ err)
    {errHi : ℤ} (herrHi : ((N₁ - N₀ : ℕ) : ℝ) * err ≤ (errHi : ℝ) / (iScale : ℝ)) :
    (prefixStepEndBox mp0Box (N₁ - N₀) csBox errHi).mem (∑ j ∈ Finset.range N₁, g j) := by
  have hW : 0 < N₁ - N₀ := by omega
  have hWr : ((N₁ - N₀ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcs_len : cs.length ≤ 11 := by rw [← hcs.1]; exact hlen
  have h1 := prefix_sum_poly_mem hN g cs hcs_len herr happrox (le_of_lt hN) le_rfl
  rw [div_self hWr] at h1
  have hpm := PolyMem_prefixIntegratePolyBox hmp0 hW hcs hlen
  have hev := mem_evalPolyBox hpm (by simpa using IBox.mem_ofInt 1)
  have hdiff : |(∑ j ∈ Finset.range N₁, g j) -
      evalPoly (prefixIntegratePoly (∑ j ∈ Finset.range N₀, g j) (N₁ - N₀) cs) 1| ≤
      (errHi : ℝ) / (iScale : ℝ) := h1.trans herrHi
  exact IBox.mem_widen hev hdiff

/-- Combine `shellKernelCoeff s a q` with polynomial approximations to `margPref C_sh q (B_sh - r)` and
`margPref C_sh q (A_sh - r)` on `r ∈ [a, b)` into a polynomial approximation for
`trialShellKernel C_sh A_sh B_sh s r / 10^10`. -/
def shellKernelPolyReal (s : Fin 11) (rc W : ℕ)
    (mpDiffPolys : ℕ → List ℝ) : List ℝ :=
  (List.range 7).foldl (fun acc a =>
    let uPoly : List ℝ := [((rc : ℝ) * (trialMesh : ℝ)), ((W : ℝ) * (trialMesh : ℝ))]
    let uPow : List ℝ := (List.range a).foldl (fun p _ => polyMul p uPoly) [1]
    let qSum : List ℝ := (List.range 13).foldl (fun qacc q =>
      polyAdd qacc (polyScale ((shellKernelCoeff s a q : ℝ) / (10000000000 : ℝ)) (mpDiffPolys q))) []
    polyAdd acc (polyMul uPow qSum)) []

lemma evalPoly_pow_foldl (uPoly : List ℝ) (a : ℕ) (u : ℝ) :
    evalPoly ((List.range a).foldl (fun p _ => polyMul p uPoly) [1]) u = (evalPoly uPoly u) ^ a := by
  induction a with
  | zero => simp [evalPoly]
  | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        evalPoly_polyMul, ih, pow_succ]

lemma evalPoly_shellKernelPolyReal (s : Fin 11) (rc W : ℕ)
    (mpDiffPolys : ℕ → List ℝ) (u : ℝ) :
    evalPoly (shellKernelPolyReal s rc W mpDiffPolys) u =
      ∑ a ∈ Finset.range 7, (((rc : ℝ) * (trialMesh : ℝ) + (W : ℝ) * (trialMesh : ℝ) * u) ^ a) *
        ∑ q ∈ Finset.range 13, ((shellKernelCoeff s a q : ℝ) / (10000000000 : ℝ)) *
          evalPoly (mpDiffPolys q) u := by
  have hq : ∀ (a : ℕ) (n : ℕ),
      evalPoly ((List.range n).foldl (fun qacc q =>
        polyAdd qacc (polyScale ((shellKernelCoeff s a q : ℝ) / (10000000000 : ℝ)) (mpDiffPolys q))) []) u =
      ∑ q ∈ Finset.range n, ((shellKernelCoeff s a q : ℝ) / (10000000000 : ℝ)) *
        evalPoly (mpDiffPolys q) u := by
    intro a n
    induction n with
    | zero => simp [evalPoly]
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          evalPoly_polyAdd, evalPoly_polyScale, ih, Finset.sum_range_succ]
  have ha : ∀ n : ℕ,
      evalPoly ((List.range n).foldl (fun acc a =>
        let uPoly : List ℝ := [((rc : ℝ) * (trialMesh : ℝ)), ((W : ℝ) * (trialMesh : ℝ))]
        let uPow : List ℝ := (List.range a).foldl (fun p _ => polyMul p uPoly) [1]
        let qSum : List ℝ := (List.range 13).foldl (fun qacc q =>
          polyAdd qacc (polyScale ((shellKernelCoeff s a q : ℝ) / (10000000000 : ℝ)) (mpDiffPolys q))) []
        polyAdd acc (polyMul uPow qSum)) []) u =
      ∑ a ∈ Finset.range n, (((rc : ℝ) * (trialMesh : ℝ) + (W : ℝ) * (trialMesh : ℝ) * u) ^ a) *
        ∑ q ∈ Finset.range 13, ((shellKernelCoeff s a q : ℝ) / (10000000000 : ℝ)) *
          evalPoly (mpDiffPolys q) u := by
    intro n
    induction n with
    | zero => simp [evalPoly]
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only
        rw [evalPoly_polyAdd, evalPoly_polyMul, evalPoly_pow_foldl, hq, ih, Finset.sum_range_succ]
        have hu : evalPoly [((rc : ℝ) * (trialMesh : ℝ)), ((W : ℝ) * (trialMesh : ℝ))] u =
            (rc : ℝ) * (trialMesh : ℝ) + (W : ℝ) * (trialMesh : ℝ) * u := by simp [evalPoly]; ring
        rw [hu]
  exact ha 7

/-- `IBox` version of `shellKernelPolyReal`. -/
def shellKernelPolyBox (s : Fin 11) (rc W : ℕ)
    (mpDiffPolyBoxes : ℕ → List IBox) : List IBox :=
  let uPoly : List IBox :=
    [IBox.ofRat ((rc : ℤ) * 2742997) 258046918656,
     IBox.ofRat ((W : ℤ) * 2742997) 258046918656]
  (List.range 7).foldl (fun acc a =>
    let uPow : List IBox := (List.range a).foldl (fun p _ => polyMulBox p uPoly) [IBox.ofInt 1]
    let qSum : List IBox := (List.range 13).foldl (fun qacc q =>
      polyAddBox qacc (polyScaleBox (IBox.ofRat (shellKernelCoeff s a q) 10000000000) (mpDiffPolyBoxes q))) []
    polyAddBox acc (polyMulBox uPow qSum)) []

lemma PolyMem_shellKernelPolyBox (s : Fin 11) (rc W : ℕ)
    {mpDiffPolyBoxes : ℕ → List IBox} {mpDiffPolys : ℕ → List ℝ}
    (hmp : ∀ q < 13, PolyMem (mpDiffPolyBoxes q) (mpDiffPolys q)) :
    PolyMem (shellKernelPolyBox s rc W mpDiffPolyBoxes) (shellKernelPolyReal s rc W mpDiffPolys) := by
  have hu0 : (IBox.ofRat ((rc : ℤ) * 2742997) 258046918656).mem ((rc : ℝ) * (trialMesh : ℝ)) := by
    have h1 := IBox.mem_ofRat ((rc : ℤ) * 2742997) (by decide : (0 : ℤ) < 258046918656)
    have heq : (((rc : ℤ) * 2742997 : ℤ) : ℝ) / (258046918656 : ℝ) = (rc : ℝ) * (trialMesh : ℝ) := by
      unfold trialMesh; push_cast; ring
    rwa [heq] at h1
  have hu1 : (IBox.ofRat ((W : ℤ) * 2742997) 258046918656).mem ((W : ℝ) * (trialMesh : ℝ)) := by
    have h1 := IBox.mem_ofRat ((W : ℤ) * 2742997) (by decide : (0 : ℤ) < 258046918656)
    have heq : (((W : ℤ) * 2742997 : ℤ) : ℝ) / (258046918656 : ℝ) = (W : ℝ) * (trialMesh : ℝ) := by
      unfold trialMesh; push_cast; ring
    rwa [heq] at h1
  have huPoly : PolyMem [IBox.ofRat ((rc : ℤ) * 2742997) 258046918656,
      IBox.ofRat ((W : ℤ) * 2742997) 258046918656]
      [((rc : ℝ) * (trialMesh : ℝ)), ((W : ℝ) * (trialMesh : ℝ))] :=
    PolyMem_cons hu0 (PolyMem_cons hu1 PolyMem_nil)
  have hpow : ∀ a : ℕ, PolyMem
      ((List.range a).foldl (fun p _ => polyMulBox p [IBox.ofRat ((rc : ℤ) * 2742997) 258046918656,
        IBox.ofRat ((W : ℤ) * 2742997) 258046918656]) [IBox.ofInt 1])
      ((List.range a).foldl (fun p _ => polyMul p [((rc : ℝ) * (trialMesh : ℝ)),
        ((W : ℝ) * (trialMesh : ℝ))]) [1]) := by
    intro a; induction a with
    | zero => exact PolyMem_cons (by simpa using IBox.mem_ofInt 1) PolyMem_nil
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact PolyMem.mul ih huPoly
  have hq : ∀ (a : ℕ) (n : ℕ), n ≤ 13 → PolyMem
      ((List.range n).foldl (fun qacc q =>
        polyAddBox qacc (polyScaleBox (IBox.ofRat (shellKernelCoeff s a q) 10000000000) (mpDiffPolyBoxes q))) [])
      ((List.range n).foldl (fun qacc q =>
        polyAdd qacc (polyScale ((shellKernelCoeff s a q : ℝ) / (10000000000 : ℝ)) (mpDiffPolys q))) []) := by
    intro a n
    induction n with
    | zero => intro _; exact PolyMem_nil
    | succ k ih =>
        intro hk
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
        refine PolyMem.add (ih (by omega)) (PolyMem.scale ?_ (hmp k (by omega)))
        simpa using IBox.mem_ofRat (shellKernelCoeff s a k) (by decide : (0 : ℤ) < 10000000000)
  have ha : ∀ n : ℕ, PolyMem
      ((List.range n).foldl (fun acc a =>
        let uPoly : List IBox := [IBox.ofRat ((rc : ℤ) * 2742997) 258046918656,
          IBox.ofRat ((W : ℤ) * 2742997) 258046918656]
        let uPow : List IBox := (List.range a).foldl (fun p _ => polyMulBox p uPoly) [IBox.ofInt 1]
        let qSum : List IBox := (List.range 13).foldl (fun qacc q =>
          polyAddBox qacc (polyScaleBox (IBox.ofRat (shellKernelCoeff s a q) 10000000000) (mpDiffPolyBoxes q))) []
        polyAddBox acc (polyMulBox uPow qSum)) [])
      ((List.range n).foldl (fun acc a =>
        let uPoly : List ℝ := [((rc : ℝ) * (trialMesh : ℝ)), ((W : ℝ) * (trialMesh : ℝ))]
        let uPow : List ℝ := (List.range a).foldl (fun p _ => polyMul p uPoly) [1]
        let qSum : List ℝ := (List.range 13).foldl (fun qacc q =>
          polyAdd qacc (polyScale ((shellKernelCoeff s a q : ℝ) / (10000000000 : ℝ)) (mpDiffPolys q))) []
        polyAdd acc (polyMul uPow qSum)) []) := by
    intro n; induction n with
    | zero => exact PolyMem_nil
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact PolyMem.add ih (PolyMem.mul (hpow k) (hq k 13 le_rfl))
  exact ha 7

/-- Approximation bound for `trialShellKernel C_sh A_sh B_sh s r / 10^10` by `shellKernelPolyReal`
on `r ∈ [a, b)`. -/
theorem trialShellKernel_poly_approx {C_sh A_sh B_sh a b rc W : ℕ}
    (hAB : A_sh ≤ B_sh) (hB : B_sh ≤ 98264) (hW : 0 < W)
    (s : Fin 11) (mpDiffPolys : ℕ → List ℝ) {errQ : ℕ → ℝ}
    (hmp : ∀ q < 13, ∀ r ∈ Finset.Ico a b,
      |(margPref C_sh q (B_sh - r) - margPref C_sh q (A_sh - r)) -
        evalPoly (mpDiffPolys q) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤ errQ q)
    {r : ℕ} (hr : r ∈ Finset.Ico a b) :
    |trialShellKernel C_sh A_sh B_sh s r / (10000000000 : ℝ) -
      evalPoly (shellKernelPolyReal s rc W mpDiffPolys) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤
      ∑ k ∈ Finset.range 7, ((b : ℝ) * (trialMesh : ℝ)) ^ k *
        ∑ q ∈ Finset.range 13, (|((shellKernelCoeff s k q : ℝ))| / (10000000000 : ℝ)) * errQ q := by
  have hWr : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrad : radialU r - (trialMesh : ℝ) / 2 =
      (rc : ℝ) * (trialMesh : ℝ) + (W : ℝ) * (trialMesh : ℝ) * (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) := by
    unfold radialU; field_simp [hWr]; ring
  have hrad_nn : 0 ≤ (r : ℝ) * (trialMesh : ℝ) := mul_nonneg (Nat.cast_nonneg r) trialMesh_pos.le
  have hrad_eq : radialU r - (trialMesh : ℝ) / 2 = (r : ℝ) * (trialMesh : ℝ) := by
    unfold radialU; ring
  have hrad_le : (r : ℝ) * (trialMesh : ℝ) ≤ (b : ℝ) * (trialMesh : ℝ) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_lt (Finset.mem_Ico.mp hr).2)) trialMesh_pos.le
  rw [trialShellKernel_eq_prefix hAB hB s r, evalPoly_shellKernelPolyReal, ← hrad,
    Finset.sum_div, ← Finset.sum_sub_distrib]
  calc |∑ k ∈ Finset.range 7,
          ((radialU r - (trialMesh : ℝ) / 2) ^ k *
            (∑ q ∈ Finset.range 13, (shellKernelCoeff s k q : ℝ) *
              (margPref C_sh q (B_sh - r) - margPref C_sh q (A_sh - r))) / (10000000000 : ℝ) -
           (radialU r - (trialMesh : ℝ) / 2) ^ k *
            ∑ q ∈ Finset.range 13, ((shellKernelCoeff s k q : ℝ) / (10000000000 : ℝ)) *
              evalPoly (mpDiffPolys q) (((r : ℝ) - (rc : ℝ)) / (W : ℝ)))|
      ≤ ∑ k ∈ Finset.range 7,
          |(radialU r - (trialMesh : ℝ) / 2) ^ k *
            ∑ q ∈ Finset.range 13, ((shellKernelCoeff s k q : ℝ) / (10000000000 : ℝ)) *
              ((margPref C_sh q (B_sh - r) - margPref C_sh q (A_sh - r)) -
                evalPoly (mpDiffPolys q) (((r : ℝ) - (rc : ℝ)) / (W : ℝ)))| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _ => le_of_eq ?_))
        congr 1
        rw [mul_div_assoc, Finset.sum_div, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl (fun q _ => by ring)
    _ ≤ ∑ k ∈ Finset.range 7, ((b : ℝ) * (trialMesh : ℝ)) ^ k *
          ∑ q ∈ Finset.range 13, (|((shellKernelCoeff s k q : ℝ))| / (10000000000 : ℝ)) * errQ q := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        rw [abs_mul, hrad_eq, abs_of_nonneg (pow_nonneg hrad_nn k)]
        refine mul_le_mul (pow_le_pow_left₀ hrad_nn hrad_le k) ?_ (abs_nonneg _)
          (pow_nonneg (mul_nonneg (Nat.cast_nonneg b) trialMesh_pos.le) k)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun q hq => ?_))
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10000000000)]
        exact mul_le_mul_of_nonneg_left (hmp q (Finset.mem_range.mp hq) r hr) (by positivity)

end TrialJCertShells

end PrimeGap186
