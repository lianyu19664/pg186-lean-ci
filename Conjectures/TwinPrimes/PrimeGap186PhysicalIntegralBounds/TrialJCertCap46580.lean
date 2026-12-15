import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap46580RChk

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186 Complex

private lemma cap46580PeMain_mem :
    ∀ pair ∈ cap46580PeMain, pair.1 < 112 ∧ ∀ e < 13,
      (pair.2.getD e (CBox.ofIBox (IBox.ofInt 0))).mem
        (((10 : ℝ) ^ e : ℂ) * shellGenPolyN 98264 (fun j => 8 * normWeight 46580 j) e
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1)) := by
  intro pair hp
  rcases List.mem_append.mp hp with hA | hB
  · exact cap46580PeMainA_mem pair hA
  · exact cap46580PeMainB_mem pair hB

private lemma cap46580PeMain_idx : cap46580PeMain.map Prod.fst = List.range 104 := by decide +kernel

private noncomputable def cap46580MaskVal : ℕ → ℝ
  | 0 => 1 | 1 => jAlphaPlus | 2 => -jC2 | 3 => jC1 | _ => jC0

private lemma cap46580Mask_mem (id : ℕ) : (cap46580MaskBox id).mem (cap46580MaskVal id) := by
  match id with
  | 0 => exact mem_maskOneBox
  | 1 => exact mem_maskAlphaPlusBox
  | 2 => exact mem_maskNegC2Box
  | 3 => exact mem_maskC1Box
  | _ + 4 => exact mem_maskC0Box

private lemma cap46580Mask_eq (id a b : ℕ)
    (h : (id = 0 ∧ b ≤ 84931) ∨ (id = 1 ∧ 84931 ≤ a ∧ b ≤ 85162) ∨ (id = 2 ∧ 85162 ≤ a ∧ b ≤ 98264)) :
    ∀ r ∈ Finset.Ico a b, jMainMask r = cap46580MaskVal id := by
  intro r hr; rw [Finset.mem_Ico] at hr
  rcases h with ⟨rfl, hb⟩ | ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩
  · unfold jMainMask cap46580MaskVal; simp [show r < 84931 by omega]
  · unfold jMainMask cap46580MaskVal; simp [show ¬ r < 84931 by omega, show r < 85162 by omega]
  · unfold jMainMask cap46580MaskVal; simp [show ¬ r < 84931 by omega, show ¬ r < 85162 by omega, show r < 98264 by omega]

private def cap46580Mid1List : List ℤ := [5860024918605303, 4846706880256627, 4012431966854305, 3324891249215240, 2757726654518875, 2289413728504886, 1902357235292648, 1582158992991377, 1317025128443796, 1097285441097145, 915002896799141, 763657207238474, 637886650507544, 533277992224978, 446195327717578, 373640306126348, 313138107253852, 262644261731205, 220468256797090, 185211011593052, 155713641717409, 131015330425051, 110318856020159, 92962165535167, 78394986416373, 66159576120156, 55874848765375, 47223268627636, 39940058360704, 33804250402676, 28631290703099, 24266919773969, 20582095960246, 17468793165726, 14836511206492, 12609374137900]
private def cap46580Mid1Bound (m : ℕ) : ℤ := cap46580Mid1List.getD (m - 104) 0

private lemma cap46580Mid1_chk_0 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap46580RBd32 (evalCapPeMidFull140 (104 + (0 + j)) cap46580TailBlocks)).hi ≤ cap46580Mid1Bound (104 + (0 + j)))) = true := by decide +kernel
private lemma cap46580Mid1_chk_1 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap46580RBd32 (evalCapPeMidFull140 (104 + (2 + j)) cap46580TailBlocks)).hi ≤ cap46580Mid1Bound (104 + (2 + j)))) = true := by decide +kernel
private lemma cap46580Mid1_chk_2 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap46580RBd32 (evalCapPeMidFull140 (104 + (4 + j)) cap46580TailBlocks)).hi ≤ cap46580Mid1Bound (104 + (4 + j)))) = true := by decide +kernel
private lemma cap46580Mid1_chk_3 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap46580RBd32 (evalCapPeMidFull140 (104 + (6 + j)) cap46580TailBlocks)).hi ≤ cap46580Mid1Bound (104 + (6 + j)))) = true := by decide +kernel
private lemma cap46580Mid1_chk_4 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap46580RBd32 (evalCapPeMidFull140 (104 + (8 + j)) cap46580TailBlocks)).hi ≤ cap46580Mid1Bound (104 + (8 + j)))) = true := by decide +kernel
private lemma cap46580Mid1_chk_5 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap46580RBd32 (evalCapPeMidFull140 (104 + (10 + j)) cap46580TailBlocks)).hi ≤ cap46580Mid1Bound (104 + (10 + j)))) = true := by decide +kernel
private lemma cap46580Mid1_chk_6 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap46580RBd32 (evalCapPeMidFull140 (104 + (12 + j)) cap46580TailBlocks)).hi ≤ cap46580Mid1Bound (104 + (12 + j)))) = true := by decide +kernel
private lemma cap46580Mid1_chk_7 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap46580RBd32 (evalCapPeMidFull140 (104 + (14 + j)) cap46580TailBlocks)).hi ≤ cap46580Mid1Bound (104 + (14 + j)))) = true := by decide +kernel
private lemma cap46580Mid1_chk_8 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap46580RBd32 (evalCapPeMidFull140 (104 + (16 + j)) cap46580TailBlocks)).hi ≤ cap46580Mid1Bound (104 + (16 + j)))) = true := by decide +kernel
private lemma cap46580Mid1_chk_9 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap46580RBd32 (evalCapPeMidFull140 (104 + (18 + j)) cap46580TailBlocks)).hi ≤ cap46580Mid1Bound (104 + (18 + j)))) = true := by decide +kernel
private lemma cap46580Mid1_chk_10 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap46580RBd32 (evalCapPeMidFull140 (104 + (20 + j)) cap46580TailBlocks)).hi ≤ cap46580Mid1Bound (104 + (20 + j)))) = true := by decide +kernel
private lemma cap46580Mid1_chk_11 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap46580RBd32 (evalCapPeMidFull140 (104 + (22 + j)) cap46580TailBlocks)).hi ≤ cap46580Mid1Bound (104 + (22 + j)))) = true := by decide +kernel
private lemma cap46580Mid1_chk_12 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap46580RBd32 (evalCapPeMidFull140 (104 + (24 + j)) cap46580TailBlocks)).hi ≤ cap46580Mid1Bound (104 + (24 + j)))) = true := by decide +kernel
private lemma cap46580Mid1_chk_13 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap46580RBd32 (evalCapPeMidFull140 (104 + (26 + j)) cap46580TailBlocks)).hi ≤ cap46580Mid1Bound (104 + (26 + j)))) = true := by decide +kernel
private lemma cap46580Mid1_chk_14 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap46580RBd32 (evalCapPeMidFull140 (104 + (28 + j)) cap46580TailBlocks)).hi ≤ cap46580Mid1Bound (104 + (28 + j)))) = true := by decide +kernel
private lemma cap46580Mid1_chk_15 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap46580RBd32 (evalCapPeMidFull140 (104 + (30 + j)) cap46580TailBlocks)).hi ≤ cap46580Mid1Bound (104 + (30 + j)))) = true := by decide +kernel
private lemma cap46580Mid1_chk_16 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap46580RBd32 (evalCapPeMidFull140 (104 + (32 + j)) cap46580TailBlocks)).hi ≤ cap46580Mid1Bound (104 + (32 + j)))) = true := by decide +kernel
private lemma cap46580Mid1_chk_17 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap46580RBd32 (evalCapPeMidFull140 (104 + (34 + j)) cap46580TailBlocks)).hi ≤ cap46580Mid1Bound (104 + (34 + j)))) = true := by decide +kernel

private lemma cap46580Mid1_all_ok : ∀ m ∈ Finset.Ico 104 140, (evalMid1TermBoxMid cap46580RBd32 (evalCapPeMidFull140 m cap46580TailBlocks)).hi ≤ cap46580Mid1Bound m := by
  intro m hm; rw [Finset.mem_Ico] at hm
  set i := m - 104
  have hmi : 104 + i = m := by omega
  rw [← hmi]
  by_cases h_0_18 : i < 18
  · by_cases h_0_9 : i < 8
    · by_cases h_0_4 : i < 4
      · by_cases h_0_2 : i < 2
        · have h := of_decide_eq_true (List.all_eq_true.mp cap46580Mid1_chk_0 (i - 0) (List.mem_range.mpr (by omega)))
          rwa [show 0 + (i - 0) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap46580Mid1_chk_1 (i - 2) (List.mem_range.mpr (by omega)))
          rwa [show 2 + (i - 2) = i by omega] at h
      · by_cases h_2_4 : i < 6
        · have h := of_decide_eq_true (List.all_eq_true.mp cap46580Mid1_chk_2 (i - 4) (List.mem_range.mpr (by omega)))
          rwa [show 4 + (i - 4) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap46580Mid1_chk_3 (i - 6) (List.mem_range.mpr (by omega)))
          rwa [show 6 + (i - 6) = i by omega] at h
    · by_cases h_4_9 : i < 12
      · by_cases h_4_6 : i < 10
        · have h := of_decide_eq_true (List.all_eq_true.mp cap46580Mid1_chk_4 (i - 8) (List.mem_range.mpr (by omega)))
          rwa [show 8 + (i - 8) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap46580Mid1_chk_5 (i - 10) (List.mem_range.mpr (by omega)))
          rwa [show 10 + (i - 10) = i by omega] at h
      · by_cases h_6_9 : i < 14
        · have h := of_decide_eq_true (List.all_eq_true.mp cap46580Mid1_chk_6 (i - 12) (List.mem_range.mpr (by omega)))
          rwa [show 12 + (i - 12) = i by omega] at h
        · by_cases h_7_9 : i < 16
          · have h := of_decide_eq_true (List.all_eq_true.mp cap46580Mid1_chk_7 (i - 14) (List.mem_range.mpr (by omega)))
            rwa [show 14 + (i - 14) = i by omega] at h
          · have h := of_decide_eq_true (List.all_eq_true.mp cap46580Mid1_chk_8 (i - 16) (List.mem_range.mpr (by omega)))
            rwa [show 16 + (i - 16) = i by omega] at h
  · by_cases h_9_18 : i < 26
    · by_cases h_9_13 : i < 22
      · by_cases h_9_11 : i < 20
        · have h := of_decide_eq_true (List.all_eq_true.mp cap46580Mid1_chk_9 (i - 18) (List.mem_range.mpr (by omega)))
          rwa [show 18 + (i - 18) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap46580Mid1_chk_10 (i - 20) (List.mem_range.mpr (by omega)))
          rwa [show 20 + (i - 20) = i by omega] at h
      · by_cases h_11_13 : i < 24
        · have h := of_decide_eq_true (List.all_eq_true.mp cap46580Mid1_chk_11 (i - 22) (List.mem_range.mpr (by omega)))
          rwa [show 22 + (i - 22) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap46580Mid1_chk_12 (i - 24) (List.mem_range.mpr (by omega)))
          rwa [show 24 + (i - 24) = i by omega] at h
    · by_cases h_13_18 : i < 30
      · by_cases h_13_15 : i < 28
        · have h := of_decide_eq_true (List.all_eq_true.mp cap46580Mid1_chk_13 (i - 26) (List.mem_range.mpr (by omega)))
          rwa [show 26 + (i - 26) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap46580Mid1_chk_14 (i - 28) (List.mem_range.mpr (by omega)))
          rwa [show 28 + (i - 28) = i by omega] at h
      · by_cases h_15_18 : i < 32
        · have h := of_decide_eq_true (List.all_eq_true.mp cap46580Mid1_chk_15 (i - 30) (List.mem_range.mpr (by omega)))
          rwa [show 30 + (i - 30) = i by omega] at h
        · by_cases h_16_18 : i < 34
          · have h := of_decide_eq_true (List.all_eq_true.mp cap46580Mid1_chk_16 (i - 32) (List.mem_range.mpr (by omega)))
            rwa [show 32 + (i - 32) = i by omega] at h
          · have h := of_decide_eq_true (List.all_eq_true.mp cap46580Mid1_chk_17 (i - 34) (List.mem_range.mpr (by omega)))
            rwa [show 34 + (i - 34) = i by omega] at h

private lemma cap46580Mid1_sum : ∑ m ∈ Finset.Ico 104 140, cap46580Mid1Bound m = 34570946181107602 := by decide +kernel
private lemma cap46580Mid2_ok : (evalMid2BoundBox140 cap46580RBd32).hi ≤ 13053536244 := by decide +kernel
private lemma cap46580Hi_ok : (evalHiBoundBox cap46580RBd32).hi ≤ 44341937842 := by decide +kernel
private lemma cap46580Alias_ok : (evalAliasBoundBox cap46580RBd32).hi ≤ 65431343553 := by decide +kernel

theorem cap46580_lower : (125626289017 : ℝ) / (10 : ℝ) ^ 9 ≤ jCapSum 98264 (normWeight 46580) jWeight46580 := by
  have hmeta := cap46580RBlks_meta
  have hW0 : ∀ s₁ s₂ r, r < 0 ∨ 98264 ≤ r → jWeight46580 s₁ s₂ r = 0 := by
    intro s₁ s₂ r hr; unfold jWeight46580
    unfold jMainMask; simp [show ¬ r < 84931 by omega, show ¬ r < 85162 by omega, show ¬ r < 98264 by omega]
  have hblk_re : ∀ b ∈ cap46580RBlks.map (fun blk => (blk.a, blk.b, blk.lo)),
      (b.2.2 : ℝ) / (iScale : ℝ) ≤
      (cap46580PeMain.map (fun pair =>
        (if pair.1 = 0 then (1 : ℝ) else 2) *
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Ico b.1 b.2.1, (((jWeight46580 s₁ s₂ r / (10 : ℝ) ^ 20 : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) *
          (((pairTuples39 s₁ s₂).map (fun q =>
            (q.1 : ℂ) * blockGenPoly39 98264 (fun j => 8 * normWeight 46580 j) q.2
              (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum))).re)).sum := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨blk, hblk, rfl⟩
    have hm_ok := List.all_eq_true.mp hmeta.2.2.2.2.1 blk hblk
    unfold cap46580BlkMetaOk at hm_ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hm_ok
    rcases hm_ok with ⟨hab, hW, hb98, hWle, hrc1, hrc2, hmask, hsh0A, hsh0B, hsh1A, hsh1B, hsh2A, hsh2B⟩
    have hchk := of_decide_eq_true (cap46580RBlks_all_chk blk hblk)
    unfold cap46580BlkCheck at hchk
    dsimp only at hchk
    have hdist := dist_le_of_bounds hrc1 hrc2
    have hmeq := cap46580Mask_eq blk.mid blk.a blk.b hmask
    rcases mem_k01PolyBox hW hdist hsh0A hsh0B hsh1A hsh1B (L := 11) with ⟨p01, hlen01, hp01, herr01, _, hk01, _⟩
    rcases mem_k012PolyBox hW hdist hsh0A hsh0B hsh1A hsh1B hsh2A hsh2B (L := 11) with ⟨p012, hlen012, hp012, herr012, _, hk012, _⟩
    have hev := mem_evalDiffBlockMChunk10Tight (N_tr := 98264) hab hW hb98 hWle (by decide) hdist (cap46580Mask_mem blk.mid) hlen012 hlen01 hp012 hp01 herr012 herr01 hk012 hk01 cap46580PeMain cap46580PeMain_mem
    have hlo_le := (div_le_div_of_nonneg_right (Int.cast_le.mpr hchk) iScale_pos.le).trans hev.1
    refine hlo_le.trans_eq (congrArg List.sum (List.map_congr_left fun pair _ => ?_))
    congr 1
    refine congrArg Complex.re (Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_)
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    congr 1
    exact congrArg Complex.ofReal (by unfold jWeight46580; rw [hmeq r hr]; ring)
  have hmain_sc : (54717966215577049026346740237041541785854 : ℝ) / (iScale : ℝ) ≤
      ∑ m ∈ Finset.range 104, (if m = 0 then (1 : ℝ) else 2) *
        (jFreqTerm (2 * jH) (7 / 20000) 98264 (fun j => 8 * normWeight 46580 j)
          (fun s₁ s₂ r => jWeight46580 s₁ s₂ r / (10 : ℝ) ^ 20) m).re := by
    have h1 := sum_block_re_ge_jFreqTerm20 (N_tr := 98264) (K := 104) (A0 := 0) (B0 := 98264)
      (by decide) (by decide) hW0 cap46580PeMain cap46580PeMain_idx
      (cap46580RBlks.map (fun blk => (blk.a, blk.b, blk.lo)))
      (by simp [hmeta.1])
      (by have h := hmeta.2.1; rw [List.getD_eq_getElem _ _ (by simp [hmeta.1]), List.getElem_map]; rw [List.getD_eq_getElem _ _ hmeta.1] at h; exact h)
      (by have hne := hmeta.1; have h := hmeta.2.2.1; rw [List.length_map, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]; rw [List.getD_eq_getElem _ _ (by omega)] at h; exact h)
      (fun b hb => by rcases List.mem_map.mp hb with ⟨blk, hblk, rfl⟩; have hm := List.all_eq_true.mp hmeta.2.2.2.2.1 blk hblk; unfold cap46580BlkMetaOk at hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.1)
      (fun i hi => by
        have hi' : i + 1 < cap46580RBlks.length := by simpa using hi
        have hl := of_decide_eq_true (List.all_eq_true.mp hmeta.2.2.2.1 i (List.mem_range.mpr (by omega)))
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hl
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_map]; exact hl)
      hblk_re
    have hsum_eq : ((cap46580RBlks.map (fun blk => (blk.a, blk.b, blk.lo))).map (fun b => b.2.2)).sum = 54717966215577049026346740237041541785854 := by
      simpa [List.map_map] using hmeta.2.2.2.2.2
    rwa [hsum_eq] at h1
  have hblk_l1 : ∀ b ∈ cap46580RBlks.map (fun blk => (blk.a, blk.b, cap46580BlkL1 blk)), ∀ s₁ s₂ : Fin 11,
      ∑ r ∈ Finset.Ico b.1 b.2.1, |jWeight46580 s₁ s₂ r / (10 : ℝ) ^ 20| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤
        (b.2.2 s₁ s₂ : ℝ) / (iScale : ℝ) := by
    intro b hb s₁ s₂
    rcases List.mem_map.mp hb with ⟨blk, hblk, rfl⟩
    have hm_ok := List.all_eq_true.mp hmeta.2.2.2.2.1 blk hblk
    unfold cap46580BlkMetaOk at hm_ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hm_ok
    rcases hm_ok with ⟨hab, hW, hb98, hWle, hrc1, hrc2, hmask, hsh0A, hsh0B, hsh1A, hsh1B, hsh2A, hsh2B⟩
    have hdist := dist_le_of_bounds hrc1 hrc2
    have hmeq := cap46580Mask_eq blk.mid blk.a blk.b hmask
    have hmask_abs := IBox.abs_le_absHi (cap46580Mask_mem blk.mid)
    have hmask_nn : (0 : ℤ) ≤ (cap46580MaskBox blk.mid).absHi := by
      have h := (abs_nonneg (cap46580MaskVal blk.mid)).trans hmask_abs
      rw [le_div_iff₀ iScale_pos, zero_mul] at h; exact_mod_cast h
    rcases mem_k01PolyBox hW hdist hsh0A hsh0B hsh1A hsh1B (L := 11) with ⟨_, _, _, _, hk01_nn, _, hk01_max⟩
    rcases mem_shellPolyTruncBox (by decide : 95599 ≤ 98264) (by decide : 98264 ≤ 98264) hW hdist hsh2A hsh2B (L := 11) with ⟨_, _, _, _, hk2_nn, _, hk2_max⟩
    dsimp only [shellCapOfId] at hk2_max
    have hl1 := mem_evalKernelDiffL1BlockBox hab hb98 hmask_nn hmask_abs hk01_nn hk2_nn hk01_max hk2_max s₁ s₂
    refine (le_of_eq (Finset.sum_congr rfl fun r hr => ?_)).trans hl1
    congr 1; exact congrArg abs (by unfold jWeight46580 trialKernel012; rw [hmeq r hr]; ring)
  have hR : ∀ s₁ s₂ : Fin 11, ∑ r ∈ Finset.range 98264, |jWeight46580 s₁ s₂ r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤
      ((cap46580RBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) * (10 : ℝ) ^ 32 := by
    refine sum_rBd32_of_l1_blocks (N_tr := 98264) (A0 := 0) (B0 := 98264) (by decide) (by decide) hW0
      (cap46580RBlks.map (fun blk => (blk.a, blk.b, cap46580BlkL1 blk)))
      (by simp [hmeta.1])
      (by have h := hmeta.2.1; rw [List.getD_eq_getElem _ _ (by simp [hmeta.1]), List.getElem_map]; rw [List.getD_eq_getElem _ _ hmeta.1] at h; exact h)
      (by have hne := hmeta.1; have h := hmeta.2.2.1; rw [List.length_map, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]; rw [List.getD_eq_getElem _ _ (by omega)] at h; exact h)
      (fun b hb => by rcases List.mem_map.mp hb with ⟨blk, hblk, rfl⟩; have hm := List.all_eq_true.mp hmeta.2.2.2.2.1 blk hblk; unfold cap46580BlkMetaOk at hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.1)
      (fun i hi => by
        have hi' : i + 1 < cap46580RBlks.length := by simpa using hi
        have hl := of_decide_eq_true (List.all_eq_true.mp hmeta.2.2.2.1 i (List.mem_range.mpr (by omega)))
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hl
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_map]; exact hl)
      hblk_l1 cap46580RBd32 (fun s₁ s₂ => by simpa [List.map_map] using cap46580RBd32_sum_ok s₁ s₂)
  have hb : ∀ m ∈ Finset.Ico 104 140,
      ‖jFreqTerm (2 * jH) (7 / 20000) 98264 (normWeight 46580) jWeight46580 m‖ ≤ (cap46580Mid1Bound m : ℝ) / (iScale : ℝ) := by
    intro m hm
    have hm140 : m < 140 := (Finset.mem_Ico.mp hm).2
    have htmeta := cap46580Tail_meta
    have htlink : ∀ i, i + 1 < cap46580TailBlocks.length →
        (cap46580TailBlocks.getD i (0, 0, 0, [])).2.1 = (cap46580TailBlocks.getD (i + 1) (0, 0, 0, [])).1 := fun i hi =>
      of_decide_eq_true (List.all_eq_true.mp htmeta.2.2.2 i (List.mem_range.mpr (by omega)))
    have hpe7 := (mem_evalCapPeMidFull140 (N_tr := 98264) hm140 (by decide) (normWeight_nonneg_cap 46580) (fun j hj => normWeight_eq_of_lt (by decide : 0 < 46580) (lt_of_lt_of_le hj (by decide)))
      htmeta.1 htmeta.2.1 htmeta.2.2.1 htlink (fun blk hblk => by
        have h := cap46580TailBlocks_mem blk hblk
        exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)).2
    have hbd := mem_evalMid1TermBoxMid (C := 46580) (N_tr := 98264) (by decide) (normWeight_nonneg_cap 46580) (fun _ => le_rfl) (fun j hj => normWeight_eq_of_lt (by decide : 0 < 46580) (lt_of_lt_of_le hj (by decide)))
      jWeight46580 cap46580RBd32_nn hR hpe7
    exact hbd.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (cap46580Mid1_all_ok m hm)) iScale_pos.le)
  refine certifyCapLower_scale1 (C := 46580) (N_tr := 98264) (K := 104)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (normWeight_nonneg_cap 46580) (fun _ _ h => normWeight_antitone_cap (by decide : 0 < 46580) h) (jW0_le (by decide : 0 < 46580)) (fun _ => le_rfl) (fun j hj => normWeight_eq_of_lt (by decide : 0 < 46580) (lt_of_lt_of_le hj (by decide)))
    jWeight46580 cap46580RBd32 cap46580RBd32_nn hR hmain_sc hb ?_
  rw [cap46580Mid1_sum]
  have hm2 : ((evalMid2BoundBox140 cap46580RBd32).hi : ℝ) / (iScale : ℝ) ≤ (13053536244 : ℝ) / (iScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr cap46580Mid2_ok) iScale_pos.le
  have hhi : ((evalHiBoundBox cap46580RBd32).hi : ℝ) / (iScale : ℝ) ≤ (44341937842 : ℝ) / (iScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr cap46580Hi_ok) iScale_pos.le
  have hal : ((evalAliasBoundBox cap46580RBd32).hi : ℝ) / (iScale : ℝ) ≤ (65431343553 : ℝ) / (iScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr cap46580Alias_ok) iScale_pos.le
  have hnum : (125626289017 : ℝ) / (10 : ℝ) ^ 9 ≤
      (1 / ((2 * jH : ℕ) : ℝ)) * (((10 : ℝ) ^ 20 / (8 : ℝ) ^ 39) * ((54717966215577049026346740237041541785854 : ℝ) / (iScale : ℝ))) -
      (1 / ((2 * jH : ℕ) : ℝ)) * (2 * ((34570946181107602 : ℤ) : ℝ) / (iScale : ℝ)) -
      (13053536244 : ℝ) / (iScale : ℝ) -
      (44341937842 : ℝ) / (iScale : ℝ) -
      (65431343553 : ℝ) / (iScale : ℝ) := by
    unfold jH iScale; norm_num
  linarith

end PrimeGap186PhysicalIntegralBounds
