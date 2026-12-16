import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap35419RChk

set_option Elab.async false

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186 Complex

private lemma cap35419PeMain_mem :
    ∀ pair ∈ cap35419PeMain, pair.1 < 112 ∧ ∀ e < 13,
      (pair.2.getD e (CBox.ofIBox (IBox.ofInt 0))).mem
        (((10 : ℝ) ^ e : ℂ) * shellGenPolyN 89915 (fun j => 8 * normWeightLo 35419 j) e
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1)) := by
  intro pair hp
  rcases List.mem_append.mp hp with hA | hB
  · exact cap35419PeMainA_mem pair hA
  · exact cap35419PeMainB_mem pair hB

private lemma cap35419PeMain_idx : cap35419PeMain.map Prod.fst = List.range 112 := by decide +kernel

private noncomputable def cap35419MaskVal : ℕ → ℝ
  | 0 => 1 | 1 => jAlphaPlus | 2 => -jC2 | 3 => jC1 | _ => jC0

private lemma cap35419Mask_mem (id : ℕ) : (cap35419MaskBox id).mem (cap35419MaskVal id) := by
  match id with
  | 0 => exact mem_maskOneBox
  | 1 => exact mem_maskAlphaPlusBox
  | 2 => exact mem_maskNegC2Box
  | 3 => exact mem_maskC1Box
  | _ + 4 => exact mem_maskC0Box

private lemma cap35419Mask_eq (id a b : ℕ) (h : id = 3 ∧ 87250 ≤ a ∧ b ≤ 89915) :
    ∀ r ∈ Finset.Ico a b, (if 87250 ≤ r ∧ r < 89915 then jC1 else 0) = cap35419MaskVal id := by
  intro r hr; rw [Finset.mem_Ico] at hr; rcases h with ⟨rfl, ha, hb⟩
  simp [cap35419MaskVal, show 87250 ≤ r ∧ r < 89915 by omega]

private def cap35419Mid1List : List ℤ := [6032381235511681, 5025377904003631, 4190120406978003, 3496697152291347, 2920514289100500, 2441330326672137, 2042469044181643, 1710181366894872, 1433120780317031, 1201914725033649, 1008814121285737, 847406448431360, 712380704962626, 599333700333725, 504612308438220, 425183292785575, 358525854025521, 302543277601767, 255490138937653, 215912294827959, 182597234865395, 154533038981907, 130874730832306, 110916111688975, 94066504039621, 79831468391238, 67796802508553, 57615289619291]
private def cap35419Mid1Bound (m : ℕ) : ℤ := cap35419Mid1List.getD (m - 112) 0

private lemma cap35419Mid1_chk_0 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35419RBd32 (evalCapPeMidFull140 (112 + (0 + j)) cap35419TailBlocks)).hi ≤ cap35419Mid1Bound (112 + (0 + j)))) = true := by decide +kernel
private lemma cap35419Mid1_chk_1 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35419RBd32 (evalCapPeMidFull140 (112 + (2 + j)) cap35419TailBlocks)).hi ≤ cap35419Mid1Bound (112 + (2 + j)))) = true := by decide +kernel
private lemma cap35419Mid1_chk_2 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35419RBd32 (evalCapPeMidFull140 (112 + (4 + j)) cap35419TailBlocks)).hi ≤ cap35419Mid1Bound (112 + (4 + j)))) = true := by decide +kernel
private lemma cap35419Mid1_chk_3 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35419RBd32 (evalCapPeMidFull140 (112 + (6 + j)) cap35419TailBlocks)).hi ≤ cap35419Mid1Bound (112 + (6 + j)))) = true := by decide +kernel
private lemma cap35419Mid1_chk_4 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35419RBd32 (evalCapPeMidFull140 (112 + (8 + j)) cap35419TailBlocks)).hi ≤ cap35419Mid1Bound (112 + (8 + j)))) = true := by decide +kernel
private lemma cap35419Mid1_chk_5 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35419RBd32 (evalCapPeMidFull140 (112 + (10 + j)) cap35419TailBlocks)).hi ≤ cap35419Mid1Bound (112 + (10 + j)))) = true := by decide +kernel
private lemma cap35419Mid1_chk_6 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35419RBd32 (evalCapPeMidFull140 (112 + (12 + j)) cap35419TailBlocks)).hi ≤ cap35419Mid1Bound (112 + (12 + j)))) = true := by decide +kernel
private lemma cap35419Mid1_chk_7 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35419RBd32 (evalCapPeMidFull140 (112 + (14 + j)) cap35419TailBlocks)).hi ≤ cap35419Mid1Bound (112 + (14 + j)))) = true := by decide +kernel
private lemma cap35419Mid1_chk_8 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35419RBd32 (evalCapPeMidFull140 (112 + (16 + j)) cap35419TailBlocks)).hi ≤ cap35419Mid1Bound (112 + (16 + j)))) = true := by decide +kernel
private lemma cap35419Mid1_chk_9 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35419RBd32 (evalCapPeMidFull140 (112 + (18 + j)) cap35419TailBlocks)).hi ≤ cap35419Mid1Bound (112 + (18 + j)))) = true := by decide +kernel
private lemma cap35419Mid1_chk_10 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35419RBd32 (evalCapPeMidFull140 (112 + (20 + j)) cap35419TailBlocks)).hi ≤ cap35419Mid1Bound (112 + (20 + j)))) = true := by decide +kernel
private lemma cap35419Mid1_chk_11 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35419RBd32 (evalCapPeMidFull140 (112 + (22 + j)) cap35419TailBlocks)).hi ≤ cap35419Mid1Bound (112 + (22 + j)))) = true := by decide +kernel
private lemma cap35419Mid1_chk_12 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35419RBd32 (evalCapPeMidFull140 (112 + (24 + j)) cap35419TailBlocks)).hi ≤ cap35419Mid1Bound (112 + (24 + j)))) = true := by decide +kernel
private lemma cap35419Mid1_chk_13 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35419RBd32 (evalCapPeMidFull140 (112 + (26 + j)) cap35419TailBlocks)).hi ≤ cap35419Mid1Bound (112 + (26 + j)))) = true := by decide +kernel

private lemma cap35419Mid1_all_ok : ∀ m ∈ Finset.Ico 112 140, (evalMid1TermBoxMid cap35419RBd32 (evalCapPeMidFull140 m cap35419TailBlocks)).hi ≤ cap35419Mid1Bound m := by
  intro m hm; rw [Finset.mem_Ico] at hm
  set i := m - 112
  have hmi : 112 + i = m := by omega
  rw [← hmi]
  by_cases h_0_14 : i < 14
  · by_cases h_0_7 : i < 6
    · by_cases h_0_3 : i < 2
      · have h := of_decide_eq_true (List.all_eq_true.mp cap35419Mid1_chk_0 (i - 0) (List.mem_range.mpr (by omega)))
        rwa [show 0 + (i - 0) = i by omega] at h
      · by_cases h_1_3 : i < 4
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35419Mid1_chk_1 (i - 2) (List.mem_range.mpr (by omega)))
          rwa [show 2 + (i - 2) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35419Mid1_chk_2 (i - 4) (List.mem_range.mpr (by omega)))
          rwa [show 4 + (i - 4) = i by omega] at h
    · by_cases h_3_7 : i < 10
      · by_cases h_3_5 : i < 8
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35419Mid1_chk_3 (i - 6) (List.mem_range.mpr (by omega)))
          rwa [show 6 + (i - 6) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35419Mid1_chk_4 (i - 8) (List.mem_range.mpr (by omega)))
          rwa [show 8 + (i - 8) = i by omega] at h
      · by_cases h_5_7 : i < 12
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35419Mid1_chk_5 (i - 10) (List.mem_range.mpr (by omega)))
          rwa [show 10 + (i - 10) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35419Mid1_chk_6 (i - 12) (List.mem_range.mpr (by omega)))
          rwa [show 12 + (i - 12) = i by omega] at h
  · by_cases h_7_14 : i < 20
    · by_cases h_7_10 : i < 16
      · have h := of_decide_eq_true (List.all_eq_true.mp cap35419Mid1_chk_7 (i - 14) (List.mem_range.mpr (by omega)))
        rwa [show 14 + (i - 14) = i by omega] at h
      · by_cases h_8_10 : i < 18
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35419Mid1_chk_8 (i - 16) (List.mem_range.mpr (by omega)))
          rwa [show 16 + (i - 16) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35419Mid1_chk_9 (i - 18) (List.mem_range.mpr (by omega)))
          rwa [show 18 + (i - 18) = i by omega] at h
    · by_cases h_10_14 : i < 24
      · by_cases h_10_12 : i < 22
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35419Mid1_chk_10 (i - 20) (List.mem_range.mpr (by omega)))
          rwa [show 20 + (i - 20) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35419Mid1_chk_11 (i - 22) (List.mem_range.mpr (by omega)))
          rwa [show 22 + (i - 22) = i by omega] at h
      · by_cases h_12_14 : i < 26
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35419Mid1_chk_12 (i - 24) (List.mem_range.mpr (by omega)))
          rwa [show 24 + (i - 24) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35419Mid1_chk_13 (i - 26) (List.mem_range.mpr (by omega)))
          rwa [show 26 + (i - 26) = i by omega] at h

private lemma cap35419Mid1_sum : ∑ m ∈ Finset.Ico 112 140, cap35419Mid1Bound m = 36602540553541923 := by decide +kernel
private lemma cap35419Mid2_ok : (evalMid2BoundBox140 cap35419RBd32).hi ≤ 69838694325 := by decide +kernel
private lemma cap35419Hi_ok : (evalHiBoundBox cap35419RBd32).hi ≤ 262675144420 := by decide +kernel
private lemma cap35419Alias_ok : (evalAliasBoundBox cap35419RBd32).hi ≤ 262951135436 := by decide +kernel

theorem cap35419_lower : (86201229642 : ℝ) / (10 : ℝ) ^ 9 ≤ jCapSum 89915 (normWeightLo 35419) jWeight35419 := by
  have hmeta := cap35419RBlks_meta
  have hW0 : ∀ s₁ s₂ r, r < 87250 ∨ 89915 ≤ r → jWeight35419 s₁ s₂ r = 0 := by
    intro s₁ s₂ r hr; unfold jWeight35419
    have hnot : ¬ (87250 ≤ r ∧ r < 89915) := by omega
    simp [hnot]
  have hblk_re : ∀ b ∈ cap35419RBlks.map (fun blk => (blk.a, blk.b, blk.lo)),
      (b.2.2 : ℝ) / (iScale : ℝ) ≤
      (cap35419PeMain.map (fun pair =>
        (if pair.1 = 0 then (1 : ℝ) else 2) *
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Ico b.1 b.2.1, (((jWeight35419 s₁ s₂ r / (10 : ℝ) ^ 20 : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) *
          (((pairTuples39 s₁ s₂).map (fun q =>
            (q.1 : ℂ) * blockGenPoly39 89915 (fun j => 8 * normWeightLo 35419 j) q.2
              (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum))).re)).sum := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨blk, hblk, rfl⟩
    have hm_ok := List.all_eq_true.mp hmeta.2.2.2.2.1 blk hblk
    unfold cap35419BlkMetaOk at hm_ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hm_ok
    rcases hm_ok with ⟨hab, hW, hb98, hWle, hrc1, hrc2, hmask, hsh0A, hsh0B, hsh1A, hsh1B, hsh2A, hsh2B⟩
    have hchk := of_decide_eq_true (cap35419RBlks_all_chk blk hblk)
    unfold cap35419BlkCheck at hchk
    dsimp only at hchk
    rw [evalBlockMChunk10Fast_eq] at hchk
    have hdist := dist_le_of_bounds hrc1 hrc2
    have hmeq := cap35419Mask_eq blk.mid blk.a blk.b hmask
    rcases mem_k012PolyBox hW hdist hsh0A hsh0B hsh1A hsh1B hsh2A hsh2B (L := 10) with ⟨p012, hlen012, hp012, herr012, _, hk012, _⟩
    have hev := mem_evalBlockMChunk10Tight (N_tr := 89915) hab hW hb98 hWle (by decide) hdist (cap35419Mask_mem blk.mid) hlen012 hp012 herr012 hk012 cap35419PeMain cap35419PeMain_mem
    have hlo_le := (div_le_div_of_nonneg_right (Int.cast_le.mpr hchk) iScale_pos.le).trans hev.1
    refine hlo_le.trans_eq (congrArg List.sum (List.map_congr_left fun pair _ => ?_))
    congr 1
    refine congrArg Complex.re (Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_)
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    congr 1
    exact congrArg Complex.ofReal (by unfold jWeight35419; rw [hmeq r hr]; ring)
  have hmain_sc : (37545931202347601354164855475180981176893 : ℝ) / (iScale : ℝ) ≤
      ∑ m ∈ Finset.range 112, (if m = 0 then (1 : ℝ) else 2) *
        (jFreqTerm (2 * jH) (7 / 20000) 89915 (fun j => 8 * normWeightLo 35419 j)
          (fun s₁ s₂ r => jWeight35419 s₁ s₂ r / (10 : ℝ) ^ 20) m).re := by
    have h1 := sum_block_re_ge_jFreqTerm20 (N_tr := 89915) (K := 112) (A0 := 87250) (B0 := 89915)
      (by decide) (by decide) hW0 cap35419PeMain cap35419PeMain_idx
      (cap35419RBlks.map (fun blk => (blk.a, blk.b, blk.lo)))
      (by simp [hmeta.1])
      (by have h := hmeta.2.1; rw [List.getD_eq_getElem _ _ (by simp [hmeta.1]), List.getElem_map]; rw [List.getD_eq_getElem _ _ hmeta.1] at h; exact h)
      (by have hne := hmeta.1; have h := hmeta.2.2.1; rw [List.length_map, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]; rw [List.getD_eq_getElem _ _ (by omega)] at h; exact h)
      (fun b hb => by rcases List.mem_map.mp hb with ⟨blk, hblk, rfl⟩; have hm := List.all_eq_true.mp hmeta.2.2.2.2.1 blk hblk; unfold cap35419BlkMetaOk at hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.1)
      (fun i hi => by
        have hi' : i + 1 < cap35419RBlks.length := by simpa using hi
        have hl := of_decide_eq_true (List.all_eq_true.mp hmeta.2.2.2.1 i (List.mem_range.mpr (by omega)))
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hl
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_map]; exact hl)
      hblk_re
    have hsum_eq : ((cap35419RBlks.map (fun blk => (blk.a, blk.b, blk.lo))).map (fun b => b.2.2)).sum = 37545931202347601354164855475180981176893 := by
      simpa [List.map_map] using hmeta.2.2.2.2.2
    rwa [hsum_eq] at h1
  have hblk_l1 : ∀ b ∈ cap35419RBlks.map (fun blk => (blk.a, blk.b, cap35419BlkL1 blk)), ∀ s₁ s₂ : Fin 11,
      ∑ r ∈ Finset.Ico b.1 b.2.1, |jWeight35419 s₁ s₂ r / (10 : ℝ) ^ 20| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤
        (b.2.2 s₁ s₂ : ℝ) / (iScale : ℝ) := by
    intro b hb s₁ s₂
    rcases List.mem_map.mp hb with ⟨blk, hblk, rfl⟩
    have hm_ok := List.all_eq_true.mp hmeta.2.2.2.2.1 blk hblk
    unfold cap35419BlkMetaOk at hm_ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hm_ok
    rcases hm_ok with ⟨hab, hW, hb98, hWle, hrc1, hrc2, hmask, hsh0A, hsh0B, hsh1A, hsh1B, hsh2A, hsh2B⟩
    have hdist := dist_le_of_bounds hrc1 hrc2
    have hmeq := cap35419Mask_eq blk.mid blk.a blk.b hmask
    have hmask_abs := IBox.abs_le_absHi (cap35419Mask_mem blk.mid)
    have hmask_nn : (0 : ℤ) ≤ (cap35419MaskBox blk.mid).absHi := by
      have h := (abs_nonneg (cap35419MaskVal blk.mid)).trans hmask_abs
      rw [le_div_iff₀ iScale_pos, zero_mul] at h; exact_mod_cast h
    rcases mem_k012PolyBox hW hdist hsh0A hsh0B hsh1A hsh1B hsh2A hsh2B (L := 10) with ⟨_, _, _, _, hk_nn, _, hkmax⟩
    have hl1 := mem_evalKernelL1BlockBox hab hb98 hmask_nn hmask_abs hk_nn hkmax s₁ s₂
    refine (le_of_eq (Finset.sum_congr rfl fun r hr => ?_)).trans hl1
    congr 1; exact congrArg abs (by unfold jWeight35419; rw [hmeq r hr]; ring)
  have hR : ∀ s₁ s₂ : Fin 11, ∑ r ∈ Finset.range 89915, |jWeight35419 s₁ s₂ r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤
      ((cap35419RBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) * (10 : ℝ) ^ 32 := by
    refine sum_rBd32_of_l1_blocks (N_tr := 89915) (A0 := 87250) (B0 := 89915) (by decide) (by decide) hW0
      (cap35419RBlks.map (fun blk => (blk.a, blk.b, cap35419BlkL1 blk)))
      (by simp [hmeta.1])
      (by have h := hmeta.2.1; rw [List.getD_eq_getElem _ _ (by simp [hmeta.1]), List.getElem_map]; rw [List.getD_eq_getElem _ _ hmeta.1] at h; exact h)
      (by have hne := hmeta.1; have h := hmeta.2.2.1; rw [List.length_map, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]; rw [List.getD_eq_getElem _ _ (by omega)] at h; exact h)
      (fun b hb => by rcases List.mem_map.mp hb with ⟨blk, hblk, rfl⟩; have hm := List.all_eq_true.mp hmeta.2.2.2.2.1 blk hblk; unfold cap35419BlkMetaOk at hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.1)
      (fun i hi => by
        have hi' : i + 1 < cap35419RBlks.length := by simpa using hi
        have hl := of_decide_eq_true (List.all_eq_true.mp hmeta.2.2.2.1 i (List.mem_range.mpr (by omega)))
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hl
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_map]; exact hl)
      hblk_l1 cap35419RBd32 (fun s₁ s₂ => by simpa [List.map_map] using cap35419RBd32_sum_ok s₁ s₂)
  have hb : ∀ m ∈ Finset.Ico 112 140,
      ‖jFreqTerm (2 * jH) (7 / 20000) 89915 (normWeightLo 35419) jWeight35419 m‖ ≤ (cap35419Mid1Bound m : ℝ) / (iScale : ℝ) := by
    intro m hm
    have hm140 : m < 140 := (Finset.mem_Ico.mp hm).2
    have htmeta := cap35419Tail_meta
    have htlink : ∀ i, i + 1 < cap35419TailBlocks.length →
        (cap35419TailBlocks.getD i (0, 0, 0, [])).2.1 = (cap35419TailBlocks.getD (i + 1) (0, 0, 0, [])).1 := fun i hi =>
      of_decide_eq_true (List.all_eq_true.mp htmeta.2.2.2 i (List.mem_range.mpr (by omega)))
    have hpe7 := (mem_evalCapPeMidFull140 (N_tr := 89915) hm140 (by decide) (normWeightLo_nonneg 35419) (fun j hj => normWeightLo_eq_of_lt (by decide : 0 < 35419) (lt_of_lt_of_le hj (by decide)))
      htmeta.1 htmeta.2.1 htmeta.2.2.1 htlink (fun blk hblk => by
        have h := cap35419TailBlocks_mem blk hblk
        exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)).2
    have hbd := mem_evalMid1TermBoxMid (C := 35419) (N_tr := 89915) (by decide) (normWeightLo_nonneg 35419) (normWeightLo_le (by decide : 0 < 35419)) (fun j hj => normWeightLo_eq_of_lt (by decide : 0 < 35419) (lt_of_lt_of_le hj (by decide)))
      jWeight35419 cap35419RBd32_nn hR hpe7
    exact hbd.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (cap35419Mid1_all_ok m hm)) iScale_pos.le)
  refine certifyCapLower_scale1 (C := 35419) (N_tr := 89915) (K := 112)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (normWeightLo_nonneg 35419) (fun _ _ h => normWeightLo_antitone (by decide : 0 < 35419) h) (jW0Lo_le (by decide : 0 < 35419)) (normWeightLo_le (by decide : 0 < 35419)) (fun j hj => normWeightLo_eq_of_lt (by decide : 0 < 35419) (lt_of_lt_of_le hj (by decide)))
    jWeight35419 cap35419RBd32 cap35419RBd32_nn hR hmain_sc hb ?_
  rw [cap35419Mid1_sum]
  have hm2 : ((evalMid2BoundBox140 cap35419RBd32).hi : ℝ) / (iScale : ℝ) ≤ (69838694325 : ℝ) / (iScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr cap35419Mid2_ok) iScale_pos.le
  have hhi : ((evalHiBoundBox cap35419RBd32).hi : ℝ) / (iScale : ℝ) ≤ (262675144420 : ℝ) / (iScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr cap35419Hi_ok) iScale_pos.le
  have hal : ((evalAliasBoundBox cap35419RBd32).hi : ℝ) / (iScale : ℝ) ≤ (262951135436 : ℝ) / (iScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr cap35419Alias_ok) iScale_pos.le
  have hnum : (86201229642 : ℝ) / (10 : ℝ) ^ 9 ≤
      (1 / ((2 * jH : ℕ) : ℝ)) * (((10 : ℝ) ^ 20 / (8 : ℝ) ^ 39) * ((37545931202347601354164855475180981176893 : ℝ) / (iScale : ℝ))) -
      (1 / ((2 * jH : ℕ) : ℝ)) * (2 * ((36602540553541923 : ℤ) : ℝ) / (iScale : ℝ)) -
      (69838694325 : ℝ) / (iScale : ℝ) -
      (262675144420 : ℝ) / (iScale : ℝ) -
      (262951135436 : ℝ) / (iScale : ℝ) := by
    unfold jH iScale; norm_num
  linarith

end PrimeGap186PhysicalIntegralBounds
