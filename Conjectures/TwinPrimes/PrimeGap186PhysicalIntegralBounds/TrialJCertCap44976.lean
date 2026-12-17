import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap44976RChk

set_option Elab.async false

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186 Complex

private lemma cap44976PeMain_mem :
    ∀ pair ∈ cap44976PeMain, pair.1 < 112 ∧ ∀ e < 13,
      (pair.2.getD e (CBox.ofIBox (IBox.ofInt 0))).mem
        (((10 : ℝ) ^ e : ℂ) * shellGenPolyN 87250 (fun j => 8 * normWeight 44976 j) e
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1)) := by
  intro pair hp
  rcases List.mem_append.mp hp with hA | hB
  · exact cap44976PeMainA_mem pair hA
  · exact cap44976PeMainB_mem pair hB

private lemma cap44976PeMain_idx : cap44976PeMain.map Prod.fst = List.range 110 := by decide +kernel

private noncomputable def cap44976MaskVal : ℕ → ℝ
  | 0 => 1 | 1 => jAlphaPlus | 2 => -jC2 | 3 => jC1 | _ => jC0

private lemma cap44976Mask_mem (id : ℕ) : (cap44976MaskBox id).mem (cap44976MaskVal id) := by
  match id with
  | 0 => exact mem_maskOneBox
  | 1 => exact mem_maskAlphaPlusBox
  | 2 => exact mem_maskNegC2Box
  | 3 => exact mem_maskC1Box
  | _ + 4 => exact mem_maskC0Box

private lemma cap44976Mask_eq (id a b : ℕ) (h : id = 3 ∧ 85162 ≤ a ∧ b ≤ 87250) :
    ∀ r ∈ Finset.Ico a b, (if 85162 ≤ r ∧ r < 87250 then jC1 else 0) = cap44976MaskVal id := by
  intro r hr; rw [Finset.mem_Ico] at hr; rcases h with ⟨rfl, ha, hb⟩
  simp [cap44976MaskVal, show 85162 ≤ r ∧ r < 87250 by omega]

private def cap44976Mid1List : List ℤ := [6513009126068954, 5417460202887033, 4510191113549406, 3758157822236730, 3134236262975664, 2616139989967255, 2185539869132977, 1827347278045236, 1529128550244185, 1280629793369430, 1073386541888401, 900405102606391, 755901858067028, 635089588487471, 534002248514410, 449351540767810, 378408659107729, 318907157942653, 268963039499215, 227008882803902, 191739585657523, 162067631743038, 137086065149987, 116037901539319, 98290835436155, 83316276803708, 70672009344010, 59987804510307, 50953459010759, 43308869249847]
private def cap44976Mid1Bound (m : ℕ) : ℤ := cap44976Mid1List.getD (m - 110) 0

private lemma cap44976Mid1_chk_0 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44976RBd32 (evalCapPeMidFull140 (110 + (0 + j)) cap44976TailBlocks)).hi ≤ cap44976Mid1Bound (110 + (0 + j)))) = true := by decide +kernel
private lemma cap44976Mid1_chk_1 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44976RBd32 (evalCapPeMidFull140 (110 + (2 + j)) cap44976TailBlocks)).hi ≤ cap44976Mid1Bound (110 + (2 + j)))) = true := by decide +kernel
private lemma cap44976Mid1_chk_2 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44976RBd32 (evalCapPeMidFull140 (110 + (4 + j)) cap44976TailBlocks)).hi ≤ cap44976Mid1Bound (110 + (4 + j)))) = true := by decide +kernel
private lemma cap44976Mid1_chk_3 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44976RBd32 (evalCapPeMidFull140 (110 + (6 + j)) cap44976TailBlocks)).hi ≤ cap44976Mid1Bound (110 + (6 + j)))) = true := by decide +kernel
private lemma cap44976Mid1_chk_4 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44976RBd32 (evalCapPeMidFull140 (110 + (8 + j)) cap44976TailBlocks)).hi ≤ cap44976Mid1Bound (110 + (8 + j)))) = true := by decide +kernel
private lemma cap44976Mid1_chk_5 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44976RBd32 (evalCapPeMidFull140 (110 + (10 + j)) cap44976TailBlocks)).hi ≤ cap44976Mid1Bound (110 + (10 + j)))) = true := by decide +kernel
private lemma cap44976Mid1_chk_6 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44976RBd32 (evalCapPeMidFull140 (110 + (12 + j)) cap44976TailBlocks)).hi ≤ cap44976Mid1Bound (110 + (12 + j)))) = true := by decide +kernel
private lemma cap44976Mid1_chk_7 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44976RBd32 (evalCapPeMidFull140 (110 + (14 + j)) cap44976TailBlocks)).hi ≤ cap44976Mid1Bound (110 + (14 + j)))) = true := by decide +kernel
private lemma cap44976Mid1_chk_8 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44976RBd32 (evalCapPeMidFull140 (110 + (16 + j)) cap44976TailBlocks)).hi ≤ cap44976Mid1Bound (110 + (16 + j)))) = true := by decide +kernel
private lemma cap44976Mid1_chk_9 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44976RBd32 (evalCapPeMidFull140 (110 + (18 + j)) cap44976TailBlocks)).hi ≤ cap44976Mid1Bound (110 + (18 + j)))) = true := by decide +kernel
private lemma cap44976Mid1_chk_10 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44976RBd32 (evalCapPeMidFull140 (110 + (20 + j)) cap44976TailBlocks)).hi ≤ cap44976Mid1Bound (110 + (20 + j)))) = true := by decide +kernel
private lemma cap44976Mid1_chk_11 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44976RBd32 (evalCapPeMidFull140 (110 + (22 + j)) cap44976TailBlocks)).hi ≤ cap44976Mid1Bound (110 + (22 + j)))) = true := by decide +kernel
private lemma cap44976Mid1_chk_12 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44976RBd32 (evalCapPeMidFull140 (110 + (24 + j)) cap44976TailBlocks)).hi ≤ cap44976Mid1Bound (110 + (24 + j)))) = true := by decide +kernel
private lemma cap44976Mid1_chk_13 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44976RBd32 (evalCapPeMidFull140 (110 + (26 + j)) cap44976TailBlocks)).hi ≤ cap44976Mid1Bound (110 + (26 + j)))) = true := by decide +kernel
private lemma cap44976Mid1_chk_14 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44976RBd32 (evalCapPeMidFull140 (110 + (28 + j)) cap44976TailBlocks)).hi ≤ cap44976Mid1Bound (110 + (28 + j)))) = true := by decide +kernel

private lemma cap44976Mid1_all_ok : ∀ m ∈ Finset.Ico 110 140, (evalMid1TermBoxMid cap44976RBd32 (evalCapPeMidFull140 m cap44976TailBlocks)).hi ≤ cap44976Mid1Bound m := by
  intro m hm; rw [Finset.mem_Ico] at hm
  set i := m - 110
  have hmi : 110 + i = m := by omega
  rw [← hmi]
  by_cases h_0_15 : i < 14
  · by_cases h_0_7 : i < 6
    · by_cases h_0_3 : i < 2
      · have h := of_decide_eq_true (List.all_eq_true.mp cap44976Mid1_chk_0 (i - 0) (List.mem_range.mpr (by omega)))
        rwa [show 0 + (i - 0) = i by omega] at h
      · by_cases h_1_3 : i < 4
        · have h := of_decide_eq_true (List.all_eq_true.mp cap44976Mid1_chk_1 (i - 2) (List.mem_range.mpr (by omega)))
          rwa [show 2 + (i - 2) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap44976Mid1_chk_2 (i - 4) (List.mem_range.mpr (by omega)))
          rwa [show 4 + (i - 4) = i by omega] at h
    · by_cases h_3_7 : i < 10
      · by_cases h_3_5 : i < 8
        · have h := of_decide_eq_true (List.all_eq_true.mp cap44976Mid1_chk_3 (i - 6) (List.mem_range.mpr (by omega)))
          rwa [show 6 + (i - 6) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap44976Mid1_chk_4 (i - 8) (List.mem_range.mpr (by omega)))
          rwa [show 8 + (i - 8) = i by omega] at h
      · by_cases h_5_7 : i < 12
        · have h := of_decide_eq_true (List.all_eq_true.mp cap44976Mid1_chk_5 (i - 10) (List.mem_range.mpr (by omega)))
          rwa [show 10 + (i - 10) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap44976Mid1_chk_6 (i - 12) (List.mem_range.mpr (by omega)))
          rwa [show 12 + (i - 12) = i by omega] at h
  · by_cases h_7_15 : i < 22
    · by_cases h_7_11 : i < 18
      · by_cases h_7_9 : i < 16
        · have h := of_decide_eq_true (List.all_eq_true.mp cap44976Mid1_chk_7 (i - 14) (List.mem_range.mpr (by omega)))
          rwa [show 14 + (i - 14) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap44976Mid1_chk_8 (i - 16) (List.mem_range.mpr (by omega)))
          rwa [show 16 + (i - 16) = i by omega] at h
      · by_cases h_9_11 : i < 20
        · have h := of_decide_eq_true (List.all_eq_true.mp cap44976Mid1_chk_9 (i - 18) (List.mem_range.mpr (by omega)))
          rwa [show 18 + (i - 18) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap44976Mid1_chk_10 (i - 20) (List.mem_range.mpr (by omega)))
          rwa [show 20 + (i - 20) = i by omega] at h
    · by_cases h_11_15 : i < 26
      · by_cases h_11_13 : i < 24
        · have h := of_decide_eq_true (List.all_eq_true.mp cap44976Mid1_chk_11 (i - 22) (List.mem_range.mpr (by omega)))
          rwa [show 22 + (i - 22) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap44976Mid1_chk_12 (i - 24) (List.mem_range.mpr (by omega)))
          rwa [show 24 + (i - 24) = i by omega] at h
      · by_cases h_13_15 : i < 28
        · have h := of_decide_eq_true (List.all_eq_true.mp cap44976Mid1_chk_13 (i - 26) (List.mem_range.mpr (by omega)))
          rwa [show 26 + (i - 26) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap44976Mid1_chk_14 (i - 28) (List.mem_range.mpr (by omega)))
          rwa [show 28 + (i - 28) = i by omega] at h

private lemma cap44976Mid1_sum : ∑ m ∈ Finset.Ico 110 140, cap44976Mid1Bound m = 39326725066606533 := by decide +kernel
private lemma cap44976Mid2_ok : (evalMid2BoundBox140 cap44976RBd32).hi ≤ 37377562798 := by decide +kernel
private lemma cap44976Hi_ok : (evalHiBoundBox cap44976RBd32).hi ≤ 150535150858 := by decide +kernel
private lemma cap44976Alias_ok : (evalAliasBoundBox cap44976RBd32).hi ≤ 158648805676 := by decide +kernel

theorem cap44976_lower : (101198901399 : ℝ) / (10 : ℝ) ^ 9 ≤ jCapSum 87250 (normWeight 44976) jWeight44976 := by
  have hmeta := cap44976RBlks_meta
  have hW0 : ∀ s₁ s₂ r, r < 85162 ∨ 87250 ≤ r → jWeight44976 s₁ s₂ r = 0 := by
    intro s₁ s₂ r hr; unfold jWeight44976
    have hnot : ¬ (85162 ≤ r ∧ r < 87250) := by omega
    simp [hnot]
  have hblk_re : ∀ b ∈ cap44976RBlks.map (fun blk => (blk.a, blk.b, blk.lo)),
      (b.2.2 : ℝ) / (iScale : ℝ) ≤
      (cap44976PeMain.map (fun pair =>
        (if pair.1 = 0 then (1 : ℝ) else 2) *
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Ico b.1 b.2.1, (((jWeight44976 s₁ s₂ r / (10 : ℝ) ^ 20 : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) *
          (((pairTuples39 s₁ s₂).map (fun q =>
            (q.1 : ℂ) * blockGenPoly39 87250 (fun j => 8 * normWeight 44976 j) q.2
              (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum))).re)).sum := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨blk, hblk, rfl⟩
    have hm_ok := List.all_eq_true.mp hmeta.2.2.2.2.1 blk hblk
    unfold cap44976BlkMetaOk at hm_ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hm_ok
    rcases hm_ok with ⟨hab, hW, hb98, hWle, hrc1, hrc2, hmask, hsh0A, hsh0B, hsh1A, hsh1B, hsh2A, hsh2B⟩
    have hchk := of_decide_eq_true (cap44976RBlks_all_chk blk hblk)
    unfold cap44976BlkCheck at hchk
    dsimp only at hchk
    rw [evalBlockMChunk10Fast_eq] at hchk
    have hdist := dist_le_of_bounds hrc1 hrc2
    have hmeq := cap44976Mask_eq blk.mid blk.a blk.b hmask
    rcases mem_k012PolyBox hW hdist hsh0A hsh0B hsh1A hsh1B hsh2A hsh2B (L := 10) with ⟨p012, hlen012, hp012, herr012, _, hk012, _⟩
    have hev := mem_evalBlockMChunk10Tight (N_tr := 87250) hab hW hb98 hWle (by decide) hdist (cap44976Mask_mem blk.mid) hlen012 hp012 herr012 hk012 cap44976PeMain cap44976PeMain_mem
    have hlo_le := (div_le_div_of_nonneg_right (Int.cast_le.mpr hchk) iScale_pos.le).trans hev.1
    refine hlo_le.trans_eq (congrArg List.sum (List.map_congr_left fun pair _ => ?_))
    congr 1
    refine congrArg Complex.re (Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_)
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    congr 1
    exact congrArg Complex.ofReal (by unfold jWeight44976; rw [hmeq r hr]; ring)
  have hmain_sc : (44078338454913300000000000000000000000000 : ℝ) / (iScale : ℝ) ≤
      ∑ m ∈ Finset.range 110, (if m = 0 then (1 : ℝ) else 2) *
        (jFreqTerm (2 * jH) (7 / 20000) 87250 (fun j => 8 * normWeight 44976 j)
          (fun s₁ s₂ r => jWeight44976 s₁ s₂ r / (10 : ℝ) ^ 20) m).re := by
    have h1 := sum_block_re_ge_jFreqTerm20 (N_tr := 87250) (K := 110) (A0 := 85162) (B0 := 87250)
      (by decide) (by decide) hW0 cap44976PeMain cap44976PeMain_idx
      (cap44976RBlks.map (fun blk => (blk.a, blk.b, blk.lo)))
      (by simp [hmeta.1])
      (by have h := hmeta.2.1; rw [List.getD_eq_getElem _ _ (by simp [hmeta.1]), List.getElem_map]; rw [List.getD_eq_getElem _ _ hmeta.1] at h; exact h)
      (by have hne := hmeta.1; have h := hmeta.2.2.1; rw [List.length_map, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]; rw [List.getD_eq_getElem _ _ (by omega)] at h; exact h)
      (fun b hb => by rcases List.mem_map.mp hb with ⟨blk, hblk, rfl⟩; have hm := List.all_eq_true.mp hmeta.2.2.2.2.1 blk hblk; unfold cap44976BlkMetaOk at hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.1)
      (fun i hi => by
        have hi' : i + 1 < cap44976RBlks.length := by simpa using hi
        have hl := of_decide_eq_true (List.all_eq_true.mp hmeta.2.2.2.1 i (List.mem_range.mpr (by omega)))
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hl
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_map]; exact hl)
      hblk_re
    have hsum_eq : ((cap44976RBlks.map (fun blk => (blk.a, blk.b, blk.lo))).map (fun b => b.2.2)).sum = 44078338454913300000000000000000000000000 := by
      simpa [List.map_map] using hmeta.2.2.2.2.2
    rwa [hsum_eq] at h1
  have hblk_l1 : ∀ b ∈ cap44976RBlks.map (fun blk => (blk.a, blk.b, cap44976BlkL1 blk)), ∀ s₁ s₂ : Fin 11,
      ∑ r ∈ Finset.Ico b.1 b.2.1, |jWeight44976 s₁ s₂ r / (10 : ℝ) ^ 20| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤
        (b.2.2 s₁ s₂ : ℝ) / (iScale : ℝ) := by
    intro b hb s₁ s₂
    rcases List.mem_map.mp hb with ⟨blk, hblk, rfl⟩
    have hm_ok := List.all_eq_true.mp hmeta.2.2.2.2.1 blk hblk
    unfold cap44976BlkMetaOk at hm_ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hm_ok
    rcases hm_ok with ⟨hab, hW, hb98, hWle, hrc1, hrc2, hmask, hsh0A, hsh0B, hsh1A, hsh1B, hsh2A, hsh2B⟩
    have hdist := dist_le_of_bounds hrc1 hrc2
    have hmeq := cap44976Mask_eq blk.mid blk.a blk.b hmask
    have hmask_abs := IBox.abs_le_absHi (cap44976Mask_mem blk.mid)
    have hmask_nn : (0 : ℤ) ≤ (cap44976MaskBox blk.mid).absHi := by
      have h := (abs_nonneg (cap44976MaskVal blk.mid)).trans hmask_abs
      rw [le_div_iff₀ iScale_pos, zero_mul] at h; exact_mod_cast h
    rcases mem_k012PolyBox hW hdist hsh0A hsh0B hsh1A hsh1B hsh2A hsh2B (L := 10) with ⟨_, _, _, _, hk_nn, _, hkmax⟩
    have hl1 := mem_evalKernelL1BlockBox hab hb98 hmask_nn hmask_abs hk_nn hkmax s₁ s₂
    refine (le_of_eq (Finset.sum_congr rfl fun r hr => ?_)).trans hl1
    congr 1; exact congrArg abs (by unfold jWeight44976; rw [hmeq r hr]; ring)
  have hR : ∀ s₁ s₂ : Fin 11, ∑ r ∈ Finset.range 87250, |jWeight44976 s₁ s₂ r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤
      ((cap44976RBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) * (10 : ℝ) ^ 32 := by
    refine sum_rBd32_of_l1_blocks (N_tr := 87250) (A0 := 85162) (B0 := 87250) (by decide) (by decide) hW0
      (cap44976RBlks.map (fun blk => (blk.a, blk.b, cap44976BlkL1 blk)))
      (by simp [hmeta.1])
      (by have h := hmeta.2.1; rw [List.getD_eq_getElem _ _ (by simp [hmeta.1]), List.getElem_map]; rw [List.getD_eq_getElem _ _ hmeta.1] at h; exact h)
      (by have hne := hmeta.1; have h := hmeta.2.2.1; rw [List.length_map, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]; rw [List.getD_eq_getElem _ _ (by omega)] at h; exact h)
      (fun b hb => by rcases List.mem_map.mp hb with ⟨blk, hblk, rfl⟩; have hm := List.all_eq_true.mp hmeta.2.2.2.2.1 blk hblk; unfold cap44976BlkMetaOk at hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.1)
      (fun i hi => by
        have hi' : i + 1 < cap44976RBlks.length := by simpa using hi
        have hl := of_decide_eq_true (List.all_eq_true.mp hmeta.2.2.2.1 i (List.mem_range.mpr (by omega)))
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hl
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_map]; exact hl)
      hblk_l1 cap44976RBd32 (fun s₁ s₂ => by simpa [List.map_map] using cap44976RBd32_sum_ok s₁ s₂)
  have hb : ∀ m ∈ Finset.Ico 110 140,
      ‖jFreqTerm (2 * jH) (7 / 20000) 87250 (normWeight 44976) jWeight44976 m‖ ≤ (cap44976Mid1Bound m : ℝ) / (iScale : ℝ) := by
    intro m hm
    have hm140 : m < 140 := (Finset.mem_Ico.mp hm).2
    have htmeta := cap44976Tail_meta
    have htlink : ∀ i, i + 1 < cap44976TailBlocks.length →
        (cap44976TailBlocks.getD i (0, 0, 0, [])).2.1 = (cap44976TailBlocks.getD (i + 1) (0, 0, 0, [])).1 := fun i hi =>
      of_decide_eq_true (List.all_eq_true.mp htmeta.2.2.2 i (List.mem_range.mpr (by omega)))
    have hpe7 := (mem_evalCapPeMidFull140 (N_tr := 87250) hm140 (by decide) (normWeight_nonneg_cap 44976) (fun j hj => normWeight_eq_of_lt (by decide : 0 < 44976) (lt_of_lt_of_le hj (by decide)))
      htmeta.1 htmeta.2.1 htmeta.2.2.1 htlink (fun blk hblk => by
        have h := cap44976TailBlocks_mem blk hblk
        exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)).2
    have hbd := mem_evalMid1TermBoxMid (C := 44976) (N_tr := 87250) (by decide) (normWeight_nonneg_cap 44976) (fun _ => le_rfl) (fun j hj => normWeight_eq_of_lt (by decide : 0 < 44976) (lt_of_lt_of_le hj (by decide)))
      jWeight44976 cap44976RBd32_nn hR hpe7
    exact hbd.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (cap44976Mid1_all_ok m hm)) iScale_pos.le)
  refine certifyCapLower_scale1 (C := 44976) (N_tr := 87250) (K := 110)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (normWeight_nonneg_cap 44976) (fun _ _ h => normWeight_antitone_cap (by decide : 0 < 44976) h) (jW0_le (by decide : 0 < 44976)) (fun _ => le_rfl) (fun j hj => normWeight_eq_of_lt (by decide : 0 < 44976) (lt_of_lt_of_le hj (by decide)))
    jWeight44976 cap44976RBd32 cap44976RBd32_nn hR hmain_sc hb ?_
  rw [cap44976Mid1_sum]
  have hm2 : ((evalMid2BoundBox140 cap44976RBd32).hi : ℝ) / (iScale : ℝ) ≤ (37377562798 : ℝ) / (iScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr cap44976Mid2_ok) iScale_pos.le
  have hhi : ((evalHiBoundBox cap44976RBd32).hi : ℝ) / (iScale : ℝ) ≤ (150535150858 : ℝ) / (iScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr cap44976Hi_ok) iScale_pos.le
  have hal : ((evalAliasBoundBox cap44976RBd32).hi : ℝ) / (iScale : ℝ) ≤ (158648805676 : ℝ) / (iScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr cap44976Alias_ok) iScale_pos.le
  have hnum : (101198901399 : ℝ) / (10 : ℝ) ^ 9 ≤
      (1 / ((2 * jH : ℕ) : ℝ)) * (((10 : ℝ) ^ 20 / (8 : ℝ) ^ 39) * ((44078338454913300000000000000000000000000 : ℝ) / (iScale : ℝ))) -
      (1 / ((2 * jH : ℕ) : ℝ)) * (2 * ((39326725066606533 : ℤ) : ℝ) / (iScale : ℝ)) -
      (37377562798 : ℝ) / (iScale : ℝ) -
      (150535150858 : ℝ) / (iScale : ℝ) -
      (158648805676 : ℝ) / (iScale : ℝ) := by
    unfold jH iScale; norm_num
  linarith

end PrimeGap186PhysicalIntegralBounds
