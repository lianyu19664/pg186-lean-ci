import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap49152RChk

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186 Complex

private lemma cap49152PeMain_mem :
    ∀ pair ∈ cap49152PeMain, pair.1 < 112 ∧ ∀ e < 13,
      (pair.2.getD e (CBox.ofIBox (IBox.ofInt 0))).mem
        (((10 : ℝ) ^ e : ℂ) * shellGenPolyN 98264 (fun j => 8 * normWeight 49152 j) e
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1)) := by
  intro pair hp
  rcases List.mem_append.mp hp with hA | hB
  · exact cap49152PeMainA_mem pair hA
  · exact cap49152PeMainB_mem pair hB

private lemma cap49152PeMain_idx : cap49152PeMain.map Prod.fst = List.range 108 := by decide +kernel

private noncomputable def cap49152MaskVal : ℕ → ℝ
  | 0 => 1 | 1 => jAlphaPlus | 2 => -jC2 | 3 => jC1 | _ => jC0

private lemma cap49152Mask_mem (id : ℕ) : (cap49152MaskBox id).mem (cap49152MaskVal id) := by
  match id with
  | 0 => exact mem_maskOneBox
  | 1 => exact mem_maskAlphaPlusBox
  | 2 => exact mem_maskNegC2Box
  | 3 => exact mem_maskC1Box
  | _ + 4 => exact mem_maskC0Box

private lemma cap49152Mask_eq (id a b : ℕ)
    (h : (id = 0 ∧ b ≤ 84931) ∨ (id = 1 ∧ 84931 ≤ a ∧ b ≤ 85162) ∨ (id = 2 ∧ 85162 ≤ a ∧ b ≤ 98264)) :
    ∀ r ∈ Finset.Ico a b, jMainMask r = cap49152MaskVal id := by
  intro r hr; rw [Finset.mem_Ico] at hr
  rcases h with ⟨rfl, hb⟩ | ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩
  · unfold jMainMask cap49152MaskVal; simp [show r < 84931 by omega]
  · unfold jMainMask cap49152MaskVal; simp [show ¬ r < 84931 by omega, show r < 85162 by omega]
  · unfold jMainMask cap49152MaskVal; simp [show ¬ r < 84931 by omega, show ¬ r < 85162 by omega, show r < 98264 by omega]

private def cap49152Mid1List : List ℤ := [8302839520688818, 6893094809071153, 5727912930497924, 4763965943594614, 3965761673722342, 3304197255944947, 2755386009424155, 2299703833882834, 1921012933993505, 1606029878424612, 1343810377981828, 1125328993147366, 943136137527046, 791077294343469, 664063302569804, 557882216992398, 469044963385644, 394658885332768, 332323727002762, 280046110512740, 236169177299353, 199314606798102, 168334866292880, 142273805779608, 120334091421358, 101850292968304, 86266622378262, 73118498230493, 62017293745683, 52637665733179, 44707040226100, 37996885628252]
private def cap49152Mid1Bound (m : ℕ) : ℤ := cap49152Mid1List.getD (m - 108) 0

private lemma cap49152Mid1_chk_0 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap49152RBd32 (evalCapPeMidFull140 (108 + (0 + j)) cap49152TailBlocks)).hi ≤ cap49152Mid1Bound (108 + (0 + j)))) = true := by decide +kernel
private lemma cap49152Mid1_chk_1 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap49152RBd32 (evalCapPeMidFull140 (108 + (2 + j)) cap49152TailBlocks)).hi ≤ cap49152Mid1Bound (108 + (2 + j)))) = true := by decide +kernel
private lemma cap49152Mid1_chk_2 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap49152RBd32 (evalCapPeMidFull140 (108 + (4 + j)) cap49152TailBlocks)).hi ≤ cap49152Mid1Bound (108 + (4 + j)))) = true := by decide +kernel
private lemma cap49152Mid1_chk_3 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap49152RBd32 (evalCapPeMidFull140 (108 + (6 + j)) cap49152TailBlocks)).hi ≤ cap49152Mid1Bound (108 + (6 + j)))) = true := by decide +kernel
private lemma cap49152Mid1_chk_4 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap49152RBd32 (evalCapPeMidFull140 (108 + (8 + j)) cap49152TailBlocks)).hi ≤ cap49152Mid1Bound (108 + (8 + j)))) = true := by decide +kernel
private lemma cap49152Mid1_chk_5 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap49152RBd32 (evalCapPeMidFull140 (108 + (10 + j)) cap49152TailBlocks)).hi ≤ cap49152Mid1Bound (108 + (10 + j)))) = true := by decide +kernel
private lemma cap49152Mid1_chk_6 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap49152RBd32 (evalCapPeMidFull140 (108 + (12 + j)) cap49152TailBlocks)).hi ≤ cap49152Mid1Bound (108 + (12 + j)))) = true := by decide +kernel
private lemma cap49152Mid1_chk_7 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap49152RBd32 (evalCapPeMidFull140 (108 + (14 + j)) cap49152TailBlocks)).hi ≤ cap49152Mid1Bound (108 + (14 + j)))) = true := by decide +kernel
private lemma cap49152Mid1_chk_8 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap49152RBd32 (evalCapPeMidFull140 (108 + (16 + j)) cap49152TailBlocks)).hi ≤ cap49152Mid1Bound (108 + (16 + j)))) = true := by decide +kernel
private lemma cap49152Mid1_chk_9 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap49152RBd32 (evalCapPeMidFull140 (108 + (18 + j)) cap49152TailBlocks)).hi ≤ cap49152Mid1Bound (108 + (18 + j)))) = true := by decide +kernel
private lemma cap49152Mid1_chk_10 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap49152RBd32 (evalCapPeMidFull140 (108 + (20 + j)) cap49152TailBlocks)).hi ≤ cap49152Mid1Bound (108 + (20 + j)))) = true := by decide +kernel
private lemma cap49152Mid1_chk_11 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap49152RBd32 (evalCapPeMidFull140 (108 + (22 + j)) cap49152TailBlocks)).hi ≤ cap49152Mid1Bound (108 + (22 + j)))) = true := by decide +kernel
private lemma cap49152Mid1_chk_12 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap49152RBd32 (evalCapPeMidFull140 (108 + (24 + j)) cap49152TailBlocks)).hi ≤ cap49152Mid1Bound (108 + (24 + j)))) = true := by decide +kernel
private lemma cap49152Mid1_chk_13 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap49152RBd32 (evalCapPeMidFull140 (108 + (26 + j)) cap49152TailBlocks)).hi ≤ cap49152Mid1Bound (108 + (26 + j)))) = true := by decide +kernel
private lemma cap49152Mid1_chk_14 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap49152RBd32 (evalCapPeMidFull140 (108 + (28 + j)) cap49152TailBlocks)).hi ≤ cap49152Mid1Bound (108 + (28 + j)))) = true := by decide +kernel
private lemma cap49152Mid1_chk_15 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap49152RBd32 (evalCapPeMidFull140 (108 + (30 + j)) cap49152TailBlocks)).hi ≤ cap49152Mid1Bound (108 + (30 + j)))) = true := by decide +kernel

private lemma cap49152Mid1_all_ok : ∀ m ∈ Finset.Ico 108 140, (evalMid1TermBoxMid cap49152RBd32 (evalCapPeMidFull140 m cap49152TailBlocks)).hi ≤ cap49152Mid1Bound m := by
  intro m hm; rw [Finset.mem_Ico] at hm
  set i := m - 108
  have hmi : 108 + i = m := by omega
  rw [← hmi]
  by_cases h_0_16 : i < 16
  · by_cases h_0_8 : i < 8
    · by_cases h_0_4 : i < 4
      · by_cases h_0_2 : i < 2
        · have h := of_decide_eq_true (List.all_eq_true.mp cap49152Mid1_chk_0 (i - 0) (List.mem_range.mpr (by omega)))
          rwa [show 0 + (i - 0) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap49152Mid1_chk_1 (i - 2) (List.mem_range.mpr (by omega)))
          rwa [show 2 + (i - 2) = i by omega] at h
      · by_cases h_2_4 : i < 6
        · have h := of_decide_eq_true (List.all_eq_true.mp cap49152Mid1_chk_2 (i - 4) (List.mem_range.mpr (by omega)))
          rwa [show 4 + (i - 4) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap49152Mid1_chk_3 (i - 6) (List.mem_range.mpr (by omega)))
          rwa [show 6 + (i - 6) = i by omega] at h
    · by_cases h_4_8 : i < 12
      · by_cases h_4_6 : i < 10
        · have h := of_decide_eq_true (List.all_eq_true.mp cap49152Mid1_chk_4 (i - 8) (List.mem_range.mpr (by omega)))
          rwa [show 8 + (i - 8) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap49152Mid1_chk_5 (i - 10) (List.mem_range.mpr (by omega)))
          rwa [show 10 + (i - 10) = i by omega] at h
      · by_cases h_6_8 : i < 14
        · have h := of_decide_eq_true (List.all_eq_true.mp cap49152Mid1_chk_6 (i - 12) (List.mem_range.mpr (by omega)))
          rwa [show 12 + (i - 12) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap49152Mid1_chk_7 (i - 14) (List.mem_range.mpr (by omega)))
          rwa [show 14 + (i - 14) = i by omega] at h
  · by_cases h_8_16 : i < 24
    · by_cases h_8_12 : i < 20
      · by_cases h_8_10 : i < 18
        · have h := of_decide_eq_true (List.all_eq_true.mp cap49152Mid1_chk_8 (i - 16) (List.mem_range.mpr (by omega)))
          rwa [show 16 + (i - 16) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap49152Mid1_chk_9 (i - 18) (List.mem_range.mpr (by omega)))
          rwa [show 18 + (i - 18) = i by omega] at h
      · by_cases h_10_12 : i < 22
        · have h := of_decide_eq_true (List.all_eq_true.mp cap49152Mid1_chk_10 (i - 20) (List.mem_range.mpr (by omega)))
          rwa [show 20 + (i - 20) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap49152Mid1_chk_11 (i - 22) (List.mem_range.mpr (by omega)))
          rwa [show 22 + (i - 22) = i by omega] at h
    · by_cases h_12_16 : i < 28
      · by_cases h_12_14 : i < 26
        · have h := of_decide_eq_true (List.all_eq_true.mp cap49152Mid1_chk_12 (i - 24) (List.mem_range.mpr (by omega)))
          rwa [show 24 + (i - 24) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap49152Mid1_chk_13 (i - 26) (List.mem_range.mpr (by omega)))
          rwa [show 26 + (i - 26) = i by omega] at h
      · by_cases h_14_16 : i < 30
        · have h := of_decide_eq_true (List.all_eq_true.mp cap49152Mid1_chk_14 (i - 28) (List.mem_range.mpr (by omega)))
          rwa [show 28 + (i - 28) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap49152Mid1_chk_15 (i - 30) (List.mem_range.mpr (by omega)))
          rwa [show 30 + (i - 30) = i by omega] at h

private lemma cap49152Mid1_sum : ∑ m ∈ Finset.Ico 108 140, cap49152Mid1Bound m = 49766297644542303 := by decide +kernel
private lemma cap49152Mid2_ok : (evalMid2BoundBox140 cap49152RBd32).hi ≤ 36912342014 := by decide +kernel
private lemma cap49152Hi_ok : (evalHiBoundBox cap49152RBd32).hi ≤ 134040803381 := by decide +kernel
private lemma cap49152Alias_ok : (evalAliasBoundBox cap49152RBd32).hi ≤ 165749082620 := by decide +kernel

theorem cap49152_lower : (469733365624 : ℝ) / (10 : ℝ) ^ 9 ≤ jCapSum 98264 (normWeight 49152) jWeight49152 := by
  have hmeta := cap49152RBlks_meta
  have hW0 : ∀ s₁ s₂ r, r < 0 ∨ 98264 ≤ r → jWeight49152 s₁ s₂ r = 0 := by
    intro s₁ s₂ r hr; unfold jWeight49152
    unfold jMainMask; simp [show ¬ r < 84931 by omega, show ¬ r < 85162 by omega, show ¬ r < 98264 by omega]
  have hblk_re : ∀ b ∈ cap49152RBlks.map (fun blk => (blk.a, blk.b, blk.lo)),
      (b.2.2 : ℝ) / (iScale : ℝ) ≤
      (cap49152PeMain.map (fun pair =>
        (if pair.1 = 0 then (1 : ℝ) else 2) *
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Ico b.1 b.2.1, (((jWeight49152 s₁ s₂ r / (10 : ℝ) ^ 20 : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) *
          (((pairTuples39 s₁ s₂).map (fun q =>
            (q.1 : ℂ) * blockGenPoly39 98264 (fun j => 8 * normWeight 49152 j) q.2
              (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum))).re)).sum := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨blk, hblk, rfl⟩
    have hm_ok := List.all_eq_true.mp hmeta.2.2.2.2.1 blk hblk
    unfold cap49152BlkMetaOk at hm_ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hm_ok
    rcases hm_ok with ⟨hab, hW, hb98, hWle, hrc1, hrc2, hmask, hsh0A, hsh0B, hsh1A, hsh1B⟩
    have hchk := of_decide_eq_true (cap49152RBlks_all_chk blk hblk)
    unfold cap49152BlkCheck at hchk
    dsimp only at hchk
    have hdist := dist_le_of_bounds hrc1 hrc2
    have hmeq := cap49152Mask_eq blk.mid blk.a blk.b hmask
    rcases mem_k0PolyBox hW hdist hsh0A hsh0B (L := 11) with ⟨p0, hlen0, hp0, herr0, _, hk0, _⟩
    rcases mem_k01PolyBox hW hdist hsh0A hsh0B hsh1A hsh1B (L := 11) with ⟨p01, hlen01, hp01, herr01, _, hk01, _⟩
    have hev := mem_evalDiffBlockMChunk10Tight (N_tr := 98264) hab hW hb98 hWle (by decide) hdist (cap49152Mask_mem blk.mid) hlen01 hlen0 hp01 hp0 herr01 herr0 hk01 hk0 cap49152PeMain cap49152PeMain_mem
    have hlo_le := (div_le_div_of_nonneg_right (Int.cast_le.mpr hchk) iScale_pos.le).trans hev.1
    refine hlo_le.trans_eq (congrArg List.sum (List.map_congr_left fun pair _ => ?_))
    congr 1
    refine congrArg Complex.re (Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_)
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    congr 1
    exact congrArg Complex.ofReal (by unfold jWeight49152; rw [hmeq r hr]; ring)
  have hmain_sc : (204597736601751800000000000000000000000000 : ℝ) / (iScale : ℝ) ≤
      ∑ m ∈ Finset.range 108, (if m = 0 then (1 : ℝ) else 2) *
        (jFreqTerm (2 * jH) (7 / 20000) 98264 (fun j => 8 * normWeight 49152 j)
          (fun s₁ s₂ r => jWeight49152 s₁ s₂ r / (10 : ℝ) ^ 20) m).re := by
    have h1 := sum_block_re_ge_jFreqTerm20 (N_tr := 98264) (K := 108) (A0 := 0) (B0 := 98264)
      (by decide) (by decide) hW0 cap49152PeMain cap49152PeMain_idx
      (cap49152RBlks.map (fun blk => (blk.a, blk.b, blk.lo)))
      (by simp [hmeta.1])
      (by have h := hmeta.2.1; rw [List.getD_eq_getElem _ _ (by simp [hmeta.1]), List.getElem_map]; rw [List.getD_eq_getElem _ _ hmeta.1] at h; exact h)
      (by have hne := hmeta.1; have h := hmeta.2.2.1; rw [List.length_map, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]; rw [List.getD_eq_getElem _ _ (by omega)] at h; exact h)
      (fun b hb => by rcases List.mem_map.mp hb with ⟨blk, hblk, rfl⟩; have hm := List.all_eq_true.mp hmeta.2.2.2.2.1 blk hblk; unfold cap49152BlkMetaOk at hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.1)
      (fun i hi => by
        have hi' : i + 1 < cap49152RBlks.length := by simpa using hi
        have hl := of_decide_eq_true (List.all_eq_true.mp hmeta.2.2.2.1 i (List.mem_range.mpr (by omega)))
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hl
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_map]; exact hl)
      hblk_re
    have hsum_eq : ((cap49152RBlks.map (fun blk => (blk.a, blk.b, blk.lo))).map (fun b => b.2.2)).sum = 204597736601751800000000000000000000000000 := by
      simpa [List.map_map] using hmeta.2.2.2.2.2
    rwa [hsum_eq] at h1
  have hblk_l1 : ∀ b ∈ cap49152RBlks.map (fun blk => (blk.a, blk.b, cap49152BlkL1 blk)), ∀ s₁ s₂ : Fin 11,
      ∑ r ∈ Finset.Ico b.1 b.2.1, |jWeight49152 s₁ s₂ r / (10 : ℝ) ^ 20| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤
        (b.2.2 s₁ s₂ : ℝ) / (iScale : ℝ) := by
    intro b hb s₁ s₂
    rcases List.mem_map.mp hb with ⟨blk, hblk, rfl⟩
    have hm_ok := List.all_eq_true.mp hmeta.2.2.2.2.1 blk hblk
    unfold cap49152BlkMetaOk at hm_ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hm_ok
    rcases hm_ok with ⟨hab, hW, hb98, hWle, hrc1, hrc2, hmask, hsh0A, hsh0B, hsh1A, hsh1B⟩
    have hdist := dist_le_of_bounds hrc1 hrc2
    have hmeq := cap49152Mask_eq blk.mid blk.a blk.b hmask
    have hmask_abs := IBox.abs_le_absHi (cap49152Mask_mem blk.mid)
    have hmask_nn : (0 : ℤ) ≤ (cap49152MaskBox blk.mid).absHi := by
      have h := (abs_nonneg (cap49152MaskVal blk.mid)).trans hmask_abs
      rw [le_div_iff₀ iScale_pos, zero_mul] at h; exact_mod_cast h
    rcases mem_k0PolyBox hW hdist hsh0A hsh0B (L := 11) with ⟨_, _, _, _, hk0_nn, _, hk0_max⟩
    rcases mem_shellPolyTruncBox (by decide : 89197 ≤ 95599) (by decide : 95599 ≤ 98264) hW hdist hsh1A hsh1B (L := 11) with ⟨_, _, _, _, hk1_nn, _, hk1_max⟩
    dsimp only [shellCapOfId] at hk1_max
    have hl1 := mem_evalKernelDiffL1BlockBox hab hb98 hmask_nn hmask_abs hk0_nn hk1_nn hk0_max hk1_max s₁ s₂
    refine (le_of_eq (Finset.sum_congr rfl fun r hr => ?_)).trans hl1
    congr 1; exact congrArg abs (by unfold jWeight49152 trialKernel01; rw [hmeq r hr]; ring)
  have hR : ∀ s₁ s₂ : Fin 11, ∑ r ∈ Finset.range 98264, |jWeight49152 s₁ s₂ r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤
      ((cap49152RBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) * (10 : ℝ) ^ 32 := by
    refine sum_rBd32_of_l1_blocks (N_tr := 98264) (A0 := 0) (B0 := 98264) (by decide) (by decide) hW0
      (cap49152RBlks.map (fun blk => (blk.a, blk.b, cap49152BlkL1 blk)))
      (by simp [hmeta.1])
      (by have h := hmeta.2.1; rw [List.getD_eq_getElem _ _ (by simp [hmeta.1]), List.getElem_map]; rw [List.getD_eq_getElem _ _ hmeta.1] at h; exact h)
      (by have hne := hmeta.1; have h := hmeta.2.2.1; rw [List.length_map, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]; rw [List.getD_eq_getElem _ _ (by omega)] at h; exact h)
      (fun b hb => by rcases List.mem_map.mp hb with ⟨blk, hblk, rfl⟩; have hm := List.all_eq_true.mp hmeta.2.2.2.2.1 blk hblk; unfold cap49152BlkMetaOk at hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.1)
      (fun i hi => by
        have hi' : i + 1 < cap49152RBlks.length := by simpa using hi
        have hl := of_decide_eq_true (List.all_eq_true.mp hmeta.2.2.2.1 i (List.mem_range.mpr (by omega)))
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hl
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_map]; exact hl)
      hblk_l1 cap49152RBd32 (fun s₁ s₂ => by simpa [List.map_map] using cap49152RBd32_sum_ok s₁ s₂)
  have hb : ∀ m ∈ Finset.Ico 108 140,
      ‖jFreqTerm (2 * jH) (7 / 20000) 98264 (normWeight 49152) jWeight49152 m‖ ≤ (cap49152Mid1Bound m : ℝ) / (iScale : ℝ) := by
    intro m hm
    have hm140 : m < 140 := (Finset.mem_Ico.mp hm).2
    have htmeta := cap49152Tail_meta
    have htlink : ∀ i, i + 1 < cap49152TailBlocks.length →
        (cap49152TailBlocks.getD i (0, 0, 0, [])).2.1 = (cap49152TailBlocks.getD (i + 1) (0, 0, 0, [])).1 := fun i hi =>
      of_decide_eq_true (List.all_eq_true.mp htmeta.2.2.2 i (List.mem_range.mpr (by omega)))
    have hpe7 := (mem_evalCapPeMidFull140 (N_tr := 98264) hm140 (by decide) (normWeight_nonneg_cap 49152) (fun j hj => normWeight_eq_of_lt (by decide : 0 < 49152) (lt_of_lt_of_le hj (by decide)))
      htmeta.1 htmeta.2.1 htmeta.2.2.1 htlink (fun blk hblk => by
        have h := cap49152TailBlocks_mem blk hblk
        exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)).2
    have hbd := mem_evalMid1TermBoxMid (C := 49152) (N_tr := 98264) (by decide) (normWeight_nonneg_cap 49152) (fun _ => le_rfl) (fun j hj => normWeight_eq_of_lt (by decide : 0 < 49152) (lt_of_lt_of_le hj (by decide)))
      jWeight49152 cap49152RBd32_nn hR hpe7
    exact hbd.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (cap49152Mid1_all_ok m hm)) iScale_pos.le)
  refine certifyCapLower_scale1 (C := 49152) (N_tr := 98264) (K := 108)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (normWeight_nonneg_cap 49152) (fun _ _ h => normWeight_antitone_cap (by decide : 0 < 49152) h) (jW0_le (by decide : 0 < 49152)) (fun _ => le_rfl) (fun j hj => normWeight_eq_of_lt (by decide : 0 < 49152) (lt_of_lt_of_le hj (by decide)))
    jWeight49152 cap49152RBd32 cap49152RBd32_nn hR hmain_sc hb ?_
  rw [cap49152Mid1_sum]
  have hm2 : ((evalMid2BoundBox140 cap49152RBd32).hi : ℝ) / (iScale : ℝ) ≤ (36912342014 : ℝ) / (iScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr cap49152Mid2_ok) iScale_pos.le
  have hhi : ((evalHiBoundBox cap49152RBd32).hi : ℝ) / (iScale : ℝ) ≤ (134040803381 : ℝ) / (iScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr cap49152Hi_ok) iScale_pos.le
  have hal : ((evalAliasBoundBox cap49152RBd32).hi : ℝ) / (iScale : ℝ) ≤ (165749082620 : ℝ) / (iScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr cap49152Alias_ok) iScale_pos.le
  have hnum : (469733365624 : ℝ) / (10 : ℝ) ^ 9 ≤
      (1 / ((2 * jH : ℕ) : ℝ)) * (((10 : ℝ) ^ 20 / (8 : ℝ) ^ 39) * ((204597736601751800000000000000000000000000 : ℝ) / (iScale : ℝ))) -
      (1 / ((2 * jH : ℕ) : ℝ)) * (2 * ((49766297644542303 : ℤ) : ℝ) / (iScale : ℝ)) -
      (36912342014 : ℝ) / (iScale : ℝ) -
      (134040803381 : ℝ) / (iScale : ℝ) -
      (165749082620 : ℝ) / (iScale : ℝ) := by
    unfold jH iScale; norm_num
  linarith

end PrimeGap186PhysicalIntegralBounds
