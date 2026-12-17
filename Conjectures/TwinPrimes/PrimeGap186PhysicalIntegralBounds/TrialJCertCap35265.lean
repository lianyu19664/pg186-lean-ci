import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap35265RChk

set_option Elab.async false

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186 Complex

private lemma cap35265PeMain_mem :
    ∀ pair ∈ cap35265PeMain, pair.1 < 112 ∧ ∀ e < 13,
      (pair.2.getD e (CBox.ofIBox (IBox.ofInt 0))).mem
        (((10 : ℝ) ^ e : ℂ) * shellGenPolyN 89525 (fun j => 8 * normWeightLo 35265 j) e
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1)) := by
  intro pair hp
  rcases List.mem_append.mp hp with hA | hB
  · exact cap35265PeMainA_mem pair hA
  · exact cap35265PeMainB_mem pair hB

private lemma cap35265PeMain_idx : cap35265PeMain.map Prod.fst = List.range 94 := by decide +kernel

private noncomputable def cap35265MaskVal : ℕ → ℝ
  | 0 => 1 | 1 => jAlphaPlus | 2 => -jC2 | 3 => jC1 | _ => jC0

private lemma cap35265Mask_mem (id : ℕ) : (cap35265MaskBox id).mem (cap35265MaskVal id) := by
  match id with
  | 0 => exact mem_maskOneBox
  | 1 => exact mem_maskAlphaPlusBox
  | 2 => exact mem_maskNegC2Box
  | 3 => exact mem_maskC1Box
  | _ + 4 => exact mem_maskC0Box

private lemma cap35265Mask_eq (id a b : ℕ) (h : id = 4 ∧ 87195 ≤ a ∧ b ≤ 89525) :
    ∀ r ∈ Finset.Ico a b, (if 87195 ≤ r ∧ r < 89525 then jC0 else 0) = cap35265MaskVal id := by
  intro r hr; rw [Finset.mem_Ico] at hr; rcases h with ⟨rfl, ha, hb⟩
  simp [cap35265MaskVal, show 87195 ≤ r ∧ r < 89525 by omega]

private def cap35265Mid1List : List ℤ := [1441387771697281, 1179944682619509, 966966991264427, 793276467572010, 651469913159384, 535568763287324, 440739154066516, 363068166049864, 299384744168739, 247115949403761, 204171951999387, 168853617457266, 139777938689526, 115817994393037, 96054542901044, 79736970420681, 66251702730763, 55096641463661, 45860566899759, 38206350303966, 31857325180519, 26586219286395, 22206155853428, 18563330798288, 15531024686209, 13004747887370, 10898269457546, 9140358013388, 7672118801110, 6444813328004, 5418073297471, 4558432928656, 3838121912934, 3234082083172, 2727150421080, 2301387377290, 1943523527882, 1642503265734, 1389108503895, 1175645574322, 995689314399, 843869974351, 715696031743, 607407682134, 515855179372, 438397929366]
private def cap35265Mid1Bound (m : ℕ) : ℤ := cap35265Mid1List.getD (m - 94) 0

private lemma cap35265Mid1_chk_0 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (0 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (0 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_1 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (2 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (2 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_2 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (4 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (4 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_3 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (6 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (6 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_4 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (8 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (8 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_5 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (10 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (10 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_6 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (12 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (12 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_7 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (14 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (14 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_8 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (16 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (16 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_9 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (18 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (18 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_10 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (20 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (20 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_11 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (22 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (22 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_12 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (24 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (24 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_13 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (26 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (26 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_14 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (28 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (28 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_15 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (30 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (30 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_16 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (32 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (32 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_17 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (34 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (34 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_18 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (36 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (36 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_19 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (38 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (38 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_20 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (40 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (40 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_21 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (42 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (42 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_22 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (44 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (44 + j)))) = true := by decide +kernel

private lemma cap35265Mid1_all_ok : ∀ m ∈ Finset.Ico 94 140, (evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 m cap35265TailBlocks)).hi ≤ cap35265Mid1Bound m := by
  intro m hm; rw [Finset.mem_Ico] at hm
  set i := m - 94
  have hmi : 94 + i = m := by omega
  rw [← hmi]
  by_cases h_0_23 : i < 22
  · by_cases h_0_11 : i < 10
    · by_cases h_0_5 : i < 4
      · by_cases h_0_2 : i < 2
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_0 (i - 0) (List.mem_range.mpr (by omega)))
          rwa [show 0 + (i - 0) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_1 (i - 2) (List.mem_range.mpr (by omega)))
          rwa [show 2 + (i - 2) = i by omega] at h
      · by_cases h_2_5 : i < 6
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_2 (i - 4) (List.mem_range.mpr (by omega)))
          rwa [show 4 + (i - 4) = i by omega] at h
        · by_cases h_3_5 : i < 8
          · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_3 (i - 6) (List.mem_range.mpr (by omega)))
            rwa [show 6 + (i - 6) = i by omega] at h
          · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_4 (i - 8) (List.mem_range.mpr (by omega)))
            rwa [show 8 + (i - 8) = i by omega] at h
    · by_cases h_5_11 : i < 16
      · by_cases h_5_8 : i < 12
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_5 (i - 10) (List.mem_range.mpr (by omega)))
          rwa [show 10 + (i - 10) = i by omega] at h
        · by_cases h_6_8 : i < 14
          · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_6 (i - 12) (List.mem_range.mpr (by omega)))
            rwa [show 12 + (i - 12) = i by omega] at h
          · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_7 (i - 14) (List.mem_range.mpr (by omega)))
            rwa [show 14 + (i - 14) = i by omega] at h
      · by_cases h_8_11 : i < 18
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_8 (i - 16) (List.mem_range.mpr (by omega)))
          rwa [show 16 + (i - 16) = i by omega] at h
        · by_cases h_9_11 : i < 20
          · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_9 (i - 18) (List.mem_range.mpr (by omega)))
            rwa [show 18 + (i - 18) = i by omega] at h
          · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_10 (i - 20) (List.mem_range.mpr (by omega)))
            rwa [show 20 + (i - 20) = i by omega] at h
  · by_cases h_11_23 : i < 34
    · by_cases h_11_17 : i < 28
      · by_cases h_11_14 : i < 24
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_11 (i - 22) (List.mem_range.mpr (by omega)))
          rwa [show 22 + (i - 22) = i by omega] at h
        · by_cases h_12_14 : i < 26
          · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_12 (i - 24) (List.mem_range.mpr (by omega)))
            rwa [show 24 + (i - 24) = i by omega] at h
          · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_13 (i - 26) (List.mem_range.mpr (by omega)))
            rwa [show 26 + (i - 26) = i by omega] at h
      · by_cases h_14_17 : i < 30
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_14 (i - 28) (List.mem_range.mpr (by omega)))
          rwa [show 28 + (i - 28) = i by omega] at h
        · by_cases h_15_17 : i < 32
          · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_15 (i - 30) (List.mem_range.mpr (by omega)))
            rwa [show 30 + (i - 30) = i by omega] at h
          · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_16 (i - 32) (List.mem_range.mpr (by omega)))
            rwa [show 32 + (i - 32) = i by omega] at h
    · by_cases h_17_23 : i < 40
      · by_cases h_17_20 : i < 36
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_17 (i - 34) (List.mem_range.mpr (by omega)))
          rwa [show 34 + (i - 34) = i by omega] at h
        · by_cases h_18_20 : i < 38
          · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_18 (i - 36) (List.mem_range.mpr (by omega)))
            rwa [show 36 + (i - 36) = i by omega] at h
          · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_19 (i - 38) (List.mem_range.mpr (by omega)))
            rwa [show 38 + (i - 38) = i by omega] at h
      · by_cases h_20_23 : i < 42
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_20 (i - 40) (List.mem_range.mpr (by omega)))
          rwa [show 40 + (i - 40) = i by omega] at h
        · by_cases h_21_23 : i < 44
          · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_21 (i - 42) (List.mem_range.mpr (by omega)))
            rwa [show 42 + (i - 42) = i by omega] at h
          · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_22 (i - 44) (List.mem_range.mpr (by omega)))
            rwa [show 44 + (i - 44) = i by omega] at h

private lemma cap35265Mid1_sum : ∑ m ∈ Finset.Ico 94 140, cap35265Mid1Bound m = 8123000188843963 := by decide +kernel
private lemma cap35265Mid2_ok : (evalMid2BoundBox140 cap35265RBd32).hi ≤ 512487101 := by decide +kernel
private lemma cap35265Hi_ok : (evalHiBoundBox cap35265RBd32).hi ≤ 1959207821 := by decide +kernel
private lemma cap35265Alias_ok : (evalAliasBoundBox cap35265RBd32).hi ≤ 1960698287 := by decide +kernel

theorem cap35265_lower : (702645106 : ℝ) / (10 : ℝ) ^ 9 ≤ jCapSum 89525 (normWeightLo 35265) jWeight35265 := by
  have hmeta := cap35265RBlks_meta
  have hW0 : ∀ s₁ s₂ r, r < 87195 ∨ 89525 ≤ r → jWeight35265 s₁ s₂ r = 0 := by
    intro s₁ s₂ r hr; unfold jWeight35265
    have hnot : ¬ (87195 ≤ r ∧ r < 89525) := by omega
    simp [hnot]
  have hblk_re : ∀ b ∈ cap35265RBlks.map (fun blk => (blk.a, blk.b, blk.lo)),
      (b.2.2 : ℝ) / (iScale : ℝ) ≤
      (cap35265PeMain.map (fun pair =>
        (if pair.1 = 0 then (1 : ℝ) else 2) *
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Ico b.1 b.2.1, (((jWeight35265 s₁ s₂ r / (10 : ℝ) ^ 20 : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) *
          (((pairTuples39 s₁ s₂).map (fun q =>
            (q.1 : ℂ) * blockGenPoly39 89525 (fun j => 8 * normWeightLo 35265 j) q.2
              (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum))).re)).sum := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨blk, hblk, rfl⟩
    have hm_ok := List.all_eq_true.mp hmeta.2.2.2.2.1 blk hblk
    unfold cap35265BlkMetaOk at hm_ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hm_ok
    rcases hm_ok with ⟨hab, hW, hb98, hWle, hrc1, hrc2, hmask, hsh0A, hsh0B, hsh1A, hsh1B, hsh2A, hsh2B⟩
    have hchk := cap35265RBlks_mr_chk blk hblk
    have hdist := dist_le_of_bounds hrc1 hrc2
    have hmeq := cap35265Mask_eq blk.mid blk.a blk.b hmask
    rcases mem_k012PolyBox hW hdist hsh0A hsh0B hsh1A hsh1B hsh2A hsh2B (L := 10) with ⟨p012, hlen012, hp012, herr012, _, hk012, _⟩
    have hmem_c : ∀ ms : List (ℕ × List CBox), (∀ pair ∈ ms, pair ∈ cap35265PeMain) →
        (ms.foldl (fun acc pair => acc.add (evalOneBlockAtFreqMR (cap35265PrecompMR blk) pair.1 (mkPsiPairs66 (evalPsiMat10Fast pair.2)))) (IBox.ofInt 0)).mem
          ((ms.map (fun pair =>
            (if pair.1 = 0 then (1 : ℝ) else 2) *
            (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
              (∑ r ∈ Finset.Ico blk.a blk.b, (((cap35265MaskVal blk.mid * k012Val s₁ r * k012Val s₂ r : ℝ) : ℂ) *
                (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) *
              (((pairTuples39 s₁ s₂).map (fun q =>
                (q.1 : ℂ) * blockGenPoly39 89525 (fun j => 8 * normWeightLo 35265 j) q.2
                  (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum)).re)).sum) := fun ms hsub =>
      mem_evalBlockMChunk10MR (N_tr := 89525) hab hW hb98 hWle (by decide) (by decide) hdist
        (cap35265Mask_mem blk.mid) (k012PolyBoxData_len ..) (fun s => k012PolyBoxData_getD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s)
        hlen012 hp012 herr012 hk012 ms (fun pair hp => cap35265PeMain_mem pair (hsub pair hp))
    have hc_sub : ∀ ms : List (ℕ × List CBox),
        (ms = cap35265PeC0 ∨ ms = cap35265PeC1 ∨ ms = cap35265PeC2 ∨ ms = cap35265PeC3) →
        ∀ pair ∈ ms, pair ∈ cap35265PeMain := by
      intro ms hms pair hp
      rw [← cap35265PeMain_chunks_eq]
      rcases hms with rfl | rfl | rfl | rfl <;> simp [hp]
    have hev0 := (hmem_c cap35265PeC0 (hc_sub _ (Or.inl rfl))).1
    have hev1 := (hmem_c cap35265PeC1 (hc_sub _ (Or.inr (Or.inl rfl)))).1
    have hev2 := (hmem_c cap35265PeC2 (hc_sub _ (Or.inr (Or.inr (Or.inl rfl))))).1
    have hev3 := (hmem_c cap35265PeC3 (hc_sub _ (Or.inr (Or.inr (Or.inr rfl))))).1
    have hsum_chunks :
        ((cap35265PeC0.map (fun pair => (if pair.1 = 0 then (1 : ℝ) else 2) * (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, (∑ r ∈ Finset.Ico blk.a blk.b, (((cap35265MaskVal blk.mid * k012Val s₁ r * k012Val s₂ r : ℝ) : ℂ) * (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) * (((pairTuples39 s₁ s₂).map (fun q => (q.1 : ℂ) * blockGenPoly39 89525 (fun j => 8 * normWeightLo 35265 j) q.2 (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum)).re)).sum) +
        ((cap35265PeC1.map (fun pair => (if pair.1 = 0 then (1 : ℝ) else 2) * (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, (∑ r ∈ Finset.Ico blk.a blk.b, (((cap35265MaskVal blk.mid * k012Val s₁ r * k012Val s₂ r : ℝ) : ℂ) * (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) * (((pairTuples39 s₁ s₂).map (fun q => (q.1 : ℂ) * blockGenPoly39 89525 (fun j => 8 * normWeightLo 35265 j) q.2 (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum)).re)).sum) +
        ((cap35265PeC2.map (fun pair => (if pair.1 = 0 then (1 : ℝ) else 2) * (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, (∑ r ∈ Finset.Ico blk.a blk.b, (((cap35265MaskVal blk.mid * k012Val s₁ r * k012Val s₂ r : ℝ) : ℂ) * (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) * (((pairTuples39 s₁ s₂).map (fun q => (q.1 : ℂ) * blockGenPoly39 89525 (fun j => 8 * normWeightLo 35265 j) q.2 (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum)).re)).sum) +
        ((cap35265PeC3.map (fun pair => (if pair.1 = 0 then (1 : ℝ) else 2) * (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, (∑ r ∈ Finset.Ico blk.a blk.b, (((cap35265MaskVal blk.mid * k012Val s₁ r * k012Val s₂ r : ℝ) : ℂ) * (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) * (((pairTuples39 s₁ s₂).map (fun q => (q.1 : ℂ) * blockGenPoly39 89525 (fun j => 8 * normWeightLo 35265 j) q.2 (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum)).re)).sum) =
        (cap35265PeMain.map (fun pair => (if pair.1 = 0 then (1 : ℝ) else 2) * (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, (∑ r ∈ Finset.Ico blk.a blk.b, (((cap35265MaskVal blk.mid * k012Val s₁ r * k012Val s₂ r : ℝ) : ℂ) * (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) * (((pairTuples39 s₁ s₂).map (fun q => (q.1 : ℂ) * blockGenPoly39 89525 (fun j => 8 * normWeightLo 35265 j) q.2 (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum)).re)).sum := by
      rw [← cap35265PeMain_chunks_eq]
      simp only [List.map_append, List.sum_append]
    have hchk_r : (blk.lo : ℝ) / (iScale : ℝ) ≤
        ((cap35265PeC0.foldl (fun acc pair => acc.add (evalOneBlockAtFreqMR (cap35265PrecompMR blk) pair.1 (mkPsiPairs66 (evalPsiMat10Fast pair.2)))) (IBox.ofInt 0)).lo : ℝ) / (iScale : ℝ) +
        ((cap35265PeC1.foldl (fun acc pair => acc.add (evalOneBlockAtFreqMR (cap35265PrecompMR blk) pair.1 (mkPsiPairs66 (evalPsiMat10Fast pair.2)))) (IBox.ofInt 0)).lo : ℝ) / (iScale : ℝ) +
        ((cap35265PeC2.foldl (fun acc pair => acc.add (evalOneBlockAtFreqMR (cap35265PrecompMR blk) pair.1 (mkPsiPairs66 (evalPsiMat10Fast pair.2)))) (IBox.ofInt 0)).lo : ℝ) / (iScale : ℝ) +
        ((cap35265PeC3.foldl (fun acc pair => acc.add (evalOneBlockAtFreqMR (cap35265PrecompMR blk) pair.1 (mkPsiPairs66 (evalPsiMat10Fast pair.2)))) (IBox.ofInt 0)).lo : ℝ) / (iScale : ℝ) := by
      have h1 := div_le_div_of_nonneg_right (Int.cast_le.mpr hchk) iScale_pos.le
      push_cast at h1; simpa only [add_div] using h1
    have hlo_le : (blk.lo : ℝ) / (iScale : ℝ) ≤ _ := by linarith [hchk_r, hev0, hev1, hev2, hev3, hsum_chunks]
    refine hlo_le.trans_eq (congrArg List.sum (List.map_congr_left fun pair _ => ?_))
    congr 1
    refine congrArg Complex.re (Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_)
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    congr 1
    exact congrArg Complex.ofReal (by unfold jWeight35265; rw [hmeq r hr]; ring)
  have hmain_sc : (306045135999200000000000000000000000000 : ℝ) / (iScale : ℝ) ≤
      ∑ m ∈ Finset.range 94, (if m = 0 then (1 : ℝ) else 2) *
        (jFreqTerm (2 * jH) (7 / 20000) 89525 (fun j => 8 * normWeightLo 35265 j)
          (fun s₁ s₂ r => jWeight35265 s₁ s₂ r / (10 : ℝ) ^ 20) m).re := by
    have h1 := sum_block_re_ge_jFreqTerm20 (N_tr := 89525) (K := 94) (A0 := 87195) (B0 := 89525)
      (by decide) (by decide) hW0 cap35265PeMain cap35265PeMain_idx
      (cap35265RBlks.map (fun blk => (blk.a, blk.b, blk.lo)))
      (by simp [hmeta.1])
      (by have h := hmeta.2.1; rw [List.getD_eq_getElem _ _ (by simp [hmeta.1]), List.getElem_map]; rw [List.getD_eq_getElem _ _ hmeta.1] at h; exact h)
      (by have hne := hmeta.1; have h := hmeta.2.2.1; rw [List.length_map, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]; rw [List.getD_eq_getElem _ _ (by omega)] at h; exact h)
      (fun b hb => by rcases List.mem_map.mp hb with ⟨blk, hblk, rfl⟩; have hm := List.all_eq_true.mp hmeta.2.2.2.2.1 blk hblk; unfold cap35265BlkMetaOk at hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.1)
      (fun i hi => by
        have hi' : i + 1 < cap35265RBlks.length := by simpa using hi
        have hl := of_decide_eq_true (List.all_eq_true.mp hmeta.2.2.2.1 i (List.mem_range.mpr (by omega)))
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hl
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_map]; exact hl)
      hblk_re
    have hsum_eq : ((cap35265RBlks.map (fun blk => (blk.a, blk.b, blk.lo))).map (fun b => b.2.2)).sum = 306045135999200000000000000000000000000 := by
      simpa [List.map_map] using hmeta.2.2.2.2.2
    rwa [hsum_eq] at h1
  have hblk_l1 : ∀ b ∈ cap35265RBlks.map (fun blk => (blk.a, blk.b, cap35265BlkL1 blk)), ∀ s₁ s₂ : Fin 11,
      ∑ r ∈ Finset.Ico b.1 b.2.1, |jWeight35265 s₁ s₂ r / (10 : ℝ) ^ 20| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤
        (b.2.2 s₁ s₂ : ℝ) / (iScale : ℝ) := by
    intro b hb s₁ s₂
    rcases List.mem_map.mp hb with ⟨blk, hblk, rfl⟩
    have hm_ok := List.all_eq_true.mp hmeta.2.2.2.2.1 blk hblk
    unfold cap35265BlkMetaOk at hm_ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hm_ok
    rcases hm_ok with ⟨hab, hW, hb98, hWle, hrc1, hrc2, hmask, hsh0A, hsh0B, hsh1A, hsh1B, hsh2A, hsh2B⟩
    have hdist := dist_le_of_bounds hrc1 hrc2
    have hmeq := cap35265Mask_eq blk.mid blk.a blk.b hmask
    have hmask_abs := IBox.abs_le_absHi (cap35265Mask_mem blk.mid)
    have hmask_nn : (0 : ℤ) ≤ (cap35265MaskBox blk.mid).absHi := by
      have h := (abs_nonneg (cap35265MaskVal blk.mid)).trans hmask_abs
      rw [le_div_iff₀ iScale_pos, zero_mul] at h; exact_mod_cast h
    rcases mem_k012PolyBox hW hdist hsh0A hsh0B hsh1A hsh1B hsh2A hsh2B (L := 10) with ⟨_, _, _, _, hk_nn, _, hkmax⟩
    have hl1 := mem_evalKernelL1BlockBox hab hb98 hmask_nn hmask_abs hk_nn hkmax s₁ s₂
    refine (le_of_eq (Finset.sum_congr rfl fun r hr => ?_)).trans hl1
    congr 1; exact congrArg abs (by unfold jWeight35265; rw [hmeq r hr]; ring)
  have hR : ∀ s₁ s₂ : Fin 11, ∑ r ∈ Finset.range 89525, |jWeight35265 s₁ s₂ r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤
      ((cap35265RBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) * (10 : ℝ) ^ 32 := by
    refine sum_rBd32_of_l1_blocks (N_tr := 89525) (A0 := 87195) (B0 := 89525) (by decide) (by decide) hW0
      (cap35265RBlks.map (fun blk => (blk.a, blk.b, cap35265BlkL1 blk)))
      (by simp [hmeta.1])
      (by have h := hmeta.2.1; rw [List.getD_eq_getElem _ _ (by simp [hmeta.1]), List.getElem_map]; rw [List.getD_eq_getElem _ _ hmeta.1] at h; exact h)
      (by have hne := hmeta.1; have h := hmeta.2.2.1; rw [List.length_map, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]; rw [List.getD_eq_getElem _ _ (by omega)] at h; exact h)
      (fun b hb => by rcases List.mem_map.mp hb with ⟨blk, hblk, rfl⟩; have hm := List.all_eq_true.mp hmeta.2.2.2.2.1 blk hblk; unfold cap35265BlkMetaOk at hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.1)
      (fun i hi => by
        have hi' : i + 1 < cap35265RBlks.length := by simpa using hi
        have hl := of_decide_eq_true (List.all_eq_true.mp hmeta.2.2.2.1 i (List.mem_range.mpr (by omega)))
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hl
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_map]; exact hl)
      hblk_l1 cap35265RBd32 (fun s₁ s₂ => by simpa [List.map_map] using cap35265RBd32_sum_ok s₁ s₂)
  have hb : ∀ m ∈ Finset.Ico 94 140,
      ‖jFreqTerm (2 * jH) (7 / 20000) 89525 (normWeightLo 35265) jWeight35265 m‖ ≤ (cap35265Mid1Bound m : ℝ) / (iScale : ℝ) := by
    intro m hm
    have hm140 : m < 140 := (Finset.mem_Ico.mp hm).2
    have htmeta := cap35265Tail_meta
    have htlink : ∀ i, i + 1 < cap35265TailBlocks.length →
        (cap35265TailBlocks.getD i (0, 0, 0, [])).2.1 = (cap35265TailBlocks.getD (i + 1) (0, 0, 0, [])).1 := fun i hi =>
      of_decide_eq_true (List.all_eq_true.mp htmeta.2.2.2 i (List.mem_range.mpr (by omega)))
    have hpe7 := (mem_evalCapPeMidFull140 (N_tr := 89525) hm140 (by decide) (normWeightLo_nonneg 35265) (fun j hj => normWeightLo_eq_of_lt (by decide : 0 < 35265) (lt_of_lt_of_le hj (by decide)))
      htmeta.1 htmeta.2.1 htmeta.2.2.1 htlink (fun blk hblk => by
        have h := cap35265TailBlocks_mem blk hblk
        exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)).2
    have hbd := mem_evalMid1TermBoxMid (C := 35265) (N_tr := 89525) (by decide) (normWeightLo_nonneg 35265) (normWeightLo_le (by decide : 0 < 35265)) (fun j hj => normWeightLo_eq_of_lt (by decide : 0 < 35265) (lt_of_lt_of_le hj (by decide)))
      jWeight35265 cap35265RBd32_nn hR hpe7
    exact hbd.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (cap35265Mid1_all_ok m hm)) iScale_pos.le)
  refine certifyCapLower_scale1 (C := 35265) (N_tr := 89525) (K := 94)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (normWeightLo_nonneg 35265) (fun _ _ h => normWeightLo_antitone (by decide : 0 < 35265) h) (jW0Lo_le (by decide : 0 < 35265)) (normWeightLo_le (by decide : 0 < 35265)) (fun j hj => normWeightLo_eq_of_lt (by decide : 0 < 35265) (lt_of_lt_of_le hj (by decide)))
    jWeight35265 cap35265RBd32 cap35265RBd32_nn hR hmain_sc hb ?_
  rw [cap35265Mid1_sum]
  have hm2 : ((evalMid2BoundBox140 cap35265RBd32).hi : ℝ) / (iScale : ℝ) ≤ (512487101 : ℝ) / (iScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr cap35265Mid2_ok) iScale_pos.le
  have hhi : ((evalHiBoundBox cap35265RBd32).hi : ℝ) / (iScale : ℝ) ≤ (1959207821 : ℝ) / (iScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr cap35265Hi_ok) iScale_pos.le
  have hal : ((evalAliasBoundBox cap35265RBd32).hi : ℝ) / (iScale : ℝ) ≤ (1960698287 : ℝ) / (iScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr cap35265Alias_ok) iScale_pos.le
  have hnum : (702645106 : ℝ) / (10 : ℝ) ^ 9 ≤
      (1 / ((2 * jH : ℕ) : ℝ)) * (((10 : ℝ) ^ 20 / (8 : ℝ) ^ 39) * ((306045135999200000000000000000000000000 : ℝ) / (iScale : ℝ))) -
      (1 / ((2 * jH : ℕ) : ℝ)) * (2 * ((8123000188843963 : ℤ) : ℝ) / (iScale : ℝ)) -
      (512487101 : ℝ) / (iScale : ℝ) -
      (1959207821 : ℝ) / (iScale : ℝ) -
      (1960698287 : ℝ) / (iScale : ℝ) := by
    unfold jH iScale; norm_num
  linarith

end PrimeGap186PhysicalIntegralBounds
