import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap35419RChkB

set_option Elab.async false

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186 Complex

private lemma cap35419RBlk_chk_8_a : cap35419BlkCheck (cap35419RBlks.getD 16 cap35419RBlkDef) = true := by decide +kernel
private lemma cap35419RBlk_chk_8_b : cap35419BlkCheck (cap35419RBlks.getD 17 cap35419RBlkDef) = true := by decide +kernel
private lemma cap35419RBlk_chk_8 : (List.range 2).all (fun j => cap35419BlkCheck (cap35419RBlks.getD (16 + j) cap35419RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap35419RBlk_chk_8_a, cap35419RBlk_chk_8_b⟩
private lemma cap35419RBlk_chk_9_a : cap35419BlkCheck (cap35419RBlks.getD 18 cap35419RBlkDef) = true := by decide +kernel
private lemma cap35419RBlk_chk_9_b : cap35419BlkCheck (cap35419RBlks.getD 19 cap35419RBlkDef) = true := by decide +kernel
private lemma cap35419RBlk_chk_9 : (List.range 2).all (fun j => cap35419BlkCheck (cap35419RBlks.getD (18 + j) cap35419RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap35419RBlk_chk_9_a, cap35419RBlk_chk_9_b⟩
private lemma cap35419RBlk_chk_10_a : cap35419BlkCheck (cap35419RBlks.getD 20 cap35419RBlkDef) = true := by decide +kernel
private lemma cap35419RBlk_chk_10_b : cap35419BlkCheck (cap35419RBlks.getD 21 cap35419RBlkDef) = true := by decide +kernel
private lemma cap35419RBlk_chk_10 : (List.range 2).all (fun j => cap35419BlkCheck (cap35419RBlks.getD (20 + j) cap35419RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap35419RBlk_chk_10_a, cap35419RBlk_chk_10_b⟩

lemma cap35419RBlks_all_chk : ∀ blk ∈ cap35419RBlks, cap35419BlkCheck blk = true := by
  have hlen : cap35419RBlks.length = 22 := by decide
  intro blk hblk
  rcases List.mem_iff_getElem.mp hblk with ⟨k, hk, rfl⟩
  rw [← List.getD_eq_getElem cap35419RBlks cap35419RBlkDef hk]
  by_cases h_0_11 : k < 10
  · by_cases h_0_5 : k < 4
    · by_cases h_0_2 : k < 2
      · have h := List.all_eq_true.mp cap35419RBlk_chk_0 (k - 0) (List.mem_range.mpr (by omega))
        rwa [show 0 + (k - 0) = k by omega] at h
      · have h := List.all_eq_true.mp cap35419RBlk_chk_1 (k - 2) (List.mem_range.mpr (by omega))
        rwa [show 2 + (k - 2) = k by omega] at h
    · by_cases h_2_5 : k < 6
      · have h := List.all_eq_true.mp cap35419RBlk_chk_2 (k - 4) (List.mem_range.mpr (by omega))
        rwa [show 4 + (k - 4) = k by omega] at h
      · by_cases h_3_5 : k < 8
        · have h := List.all_eq_true.mp cap35419RBlk_chk_3 (k - 6) (List.mem_range.mpr (by omega))
          rwa [show 6 + (k - 6) = k by omega] at h
        · have h := List.all_eq_true.mp cap35419RBlk_chk_4 (k - 8) (List.mem_range.mpr (by omega))
          rwa [show 8 + (k - 8) = k by omega] at h
  · by_cases h_5_11 : k < 16
    · by_cases h_5_8 : k < 12
      · have h := List.all_eq_true.mp cap35419RBlk_chk_5 (k - 10) (List.mem_range.mpr (by omega))
        rwa [show 10 + (k - 10) = k by omega] at h
      · by_cases h_6_8 : k < 14
        · have h := List.all_eq_true.mp cap35419RBlk_chk_6 (k - 12) (List.mem_range.mpr (by omega))
          rwa [show 12 + (k - 12) = k by omega] at h
        · have h := List.all_eq_true.mp cap35419RBlk_chk_7 (k - 14) (List.mem_range.mpr (by omega))
          rwa [show 14 + (k - 14) = k by omega] at h
    · by_cases h_8_11 : k < 18
      · have h := List.all_eq_true.mp cap35419RBlk_chk_8 (k - 16) (List.mem_range.mpr (by omega))
        rwa [show 16 + (k - 16) = k by omega] at h
      · by_cases h_9_11 : k < 20
        · have h := List.all_eq_true.mp cap35419RBlk_chk_9 (k - 18) (List.mem_range.mpr (by omega))
          rwa [show 18 + (k - 18) = k by omega] at h
        · have h := List.all_eq_true.mp cap35419RBlk_chk_10 (k - 20) (List.mem_range.mpr (by omega))
          rwa [show 20 + (k - 20) = k by omega] at h

private def cap35419RBd32List : List (List ℤ) := [
  [15223116863290932154, 1044689190052064512687, 3968756080553160204379, 10469697633572526398904, 6189640676672595434402, 3462014942033890046122, 24489177641460150319402, 68698624738153655407108, 39131465287508471673734, 15766616623177953067269, 18735313922515175805648],
  [1044689190052064477149, 73152574505359773901315, 288064329205150510270823, 760274286544569437411663, 419577117987795577420492, 268378949669641523294328, 1741863209011033553717386, 4849920928686376378777917, 2827846501235989531361217, 1142504868419059338646144, 1284955439580941087948226],
  [3968756080553160064058, 288064329205150510213345, 1207010687224715623524834, 3187966903302822102666153, 1586512459536161312249054, 1242095846316885570718342, 7052564275129724106916309, 19379826495383812922131719, 11762770039700736267637126, 4774407523626487391979722, 4877507620705579798541234],
  [10469697633572526034233, 760274286544569437114674, 3187966903302822102332760, 8420202204370887522533225, 4180753815901325636824407, 3283904159011127618866427, 18619730301641820742806887, 51157247574661013888814439, 31065479752319481570889689, 12609640755369621312158107, 12866656248116562528828126],
  [6189640676672595242215, 419577117987795577281453, 1586512459536161312111035, 4180753815901325637065766, 3117582715034007043716942, 1394758783424784658374344, 9819066580165344728637593, 27572215200179856054350969, 15634234032592762840685187, 6320462309154367593712768, 7647321225000869981397503],
  [3462014942033889881576, 268378949669641523214528, 1242095846316885570703369, 3283904159011127619101331, 1394758783424784658418694, 1459762825105573142442701, 6883890678698327761215846, 18512238252629389424140185, 11972426137018441824906416, 4895048325820213632018562, 4249301742667603292945390],
  [24489177641460149518288, 1741863209011033552983667, 7052564275129724105958338, 18619730301641820742360465, 9819066580165344727801655, 6883890678698327760581617, 41990799402222557527664518, 116232715996251549246403229, 69003670297952346235349909, 27937691151428636210036101, 30110894296864722402356442],
  [68698624738153653230612, 4849920928686376376651923, 19379826495383812919145400, 51157247574661013886791666, 27572215200179856051621465, 18512238252629389422072552, 116232715996251549244761125, 322635000514637570816097162, 189912033877860576827489163, 76814284124996836839697051, 84483472231250636499265445],
  [39131465287508470334941, 2827846501235989530138217, 11762770039700736266029642, 31065479752319481569873326, 15634234032592762839239391, 11972426137018441823751374, 69003670297952346234752453, 189912033877860576828622861, 114729255634921633655897351, 46541899098600900635742193, 48095667116356579928802846],
  [15766616623177952536280, 1142504868419059338173945, 4774407523626487391424384, 12609640755369621311898919, 6320462309154367593131728, 4895048325820213631605163, 27937691151428636210064618, 76814284124996836840931459, 46541899098600900636296641, 18888267754459639988446784, 19378381709786133287908544],
  [18735313922515175285891, 1284955439580941087409976, 4877507620705579797803495, 12866656248116562528579597, 7647321225000869980736288, 4249301742667603292513660, 30110894296864722402524672, 84483472231250636500832688, 48095667116356579929512242, 19378381709786133288028323, 23059559179482839332624356]
]
def cap35419RBd32 (s₁ s₂ : Fin 11) : ℤ := (cap35419RBd32List.getD s₁.1 []).getD s₂.1 0

lemma cap35419RBd32_nn : ∀ s₁ s₂ : Fin 11, 0 ≤ cap35419RBd32 s₁ s₂ := by decide +kernel

private def cap35419RowLe : List ℤ → List ℤ → Bool
  | [], _ => true
  | a :: as, b :: bs => decide (a ≤ b) && cap35419RowLe as bs
  | _ :: _, [] => false

private def cap35419MatLe : List (List ℤ) → List (List ℤ) → Bool
  | [], _ => true
  | r :: rs, s :: ss => cap35419RowLe r s && cap35419MatLe rs ss
  | _ :: _, [] => false

private lemma cap35419RowLe_getD : ∀ (r s : List ℤ) (j : ℕ),
    cap35419RowLe r s = true → 0 ≤ s.getD j 0 → r.getD j 0 ≤ s.getD j 0
  | [], _, _, _, h0 => by simpa using h0
  | a :: as, b :: bs, 0, h, _ => by
      simp only [cap35419RowLe, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa using h.1
  | a :: as, b :: bs, j + 1, h, h0 => by
      simp only [cap35419RowLe, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa using cap35419RowLe_getD as bs j h.2 (by simpa using h0)
  | _ :: _, [], _, h, _ => by simp [cap35419RowLe] at h

private lemma cap35419MatLe_get : ∀ (A B : List (List ℤ)) (i j : ℕ),
    cap35419MatLe A B = true → 0 ≤ (B.getD i []).getD j 0 →
    (A.getD i []).getD j 0 ≤ (B.getD i []).getD j 0
  | [], _, _, _, _, h0 => by simpa using h0
  | r :: rs, s :: ss, 0, j, h, h0 => by
      simp only [cap35419MatLe, Bool.and_eq_true] at h
      simpa using cap35419RowLe_getD r s j h.1 (by simpa using h0)
  | r :: rs, s :: ss, i + 1, j, h, h0 => by
      simp only [cap35419MatLe, Bool.and_eq_true] at h
      simpa using cap35419MatLe_get rs ss i j h.2 (by simpa using h0)
  | _ :: _, [], _, _, h, _ => by simp [cap35419MatLe] at h

private lemma cap35419L1Fold_ok : cap35419MatLe (cap35419L1Fold cap35419RBlks_0) cap35419RBd32List = true := by decide +kernel

lemma cap35419RBd32_sum_ok : ∀ s₁ s₂ : Fin 11, (cap35419RBlks.map (fun b => cdivNat (cap35419BlkL1 b s₁ s₂) 1000000000000)).sum ≤ cap35419RBd32 s₁ s₂ := by
  intro s₁ s₂
  have hle : cap35419MatGet (cap35419L1Fold cap35419RBlks_0) s₁ s₂ ≤ cap35419RBd32 s₁ s₂ :=
    cap35419MatLe_get (cap35419L1Fold cap35419RBlks_0) cap35419RBd32List s₁.1 s₂.1 cap35419L1Fold_ok (cap35419RBd32_nn s₁ s₂)
  have hfold := cap35419MatGet_foldl cap35419RBlks_0 [] s₁ s₂
  have h0 : cap35419MatGet [] s₁ s₂ = 0 := by simp [cap35419MatGet]
  change (cap35419RBlks_0.map (fun b => cdivNat (cap35419BlkL1 b s₁ s₂) 1000000000000)).sum ≤ cap35419RBd32 s₁ s₂
  unfold cap35419L1Fold at hle
  linarith

end PrimeGap186PhysicalIntegralBounds
