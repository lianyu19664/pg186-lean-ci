import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap35419PeA
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap35419PeB

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186 Complex

def cap35419PeMain : List (ℕ × List CBox) := cap35419PeMainA ++ cap35419PeMainB

private def cap35419MaskBox : ℕ → IBox
  | 0 => maskOneBox | 1 => maskAlphaPlusBox | 2 => maskNegC2Box | 3 => maskC1Box | _ => maskC0Box

private structure Cap35419RBlk where
  a : ℕ
  b : ℕ
  rc : ℕ
  W : ℕ
  mid : ℕ
  sh0 : ℕ × ℕ × ℕ × ℕ
  sh1 : ℕ × ℕ × ℕ × ℕ
  sh2 : ℕ × ℕ × ℕ × ℕ
  lo : ℤ

private def cap35419RBlkDef : Cap35419RBlk := ⟨0, 0, 0, 1, 0, (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), 0⟩

private def cap35419RBlks_0 : List Cap35419RBlk := [
  ⟨87250, 87476, 87363, 113, 3, (0, 0, 1, 14), (1, 14, 1, 27), (1, 27, 1, 29), 3941986889561827463112800459165459401473⟩,
  ⟨87476, 87488, 87482, 6, 3, (0, 0, 1, 14), (1, 14, 1, 26), (1, 26, 1, 29), 205240820060131589930276331091669046887⟩,
  ⟨87488, 87708, 87598, 110, 3, (0, 0, 1, 13), (1, 13, 1, 26), (1, 26, 1, 29), 3690309454521030045989559569120462522785⟩,
  ⟨87708, 87907, 87807, 100, 3, (0, 0, 1, 12), (1, 12, 1, 26), (1, 26, 1, 29), 3220214726509140970573473527232012801868⟩,
  ⟨87907, 88086, 87996, 90, 3, (0, 0, 1, 11), (1, 11, 1, 26), (1, 26, 1, 29), 2801616441002858533890568322771294603735⟩,
  ⟨88086, 88136, 88111, 25, 3, (0, 0, 1, 10), (1, 10, 1, 26), (1, 26, 1, 29), 766598707803139345450681052255731987146⟩,
  ⟨88136, 88247, 88191, 56, 3, (0, 0, 1, 10), (1, 10, 1, 26), (1, 26, 1, 28), 1677043967680607818565399507388681508968⟩,
  ⟨88247, 88332, 88289, 43, 3, (0, 0, 1, 9), (1, 9, 1, 26), (1, 26, 1, 28), 1261193186274432041689104075673033932582⟩,
  ⟨88332, 88392, 88362, 30, 3, (0, 0, 1, 9), (1, 9, 1, 25), (1, 25, 1, 28), 878281972138152294216500565135323451421⟩,
  ⟨88392, 88523, 88457, 66, 3, (0, 0, 1, 8), (1, 8, 1, 25), (1, 25, 1, 28), 1883330375377490374496226778579453423148⟩,
  ⟨88523, 88641, 88582, 59, 3, (0, 0, 1, 7), (1, 7, 1, 25), (1, 25, 1, 28), 1656463916374702145389165273584152528053⟩,
  ⟨88641, 88747, 88694, 53, 3, (0, 0, 1, 6), (1, 6, 1, 25), (1, 25, 1, 28), 1455956099926782502223068109431967325720⟩,
  ⟨88747, 88843, 88795, 48, 3, (0, 0, 1, 5), (1, 5, 1, 25), (1, 25, 1, 28), 1292616628793924507874282438528868198788⟩,
  ⟨88843, 88929, 88886, 43, 3, (0, 0, 1, 4), (1, 4, 1, 25), (1, 25, 1, 28), 1137143673929944921775299485126385461487⟩,
  ⟨88929, 89007, 88968, 39, 3, (0, 0, 1, 3), (1, 3, 1, 25), (1, 25, 1, 28), 1014457043714387968854583843873937549219⟩,
  ⟨89007, 89077, 89042, 35, 3, (0, 0, 1, 2), (1, 2, 1, 25), (1, 25, 1, 28), 896804962501572841841469795406799263210⟩,
  ⟨89077, 89103, 89090, 13, 3, (0, 0, 1, 1), (1, 1, 1, 25), (1, 25, 1, 28), 329837076969825312371265338876160257251⟩,
  ⟨89103, 89140, 89121, 19, 3, (0, 0, 1, 1), (1, 1, 1, 24), (1, 24, 1, 28), 466348896689309694556385767926476237656⟩,
  ⟨89140, 89191, 89165, 26, 3, (0, 0, 1, 0), (1, 0, 1, 24), (1, 24, 1, 28), 636982069938496916369778998111835484355⟩,
  ⟨89191, 89197, 89194, 3, 3, (0, 0, 1, 0), (1, 0, 1, 24), (1, 24, 1, 27), 74496568580332932013588350804868389810⟩,
  ⟨89197, 89798, 89497, 301, 3, (0, 0, 0, 0), (0, 0, 1, 24), (1, 24, 1, 27), 6999996477063490038922456913126351497129⟩,
  ⟨89798, 89915, 89856, 59, 3, (0, 0, 0, 0), (0, 0, 1, 23), (1, 23, 1, 27), 1259011246936021094058920971970056304202⟩
]
private def cap35419RBlks : List Cap35419RBlk := cap35419RBlks_0

private def cap35419BlkL1 (blk : Cap35419RBlk) (s₁ s₂ : Fin 11) : ℤ :=
  let mAbs := (cap35419MaskBox blk.mid).absHi
  let r012 := k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  (evalKernelL1BlockBox blk.a blk.b mAbs r012.2.2 s₁ s₂).hi

private def cap35419BlkL1Mat (blk : Cap35419RBlk) : List (List ℤ) :=
  let mAbs := (cap35419MaskBox blk.mid).absHi
  let r012 := k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      cdivNat (evalKernelL1BlockBox blk.a blk.b mAbs r012.2.2 s₁ s₂).hi 1000000000000

private def cap35419MatAdd (A B : List (List ℤ)) : List (List ℤ) :=
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      ((A.getD s₁.1 []).getD s₂.1 0) + ((B.getD s₁.1 []).getD s₂.1 0)
private def cap35419MatGet (A : List (List ℤ)) (s₁ s₂ : Fin 11) : ℤ := (A.getD s₁.1 []).getD s₂.1 0
private def cap35419L1Fold (xs : List Cap35419RBlk) : List (List ℤ) :=
  xs.foldl (fun acc b => cap35419MatAdd acc (cap35419BlkL1Mat b)) []

private lemma cap35419MatGet_add (A B : List (List ℤ)) (s₁ s₂ : Fin 11) :
    cap35419MatGet (cap35419MatAdd A B) s₁ s₂ = cap35419MatGet A s₁ s₂ + cap35419MatGet B s₁ s₂ := by
  unfold cap35419MatGet cap35419MatAdd
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rfl

private lemma cap35419MatGet_blkL1Mat (blk : Cap35419RBlk) (s₁ s₂ : Fin 11) :
    cap35419MatGet (cap35419BlkL1Mat blk) s₁ s₂ = cdivNat (cap35419BlkL1 blk s₁ s₂) 1000000000000 := by
  unfold cap35419MatGet cap35419BlkL1Mat cap35419BlkL1
  dsimp only
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rfl

private lemma cap35419MatGet_foldl (xs : List Cap35419RBlk) (init : List (List ℤ)) (s₁ s₂ : Fin 11) :
    cap35419MatGet (xs.foldl (fun acc b => cap35419MatAdd acc (cap35419BlkL1Mat b)) init) s₁ s₂ =
      cap35419MatGet init s₁ s₂ + (xs.map (fun b => cdivNat (cap35419BlkL1 b s₁ s₂) 1000000000000)).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, cap35419MatGet_add, cap35419MatGet_blkL1Mat]
    ring

private def cap35419BlkCheck (blk : Cap35419RBlk) : Bool :=
  let r012 := k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  let ev := evalBlockMChunk10Tight blk.a blk.b blk.rc blk.W 10 16 35 (cap35419MaskBox blk.mid) r012.1 r012.2.1 cap35419PeMain
  decide (blk.lo ≤ ev.lo)

private def cap35419BlkMetaOk (blk : Cap35419RBlk) : Bool :=
  decide (blk.a ≤ blk.b) && (decide (0 < blk.W) && (decide (blk.b ≤ 98264) && (decide (blk.W ≤ 1400) && (decide (blk.rc ≤ blk.a + blk.W) && (decide (blk.b ≤ blk.rc + blk.W + 1) && ((decide (blk.mid = 3) && (decide (87250 ≤ blk.a) && (decide (blk.b ≤ 89915)))) && (checkMpRadialEval 0 blk.sh0.1 blk.sh0.2.1 0 blk.a blk.b && (checkMpRadialEval 0 blk.sh0.2.2.1 blk.sh0.2.2.2 89197 blk.a blk.b && (checkMpRadialEval 1 blk.sh1.1 blk.sh1.2.1 89197 blk.a blk.b && (checkMpRadialEval 1 blk.sh1.2.2.1 blk.sh1.2.2.2 95599 blk.a blk.b && (checkMpRadialEval 2 blk.sh2.1 blk.sh2.2.1 95599 blk.a blk.b && (checkMpRadialEval 2 blk.sh2.2.2.1 blk.sh2.2.2.2 98264 blk.a blk.b))))))))))))

private lemma cap35419RBlks_meta :
    0 < cap35419RBlks.length ∧
    (cap35419RBlks.getD 0 cap35419RBlkDef).a = 87250 ∧
    (cap35419RBlks.getD (cap35419RBlks.length - 1) cap35419RBlkDef).b = 89915 ∧
    (List.range (cap35419RBlks.length - 1)).all (fun i =>
      decide ((cap35419RBlks.getD i cap35419RBlkDef).b = (cap35419RBlks.getD (i + 1) cap35419RBlkDef).a)) = true ∧
    cap35419RBlks.all cap35419BlkMetaOk = true ∧
    (cap35419RBlks.map (fun b => b.lo)).sum = 37545931202347601354164855475180981176893 := by
  decide +kernel

private lemma cap35419RBlk_chk_0 : (List.range 2).all (fun j => cap35419BlkCheck (cap35419RBlks.getD (0 + j) cap35419RBlkDef)) = true := by decide +kernel
private lemma cap35419RBlk_chk_1 : (List.range 2).all (fun j => cap35419BlkCheck (cap35419RBlks.getD (2 + j) cap35419RBlkDef)) = true := by decide +kernel
private lemma cap35419RBlk_chk_2 : (List.range 2).all (fun j => cap35419BlkCheck (cap35419RBlks.getD (4 + j) cap35419RBlkDef)) = true := by decide +kernel
private lemma cap35419RBlk_chk_3 : (List.range 2).all (fun j => cap35419BlkCheck (cap35419RBlks.getD (6 + j) cap35419RBlkDef)) = true := by decide +kernel
private lemma cap35419RBlk_chk_4 : (List.range 2).all (fun j => cap35419BlkCheck (cap35419RBlks.getD (8 + j) cap35419RBlkDef)) = true := by decide +kernel
private lemma cap35419RBlk_chk_5 : (List.range 2).all (fun j => cap35419BlkCheck (cap35419RBlks.getD (10 + j) cap35419RBlkDef)) = true := by decide +kernel
private lemma cap35419RBlk_chk_6 : (List.range 2).all (fun j => cap35419BlkCheck (cap35419RBlks.getD (12 + j) cap35419RBlkDef)) = true := by decide +kernel
private lemma cap35419RBlk_chk_7 : (List.range 2).all (fun j => cap35419BlkCheck (cap35419RBlks.getD (14 + j) cap35419RBlkDef)) = true := by decide +kernel
private lemma cap35419RBlk_chk_8 : (List.range 2).all (fun j => cap35419BlkCheck (cap35419RBlks.getD (16 + j) cap35419RBlkDef)) = true := by decide +kernel
private lemma cap35419RBlk_chk_9 : (List.range 2).all (fun j => cap35419BlkCheck (cap35419RBlks.getD (18 + j) cap35419RBlkDef)) = true := by decide +kernel
private lemma cap35419RBlk_chk_10 : (List.range 2).all (fun j => cap35419BlkCheck (cap35419RBlks.getD (20 + j) cap35419RBlkDef)) = true := by decide +kernel

private lemma cap35419RBlks_all_chk : ∀ blk ∈ cap35419RBlks, cap35419BlkCheck blk = true := by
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
private def cap35419RBd32 (s₁ s₂ : Fin 11) : ℤ := (cap35419RBd32List.getD s₁.1 []).getD s₂.1 0

private lemma cap35419RBd32_nn : ∀ s₁ s₂ : Fin 11, 0 ≤ cap35419RBd32 s₁ s₂ := by decide +kernel

private lemma cap35419L1Fold_ok : (List.finRange 11).all (fun s₁ => (List.finRange 11).all (fun s₂ => decide (cap35419MatGet (cap35419L1Fold cap35419RBlks_0) s₁ s₂ ≤ cap35419RBd32 s₁ s₂))) = true := by decide +kernel

private lemma cap35419RBd32_sum_ok : ∀ s₁ s₂ : Fin 11, (cap35419RBlks.map (fun b => cdivNat (cap35419BlkL1 b s₁ s₂) 1000000000000)).sum ≤ cap35419RBd32 s₁ s₂ := by
  intro s₁ s₂
  have hle := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp cap35419L1Fold_ok s₁ (List.mem_finRange s₁)) s₂ (List.mem_finRange s₂))
  have hfold := cap35419MatGet_foldl cap35419RBlks_0 [] s₁ s₂
  have h0 : cap35419MatGet [] s₁ s₂ = 0 := by simp [cap35419MatGet]
  change (cap35419RBlks_0.map (fun b => cdivNat (cap35419BlkL1 b s₁ s₂) 1000000000000)).sum ≤ cap35419RBd32 s₁ s₂
  unfold cap35419L1Fold at hle
  linarith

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
