import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCapFast
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap35265PeA
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap35265PeB

set_option Elab.async false

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186 Complex

def cap35265PeMain : List (ℕ × List CBox) := cap35265PeMainA ++ cap35265PeMainB

def cap35265MaskBox : ℕ → IBox
  | 0 => maskOneBox | 1 => maskAlphaPlusBox | 2 => maskNegC2Box | 3 => maskC1Box | _ => maskC0Box

structure Cap35265RBlk where
  a : ℕ
  b : ℕ
  rc : ℕ
  W : ℕ
  mid : ℕ
  sh0 : ℕ × ℕ × ℕ × ℕ
  sh1 : ℕ × ℕ × ℕ × ℕ
  sh2 : ℕ × ℕ × ℕ × ℕ
  lo : ℤ

def cap35265RBlkDef : Cap35265RBlk := ⟨0, 0, 0, 1, 0, (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), 0⟩

def cap35265RBlks_0 : List Cap35265RBlk := [
  ⟨87195, 87243, 87219, 24, 4, (0, 0, 1, 15), (1, 15, 1, 27), (1, 27, 1, 29), 7669053619500000000000000000000000000⟩,
  ⟨87243, 87476, 87359, 117, 4, (0, 0, 1, 14), (1, 14, 1, 27), (1, 27, 1, 29), 36390315634600000000000000000000000000⟩,
  ⟨87476, 87488, 87482, 6, 4, (0, 0, 1, 14), (1, 14, 1, 26), (1, 26, 1, 29), 1836686957000000000000000000000000000⟩,
  ⟨87488, 87708, 87598, 110, 4, (0, 0, 1, 13), (1, 13, 1, 26), (1, 26, 1, 29), 33024115776000000000000000000000000000⟩,
  ⟨87708, 87907, 87807, 100, 4, (0, 0, 1, 12), (1, 12, 1, 26), (1, 26, 1, 29), 28816933089100000000000000000000000000⟩,
  ⟨87907, 88086, 87996, 90, 4, (0, 0, 1, 11), (1, 11, 1, 26), (1, 26, 1, 29), 25070707115200000000000000000000000000⟩,
  ⟨88086, 88136, 88111, 25, 4, (0, 0, 1, 10), (1, 10, 1, 26), (1, 26, 1, 29), 6859980869600000000000000000000000000⟩,
  ⟨88136, 88247, 88191, 56, 4, (0, 0, 1, 10), (1, 10, 1, 26), (1, 26, 1, 28), 15007111026800000000000000000000000000⟩,
  ⟨88247, 88332, 88289, 43, 4, (0, 0, 1, 9), (1, 9, 1, 26), (1, 26, 1, 28), 11285780267900000000000000000000000000⟩,
  ⟨88332, 88392, 88362, 30, 4, (0, 0, 1, 9), (1, 9, 1, 25), (1, 25, 1, 28), 7859265359800000000000000000000000000⟩,
  ⟨88392, 88523, 88457, 66, 4, (0, 0, 1, 8), (1, 8, 1, 25), (1, 25, 1, 28), 16852792017600000000000000000000000000⟩,
  ⟨88523, 88641, 88582, 59, 4, (0, 0, 1, 7), (1, 7, 1, 25), (1, 25, 1, 28), 14822581838400000000000000000000000000⟩,
  ⟨88641, 88747, 88694, 53, 4, (0, 0, 1, 6), (1, 6, 1, 25), (1, 25, 1, 28), 13028277505000000000000000000000000000⟩,
  ⟨88747, 88843, 88795, 48, 4, (0, 0, 1, 5), (1, 5, 1, 25), (1, 25, 1, 28), 11566596484800000000000000000000000000⟩,
  ⟨88843, 88929, 88886, 43, 4, (0, 0, 1, 4), (1, 4, 1, 25), (1, 25, 1, 28), 10175331659200000000000000000000000000⟩,
  ⟨88929, 89007, 88968, 39, 4, (0, 0, 1, 3), (1, 3, 1, 25), (1, 25, 1, 28), 9077463742700000000000000000000000000⟩,
  ⟨89007, 89077, 89042, 35, 4, (0, 0, 1, 2), (1, 2, 1, 25), (1, 25, 1, 28), 8024661209200000000000000000000000000⟩,
  ⟨89077, 89103, 89090, 13, 4, (0, 0, 1, 1), (1, 1, 1, 25), (1, 25, 1, 28), 2951391125900000000000000000000000000⟩,
  ⟨89103, 89140, 89121, 19, 4, (0, 0, 1, 1), (1, 1, 1, 24), (1, 24, 1, 28), 4172893689700000000000000000000000000⟩,
  ⟨89140, 89191, 89165, 26, 4, (0, 0, 1, 0), (1, 0, 1, 24), (1, 24, 1, 28), 5699703641700000000000000000000000000⟩,
  ⟨89191, 89197, 89194, 3, 4, (0, 0, 1, 0), (1, 0, 1, 24), (1, 24, 1, 27), 666592602300000000000000000000000000⟩,
  ⟨89197, 89525, 89361, 164, 4, (0, 0, 0, 0), (0, 0, 1, 24), (1, 24, 1, 27), 35186900767200000000000000000000000000⟩
]
def cap35265RBlks : List Cap35265RBlk := cap35265RBlks_0

def cap35265BlkL1 (blk : Cap35265RBlk) (s₁ s₂ : Fin 11) : ℤ :=
  let mAbs := (cap35265MaskBox blk.mid).absHi
  let r012 := k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  (evalKernelL1BlockBox blk.a blk.b mAbs r012.2.2 s₁ s₂).hi

private def cap35265BlkL1Mat (blk : Cap35265RBlk) : List (List ℤ) :=
  let mAbs := (cap35265MaskBox blk.mid).absHi
  let rData := k012PolyBoxData blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  let kMax : Fin 11 → ℤ := fun s => (rData.getD s.1 ([], 0, 0)).2.2
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      cdivNat (evalKernelL1BlockBox blk.a blk.b mAbs kMax s₁ s₂).hi 1000000000000

private def cap35265MatAdd (A B : List (List ℤ)) : List (List ℤ) :=
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      ((A.getD s₁.1 []).getD s₂.1 0) + ((B.getD s₁.1 []).getD s₂.1 0)
def cap35265MatGet (A : List (List ℤ)) (s₁ s₂ : Fin 11) : ℤ := (A.getD s₁.1 []).getD s₂.1 0
def cap35265L1Fold (xs : List Cap35265RBlk) : List (List ℤ) :=
  xs.foldl (fun acc b => cap35265MatAdd acc (cap35265BlkL1Mat b)) []

private lemma cap35265MatGet_add (A B : List (List ℤ)) (s₁ s₂ : Fin 11) :
    cap35265MatGet (cap35265MatAdd A B) s₁ s₂ = cap35265MatGet A s₁ s₂ + cap35265MatGet B s₁ s₂ := by
  unfold cap35265MatGet cap35265MatAdd
  simp

private lemma cap35265MatGet_blkL1Mat (blk : Cap35265RBlk) (s₁ s₂ : Fin 11) :
    cap35265MatGet (cap35265BlkL1Mat blk) s₁ s₂ = cdivNat (cap35265BlkL1 blk s₁ s₂) 1000000000000 := by
  unfold cap35265MatGet cap35265BlkL1Mat cap35265BlkL1
  dsimp only
  simp only [List.getD_eq_getElem, List.length_map, List.length_finRange, s₁.2, s₂.2,
    List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
  have hk : (fun s : Fin 11 => ((k012PolyBoxData blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10).getD s.1 ([], 0, 0)).2.2) =
      (k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10).2.2 := by
    funext s; rw [k012PolyBoxData_getD]
  rw [hk]

lemma cap35265MatGet_foldl (xs : List Cap35265RBlk) (init : List (List ℤ)) (s₁ s₂ : Fin 11) :
    cap35265MatGet (xs.foldl (fun acc b => cap35265MatAdd acc (cap35265BlkL1Mat b)) init) s₁ s₂ =
      cap35265MatGet init s₁ s₂ + (xs.map (fun b => cdivNat (cap35265BlkL1 b s₁ s₂) 1000000000000)).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, cap35265MatGet_add, cap35265MatGet_blkL1Mat]
    ring

def cap35265BlkMetaOk (blk : Cap35265RBlk) : Bool :=
  decide (blk.a ≤ blk.b) && (decide (0 < blk.W) && (decide (blk.b ≤ 98264) && (decide (blk.W ≤ 1400) && (decide (blk.rc ≤ blk.a + blk.W) && (decide (blk.b ≤ blk.rc + blk.W + 1) && ((decide (blk.mid = 4) && (decide (87195 ≤ blk.a) && (decide (blk.b ≤ 89525)))) && (checkMpRadialEval 0 blk.sh0.1 blk.sh0.2.1 0 blk.a blk.b && (checkMpRadialEval 0 blk.sh0.2.2.1 blk.sh0.2.2.2 89197 blk.a blk.b && (checkMpRadialEval 1 blk.sh1.1 blk.sh1.2.1 89197 blk.a blk.b && (checkMpRadialEval 1 blk.sh1.2.2.1 blk.sh1.2.2.2 95599 blk.a blk.b && (checkMpRadialEval 2 blk.sh2.1 blk.sh2.2.1 95599 blk.a blk.b && (checkMpRadialEval 2 blk.sh2.2.2.1 blk.sh2.2.2.2 98264 blk.a blk.b))))))))))))

lemma cap35265RBlks_meta :
    0 < cap35265RBlks.length ∧
    (cap35265RBlks.getD 0 cap35265RBlkDef).a = 87195 ∧
    (cap35265RBlks.getD (cap35265RBlks.length - 1) cap35265RBlkDef).b = 89525 ∧
    (List.range (cap35265RBlks.length - 1)).all (fun i =>
      decide ((cap35265RBlks.getD i cap35265RBlkDef).b = (cap35265RBlks.getD (i + 1) cap35265RBlkDef).a)) = true ∧
    cap35265RBlks.all cap35265BlkMetaOk = true ∧
    (cap35265RBlks.map (fun b => b.lo)).sum = 306045135999200000000000000000000000000 := by
  decide +kernel

def cap35265PeC0 : List (ℕ × List CBox) := cap35265PeMain.take 24
def cap35265PeC1 : List (ℕ × List CBox) := (cap35265PeMain.drop 24).take 24
def cap35265PeC2 : List (ℕ × List CBox) := (cap35265PeMain.drop 48).take 24
def cap35265PeC3 : List (ℕ × List CBox) := cap35265PeMain.drop 72

lemma cap35265PeMain_chunks_eq :
    cap35265PeC0 ++ cap35265PeC1 ++ cap35265PeC2 ++ cap35265PeC3 = cap35265PeMain := by
  unfold cap35265PeC0 cap35265PeC1 cap35265PeC2 cap35265PeC3
  rw [List.append_assoc, List.append_assoc]
  have h23 : (cap35265PeMain.drop 48).take 24 ++ cap35265PeMain.drop 72 = cap35265PeMain.drop 48 := by
    have h72 : cap35265PeMain.drop 72 = (cap35265PeMain.drop 48).drop 24 := by
      rw [List.drop_drop]
    rw [h72, List.take_append_drop]
  have h123 : (cap35265PeMain.drop 24).take 24 ++ cap35265PeMain.drop 48 = cap35265PeMain.drop 24 := by
    have h48 : cap35265PeMain.drop 48 = (cap35265PeMain.drop 24).drop 24 := by
      rw [List.drop_drop]
    rw [h48, List.take_append_drop]
  rw [h23, h123, List.take_append_drop]

private def cap35265LoC0 : List ℤ := [7673212556691893311084269737962214062, 36384840352190204651839031658945676808, 1834932424491293670569967548030008845, 32956239621007022516888978580335449661, 28679168500737858990368427365435997128, 24861725777547801085275787863703959507, 6784059109651089034572528189413945391, 14806913178993519394012068157512671800, 11099912256513760785958687409813024744, 7709331541448890036675575986180310797, 16465957165040085144402881882933678115, 14396621934096449546387534995899603438, 12575619444799161980510388092158659299, 11093854156381986193759734498946814652, 9696994708938550697298167201327787116, 8595693549717131383842010115522625528, 7551201590841207681344514567806356136, 2765221985228900840819179880022269872, 3898037029902957865975349138266288639, 5301258776751203428574820534059703832, 618193837337935013950061303738278628, 32014334431789105581237813961482730910]
private def cap35265LoC1 : List ℤ := [-4105785420718614589698439409564138, 5778162930954520822097459033136202, 1772083613735434960721819789544398, 68227745760195913138885966875892469, 138120040036067776439608826800689922, 209312909660862291419658876658494421, 76013372564382945278263005953002347, 200395148514506681008910686643052713, 186009999122555637041284922173303752, 150027289087741031864597728911876211, 387012796912611439812397862704752493, 426080155449734519120895469545973021, 452724670749666824017490405200242767, 472761993520022868418888404371175938, 478316772235358291124264455189332099, 481717398295655489088847466709294005, 473381763449690074794524013373939325, 186132443992385626451818480289182087, 274796873685518969475870114256455810, 398347423350041135623937437399965592, 48386127165811872725945904716341314, 3171467811837009458287459527118833838]
private def cap35265LoC2 : List ℤ := [-53103930422723960463515885997437, -302745427926190034231102830996228, -17549801809184177093376205566320, -351706370463410626413898909150696, -355832064281981500430046371567235, -332177344958765589105983265573020, -91827700260579655902826176079130, -197847868841890777621455805599575, -142467102589067532995424759031951, -93837123067154720628494400580062, -178809613645262805077591074740700, -121080549733709531609537494216083, -67365654607454153509240870781784, -20330612409637593814537509718627, 19618186785951221264764303888237, 52333593523022270498375325338482, 77491767669601851260519823318746, 36576399783856199368368002614899, 59630106591624952340811926012832, 97258594127541517170383033164009, 12618933549557336104544627350771, 1098527291353355752689246240059248]
private def cap35265LoC3 : List ℤ := [-47780539526024891837745612325, -135050827116111169960270249006, -1258782487249258149322273390, 115647202997759841621742902288, 380425424861589692959949210343, 605371739940423131306405635264, 215141159936811490281829755944, 547191166428147501770127254477, 479413458842643961569342409137, 366436761220179191576504491698, 865299576493947070538564802786, 829441921127198140219431477377, 755133672433635024357707546468, 665548412696278396798315045345, 559886547366930933452284910085, 461129824380176122765725737290, 363177489082200208163787186724, 120326489742789572527564375361, 156036351306207323236254120962, 183041849755291229825700644931, 18895718153874972868422668699, -3682776466519023530529870354]

def cap35265PrecompMR (blk : Cap35265RBlk) : BlockPrecompMR :=
  let rData := k012PolyBoxData blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  mkBlockPrecompMR blk.a blk.b blk.rc blk.W 10 16 35 (cap35265MaskBox blk.mid) rData

private lemma cap35265C0_ok :
    (List.zipWith (fun lo ev => decide (lo ≤ ev.lo)) cap35265LoC0
      (evalBlocksByFreqMR (cap35265RBlks.map cap35265PrecompMR) cap35265PeC0)).all id = true := by
  decide +kernel

private lemma cap35265C1_ok :
    (List.zipWith (fun lo ev => decide (lo ≤ ev.lo)) cap35265LoC1
      (evalBlocksByFreqMR (cap35265RBlks.map cap35265PrecompMR) cap35265PeC1)).all id = true := by
  decide +kernel

private lemma cap35265C2_ok :
    (List.zipWith (fun lo ev => decide (lo ≤ ev.lo)) cap35265LoC2
      (evalBlocksByFreqMR (cap35265RBlks.map cap35265PrecompMR) cap35265PeC2)).all id = true := by
  decide +kernel

private lemma cap35265C3_ok :
    (List.zipWith (fun lo ev => decide (lo ≤ ev.lo)) cap35265LoC3
      (evalBlocksByFreqMR (cap35265RBlks.map cap35265PrecompMR) cap35265PeC3)).all id = true := by
  decide +kernel

private lemma cap35265LoSum_ok :
    (List.range cap35265RBlks.length).all (fun k =>
      decide ((cap35265RBlks.getD k cap35265RBlkDef).lo ≤
        cap35265LoC0.getD k 0 + cap35265LoC1.getD k 0 + cap35265LoC2.getD k 0 + cap35265LoC3.getD k 0)) = true := by
  decide +kernel

private lemma cap35265Chunk_get (los : List ℤ) (ms : List (ℕ × List CBox))
    (hlen_lo : los.length = cap35265RBlks.length)
    (hok : (List.zipWith (fun lo ev => decide (lo ≤ ev.lo)) los
      (evalBlocksByFreqMR (cap35265RBlks.map cap35265PrecompMR) ms)).all id = true)
    (k : ℕ) (hk : k < cap35265RBlks.length) :
    los.getD k 0 ≤
      (ms.foldl (fun acc pair =>
        acc.add (evalOneBlockAtFreqMR (cap35265PrecompMR (cap35265RBlks[k]'hk)) pair.1
          (mkPsiPairs66 (evalPsiMat10Fast pair.2)))) (IBox.ofInt 0)).lo := by
  have hpre_len : (cap35265RBlks.map cap35265PrecompMR).length = cap35265RBlks.length := List.length_map ..
  have hev_len : (evalBlocksByFreqMR (cap35265RBlks.map cap35265PrecompMR) ms).length = cap35265RBlks.length := by
    rw [evalBlocksByFreqMR_len, hpre_len]
  have hz_len : (List.zipWith (fun lo ev => decide (lo ≤ ev.lo)) los
      (evalBlocksByFreqMR (cap35265RBlks.map cap35265PrecompMR) ms)).length = cap35265RBlks.length := by
    simp [List.length_zipWith, hlen_lo, hev_len]
  have hall := List.all_eq_true.mp hok
  have hzk : (List.zipWith (fun lo ev => decide (lo ≤ ev.lo)) los
      (evalBlocksByFreqMR (cap35265RBlks.map cap35265PrecompMR) ms))[k]'(by omega) = true := by
    simpa using hall _ (List.getElem_mem (by omega))
  rw [List.getElem_zipWith, decide_eq_true_eq] at hzk
  have hget := evalBlocksByFreqMR_getD (cap35265RBlks.map cap35265PrecompMR) ms k (by omega)
  rw [List.getD_eq_getElem _ _ (by omega)] at hget
  rw [hget] at hzk
  have hpre_k : (cap35265RBlks.map cap35265PrecompMR)[k]'(by omega) = cap35265PrecompMR (cap35265RBlks[k]'hk) := by
    simp [List.getElem_map]
  rw [hpre_k] at hzk
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact hzk

lemma cap35265RBlks_mr_chk : ∀ blk ∈ cap35265RBlks,
    blk.lo ≤
      (cap35265PeC0.foldl (fun acc pair => acc.add (evalOneBlockAtFreqMR (cap35265PrecompMR blk) pair.1 (mkPsiPairs66 (evalPsiMat10Fast pair.2)))) (IBox.ofInt 0)).lo +
      (cap35265PeC1.foldl (fun acc pair => acc.add (evalOneBlockAtFreqMR (cap35265PrecompMR blk) pair.1 (mkPsiPairs66 (evalPsiMat10Fast pair.2)))) (IBox.ofInt 0)).lo +
      (cap35265PeC2.foldl (fun acc pair => acc.add (evalOneBlockAtFreqMR (cap35265PrecompMR blk) pair.1 (mkPsiPairs66 (evalPsiMat10Fast pair.2)))) (IBox.ofInt 0)).lo +
      (cap35265PeC3.foldl (fun acc pair => acc.add (evalOneBlockAtFreqMR (cap35265PrecompMR blk) pair.1 (mkPsiPairs66 (evalPsiMat10Fast pair.2)))) (IBox.ofInt 0)).lo := by
  intro blk hblk
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hblk
  have h0 := cap35265Chunk_get cap35265LoC0 cap35265PeC0 (by decide) cap35265C0_ok k hk
  have h1 := cap35265Chunk_get cap35265LoC1 cap35265PeC1 (by decide) cap35265C1_ok k hk
  have h2 := cap35265Chunk_get cap35265LoC2 cap35265PeC2 (by decide) cap35265C2_ok k hk
  have h3 := cap35265Chunk_get cap35265LoC3 cap35265PeC3 (by decide) cap35265C3_ok k hk
  have hsum := of_decide_eq_true (List.all_eq_true.mp cap35265LoSum_ok k (List.mem_range.mpr hk))
  rw [List.getD_eq_getElem _ _ hk] at hsum
  linarith

private def cap35265RBd32List : List (List ℤ) := [
  [97558197426565182, 7094090099245122614, 29174421193715667901, 77078770673290860152, 32240580256307687075, 28838120536878566616, 172210537741990423501, 475124294726279905920, 285106945141905001558, 115332289874084383385, 119493407473793222229],
  [7094090099245092391, 524892442432853189795, 2224956961143219323139, 5879587420887961700898, 2408943139622740095348, 2309116537137070681198, 12919126541311024737664, 35413740421580586371982, 21664710528890008669913, 8787751035841506855409, 8690371557443788224057],
  [29174421193715539448, 2224956961143219225993, 9917535386472507221641, 26215974115534011300713, 10492615775395836659600, 11076119691624816103446, 56062079175140377634316, 152015465178164401401119, 96006184314378737828170, 39116568254770658373641, 35752689634026003122734],
  [77078770673290536387, 5879587420887961413365, 26215974115534011145604, 69299527501426045544943, 27708241384150804253825, 29290528424691581993505, 148169429940830093028175, 401742020843559165828988, 253774042060653323318588, 103399001017221485980281, 94457760165574816509674],
  [32240580256307581427, 2408943139622740015357, 10492615775395836633260, 27708241384150804374561, 14542474622312636978751, 11433421027263329968883, 60067284787176836737452, 163702053635486197298291, 101745912984719738450939, 41500437711240391866898, 39637871104363779550465],
  [28838120536878439558, 2309116537137070575342, 11076119691624816079682, 29290528424691582152401, 11433421027263329999529, 13573269170224594769327, 60277228114013535899797, 160830658975308216148042, 106357410149947004777652, 43606141164452550909520, 35366889804424086048786],
  [172210537741989729687, 12919126541311024059992, 56062079175140377062231, 148169429940830092431069, 60067284787176836210850, 60277228114013535378201, 321450337121720951634565, 876715972899372875152512, 544380763367093606030055, 221280765721135179983604, 210998026367457046552032],
  [475124294726277986786, 35413740421580584512306, 152015465178164399629762, 401742020843559163633679, 163702053635486195605544, 160830658975308214476641, 876715972899372873949173, 2396748562881796431406481, 1477994940157576200552961, 600195712112717913961738, 582091407339440655138789],
  [285106945141903808129, 21664710528890007489177, 96006184314378736751300, 253774042060653322071989, 101745912984719737483485, 106357410149947003771925, 544380763367093605465199, 1477994940157576201138446, 930004170166571382086229, 378722440521781264635537, 349372804823125220282203],
  [115332289874083893133, 8787751035841506389761, 39116568254770658002797, 103399001017221485668754, 41500437711240391545789, 43606141164452550578357, 221280765721135180167158, 600195712112717915324789, 378722440521781265359850, 154291219030997905476076, 141339757086270945972063],
  [119493407473792758746, 8690371557443787804483, 35752689634026002810808, 94457760165574816239343, 39637871104363779266346, 35366889804424085762018, 210998026367457046916931, 582091407339440656862440, 349372804823125221197668, 141339757086270946068457, 146366997819595535531006]
]
def cap35265RBd32 (s₁ s₂ : Fin 11) : ℤ := (cap35265RBd32List.getD s₁.1 []).getD s₂.1 0

lemma cap35265RBd32_nn : ∀ s₁ s₂ : Fin 11, 0 ≤ cap35265RBd32 s₁ s₂ := by decide +kernel

private def cap35265RowLe : List ℤ → List ℤ → Bool
  | [], _ => true
  | a :: as, b :: bs => decide (a ≤ b) && cap35265RowLe as bs
  | _ :: _, [] => false

private def cap35265MatLe : List (List ℤ) → List (List ℤ) → Bool
  | [], _ => true
  | r :: rs, s :: ss => cap35265RowLe r s && cap35265MatLe rs ss
  | _ :: _, [] => false

private lemma cap35265RowLe_getD : ∀ (r s : List ℤ) (j : ℕ),
    cap35265RowLe r s = true → 0 ≤ s.getD j 0 → r.getD j 0 ≤ s.getD j 0
  | [], _, _, _, h0 => by simpa using h0
  | a :: as, b :: bs, 0, h, _ => by
      simp only [cap35265RowLe, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa using h.1
  | a :: as, b :: bs, j + 1, h, h0 => by
      simp only [cap35265RowLe, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa using cap35265RowLe_getD as bs j h.2 (by simpa using h0)
  | _ :: _, [], _, h, _ => by simp [cap35265RowLe] at h

private lemma cap35265MatLe_get : ∀ (A B : List (List ℤ)) (i j : ℕ),
    cap35265MatLe A B = true → 0 ≤ (B.getD i []).getD j 0 →
    (A.getD i []).getD j 0 ≤ (B.getD i []).getD j 0
  | [], _, _, _, _, h0 => by simpa using h0
  | r :: rs, s :: ss, 0, j, h, h0 => by
      simp only [cap35265MatLe, Bool.and_eq_true] at h
      simpa using cap35265RowLe_getD r s j h.1 (by simpa using h0)
  | r :: rs, s :: ss, i + 1, j, h, h0 => by
      simp only [cap35265MatLe, Bool.and_eq_true] at h
      simpa using cap35265MatLe_get rs ss i j h.2 (by simpa using h0)
  | _ :: _, [], _, _, h, _ => by simp [cap35265MatLe] at h

private lemma cap35265L1Fold_ok : cap35265MatLe (cap35265L1Fold cap35265RBlks_0) cap35265RBd32List = true := by decide +kernel

lemma cap35265RBd32_sum_ok : ∀ s₁ s₂ : Fin 11, (cap35265RBlks.map (fun b => cdivNat (cap35265BlkL1 b s₁ s₂) 1000000000000)).sum ≤ cap35265RBd32 s₁ s₂ := by
  intro s₁ s₂
  have hle : cap35265MatGet (cap35265L1Fold cap35265RBlks_0) s₁ s₂ ≤ cap35265RBd32 s₁ s₂ :=
    cap35265MatLe_get (cap35265L1Fold cap35265RBlks_0) cap35265RBd32List s₁.1 s₂.1 cap35265L1Fold_ok (cap35265RBd32_nn s₁ s₂)
  have hfold := cap35265MatGet_foldl cap35265RBlks_0 [] s₁ s₂
  have h0 : cap35265MatGet [] s₁ s₂ = 0 := by simp [cap35265MatGet]
  change (cap35265RBlks_0.map (fun b => cdivNat (cap35265BlkL1 b s₁ s₂) 1000000000000)).sum ≤ cap35265RBd32 s₁ s₂
  unfold cap35265L1Fold at hle
  linarith

end PrimeGap186PhysicalIntegralBounds
