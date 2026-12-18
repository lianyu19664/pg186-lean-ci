import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2VolterraBridge
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2RData
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R0PeA
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R0PeB
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R0PeC
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R0PeD
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R0PeE

set_option Elab.async false

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set

namespace PrimeGap186

def r0FreqG : List (ℕ × List (List CBox2)) :=
  r0FreqGA ++ r0FreqGB ++ r0FreqGC ++ r0FreqGD ++ r0FreqGE

def r0PrefBox : IBox2 := ⟨6727658857052842754048, 6727658857066299129856⟩
def r0BlkHi : List ℤ := [21449123862540438188284795683997944293676667635473431298694073027521085158333091938304, 10449886887931716676021926908014386661243944161455178881771083294407336224741759385600, 61730823432718871722327786676108147781241255759788791478063948423921291833171398098944, 20923867403426144668359755172904480543653622090562139651529594903978062892325014601728, 33607756365212190955763213506042765735468129667111895183492315902520711824484316741632, 116621295547258955399141943546753398500141232052145475473566055138269367007542400516096, 228369048416914535817591822710879095421261695244655190983632912986904510943858241044480, 169974801838264743678607064701472870939219624524766817628934463916877189156816577101824, 160072989434958080338672925527675672864295706598930153219626278224260211183113729998848, 441411163493514421115103231711887421120046304469292791328835912038467105006557264347136, 10896504543859616146389672307839856810979238668155582982162638379715720329148720218112, 475600416838977479211275216894844445684712751456188154336818622684397265689855616090112, 98221878250684764216661425090195901381315345865477556908786323979857297283947385847808]
def r0HiScaled : ℤ := 8383033573289303250725122794389361367864378138089668513085705321918997707299323104905

lemma r0_freq_ms : r0FreqG.map Prod.fst = List.range 144 := by decide +kernel

private lemma r0_blk_0 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 0 inner2RadBlkDef) 11008 16
      425164535 258046918656 r0FreqG).hi ≤ 21449123862540438188284795683997944293676667635473431298694073027521085158333091938304 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_0 _ _ _ _ _ inner2RData_eq_0]
  decide +kernel
private lemma r0_blk_1 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 1 inner2RadBlkDef) 11008 16
      425164535 258046918656 r0FreqG).hi ≤ 10449886887931716676021926908014386661243944161455178881771083294407336224741759385600 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_1 _ _ _ _ _ inner2RData_eq_1]
  decide +kernel
private lemma r0_blk_2 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 2 inner2RadBlkDef) 11008 16
      425164535 258046918656 r0FreqG).hi ≤ 61730823432718871722327786676108147781241255759788791478063948423921291833171398098944 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_2 _ _ _ _ _ inner2RData_eq_2]
  decide +kernel
private lemma r0_blk_3 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 3 inner2RadBlkDef) 11008 16
      425164535 258046918656 r0FreqG).hi ≤ 20923867403426144668359755172904480543653622090562139651529594903978062892325014601728 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_3 _ _ _ _ _ inner2RData_eq_3]
  decide +kernel
private lemma r0_blk_4 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 4 inner2RadBlkDef) 11008 16
      425164535 258046918656 r0FreqG).hi ≤ 33607756365212190955763213506042765735468129667111895183492315902520711824484316741632 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_4 _ _ _ _ _ inner2RData_eq_4]
  decide +kernel
private lemma r0_blk_5 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 5 inner2RadBlkDef) 11008 16
      425164535 258046918656 r0FreqG).hi ≤ 116621295547258955399141943546753398500141232052145475473566055138269367007542400516096 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_5 _ _ _ _ _ inner2RData_eq_5]
  decide +kernel
private lemma r0_blk_6 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 6 inner2RadBlkDef) 11008 16
      425164535 258046918656 r0FreqG).hi ≤ 228369048416914535817591822710879095421261695244655190983632912986904510943858241044480 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_6 _ _ _ _ _ inner2RData_eq_6]
  decide +kernel
private lemma r0_blk_7 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 7 inner2RadBlkDef) 11008 16
      425164535 258046918656 r0FreqG).hi ≤ 169974801838264743678607064701472870939219624524766817628934463916877189156816577101824 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_7 _ _ _ _ _ inner2RData_eq_7]
  decide +kernel
private lemma r0_blk_8 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 8 inner2RadBlkDef) 11008 16
      425164535 258046918656 r0FreqG).hi ≤ 160072989434958080338672925527675672864295706598930153219626278224260211183113729998848 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_8 _ _ _ _ _ inner2RData_eq_8]
  decide +kernel
private lemma r0_blk_9 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 9 inner2RadBlkDef) 11008 16
      425164535 258046918656 r0FreqG).hi ≤ 441411163493514421115103231711887421120046304469292791328835912038467105006557264347136 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_9 _ _ _ _ _ inner2RData_eq_9]
  decide +kernel
private lemma r0_blk_10 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 10 inner2RadBlkDef) 11008 16
      425164535 258046918656 r0FreqG).hi ≤ 10896504543859616146389672307839856810979238668155582982162638379715720329148720218112 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_10 _ _ _ _ _ inner2RData_eq_10]
  decide +kernel
private lemma r0_blk_11 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 11 inner2RadBlkDef) 11008 16
      425164535 258046918656 r0FreqG).hi ≤ 475600416838977479211275216894844445684712751456188154336818622684397265689855616090112 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_11 _ _ _ _ _ inner2RData_eq_11]
  decide +kernel
private lemma r0_blk_12 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 12 inner2RadBlkDef) 11008 16
      425164535 258046918656 r0FreqG).hi ≤ 98221878250684764216661425090195901381315345865477556908786323979857297283947385847808 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_12 _ _ _ _ _ inner2RData_eq_12]
  decide +kernel

lemma r0_blks_ok : ∀ i (hi : i < 13),
    (evalInner2RadBlockQuad2 (inner2RBlks.getD i inner2RadBlkDef) 11008 16
      425164535 258046918656 r0FreqG).hi ≤ r0BlkHi[i]'(by simp [r0BlkHi]; omega) := by
  intro i hi
  interval_cases i
  · exact r0_blk_0
  · exact r0_blk_1
  · exact r0_blk_2
  · exact r0_blk_3
  · exact r0_blk_4
  · exact r0_blk_5
  · exact r0_blk_6
  · exact r0_blk_7
  · exact r0_blk_8
  · exact r0_blk_9
  · exact r0_blk_10
  · exact r0_blk_11
  · exact r0_blk_12

lemma r0_final_ok :
    let loBox := r0PrefBox.mulFast ⟨0, max 0 r0BlkHi.sum⟩
    (loBox.hi + r0HiScaled) * 40 * (10 : ℤ) ^ 22 ≤
      (25777 : ℤ) * 23685317815 * (8 * (11008 : ℤ)) * (10 : ℤ) ^ 93 := by
  decide

end PrimeGap186
