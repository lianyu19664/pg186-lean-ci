import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2VolterraBridge
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2RData
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R1PeA
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R1PeB
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R1PeC
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R1PeD

set_option Elab.async false

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set

namespace PrimeGap186

def r1FreqG : List (ℕ × List (List CBox2)) :=
  r1FreqGA ++ r1FreqGB ++ r1FreqGC ++ r1FreqGD

def r1PrefBox : IBox2 := ⟨4162589823897511657472, 4162589823905837350912⟩
def r1BlkHi : List ℤ := [650073898478315151429477141442899365241078429421991362560, 290183716420368689114999572735861204373023970925960232960, 1474480642401373613587877071621913154310155302476888145920, 432536276705823787346568097585913154364680925122152890368, 644273193210762444501465993201541816397074471658369056768, 1899110262582349516884795689558943392928798259642294599680, 2866461930926259696383392492172698640356347164434800574464, 1729295571084337341401672545194116874988201277444283432960, 1432964853867493181661412760355132405594033501885941415936, 3323898969444269334749095319391867319487205318892084789248, 73462841123215273169529138848597905295467383222970613760, 2925918656805256983477948952093294415253024566605175062528, 547693746904471462349319033509280045896069618827316428800]
def r1HiScaled : ℤ := 119238481810422938487061381607637770629017965229993108100

lemma r1_freq_ms : r1FreqG.map Prod.fst = List.range 112 := by decide +kernel

private lemma r1_blk_0 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 0 inner2RadBlkDef) 11008 16
      227668751 258046918656 r1FreqG).hi ≤ 650073898478315151429477141442899365241078429421991362560 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_0 _ _ _ _ _ inner2RData_eq_0]
  decide +kernel
private lemma r1_blk_1 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 1 inner2RadBlkDef) 11008 16
      227668751 258046918656 r1FreqG).hi ≤ 290183716420368689114999572735861204373023970925960232960 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_1 _ _ _ _ _ inner2RData_eq_1]
  decide +kernel
private lemma r1_blk_2 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 2 inner2RadBlkDef) 11008 16
      227668751 258046918656 r1FreqG).hi ≤ 1474480642401373613587877071621913154310155302476888145920 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_2 _ _ _ _ _ inner2RData_eq_2]
  decide +kernel
private lemma r1_blk_3 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 3 inner2RadBlkDef) 11008 16
      227668751 258046918656 r1FreqG).hi ≤ 432536276705823787346568097585913154364680925122152890368 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_3 _ _ _ _ _ inner2RData_eq_3]
  decide +kernel
private lemma r1_blk_4 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 4 inner2RadBlkDef) 11008 16
      227668751 258046918656 r1FreqG).hi ≤ 644273193210762444501465993201541816397074471658369056768 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_4 _ _ _ _ _ inner2RData_eq_4]
  decide +kernel
private lemma r1_blk_5 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 5 inner2RadBlkDef) 11008 16
      227668751 258046918656 r1FreqG).hi ≤ 1899110262582349516884795689558943392928798259642294599680 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_5 _ _ _ _ _ inner2RData_eq_5]
  decide +kernel
private lemma r1_blk_6 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 6 inner2RadBlkDef) 11008 16
      227668751 258046918656 r1FreqG).hi ≤ 2866461930926259696383392492172698640356347164434800574464 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_6 _ _ _ _ _ inner2RData_eq_6]
  decide +kernel
private lemma r1_blk_7 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 7 inner2RadBlkDef) 11008 16
      227668751 258046918656 r1FreqG).hi ≤ 1729295571084337341401672545194116874988201277444283432960 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_7 _ _ _ _ _ inner2RData_eq_7]
  decide +kernel
private lemma r1_blk_8 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 8 inner2RadBlkDef) 11008 16
      227668751 258046918656 r1FreqG).hi ≤ 1432964853867493181661412760355132405594033501885941415936 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_8 _ _ _ _ _ inner2RData_eq_8]
  decide +kernel
private lemma r1_blk_9 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 9 inner2RadBlkDef) 11008 16
      227668751 258046918656 r1FreqG).hi ≤ 3323898969444269334749095319391867319487205318892084789248 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_9 _ _ _ _ _ inner2RData_eq_9]
  decide +kernel
private lemma r1_blk_10 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 10 inner2RadBlkDef) 11008 16
      227668751 258046918656 r1FreqG).hi ≤ 73462841123215273169529138848597905295467383222970613760 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_10 _ _ _ _ _ inner2RData_eq_10]
  decide +kernel
private lemma r1_blk_11 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 11 inner2RadBlkDef) 11008 16
      227668751 258046918656 r1FreqG).hi ≤ 2925918656805256983477948952093294415253024566605175062528 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_11 _ _ _ _ _ inner2RData_eq_11]
  decide +kernel
private lemma r1_blk_12 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 12 inner2RadBlkDef) 11008 16
      227668751 258046918656 r1FreqG).hi ≤ 547693746904471462349319033509280045896069618827316428800 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_12 _ _ _ _ _ inner2RData_eq_12]
  decide +kernel

lemma r1_blks_ok : ∀ i (hi : i < 13),
    (evalInner2RadBlockQuad2 (inner2RBlks.getD i inner2RadBlkDef) 11008 16
      227668751 258046918656 r1FreqG).hi ≤ r1BlkHi[i]'(by simp [r1BlkHi]; omega) := by
  intro i hi
  interval_cases i
  · exact r1_blk_0
  · exact r1_blk_1
  · exact r1_blk_2
  · exact r1_blk_3
  · exact r1_blk_4
  · exact r1_blk_5
  · exact r1_blk_6
  · exact r1_blk_7
  · exact r1_blk_8
  · exact r1_blk_9
  · exact r1_blk_10
  · exact r1_blk_11
  · exact r1_blk_12

lemma r1_final_ok :
    let loBox := r1PrefBox.mulFast ⟨0, max 0 r1BlkHi.sum⟩
    (loBox.hi + r1HiScaled) * 40 * (10 : ℤ) ^ 22 ≤
      (1511410893 : ℤ) * 23685317815 * (8 * (11008 : ℤ)) * (10 : ℤ) ^ 59 := by
  decide

end PrimeGap186
