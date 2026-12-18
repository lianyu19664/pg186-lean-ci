import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2VolterraBridge
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2RData
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R2PeA
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R2PeB
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R2PeC
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R2PeD

set_option Elab.async false

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set

namespace PrimeGap186

def r2FreqG : List (ℕ × List (List CBox2)) :=
  r2FreqGA ++ r2FreqGB ++ r2FreqGC ++ r2FreqGD

def r2PrefBox : IBox2 := ⟨1939895375329112883200, 1939895375332992614400⟩
def r2BlkHi : List ℤ := [2252990622503790306283137568425708599978242342912, 979539077250134214808894835241209416524903743488, 4762326146137281472305589706533727461669303484416, 1336904667307547301783186530354956722999648059392, 1947168637475018661230968891532827208767758139392, 5471024891469101645091548191881638601659768635392, 7645163724177478962088102138528193045853605199872, 4328627208523593940416998669660179701320063647744, 3452477653275616431652051737940886640781072269312, 7612011647069945902650563803055847031219746242560, 162667906764527021710405523380318030084687527936, 6308158164276764831298689817211298053960289484800, 1146338636751331785517205297036641358010828980224]
def r2HiScaled : ℤ := 8756871875145695189114802646271051511299826718

lemma r2_freq_ms : r2FreqG.map Prod.fst = List.range 112 := by decide +kernel

private lemma r2_blk_0 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 0 inner2RadBlkDef) 11008 16
      170065814 258046918656 r2FreqG).hi ≤ 2252990622503790306283137568425708599978242342912 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_0 _ _ _ _ _ inner2RData_eq_0]
  decide +kernel
private lemma r2_blk_1 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 1 inner2RadBlkDef) 11008 16
      170065814 258046918656 r2FreqG).hi ≤ 979539077250134214808894835241209416524903743488 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_1 _ _ _ _ _ inner2RData_eq_1]
  decide +kernel
private lemma r2_blk_2 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 2 inner2RadBlkDef) 11008 16
      170065814 258046918656 r2FreqG).hi ≤ 4762326146137281472305589706533727461669303484416 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_2 _ _ _ _ _ inner2RData_eq_2]
  decide +kernel
private lemma r2_blk_3 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 3 inner2RadBlkDef) 11008 16
      170065814 258046918656 r2FreqG).hi ≤ 1336904667307547301783186530354956722999648059392 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_3 _ _ _ _ _ inner2RData_eq_3]
  decide +kernel
private lemma r2_blk_4 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 4 inner2RadBlkDef) 11008 16
      170065814 258046918656 r2FreqG).hi ≤ 1947168637475018661230968891532827208767758139392 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_4 _ _ _ _ _ inner2RData_eq_4]
  decide +kernel
private lemma r2_blk_5 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 5 inner2RadBlkDef) 11008 16
      170065814 258046918656 r2FreqG).hi ≤ 5471024891469101645091548191881638601659768635392 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_5 _ _ _ _ _ inner2RData_eq_5]
  decide +kernel
private lemma r2_blk_6 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 6 inner2RadBlkDef) 11008 16
      170065814 258046918656 r2FreqG).hi ≤ 7645163724177478962088102138528193045853605199872 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_6 _ _ _ _ _ inner2RData_eq_6]
  decide +kernel
private lemma r2_blk_7 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 7 inner2RadBlkDef) 11008 16
      170065814 258046918656 r2FreqG).hi ≤ 4328627208523593940416998669660179701320063647744 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_7 _ _ _ _ _ inner2RData_eq_7]
  decide +kernel
private lemma r2_blk_8 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 8 inner2RadBlkDef) 11008 16
      170065814 258046918656 r2FreqG).hi ≤ 3452477653275616431652051737940886640781072269312 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_8 _ _ _ _ _ inner2RData_eq_8]
  decide +kernel
private lemma r2_blk_9 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 9 inner2RadBlkDef) 11008 16
      170065814 258046918656 r2FreqG).hi ≤ 7612011647069945902650563803055847031219746242560 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_9 _ _ _ _ _ inner2RData_eq_9]
  decide +kernel
private lemma r2_blk_10 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 10 inner2RadBlkDef) 11008 16
      170065814 258046918656 r2FreqG).hi ≤ 162667906764527021710405523380318030084687527936 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_10 _ _ _ _ _ inner2RData_eq_10]
  decide +kernel
private lemma r2_blk_11 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 11 inner2RadBlkDef) 11008 16
      170065814 258046918656 r2FreqG).hi ≤ 6308158164276764831298689817211298053960289484800 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_11 _ _ _ _ _ inner2RData_eq_11]
  decide +kernel
private lemma r2_blk_12 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 12 inner2RadBlkDef) 11008 16
      170065814 258046918656 r2FreqG).hi ≤ 1146338636751331785517205297036641358010828980224 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_12 _ _ _ _ _ inner2RData_eq_12]
  decide +kernel

lemma r2_blks_ok : ∀ i (hi : i < 13),
    (evalInner2RadBlockQuad2 (inner2RBlks.getD i inner2RadBlkDef) 11008 16
      170065814 258046918656 r2FreqG).hi ≤ r2BlkHi[i]'(by simp [r2BlkHi]; omega) := by
  intro i hi
  interval_cases i
  · exact r2_blk_0
  · exact r2_blk_1
  · exact r2_blk_2
  · exact r2_blk_3
  · exact r2_blk_4
  · exact r2_blk_5
  · exact r2_blk_6
  · exact r2_blk_7
  · exact r2_blk_8
  · exact r2_blk_9
  · exact r2_blk_10
  · exact r2_blk_11
  · exact r2_blk_12

lemma r2_final_ok :
    let loBox := r2PrefBox.mulFast ⟨0, max 0 r2BlkHi.sum⟩
    (loBox.hi + r2HiScaled) * 40 * (10 : ℤ) ^ 22 ≤
      (18120016651 : ℤ) * 23685317815 * (8 * (11008 : ℤ)) * (10 : ℤ) ^ 49 := by
  decide

end PrimeGap186
