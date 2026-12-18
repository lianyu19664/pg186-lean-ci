import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2VolterraBridge
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2RData
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R5PeA
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R5PeB
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R5PeC

set_option Elab.async false

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set

namespace PrimeGap186

def r5FreqG : List (ℕ × List (List CBox2)) :=
  r5FreqGA ++ r5FreqGB ++ r5FreqGC

def r5PrefBox : IBox2 := ⟨4712950105571526297718, 4712950105571526297719⟩
def r5BlkHi : List ℤ := [10702936420708355476976702774224325967872, 4681900094479908067247528480640080019456, 22969809558288819791318410236526944321536, 6500937417671729345876476674395732967424, 9502793990640677558063934697112323751936, 26878035445992003681285189344038230163456, 37859062009615857587350779126043119714304, 21524800568231673676703705070901693251584, 17190920503158871433073218751609341739008, 37917820319465519572083646197838829846528, 809997393003908165941328935865152438272, 31383866689141569455002872533365643280384, 5695697818543324947563967262738440257536]
def r5HiScaled : ℤ := 1325476229165242225143056108781166257096

lemma r5_freq_ms : r5FreqG.map Prod.fst = List.range 96 := by decide +kernel

private lemma r5_blk_0 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 0 inner2RadBlkDef) 11008 16
      109719880 258046918656 r5FreqG).hi ≤ 10702936420708355476976702774224325967872 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_0 _ _ _ _ _ inner2RData_eq_0]
  decide +kernel
private lemma r5_blk_1 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 1 inner2RadBlkDef) 11008 16
      109719880 258046918656 r5FreqG).hi ≤ 4681900094479908067247528480640080019456 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_1 _ _ _ _ _ inner2RData_eq_1]
  decide +kernel
private lemma r5_blk_2 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 2 inner2RadBlkDef) 11008 16
      109719880 258046918656 r5FreqG).hi ≤ 22969809558288819791318410236526944321536 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_2 _ _ _ _ _ inner2RData_eq_2]
  decide +kernel
private lemma r5_blk_3 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 3 inner2RadBlkDef) 11008 16
      109719880 258046918656 r5FreqG).hi ≤ 6500937417671729345876476674395732967424 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_3 _ _ _ _ _ inner2RData_eq_3]
  decide +kernel
private lemma r5_blk_4 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 4 inner2RadBlkDef) 11008 16
      109719880 258046918656 r5FreqG).hi ≤ 9502793990640677558063934697112323751936 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_4 _ _ _ _ _ inner2RData_eq_4]
  decide +kernel
private lemma r5_blk_5 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 5 inner2RadBlkDef) 11008 16
      109719880 258046918656 r5FreqG).hi ≤ 26878035445992003681285189344038230163456 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_5 _ _ _ _ _ inner2RData_eq_5]
  decide +kernel
private lemma r5_blk_6 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 6 inner2RadBlkDef) 11008 16
      109719880 258046918656 r5FreqG).hi ≤ 37859062009615857587350779126043119714304 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_6 _ _ _ _ _ inner2RData_eq_6]
  decide +kernel
private lemma r5_blk_7 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 7 inner2RadBlkDef) 11008 16
      109719880 258046918656 r5FreqG).hi ≤ 21524800568231673676703705070901693251584 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_7 _ _ _ _ _ inner2RData_eq_7]
  decide +kernel
private lemma r5_blk_8 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 8 inner2RadBlkDef) 11008 16
      109719880 258046918656 r5FreqG).hi ≤ 17190920503158871433073218751609341739008 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_8 _ _ _ _ _ inner2RData_eq_8]
  decide +kernel
private lemma r5_blk_9 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 9 inner2RadBlkDef) 11008 16
      109719880 258046918656 r5FreqG).hi ≤ 37917820319465519572083646197838829846528 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_9 _ _ _ _ _ inner2RData_eq_9]
  decide +kernel
private lemma r5_blk_10 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 10 inner2RadBlkDef) 11008 16
      109719880 258046918656 r5FreqG).hi ≤ 809997393003908165941328935865152438272 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_10 _ _ _ _ _ inner2RData_eq_10]
  decide +kernel
private lemma r5_blk_11 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 11 inner2RadBlkDef) 11008 16
      109719880 258046918656 r5FreqG).hi ≤ 31383866689141569455002872533365643280384 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_11 _ _ _ _ _ inner2RData_eq_11]
  decide +kernel
private lemma r5_blk_12 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 12 inner2RadBlkDef) 11008 16
      109719880 258046918656 r5FreqG).hi ≤ 5695697818543324947563967262738440257536 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_12 _ _ _ _ _ inner2RData_eq_12]
  decide +kernel

lemma r5_blks_ok : ∀ i (hi : i < 13),
    (evalInner2RadBlockQuad2 (inner2RBlks.getD i inner2RadBlkDef) 11008 16
      109719880 258046918656 r5FreqG).hi ≤ r5BlkHi[i]'(by simp [r5BlkHi]; omega) := by
  intro i hi
  interval_cases i
  · exact r5_blk_0
  · exact r5_blk_1
  · exact r5_blk_2
  · exact r5_blk_3
  · exact r5_blk_4
  · exact r5_blk_5
  · exact r5_blk_6
  · exact r5_blk_7
  · exact r5_blk_8
  · exact r5_blk_9
  · exact r5_blk_10
  · exact r5_blk_11
  · exact r5_blk_12

lemma r5_final_ok :
    let loBox := r5PrefBox.mulFast ⟨0, max 0 r5BlkHi.sum⟩
    (loBox.hi + r5HiScaled) * 40 * (10 : ℤ) ^ 22 ≤
      (4871216699917 : ℤ) * 23685317815 * (8 * (11008 : ℤ)) * (10 : ℤ) ^ 39 := by
  decide

end PrimeGap186
