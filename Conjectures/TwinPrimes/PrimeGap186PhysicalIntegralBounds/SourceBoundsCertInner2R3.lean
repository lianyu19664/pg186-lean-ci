import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2VolterraBridge
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2RData
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R3PeA
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R3PeB
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R3PeC

set_option Elab.async false

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set

namespace PrimeGap186

def r3FreqG : List (ℕ × List (List CBox2)) :=
  r3FreqGA ++ r3FreqGB ++ r3FreqGC

def r3PrefBox : IBox2 := ⟨1288380190868937900032, 1288380190871514775552⟩
def r3BlkHi : List ℤ := [20515925264561369193580707091358031573680128, 8764558137260642187386594811051825237590016, 41385887239180537195213763036809633126678528, 11278801521724552406584409441807399162740736, 16182059118985710152011706608424021416476672, 44031464091179469879150278394774831815983104, 58405822385403548263106295893903907510812672, 31660565578199944977886313516807922135334912, 24598955594506877459677247199037747261079552, 52382456040382276430741116172486370656256000, 1093437965836666258973228506009016251449344, 41630801846690230292405057912332649251209216, 7410264588473267683956176415590960336994304]
def r3HiScaled : ℤ := 652746956656526058251629303017537726795196

lemma r3_freq_ms : r3FreqG.map Prod.fst = List.range 96 := by decide +kernel

private lemma r3_blk_0 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 0 inner2RadBlkDef) 11008 16
      131663856 258046918656 r3FreqG).hi ≤ 20515925264561369193580707091358031573680128 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_0 _ _ _ _ _ inner2RData_eq_0]
  decide +kernel
private lemma r3_blk_1 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 1 inner2RadBlkDef) 11008 16
      131663856 258046918656 r3FreqG).hi ≤ 8764558137260642187386594811051825237590016 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_1 _ _ _ _ _ inner2RData_eq_1]
  decide +kernel
private lemma r3_blk_2 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 2 inner2RadBlkDef) 11008 16
      131663856 258046918656 r3FreqG).hi ≤ 41385887239180537195213763036809633126678528 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_2 _ _ _ _ _ inner2RData_eq_2]
  decide +kernel
private lemma r3_blk_3 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 3 inner2RadBlkDef) 11008 16
      131663856 258046918656 r3FreqG).hi ≤ 11278801521724552406584409441807399162740736 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_3 _ _ _ _ _ inner2RData_eq_3]
  decide +kernel
private lemma r3_blk_4 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 4 inner2RadBlkDef) 11008 16
      131663856 258046918656 r3FreqG).hi ≤ 16182059118985710152011706608424021416476672 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_4 _ _ _ _ _ inner2RData_eq_4]
  decide +kernel
private lemma r3_blk_5 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 5 inner2RadBlkDef) 11008 16
      131663856 258046918656 r3FreqG).hi ≤ 44031464091179469879150278394774831815983104 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_5 _ _ _ _ _ inner2RData_eq_5]
  decide +kernel
private lemma r3_blk_6 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 6 inner2RadBlkDef) 11008 16
      131663856 258046918656 r3FreqG).hi ≤ 58405822385403548263106295893903907510812672 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_6 _ _ _ _ _ inner2RData_eq_6]
  decide +kernel
private lemma r3_blk_7 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 7 inner2RadBlkDef) 11008 16
      131663856 258046918656 r3FreqG).hi ≤ 31660565578199944977886313516807922135334912 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_7 _ _ _ _ _ inner2RData_eq_7]
  decide +kernel
private lemma r3_blk_8 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 8 inner2RadBlkDef) 11008 16
      131663856 258046918656 r3FreqG).hi ≤ 24598955594506877459677247199037747261079552 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_8 _ _ _ _ _ inner2RData_eq_8]
  decide +kernel
private lemma r3_blk_9 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 9 inner2RadBlkDef) 11008 16
      131663856 258046918656 r3FreqG).hi ≤ 52382456040382276430741116172486370656256000 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_9 _ _ _ _ _ inner2RData_eq_9]
  decide +kernel
private lemma r3_blk_10 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 10 inner2RadBlkDef) 11008 16
      131663856 258046918656 r3FreqG).hi ≤ 1093437965836666258973228506009016251449344 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_10 _ _ _ _ _ inner2RData_eq_10]
  decide +kernel
private lemma r3_blk_11 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 11 inner2RadBlkDef) 11008 16
      131663856 258046918656 r3FreqG).hi ≤ 41630801846690230292405057912332649251209216 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_11 _ _ _ _ _ inner2RData_eq_11]
  decide +kernel
private lemma r3_blk_12 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 12 inner2RadBlkDef) 11008 16
      131663856 258046918656 r3FreqG).hi ≤ 7410264588473267683956176415590960336994304 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_12 _ _ _ _ _ inner2RData_eq_12]
  decide +kernel

lemma r3_blks_ok : ∀ i (hi : i < 13),
    (evalInner2RadBlockQuad2 (inner2RBlks.getD i inner2RadBlkDef) 11008 16
      131663856 258046918656 r3FreqG).hi ≤ r3BlkHi[i]'(by simp [r3BlkHi]; omega) := by
  intro i hi
  interval_cases i
  · exact r3_blk_0
  · exact r3_blk_1
  · exact r3_blk_2
  · exact r3_blk_3
  · exact r3_blk_4
  · exact r3_blk_5
  · exact r3_blk_6
  · exact r3_blk_7
  · exact r3_blk_8
  · exact r3_blk_9
  · exact r3_blk_10
  · exact r3_blk_11
  · exact r3_blk_12

lemma r3_final_ok :
    let loBox := r3PrefBox.mulFast ⟨0, max 0 r3BlkHi.sum⟩
    (loBox.hi + r3HiScaled) * 40 * (10 : ℤ) ^ 22 ≤
      (903601038105 : ℤ) * 23685317815 * (8 * (11008 : ℤ)) * (10 : ℤ) ^ 42 := by
  decide

end PrimeGap186
