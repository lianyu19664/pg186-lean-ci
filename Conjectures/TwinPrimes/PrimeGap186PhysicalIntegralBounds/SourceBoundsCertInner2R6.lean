import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2VolterraBridge
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R6PeA
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R6PeB
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R6PeC
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R6PeD
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R6PeE

set_option Elab.async false

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set

namespace PrimeGap186

def r6FreqG : List (ℕ × List (List CBox2)) :=
  r6FreqGA ++ r6FreqGB ++ r6FreqGC ++ r6FreqGD ++ r6FreqGE

def r6PrefBox : IBox2 := ⟨4712950105571526297718, 4712950105571526297719⟩
def r6BlkHi : List ℤ := [604568360687257015366606642490139851963798388736, 282041051311261741446644599897112755416151883776, 1540193927642079288195480832552436878141737140224, 483478405832704812072452127758788282974818271232, 744814092606690743150589882544811477394916376576, 2353709663595591683978439759283663654029080133632, 3943419762071701417233047148420542257594290405376, 2574726010075134657703385690736454709021862002688, 2231818380069432268886205444964312107163175616512, 5480571592770434480580037675959873922233138151424, 125524047235474436013406823587701275466984849408, 5138567544018221653241164026273774286503946485760, 990392056243630103058740236069872737822472929280]
def r6HiScaled : ℤ := 11581143892425451917855590753989279863084747

lemma r6_freq_ms : r6FreqG.map Prod.fst = List.range 144 := by decide +kernel

private lemma r6_blk_0 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 0 inner2RadBlkDef) 11008 16
      164579820 258046918656 r6FreqG).hi ≤ 604568360687257015366606642490139851963798388736 := by
  rw [← evalInner2RadBlockQuad2Fast_eq]
  decide +kernel
private lemma r6_blk_1 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 1 inner2RadBlkDef) 11008 16
      164579820 258046918656 r6FreqG).hi ≤ 282041051311261741446644599897112755416151883776 := by
  rw [← evalInner2RadBlockQuad2Fast_eq]
  decide +kernel
private lemma r6_blk_2 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 2 inner2RadBlkDef) 11008 16
      164579820 258046918656 r6FreqG).hi ≤ 1540193927642079288195480832552436878141737140224 := by
  rw [← evalInner2RadBlockQuad2Fast_eq]
  decide +kernel
private lemma r6_blk_3 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 3 inner2RadBlkDef) 11008 16
      164579820 258046918656 r6FreqG).hi ≤ 483478405832704812072452127758788282974818271232 := by
  rw [← evalInner2RadBlockQuad2Fast_eq]
  decide +kernel
private lemma r6_blk_4 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 4 inner2RadBlkDef) 11008 16
      164579820 258046918656 r6FreqG).hi ≤ 744814092606690743150589882544811477394916376576 := by
  rw [← evalInner2RadBlockQuad2Fast_eq]
  decide +kernel
private lemma r6_blk_5 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 5 inner2RadBlkDef) 11008 16
      164579820 258046918656 r6FreqG).hi ≤ 2353709663595591683978439759283663654029080133632 := by
  rw [← evalInner2RadBlockQuad2Fast_eq]
  decide +kernel
private lemma r6_blk_6 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 6 inner2RadBlkDef) 11008 16
      164579820 258046918656 r6FreqG).hi ≤ 3943419762071701417233047148420542257594290405376 := by
  rw [← evalInner2RadBlockQuad2Fast_eq]
  decide +kernel
private lemma r6_blk_7 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 7 inner2RadBlkDef) 11008 16
      164579820 258046918656 r6FreqG).hi ≤ 2574726010075134657703385690736454709021862002688 := by
  rw [← evalInner2RadBlockQuad2Fast_eq]
  decide +kernel
private lemma r6_blk_8 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 8 inner2RadBlkDef) 11008 16
      164579820 258046918656 r6FreqG).hi ≤ 2231818380069432268886205444964312107163175616512 := by
  rw [← evalInner2RadBlockQuad2Fast_eq]
  decide +kernel
private lemma r6_blk_9 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 9 inner2RadBlkDef) 11008 16
      164579820 258046918656 r6FreqG).hi ≤ 5480571592770434480580037675959873922233138151424 := by
  rw [← evalInner2RadBlockQuad2Fast_eq]
  decide +kernel
private lemma r6_blk_10 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 10 inner2RadBlkDef) 11008 16
      164579820 258046918656 r6FreqG).hi ≤ 125524047235474436013406823587701275466984849408 := by
  rw [← evalInner2RadBlockQuad2Fast_eq]
  decide +kernel
private lemma r6_blk_11 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 11 inner2RadBlkDef) 11008 16
      164579820 258046918656 r6FreqG).hi ≤ 5138567544018221653241164026273774286503946485760 := by
  rw [← evalInner2RadBlockQuad2Fast_eq]
  decide +kernel
private lemma r6_blk_12 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 12 inner2RadBlkDef) 11008 16
      164579820 258046918656 r6FreqG).hi ≤ 990392056243630103058740236069872737822472929280 := by
  rw [← evalInner2RadBlockQuad2Fast_eq]
  decide +kernel

lemma r6_blks_ok : ∀ i (hi : i < 13),
    (evalInner2RadBlockQuad2 (inner2RBlks.getD i inner2RadBlkDef) 11008 16
      164579820 258046918656 r6FreqG).hi ≤ r6BlkHi[i]'(by simp [r6BlkHi]; omega) := by
  intro i hi
  interval_cases i
  · exact r6_blk_0
  · exact r6_blk_1
  · exact r6_blk_2
  · exact r6_blk_3
  · exact r6_blk_4
  · exact r6_blk_5
  · exact r6_blk_6
  · exact r6_blk_7
  · exact r6_blk_8
  · exact r6_blk_9
  · exact r6_blk_10
  · exact r6_blk_11
  · exact r6_blk_12

lemma r6_final_ok :
    let loBox := r6PrefBox.mulFast ⟨0, max 0 r6BlkHi.sum⟩
    (loBox.hi + r6HiScaled) * 40 * (10 : ℤ) ^ 22 ≤
      (23946432 : ℤ) * 23685317815 * (8 * (11008 : ℤ)) * (10 : ℤ) ^ 52 := by
  decide

end PrimeGap186
