import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2VolterraBridge
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2RData
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R4PeA
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R4PeB
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R4PeC

set_option Elab.async false

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set

namespace PrimeGap186

def r4FreqG : List (ℕ × List (List CBox2)) :=
  r4FreqGA ++ r4FreqGB ++ r4FreqGC

def r4PrefBox : IBox2 := ⟨2345032625727357321216, 2345032625732047601664⟩
def r4BlkHi : List ℤ := [556269373001608284850303291688124757835776, 236566918609217396708097310924287233753088, 1108639066969272895049884295467455085543424, 299792327761065408087696728289033771286528, 428420682740421660121360722513300364984320, 1155880247597761474420560753478729551839232, 1512000898669886748512321408360419214491648, 810001854019977690228795561101815235739648, 624850316316541716073005214676474218414080, 1317966220241063558270422422462298991886336, 27332805641707610584391112778612213809152, 1035365844325552159425331156443606001123328, 183230989759458356077789512679562101653504]
def r4HiScaled : ℤ := 26113051686440928668709455166480712186672

lemma r4_freq_ms : r4FreqG.map Prod.fst = List.range 96 := by decide +kernel

private lemma r4_blk_0 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 0 inner2RadBlkDef) 11008 16
      123434865 258046918656 r4FreqG).hi ≤ 556269373001608284850303291688124757835776 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_0 _ _ _ _ _ inner2RData_eq_0]
  decide +kernel
private lemma r4_blk_1 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 1 inner2RadBlkDef) 11008 16
      123434865 258046918656 r4FreqG).hi ≤ 236566918609217396708097310924287233753088 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_1 _ _ _ _ _ inner2RData_eq_1]
  decide +kernel
private lemma r4_blk_2 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 2 inner2RadBlkDef) 11008 16
      123434865 258046918656 r4FreqG).hi ≤ 1108639066969272895049884295467455085543424 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_2 _ _ _ _ _ inner2RData_eq_2]
  decide +kernel
private lemma r4_blk_3 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 3 inner2RadBlkDef) 11008 16
      123434865 258046918656 r4FreqG).hi ≤ 299792327761065408087696728289033771286528 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_3 _ _ _ _ _ inner2RData_eq_3]
  decide +kernel
private lemma r4_blk_4 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 4 inner2RadBlkDef) 11008 16
      123434865 258046918656 r4FreqG).hi ≤ 428420682740421660121360722513300364984320 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_4 _ _ _ _ _ inner2RData_eq_4]
  decide +kernel
private lemma r4_blk_5 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 5 inner2RadBlkDef) 11008 16
      123434865 258046918656 r4FreqG).hi ≤ 1155880247597761474420560753478729551839232 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_5 _ _ _ _ _ inner2RData_eq_5]
  decide +kernel
private lemma r4_blk_6 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 6 inner2RadBlkDef) 11008 16
      123434865 258046918656 r4FreqG).hi ≤ 1512000898669886748512321408360419214491648 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_6 _ _ _ _ _ inner2RData_eq_6]
  decide +kernel
private lemma r4_blk_7 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 7 inner2RadBlkDef) 11008 16
      123434865 258046918656 r4FreqG).hi ≤ 810001854019977690228795561101815235739648 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_7 _ _ _ _ _ inner2RData_eq_7]
  decide +kernel
private lemma r4_blk_8 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 8 inner2RadBlkDef) 11008 16
      123434865 258046918656 r4FreqG).hi ≤ 624850316316541716073005214676474218414080 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_8 _ _ _ _ _ inner2RData_eq_8]
  decide +kernel
private lemma r4_blk_9 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 9 inner2RadBlkDef) 11008 16
      123434865 258046918656 r4FreqG).hi ≤ 1317966220241063558270422422462298991886336 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_9 _ _ _ _ _ inner2RData_eq_9]
  decide +kernel
private lemma r4_blk_10 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 10 inner2RadBlkDef) 11008 16
      123434865 258046918656 r4FreqG).hi ≤ 27332805641707610584391112778612213809152 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_10 _ _ _ _ _ inner2RData_eq_10]
  decide +kernel
private lemma r4_blk_11 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 11 inner2RadBlkDef) 11008 16
      123434865 258046918656 r4FreqG).hi ≤ 1035365844325552159425331156443606001123328 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_11 _ _ _ _ _ inner2RData_eq_11]
  decide +kernel
private lemma r4_blk_12 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 12 inner2RadBlkDef) 11008 16
      123434865 258046918656 r4FreqG).hi ≤ 183230989759458356077789512679562101653504 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_12 _ _ _ _ _ inner2RData_eq_12]
  decide +kernel

lemma r4_blks_ok : ∀ i (hi : i < 13),
    (evalInner2RadBlockQuad2 (inner2RBlks.getD i inner2RadBlkDef) 11008 16
      123434865 258046918656 r4FreqG).hi ≤ r4BlkHi[i]'(by simp [r4BlkHi]; omega) := by
  intro i hi
  interval_cases i
  · exact r4_blk_0
  · exact r4_blk_1
  · exact r4_blk_2
  · exact r4_blk_3
  · exact r4_blk_4
  · exact r4_blk_5
  · exact r4_blk_6
  · exact r4_blk_7
  · exact r4_blk_8
  · exact r4_blk_9
  · exact r4_blk_10
  · exact r4_blk_11
  · exact r4_blk_12

lemma r4_final_ok :
    let loBox := r4PrefBox.mulFast ⟨0, max 0 r4BlkHi.sum⟩
    (loBox.hi + r4HiScaled) * 40 * (10 : ℤ) ^ 22 ≤
      (425243194887 : ℤ) * 23685317815 * (8 * (11008 : ℤ)) * (10 : ℤ) ^ 41 := by
  decide

end PrimeGap186
