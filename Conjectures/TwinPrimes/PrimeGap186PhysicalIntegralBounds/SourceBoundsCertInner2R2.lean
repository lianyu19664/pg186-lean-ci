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

private def r2FreqC0 : List (ℕ × List (List CBox2)) := r2FreqGA ++ r2FreqGB
private def r2FreqC1 : List (ℕ × List (List CBox2)) := r2FreqGC ++ r2FreqGD

private lemma r2FreqG_chunks : r2FreqG = r2FreqC0 ++ r2FreqC1 := by
  simp [r2FreqG, r2FreqC0 r2FreqC1, List.append_assoc]

private def inner2Rg0 : List (Fin 11) := [⟨0, by decide⟩]
private def inner2Rg1 : List (Fin 11) := [⟨1, by decide⟩]
private def inner2Rg2 : List (Fin 11) := [⟨2, by decide⟩]
private def inner2Rg3 : List (Fin 11) := [⟨3, by decide⟩, ⟨4, by decide⟩]
private def inner2Rg4 : List (Fin 11) := [⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]
private def inner2Rg5 : List (Fin 11) := [⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩]
private lemma inner2Rg_eq : inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3 ++ inner2Rg4 ++ inner2Rg5 = List.finRange 11 := by decide +kernel

private lemma r2_rows_chunk_hi (blk : Inner2RadBlk) (rData : List (List IBox × ℤ × ℤ))
    (fg : List (ℕ × List (List CBox2))) (h0 h1 h2 h3 h4 h5 : ℤ)
    (b0 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 170065814 258046918656 inner2Rg0 fg).hi ≤ h0)
    (b1 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 170065814 258046918656 inner2Rg1 fg).hi ≤ h1)
    (b2 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 170065814 258046918656 inner2Rg2 fg).hi ≤ h2)
    (b3 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 170065814 258046918656 inner2Rg3 fg).hi ≤ h3)
    (b4 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 170065814 258046918656 inner2Rg4 fg).hi ≤ h4)
    (b5 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 170065814 258046918656 inner2Rg5 fg).hi ≤ h5)
    : (evalInner2RadBlockQuad2FastWithRData blk rData 11008 8 170065814 258046918656 fg).hi ≤ h0 + h1 + h2 + h3 + h4 + h5 := by
  rw [← evalInner2RadBlockQuad2Rows_all, ← inner2Rg_eq]
  have a5 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 170065814 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3 ++ inner2Rg4) inner2Rg5 fg
  have a4 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 170065814 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3) inner2Rg4 fg
  have a3 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 170065814 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2) inner2Rg3 fg
  have a2 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 170065814 258046918656 (inner2Rg0 ++ inner2Rg1) inner2Rg2 fg
  have a1 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 170065814 258046918656 inner2Rg0 inner2Rg1 fg
  omega

private lemma r2_fast_append (blk : Inner2RadBlk) (rData : List (List IBox × ℤ × ℤ))
    (xs ys : List (ℕ × List (List CBox2))) :
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 8 170065814 258046918656 (xs ++ ys)).hi =
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 8 170065814 258046918656 xs).hi +
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 8 170065814 258046918656 ys).hi := by
  rw [← evalInner2RadBlockQuad2Rows_all, ← evalInner2RadBlockQuad2Rows_all, ← evalInner2RadBlockQuad2Rows_all,
      evalInner2RadBlockQuad2Rows_freq_append]
  rfl

private lemma r2_b0_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 170065814 258046918656 inner2Rg0 r2FreqC0).hi ≤ (-9426139373313235973657349893932392644546486947) := by decide +kernel
private lemma r2_b0_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 170065814 258046918656 inner2Rg1 r2FreqC0).hi ≤ (-3245861177686219565255400032247777669008088581889) := by decide +kernel
private lemma r2_b0_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 170065814 258046918656 inner2Rg2 r2FreqC0).hi ≤ (-33497649291202789684530000528980434980289792271961) := by decide +kernel
private lemma r2_b0_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 170065814 258046918656 inner2Rg3 r2FreqC0).hi ≤ (22366755827257557513924570816597201964835918885195) := by decide +kernel
private lemma r2_b0_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 170065814 258046918656 inner2Rg4 r2FreqC0).hi ≤ (3520324042151267922890374479226263602085188190317) := by decide +kernel
private lemma r2_b0_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 170065814 258046918656 inner2Rg5 r2FreqC0).hi ≤ (13117872389271332926212312846356002352839708988652) := by decide +kernel
private lemma r2_b0_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 170065814 258046918656 inner2Rg0 r2FreqC1).hi ≤ (351224781959315848218797076088475412288) := by decide +kernel
private lemma r2_b0_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 170065814 258046918656 inner2Rg1 r2FreqC1).hi ≤ (426116013914443319885725378974743920108626) := by decide +kernel
private lemma r2_b0_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 170065814 258046918656 inner2Rg2 r2FreqC1).hi ≤ (4858678261507821523184211453858741250012084) := by decide +kernel
private lemma r2_b0_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 170065814 258046918656 inner2Rg3 r2FreqC1).hi ≤ (23510563720143374676472699420950462696242420) := by decide +kernel
private lemma r2_b0_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 170065814 258046918656 inner2Rg4 r2FreqC1).hi ≤ (44300743625041864151699996418836083431763606) := by decide +kernel
private lemma r2_b0_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 170065814 258046918656 inner2Rg5 r2FreqC1).hi ≤ (12246652940171767942773300558024609965058304) := by decide +kernel
private lemma r2_blk_0 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 0 inner2RadBlkDef) 11008 8 170065814 258046918656 r2FreqG).hi ≤ 2252990622503790306283137568425708599978242342912 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_0 _ _ _ _ _ inner2RData_eq_0, r2FreqG_chunks]
  simp only [r2_fast_append]
  have hc0 := r2_rows_chunk_hi (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 r2FreqC0 (-9426139373313235973657349893932392644546486947) (-3245861177686219565255400032247777669008088581889) (-33497649291202789684530000528980434980289792271961) (22366755827257557513924570816597201964835918885195) (3520324042151267922890374479226263602085188190317) (13117872389271332926212312846356002352839708988652) r2_b0_g0_c0 r2_b0_g1_c0 r2_b0_g2_c0 r2_b0_g3_c0 r2_b0_g4_c0 r2_b0_g5_c0
  have hc1 := r2_rows_chunk_hi (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 r2FreqC1 (351224781959315848218797076088475412288) (426116013914443319885725378974743920108626) (4858678261507821523184211453858741250012084) (23510563720143374676472699420950462696242420) (44300743625041864151699996418836083431763606) (12246652940171767942773300558024609965058304) r2_b0_g0_c1 r2_b0_g1_c1 r2_b0_g2_c1 r2_b0_g3_c1 r2_b0_g4_c1 r2_b0_g5_c1
  omega

private lemma r2_b1_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 170065814 258046918656 inner2Rg0 r2FreqC0).hi ≤ (-503118370456023081784835064035530260321892550) := by decide +kernel
private lemma r2_b1_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 170065814 258046918656 inner2Rg1 r2FreqC0).hi ≤ (-1453014870937276538699505535430020460830268852175) := by decide +kernel
private lemma r2_b1_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 170065814 258046918656 inner2Rg2 r2FreqC0).hi ≤ (-14475530159894030148889967221349134793433687053279) := by decide +kernel
private lemma r2_b1_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 170065814 258046918656 inner2Rg3 r2FreqC0).hi ≤ (9804356093237017224209220864208823557710956114565) := by decide +kernel
private lemma r2_b1_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 170065814 258046918656 inner2Rg4 r2FreqC0).hi ≤ (1202135823022675854574815567513795310237056410466) := by decide +kernel
private lemma r2_b1_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 170065814 258046918656 inner2Rg5 r2FreqC0).hi ≤ (5901668475939656560095108163866214864317318278891) := by decide +kernel
private lemma r2_b1_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 170065814 258046918656 inner2Rg0 r2FreqC1).hi ≤ (19767224517482066421561711283708253578) := by decide +kernel
private lemma r2_b1_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 170065814 258046918656 inner2Rg1 r2FreqC1).hi ≤ (199529872014413530363498707679274630078646) := by decide +kernel
private lemma r2_b1_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 170065814 258046918656 inner2Rg2 r2FreqC1).hi ≤ (2200379374325773386357156105780111457441516) := by decide +kernel
private lemma r2_b1_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 170065814 258046918656 inner2Rg3 r2FreqC1).hi ≤ (10586030439381001017258692003711484822129254) := by decide +kernel
private lemma r2_b1_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 170065814 258046918656 inner2Rg4 r2FreqC1).hi ≤ (20266034004027500688260799733212698499712672) := by decide +kernel
private lemma r2_b1_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 170065814 258046918656 inner2Rg5 r2FreqC1).hi ≤ (5589439237455197563430149965263024824363320) := by decide +kernel
private lemma r2_blk_1 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 1 inner2RadBlkDef) 11008 8 170065814 258046918656 r2FreqG).hi ≤ 979539077250134214808894835241209416524903743488 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_1 _ _ _ _ _ inner2RData_eq_1, r2FreqG_chunks]
  simp only [r2_fast_append]
  have hc0 := r2_rows_chunk_hi (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 r2FreqC0 (-503118370456023081784835064035530260321892550) (-1453014870937276538699505535430020460830268852175) (-14475530159894030148889967221349134793433687053279) (9804356093237017224209220864208823557710956114565) (1202135823022675854574815567513795310237056410466) (5901668475939656560095108163866214864317318278891) r2_b1_g0_c0 r2_b1_g1_c0 r2_b1_g2_c0 r2_b1_g3_c0 r2_b1_g4_c0 r2_b1_g5_c0
  have hc1 := r2_rows_chunk_hi (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 r2FreqC1 (19767224517482066421561711283708253578) (199529872014413530363498707679274630078646) (2200379374325773386357156105780111457441516) (10586030439381001017258692003711484822129254) (20266034004027500688260799733212698499712672) (5589439237455197563430149965263024824363320) r2_b1_g0_c1 r2_b1_g1_c1 r2_b1_g2_c1 r2_b1_g3_c1 r2_b1_g4_c1 r2_b1_g5_c1
  omega

private lemma r2_b2_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 170065814 258046918656 inner2Rg0 r2FreqC0).hi ≤ (26680573883418408354402759411553332361231643018) := by decide +kernel
private lemma r2_b2_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 170065814 258046918656 inner2Rg1 r2FreqC0).hi ≤ (-7409254147949223606781049766033264431378332953079) := by decide +kernel
private lemma r2_b2_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 170065814 258046918656 inner2Rg2 r2FreqC0).hi ≤ (-69616919558608319861993944614659625422687090878696) := by decide +kernel
private lemma r2_b2_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 170065814 258046918656 inner2Rg3 r2FreqC0).hi ≤ (48311471329128423107869033681089784170542173772650) := by decide +kernel
private lemma r2_b2_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 170065814 258046918656 inner2Rg4 r2FreqC0).hi ≤ (3084167858838386369276772088981471760701182072128) := by decide +kernel
private lemma r2_b2_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 170065814 258046918656 inner2Rg5 r2FreqC0).hi ≤ (30364121544116528501008070413823712443008069097614) := by decide +kernel
private lemma r2_b2_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 170065814 258046918656 inner2Rg0 r2FreqC1).hi ≤ (957863288188089374075807025610203679146) := by decide +kernel
private lemma r2_b2_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 170065814 258046918656 inner2Rg1 r2FreqC1).hi ≤ (870081973250662920387929632960898521099614) := by decide +kernel
private lemma r2_b2_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 170065814 258046918656 inner2Rg2 r2FreqC1).hi ≤ (9069678995520484534183254973933544233454526) := by decide +kernel
private lemma r2_b2_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 170065814 258046918656 inner2Rg3 r2FreqC1).hi ≤ (43173085305010682752565526472370695238607826) := by decide +kernel
private lemma r2_b2_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 170065814 258046918656 inner2Rg4 r2FreqC1).hi ≤ (85045243815592312599664140546033776801097698) := by decide +kernel
private lemma r2_b2_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 170065814 258046918656 inner2Rg5 r2FreqC1).hi ≤ (23353837422791806608606905623736819850000604) := by decide +kernel
private lemma r2_blk_2 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 2 inner2RadBlkDef) 11008 8 170065814 258046918656 r2FreqG).hi ≤ 4762326146137281472305589706533727461669303484416 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_2 _ _ _ _ _ inner2RData_eq_2, r2FreqG_chunks]
  simp only [r2_fast_append]
  have hc0 := r2_rows_chunk_hi (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 r2FreqC0 (26680573883418408354402759411553332361231643018) (-7409254147949223606781049766033264431378332953079) (-69616919558608319861993944614659625422687090878696) (48311471329128423107869033681089784170542173772650) (3084167858838386369276772088981471760701182072128) (30364121544116528501008070413823712443008069097614) r2_b2_g0_c0 r2_b2_g1_c0 r2_b2_g2_c0 r2_b2_g3_c0 r2_b2_g4_c0 r2_b2_g5_c0
  have hc1 := r2_rows_chunk_hi (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 r2FreqC1 (957863288188089374075807025610203679146) (870081973250662920387929632960898521099614) (9069678995520484534183254973933544233454526) (43173085305010682752565526472370695238607826) (85045243815592312599664140546033776801097698) (23353837422791806608606905623736819850000604) r2_b2_g0_c1 r2_b2_g1_c1 r2_b2_g2_c1 r2_b2_g3_c1 r2_b2_g4_c1 r2_b2_g5_c1
  omega

private lemma r2_b3_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 170065814 258046918656 inner2Rg0 r2FreqC0).hi ≤ (15725584852248508435354569516807879197024029254) := by decide +kernel
private lemma r2_b3_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 170065814 258046918656 inner2Rg1 r2FreqC0).hi ≤ (-2179000128233947088910652389214157820914428926180) := by decide +kernel
private lemma r2_b3_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 170065814 258046918656 inner2Rg2 r2FreqC0).hi ≤ (-19316802601840464722776810694623495385228890064633) := by decide +kernel
private lemma r2_b3_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 170065814 258046918656 inner2Rg3 r2FreqC0).hi ≤ (13742837872365226014715013411741948747654226838584) := by decide +kernel
private lemma r2_b3_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 170065814 258046918656 inner2Rg4 r2FreqC0).hi ≤ (61727994444705432836591106731239891492209581070) := by decide +kernel
private lemma r2_b3_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 170065814 258046918656 inner2Rg5 r2FreqC0).hi ≤ (9011827333372799883691940904120987315988129600247) := by decide +kernel
private lemma r2_b3_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 170065814 258046918656 inner2Rg0 r2FreqC1).hi ≤ (632189840734296466014265407378491144106) := by decide +kernel
private lemma r2_b3_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 170065814 258046918656 inner2Rg1 r2FreqC1).hi ≤ (299252902183072450353084384072229484400952) := by decide +kernel
private lemma r2_b3_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 170065814 258046918656 inner2Rg2 r2FreqC1).hi ≤ (2956032703038164751206997810619151787398018) := by decide +kernel
private lemma r2_b3_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 170065814 258046918656 inner2Rg3 r2FreqC1).hi ≤ (13908508349910020733033523981875162841845406) := by decide +kernel
private lemma r2_b3_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 170065814 258046918656 inner2Rg4 r2FreqC1).hi ≤ (28226816101422679959295543201210947988749676) := by decide +kernel
private lemma r2_b3_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 170065814 258046918656 inner2Rg5 r2FreqC1).hi ≤ (7711548322873422179286665647044926225732808) := by decide +kernel
private lemma r2_blk_3 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 3 inner2RadBlkDef) 11008 8 170065814 258046918656 r2FreqG).hi ≤ 1336904667307547301783186530354956722999648059392 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_3 _ _ _ _ _ inner2RData_eq_3, r2FreqG_chunks]
  simp only [r2_fast_append]
  have hc0 := r2_rows_chunk_hi (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 r2FreqC0 (15725584852248508435354569516807879197024029254) (-2179000128233947088910652389214157820914428926180) (-19316802601840464722776810694623495385228890064633) (13742837872365226014715013411741948747654226838584) (61727994444705432836591106731239891492209581070) (9011827333372799883691940904120987315988129600247) r2_b3_g0_c0 r2_b3_g1_c0 r2_b3_g2_c0 r2_b3_g3_c0 r2_b3_g4_c0 r2_b3_g5_c0
  have hc1 := r2_rows_chunk_hi (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 r2FreqC1 (632189840734296466014265407378491144106) (299252902183072450353084384072229484400952) (2956032703038164751206997810619151787398018) (13908508349910020733033523981875162841845406) (28226816101422679959295543201210947988749676) (7711548322873422179286665647044926225732808) r2_b3_g0_c1 r2_b3_g1_c1 r2_b3_g2_c1 r2_b3_g3_c1 r2_b3_g4_c1 r2_b3_g5_c1
  omega

private lemma r2_b4_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 170065814 258046918656 inner2Rg0 r2FreqC0).hi ≤ (29003378084309285738892787586818502611834100391) := by decide +kernel
private lemma r2_b4_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 170065814 258046918656 inner2Rg1 r2FreqC0).hi ≤ (-3248271523190969638938776219588391897846554904495) := by decide +kernel
private lemma r2_b4_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 170065814 258046918656 inner2Rg2 r2FreqC0).hi ≤ (-27957566934371569003131225509340233895226603619429) := by decide +kernel
private lemma r2_b4_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 170065814 258046918656 inner2Rg3 r2FreqC0).hi ≤ (20148128576451395025346072233726069550216641326876) := by decide +kernel
private lemma r2_b4_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 170065814 258046918656 inner2Rg4 r2FreqC0).hi ≤ (-524372879299788159739203485383714261960861061092) := by decide +kernel
private lemma r2_b4_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 170065814 258046918656 inner2Rg5 r2FreqC0).hi ≤ (13499389704477320202672288490134644167593581286324) := by decide +kernel
private lemma r2_b4_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 170065814 258046918656 inner2Rg0 r2FreqC1).hi ≤ (1157880265671196113715959347050170967412) := by decide +kernel
private lemma r2_b4_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 170065814 258046918656 inner2Rg1 r2FreqC1).hi ≤ (440173516541000096973186469888777283774670) := by decide +kernel
private lemma r2_b4_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 170065814 258046918656 inner2Rg2 r2FreqC1).hi ≤ (4229607081436374031876249412023981298197948) := by decide +kernel
private lemma r2_b4_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 170065814 258046918656 inner2Rg3 r2FreqC1).hi ≤ (19772980993816710796927616682818331550948010) := by decide +kernel
private lemma r2_b4_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 170065814 258046918656 inner2Rg4 r2FreqC1).hi ≤ (40784660073627463653780550102807215563210160) := by decide +kernel
private lemma r2_b4_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 170065814 258046918656 inner2Rg5 r2FreqC1).hi ≤ (11110800725124537517337498701010133774549210) := by decide +kernel
private lemma r2_blk_4 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 4 inner2RadBlkDef) 11008 8 170065814 258046918656 r2FreqG).hi ≤ 1947168637475018661230968891532827208767758139392 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_4 _ _ _ _ _ inner2RData_eq_4, r2FreqG_chunks]
  simp only [r2_fast_append]
  have hc0 := r2_rows_chunk_hi (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 r2FreqC0 (29003378084309285738892787586818502611834100391) (-3248271523190969638938776219588391897846554904495) (-27957566934371569003131225509340233895226603619429) (20148128576451395025346072233726069550216641326876) (-524372879299788159739203485383714261960861061092) (13499389704477320202672288490134644167593581286324) r2_b4_g0_c0 r2_b4_g1_c0 r2_b4_g2_c0 r2_b4_g3_c0 r2_b4_g4_c0 r2_b4_g5_c0
  have hc1 := r2_rows_chunk_hi (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 r2FreqC1 (1157880265671196113715959347050170967412) (440173516541000096973186469888777283774670) (4229607081436374031876249412023981298197948) (19772980993816710796927616682818331550948010) (40784660073627463653780550102807215563210160) (11110800725124537517337498701010133774549210) r2_b4_g0_c1 r2_b4_g1_c1 r2_b4_g2_c1 r2_b4_g3_c1 r2_b4_g4_c1 r2_b4_g5_c1
  omega

private lemma r2_b5_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 170065814 258046918656 inner2Rg0 r2FreqC0).hi ≤ (118074611730531137844549135804457104517873816976) := by decide +kernel
private lemma r2_b5_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 170065814 258046918656 inner2Rg1 r2FreqC0).hi ≤ (-9581927884808183538933878496210788269435358407282) := by decide +kernel
private lemma r2_b5_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 170065814 258046918656 inner2Rg2 r2FreqC0).hi ≤ (-77435145575217634727563228386574020210540141252226) := by decide +kernel
private lemma r2_b5_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 170065814 258046918656 inner2Rg3 r2FreqC0).hi ≤ (57386548572839588936677874418561383057316386532933) := by decide +kernel
private lemma r2_b5_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 170065814 258046918656 inner2Rg4 r2FreqC0).hi ≤ (-5266063742884929312963880974551763625292314669887) := by decide +kernel
private lemma r2_b5_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 170065814 258046918656 inner2Rg5 r2FreqC0).hi ≤ (40247142956870651800708792548068835330415680636142) := by decide +kernel
private lemma r2_b5_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 170065814 258046918656 inner2Rg0 r2FreqC1).hi ≤ (4216984520186200541636026431448292753150) := by decide +kernel
private lemma r2_b5_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 170065814 258046918656 inner2Rg1 r2FreqC1).hi ≤ (1136562518813401012145173995066868777442956) := by decide +kernel
private lemma r2_b5_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 170065814 258046918656 inner2Rg2 r2FreqC1).hi ≤ (10293652021816063972329715442375345326502076) := by decide +kernel
private lemma r2_b5_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 170065814 258046918656 inner2Rg3 r2FreqC1).hi ≤ (47406917386224197142758540871098111722121500) := by decide +kernel
private lemma r2_b5_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 170065814 258046918656 inner2Rg4 r2FreqC1).hi ≤ (101459563017994643176821092324523645753257622) := by decide +kernel
private lemma r2_b5_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 170065814 258046918656 inner2Rg5 r2FreqC1).hi ≤ (27461483327481030244360569427256052316600828) := by decide +kernel
private lemma r2_blk_5 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 5 inner2RadBlkDef) 11008 8 170065814 258046918656 r2FreqG).hi ≤ 5471024891469101645091548191881638601659768635392 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_5 _ _ _ _ _ inner2RData_eq_5, r2FreqG_chunks]
  simp only [r2_fast_append]
  have hc0 := r2_rows_chunk_hi (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 r2FreqC0 (118074611730531137844549135804457104517873816976) (-9581927884808183538933878496210788269435358407282) (-77435145575217634727563228386574020210540141252226) (57386548572839588936677874418561383057316386532933) (-5266063742884929312963880974551763625292314669887) (40247142956870651800708792548068835330415680636142) r2_b5_g0_c0 r2_b5_g1_c0 r2_b5_g2_c0 r2_b5_g3_c0 r2_b5_g4_c0 r2_b5_g5_c0
  have hc1 := r2_rows_chunk_hi (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 r2FreqC1 (4216984520186200541636026431448292753150) (1136562518813401012145173995066868777442956) (10293652021816063972329715442375345326502076) (47406917386224197142758540871098111722121500) (101459563017994643176821092324523645753257622) (27461483327481030244360569427256052316600828) r2_b5_g0_c1 r2_b5_g1_c1 r2_b5_g2_c1 r2_b5_g3_c1 r2_b5_g4_c1 r2_b5_g5_c1
  omega

private lemma r2_b6_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 170065814 258046918656 inner2Rg0 r2FreqC0).hi ≤ (247706001042893026533887489371716570777555937309) := by decide +kernel
private lemma r2_b6_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 170065814 258046918656 inner2Rg1 r2FreqC0).hi ≤ (-14446725279263336222730682365596828768110791068962) := by decide +kernel
private lemma r2_b6_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 170065814 258046918656 inner2Rg2 r2FreqC0).hi ≤ (-105461942421426954454982065532174439555211906014620) := by decide +kernel
private lemma r2_b6_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 170065814 258046918656 inner2Rg3 r2FreqC0).hi ≤ (81859956405878079461379592236875315799864050758563) := by decide +kernel
private lemma r2_b6_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 170065814 258046918656 inner2Rg4 r2FreqC0).hi ≤ (-16307368584762458220849218565920297924429217743841) := by decide +kernel
private lemma r2_b6_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 170065814 258046918656 inner2Rg5 r2FreqC0).hi ≤ (61750189042350047385836464862809056492930930783180) := by decide +kernel
private lemma r2_b6_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 170065814 258046918656 inner2Rg0 r2FreqC1).hi ≤ (8428654917421329960756690306947477344172) := by decide +kernel
private lemma r2_b6_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 170065814 258046918656 inner2Rg1 r2FreqC1).hi ≤ (1582603414102177069055595909668624200511972) := by decide +kernel
private lemma r2_b6_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 170065814 258046918656 inner2Rg2 r2FreqC1).hi ≤ (13039812952688017881215391871356956151317446) := by decide +kernel
private lemma r2_b6_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 170065814 258046918656 inner2Rg3 r2FreqC1).hi ≤ (58426587062049065509226587658553594639903110) := by decide +kernel
private lemma r2_b6_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 170065814 258046918656 inner2Rg4 r2FreqC1).hi ≤ (133498258972700606691737771760910327167840676) := by decide +kernel
private lemma r2_b6_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 170065814 258046918656 inner2Rg5 r2FreqC1).hi ≤ (35719189759037340805525867625096201204538950) := by decide +kernel
private lemma r2_blk_6 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 6 inner2RadBlkDef) 11008 8 170065814 258046918656 r2FreqG).hi ≤ 7645163724177478962088102138528193045853605199872 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_6 _ _ _ _ _ inner2RData_eq_6, r2FreqG_chunks]
  simp only [r2_fast_append]
  have hc0 := r2_rows_chunk_hi (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 r2FreqC0 (247706001042893026533887489371716570777555937309) (-14446725279263336222730682365596828768110791068962) (-105461942421426954454982065532174439555211906014620) (81859956405878079461379592236875315799864050758563) (-16307368584762458220849218565920297924429217743841) (61750189042350047385836464862809056492930930783180) r2_b6_g0_c0 r2_b6_g1_c0 r2_b6_g2_c0 r2_b6_g3_c0 r2_b6_g4_c0 r2_b6_g5_c0
  have hc1 := r2_rows_chunk_hi (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 r2FreqC1 (8428654917421329960756690306947477344172) (1582603414102177069055595909668624200511972) (13039812952688017881215391871356956151317446) (58426587062049065509226587658553594639903110) (133498258972700606691737771760910327167840676) (35719189759037340805525867625096201204538950) r2_b6_g0_c1 r2_b6_g1_c1 r2_b6_g2_c1 r2_b6_g3_c1 r2_b6_g4_c1 r2_b6_g5_c1
  omega

private lemma r2_b7_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 170065814 258046918656 inner2Rg0 r2FreqC0).hi ≤ (179163652355459380869161247522707356656381943066) := by decide +kernel
private lemma r2_b7_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 170065814 258046918656 inner2Rg1 r2FreqC0).hi ≤ (-8691583549038965466632480019942678943457827263112) := by decide +kernel
private lemma r2_b7_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 170065814 258046918656 inner2Rg2 r2FreqC0).hi ≤ (-58303285476895466817424901615515676695662965615822) := by decide +kernel
private lemma r2_b7_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 170065814 258046918656 inner2Rg3 r2FreqC0).hi ≤ (47072819023966915906990318061904584702974498940363) := by decide +kernel
private lemma r2_b7_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 170065814 258046918656 inner2Rg4 r2FreqC0).hi ≤ (-13622650861412832846885784800287242764290431763185) := by decide +kernel
private lemma r2_b7_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 170065814 258046918656 inner2Rg5 r2FreqC0).hi ≤ (37692236690311984075541596995559153144134867422605) := by decide +kernel
private lemma r2_b7_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 170065814 258046918656 inner2Rg0 r2FreqC1).hi ≤ (7213593521389546425441401602522003755762) := by decide +kernel
private lemma r2_b7_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 170065814 258046918656 inner2Rg1 r2FreqC1).hi ≤ (1115175256215987150895506754362711501721832) := by decide +kernel
private lemma r2_b7_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 170065814 258046918656 inner2Rg2 r2FreqC1).hi ≤ (8500055325207042056704253359081923735715008) := by decide +kernel
private lemma r2_b7_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 170065814 258046918656 inner2Rg3 r2FreqC1).hi ≤ (36985899917628950790169880511452925081503942) := by decide +kernel
private lemma r2_b7_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 170065814 258046918656 inner2Rg4 r2FreqC1).hi ≤ (90057222445957302574233144038871395279867916) := by decide +kernel
private lemma r2_b7_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 170065814 258046918656 inner2Rg5 r2FreqC1).hi ≤ (23788298499891903971869788799933266515795550) := by decide +kernel
private lemma r2_blk_7 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 7 inner2RadBlkDef) 11008 8 170065814 258046918656 r2FreqG).hi ≤ 4328627208523593940416998669660179701320063647744 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_7 _ _ _ _ _ inner2RData_eq_7, r2FreqG_chunks]
  simp only [r2_fast_append]
  have hc0 := r2_rows_chunk_hi (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 r2FreqC0 (179163652355459380869161247522707356656381943066) (-8691583549038965466632480019942678943457827263112) (-58303285476895466817424901615515676695662965615822) (47072819023966915906990318061904584702974498940363) (-13622650861412832846885784800287242764290431763185) (37692236690311984075541596995559153144134867422605) r2_b7_g0_c0 r2_b7_g1_c0 r2_b7_g2_c0 r2_b7_g3_c0 r2_b7_g4_c0 r2_b7_g5_c0
  have hc1 := r2_rows_chunk_hi (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 r2FreqC1 (7213593521389546425441401602522003755762) (1115175256215987150895506754362711501721832) (8500055325207042056704253359081923735715008) (36985899917628950790169880511452925081503942) (90057222445957302574233144038871395279867916) (23788298499891903971869788799933266515795550) r2_b7_g0_c1 r2_b7_g1_c1 r2_b7_g2_c1 r2_b7_g3_c1 r2_b7_g4_c1 r2_b7_g5_c1
  omega

private lemma r2_b8_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 170065814 258046918656 inner2Rg0 r2FreqC0).hi ≤ (161602938932704742589861508942986665177042307979) := by decide +kernel
private lemma r2_b8_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 170065814 258046918656 inner2Rg1 r2FreqC0).hi ≤ (-7184344065284200771607881806439374922104883220974) := by decide +kernel
private lemma r2_b8_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 170065814 258046918656 inner2Rg2 r2FreqC0).hi ≤ (-45777625711408418129282084456609128581220516789204) := by decide +kernel
private lemma r2_b8_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 170065814 258046918656 inner2Rg3 r2FreqC0).hi ≤ (37861766353226809890398245697063645906907564865541) := by decide +kernel
private lemma r2_b8_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 170065814 258046918656 inner2Rg4 r2FreqC0).hi ≤ (-13039613995919511950618678796563667411964198453910) := by decide +kernel
private lemma r2_b8_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 170065814 258046918656 inner2Rg5 r2FreqC0).hi ≤ (31429146574202672049394050767471131282996770342974) := by decide +kernel
private lemma r2_b8_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 170065814 258046918656 inner2Rg0 r2FreqC1).hi ≤ (6861893650989663958313851679163364610876) := by decide +kernel
private lemma r2_b8_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 170065814 258046918656 inner2Rg1 r2FreqC1).hi ≤ (959727364402323142614437478618791710044294) := by decide +kernel
private lemma r2_b8_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 170065814 258046918656 inner2Rg2 r2FreqC1).hi ≤ (6976425914177118091954066721925711490065486) := by decide +kernel
private lemma r2_b8_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 170065814 258046918656 inner2Rg3 r2FreqC1).hi ≤ (29768583616003317832125418957621042615685028) := by decide +kernel
private lemma r2_b8_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 170065814 258046918656 inner2Rg4 r2FreqC1).hi ≤ (75566256050222639573700701117390245936373420) := by decide +kernel
private lemma r2_b8_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 170065814 258046918656 inner2Rg5 r2FreqC1).hi ≤ (19804629389485287937050128911488314290893318) := by decide +kernel
private lemma r2_blk_8 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 8 inner2RadBlkDef) 11008 8 170065814 258046918656 r2FreqG).hi ≤ 3452477653275616431652051737940886640781072269312 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_8 _ _ _ _ _ inner2RData_eq_8, r2FreqG_chunks]
  simp only [r2_fast_append]
  have hc0 := r2_rows_chunk_hi (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 r2FreqC0 (161602938932704742589861508942986665177042307979) (-7184344065284200771607881806439374922104883220974) (-45777625711408418129282084456609128581220516789204) (37861766353226809890398245697063645906907564865541) (-13039613995919511950618678796563667411964198453910) (31429146574202672049394050767471131282996770342974) r2_b8_g0_c0 r2_b8_g1_c0 r2_b8_g2_c0 r2_b8_g3_c0 r2_b8_g4_c0 r2_b8_g5_c0
  have hc1 := r2_rows_chunk_hi (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 r2FreqC1 (6861893650989663958313851679163364610876) (959727364402323142614437478618791710044294) (6976425914177118091954066721925711490065486) (29768583616003317832125418957621042615685028) (75566256050222639573700701117390245936373420) (19804629389485287937050128911488314290893318) r2_b8_g0_c1 r2_b8_g1_c1 r2_b8_g2_c1 r2_b8_g3_c1 r2_b8_g4_c1 r2_b8_g5_c1
  omega

private lemma r2_b9_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 170065814 258046918656 inner2Rg0 r2FreqC0).hi ≤ (411101760942862569413208086104975807043837321713) := by decide +kernel
private lemma r2_b9_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 170065814 258046918656 inner2Rg1 r2FreqC0).hi ≤ (-16594469541022713865343149628044577603345522698268) := by decide +kernel
private lemma r2_b9_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 170065814 258046918656 inner2Rg2 r2FreqC0).hi ≤ (-98675776906368940548600239031771311935044495527533) := by decide +kernel
private lemma r2_b9_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 170065814 258046918656 inner2Rg3 r2FreqC0).hi ≤ (84299817743175707474869053022770185658163509350821) := by decide +kernel
private lemma r2_b9_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 170065814 258046918656 inner2Rg4 r2FreqC0).hi ≤ (-35271399740841462560982444088598859468660717282378) := by decide +kernel
private lemma r2_b9_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 170065814 258046918656 inner2Rg5 r2FreqC0).hi ≤ (73439361065560140927747641602239564805326512227594) := by decide +kernel
private lemma r2_b9_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 170065814 258046918656 inner2Rg0 r2FreqC1).hi ≤ (15617152766633033736775745843192422635038) := by decide +kernel
private lemma r2_b9_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 170065814 258046918656 inner2Rg1 r2FreqC1).hi ≤ (1947813031123125569544344464407876032607060) := by decide +kernel
private lemma r2_b9_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 170065814 258046918656 inner2Rg2 r2FreqC1).hi ≤ (13289738555942904689544352880063056119302200) := by decide +kernel
private lemma r2_b9_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 170065814 258046918656 inner2Rg3 r2FreqC1).hi ≤ (55075999512152650732033294031209788025722378) := by decide +kernel
private lemma r2_b9_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 170065814 258046918656 inner2Rg4 r2FreqC1).hi ≤ (148497405951765735106552057463235895819791216) := by decide +kernel
private lemma r2_b9_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 170065814 258046918656 inner2Rg5 r2FreqC1).hi ≤ (38485937324757878040274659435003797305999980) := by decide +kernel
private lemma r2_blk_9 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 9 inner2RadBlkDef) 11008 8 170065814 258046918656 r2FreqG).hi ≤ 7612011647069945902650563803055847031219746242560 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_9 _ _ _ _ _ inner2RData_eq_9, r2FreqG_chunks]
  simp only [r2_fast_append]
  have hc0 := r2_rows_chunk_hi (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 r2FreqC0 (411101760942862569413208086104975807043837321713) (-16594469541022713865343149628044577603345522698268) (-98675776906368940548600239031771311935044495527533) (84299817743175707474869053022770185658163509350821) (-35271399740841462560982444088598859468660717282378) (73439361065560140927747641602239564805326512227594) r2_b9_g0_c0 r2_b9_g1_c0 r2_b9_g2_c0 r2_b9_g3_c0 r2_b9_g4_c0 r2_b9_g5_c0
  have hc1 := r2_rows_chunk_hi (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 r2FreqC1 (15617152766633033736775745843192422635038) (1947813031123125569544344464407876032607060) (13289738555942904689544352880063056119302200) (55075999512152650732033294031209788025722378) (148497405951765735106552057463235895819791216) (38485937324757878040274659435003797305999980) r2_b9_g0_c1 r2_b9_g1_c1 r2_b9_g2_c1 r2_b9_g3_c1 r2_b9_g4_c1 r2_b9_g5_c1
  omega

private lemma r2_b10_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 170065814 258046918656 inner2Rg0 r2FreqC0).hi ≤ (9570330396355944813599647261897714796055738243) := by decide +kernel
private lemma r2_b10_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 170065814 258046918656 inner2Rg1 r2FreqC0).hi ≤ (-365591741864898346275270852201460008662795212724) := by decide +kernel
private lemma r2_b10_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 170065814 258046918656 inner2Rg2 r2FreqC0).hi ≤ (-2074995026900266012566167498206610577707138374481) := by decide +kernel
private lemma r2_b10_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 170065814 258046918656 inner2Rg3 r2FreqC0).hi ≤ (1812002214145389845576716174666136796291798973316) := by decide +kernel
private lemma r2_b10_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 170065814 258046918656 inner2Rg4 r2FreqC0).hi ≤ (-848562113749753646192545294793189627600237684287) := by decide +kernel
private lemma r2_b10_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 170065814 258046918656 inner2Rg5 r2FreqC0).hi ≤ (1630171023266348491139289045755298184235962149417) := by decide +kernel
private lemma r2_b10_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 170065814 258046918656 inner2Rg0 r2FreqC1).hi ≤ (434214038176310551360116474114355162558) := by decide +kernel
private lemma r2_b10_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 170065814 258046918656 inner2Rg1 r2FreqC1).hi ≤ (50722237435775972225168895825399603618260) := by decide +kernel
private lemma r2_b10_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 170065814 258046918656 inner2Rg2 r2FreqC1).hi ≤ (331729328771751525286855781030911869865124) := by decide +kernel
private lemma r2_b10_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 170065814 258046918656 inner2Rg3 r2FreqC1).hi ≤ (1344482146978116800332274128721844919354732) := by decide +kernel
private lemma r2_b10_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 170065814 258046918656 inner2Rg4 r2FreqC1).hi ≤ (3788212099183860214677668676285564058715374) := by decide +kernel
private lemma r2_b10_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 170065814 258046918656 inner2Rg5 r2FreqC1).hi ≤ (973957269364662054715904749542692849810214) := by decide +kernel
private lemma r2_blk_10 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 10 inner2RadBlkDef) 11008 8 170065814 258046918656 r2FreqG).hi ≤ 162667906764527021710405523380318030084687527936 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_10 _ _ _ _ _ inner2RData_eq_10, r2FreqG_chunks]
  simp only [r2_fast_append]
  have hc0 := r2_rows_chunk_hi (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 r2FreqC0 (9570330396355944813599647261897714796055738243) (-365591741864898346275270852201460008662795212724) (-2074995026900266012566167498206610577707138374481) (1812002214145389845576716174666136796291798973316) (-848562113749753646192545294793189627600237684287) (1630171023266348491139289045755298184235962149417) r2_b10_g0_c0 r2_b10_g1_c0 r2_b10_g2_c0 r2_b10_g3_c0 r2_b10_g4_c0 r2_b10_g5_c0
  have hc1 := r2_rows_chunk_hi (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 r2FreqC1 (434214038176310551360116474114355162558) (50722237435775972225168895825399603618260) (331729328771751525286855781030911869865124) (1344482146978116800332274128721844919354732) (3788212099183860214677668676285564058715374) (973957269364662054715904749542692849810214) r2_b10_g0_c1 r2_b10_g1_c1 r2_b10_g2_c1 r2_b10_g3_c1 r2_b10_g4_c1 r2_b10_g5_c1
  omega

private lemma r2_b11_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 170065814 258046918656 inner2Rg0 r2FreqC0).hi ≤ (395117080236302391058810199199166550612729683892) := by decide +kernel
private lemma r2_b11_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 170065814 258046918656 inner2Rg1 r2FreqC0).hi ≤ (-14518585030058422541732473815349695597604997743422) := by decide +kernel
private lemma r2_b11_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 170065814 258046918656 inner2Rg2 r2FreqC0).hi ≤ (-79387594198683648853129695975086576016733061944943) := by decide +kernel
private lemma r2_b11_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 170065814 258046918656 inner2Rg3 r2FreqC0).hi ≤ (70538608540071334997010175447667243594018397533697) := by decide +kernel
private lemma r2_b11_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 170065814 258046918656 inner2Rg4 r2FreqC0).hi ≤ (-35846691053149131945880997434411117938786799759874) := by decide +kernel
private lemma r2_b11_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 170065814 258046918656 inner2Rg5 r2FreqC0).hi ≤ (65124487941100986827462670713130982240541953905938) := by decide +kernel
private lemma r2_b11_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 170065814 258046918656 inner2Rg0 r2FreqC1).hi ≤ (16323036973695860831569467390684550466168) := by decide +kernel
private lemma r2_b11_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 170065814 258046918656 inner2Rg1 r2FreqC1).hi ≤ (1815862089139964028879618707602970506397560) := by decide +kernel
private lemma r2_b11_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 170065814 258046918656 inner2Rg2 r2FreqC1).hi ≤ (11475576675064228925611316223014100287478872) := by decide +kernel
private lemma r2_b11_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 170065814 258046918656 inner2Rg3 r2FreqC1).hi ≤ (45612984116366425385986514628745782640128920) := by decide +kernel
private lemma r2_b11_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 170065814 258046918656 inner2Rg4 r2FreqC1).hi ≤ (133461902478100224043348465125022092632025640) := by decide +kernel
private lemma r2_b11_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 170065814 258046918656 inner2Rg5 r2FreqC1).hi ≤ (34083738028827053119710607105224519831873960) := by decide +kernel
private lemma r2_blk_11 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 11 inner2RadBlkDef) 11008 8 170065814 258046918656 r2FreqG).hi ≤ 6308158164276764831298689817211298053960289484800 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_11 _ _ _ _ _ inner2RData_eq_11, r2FreqG_chunks]
  simp only [r2_fast_append]
  have hc0 := r2_rows_chunk_hi (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 r2FreqC0 (395117080236302391058810199199166550612729683892) (-14518585030058422541732473815349695597604997743422) (-79387594198683648853129695975086576016733061944943) (70538608540071334997010175447667243594018397533697) (-35846691053149131945880997434411117938786799759874) (65124487941100986827462670713130982240541953905938) r2_b11_g0_c0 r2_b11_g1_c0 r2_b11_g2_c0 r2_b11_g3_c0 r2_b11_g4_c0 r2_b11_g5_c0
  have hc1 := r2_rows_chunk_hi (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 r2FreqC1 (16323036973695860831569467390684550466168) (1815862089139964028879618707602970506397560) (11475576675064228925611316223014100287478872) (45612984116366425385986514628745782640128920) (133461902478100224043348465125022092632025640) (34083738028827053119710607105224519831873960) r2_b11_g0_c1 r2_b11_g1_c1 r2_b11_g2_c1 r2_b11_g3_c1 r2_b11_g4_c1 r2_b11_g5_c1
  omega

private lemma r2_b12_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 170065814 258046918656 inner2Rg0 r2FreqC0).hi ≤ (76682886664994439590395093702506887675375360188) := by decide +kernel
private lemma r2_b12_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 170065814 258046918656 inner2Rg1 r2FreqC0).hi ≤ (-2708406913362833969308738271083754232894225722076) := by decide +kernel
private lemma r2_b12_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 170065814 258046918656 inner2Rg2 r2FreqC0).hi ≤ (-14201326615277284987225177680169220469772377208392) := by decide +kernel
private lemma r2_b12_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 170065814 258046918656 inner2Rg3 r2FreqC0).hi ≤ (12867330565299878827221001167374421877498832333540) := by decide +kernel
private lemma r2_b12_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 170065814 258046918656 inner2Rg4 r2FreqC0).hi ≤ (-7116407293528767413116085645008949747588687922301) := by decide +kernel
private lemma r2_b12_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 170065814 258046918656 inner2Rg5 r2FreqC0).hi ≤ (12227951115081956575996055975741762133028226343882) := by decide +kernel
private lemma r2_b12_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 170065814 258046918656 inner2Rg0 r2FreqC1).hi ≤ (3463109443924551527799482764933657594914) := by decide +kernel
private lemma r2_b12_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 170065814 258046918656 inner2Rg1 r2FreqC1).hi ≤ (366893066801509722237943418062311127211830) := by decide +kernel
private lemma r2_b12_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 170065814 258046918656 inner2Rg2 r2FreqC1).hi ≤ (2232991445864402413726054596211254902419258) := by decide +kernel
private lemma r2_b12_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 170065814 258046918656 inner2Rg3 r2FreqC1).hi ≤ (8673335014860846972354741949822724580741314) := by decide +kernel
private lemma r2_b12_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 170065814 258046918656 inner2Rg4 r2FreqC1).hi ≤ (26509783917665985739993745028237911659460974) := by decide +kernel
private lemma r2_b12_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 170065814 258046918656 inner2Rg5 r2FreqC1).hi ≤ (6718868027847788619653812723843580451071542) := by decide +kernel
private lemma r2_blk_12 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 12 inner2RadBlkDef) 11008 8 170065814 258046918656 r2FreqG).hi ≤ 1146338636751331785517205297036641358010828980224 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_12 _ _ _ _ _ inner2RData_eq_12, r2FreqG_chunks]
  simp only [r2_fast_append]
  have hc0 := r2_rows_chunk_hi (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 r2FreqC0 (76682886664994439590395093702506887675375360188) (-2708406913362833969308738271083754232894225722076) (-14201326615277284987225177680169220469772377208392) (12867330565299878827221001167374421877498832333540) (-7116407293528767413116085645008949747588687922301) (12227951115081956575996055975741762133028226343882) r2_b12_g0_c0 r2_b12_g1_c0 r2_b12_g2_c0 r2_b12_g3_c0 r2_b12_g4_c0 r2_b12_g5_c0
  have hc1 := r2_rows_chunk_hi (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 r2FreqC1 (3463109443924551527799482764933657594914) (366893066801509722237943418062311127211830) (2232991445864402413726054596211254902419258) (8673335014860846972354741949822724580741314) (26509783917665985739993745028237911659460974) (6718868027847788619653812723843580451071542) r2_b12_g0_c1 r2_b12_g1_c1 r2_b12_g2_c1 r2_b12_g3_c1 r2_b12_g4_c1 r2_b12_g5_c1
  omega

lemma r2_blks_ok : ∀ i (hi : i < 13),
    (evalInner2RadBlockQuad2 (inner2RBlks.getD i inner2RadBlkDef) 11008 8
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
