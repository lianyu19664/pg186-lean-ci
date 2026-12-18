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
private def inner2Rg3 : List (Fin 11) := [⟨3, by decide⟩]
private def inner2Rg4 : List (Fin 11) := [⟨4, by decide⟩]
private def inner2Rg5 : List (Fin 11) := [⟨5, by decide⟩, ⟨6, by decide⟩]
private def inner2Rg6 : List (Fin 11) := [⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩]
private lemma inner2Rg_eq : inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3 ++ inner2Rg4 ++ inner2Rg5 ++ inner2Rg6 = List.finRange 11 := by decide +kernel

private lemma r2_rows_chunk_hi (blk : Inner2RadBlk) (rData : List (List IBox × ℤ × ℤ))
    (fg : List (ℕ × List (List CBox2))) (h0 h1 h2 h3 h4 h5 h6 : ℤ)
    (b0 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 170065814 258046918656 inner2Rg0 fg).hi ≤ h0)
    (b1 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 170065814 258046918656 inner2Rg1 fg).hi ≤ h1)
    (b2 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 170065814 258046918656 inner2Rg2 fg).hi ≤ h2)
    (b3 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 170065814 258046918656 inner2Rg3 fg).hi ≤ h3)
    (b4 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 170065814 258046918656 inner2Rg4 fg).hi ≤ h4)
    (b5 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 170065814 258046918656 inner2Rg5 fg).hi ≤ h5)
    (b6 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 170065814 258046918656 inner2Rg6 fg).hi ≤ h6)
    : (evalInner2RadBlockQuad2FastWithRData blk rData 11008 16 170065814 258046918656 fg).hi ≤ h0 + h1 + h2 + h3 + h4 + h5 + h6 := by
  rw [← evalInner2RadBlockQuad2Rows_all, ← inner2Rg_eq]
  have a6 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 170065814 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3 ++ inner2Rg4 ++ inner2Rg5) inner2Rg6 fg
  have a5 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 170065814 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3 ++ inner2Rg4) inner2Rg5 fg
  have a4 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 170065814 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3) inner2Rg4 fg
  have a3 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 170065814 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2) inner2Rg3 fg
  have a2 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 170065814 258046918656 (inner2Rg0 ++ inner2Rg1) inner2Rg2 fg
  have a1 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 170065814 258046918656 inner2Rg0 inner2Rg1 fg
  omega

private lemma r2_fast_append (blk : Inner2RadBlk) (rData : List (List IBox × ℤ × ℤ))
    (xs ys : List (ℕ × List (List CBox2))) :
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 16 170065814 258046918656 (xs ++ ys)).hi =
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 16 170065814 258046918656 xs).hi +
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 16 170065814 258046918656 ys).hi := by
  rw [← evalInner2RadBlockQuad2Rows_all, ← evalInner2RadBlockQuad2Rows_all, ← evalInner2RadBlockQuad2Rows_all,
      evalInner2RadBlockQuad2Rows_freq_append]
  rfl

private lemma r2_b0_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 170065814 258046918656 inner2Rg0 r2FreqC0).hi ≤ (-9426139373678590447144672726246483315526179044) := by decide +kernel
private lemma r2_b0_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 170065814 258046918656 inner2Rg1 r2FreqC0).hi ≤ (-3245861177687055746026630193535878694062039678897) := by decide +kernel
private lemma r2_b0_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 170065814 258046918656 inner2Rg2 r2FreqC0).hi ≤ (-33497649291205828114706974286544021692611997934540) := by decide +kernel
private lemma r2_b0_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 170065814 258046918656 inner2Rg3 r2FreqC0).hi ≤ (33800909892832412885465307125918138228751539667104) := by decide +kernel
private lemma r2_b0_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 170065814 258046918656 inner2Rg4 r2FreqC0).hi ≤ (-11434154065580692245835539414811739391787855048200) := by decide +kernel
private lemma r2_b0_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 170065814 258046918656 inner2Rg5 r2FreqC0).hi ≤ (-37018523603059375317664856897204303550881604853712) := by decide +kernel
private lemma r2_b0_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 170065814 258046918656 inner2Rg6 r2FreqC0).hi ≤ (53656720034473976233239539526081684503911901493031) := by decide +kernel
private lemma r2_b0_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 170065814 258046918656 inner2Rg0 r2FreqC1).hi ≤ (351211791255541408848265928235728023600) := by decide +kernel
private lemma r2_b0_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 170065814 258046918656 inner2Rg1 r2FreqC1).hi ≤ (426115343532410584215782169764546191242004) := by decide +kernel
private lemma r2_b0_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 170065814 258046918656 inner2Rg2 r2FreqC1).hi ≤ (4858670040312576287029415938282154866847250) := by decide +kernel
private lemma r2_b0_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 170065814 258046918656 inner2Rg3 r2FreqC1).hi ≤ (11904632946150118915160721504197986728233092) := by decide +kernel
private lemma r2_b0_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 170065814 258046918656 inner2Rg4 r2FreqC1).hi ≤ (11605879988948585252212901292917669079139402) := by decide +kernel
private lemma r2_b0_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 170065814 258046918656 inner2Rg5 r2FreqC1).hi ≤ (22307576280642786952078839155891710264234738) := by decide +kernel
private lemma r2_b0_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 170065814 258046918656 inner2Rg6 r2FreqC1).hi ≤ (34239721947112137258369186568633993950220482) := by decide +kernel
private lemma r2_blk_0 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 0 inner2RadBlkDef) 11008 16 170065814 258046918656 r2FreqG).hi ≤ 2252990622503790306283137568425708599978242342912 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_0 _ _ _ _ _ inner2RData_eq_0, r2FreqG_chunks]
  simp only [r2_fast_append]
  have hc0 := r2_rows_chunk_hi (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 r2FreqC0 (-9426139373678590447144672726246483315526179044) (-3245861177687055746026630193535878694062039678897) (-33497649291205828114706974286544021692611997934540) (33800909892832412885465307125918138228751539667104) (-11434154065580692245835539414811739391787855048200) (-37018523603059375317664856897204303550881604853712) (53656720034473976233239539526081684503911901493031) r2_b0_g0_c0 r2_b0_g1_c0 r2_b0_g2_c0 r2_b0_g3_c0 r2_b0_g4_c0 r2_b0_g5_c0 r2_b0_g6_c0
  have hc1 := r2_rows_chunk_hi (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 r2FreqC1 (351211791255541408848265928235728023600) (426115343532410584215782169764546191242004) (4858670040312576287029415938282154866847250) (11904632946150118915160721504197986728233092) (11605879988948585252212901292917669079139402) (22307576280642786952078839155891710264234738) (34239721947112137258369186568633993950220482) r2_b0_g0_c1 r2_b0_g1_c1 r2_b0_g2_c1 r2_b0_g3_c1 r2_b0_g4_c1 r2_b0_g5_c1 r2_b0_g6_c1
  omega

private lemma r2_b1_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 170065814 258046918656 inner2Rg0 r2FreqC0).hi ≤ (-503118370456152450812454735888850160026993265) := by decide +kernel
private lemma r2_b1_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 170065814 258046918656 inner2Rg1 r2FreqC0).hi ≤ (-1453014870937276847713730523287250256810701353002) := by decide +kernel
private lemma r2_b1_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 170065814 258046918656 inner2Rg2 r2FreqC0).hi ≤ (-14475530159894031231768998785455322416922703287130) := by decide +kernel
private lemma r2_b1_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 170065814 258046918656 inner2Rg3 r2FreqC0).hi ≤ (14634682557667403766356718224391039929530575723822) := by decide +kernel
private lemma r2_b1_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 170065814 258046918656 inner2Rg4 r2FreqC0).hi ≤ (-4830326464430388606661656807119064092734254439965) := by decide +kernel
private lemma r2_b1_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 170065814 258046918656 inner2Rg5 r2FreqC0).hi ≤ (-16497814466304613719486733021211576334258534410913) := by decide +kernel
private lemma r2_b1_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 170065814 258046918656 inner2Rg6 r2FreqC0).hi ≤ (23601618765266943299075221635867079326995976097699) := by decide +kernel
private lemma r2_b1_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 170065814 258046918656 inner2Rg0 r2FreqC1).hi ≤ (19767221206683217778727872232369222828) := by decide +kernel
private lemma r2_b1_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 170065814 258046918656 inner2Rg1 r2FreqC1).hi ≤ (199529871837624818742974144816035815735292) := by decide +kernel
private lemma r2_b1_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 170065814 258046918656 inner2Rg2 r2FreqC1).hi ≤ (2200379372232058774656438244461145026395082) := by decide +kernel
private lemma r2_b1_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 170065814 258046918656 inner2Rg3 r2FreqC1).hi ≤ (5399883553731914139633085660956814567490228) := by decide +kernel
private lemma r2_b1_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 170065814 258046918656 inner2Rg4 r2FreqC1).hi ≤ (5186146872698073133195656090563834336932630) := by decide +kernel
private lemma r2_b1_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 170065814 258046918656 inner2Rg5 r2FreqC1).hi ≤ (10133581655118654785916656326890903594356436) := by decide +kernel
private lemma r2_b1_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 170065814 258046918656 inner2Rg6 r2FreqC1).hi ≤ (15721891561159069701313568870156707902044730) := by decide +kernel
private lemma r2_blk_1 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 1 inner2RadBlkDef) 11008 16 170065814 258046918656 r2FreqG).hi ≤ 979539077250134214808894835241209416524903743488 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_1 _ _ _ _ _ inner2RData_eq_1, r2FreqG_chunks]
  simp only [r2_fast_append]
  have hc0 := r2_rows_chunk_hi (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 r2FreqC0 (-503118370456152450812454735888850160026993265) (-1453014870937276847713730523287250256810701353002) (-14475530159894031231768998785455322416922703287130) (14634682557667403766356718224391039929530575723822) (-4830326464430388606661656807119064092734254439965) (-16497814466304613719486733021211576334258534410913) (23601618765266943299075221635867079326995976097699) r2_b1_g0_c0 r2_b1_g1_c0 r2_b1_g2_c0 r2_b1_g3_c0 r2_b1_g4_c0 r2_b1_g5_c0 r2_b1_g6_c0
  have hc1 := r2_rows_chunk_hi (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 r2FreqC1 (19767221206683217778727872232369222828) (199529871837624818742974144816035815735292) (2200379372232058774656438244461145026395082) (5399883553731914139633085660956814567490228) (5186146872698073133195656090563834336932630) (10133581655118654785916656326890903594356436) (15721891561159069701313568870156707902044730) r2_b1_g0_c1 r2_b1_g1_c1 r2_b1_g2_c1 r2_b1_g3_c1 r2_b1_g4_c1 r2_b1_g5_c1 r2_b1_g6_c1
  omega

private lemma r2_b2_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 170065814 258046918656 inner2Rg0 r2FreqC0).hi ≤ (26680573740789645929838841722169114669652858399) := by decide +kernel
private lemma r2_b2_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 170065814 258046918656 inner2Rg1 r2FreqC0).hi ≤ (-7409254148290827488116801910435668458181400724059) := by decide +kernel
private lemma r2_b2_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 170065814 258046918656 inner2Rg2 r2FreqC0).hi ≤ (-69616919559758188011798752365733518295898606114512) := by decide +kernel
private lemma r2_b2_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 170065814 258046918656 inner2Rg3 r2FreqC0).hi ≤ (70615115349640160434146899459575515611518416265968) := by decide +kernel
private lemma r2_b2_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 170065814 258046918656 inner2Rg4 r2FreqC0).hi ≤ (-22303644022757689061529014937936561828158031002566) := by decide +kernel
private lemma r2_b2_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 170065814 258046918656 inner2Rg5 r2FreqC0).hi ≤ (-83626659334585853270641909264609156420055053213208) := by decide +kernel
private lemma r2_b2_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 170065814 258046918656 inner2Rg6 r2FreqC0).hi ≤ (117074948734390091810414299743949163072329358437353) := by decide +kernel
private lemma r2_b2_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 170065814 258046918656 inner2Rg0 r2FreqC1).hi ≤ (949633738532979899095178155439950894788) := by decide +kernel
private lemma r2_b2_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 170065814 258046918656 inner2Rg1 r2FreqC1).hi ≤ (869628351850132043918218732850522677933606) := by decide +kernel
private lemma r2_b2_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 170065814 258046918656 inner2Rg2 r2FreqC1).hi ≤ (9064514692944047612675256293130847855316708) := by decide +kernel
private lemma r2_b2_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 170065814 258046918656 inner2Rg3 r2FreqC1).hi ≤ (22304031640518132100485226906881568976411928) := by decide +kernel
private lemma r2_b2_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 170065814 258046918656 inner2Rg4 r2FreqC1).hi ≤ (20837216187995410302873137678422042495776080) := by decide +kernel
private lemma r2_b2_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 170065814 258046918656 inner2Rg5 r2FreqC1).hi ≤ (41984165790683009654314913691243176893062608) := by decide +kernel
private lemma r2_b2_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 170065814 258046918656 inner2Rg6 r2FreqC1).hi ≤ (66352463876039885113032650977631608442445644) := by decide +kernel
private lemma r2_blk_2 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 2 inner2RadBlkDef) 11008 16 170065814 258046918656 r2FreqG).hi ≤ 4762326146137281472305589706533727461669303484416 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_2 _ _ _ _ _ inner2RData_eq_2, r2FreqG_chunks]
  simp only [r2_fast_append]
  have hc0 := r2_rows_chunk_hi (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 r2FreqC0 (26680573740789645929838841722169114669652858399) (-7409254148290827488116801910435668458181400724059) (-69616919559758188011798752365733518295898606114512) (70615115349640160434146899459575515611518416265968) (-22303644022757689061529014937936561828158031002566) (-83626659334585853270641909264609156420055053213208) (117074948734390091810414299743949163072329358437353) r2_b2_g0_c0 r2_b2_g1_c0 r2_b2_g2_c0 r2_b2_g3_c0 r2_b2_g4_c0 r2_b2_g5_c0 r2_b2_g6_c0
  have hc1 := r2_rows_chunk_hi (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 r2FreqC1 (949633738532979899095178155439950894788) (869628351850132043918218732850522677933606) (9064514692944047612675256293130847855316708) (22304031640518132100485226906881568976411928) (20837216187995410302873137678422042495776080) (41984165790683009654314913691243176893062608) (66352463876039885113032650977631608442445644) r2_b2_g0_c1 r2_b2_g1_c1 r2_b2_g2_c1 r2_b2_g3_c1 r2_b2_g4_c1 r2_b2_g5_c1 r2_b2_g6_c1
  omega

private lemma r2_b3_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 170065814 258046918656 inner2Rg0 r2FreqC0).hi ≤ (15725584852247695447158205315915635696871379526) := by decide +kernel
private lemma r2_b3_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 170065814 258046918656 inner2Rg1 r2FreqC0).hi ≤ (-2179000128233949198959466597008058702578450575889) := by decide +kernel
private lemma r2_b3_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 170065814 258046918656 inner2Rg2 r2FreqC0).hi ≤ (-19316802601840471383254412266847614576498005147305) := by decide +kernel
private lemma r2_b3_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 170065814 258046918656 inner2Rg3 r2FreqC0).hi ≤ (19661168663322903520625674392541254405293072222627) := by decide +kernel
private lemma r2_b3_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 170065814 258046918656 inner2Rg4 r2FreqC0).hi ≤ (-5918330790957690237250914286555754428370907751834) := by decide +kernel
private lemma r2_b3_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 170065814 258046918656 inner2Rg5 r2FreqC0).hi ≤ (-24478887784273574182866699597814003092693421393457) := by decide +kernel
private lemma r2_b3_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 170065814 258046918656 inner2Rg6 r2FreqC0).hi ≤ (33552443112091061626475825401486313966551178188379) := by decide +kernel
private lemma r2_b3_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 170065814 258046918656 inner2Rg0 r2FreqC1).hi ≤ (632189819330285670546222599187505854344) := by decide +kernel
private lemma r2_b3_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 170065814 258046918656 inner2Rg1 r2FreqC1).hi ≤ (299252900922394615823864046768446425516576) := by decide +kernel
private lemma r2_b3_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 170065814 258046918656 inner2Rg2 r2FreqC1).hi ≤ (2956032689547994653153794287509995875349444) := by decide +kernel
private lemma r2_b3_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 170065814 258046918656 inner2Rg3 r2FreqC1).hi ≤ (7292071253087916238327007831274957246748804) := by decide +kernel
private lemma r2_b3_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 170065814 258046918656 inner2Rg4 r2FreqC1).hi ≤ (6616437013557553160399153100432282109188604) := by decide +kernel
private lemma r2_b3_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 170065814 258046918656 inner2Rg5 r2FreqC1).hi ≤ (13773772127205346868228467922434510725530602) := by decide +kernel
private lemma r2_b3_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 170065814 258046918656 inner2Rg6 r2FreqC1).hi ≤ (22164592131890211301758122126102988355606916) := by decide +kernel
private lemma r2_blk_3 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 3 inner2RadBlkDef) 11008 16 170065814 258046918656 r2FreqG).hi ≤ 1336904667307547301783186530354956722999648059392 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_3 _ _ _ _ _ inner2RData_eq_3, r2FreqG_chunks]
  simp only [r2_fast_append]
  have hc0 := r2_rows_chunk_hi (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 r2FreqC0 (15725584852247695447158205315915635696871379526) (-2179000128233949198959466597008058702578450575889) (-19316802601840471383254412266847614576498005147305) (19661168663322903520625674392541254405293072222627) (-5918330790957690237250914286555754428370907751834) (-24478887784273574182866699597814003092693421393457) (33552443112091061626475825401486313966551178188379) r2_b3_g0_c0 r2_b3_g1_c0 r2_b3_g2_c0 r2_b3_g3_c0 r2_b3_g4_c0 r2_b3_g5_c0 r2_b3_g6_c0
  have hc1 := r2_rows_chunk_hi (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 r2FreqC1 (632189819330285670546222599187505854344) (299252900922394615823864046768446425516576) (2956032689547994653153794287509995875349444) (7292071253087916238327007831274957246748804) (6616437013557553160399153100432282109188604) (13773772127205346868228467922434510725530602) (22164592131890211301758122126102988355606916) r2_b3_g0_c1 r2_b3_g1_c1 r2_b3_g2_c1 r2_b3_g3_c1 r2_b3_g4_c1 r2_b3_g5_c1 r2_b3_g6_c1
  omega

private lemma r2_b4_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 170065814 258046918656 inner2Rg0 r2FreqC0).hi ≤ (29003378084292244734073913073983247707441145819) := by decide +kernel
private lemma r2_b4_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 170065814 258046918656 inner2Rg1 r2FreqC0).hi ≤ (-3248271523191014502307047061731367865857341149448) := by decide +kernel
private lemma r2_b4_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 170065814 258046918656 inner2Rg2 r2FreqC0).hi ≤ (-27957566934371707181081605767409365837775946850573) := by decide +kernel
private lemma r2_b4_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 170065814 258046918656 inner2Rg3 r2FreqC0).hi ≤ (28507131120345606891244619384762018408756668758394) := by decide +kernel
private lemma r2_b4_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 170065814 258046918656 inner2Rg4 r2FreqC0).hi ≤ (-8359002543894476686868310053244288080007288412352) := by decide +kernel
private lemma r2_b4_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 170065814 258046918656 inner2Rg5 r2FreqC0).hi ≤ (-36426080175968155609787754198862997241996629552846) := by decide +kernel
private lemma r2_b4_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 170065814 258046918656 inner2Rg6 r2FreqC0).hi ≤ (49401097001145313227233622457787100142672335753579) := by decide +kernel
private lemma r2_b4_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 170065814 258046918656 inner2Rg0 r2FreqC1).hi ≤ (1157879768240707097636490724265595919940) := by decide +kernel
private lemma r2_b4_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 170065814 258046918656 inner2Rg1 r2FreqC1).hi ≤ (440173486709344219795598890123626991204828) := by decide +kernel
private lemma r2_b4_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 170065814 258046918656 inner2Rg2 r2FreqC1).hi ≤ (4229606769643789068919315296687586155456874) := by decide +kernel
private lemma r2_b4_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 170065814 258046918656 inner2Rg3 r2FreqC1).hi ≤ (10447219442999128768518167137875730863045924) := by decide +kernel
private lemma r2_b4_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 170065814 258046918656 inner2Rg4 r2FreqC1).hi ≤ (9325759627066511546364320026280062409648234) := by decide +kernel
private lemma r2_b4_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 170065814 258046918656 inner2Rg5 r2FreqC1).hi ≤ (19774156940670088849873982497370053291455876) := by decide +kernel
private lemma r2_b4_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 170065814 258046918656 inner2Rg6 r2FreqC1).hi ≤ (32121300023676124202828893837094715723600082) := by decide +kernel
private lemma r2_blk_4 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 4 inner2RadBlkDef) 11008 16 170065814 258046918656 r2FreqG).hi ≤ 1947168637475018661230968891532827208767758139392 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_4 _ _ _ _ _ inner2RData_eq_4, r2FreqG_chunks]
  simp only [r2_fast_append]
  have hc0 := r2_rows_chunk_hi (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 r2FreqC0 (29003378084292244734073913073983247707441145819) (-3248271523191014502307047061731367865857341149448) (-27957566934371707181081605767409365837775946850573) (28507131120345606891244619384762018408756668758394) (-8359002543894476686868310053244288080007288412352) (-36426080175968155609787754198862997241996629552846) (49401097001145313227233622457787100142672335753579) r2_b4_g0_c0 r2_b4_g1_c0 r2_b4_g2_c0 r2_b4_g3_c0 r2_b4_g4_c0 r2_b4_g5_c0 r2_b4_g6_c0
  have hc1 := r2_rows_chunk_hi (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 r2FreqC1 (1157879768240707097636490724265595919940) (440173486709344219795598890123626991204828) (4229606769643789068919315296687586155456874) (10447219442999128768518167137875730863045924) (9325759627066511546364320026280062409648234) (19774156940670088849873982497370053291455876) (32121300023676124202828893837094715723600082) r2_b4_g0_c1 r2_b4_g1_c1 r2_b4_g2_c1 r2_b4_g3_c1 r2_b4_g4_c1 r2_b4_g5_c1 r2_b4_g6_c1
  omega

private lemma r2_b5_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 170065814 258046918656 inner2Rg0 r2FreqC0).hi ≤ (118074611608527824066494878117166833530242272895) := by decide +kernel
private lemma r2_b5_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 170065814 258046918656 inner2Rg1 r2FreqC0).hi ≤ (-9581927885131342393411629605177142917578386672864) := by decide +kernel
private lemma r2_b5_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 170065814 258046918656 inner2Rg2 r2FreqC0).hi ≤ (-77435145576171348903677485615937203323673296935940) := by decide +kernel
private lemma r2_b5_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 170065814 258046918656 inner2Rg3 r2FreqC0).hi ≤ (79269480723532540273539036122489482693976067438870) := by decide +kernel
private lemma r2_b5_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 170065814 258046918656 inner2Rg4 r2FreqC0).hi ≤ (-21882932152554600253357511496921394123765307668015) := by decide +kernel
private lemma r2_b5_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 170065814 258046918656 inner2Rg5 r2FreqC0).hi ≤ (-107170196063659570660795263526863624058299711282882) := by decide +kernel
private lemma r2_b5_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 170065814 258046918656 inner2Rg6 r2FreqC0).hi ≤ (142151275274957176012375850295534088091812469467604) := by decide +kernel
private lemma r2_b5_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 170065814 258046918656 inner2Rg0 r2FreqC1).hi ≤ (4210380552035648681084824849727794313776) := by decide +kernel
private lemma r2_b5_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 170065814 258046918656 inner2Rg1 r2FreqC1).hi ≤ (1136154873913768505814997320799104116021112) := by decide +kernel
private lemma r2_b5_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 170065814 258046918656 inner2Rg2 r2FreqC1).hi ≤ (10289564778631609490697987403277548584744472) := by decide +kernel
private lemma r2_b5_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 170065814 258046918656 inner2Rg3 r2FreqC1).hi ≤ (25484417434410135721378864140660689924366466) := by decide +kernel
private lemma r2_b5_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 170065814 258046918656 inner2Rg4 r2FreqC1).hi ≤ (21897369650120215772670385578752927464568138) := by decide +kernel
private lemma r2_b5_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 170065814 258046918656 inner2Rg5 r2FreqC1).hi ≤ (48483457290253130140193897791641117992801348) := by decide +kernel
private lemma r2_b5_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 170065814 258046918656 inner2Rg6 r2FreqC1).hi ≤ (80386954101576032583831478003127699672777772) := by decide +kernel
private lemma r2_blk_5 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 5 inner2RadBlkDef) 11008 16 170065814 258046918656 r2FreqG).hi ≤ 5471024891469101645091548191881638601659768635392 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_5 _ _ _ _ _ inner2RData_eq_5, r2FreqG_chunks]
  simp only [r2_fast_append]
  have hc0 := r2_rows_chunk_hi (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 r2FreqC0 (118074611608527824066494878117166833530242272895) (-9581927885131342393411629605177142917578386672864) (-77435145576171348903677485615937203323673296935940) (79269480723532540273539036122489482693976067438870) (-21882932152554600253357511496921394123765307668015) (-107170196063659570660795263526863624058299711282882) (142151275274957176012375850295534088091812469467604) r2_b5_g0_c0 r2_b5_g1_c0 r2_b5_g2_c0 r2_b5_g3_c0 r2_b5_g4_c0 r2_b5_g5_c0 r2_b5_g6_c0
  have hc1 := r2_rows_chunk_hi (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 r2FreqC1 (4210380552035648681084824849727794313776) (1136154873913768505814997320799104116021112) (10289564778631609490697987403277548584744472) (25484417434410135721378864140660689924366466) (21897369650120215772670385578752927464568138) (48483457290253130140193897791641117992801348) (80386954101576032583831478003127699672777772) r2_b5_g0_c1 r2_b5_g1_c1 r2_b5_g2_c1 r2_b5_g3_c1 r2_b5_g4_c1 r2_b5_g5_c1 r2_b5_g6_c1
  omega

private lemma r2_b6_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 170065814 258046918656 inner2Rg0 r2FreqC0).hi ≤ (247705999948191035705473866339195150439442053649) := by decide +kernel
private lemma r2_b6_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 170065814 258046918656 inner2Rg1 r2FreqC0).hi ≤ (-14446725282293298187238931549641626807785306581774) := by decide +kernel
private lemma r2_b6_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 170065814 258046918656 inner2Rg2 r2FreqC0).hi ≤ (-105461942429665531061881780292251806912663901893604) := by decide +kernel
private lemma r2_b6_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 170065814 258046918656 inner2Rg3 r2FreqC0).hi ≤ (108686511877732537294634900247226585826684076438608) := by decide +kernel
private lemma r2_b6_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 170065814 258046918656 inner2Rg4 r2FreqC0).hi ≤ (-26826555488077313278251764403244644578712900723234) := by decide +kernel
private lemma r2_b6_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 170065814 258046918656 inner2Rg5 r2FreqC0).hi ≤ (-161340053449631122718264156493710251331994761011383) := by decide +kernel
private lemma r2_b6_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 170065814 258046918656 inner2Rg6 r2FreqC0).hi ≤ (206782873883146899946451902239734677467788822644466) := by decide +kernel
private lemma r2_b6_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 170065814 258046918656 inner2Rg0 r2FreqC1).hi ≤ (8353578074381460067187013444758553459374) := by decide +kernel
private lemma r2_b6_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 170065814 258046918656 inner2Rg1 r2FreqC1).hi ≤ (1577685958095922328924051271016480934384858) := by decide +kernel
private lemma r2_b6_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 170065814 258046918656 inner2Rg2 r2FreqC1).hi ≤ (12994270741415992070228337812425992306517836) := by decide +kernel
private lemma r2_b6_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 170065814 258046918656 inner2Rg3 r2FreqC1).hi ≤ (32320152807672011573792251423275012406575262) := by decide +kernel
private lemma r2_b6_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 170065814 258046918656 inner2Rg4 r2FreqC1).hi ≤ (25827520015370704956767108881615849469593144) := by decide +kernel
private lemma r2_b6_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 170065814 258046918656 inner2Rg5 r2FreqC1).hi ≤ (62116351202044753722015161091840778588171794) := by decide +kernel
private lemma r2_b6_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 170065814 258046918656 inner2Rg6 r2FreqC1).hi ≤ (106527399719148719604765445434563432036539490) := by decide +kernel
private lemma r2_blk_6 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 6 inner2RadBlkDef) 11008 16 170065814 258046918656 r2FreqG).hi ≤ 7645163724177478962088102138528193045853605199872 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_6 _ _ _ _ _ inner2RData_eq_6, r2FreqG_chunks]
  simp only [r2_fast_append]
  have hc0 := r2_rows_chunk_hi (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 r2FreqC0 (247705999948191035705473866339195150439442053649) (-14446725282293298187238931549641626807785306581774) (-105461942429665531061881780292251806912663901893604) (108686511877732537294634900247226585826684076438608) (-26826555488077313278251764403244644578712900723234) (-161340053449631122718264156493710251331994761011383) (206782873883146899946451902239734677467788822644466) r2_b6_g0_c0 r2_b6_g1_c0 r2_b6_g2_c0 r2_b6_g3_c0 r2_b6_g4_c0 r2_b6_g5_c0 r2_b6_g6_c0
  have hc1 := r2_rows_chunk_hi (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 r2FreqC1 (8353578074381460067187013444758553459374) (1577685958095922328924051271016480934384858) (12994270741415992070228337812425992306517836) (32320152807672011573792251423275012406575262) (25827520015370704956767108881615849469593144) (62116351202044753722015161091840778588171794) (106527399719148719604765445434563432036539490) r2_b6_g0_c1 r2_b6_g1_c1 r2_b6_g2_c1 r2_b6_g3_c1 r2_b6_g4_c1 r2_b6_g5_c1 r2_b6_g6_c1
  omega

private lemma r2_b7_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 170065814 258046918656 inner2Rg0 r2FreqC0).hi ≤ (179163652352664267429117696800097085973722941613) := by decide +kernel
private lemma r2_b7_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 170065814 258046918656 inner2Rg1 r2FreqC0).hi ≤ (-8691583549047264966660454799073033508362371817822) := by decide +kernel
private lemma r2_b7_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 170065814 258046918656 inner2Rg2 r2FreqC0).hi ≤ (-58303285476916121122371665940623627463157914122165) := by decide +kernel
private lemma r2_b7_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 170065814 258046918656 inner2Rg3 r2FreqC0).hi ≤ (60440690089396151990490519392293341203285439457853) := by decide +kernel
private lemma r2_b7_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 170065814 258046918656 inner2Rg4 r2FreqC0).hi ≤ (-13367871065469051836247763514624045844587934597196) := by decide +kernel
private lemma r2_b7_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 170065814 258046918656 inner2Rg5 r2FreqC0).hi ≤ (-97150788060033734458990362551659510483188459567663) := by decide +kernel
private lemma r2_b7_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 170065814 258046918656 inner2Rg6 r2FreqC0).hi ≤ (121220373888872968719205507377046794741700185071399) := by decide +kernel
private lemma r2_b7_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 170065814 258046918656 inner2Rg0 r2FreqC1).hi ≤ (7213491595077476043511864366894311485926) := by decide +kernel
private lemma r2_b7_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 170065814 258046918656 inner2Rg1 r2FreqC1).hi ≤ (1115168109304746496945926619659209658994396) := by decide +kernel
private lemma r2_b7_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 170065814 258046918656 inner2Rg2 r2FreqC1).hi ≤ (8499994485832429345454404453541034964846994) := by decide +kernel
private lemma r2_b7_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 170065814 258046918656 inner2Rg3 r2FreqC1).hi ≤ (21212059075738253114737217763153092082691300) := by decide +kernel
private lemma r2_b7_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 170065814 258046918656 inner2Rg4 r2FreqC1).hi ≤ (15773469264245186099678321174854134877098542) := by decide +kernel
private lemma r2_b7_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 170065814 258046918656 inner2Rg5 r2FreqC1).hi ≤ (41189566495061972992545082828653522316529454) := by decide +kernel
private lemma r2_b7_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 170065814 258046918656 inner2Rg6 r2FreqC1).hi ≤ (72655172441679667151239705500305277763854156) := by decide +kernel
private lemma r2_blk_7 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 7 inner2RadBlkDef) 11008 16 170065814 258046918656 r2FreqG).hi ≤ 4328627208523593940416998669660179701320063647744 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_7 _ _ _ _ _ inner2RData_eq_7, r2FreqG_chunks]
  simp only [r2_fast_append]
  have hc0 := r2_rows_chunk_hi (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 r2FreqC0 (179163652352664267429117696800097085973722941613) (-8691583549047264966660454799073033508362371817822) (-58303285476916121122371665940623627463157914122165) (60440690089396151990490519392293341203285439457853) (-13367871065469051836247763514624045844587934597196) (-97150788060033734458990362551659510483188459567663) (121220373888872968719205507377046794741700185071399) r2_b7_g0_c0 r2_b7_g1_c0 r2_b7_g2_c0 r2_b7_g3_c0 r2_b7_g4_c0 r2_b7_g5_c0 r2_b7_g6_c0
  have hc1 := r2_rows_chunk_hi (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 r2FreqC1 (7213491595077476043511864366894311485926) (1115168109304746496945926619659209658994396) (8499994485832429345454404453541034964846994) (21212059075738253114737217763153092082691300) (15773469264245186099678321174854134877098542) (41189566495061972992545082828653522316529454) (72655172441679667151239705500305277763854156) r2_b7_g0_c1 r2_b7_g1_c1 r2_b7_g2_c1 r2_b7_g3_c1 r2_b7_g4_c1 r2_b7_g5_c1 r2_b7_g6_c1
  omega

private lemma r2_b8_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 170065814 258046918656 inner2Rg0 r2FreqC0).hi ≤ (161602938932485321724647285642661915506032614486) := by decide +kernel
private lemma r2_b8_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 170065814 258046918656 inner2Rg1 r2FreqC0).hi ≤ (-7184344065284870541955406319249069800229213959573) := by decide +kernel
private lemma r2_b8_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 170065814 258046918656 inner2Rg2 r2FreqC0).hi ≤ (-45777625711410006850094563282611999096661821060901) := by decide +kernel
private lemma r2_b8_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 170065814 258046918656 inner2Rg3 r2FreqC0).hi ≤ (47631424319455713164750687907972990507813247333238) := by decide +kernel
private lemma r2_b8_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 170065814 258046918656 inner2Rg4 r2FreqC0).hi ≤ (-9769657966231949154630651998317325482377148330063) := by decide +kernel
private lemma r2_b8_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 170065814 258046918656 inner2Rg5 r2FreqC0).hi ≤ (-80415611388255379382578437795440163686666661846745) := by decide +kernel
private lemma r2_b8_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 170065814 258046918656 inner2Rg6 r2FreqC0).hi ≤ (98805143966533893959097270821682594195730042502808) := by decide +kernel
private lemma r2_b8_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 170065814 258046918656 inner2Rg0 r2FreqC1).hi ≤ (6861886933638969107617464189854166407552) := by decide +kernel
private lemma r2_b8_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 170065814 258046918656 inner2Rg1 r2FreqC1).hi ≤ (959726878685275424922914278190929268451730) := by decide +kernel
private lemma r2_b8_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 170065814 258046918656 inner2Rg2 r2FreqC1).hi ≤ (6976421965731508036653704312333310960755462) := by decide +kernel
private lemma r2_b8_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 170065814 258046918656 inner2Rg3 r2FreqC1).hi ≤ (17443665189163731541999390134734138251903890) := by decide +kernel
private lemma r2_b8_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 170065814 258046918656 inner2Rg4 r2FreqC1).hi ≤ (12324894369619185394152820769386787829222716) := by decide +kernel
private lemma r2_b8_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 170065814 258046918656 inner2Rg5 r2FreqC1).hi ≤ (34120995480592292678562386735537008494806480) := by decide +kernel
private lemma r2_b8_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 170065814 258046918656 inner2Rg6 r2FreqC1).hi ≤ (61249838604345261953762339348363921362913004) := by decide +kernel
private lemma r2_blk_8 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 8 inner2RadBlkDef) 11008 16 170065814 258046918656 r2FreqG).hi ≤ 3452477653275616431652051737940886640781072269312 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_8 _ _ _ _ _ inner2RData_eq_8, r2FreqG_chunks]
  simp only [r2_fast_append]
  have hc0 := r2_rows_chunk_hi (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 r2FreqC0 (161602938932485321724647285642661915506032614486) (-7184344065284870541955406319249069800229213959573) (-45777625711410006850094563282611999096661821060901) (47631424319455713164750687907972990507813247333238) (-9769657966231949154630651998317325482377148330063) (-80415611388255379382578437795440163686666661846745) (98805143966533893959097270821682594195730042502808) r2_b8_g0_c0 r2_b8_g1_c0 r2_b8_g2_c0 r2_b8_g3_c0 r2_b8_g4_c0 r2_b8_g5_c0 r2_b8_g6_c0
  have hc1 := r2_rows_chunk_hi (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 r2FreqC1 (6861886933638969107617464189854166407552) (959726878685275424922914278190929268451730) (6976421965731508036653704312333310960755462) (17443665189163731541999390134734138251903890) (12324894369619185394152820769386787829222716) (34120995480592292678562386735537008494806480) (61249838604345261953762339348363921362913004) r2_b8_g0_c1 r2_b8_g1_c1 r2_b8_g2_c1 r2_b8_g3_c1 r2_b8_g4_c1 r2_b8_g5_c1 r2_b8_g6_c1
  omega

private lemma r2_b9_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 170065814 258046918656 inner2Rg0 r2FreqC0).hi ≤ (411101760763910352935063229123111009766855089098) := by decide +kernel
private lemma r2_b9_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 170065814 258046918656 inner2Rg1 r2FreqC0).hi ≤ (-16594469541568532929164299517379589359856070848888) := by decide +kernel
private lemma r2_b9_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 170065814 258046918656 inner2Rg2 r2FreqC0).hi ≤ (-98675776907604560707606701188914584686593221593791) := by decide +kernel
private lemma r2_b9_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 170065814 258046918656 inner2Rg3 r2FreqC0).hi ≤ (103194410406418292238687737303555839818085932549631) := by decide +kernel
private lemma r2_b9_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 170065814 258046918656 inner2Rg4 r2FreqC0).hi ≤ (-18894592665642357959551579489501707982351808444435) := by decide +kernel
private lemma r2_b9_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 170065814 258046918656 inner2Rg5 r2FreqC0).hi ≤ (-186254677030341579682470163236355158327725978157632) := by decide +kernel
private lemma r2_b9_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 170065814 258046918656 inner2Rg6 r2FreqC0).hi ≤ (224422638351304593450831014359035206681536204528914) := by decide +kernel
private lemma r2_b9_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 170065814 258046918656 inner2Rg0 r2FreqC1).hi ≤ (15608044759087772011329081719103357620250) := by decide +kernel
private lemma r2_b9_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 170065814 258046918656 inner2Rg1 r2FreqC1).hi ≤ (1947142465120021348523580414300936593958178) := by decide +kernel
private lemma r2_b9_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 170065814 258046918656 inner2Rg2 r2FreqC1).hi ≤ (13284527375948084812710817665000001838423532) := by decide +kernel
private lemma r2_b9_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 170065814 258046918656 inner2Rg3 r2FreqC1).hi ≤ (33297605959592233390326565667716186640172228) := by decide +kernel
private lemma r2_b9_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 170065814 258046918656 inner2Rg4 r2FreqC1).hi ≤ (21746855590810317940295012606102801798881724) := by decide +kernel
private lemma r2_b9_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 170065814 258046918656 inner2Rg5 r2FreqC1).hi ≤ (65859920871134233580183074426739696965043874) := by decide +kernel
private lemma r2_b9_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 170065814 258046918656 inner2Rg6 r2FreqC1).hi ≤ (121054855980514787411194183803733028834713712) := by decide +kernel
private lemma r2_blk_9 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 9 inner2RadBlkDef) 11008 16 170065814 258046918656 r2FreqG).hi ≤ 7612011647069945902650563803055847031219746242560 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_9 _ _ _ _ _ inner2RData_eq_9, r2FreqG_chunks]
  simp only [r2_fast_append]
  have hc0 := r2_rows_chunk_hi (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 r2FreqC0 (411101760763910352935063229123111009766855089098) (-16594469541568532929164299517379589359856070848888) (-98675776907604560707606701188914584686593221593791) (103194410406418292238687737303555839818085932549631) (-18894592665642357959551579489501707982351808444435) (-186254677030341579682470163236355158327725978157632) (224422638351304593450831014359035206681536204528914) r2_b9_g0_c0 r2_b9_g1_c0 r2_b9_g2_c0 r2_b9_g3_c0 r2_b9_g4_c0 r2_b9_g5_c0 r2_b9_g6_c0
  have hc1 := r2_rows_chunk_hi (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 r2FreqC1 (15608044759087772011329081719103357620250) (1947142465120021348523580414300936593958178) (13284527375948084812710817665000001838423532) (33297605959592233390326565667716186640172228) (21746855590810317940295012606102801798881724) (65859920871134233580183074426739696965043874) (121054855980514787411194183803733028834713712) r2_b9_g0_c1 r2_b9_g1_c1 r2_b9_g2_c1 r2_b9_g3_c1 r2_b9_g4_c1 r2_b9_g5_c1 r2_b9_g6_c1
  omega

private lemma r2_b10_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 170065814 258046918656 inner2Rg0 r2FreqC0).hi ≤ (9570330396355944826898344190196121863939859903) := by decide +kernel
private lemma r2_b10_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 170065814 258046918656 inner2Rg1 r2FreqC0).hi ≤ (-365591741864898346128602629331488187191020376255) := by decide +kernel
private lemma r2_b10_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 170065814 258046918656 inner2Rg2 r2FreqC0).hi ≤ (-2074995026900266012218913344311275351607008270232) := by decide +kernel
private lemma r2_b10_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 170065814 258046918656 inner2Rg3 r2FreqC0).hi ≤ (2177661832981782745803997114118232062307923078167) := by decide +kernel
private lemma r2_b10_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 170065814 258046918656 inner2Rg4 r2FreqC0).hi ≤ (-365659618836392899742395197094987728232256997504) := by decide +kernel
private lemma r2_b10_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 170065814 258046918656 inner2Rg5 r2FreqC0).hi ≤ (-4112240810203961552573906844653894623862700939454) := by decide +kernel
private lemma r2_b10_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 170065814 258046918656 inner2Rg6 r2FreqC0).hi ≤ (4893849719720556398606057522122998801855816319238) := by decide +kernel
private lemma r2_b10_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 170065814 258046918656 inner2Rg0 r2FreqC1).hi ≤ (434214038176310549746763041565202224694) := by decide +kernel
private lemma r2_b10_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 170065814 258046918656 inner2Rg1 r2FreqC1).hi ≤ (50722237435775972102754820455186198314700) := by decide +kernel
private lemma r2_b10_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 170065814 258046918656 inner2Rg2 r2FreqC1).hi ≤ (331729328771751524387600164927036577758172) := by decide +kernel
private lemma r2_b10_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 170065814 258046918656 inner2Rg3 r2FreqC1).hi ≤ (832782840584864195891510649710341178826146) := by decide +kernel
private lemma r2_b10_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 170065814 258046918656 inner2Rg4 r2FreqC1).hi ≤ (511699306393252598952132589216512642988294) := by decide +kernel
private lemma r2_b10_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 170065814 258046918656 inner2Rg5 r2FreqC1).hi ≤ (1660660074966773438874969277087460265586248) := by decide +kernel
private lemma r2_b10_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 170065814 258046918656 inner2Rg6 r2FreqC1).hi ≤ (3101509293581748818493776913472535767882328) := by decide +kernel
private lemma r2_blk_10 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 10 inner2RadBlkDef) 11008 16 170065814 258046918656 r2FreqG).hi ≤ 162667906764527021710405523380318030084687527936 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_10 _ _ _ _ _ inner2RData_eq_10, r2FreqG_chunks]
  simp only [r2_fast_append]
  have hc0 := r2_rows_chunk_hi (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 r2FreqC0 (9570330396355944826898344190196121863939859903) (-365591741864898346128602629331488187191020376255) (-2074995026900266012218913344311275351607008270232) (2177661832981782745803997114118232062307923078167) (-365659618836392899742395197094987728232256997504) (-4112240810203961552573906844653894623862700939454) (4893849719720556398606057522122998801855816319238) r2_b10_g0_c0 r2_b10_g1_c0 r2_b10_g2_c0 r2_b10_g3_c0 r2_b10_g4_c0 r2_b10_g5_c0 r2_b10_g6_c0
  have hc1 := r2_rows_chunk_hi (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 r2FreqC1 (434214038176310549746763041565202224694) (50722237435775972102754820455186198314700) (331729328771751524387600164927036577758172) (832782840584864195891510649710341178826146) (511699306393252598952132589216512642988294) (1660660074966773438874969277087460265586248) (3101509293581748818493776913472535767882328) r2_b10_g0_c1 r2_b10_g1_c1 r2_b10_g2_c1 r2_b10_g3_c1 r2_b10_g4_c1 r2_b10_g5_c1 r2_b10_g6_c1
  omega

private lemma r2_b11_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 170065814 258046918656 inner2Rg0 r2FreqC0).hi ≤ (395117080220568360885985464876639838374696095284) := by decide +kernel
private lemma r2_b11_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 170065814 258046918656 inner2Rg1 r2FreqC0).hi ≤ (-14518585030107866409197629303570410122053308540207) := by decide +kernel
private lemma r2_b11_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 170065814 258046918656 inner2Rg2 r2FreqC0).hi ≤ (-79387594198787393607687123981079899465674899181646) := by decide +kernel
private lemma r2_b11_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 170065814 258046918656 inner2Rg3 r2FreqC0).hi ≤ (83551684694064442043767734479236961398761022670870) := by decide +kernel
private lemma r2_b11_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 170065814 258046918656 inner2Rg4 r2FreqC0).hi ≤ (-13013076154192323225290695097288296105284098003511) := by decide +kernel
private lemma r2_b11_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 170065814 258046918656 inner2Rg5 r2FreqC0).hi ≤ (-163637292083365950775197650574744934603697015801412) := by decide +kernel
private lemma r2_b11_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 170065814 258046918656 inner2Rg6 r2FreqC0).hi ≤ (192915088970997937129309520361337882453321579294537) := by decide +kernel
private lemma r2_b11_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 170065814 258046918656 inner2Rg0 r2FreqC1).hi ≤ (16322421320583665285791576251831820125616) := by decide +kernel
private lemma r2_b11_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 170065814 258046918656 inner2Rg1 r2FreqC1).hi ≤ (1815815057173860552833815251821024388045642) := by decide +kernel
private lemma r2_b11_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 170065814 258046918656 inner2Rg2 r2FreqC1).hi ≤ (11475236802654205574151451610035924632664470) := by decide +kernel
private lemma r2_b11_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 170065814 258046918656 inner2Rg3 r2FreqC1).hi ≤ (28841956471672286921001260618622518370290016) := by decide +kernel
private lemma r2_b11_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 170065814 258046918656 inner2Rg4 r2FreqC1).hi ≤ (16768985926944579369287759442682188799421130) := by decide +kernel
private lemma r2_b11_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 170065814 258046918656 inner2Rg5 r2FreqC1).hi ≤ (57930468268649525440585854828500327689885734) := by decide +kernel
private lemma r2_b11_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 170065814 258046918656 inner2Rg6 r2FreqC1).hi ≤ (109610604033288943298468505537353108158493854) := by decide +kernel
private lemma r2_blk_11 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 11 inner2RadBlkDef) 11008 16 170065814 258046918656 r2FreqG).hi ≤ 6308158164276764831298689817211298053960289484800 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_11 _ _ _ _ _ inner2RData_eq_11, r2FreqG_chunks]
  simp only [r2_fast_append]
  have hc0 := r2_rows_chunk_hi (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 r2FreqC0 (395117080220568360885985464876639838374696095284) (-14518585030107866409197629303570410122053308540207) (-79387594198787393607687123981079899465674899181646) (83551684694064442043767734479236961398761022670870) (-13013076154192323225290695097288296105284098003511) (-163637292083365950775197650574744934603697015801412) (192915088970997937129309520361337882453321579294537) r2_b11_g0_c0 r2_b11_g1_c0 r2_b11_g2_c0 r2_b11_g3_c0 r2_b11_g4_c0 r2_b11_g5_c0 r2_b11_g6_c0
  have hc1 := r2_rows_chunk_hi (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 r2FreqC1 (16322421320583665285791576251831820125616) (1815815057173860552833815251821024388045642) (11475236802654205574151451610035924632664470) (28841956471672286921001260618622518370290016) (16768985926944579369287759442682188799421130) (57930468268649525440585854828500327689885734) (109610604033288943298468505537353108158493854) r2_b11_g0_c1 r2_b11_g1_c1 r2_b11_g2_c1 r2_b11_g3_c1 r2_b11_g4_c1 r2_b11_g5_c1 r2_b11_g6_c1
  omega

private lemma r2_b12_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 170065814 258046918656 inner2Rg0 r2FreqC0).hi ≤ (76682886664994437059205164854003845798834446018) := by decide +kernel
private lemma r2_b12_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 170065814 258046918656 inner2Rg1 r2FreqC0).hi ≤ (-2708406913362833977236985249276450104754946273089) := by decide +kernel
private lemma r2_b12_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 170065814 258046918656 inner2Rg2 r2FreqC0).hi ≤ (-14201326615277285002897499432124884662762318164973) := by decide +kernel
private lemma r2_b12_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 170065814 258046918656 inner2Rg3 r2FreqC0).hi ≤ (14994733163597778526208161509297623852010397279305) := by decide +kernel
private lemma r2_b12_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 170065814 258046918656 inner2Rg4 r2FreqC0).hi ≤ (-2127402598297899728777507775466281578023617555764) := by decide +kernel
private lemma r2_b12_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 170065814 258046918656 inner2Rg5 r2FreqC0).hi ≤ (-30598419615669723696584166135608920872717133853412) := by decide +kernel
private lemma r2_b12_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 170065814 258046918656 inner2Rg6 r2FreqC0).hi ≤ (35709963437222912811377399617502558906197205885326) := by decide +kernel
private lemma r2_b12_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 170065814 258046918656 inner2Rg0 r2FreqC1).hi ≤ (3463109443870619907358609289419936483298) := by decide +kernel
private lemma r2_b12_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 170065814 258046918656 inner2Rg1 r2FreqC1).hi ≤ (366893066797288783821736298778944391957136) := by decide +kernel
private lemma r2_b12_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 170065814 258046918656 inner2Rg2 r2FreqC1).hi ≤ (2232991445835308436689413688190972252019564) := by decide +kernel
private lemma r2_b12_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 170065814 258046918656 inner2Rg3 r2FreqC1).hi ≤ (5619523718625138057868160326656876972624252) := by decide +kernel
private lemma r2_b12_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 170065814 258046918656 inner2Rg4 r2FreqC1).hi ≤ (3053811296061278173728977320639416520385570) := by decide +kernel
private lemma r2_b12_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 170065814 258046918656 inner2Rg5 r2FreqC1).hi ≤ (11381934535603134935982772760889644261009600) := by decide +kernel
private lemma r2_b12_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 170065814 258046918656 inner2Rg6 r2FreqC1).hi ≤ (21846717409513512150880972484838101883258932) := by decide +kernel
private lemma r2_blk_12 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 12 inner2RadBlkDef) 11008 16 170065814 258046918656 r2FreqG).hi ≤ 1146338636751331785517205297036641358010828980224 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_12 _ _ _ _ _ inner2RData_eq_12, r2FreqG_chunks]
  simp only [r2_fast_append]
  have hc0 := r2_rows_chunk_hi (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 r2FreqC0 (76682886664994437059205164854003845798834446018) (-2708406913362833977236985249276450104754946273089) (-14201326615277285002897499432124884662762318164973) (14994733163597778526208161509297623852010397279305) (-2127402598297899728777507775466281578023617555764) (-30598419615669723696584166135608920872717133853412) (35709963437222912811377399617502558906197205885326) r2_b12_g0_c0 r2_b12_g1_c0 r2_b12_g2_c0 r2_b12_g3_c0 r2_b12_g4_c0 r2_b12_g5_c0 r2_b12_g6_c0
  have hc1 := r2_rows_chunk_hi (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 r2FreqC1 (3463109443870619907358609289419936483298) (366893066797288783821736298778944391957136) (2232991445835308436689413688190972252019564) (5619523718625138057868160326656876972624252) (3053811296061278173728977320639416520385570) (11381934535603134935982772760889644261009600) (21846717409513512150880972484838101883258932) r2_b12_g0_c1 r2_b12_g1_c1 r2_b12_g2_c1 r2_b12_g3_c1 r2_b12_g4_c1 r2_b12_g5_c1 r2_b12_g6_c1
  omega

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
