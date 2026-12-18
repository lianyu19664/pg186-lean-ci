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

private def r5FreqC0 : List (ℕ × List (List CBox2)) := r5FreqGA ++ r5FreqGB
private def r5FreqC1 : List (ℕ × List (List CBox2)) := r5FreqGC

private lemma r5FreqG_chunks : r5FreqG = r5FreqC0 ++ r5FreqC1 := by
  simp [r5FreqG, r5FreqC0 r5FreqC1, List.append_assoc]

private def inner2Rg0 : List (Fin 11) := [⟨0, by decide⟩]
private def inner2Rg1 : List (Fin 11) := [⟨1, by decide⟩]
private def inner2Rg2 : List (Fin 11) := [⟨2, by decide⟩]
private def inner2Rg3 : List (Fin 11) := [⟨3, by decide⟩]
private def inner2Rg4 : List (Fin 11) := [⟨4, by decide⟩]
private def inner2Rg5 : List (Fin 11) := [⟨5, by decide⟩, ⟨6, by decide⟩]
private def inner2Rg6 : List (Fin 11) := [⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩]
private lemma inner2Rg_eq : inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3 ++ inner2Rg4 ++ inner2Rg5 ++ inner2Rg6 = List.finRange 11 := by decide +kernel

private lemma r5_rows_chunk_hi (blk : Inner2RadBlk) (rData : List (List IBox × ℤ × ℤ))
    (fg : List (ℕ × List (List CBox2))) (h0 h1 h2 h3 h4 h5 h6 : ℤ)
    (b0 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 109719880 258046918656 inner2Rg0 fg).hi ≤ h0)
    (b1 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 109719880 258046918656 inner2Rg1 fg).hi ≤ h1)
    (b2 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 109719880 258046918656 inner2Rg2 fg).hi ≤ h2)
    (b3 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 109719880 258046918656 inner2Rg3 fg).hi ≤ h3)
    (b4 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 109719880 258046918656 inner2Rg4 fg).hi ≤ h4)
    (b5 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 109719880 258046918656 inner2Rg5 fg).hi ≤ h5)
    (b6 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 109719880 258046918656 inner2Rg6 fg).hi ≤ h6)
    : (evalInner2RadBlockQuad2FastWithRData blk rData 11008 16 109719880 258046918656 fg).hi ≤ h0 + h1 + h2 + h3 + h4 + h5 + h6 := by
  rw [← evalInner2RadBlockQuad2Rows_all, ← inner2Rg_eq]
  have a6 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 109719880 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3 ++ inner2Rg4 ++ inner2Rg5) inner2Rg6 fg
  have a5 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 109719880 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3 ++ inner2Rg4) inner2Rg5 fg
  have a4 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 109719880 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3) inner2Rg4 fg
  have a3 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 109719880 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2) inner2Rg3 fg
  have a2 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 109719880 258046918656 (inner2Rg0 ++ inner2Rg1) inner2Rg2 fg
  have a1 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 109719880 258046918656 inner2Rg0 inner2Rg1 fg
  omega

private lemma r5_fast_append (blk : Inner2RadBlk) (rData : List (List IBox × ℤ × ℤ))
    (xs ys : List (ℕ × List (List CBox2))) :
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 16 109719880 258046918656 (xs ++ ys)).hi =
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 16 109719880 258046918656 xs).hi +
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 16 109719880 258046918656 ys).hi := by
  rw [← evalInner2RadBlockQuad2Rows_all, ← evalInner2RadBlockQuad2Rows_all, ← evalInner2RadBlockQuad2Rows_all,
      evalInner2RadBlockQuad2Rows_freq_append]
  rfl

private lemma r5_b0_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 109719880 258046918656 inner2Rg0 r5FreqC0).hi ≤ (-24336380906600650989114759238790265351) := by decide +kernel
private lemma r5_b0_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 109719880 258046918656 inner2Rg1 r5FreqC0).hi ≤ (-12353077817073991403849826045199488278602) := by decide +kernel
private lemma r5_b0_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 109719880 258046918656 inner2Rg2 r5FreqC0).hi ≤ (-189694577071623689717194598248801537051765) := by decide +kernel
private lemma r5_b0_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 109719880 258046918656 inner2Rg3 r5FreqC0).hi ≤ (193217601585869843636829812371289983893276) := by decide +kernel
private lemma r5_b0_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 109719880 258046918656 inner2Rg4 r5FreqC0).hi ≤ (-72022950099523155195602843744336622780354) := by decide +kernel
private lemma r5_b0_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 109719880 258046918656 inner2Rg5 r5FreqC0).hi ≤ (-454959941797746523362312983337001562530266) := by decide +kernel
private lemma r5_b0_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 109719880 258046918656 inner2Rg6 r5FreqC0).hi ≤ (546512493920840539613306244339955593553685) := by decide +kernel
private lemma r5_b0_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 109719880 258046918656 inner2Rg0 r5FreqC1).hi ≤ (546144952555443371522516644036) := by decide +kernel
private lemma r5_b0_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 109719880 258046918656 inner2Rg1 r5FreqC1).hi ≤ (661593592642498015513155087546868) := by decide +kernel
private lemma r5_b0_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 109719880 258046918656 inner2Rg2 r5FreqC1).hi ≤ (7545534303338744542144006134090470) := by decide +kernel
private lemma r5_b0_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 109719880 258046918656 inner2Rg3 r5FreqC1).hi ≤ (18487724015238233388839962222083172) := by decide +kernel
private lemma r5_b0_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 109719880 258046918656 inner2Rg4 r5FreqC1).hi ≤ (18025618404766078486117634307541526) := by decide +kernel
private lemma r5_b0_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 109719880 258046918656 inner2Rg5 r5FreqC1).hi ≤ (34642961567679079094932090843293688) := by decide +kernel
private lemma r5_b0_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 109719880 258046918656 inner2Rg6 r5FreqC1).hi ≤ (53169010214067030021723269766763436) := by decide +kernel
private lemma r5_blk_0 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 0 inner2RadBlkDef) 11008 16 109719880 258046918656 r5FreqG).hi ≤ 10702936420708355476976702774224325967872 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_0 _ _ _ _ _ inner2RData_eq_0, r5FreqG_chunks]
  simp only [r5_fast_append]
  have hc0 := r5_rows_chunk_hi (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 r5FreqC0 (-24336380906600650989114759238790265351) (-12353077817073991403849826045199488278602) (-189694577071623689717194598248801537051765) (193217601585869843636829812371289983893276) (-72022950099523155195602843744336622780354) (-454959941797746523362312983337001562530266) (546512493920840539613306244339955593553685) r5_b0_g0_c0 r5_b0_g1_c0 r5_b0_g2_c0 r5_b0_g3_c0 r5_b0_g4_c0 r5_b0_g5_c0 r5_b0_g6_c0
  have hc1 := r5_rows_chunk_hi (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 r5FreqC1 (546144952555443371522516644036) (661593592642498015513155087546868) (7545534303338744542144006134090470) (18487724015238233388839962222083172) (18025618404766078486117634307541526) (34642961567679079094932090843293688) (53169010214067030021723269766763436) r5_b0_g0_c1 r5_b0_g1_c1 r5_b0_g2_c1 r5_b0_g3_c1 r5_b0_g4_c1 r5_b0_g5_c1 r5_b0_g6_c1
  omega

private lemma r5_b1_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 109719880 258046918656 inner2Rg0 r5FreqC0).hi ≤ (-1311456713134982819358085238518686973) := by decide +kernel
private lemma r5_b1_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 109719880 258046918656 inner2Rg1 r5FreqC0).hi ≤ (-5569155521730713643166612531072078507172) := by decide +kernel
private lemma r5_b1_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 109719880 258046918656 inner2Rg2 r5FreqC0).hi ≤ (-82349911971642782224395305039830158234533) := by decide +kernel
private lemma r5_b1_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 109719880 258046918656 inner2Rg3 r5FreqC0).hi ≤ (84131270661511177124502712863273644276226) := by decide +kernel
private lemma r5_b1_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 109719880 258046918656 inner2Rg4 r5FreqC0).hi ≤ (-30176229597895501086635657541575304176898) := by decide +kernel
private lemma r5_b1_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 109719880 258046918656 inner2Rg5 r5FreqC0).hi ≤ (-202123930779729682724272013358705332043491) := by decide +kernel
private lemma r5_b1_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 109719880 258046918656 inner2Rg6 r5FreqC0).hi ≤ (240759403880104252349997759754722154647782) := by decide +kernel
private lemma r5_b1_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 109719880 258046918656 inner2Rg0 r5FreqC1).hi ≤ (30056852840475926295789891126) := by decide +kernel
private lemma r5_b1_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 109719880 258046918656 inner2Rg1 r5FreqC1).hi ≤ (301774606817159126183519376019026) := by decide +kernel
private lemma r5_b1_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 109719880 258046918656 inner2Rg2 r5FreqC1).hi ≤ (3328019763928318859544771171060652) := by decide +kernel
private lemma r5_b1_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 109719880 258046918656 inner2Rg3 r5FreqC1).hi ≤ (8167179178151176858546482322697410) := by decide +kernel
private lemma r5_b1_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 109719880 258046918656 inner2Rg4 r5FreqC1).hi ≤ (7844021570247652033833533259627538) := by decide +kernel
private lemma r5_b1_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 109719880 258046918656 inner2Rg5 r5FreqC1).hi ≤ (15326747909087011384347712907930552) := by decide +kernel
private lemma r5_b1_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 109719880 258046918656 inner2Rg6 r5FreqC1).hi ≤ (23778663272919382398891107157478554) := by decide +kernel
private lemma r5_blk_1 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 1 inner2RadBlkDef) 11008 16 109719880 258046918656 r5FreqG).hi ≤ 4681900094479908067247528480640080019456 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_1 _ _ _ _ _ inner2RData_eq_1, r5FreqG_chunks]
  simp only [r5_fast_append]
  have hc0 := r5_rows_chunk_hi (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 r5FreqC0 (-1311456713134982819358085238518686973) (-5569155521730713643166612531072078507172) (-82349911971642782224395305039830158234533) (84131270661511177124502712863273644276226) (-30176229597895501086635657541575304176898) (-202123930779729682724272013358705332043491) (240759403880104252349997759754722154647782) r5_b1_g0_c0 r5_b1_g1_c0 r5_b1_g2_c0 r5_b1_g3_c0 r5_b1_g4_c0 r5_b1_g5_c0 r5_b1_g6_c0
  have hc1 := r5_rows_chunk_hi (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 r5FreqC1 (30056852840475926295789891126) (301774606817159126183519376019026) (3328019763928318859544771171060652) (8167179178151176858546482322697410) (7844021570247652033833533259627538) (15326747909087011384347712907930552) (23778663272919382398891107157478554) r5_b1_g0_c1 r5_b1_g1_c1 r5_b1_g2_c1 r5_b1_g3_c1 r5_b1_g4_c1 r5_b1_g5_c1 r5_b1_g6_c1
  omega

private lemma r5_b2_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 109719880 258046918656 inner2Rg0 r5FreqC0).hi ≤ (71058288095588601389961752020842208529) := by decide +kernel
private lemma r5_b2_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 109719880 258046918656 inner2Rg1 r5FreqC0).hi ≤ (-28708897973462972395464627458058524406867) := by decide +kernel
private lemma r5_b2_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 109719880 258046918656 inner2Rg2 r5FreqC0).hi ≤ (-398645400298482695712187799192276128708792) := by decide +kernel
private lemma r5_b2_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 109719880 258046918656 inner2Rg3 r5FreqC0).hi ≤ (409400280978455484540369296000038267141411) := by decide +kernel
private lemma r5_b2_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 109719880 258046918656 inner2Rg4 r5FreqC0).hi ≤ (-137105766042172276480057232065966671153279) := by decide +kernel
private lemma r5_b2_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 109719880 258046918656 inner2Rg5 r5FreqC0).hi ≤ (-1018402446283600378679061475503660125309385) := by decide +kernel
private lemma r5_b2_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 109719880 258046918656 inner2Rg6 r5FreqC0).hi ≤ (1196306109594917439894525472347572611889181) := by decide +kernel
private lemma r5_b2_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 109719880 258046918656 inner2Rg0 r5FreqC1).hi ≤ (1383247098536760473627613649820) := by decide +kernel
private lemma r5_b2_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 109719880 258046918656 inner2Rg1 r5FreqC1).hi ≤ (1290516695459836249654012200250072) := by decide +kernel
private lemma r5_b2_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 109719880 258046918656 inner2Rg2 r5FreqC1).hi ≤ (13458607577276507419152143342255056) := by decide +kernel
private lemma r5_b2_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 109719880 258046918656 inner2Rg3 r5FreqC1).hi ≤ (33115254416993410371463046203938012) := by decide +kernel
private lemma r5_b2_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 109719880 258046918656 inner2Rg4 r5FreqC1).hi ≤ (30945660561882897444146599003153638) := by decide +kernel
private lemma r5_b2_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 109719880 258046918656 inner2Rg5 r5FreqC1).hi ≤ (62332936344525361116873095738234650) := by decide +kernel
private lemma r5_b2_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 109719880 258046918656 inner2Rg6 r5FreqC1).hi ≤ (98494964495499743959164161293831334) := by decide +kernel
private lemma r5_blk_2 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 2 inner2RadBlkDef) 11008 16 109719880 258046918656 r5FreqG).hi ≤ 22969809558288819791318410236526944321536 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_2 _ _ _ _ _ inner2RData_eq_2, r5FreqG_chunks]
  simp only [r5_fast_append]
  have hc0 := r5_rows_chunk_hi (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 r5FreqC0 (71058288095588601389961752020842208529) (-28708897973462972395464627458058524406867) (-398645400298482695712187799192276128708792) (409400280978455484540369296000038267141411) (-137105766042172276480057232065966671153279) (-1018402446283600378679061475503660125309385) (1196306109594917439894525472347572611889181) r5_b2_g0_c0 r5_b2_g1_c0 r5_b2_g2_c0 r5_b2_g3_c0 r5_b2_g4_c0 r5_b2_g5_c0 r5_b2_g6_c0
  have hc1 := r5_rows_chunk_hi (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 r5FreqC1 (1383247098536760473627613649820) (1290516695459836249654012200250072) (13458607577276507419152143342255056) (33115254416993410371463046203938012) (30945660561882897444146599003153638) (62332936344525361116873095738234650) (98494964495499743959164161293831334) r5_b2_g0_c1 r5_b2_g1_c1 r5_b2_g2_c1 r5_b2_g3_c1 r5_b2_g4_c1 r5_b2_g5_c1 r5_b2_g6_c1
  omega

private lemma r5_b3_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 109719880 258046918656 inner2Rg0 r5FreqC0).hi ≤ (42361878708600871022407799567340444413) := by decide +kernel
private lemma r5_b3_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 109719880 258046918656 inner2Rg1 r5FreqC0).hi ≤ (-8526356402378299940709384149114832655607) := by decide +kernel
private lemma r5_b3_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 109719880 258046918656 inner2Rg2 r5FreqC0).hi ≤ (-111247570604345575831477463412377886067183) := by decide +kernel
private lemma r5_b3_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 109719880 258046918656 inner2Rg3 r5FreqC0).hi ≤ (114874544086552079080263288065947776047854) := by decide +kernel
private lemma r5_b3_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 109719880 258046918656 inner2Rg4 r5FreqC0).hi ≤ (-35691686346676338073885840341258005432015) := by decide +kernel
private lemma r5_b3_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 109719880 258046918656 inner2Rg5 r5FreqC0).hi ≤ (-296149149025174084643046856636773846490526) := by decide +kernel
private lemma r5_b3_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 109719880 258046918656 inner2Rg6 r5FreqC0).hi ≤ (343184012620540083573272627940429439067803) := by decide +kernel
private lemma r5_b3_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 109719880 258046918656 inner2Rg0 r5FreqC1).hi ≤ (868165153546100083332587512036) := by decide +kernel
private lemma r5_b3_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 109719880 258046918656 inner2Rg1 r5FreqC1).hi ≤ (411065632515779984565224223091072) := by decide +kernel
private lemma r5_b3_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 109719880 258046918656 inner2Rg2 r5FreqC1).hi ≤ (4060679112380976603850726509876198) := by decide +kernel
private lemma r5_b3_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 109719880 258046918656 inner2Rg3 r5FreqC1).hi ≤ (10017043539498897177390718444079954) := by decide +kernel
private lemma r5_b3_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 109719880 258046918656 inner2Rg4 r5FreqC1).hi ≤ (9089131322374818158582874514511708) := by decide +kernel
private lemma r5_b3_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 109719880 258046918656 inner2Rg5 r5FreqC1).hi ≤ (18920837425248151996030761263081256) := by decide +kernel
private lemma r5_b3_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 109719880 258046918656 inner2Rg6 r5FreqC1).hi ≤ (30446793092301900148088325054489198) := by decide +kernel
private lemma r5_blk_3 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 3 inner2RadBlkDef) 11008 16 109719880 258046918656 r5FreqG).hi ≤ 6500937417671729345876476674395732967424 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_3 _ _ _ _ _ inner2RData_eq_3, r5FreqG_chunks]
  simp only [r5_fast_append]
  have hc0 := r5_rows_chunk_hi (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 r5FreqC0 (42361878708600871022407799567340444413) (-8526356402378299940709384149114832655607) (-111247570604345575831477463412377886067183) (114874544086552079080263288065947776047854) (-35691686346676338073885840341258005432015) (-296149149025174084643046856636773846490526) (343184012620540083573272627940429439067803) r5_b3_g0_c0 r5_b3_g1_c0 r5_b3_g2_c0 r5_b3_g3_c0 r5_b3_g4_c0 r5_b3_g5_c0 r5_b3_g6_c0
  have hc1 := r5_rows_chunk_hi (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 r5FreqC1 (868165153546100083332587512036) (411065632515779984565224223091072) (4060679112380976603850726509876198) (10017043539498897177390718444079954) (9089131322374818158582874514511708) (18920837425248151996030761263081256) (30446793092301900148088325054489198) r5_b3_g0_c1 r5_b3_g1_c1 r5_b3_g2_c1 r5_b3_g3_c1 r5_b3_g4_c1 r5_b3_g5_c1 r5_b3_g6_c1
  omega

private lemma r5_b4_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 109719880 258046918656 inner2Rg0 r5FreqC0).hi ≤ (78689370967215206931921157664186040760) := by decide +kernel
private lemma r5_b4_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 109719880 258046918656 inner2Rg1 r5FreqC0).hi ≤ (-12768387974801004797519209421225396409822) := by decide +kernel
private lemma r5_b4_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 109719880 258046918656 inner2Rg2 r5FreqC0).hi ≤ (-161399072968796662977144427994590995703299) := by decide +kernel
private lemma r5_b4_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 109719880 258046918656 inner2Rg3 r5FreqC0).hi ≤ (167143324593585418603889640405503874696213) := by decide +kernel
private lemma r5_b4_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 109719880 258046918656 inner2Rg4 r5FreqC0).hi ≤ (-49857328147929624894599690337348732030047) := by decide +kernel
private lemma r5_b4_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 109719880 258046918656 inner2Rg5 r5FreqC0).hi ≤ (-439059336377831600572011182052079388971145) := by decide +kernel
private lemma r5_b4_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 109719880 258046918656 inner2Rg6 r5FreqC0).hi ≤ (505343832835159439253417213256383837639191) := by decide +kernel
private lemma r5_b4_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 109719880 258046918656 inner2Rg0 r5FreqC1).hi ≤ (1575157554053725729754197115108) := by decide +kernel
private lemma r5_b4_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 109719880 258046918656 inner2Rg1 r5FreqC1).hi ≤ (599134051304590161637330210573660) := by decide +kernel
private lemma r5_b4_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 109719880 258046918656 inner2Rg2 r5FreqC1).hi ≤ (5757502594155427108890912845636664) := by decide +kernel
private lemma r5_b4_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 109719880 258046918656 inner2Rg3 r5FreqC1).hi ≤ (14221102980018993211382334718298074) := by decide +kernel
private lemma r5_b4_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 109719880 258046918656 inner2Rg4 r5FreqC1).hi ≤ (12695138257896042405587405868923860) := by decide +kernel
private lemma r5_b4_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 109719880 258046918656 inner2Rg5 r5FreqC1).hi ≤ (26917077330838070296685867865597944) := by decide +kernel
private lemma r5_b4_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 109719880 258046918656 inner2Rg6 r5FreqC1).hi ≤ (43723143614969495922583942098811608) := by decide +kernel
private lemma r5_blk_4 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 4 inner2RadBlkDef) 11008 16 109719880 258046918656 r5FreqG).hi ≤ 9502793990640677558063934697112323751936 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_4 _ _ _ _ _ inner2RData_eq_4, r5FreqG_chunks]
  simp only [r5_fast_append]
  have hc0 := r5_rows_chunk_hi (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 r5FreqC0 (78689370967215206931921157664186040760) (-12768387974801004797519209421225396409822) (-161399072968796662977144427994590995703299) (167143324593585418603889640405503874696213) (-49857328147929624894599690337348732030047) (-439059336377831600572011182052079388971145) (505343832835159439253417213256383837639191) r5_b4_g0_c0 r5_b4_g1_c0 r5_b4_g2_c0 r5_b4_g3_c0 r5_b4_g4_c0 r5_b4_g5_c0 r5_b4_g6_c0
  have hc1 := r5_rows_chunk_hi (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 r5FreqC1 (1575157554053725729754197115108) (599134051304590161637330210573660) (5757502594155427108890912845636664) (14221102980018993211382334718298074) (12695138257896042405587405868923860) (26917077330838070296685867865597944) (43723143614969495922583942098811608) r5_b4_g0_c1 r5_b4_g1_c1 r5_b4_g2_c1 r5_b4_g3_c1 r5_b4_g4_c1 r5_b4_g5_c1 r5_b4_g6_c1
  omega

private lemma r5_b5_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 109719880 258046918656 inner2Rg0 r5FreqC0).hi ≤ (325058928377431613978855896914357138164) := by decide +kernel
private lemma r5_b5_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 109719880 258046918656 inner2Rg1 r5FreqC0).hi ≤ (-37995053738321855317358628828946773340165) := by decide +kernel
private lemma r5_b5_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 109719880 258046918656 inner2Rg2 r5FreqC0).hi ≤ (-448876415444472223472351101462638591521523) := by decide +kernel
private lemma r5_b5_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 109719880 258046918656 inner2Rg3 r5FreqC0).hi ≤ (467841957750061674511377564842129914208421) := by decide +kernel
private lemma r5_b5_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 109719880 258046918656 inner2Rg4 r5FreqC0).hi ≤ (-127095830298806685618816619090870781038270) := by decide +kernel
private lemma r5_b5_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 109719880 258046918656 inner2Rg5 r5FreqC0).hi ≤ (-1280674305144558297729021827159755452085091) := by decide +kernel
private lemma r5_b5_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 109719880 258046918656 inner2Rg6 r5FreqC0).hi ≤ (1453296106889406908795208787546609544198514) := by decide +kernel
private lemma r5_b5_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 109719880 258046918656 inner2Rg0 r5FreqC1).hi ≤ (5585436219624060165576237682502) := by decide +kernel
private lemma r5_b5_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 109719880 258046918656 inner2Rg1 r5FreqC1).hi ≤ (1512284646360490562885955468446142) := by decide +kernel
private lemma r5_b5_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 109719880 258046918656 inner2Rg2 r5FreqC1).hi ≤ (13698013817226666780882120376251438) := by decide +kernel
private lemma r5_b5_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 109719880 258046918656 inner2Rg3 r5FreqC1).hi ≤ (33926202288745742842462008598737236) := by decide +kernel
private lemma r5_b5_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 109719880 258046918656 inner2Rg4 r5FreqC1).hi ≤ (29148260749771833468254199534140852) := by decide +kernel
private lemma r5_b5_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 109719880 258046918656 inner2Rg5 r5FreqC1).hi ≤ (64542212493132277106828202924464782) := by decide +kernel
private lemma r5_b5_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 109719880 258046918656 inner2Rg6 r5FreqC1).hi ≤ (107008807827182520120520747859260462) := by decide +kernel
private lemma r5_blk_5 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 5 inner2RadBlkDef) 11008 16 109719880 258046918656 r5FreqG).hi ≤ 26878035445992003681285189344038230163456 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_5 _ _ _ _ _ inner2RData_eq_5, r5FreqG_chunks]
  simp only [r5_fast_append]
  have hc0 := r5_rows_chunk_hi (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 r5FreqC0 (325058928377431613978855896914357138164) (-37995053738321855317358628828946773340165) (-448876415444472223472351101462638591521523) (467841957750061674511377564842129914208421) (-127095830298806685618816619090870781038270) (-1280674305144558297729021827159755452085091) (1453296106889406908795208787546609544198514) r5_b5_g0_c0 r5_b5_g1_c0 r5_b5_g2_c0 r5_b5_g3_c0 r5_b5_g4_c0 r5_b5_g5_c0 r5_b5_g6_c0
  have hc1 := r5_rows_chunk_hi (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 r5FreqC1 (5585436219624060165576237682502) (1512284646360490562885955468446142) (13698013817226666780882120376251438) (33926202288745742842462008598737236) (29148260749771833468254199534140852) (64542212493132277106828202924464782) (107008807827182520120520747859260462) r5_b5_g0_c1 r5_b5_g1_c1 r5_b5_g2_c1 r5_b5_g3_c1 r5_b5_g4_c1 r5_b5_g5_c1 r5_b5_g6_c1
  omega

private lemma r5_b6_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 109719880 258046918656 inner2Rg0 r5FreqC0).hi ≤ (695642056339400020236541583249809781043) := by decide +kernel
private lemma r5_b6_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 109719880 258046918656 inner2Rg1 r5FreqC0).hi ≤ (-57943144869980616672991270920715769906140) := by decide +kernel
private lemma r5_b6_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 109719880 258046918656 inner2Rg2 r5FreqC0).hi ≤ (-613847814904851547608593342936271302037715) := by decide +kernel
private lemma r5_b6_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 109719880 258046918656 inner2Rg3 r5FreqC0).hi ≤ (646890482854820586692584121017134279195989) := by decide +kernel
private lemma r5_b6_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 109719880 258046918656 inner2Rg4 r5FreqC0).hi ≤ (-147788541345046883364324211094093068737513) := by decide +kernel
private lemma r5_b6_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 109719880 258046918656 inner2Rg5 r5FreqC0).hi ≤ (-1898151112183029486008929352824552536675025) := by decide +kernel
private lemma r5_b6_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 109719880 258046918656 inner2Rg6 r5FreqC0).hi ≤ (2107930365721772996329821521751546670450813) := by decide +kernel
private lemma r5_b6_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 109719880 258046918656 inner2Rg0 r5FreqC1).hi ≤ (10218047298369130833388324865020) := by decide +kernel
private lemma r5_b6_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 109719880 258046918656 inner2Rg1 r5FreqC1).hi ≤ (1935483546520339680091625754985722) := by decide +kernel
private lemma r5_b6_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 109719880 258046918656 inner2Rg2 r5FreqC1).hi ≤ (15950621644939088888144332041254474) := by decide +kernel
private lemma r5_b6_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 109719880 258046918656 inner2Rg3 r5FreqC1).hi ≤ (39671461315173863967274885483539826) := by decide +kernel
private lemma r5_b6_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 109719880 258046918656 inner2Rg4 r5FreqC1).hi ≤ (31745816125551881938103328101026066) := by decide +kernel
private lemma r5_b6_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 109719880 258046918656 inner2Rg5 r5FreqC1).hi ≤ (76245861201697791852335749357862488) := by decide +kernel
private lemma r5_b6_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 109719880 258046918656 inner2Rg6 r5FreqC1).hi ≤ (130702771164008943035960729402477000) := by decide +kernel
private lemma r5_blk_6 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 6 inner2RadBlkDef) 11008 16 109719880 258046918656 r5FreqG).hi ≤ 37859062009615857587350779126043119714304 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_6 _ _ _ _ _ inner2RData_eq_6, r5FreqG_chunks]
  simp only [r5_fast_append]
  have hc0 := r5_rows_chunk_hi (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 r5FreqC0 (695642056339400020236541583249809781043) (-57943144869980616672991270920715769906140) (-613847814904851547608593342936271302037715) (646890482854820586692584121017134279195989) (-147788541345046883364324211094093068737513) (-1898151112183029486008929352824552536675025) (2107930365721772996329821521751546670450813) r5_b6_g0_c0 r5_b6_g1_c0 r5_b6_g2_c0 r5_b6_g3_c0 r5_b6_g4_c0 r5_b6_g5_c0 r5_b6_g6_c0
  have hc1 := r5_rows_chunk_hi (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 r5FreqC1 (10218047298369130833388324865020) (1935483546520339680091625754985722) (15950621644939088888144332041254474) (39671461315173863967274885483539826) (31745816125551881938103328101026066) (76245861201697791852335749357862488) (130702771164008943035960729402477000) r5_b6_g0_c1 r5_b6_g1_c1 r5_b6_g2_c1 r5_b6_g3_c1 r5_b6_g4_c1 r5_b6_g5_c1 r5_b6_g6_c1
  omega

private lemma r5_b7_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 109719880 258046918656 inner2Rg0 r5FreqC0).hi ≤ (510087150292668332927029079653870724101) := by decide +kernel
private lemma r5_b7_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 109719880 258046918656 inner2Rg1 r5FreqC0).hi ≤ (-35109344983145858593699892070385230052545) := by decide +kernel
private lemma r5_b7_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 109719880 258046918656 inner2Rg2 r5FreqC0).hi ≤ (-339741800602132058360072680235773931408593) := by decide +kernel
private lemma r5_b7_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 109719880 258046918656 inner2Rg3 r5FreqC0).hi ≤ (361570778808132563195643889132138629480685) := by decide +kernel
private lemma r5_b7_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 109719880 258046918656 inner2Rg4 r5FreqC0).hi ≤ (-69670892733748710110722969263242004295742) := by decide +kernel
private lemma r5_b7_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 109719880 258046918656 inner2Rg5 r5FreqC0).hi ≤ (-1126720946535357276098717551634962728815886) := by decide +kernel
private lemma r5_b7_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 109719880 258046918656 inner2Rg6 r5FreqC0).hi ≤ (1230648044436202730466915988549224645029491) := by decide +kernel
private lemma r5_b7_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 109719880 258046918656 inner2Rg0 r5FreqC1).hi ≤ (8083366951415236840684061825894) := by decide +kernel
private lemma r5_b7_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 109719880 258046918656 inner2Rg1 r5FreqC1).hi ≤ (1249577692484486131500127096789694) := by decide +kernel
private lemma r5_b7_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 109719880 258046918656 inner2Rg2 r5FreqC1).hi ≤ (9523373478753929085587255289461108) := by decide +kernel
private lemma r5_b7_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 109719880 258046918656 inner2Rg3 r5FreqC1).hi ≤ (23766060626129533961350864557352640) := by decide +kernel
private lemma r5_b7_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 109719880 258046918656 inner2Rg4 r5FreqC1).hi ≤ (17670410983625305889178350154223424) := by decide +kernel
private lemma r5_b7_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 109719880 258046918656 inner2Rg5 r5FreqC1).hi ≤ (46149774526849275428778969081104674) := by decide +kernel
private lemma r5_b7_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 109719880 258046918656 inner2Rg6 r5FreqC1).hi ≤ (81408042721520521997509280125649234) := by decide +kernel
private lemma r5_blk_7 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 7 inner2RadBlkDef) 11008 16 109719880 258046918656 r5FreqG).hi ≤ 21524800568231673676703705070901693251584 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_7 _ _ _ _ _ inner2RData_eq_7, r5FreqG_chunks]
  simp only [r5_fast_append]
  have hc0 := r5_rows_chunk_hi (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 r5FreqC0 (510087150292668332927029079653870724101) (-35109344983145858593699892070385230052545) (-339741800602132058360072680235773931408593) (361570778808132563195643889132138629480685) (-69670892733748710110722969263242004295742) (-1126720946535357276098717551634962728815886) (1230648044436202730466915988549224645029491) r5_b7_g0_c0 r5_b7_g1_c0 r5_b7_g2_c0 r5_b7_g3_c0 r5_b7_g4_c0 r5_b7_g5_c0 r5_b7_g6_c0
  have hc1 := r5_rows_chunk_hi (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 r5FreqC1 (8083366951415236840684061825894) (1249577692484486131500127096789694) (9523373478753929085587255289461108) (23766060626129533961350864557352640) (17670410983625305889178350154223424) (46149774526849275428778969081104674) (81408042721520521997509280125649234) r5_b7_g0_c1 r5_b7_g1_c1 r5_b7_g2_c1 r5_b7_g3_c1 r5_b7_g4_c1 r5_b7_g5_c1 r5_b7_g6_c1
  omega

private lemma r5_b8_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 109719880 258046918656 inner2Rg0 r5FreqC0).hi ≤ (463487546512042649498502226523238888015) := by decide +kernel
private lemma r5_b8_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 109719880 258046918656 inner2Rg1 r5FreqC0).hi ≤ (-29114443344258385101294285889824446063083) := by decide +kernel
private lemma r5_b8_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 109719880 258046918656 inner2Rg2 r5FreqC0).hi ≤ (-266642194216122375476016390026497970987469) := by decide +kernel
private lemma r5_b8_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 109719880 258046918656 inner2Rg3 r5FreqC0).hi ≤ (285554020135429076307239396408664370075043) := by decide +kernel
private lemma r5_b8_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 109719880 258046918656 inner2Rg4 r5FreqC0).hi ≤ (-48955382793974113895263733010463671303307) := by decide +kernel
private lemma r5_b8_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 109719880 258046918656 inner2Rg5 r5FreqC0).hi ≤ (-923938701364103292793043044778508223101457) := by decide +kernel
private lemma r5_b8_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 109719880 258046918656 inner2Rg6 r5FreqC0).hi ≤ (999794319357806465546033072607196952813669) := by decide +kernel
private lemma r5_b8_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 109719880 258046918656 inner2Rg0 r5FreqC1).hi ≤ (7370266894268301700812263382706) := by decide +kernel
private lemma r5_b8_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 109719880 258046918656 inner2Rg1 r5FreqC1).hi ≤ (1031077936579434679166292926763268) := by decide +kernel
private lemma r5_b8_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 109719880 258046918656 inner2Rg2 r5FreqC1).hi ≤ (7495999179846432862597134181413992) := by decide +kernel
private lemma r5_b8_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 109719880 258046918656 inner2Rg3 r5FreqC1).hi ≤ (18742710809224649209727102167268868) := by decide +kernel
private lemma r5_b8_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 109719880 258046918656 inner2Rg4 r5FreqC1).hi ≤ (13244584895061480446672341623084968) := by decide +kernel
private lemma r5_b8_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 109719880 258046918656 inner2Rg5 r5FreqC1).hi ≤ (36661292022232143724849567176218352) := by decide +kernel
private lemma r5_b8_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 109719880 258046918656 inner2Rg6 r5FreqC1).hi ≤ (65806889935558319248237542138388394) := by decide +kernel
private lemma r5_blk_8 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 8 inner2RadBlkDef) 11008 16 109719880 258046918656 r5FreqG).hi ≤ 17190920503158871433073218751609341739008 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_8 _ _ _ _ _ inner2RData_eq_8, r5FreqG_chunks]
  simp only [r5_fast_append]
  have hc0 := r5_rows_chunk_hi (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 r5FreqC0 (463487546512042649498502226523238888015) (-29114443344258385101294285889824446063083) (-266642194216122375476016390026497970987469) (285554020135429076307239396408664370075043) (-48955382793974113895263733010463671303307) (-923938701364103292793043044778508223101457) (999794319357806465546033072607196952813669) r5_b8_g0_c0 r5_b8_g1_c0 r5_b8_g2_c0 r5_b8_g3_c0 r5_b8_g4_c0 r5_b8_g5_c0 r5_b8_g6_c0
  have hc1 := r5_rows_chunk_hi (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 r5FreqC1 (7370266894268301700812263382706) (1031077936579434679166292926763268) (7495999179846432862597134181413992) (18742710809224649209727102167268868) (13244584895061480446672341623084968) (36661292022232143724849567176218352) (65806889935558319248237542138388394) r5_b8_g0_c1 r5_b8_g1_c1 r5_b8_g2_c1 r5_b8_g3_c1 r5_b8_g4_c1 r5_b8_g5_c1 r5_b8_g6_c1
  omega

private lemma r5_b9_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 109719880 258046918656 inner2Rg0 r5FreqC0).hi ≤ (1189281671227102626957172519230846631370) := by decide +kernel
private lemma r5_b9_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 109719880 258046918656 inner2Rg1 r5FreqC0).hi ≤ (-67451936803903756322900300806685174484088) := by decide +kernel
private lemma r5_b9_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 109719880 258046918656 inner2Rg2 r5FreqC0).hi ≤ (-573713255828954792049393210994910457666358) := by decide +kernel
private lemma r5_b9_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 109719880 258046918656 inner2Rg3 r5FreqC0).hi ≤ (619765104764003397519642930155018644490912) := by decide +kernel
private lemma r5_b9_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 109719880 258046918656 inner2Rg4 r5FreqC0).hi ≤ (-89181222318024919030039415800818803551148) := by decide +kernel
private lemma r5_b9_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 109719880 258046918656 inner2Rg5 r5FreqC0).hi ≤ (-2111612714369606507314839383301018788578969) := by decide +kernel
private lemma r5_b9_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 109719880 258046918656 inner2Rg6 r5FreqC0).hi ≤ (2258860246779612772420663691092094598110981) := by decide +kernel
private lemma r5_b9_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 109719880 258046918656 inner2Rg0 r5FreqC1).hi ≤ (16232714790541498119378182777556) := by decide +kernel
private lemma r5_b9_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 109719880 258046918656 inner2Rg1 r5FreqC1).hi ≤ (2028186962837956466682019711075114) := by decide +kernel
private lemma r5_b9_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 109719880 258046918656 inner2Rg2 r5FreqC1).hi ≤ (13848698836145753953747664594962878) := by decide +kernel
private lemma r5_b9_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 109719880 258046918656 inner2Rg3 r5FreqC1).hi ≤ (34710560384586935118366956296211906) := by decide +kernel
private lemma r5_b9_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 109719880 258046918656 inner2Rg4 r5FreqC1).hi ≤ (22686530190346410090592023026690398) := by decide +kernel
private lemma r5_b9_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 109719880 258046918656 inner2Rg5 r5FreqC1).hi ≤ (68644437297971825756935004175448178) := by decide +kernel
private lemma r5_b9_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 109719880 258046918656 inner2Rg6 r5FreqC1).hi ≤ (126136920125495935857900547965942632) := by decide +kernel
private lemma r5_blk_9 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 9 inner2RadBlkDef) 11008 16 109719880 258046918656 r5FreqG).hi ≤ 37917820319465519572083646197838829846528 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_9 _ _ _ _ _ inner2RData_eq_9, r5FreqG_chunks]
  simp only [r5_fast_append]
  have hc0 := r5_rows_chunk_hi (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 r5FreqC0 (1189281671227102626957172519230846631370) (-67451936803903756322900300806685174484088) (-573713255828954792049393210994910457666358) (619765104764003397519642930155018644490912) (-89181222318024919030039415800818803551148) (-2111612714369606507314839383301018788578969) (2258860246779612772420663691092094598110981) r5_b9_g0_c0 r5_b9_g1_c0 r5_b9_g2_c0 r5_b9_g3_c0 r5_b9_g4_c0 r5_b9_g5_c0 r5_b9_g6_c0
  have hc1 := r5_rows_chunk_hi (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 r5FreqC1 (16232714790541498119378182777556) (2028186962837956466682019711075114) (13848698836145753953747664594962878) (34710560384586935118366956296211906) (22686530190346410090592023026690398) (68644437297971825756935004175448178) (126136920125495935857900547965942632) r5_b9_g0_c1 r5_b9_g1_c1 r5_b9_g2_c1 r5_b9_g3_c1 r5_b9_g4_c1 r5_b9_g5_c1 r5_b9_g6_c1
  omega

private lemma r5_b10_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 109719880 258046918656 inner2Rg0 r5FreqC0).hi ≤ (27823001833452230078115921966041796935) := by decide +kernel
private lemma r5_b10_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 109719880 258046918656 inner2Rg1 r5FreqC0).hi ≤ (-1488120721176043337411974058417440743659) := by decide +kernel
private lemma r5_b10_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 109719880 258046918656 inner2Rg2 r5FreqC0).hi ≤ (-12042257127026902120201120876740684186544) := by decide +kernel
private lemma r5_b10_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 109719880 258046918656 inner2Rg3 r5FreqC0).hi ≤ (13088006895131845145315576628877443931350) := by decide +kernel
private lemma r5_b10_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 109719880 258046918656 inner2Rg4 r5FreqC0).hi ≤ (-1645343879665496179099829953302706833832) := by decide +kernel
private lemma r5_b10_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 109719880 258046918656 inner2Rg5 r5FreqC0).hi ≤ (-46194658686103250768183295798930331744268) := by decide +kernel
private lemma r5_b10_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 109719880 258046918656 inner2Rg6 r5FreqC0).hi ≤ (49063262578594043632458755306394723082244) := by decide +kernel
private lemma r5_b10_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 109719880 258046918656 inner2Rg0 r5FreqC1).hi ≤ (431793385164578051382513635462) := by decide +kernel
private lemma r5_b10_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 109719880 258046918656 inner2Rg1 r5FreqC1).hi ≤ (50439476993956650241168994218446) := by decide +kernel
private lemma r5_b10_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 109719880 258046918656 inner2Rg2 r5FreqC1).hi ≤ (329880066895887099534629126549732) := by decide +kernel
private lemma r5_b10_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 109719880 258046918656 inner2Rg3 r5FreqC1).hi ≤ (828140398246435371653371647320728) := by decide +kernel
private lemma r5_b10_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 109719880 258046918656 inner2Rg4 r5FreqC1).hi ≤ (508846837807397643205256802601208) := by decide +kernel
private lemma r5_b10_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 109719880 258046918656 inner2Rg5 r5FreqC1).hi ≤ (1651402512543152087316104725289306) := by decide +kernel
private lemma r5_b10_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 109719880 258046918656 inner2Rg6 r5FreqC1).hi ≤ (3084219446635997238913879252008352) := by decide +kernel
private lemma r5_blk_10 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 10 inner2RadBlkDef) 11008 16 109719880 258046918656 r5FreqG).hi ≤ 809997393003908165941328935865152438272 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_10 _ _ _ _ _ inner2RData_eq_10, r5FreqG_chunks]
  simp only [r5_fast_append]
  have hc0 := r5_rows_chunk_hi (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 r5FreqC0 (27823001833452230078115921966041796935) (-1488120721176043337411974058417440743659) (-12042257127026902120201120876740684186544) (13088006895131845145315576628877443931350) (-1645343879665496179099829953302706833832) (-46194658686103250768183295798930331744268) (49063262578594043632458755306394723082244) r5_b10_g0_c0 r5_b10_g1_c0 r5_b10_g2_c0 r5_b10_g3_c0 r5_b10_g4_c0 r5_b10_g5_c0 r5_b10_g6_c0
  have hc1 := r5_rows_chunk_hi (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 r5FreqC1 (431793385164578051382513635462) (50439476993956650241168994218446) (329880066895887099534629126549732) (828140398246435371653371647320728) (508846837807397643205256802601208) (1651402512543152087316104725289306) (3084219446635997238913879252008352) r5_b10_g0_c1 r5_b10_g1_c1 r5_b10_g2_c1 r5_b10_g3_c1 r5_b10_g4_c1 r5_b10_g5_c1 r5_b10_g6_c1
  omega

private lemma r5_b11_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 109719880 258046918656 inner2Rg0 r5FreqC0).hi ≤ (1152728956020810792208236870821417402860) := by decide +kernel
private lemma r5_b11_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 109719880 258046918656 inner2Rg1 r5FreqC0).hi ≤ (-59131620545833402623297695357128687718637) := by decide +kernel
private lemma r5_b11_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 109719880 258046918656 inner2Rg2 r5FreqC0).hi ≤ (-459822691511971847095376987538416964690450) := by decide +kernel
private lemma r5_b11_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 109719880 258046918656 inner2Rg3 r5FreqC0).hi ≤ (502217761053753482655653052962198652322194) := by decide +kernel
private lemma r5_b11_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 109719880 258046918656 inner2Rg4 r5FreqC0).hi ≤ (-56232901224020542426814837728864629157400) := by decide +kernel
private lemma r5_b11_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 109719880 258046918656 inner2Rg5 r5FreqC0).hi ≤ (-1824094774863287590745019688498554234201283) := by decide +kernel
private lemma r5_b11_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 109719880 258046918656 inner2Rg6 r5FreqC0).hi ≤ (1927246956653673967072250588901269424600751) := by decide +kernel
private lemma r5_b11_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 109719880 258046918656 inner2Rg0 r5FreqC1).hi ≤ (15435809306140963263203213905742) := by decide +kernel
private lemma r5_b11_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 109719880 258046918656 inner2Rg1 r5FreqC1).hi ≤ (1719684169566771826690484163548142) := by decide +kernel
private lemma r5_b11_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 109719880 258046918656 inner2Rg2 r5FreqC1).hi ≤ (10878354289822595868679009853470934) := by decide +kernel
private lemma r5_b11_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 109719880 258046918656 inner2Rg3 r5FreqC1).hi ≤ (27340821853462913978822038617526412) := by decide +kernel
private lemma r5_b11_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 109719880 258046918656 inner2Rg4 r5FreqC1).hi ≤ (15922394785689916560837536441453866) := by decide +kernel
private lemma r5_b11_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 109719880 258046918656 inner2Rg5 r5FreqC1).hi ≤ (54903654444835375953081799268435952) := by decide +kernel
private lemma r5_b11_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 109719880 258046918656 inner2Rg6 r5FreqC1).hi ≤ (103844168549149638689141470178432362) := by decide +kernel
private lemma r5_blk_11 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 11 inner2RadBlkDef) 11008 16 109719880 258046918656 r5FreqG).hi ≤ 31383866689141569455002872533365643280384 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_11 _ _ _ _ _ inner2RData_eq_11, r5FreqG_chunks]
  simp only [r5_fast_append]
  have hc0 := r5_rows_chunk_hi (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 r5FreqC0 (1152728956020810792208236870821417402860) (-59131620545833402623297695357128687718637) (-459822691511971847095376987538416964690450) (502217761053753482655653052962198652322194) (-56232901224020542426814837728864629157400) (-1824094774863287590745019688498554234201283) (1927246956653673967072250588901269424600751) r5_b11_g0_c0 r5_b11_g1_c0 r5_b11_g2_c0 r5_b11_g3_c0 r5_b11_g4_c0 r5_b11_g5_c0 r5_b11_g6_c0
  have hc1 := r5_rows_chunk_hi (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 r5FreqC1 (15435809306140963263203213905742) (1719684169566771826690484163548142) (10878354289822595868679009853470934) (27340821853462913978822038617526412) (15922394785689916560837536441453866) (54903654444835375953081799268435952) (103844168549149638689141470178432362) r5_b11_g0_c1 r5_b11_g1_c1 r5_b11_g2_c1 r5_b11_g3_c1 r5_b11_g4_c1 r5_b11_g5_c1 r5_b11_g6_c1
  omega

private lemma r5_b12_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 109719880 258046918656 inner2Rg0 r5FreqC0).hi ≤ (224496612774299395100093266811474322001) := by decide +kernel
private lemma r5_b12_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 109719880 258046918656 inner2Rg1 r5FreqC0).hi ≤ (-11034624109891784611699501173156375636461) := by decide +kernel
private lemma r5_b12_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 109719880 258046918656 inner2Rg2 r5FreqC0).hi ≤ (-82048182881301224651219013290046207691519) := by decide +kernel
private lemma r5_b12_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 109719880 258046918656 inner2Rg3 r5FreqC0).hi ≤ (90121499245534357535410931963659146857546) := by decide +kernel
private lemma r5_b12_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 109719880 258046918656 inner2Rg4 r5FreqC0).hi ≤ (-8725086057506872937259386788201341712133) := by decide +kernel
private lemma r5_b12_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 109719880 258046918656 inner2Rg5 r5FreqC0).hi ≤ (-338124038169100741336839296756511588588200) := by decide +kernel
private lemma r5_b12_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 109719880 258046918656 inner2Rg6 r5FreqC0).hi ≤ (355273113512484170040848148821664918249851) := by decide +kernel
private lemma r5_b12_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 109719880 258046918656 inner2Rg0 r5FreqC1).hi ≤ (3288080013656678728616599756858) := by decide +kernel
private lemma r5_b12_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 109719880 258046918656 inner2Rg1 r5FreqC1).hi ≤ (348352680678139911652759892471420) := by decide +kernel
private lemma r5_b12_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 109719880 258046918656 inner2Rg2 r5FreqC1).hi ≤ (2120164261004202382685278477720818) := by decide +kernel
private lemma r5_b12_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 109719880 258046918656 inner2Rg3 r5FreqC1).hi ≤ (5335582851765265154668658548603328) := by decide +kernel
private lemma r5_b12_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 109719880 258046918656 inner2Rg4 r5FreqC1).hi ≤ (2899545309930734215286062886557248) := by decide +kernel
private lemma r5_b12_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 109719880 258046918656 inner2Rg5 r5FreqC1).hi ≤ (10806816981902286293378858829143268) := by decide +kernel
private lemma r5_b12_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 109719880 258046918656 inner2Rg6 r5FreqC1).hi ≤ (20742773993195127294856643160865262) := by decide +kernel
private lemma r5_blk_12 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 12 inner2RadBlkDef) 11008 16 109719880 258046918656 r5FreqG).hi ≤ 5695697818543324947563967262738440257536 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_12 _ _ _ _ _ inner2RData_eq_12, r5FreqG_chunks]
  simp only [r5_fast_append]
  have hc0 := r5_rows_chunk_hi (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 r5FreqC0 (224496612774299395100093266811474322001) (-11034624109891784611699501173156375636461) (-82048182881301224651219013290046207691519) (90121499245534357535410931963659146857546) (-8725086057506872937259386788201341712133) (-338124038169100741336839296756511588588200) (355273113512484170040848148821664918249851) r5_b12_g0_c0 r5_b12_g1_c0 r5_b12_g2_c0 r5_b12_g3_c0 r5_b12_g4_c0 r5_b12_g5_c0 r5_b12_g6_c0
  have hc1 := r5_rows_chunk_hi (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 r5FreqC1 (3288080013656678728616599756858) (348352680678139911652759892471420) (2120164261004202382685278477720818) (5335582851765265154668658548603328) (2899545309930734215286062886557248) (10806816981902286293378858829143268) (20742773993195127294856643160865262) r5_b12_g0_c1 r5_b12_g1_c1 r5_b12_g2_c1 r5_b12_g3_c1 r5_b12_g4_c1 r5_b12_g5_c1 r5_b12_g6_c1
  omega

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
