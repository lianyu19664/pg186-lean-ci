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
private def inner2Rg3 : List (Fin 11) := [⟨3, by decide⟩, ⟨4, by decide⟩]
private def inner2Rg4 : List (Fin 11) := [⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]
private def inner2Rg5 : List (Fin 11) := [⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩]
private lemma inner2Rg_eq : inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3 ++ inner2Rg4 ++ inner2Rg5 = List.finRange 11 := by decide +kernel

private lemma r5_rows_chunk_hi (blk : Inner2RadBlk) (rData : List (List IBox × ℤ × ℤ))
    (fg : List (ℕ × List (List CBox2))) (h0 h1 h2 h3 h4 h5 : ℤ)
    (b0 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 109719880 258046918656 inner2Rg0 fg).hi ≤ h0)
    (b1 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 109719880 258046918656 inner2Rg1 fg).hi ≤ h1)
    (b2 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 109719880 258046918656 inner2Rg2 fg).hi ≤ h2)
    (b3 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 109719880 258046918656 inner2Rg3 fg).hi ≤ h3)
    (b4 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 109719880 258046918656 inner2Rg4 fg).hi ≤ h4)
    (b5 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 109719880 258046918656 inner2Rg5 fg).hi ≤ h5)
    : (evalInner2RadBlockQuad2FastWithRData blk rData 11008 8 109719880 258046918656 fg).hi ≤ h0 + h1 + h2 + h3 + h4 + h5 := by
  rw [← evalInner2RadBlockQuad2Rows_all, ← inner2Rg_eq]
  have a5 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 109719880 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3 ++ inner2Rg4) inner2Rg5 fg
  have a4 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 109719880 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3) inner2Rg4 fg
  have a3 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 109719880 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2) inner2Rg3 fg
  have a2 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 109719880 258046918656 (inner2Rg0 ++ inner2Rg1) inner2Rg2 fg
  have a1 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 109719880 258046918656 inner2Rg0 inner2Rg1 fg
  omega

private lemma r5_fast_append (blk : Inner2RadBlk) (rData : List (List IBox × ℤ × ℤ))
    (xs ys : List (ℕ × List (List CBox2))) :
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 8 109719880 258046918656 (xs ++ ys)).hi =
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 8 109719880 258046918656 xs).hi +
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 8 109719880 258046918656 ys).hi := by
  rw [← evalInner2RadBlockQuad2Rows_all, ← evalInner2RadBlockQuad2Rows_all, ← evalInner2RadBlockQuad2Rows_all,
      evalInner2RadBlockQuad2Rows_freq_append]
  rfl

private lemma r5_b0_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 109719880 258046918656 inner2Rg0 r5FreqC0).hi ≤ (-24336380906544748336117913565111257834) := by decide +kernel
private lemma r5_b0_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 109719880 258046918656 inner2Rg1 r5FreqC0).hi ≤ (-12353077817072789368006689294294798271224) := by decide +kernel
private lemma r5_b0_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 109719880 258046918656 inner2Rg2 r5FreqC0).hi ≤ (-189694577071614699190814059088868469153601) := by decide +kernel
private lemma r5_b0_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 109719880 258046918656 inner2Rg3 r5FreqC0).hi ≤ (121194651486375188253092805102097845557552) := by decide +kernel
private lemma r5_b0_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 109719880 258046918656 inner2Rg4 r5FreqC0).hi ≤ (-104542889351926277246960813419743299382282) := by decide +kernel
private lemma r5_b0_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 109719880 258046918656 inner2Rg5 r5FreqC0).hi ≤ (196095441475061651427521279397818643365006) := by decide +kernel
private lemma r5_b0_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 109719880 258046918656 inner2Rg0 r5FreqC1).hi ≤ (546150530213651174133393969564) := by decide +kernel
private lemma r5_b0_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 109719880 258046918656 inner2Rg1 r5FreqC1).hi ≤ (661593878840212455822874443828658) := by decide +kernel
private lemma r5_b0_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 109719880 258046918656 inner2Rg2 r5FreqC1).hi ≤ (7545537814547394650423134487231054) := by decide +kernel
private lemma r5_b0_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 109719880 258046918656 inner2Rg3 r5FreqC1).hi ≤ (36513364136364063511141501455145382) := by decide +kernel
private lemma r5_b0_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 109719880 258046918656 inner2Rg4 r5FreqC1).hi ≤ (68794039914040622358812255797952426) := by decide +kernel
private lemma r5_b0_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 109719880 258046918656 inner2Rg5 r5FreqC1).hi ≤ (19017973873373276612855057626628674) := by decide +kernel
private lemma r5_blk_0 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 0 inner2RadBlkDef) 11008 8 109719880 258046918656 r5FreqG).hi ≤ 10702936420708355476976702774224325967872 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_0 _ _ _ _ _ inner2RData_eq_0, r5FreqG_chunks]
  simp only [r5_fast_append]
  have hc0 := r5_rows_chunk_hi (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 r5FreqC0 (-24336380906544748336117913565111257834) (-12353077817072789368006689294294798271224) (-189694577071614699190814059088868469153601) (121194651486375188253092805102097845557552) (-104542889351926277246960813419743299382282) (196095441475061651427521279397818643365006) r5_b0_g0_c0 r5_b0_g1_c0 r5_b0_g2_c0 r5_b0_g3_c0 r5_b0_g4_c0 r5_b0_g5_c0
  have hc1 := r5_rows_chunk_hi (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 r5FreqC1 (546150530213651174133393969564) (661593878840212455822874443828658) (7545537814547394650423134487231054) (36513364136364063511141501455145382) (68794039914040622358812255797952426) (19017973873373276612855057626628674) r5_b0_g0_c1 r5_b0_g1_c1 r5_b0_g2_c1 r5_b0_g3_c1 r5_b0_g4_c1 r5_b0_g5_c1
  omega

private lemma r5_b1_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 109719880 258046918656 inner2Rg0 r5FreqC0).hi ≤ (-1311456713134963634746518780974373535) := by decide +kernel
private lemma r5_b1_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 109719880 258046918656 inner2Rg1 r5FreqC0).hi ≤ (-5569155521730713216298401075892945327864) := by decide +kernel
private lemma r5_b1_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 109719880 258046918656 inner2Rg2 r5FreqC0).hi ≤ (-82349911971642779143574541650306186348305) := by decide +kernel
private lemma r5_b1_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 109719880 258046918656 inner2Rg3 r5FreqC0).hi ≤ (53955041063615685803741956908362140276631) := by decide +kernel
private lemma r5_b1_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 109719880 258046918656 inner2Rg4 r5FreqC0).hi ≤ (-49411476996329390877808210516255046115076) := by decide +kernel
private lemma r5_b1_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 109719880 258046918656 inner2Rg5 r5FreqC0).hi ≤ (88046950096703974751457450205680204494209) := by decide +kernel
private lemma r5_b1_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 109719880 258046918656 inner2Rg0 r5FreqC1).hi ≤ (30056854307097838692535163256) := by decide +kernel
private lemma r5_b1_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 109719880 258046918656 inner2Rg1 r5FreqC1).hi ≤ (301774606894849118395235972600530) := by decide +kernel
private lemma r5_b1_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 109719880 258046918656 inner2Rg2 r5FreqC1).hi ≤ (3328019764848906866941852651552694) := by decide +kernel
private lemma r5_b1_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 109719880 258046918656 inner2Rg3 r5FreqC1).hi ≤ (16011200754102806429840995075084854) := by decide +kernel
private lemma r5_b1_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 109719880 258046918656 inner2Rg4 r5FreqC1).hi ≤ (30651583930097563910243553609207932) := by decide +kernel
private lemma r5_b1_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 109719880 258046918656 inner2Rg5 r5FreqC1).hi ≤ (8453827262993266389585729568569794) := by decide +kernel
private lemma r5_blk_1 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 1 inner2RadBlkDef) 11008 8 109719880 258046918656 r5FreqG).hi ≤ 4681900094479908067247528480640080019456 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_1 _ _ _ _ _ inner2RData_eq_1, r5FreqG_chunks]
  simp only [r5_fast_append]
  have hc0 := r5_rows_chunk_hi (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 r5FreqC0 (-1311456713134963634746518780974373535) (-5569155521730713216298401075892945327864) (-82349911971642779143574541650306186348305) (53955041063615685803741956908362140276631) (-49411476996329390877808210516255046115076) (88046950096703974751457450205680204494209) r5_b1_g0_c0 r5_b1_g1_c0 r5_b1_g2_c0 r5_b1_g3_c0 r5_b1_g4_c0 r5_b1_g5_c0
  have hc1 := r5_rows_chunk_hi (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 r5FreqC1 (30056854307097838692535163256) (301774606894849118395235972600530) (3328019764848906866941852651552694) (16011200754102806429840995075084854) (30651583930097563910243553609207932) (8453827262993266389585729568569794) r5_b1_g0_c1 r5_b1_g1_c1 r5_b1_g2_c1 r5_b1_g3_c1 r5_b1_g4_c1 r5_b1_g5_c1
  omega

private lemma r5_b2_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 109719880 258046918656 inner2Rg0 r5FreqC0).hi ≤ (71058288115205028148569820180021503089) := by decide +kernel
private lemma r5_b2_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 109719880 258046918656 inner2Rg1 r5FreqC0).hi ≤ (-28708897973014553919939761948131536703739) := by decide +kernel
private lemma r5_b2_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 109719880 258046918656 inner2Rg2 r5FreqC0).hi ≤ (-398645400295365026194168521168803535263826) := by decide +kernel
private lemma r5_b2_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 109719880 258046918656 inner2Rg3 r5FreqC0).hi ≤ (272294514946200478282320229195986999337087) := by decide +kernel
private lemma r5_b2_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 109719880 258046918656 inner2Rg4 r5FreqC0).hi ≤ (-273114369266979388869909024386870786282441) := by decide +kernel
private lemma r5_b2_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 109719880 258046918656 inner2Rg5 r5FreqC0).hi ≤ (451018032592922827004958507121209149419680) := by decide +kernel
private lemma r5_b2_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 109719880 258046918656 inner2Rg0 r5FreqC1).hi ≤ (1386256472191792918448875133162) := by decide +kernel
private lemma r5_b2_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 109719880 258046918656 inner2Rg1 r5FreqC1).hi ≤ (1290681966438038766485606771360182) := by decide +kernel
private lemma r5_b2_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 109719880 258046918656 inner2Rg2 r5FreqC1).hi ≤ (13460489725817580976214291910169894) := by decide +kernel
private lemma r5_b2_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 109719880 258046918656 inner2Rg3 r5FreqC1).hi ≤ (64072527780794473626221615798837012) := by decide +kernel
private lemma r5_b2_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 109719880 258046918656 inner2Rg4 r5FreqC1).hi ≤ (126199441290053983925732530091800930) := by decide +kernel
private lemma r5_b2_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 109719880 258046918656 inner2Rg5 r5FreqC1).hi ≤ (34651221275517472576563592075353036) := by decide +kernel
private lemma r5_blk_2 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 2 inner2RadBlkDef) 11008 8 109719880 258046918656 r5FreqG).hi ≤ 22969809558288819791318410236526944321536 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_2 _ _ _ _ _ inner2RData_eq_2, r5FreqG_chunks]
  simp only [r5_fast_append]
  have hc0 := r5_rows_chunk_hi (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 r5FreqC0 (71058288115205028148569820180021503089) (-28708897973014553919939761948131536703739) (-398645400295365026194168521168803535263826) (272294514946200478282320229195986999337087) (-273114369266979388869909024386870786282441) (451018032592922827004958507121209149419680) r5_b2_g0_c0 r5_b2_g1_c0 r5_b2_g2_c0 r5_b2_g3_c0 r5_b2_g4_c0 r5_b2_g5_c0
  have hc1 := r5_rows_chunk_hi (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 r5FreqC1 (1386256472191792918448875133162) (1290681966438038766485606771360182) (13460489725817580976214291910169894) (64072527780794473626221615798837012) (126199441290053983925732530091800930) (34651221275517472576563592075353036) r5_b2_g0_c1 r5_b2_g1_c1 r5_b2_g2_c1 r5_b2_g3_c1 r5_b2_g4_c1 r5_b2_g5_c1
  omega

private lemma r5_b3_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 109719880 258046918656 inner2Rg0 r5FreqC0).hi ≤ (42361878708600981290432742348830475947) := by decide +kernel
private lemma r5_b3_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 109719880 258046918656 inner2Rg1 r5FreqC0).hi ≤ (-8526356402378297236792584342934993445227) := by decide +kernel
private lemma r5_b3_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 109719880 258046918656 inner2Rg2 r5FreqC0).hi ≤ (-111247570604345558212108299200703577876348) := by decide +kernel
private lemma r5_b3_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 109719880 258046918656 inner2Rg3 r5FreqC0).hi ≤ (79182857739875796829823018915751431286695) := by decide +kernel
private lemma r5_b3_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 109719880 258046918656 inner2Rg4 r5FreqC0).hi ≤ (-86134613939732301859758317884855964397223) := by decide +kernel
private lemma r5_b3_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 109719880 258046918656 inner2Rg5 r5FreqC0).hi ≤ (133169477535098384141294120131474599528219) := by decide +kernel
private lemma r5_b3_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 109719880 258046918656 inner2Rg0 r5FreqC1).hi ≤ (868165162136263031040933459556) := by decide +kernel
private lemma r5_b3_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 109719880 258046918656 inner2Rg1 r5FreqC1).hi ≤ (411065633018949984157900230176226) := by decide +kernel
private lemma r5_b3_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 109719880 258046918656 inner2Rg2 r5FreqC1).hi ≤ (4060679117767858752237937390656388) := by decide +kernel
private lemma r5_b3_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 109719880 258046918656 inner2Rg3 r5FreqC1).hi ≤ (19106174895168760325717102203392976) := by decide +kernel
private lemma r5_b3_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 109719880 258046918656 inner2Rg4 r5FreqC1).hi ≤ (38774439675674511677135373835019152) := by decide +kernel
private lemma r5_b3_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 109719880 258046918656 inner2Rg5 r5FreqC1).hi ≤ (10593190907846240813699054311702272) := by decide +kernel
private lemma r5_blk_3 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 3 inner2RadBlkDef) 11008 8 109719880 258046918656 r5FreqG).hi ≤ 6500937417671729345876476674395732967424 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_3 _ _ _ _ _ inner2RData_eq_3, r5FreqG_chunks]
  simp only [r5_fast_append]
  have hc0 := r5_rows_chunk_hi (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 r5FreqC0 (42361878708600981290432742348830475947) (-8526356402378297236792584342934993445227) (-111247570604345558212108299200703577876348) (79182857739875796829823018915751431286695) (-86134613939732301859758317884855964397223) (133169477535098384141294120131474599528219) r5_b3_g0_c0 r5_b3_g1_c0 r5_b3_g2_c0 r5_b3_g3_c0 r5_b3_g4_c0 r5_b3_g5_c0
  have hc1 := r5_rows_chunk_hi (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 r5FreqC1 (868165162136263031040933459556) (411065633018949984157900230176226) (4060679117767858752237937390656388) (19106174895168760325717102203392976) (38774439675674511677135373835019152) (10593190907846240813699054311702272) r5_b3_g0_c1 r5_b3_g1_c1 r5_b3_g2_c1 r5_b3_g3_c1 r5_b3_g4_c1 r5_b3_g5_c1
  omega

private lemma r5_b4_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 109719880 258046918656 inner2Rg0 r5FreqC0).hi ≤ (78689370967217450279415064564557753221) := by decide +kernel
private lemma r5_b4_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 109719880 258046918656 inner2Rg1 r5FreqC0).hi ≤ (-12768387974800948723005614853097120942895) := by decide +kernel
private lemma r5_b4_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 109719880 258046918656 inner2Rg2 r5FreqC0).hi ≤ (-161399072968796306114658859108238002575444) := by decide +kernel
private lemma r5_b4_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 109719880 258046918656 inner2Rg3 r5FreqC0).hi ≤ (117285996445656924570781719706954241510590) := by decide +kernel
private lemma r5_b4_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 109719880 258046918656 inner2Rg4 r5FreqC0).hi ≤ (-132577468295545531072899886389725909826991) := by decide +kernel
private lemma r5_b4_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 109719880 258046918656 inner2Rg5 r5FreqC0).hi ≤ (198861964752875068751197837059279365558468) := by decide +kernel
private lemma r5_b4_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 109719880 258046918656 inner2Rg0 r5FreqC1).hi ≤ (1575157745363376576395292820290) := by decide +kernel
private lemma r5_b4_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 109719880 258046918656 inner2Rg1 r5FreqC1).hi ≤ (599134062711304603257591200402664) := by decide +kernel
private lemma r5_b4_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 109719880 258046918656 inner2Rg2 r5FreqC1).hi ≤ (5757502713440580931796687378395080) := by decide +kernel
private lemma r5_b4_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 109719880 258046918656 inner2Rg3 r5FreqC1).hi ≤ (26916241975031966113277155477440842) := by decide +kernel
private lemma r5_b4_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 109719880 258046918656 inner2Rg4 r5FreqC1).hi ≤ (55516076652807754462442187014691664) := by decide +kernel
private lemma r5_b4_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 109719880 258046918656 inner2Rg5 r5FreqC1).hi ≤ (15124145759987307496727919605797510) := by decide +kernel
private lemma r5_blk_4 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 4 inner2RadBlkDef) 11008 8 109719880 258046918656 r5FreqG).hi ≤ 9502793990640677558063934697112323751936 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_4 _ _ _ _ _ inner2RData_eq_4, r5FreqG_chunks]
  simp only [r5_fast_append]
  have hc0 := r5_rows_chunk_hi (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 r5FreqC0 (78689370967217450279415064564557753221) (-12768387974800948723005614853097120942895) (-161399072968796306114658859108238002575444) (117285996445656924570781719706954241510590) (-132577468295545531072899886389725909826991) (198861964752875068751197837059279365558468) r5_b4_g0_c0 r5_b4_g1_c0 r5_b4_g2_c0 r5_b4_g3_c0 r5_b4_g4_c0 r5_b4_g5_c0
  have hc1 := r5_rows_chunk_hi (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 r5FreqC1 (1575157745363376576395292820290) (599134062711304603257591200402664) (5757502713440580931796687378395080) (26916241975031966113277155477440842) (55516076652807754462442187014691664) (15124145759987307496727919605797510) r5_b4_g0_c1 r5_b4_g1_c1 r5_b4_g2_c1 r5_b4_g3_c1 r5_b4_g4_c1 r5_b4_g5_c1
  omega

private lemma r5_b5_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 109719880 258046918656 inner2Rg0 r5FreqC0).hi ≤ (325058928392152267672241919147918251364) := by decide +kernel
private lemma r5_b5_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 109719880 258046918656 inner2Rg1 r5FreqC0).hi ≤ (-37995053737945655492872596126602622836690) := by decide +kernel
private lemma r5_b5_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 109719880 258046918656 inner2Rg2 r5FreqC0).hi ≤ (-448876415442170588471676622011178716632815) := by decide +kernel
private lemma r5_b5_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 109719880 258046918656 inner2Rg3 r5FreqC0).hi ≤ (340746127458571082467302051838192436291332) := by decide +kernel
private lemma r5_b5_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 109719880 258046918656 inner2Rg4 r5FreqC0).hi ≤ (-415735155691521046568204202763834854352437) := by decide +kernel
private lemma r5_b5_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 109719880 258046918656 inner2Rg5 r5FreqC0).hi ≤ (588356957447499344462380043326766679829828) := by decide +kernel
private lemma r5_b5_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 109719880 258046918656 inner2Rg0 r5FreqC1).hi ≤ (5587599324251948108456601501056) := by decide +kernel
private lemma r5_b5_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 109719880 258046918656 inner2Rg1 r5FreqC1).hi ≤ (1512417760896552699109180743546266) := by decide +kernel
private lemma r5_b5_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 109719880 258046918656 inner2Rg2 r5FreqC1).hi ≤ (13699349231506762881126125986625210) := by decide +kernel
private lemma r5_b5_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 109719880 258046918656 inner2Rg3 r5FreqC1).hi ≤ (63082681188244786867452980834849148) := by decide +kernel
private lemma r5_b5_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 109719880 258046918656 inner2Rg4 r5FreqC1).hi ≤ (135027217276696040757961679015194572) := by decide +kernel
private lemma r5_b5_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 109719880 258046918656 inner2Rg5 r5FreqC1).hi ≤ (36540345234605769465310451608885512) := by decide +kernel
private lemma r5_blk_5 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 5 inner2RadBlkDef) 11008 8 109719880 258046918656 r5FreqG).hi ≤ 26878035445992003681285189344038230163456 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_5 _ _ _ _ _ inner2RData_eq_5, r5FreqG_chunks]
  simp only [r5_fast_append]
  have hc0 := r5_rows_chunk_hi (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 r5FreqC0 (325058928392152267672241919147918251364) (-37995053737945655492872596126602622836690) (-448876415442170588471676622011178716632815) (340746127458571082467302051838192436291332) (-415735155691521046568204202763834854352437) (588356957447499344462380043326766679829828) r5_b5_g0_c0 r5_b5_g1_c0 r5_b5_g2_c0 r5_b5_g3_c0 r5_b5_g4_c0 r5_b5_g5_c0
  have hc1 := r5_rows_chunk_hi (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 r5FreqC1 (5587599324251948108456601501056) (1512417760896552699109180743546266) (13699349231506762881126125986625210) (63082681188244786867452980834849148) (135027217276696040757961679015194572) (36540345234605769465310451608885512) r5_b5_g0_c1 r5_b5_g1_c1 r5_b5_g2_c1 r5_b5_g3_c1 r5_b5_g4_c1 r5_b5_g5_c1
  omega

private lemma r5_b6_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 109719880 258046918656 inner2Rg0 r5FreqC0).hi ≤ (695642056458563348312021591038653357117) := by decide +kernel
private lemma r5_b6_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 109719880 258046918656 inner2Rg1 r5FreqC0).hi ≤ (-57943144866757006839339384716211316480796) := by decide +kernel
private lemma r5_b6_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 109719880 258046918656 inner2Rg2 r5FreqC0).hi ≤ (-613847814886628337158238750873594087424190) := by decide +kernel
private lemma r5_b6_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 109719880 258046918656 inner2Rg3 r5FreqC0).hi ≤ (499101941567721731792950102871209046836892) := by decide +kernel
private lemma r5_b6_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 109719880 258046918656 inner2Rg4 r5FreqC0).hi ≤ (-679672270907689742365380908197999429354929) := by decide +kernel
private lemma r5_b6_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 109719880 258046918656 inner2Rg5 r5FreqC0).hi ≤ (889451524536725360364413396577227529584605) := by decide +kernel
private lemma r5_b6_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 109719880 258046918656 inner2Rg0 r5FreqC1).hi ≤ (10239775175333787731492032505432) := by decide +kernel
private lemma r5_b6_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 109719880 258046918656 inner2Rg1 r5FreqC1).hi ≤ (1936903879413549684971972705728122) := by decide +kernel
private lemma r5_b6_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 109719880 258046918656 inner2Rg2 r5FreqC1).hi ≤ (15963776528351116542297581112784054) := by decide +kernel
private lemma r5_b6_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 109719880 258046918656 inner2Rg3 r5FreqC1).hi ≤ (71497903335434881891599150670283272) := by decide +kernel
private lemma r5_b6_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 109719880 258046918656 inner2Rg4 r5FreqC1).hi ≤ (163426065279232534220731975376521368) := by decide +kernel
private lemma r5_b6_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 109719880 258046918656 inner2Rg5 r5FreqC1).hi ≤ (43688295788292240855800206528617036) := by decide +kernel
private lemma r5_blk_6 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 6 inner2RadBlkDef) 11008 8 109719880 258046918656 r5FreqG).hi ≤ 37859062009615857587350779126043119714304 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_6 _ _ _ _ _ inner2RData_eq_6, r5FreqG_chunks]
  simp only [r5_fast_append]
  have hc0 := r5_rows_chunk_hi (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 r5FreqC0 (695642056458563348312021591038653357117) (-57943144866757006839339384716211316480796) (-613847814886628337158238750873594087424190) (499101941567721731792950102871209046836892) (-679672270907689742365380908197999429354929) (889451524536725360364413396577227529584605) r5_b6_g0_c0 r5_b6_g1_c0 r5_b6_g2_c0 r5_b6_g3_c0 r5_b6_g4_c0 r5_b6_g5_c0
  have hc1 := r5_rows_chunk_hi (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 r5FreqC1 (10239775175333787731492032505432) (1936903879413549684971972705728122) (15963776528351116542297581112784054) (71497903335434881891599150670283272) (163426065279232534220731975376521368) (43688295788292240855800206528617036) r5_b6_g0_c1 r5_b6_g1_c1 r5_b6_g2_c1 r5_b6_g3_c1 r5_b6_g4_c1 r5_b6_g5_c1
  omega

private lemma r5_b7_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 109719880 258046918656 inner2Rg0 r5FreqC0).hi ≤ (510087150292958906247090804430980068181) := by decide +kernel
private lemma r5_b7_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 109719880 258046918656 inner2Rg1 r5FreqC0).hi ≤ (-35109344983137442989077322162590741921705) := by decide +kernel
private lemma r5_b7_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 109719880 258046918656 inner2Rg2 r5FreqC0).hi ≤ (-339741800602088456765655328134347378684532) := by decide +kernel
private lemma r5_b7_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 109719880 258046918656 inner2Rg3 r5FreqC0).hi ≤ (291899886074521635275802027293535600978369) := by decide +kernel
private lemma r5_b7_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 109719880 258046918656 inner2Rg4 r5FreqC0).hi ≤ (-431301411631405820587788629619856006118257) := by decide +kernel
private lemma r5_b7_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 109719880 258046918656 inner2Rg5 r5FreqC0).hi ≤ (535228509532471353104631991070715168868520) := by decide +kernel
private lemma r5_b7_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 109719880 258046918656 inner2Rg0 r5FreqC1).hi ≤ (8083397775393007995613102261524) := by decide +kernel
private lemma r5_b7_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 109719880 258046918656 inner2Rg1 r5FreqC1).hi ≤ (1249579850048833663571406268799244) := by decide +kernel
private lemma r5_b7_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 109719880 258046918656 inner2Rg2 r5FreqC1).hi ≤ (9523391853153704622608986048341250) := by decide +kernel
private lemma r5_b7_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 109719880 258046918656 inner2Rg3 r5FreqC1).hi ≤ (41436583939872804079196476977733868) := by decide +kernel
private lemma r5_b7_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 109719880 258046918656 inner2Rg4 r5FreqC1).hi ≤ (100904981355761334494513565448075390) := by decide +kernel
private lemma r5_b7_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 109719880 258046918656 inner2Rg5 r5FreqC1).hi ≤ (26653072032163127181759321376017630) := by decide +kernel
private lemma r5_blk_7 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 7 inner2RadBlkDef) 11008 8 109719880 258046918656 r5FreqG).hi ≤ 21524800568231673676703705070901693251584 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_7 _ _ _ _ _ inner2RData_eq_7, r5FreqG_chunks]
  simp only [r5_fast_append]
  have hc0 := r5_rows_chunk_hi (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 r5FreqC0 (510087150292958906247090804430980068181) (-35109344983137442989077322162590741921705) (-339741800602088456765655328134347378684532) (291899886074521635275802027293535600978369) (-431301411631405820587788629619856006118257) (535228509532471353104631991070715168868520) r5_b7_g0_c0 r5_b7_g1_c0 r5_b7_g2_c0 r5_b7_g3_c0 r5_b7_g4_c0 r5_b7_g5_c0
  have hc1 := r5_rows_chunk_hi (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 r5FreqC1 (8083397775393007995613102261524) (1249579850048833663571406268799244) (9523391853153704622608986048341250) (41436583939872804079196476977733868) (100904981355761334494513565448075390) (26653072032163127181759321376017630) r5_b7_g0_c1 r5_b7_g1_c1 r5_b7_g2_c1 r5_b7_g3_c1 r5_b7_g4_c1 r5_b7_g5_c1
  omega

private lemma r5_b8_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 109719880 258046918656 inner2Rg0 r5FreqC0).hi ≤ (463487546512064605673357811708552774964) := by decide +kernel
private lemma r5_b8_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 109719880 258046918656 inner2Rg1 r5FreqC0).hi ≤ (-29114443344257729780253290067253326366697) := by decide +kernel
private lemma r5_b8_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 109719880 258046918656 inner2Rg2 r5FreqC0).hi ≤ (-266642194216119136455752585474949990020736) := by decide +kernel
private lemma r5_b8_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 109719880 258046918656 inner2Rg3 r5FreqC0).hi ≤ (236598637341465169970403483604120318919656) := by decide +kernel
private lemma r5_b8_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 109719880 258046918656 inner2Rg4 r5FreqC0).hi ≤ (-366145373265689043458117946788952837147363) := by decide +kernel
private lemma r5_b8_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 109719880 258046918656 inner2Rg5 r5FreqC0).hi ≤ (442000991259408786787914267313630555384863) := by decide +kernel
private lemma r5_b8_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 109719880 258046918656 inner2Rg0 r5FreqC1).hi ≤ (7370268903377643040826097595812) := by decide +kernel
private lemma r5_b8_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 109719880 258046918656 inner2Rg1 r5FreqC1).hi ≤ (1031078081440695742363733878688658) := by decide +kernel
private lemma r5_b8_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 109719880 258046918656 inner2Rg2 r5FreqC1).hi ≤ (7496000358159042082618274786569948) := by decide +kernel
private lemma r5_b8_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 109719880 258046918656 inner2Rg3 r5FreqC1).hi ≤ (31987302894792073296369446059398610) := by decide +kernel
private lemma r5_b8_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 109719880 258046918656 inner2Rg4 r5FreqC1).hi ≤ (81189399147828647986426635837655632) := by decide +kernel
private lemma r5_b8_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 109719880 258046918656 inner2Rg5 r5FreqC1).hi ≤ (21278798131433191864801196294385414) := by decide +kernel
private lemma r5_blk_8 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 8 inner2RadBlkDef) 11008 8 109719880 258046918656 r5FreqG).hi ≤ 17190920503158871433073218751609341739008 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_8 _ _ _ _ _ inner2RData_eq_8, r5FreqG_chunks]
  simp only [r5_fast_append]
  have hc0 := r5_rows_chunk_hi (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 r5FreqC0 (463487546512064605673357811708552774964) (-29114443344257729780253290067253326366697) (-266642194216119136455752585474949990020736) (236598637341465169970403483604120318919656) (-366145373265689043458117946788952837147363) (442000991259408786787914267313630555384863) r5_b8_g0_c0 r5_b8_g1_c0 r5_b8_g2_c0 r5_b8_g3_c0 r5_b8_g4_c0 r5_b8_g5_c0
  have hc1 := r5_rows_chunk_hi (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 r5FreqC1 (7370268903377643040826097595812) (1031078081440695742363733878688658) (7496000358159042082618274786569948) (31987302894792073296369446059398610) (81189399147828647986426635837655632) (21278798131433191864801196294385414) r5_b8_g0_c1 r5_b8_g1_c1 r5_b8_g2_c1 r5_b8_g3_c1 r5_b8_g4_c1 r5_b8_g5_c1
  omega

private lemma r5_b9_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 109719880 258046918656 inner2Rg0 r5FreqC0).hi ≤ (1189281671243523064326413370872083996322) := by decide +kernel
private lemma r5_b9_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 109719880 258046918656 inner2Rg1 r5FreqC0).hi ≤ (-67451936803406354690818775985617496868652) := by decide +kernel
private lemma r5_b9_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 109719880 258046918656 inner2Rg2 r5FreqC0).hi ≤ (-573713255826600682297063838088115746747937) := by decide +kernel
private lemma r5_b9_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 109719880 258046918656 inner2Rg3 r5FreqC0).hi ≤ (530583882453396438524170573700501743055708) := by decide +kernel
private lemma r5_b9_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 109719880 258046918656 inner2Rg4 r5FreqC0).hi ≤ (-871057875838006233589473287331314873327456) := by decide +kernel
private lemma r5_b9_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 109719880 258046918656 inner2Rg5 r5FreqC0).hi ≤ (1018305408260288813078398178562451046428375) := by decide +kernel
private lemma r5_b9_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 109719880 258046918656 inner2Rg0 r5FreqC1).hi ≤ (16235073921632006553034616131954) := by decide +kernel
private lemma r5_b9_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 109719880 258046918656 inner2Rg1 r5FreqC1).hi ≤ (2028360324608651861536120322451372) := by decide +kernel
private lemma r5_b9_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 109719880 258046918656 inner2Rg2 r5FreqC1).hi ≤ (13850046851788134090059050122884422) := by decide +kernel
private lemma r5_b9_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 109719880 258046918656 inner2Rg3 r5FreqC1).hi ≤ (57405259815502341193313286492936280) := by decide +kernel
private lemma r5_b9_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 109719880 258046918656 inner2Rg4 r5FreqC1).hi ≤ (154701750007044374895406606641544830) := by decide +kernel
private lemma r5_b9_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 109719880 258046918656 inner2Rg5 r5FreqC1).hi ≤ (40097338871246664495222116107171838) := by decide +kernel
private lemma r5_blk_9 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 9 inner2RadBlkDef) 11008 8 109719880 258046918656 r5FreqG).hi ≤ 37917820319465519572083646197838829846528 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_9 _ _ _ _ _ inner2RData_eq_9, r5FreqG_chunks]
  simp only [r5_fast_append]
  have hc0 := r5_rows_chunk_hi (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 r5FreqC0 (1189281671243523064326413370872083996322) (-67451936803406354690818775985617496868652) (-573713255826600682297063838088115746747937) (530583882453396438524170573700501743055708) (-871057875838006233589473287331314873327456) (1018305408260288813078398178562451046428375) r5_b9_g0_c0 r5_b9_g1_c0 r5_b9_g2_c0 r5_b9_g3_c0 r5_b9_g4_c0 r5_b9_g5_c0
  have hc1 := r5_rows_chunk_hi (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 r5FreqC1 (16235073921632006553034616131954) (2028360324608651861536120322451372) (13850046851788134090059050122884422) (57405259815502341193313286492936280) (154701750007044374895406606641544830) (40097338871246664495222116107171838) r5_b9_g0_c1 r5_b9_g1_c1 r5_b9_g2_c1 r5_b9_g3_c1 r5_b9_g4_c1 r5_b9_g5_c1
  omega

private lemma r5_b10_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 109719880 258046918656 inner2Rg0 r5FreqC0).hi ≤ (27823001833452230046017719548925397650) := by decide +kernel
private lemma r5_b10_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 109719880 258046918656 inner2Rg1 r5FreqC0).hi ≤ (-1488120721176043338969559101192858025137) := by decide +kernel
private lemma r5_b10_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 109719880 258046918656 inner2Rg2 r5FreqC0).hi ≤ (-12042257127026902126341350456474013672610) := by decide +kernel
private lemma r5_b10_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 109719880 258046918656 inner2Rg3 r5FreqC0).hi ≤ (11442663015466348952351990937258877676964) := by decide +kernel
private lemma r5_b10_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 109719880 258046918656 inner2Rg4 r5FreqC0).hi ≤ (-19513221260831329390033379135058622210342) := by decide +kernel
private lemma r5_b10_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 109719880 258046918656 inner2Rg5 r5FreqC0).hi ≤ (22381825153322122218245787042548717623485) := by decide +kernel
private lemma r5_b10_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 109719880 258046918656 inner2Rg0 r5FreqC1).hi ≤ (431793385164578051846089499866) := by decide +kernel
private lemma r5_b10_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 109719880 258046918656 inner2Rg1 r5FreqC1).hi ≤ (50439476993956650275886830240440) := by decide +kernel
private lemma r5_b10_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 109719880 258046918656 inner2Rg2 r5FreqC1).hi ≤ (329880066895887099790714823703104) := by decide +kernel
private lemma r5_b10_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 109719880 258046918656 inner2Rg3 r5FreqC1).hi ≤ (1336987236053833016439208587583932) := by decide +kernel
private lemma r5_b10_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 109719880 258046918656 inner2Rg4 r5FreqC1).hi ≤ (3767094146100070158448669123944528) := by decide +kernel
private lemma r5_b10_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 109719880 258046918656 inner2Rg5 r5FreqC1).hi ≤ (968527813079079171197302041220496) := by decide +kernel
private lemma r5_blk_10 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 10 inner2RadBlkDef) 11008 8 109719880 258046918656 r5FreqG).hi ≤ 809997393003908165941328935865152438272 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_10 _ _ _ _ _ inner2RData_eq_10, r5FreqG_chunks]
  simp only [r5_fast_append]
  have hc0 := r5_rows_chunk_hi (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 r5FreqC0 (27823001833452230046017719548925397650) (-1488120721176043338969559101192858025137) (-12042257127026902126341350456474013672610) (11442663015466348952351990937258877676964) (-19513221260831329390033379135058622210342) (22381825153322122218245787042548717623485) r5_b10_g0_c0 r5_b10_g1_c0 r5_b10_g2_c0 r5_b10_g3_c0 r5_b10_g4_c0 r5_b10_g5_c0
  have hc1 := r5_rows_chunk_hi (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 r5FreqC1 (431793385164578051846089499866) (50439476993956650275886830240440) (329880066895887099790714823703104) (1336987236053833016439208587583932) (3767094146100070158448669123944528) (968527813079079171197302041220496) r5_b10_g0_c1 r5_b10_g1_c1 r5_b10_g2_c1 r5_b10_g3_c1 r5_b10_g4_c1 r5_b10_g5_c1
  omega

private lemma r5_b11_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 109719880 258046918656 inner2Rg0 r5FreqC0).hi ≤ (1152728956022167416158241814045226729446) := by decide +kernel
private lemma r5_b11_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 109719880 258046918656 inner2Rg1 r5FreqC0).hi ≤ (-59131620545790841837729813778733968805091) := by decide +kernel
private lemma r5_b11_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 109719880 258046918656 inner2Rg2 r5FreqC0).hi ≤ (-459822691511784800020401407060592388427862) := by decide +kernel
private lemma r5_b11_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 109719880 258046918656 inner2Rg3 r5FreqC0).hi ≤ (445984859830318364362542753307399491645671) := by decide +kernel
private lemma r5_b11_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 109719880 258046918656 inner2Rg4 r5FreqC0).hi ≤ (-783480733632112523271518193889873365940288) := by decide +kernel
private lemma r5_b11_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 109719880 258046918656 inner2Rg5 r5FreqC0).hi ≤ (886632915423497769256652717968073429307329) := by decide +kernel
private lemma r5_b11_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 109719880 258046918656 inner2Rg0 r5FreqC1).hi ≤ (15435965637048599784779626682012) := by decide +kernel
private lemma r5_b11_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 109719880 258046918656 inner2Rg1 r5FreqC1).hi ≤ (1719696085085857185373635752225292) := by decide +kernel
private lemma r5_b11_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 109719880 258046918656 inner2Rg2 r5FreqC1).hi ≤ (10878440464823387528747977582059442) := by decide +kernel
private lemma r5_b11_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 109719880 258046918656 inner2Rg3 r5FreqC1).hi ≤ (43263735367830170968870252079250604) := by decide +kernel
private lemma r5_b11_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 109719880 258046918656 inner2Rg4 r5FreqC1).hi ≤ (126449945935624926085732959651365690) := by decide +kernel
private lemma r5_b11_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 109719880 258046918656 inner2Rg5 r5FreqC1).hi ≤ (32299034737509359282995382085339888) := by decide +kernel
private lemma r5_blk_11 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 11 inner2RadBlkDef) 11008 8 109719880 258046918656 r5FreqG).hi ≤ 31383866689141569455002872533365643280384 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_11 _ _ _ _ _ inner2RData_eq_11, r5FreqG_chunks]
  simp only [r5_fast_append]
  have hc0 := r5_rows_chunk_hi (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 r5FreqC0 (1152728956022167416158241814045226729446) (-59131620545790841837729813778733968805091) (-459822691511784800020401407060592388427862) (445984859830318364362542753307399491645671) (-783480733632112523271518193889873365940288) (886632915423497769256652717968073429307329) r5_b11_g0_c0 r5_b11_g1_c0 r5_b11_g2_c0 r5_b11_g3_c0 r5_b11_g4_c0 r5_b11_g5_c0
  have hc1 := r5_rows_chunk_hi (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 r5FreqC1 (15435965637048599784779626682012) (1719696085085857185373635752225292) (10878440464823387528747977582059442) (43263735367830170968870252079250604) (126449945935624926085732959651365690) (32299034737509359282995382085339888) r5_b11_g0_c1 r5_b11_g1_c1 r5_b11_g2_c1 r5_b11_g3_c1 r5_b11_g4_c1 r5_b11_g5_c1
  omega

private lemma r5_b12_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 109719880 258046918656 inner2Rg0 r5FreqC0).hi ≤ (224496612774299395175527950295308775625) := by decide +kernel
private lemma r5_b12_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 109719880 258046918656 inner2Rg1 r5FreqC0).hi ≤ (-11034624109891784609742524569760234232825) := by decide +kernel
private lemma r5_b12_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 109719880 258046918656 inner2Rg2 r5FreqC0).hi ≤ (-82048182881301224642008068653982380028419) := by decide +kernel
private lemma r5_b12_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 109719880 258046918656 inner2Rg3 r5FreqC0).hi ≤ (81396413188027484633226042160185852697878) := by decide +kernel
private lemma r5_b12_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 109719880 258046918656 inner2Rg4 r5FreqC0).hi ≤ (-147737643057076388461865877782990655540106) := by decide +kernel
private lemma r5_b12_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 109719880 258046918656 inner2Rg5 r5FreqC0).hi ≤ (164886718400459817211092839891799216948662) := by decide +kernel
private lemma r5_b12_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 109719880 258046918656 inner2Rg0 r5FreqC1).hi ≤ (3288080013671524921362030388700) := by decide +kernel
private lemma r5_b12_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 109719880 258046918656 inner2Rg1 r5FreqC1).hi ≤ (348352680679299840165183794199316) := by decide +kernel
private lemma r5_b12_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 109719880 258046918656 inner2Rg2 r5FreqC1).hi ≤ (2120164261012203690480488044980034) := by decide +kernel
private lemma r5_b12_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 109719880 258046918656 inner2Rg3 r5FreqC1).hi ≤ (8235128161744069121501916243251588) := by decide +kernel
private lemma r5_b12_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 109719880 258046918656 inner2Rg4 r5FreqC1).hi ≤ (25170224089752212778774519662260504) := by decide +kernel
private lemma r5_b12_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 109719880 258046918656 inner2Rg5 r5FreqC1).hi ≤ (6379366885454359714976986596794830) := by decide +kernel
private lemma r5_blk_12 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 12 inner2RadBlkDef) 11008 8 109719880 258046918656 r5FreqG).hi ≤ 5695697818543324947563967262738440257536 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_12 _ _ _ _ _ inner2RData_eq_12, r5FreqG_chunks]
  simp only [r5_fast_append]
  have hc0 := r5_rows_chunk_hi (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 r5FreqC0 (224496612774299395175527950295308775625) (-11034624109891784609742524569760234232825) (-82048182881301224642008068653982380028419) (81396413188027484633226042160185852697878) (-147737643057076388461865877782990655540106) (164886718400459817211092839891799216948662) r5_b12_g0_c0 r5_b12_g1_c0 r5_b12_g2_c0 r5_b12_g3_c0 r5_b12_g4_c0 r5_b12_g5_c0
  have hc1 := r5_rows_chunk_hi (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 r5FreqC1 (3288080013671524921362030388700) (348352680679299840165183794199316) (2120164261012203690480488044980034) (8235128161744069121501916243251588) (25170224089752212778774519662260504) (6379366885454359714976986596794830) r5_b12_g0_c1 r5_b12_g1_c1 r5_b12_g2_c1 r5_b12_g3_c1 r5_b12_g4_c1 r5_b12_g5_c1
  omega

lemma r5_blks_ok : ∀ i (hi : i < 13),
    (evalInner2RadBlockQuad2 (inner2RBlks.getD i inner2RadBlkDef) 11008 8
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
