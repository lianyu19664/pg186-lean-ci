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

private def r3FreqC0 : List (ℕ × List (List CBox2)) := r3FreqGA ++ r3FreqGB
private def r3FreqC1 : List (ℕ × List (List CBox2)) := r3FreqGC

private lemma r3FreqG_chunks : r3FreqG = r3FreqC0 ++ r3FreqC1 := by
  simp [r3FreqG, r3FreqC0 r3FreqC1, List.append_assoc]

private def inner2Rg0 : List (Fin 11) := [⟨0, by decide⟩]
private def inner2Rg1 : List (Fin 11) := [⟨1, by decide⟩]
private def inner2Rg2 : List (Fin 11) := [⟨2, by decide⟩]
private def inner2Rg3 : List (Fin 11) := [⟨3, by decide⟩]
private def inner2Rg4 : List (Fin 11) := [⟨4, by decide⟩]
private def inner2Rg5 : List (Fin 11) := [⟨5, by decide⟩, ⟨6, by decide⟩]
private def inner2Rg6 : List (Fin 11) := [⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩]
private lemma inner2Rg_eq : inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3 ++ inner2Rg4 ++ inner2Rg5 ++ inner2Rg6 = List.finRange 11 := by decide +kernel

private lemma r3_rows_chunk_hi (blk : Inner2RadBlk) (rData : List (List IBox × ℤ × ℤ))
    (fg : List (ℕ × List (List CBox2))) (h0 h1 h2 h3 h4 h5 h6 : ℤ)
    (b0 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 131663856 258046918656 inner2Rg0 fg).hi ≤ h0)
    (b1 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 131663856 258046918656 inner2Rg1 fg).hi ≤ h1)
    (b2 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 131663856 258046918656 inner2Rg2 fg).hi ≤ h2)
    (b3 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 131663856 258046918656 inner2Rg3 fg).hi ≤ h3)
    (b4 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 131663856 258046918656 inner2Rg4 fg).hi ≤ h4)
    (b5 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 131663856 258046918656 inner2Rg5 fg).hi ≤ h5)
    (b6 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 131663856 258046918656 inner2Rg6 fg).hi ≤ h6)
    : (evalInner2RadBlockQuad2FastWithRData blk rData 11008 16 131663856 258046918656 fg).hi ≤ h0 + h1 + h2 + h3 + h4 + h5 + h6 := by
  rw [← evalInner2RadBlockQuad2Rows_all, ← inner2Rg_eq]
  have a6 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 131663856 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3 ++ inner2Rg4 ++ inner2Rg5) inner2Rg6 fg
  have a5 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 131663856 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3 ++ inner2Rg4) inner2Rg5 fg
  have a4 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 131663856 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3) inner2Rg4 fg
  have a3 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 131663856 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2) inner2Rg3 fg
  have a2 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 131663856 258046918656 (inner2Rg0 ++ inner2Rg1) inner2Rg2 fg
  have a1 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 131663856 258046918656 inner2Rg0 inner2Rg1 fg
  omega

private lemma r3_fast_append (blk : Inner2RadBlk) (rData : List (List IBox × ℤ × ℤ))
    (xs ys : List (ℕ × List (List CBox2))) :
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 16 131663856 258046918656 (xs ++ ys)).hi =
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 16 131663856 258046918656 xs).hi +
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 16 131663856 258046918656 ys).hi := by
  rw [← evalInner2RadBlockQuad2Rows_all, ← evalInner2RadBlockQuad2Rows_all, ← evalInner2RadBlockQuad2Rows_all,
      evalInner2RadBlockQuad2Rows_freq_append]
  rfl

private lemma r3_b0_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 131663856 258046918656 inner2Rg0 r3FreqC0).hi ≤ (-95228606675507817109000924785934015820254) := by decide +kernel
private lemma r3_b0_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 131663856 258046918656 inner2Rg1 r3FreqC0).hi ≤ (-32660824957158088159085969105103997218738267) := by decide +kernel
private lemma r3_b0_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 131663856 258046918656 inner2Rg2 r3FreqC0).hi ≤ (-353880232286364866180838603950417909210854067) := by decide +kernel
private lemma r3_b0_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 131663856 258046918656 inner2Rg3 r3FreqC0).hi ≤ (355760415907805159028819715642691630148195629) := by decide +kernel
private lemma r3_b0_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 131663856 258046918656 inner2Rg4 r3FreqC0).hi ≤ (-117209211108147315399331191698586389895107372) := by decide +kernel
private lemma r3_b0_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 131663856 258046918656 inner2Rg5 r3FreqC0).hi ≤ (-398209600641177872010203345469541161077597543) := by decide +kernel
private lemma r3_b0_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 131663856 258046918656 inner2Rg6 r3FreqC0).hi ≤ (566801641074180764424448410805179818242183249) := by decide +kernel
private lemma r3_b0_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 131663856 258046918656 inner2Rg0 r3FreqC1).hi ≤ (752187948374953012709171088221052) := by decide +kernel
private lemma r3_b0_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 131663856 258046918656 inner2Rg1 r3FreqC1).hi ≤ (912571094967747865859707969900147108) := by decide +kernel
private lemma r3_b0_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 131663856 258046918656 inner2Rg2 r3FreqC1).hi ≤ (10407398506972724156370327753613773580) := by decide +kernel
private lemma r3_b0_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 131663856 258046918656 inner2Rg3 r3FreqC1).hi ≤ (25499798246465999243060291136125989458) := by decide +kernel
private lemma r3_b0_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 131663856 258046918656 inner2Rg4 r3FreqC1).hi ≤ (24861846746038569841818780852165365430) := by decide +kernel
private lemma r3_b0_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 131663856 258046918656 inner2Rg5 r3FreqC1).hi ≤ (47782549400839696721073810809706088260) := by decide +kernel
private lemma r3_b0_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 131663856 258046918656 inner2Rg6 r3FreqC1).hi ≤ (73336563408913569267162622684754476588) := by decide +kernel
private lemma r3_blk_0 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 0 inner2RadBlkDef) 11008 16 131663856 258046918656 r3FreqG).hi ≤ 20515925264561369193580707091358031573680128 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_0 _ _ _ _ _ inner2RData_eq_0, r3FreqG_chunks]
  simp only [r3_fast_append]
  have hc0 := r3_rows_chunk_hi (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 r3FreqC0 (-95228606675507817109000924785934015820254) (-32660824957158088159085969105103997218738267) (-353880232286364866180838603950417909210854067) (355760415907805159028819715642691630148195629) (-117209211108147315399331191698586389895107372) (-398209600641177872010203345469541161077597543) (566801641074180764424448410805179818242183249) r3_b0_g0_c0 r3_b0_g1_c0 r3_b0_g2_c0 r3_b0_g3_c0 r3_b0_g4_c0 r3_b0_g5_c0 r3_b0_g6_c0
  have hc1 := r3_rows_chunk_hi (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 r3FreqC1 (752187948374953012709171088221052) (912571094967747865859707969900147108) (10407398506972724156370327753613773580) (25499798246465999243060291136125989458) (24861846746038569841818780852165365430) (47782549400839696721073810809706088260) (73336563408913569267162622684754476588) r3_b0_g0_c1 r3_b0_g1_c1 r3_b0_g2_c1 r3_b0_g3_c1 r3_b0_g4_c1 r3_b0_g5_c1 r3_b0_g6_c1
  omega

private lemma r3_b1_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 131663856 258046918656 inner2Rg0 r3FreqC0).hi ≤ (-5001252545636259859319028983310120900542) := by decide +kernel
private lemma r3_b1_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 131663856 258046918656 inner2Rg1 r3FreqC0).hi ≤ (-14379132605106850581261514723890551071068347) := by decide +kernel
private lemma r3_b1_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 131663856 258046918656 inner2Rg2 r3FreqC0).hi ≤ (-150376565969156033740437695495968522363598975) := by decide +kernel
private lemma r3_b1_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 131663856 258046918656 inner2Rg3 r3FreqC0).hi ≤ (151460158810294716618139900900796126159179750) := by decide +kernel
private lemma r3_b1_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 131663856 258046918656 inner2Rg4 r3FreqC0).hi ≤ (-48651343691532177818550124246926416415629808) := by decide +kernel
private lemma r3_b1_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 131663856 258046918656 inner2Rg5 r3FreqC0).hi ≤ (-174520173989854013172452030565685704175203075) := by decide +kernel
private lemma r3_b1_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 131663856 258046918656 inner2Rg6 r3FreqC0).hi ≤ (245232769781213844227102615824279666448535456) := by decide +kernel
private lemma r3_b1_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 131663856 258046918656 inner2Rg0 r3FreqC1).hi ≤ (41781924774034032104995707526812) := by decide +kernel
private lemma r3_b1_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 131663856 258046918656 inner2Rg1 r3FreqC1).hi ≤ (420340157352470545024733286699221752) := by decide +kernel
private lemma r3_b1_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 131663856 258046918656 inner2Rg2 r3FreqC1).hi ≤ (4635536201141319655760623072087761966) := by decide +kernel
private lemma r3_b1_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 131663856 258046918656 inner2Rg3 r3FreqC1).hi ≤ (11375915527697037687992961109490724086) := by decide +kernel
private lemma r3_b1_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 131663856 258046918656 inner2Rg4 r3FreqC1).hi ≤ (10925747294101413296097562933475382708) := by decide +kernel
private lemma r3_b1_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 131663856 258046918656 inner2Rg5 r3FreqC1).hi ≤ (21348358406579430185408347464430448014) := by decide +kernel
private lemma r3_b1_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 131663856 258046918656 inner2Rg6 r3FreqC1).hi ≤ (33120984819291684561707418556323006394) := by decide +kernel
private lemma r3_blk_1 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 1 inner2RadBlkDef) 11008 16 131663856 258046918656 r3FreqG).hi ≤ 8764558137260642187386594811051825237590016 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_1 _ _ _ _ _ inner2RData_eq_1, r3FreqG_chunks]
  simp only [r3_fast_append]
  have hc0 := r3_rows_chunk_hi (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 r3FreqC0 (-5001252545636259859319028983310120900542) (-14379132605106850581261514723890551071068347) (-150376565969156033740437695495968522363598975) (151460158810294716618139900900796126159179750) (-48651343691532177818550124246926416415629808) (-174520173989854013172452030565685704175203075) (245232769781213844227102615824279666448535456) r3_b1_g0_c0 r3_b1_g1_c0 r3_b1_g2_c0 r3_b1_g3_c0 r3_b1_g4_c0 r3_b1_g5_c0 r3_b1_g6_c0
  have hc1 := r3_rows_chunk_hi (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 r3FreqC1 (41781924774034032104995707526812) (420340157352470545024733286699221752) (4635536201141319655760623072087761966) (11375915527697037687992961109490724086) (10925747294101413296097562933475382708) (21348358406579430185408347464430448014) (33120984819291684561707418556323006394) r3_b1_g0_c1 r3_b1_g1_c1 r3_b1_g2_c1 r3_b1_g3_c1 r3_b1_g4_c1 r3_b1_g5_c1 r3_b1_g6_c1
  omega

private lemma r3_b2_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 131663856 258046918656 inner2Rg0 r3FreqC0).hi ≤ (255056495809577810683374708839926910946555) := by decide +kernel
private lemma r3_b2_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 131663856 258046918656 inner2Rg1 r3FreqC0).hi ≤ (-71293417374784069422770343140709028163310925) := by decide +kernel
private lemma r3_b2_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 131663856 258046918656 inner2Rg2 r3FreqC0).hi ≤ (-703332841309445514984563202240595271975939813) := by decide +kernel
private lemma r3_b2_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 131663856 258046918656 inner2Rg3 r3FreqC0).hi ≤ (710674645305756919923360964747905665401015244) := by decide +kernel
private lemma r3_b2_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 131663856 258046918656 inner2Rg4 r3FreqC0).hi ≤ (-218248324198317196254408187418170649764943815) := by decide +kernel
private lemma r3_b2_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 131663856 258046918656 inner2Rg5 r3FreqC0).hi ≤ (-859982055707011071450061940311825325605725553) := by decide +kernel
private lemma r3_b2_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 131663856 258046918656 inner2Rg6 r3FreqC0).hi ≤ (1183294591371388437092969298065089850102723846) := by decide +kernel
private lemma r3_b2_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 131663856 258046918656 inner2Rg0 r3FreqC1).hi ≤ (1966439957444134667823469611053502) := by decide +kernel
private lemma r3_b2_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 131663856 258046918656 inner2Rg1 r3FreqC1).hi ≤ (1827626094502150093099450180831025562) := by decide +kernel
private lemma r3_b2_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 131663856 258046918656 inner2Rg2 r3FreqC1).hi ≤ (19056768383220333219736903164498888890) := by decide +kernel
private lemma r3_b2_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 131663856 258046918656 inner2Rg3 r3FreqC1).hi ≤ (46890055182640442636515482658201412818) := by decide +kernel
private lemma r3_b2_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 131663856 258046918656 inner2Rg4 r3FreqC1).hi ≤ (43814103680087570827258168756372185156) := by decide +kernel
private lemma r3_b2_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 131663856 258046918656 inner2Rg5 r3FreqC1).hi ≤ (88262175613640245965773593812599504184) := by decide +kernel
private lemma r3_b2_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 131663856 258046918656 inner2Rg6 r3FreqC1).hi ≤ (139474827664119669922036336172962216986) := by decide +kernel
private lemma r3_blk_2 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 2 inner2RadBlkDef) 11008 16 131663856 258046918656 r3FreqG).hi ≤ 41385887239180537195213763036809633126678528 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_2 _ _ _ _ _ inner2RData_eq_2, r3FreqG_chunks]
  simp only [r3_fast_append]
  have hc0 := r3_rows_chunk_hi (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 r3FreqC0 (255056495809577810683374708839926910946555) (-71293417374784069422770343140709028163310925) (-703332841309445514984563202240595271975939813) (710674645305756919923360964747905665401015244) (-218248324198317196254408187418170649764943815) (-859982055707011071450061940311825325605725553) (1183294591371388437092969298065089850102723846) r3_b2_g0_c0 r3_b2_g1_c0 r3_b2_g2_c0 r3_b2_g3_c0 r3_b2_g4_c0 r3_b2_g5_c0 r3_b2_g6_c0
  have hc1 := r3_rows_chunk_hi (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 r3FreqC1 (1966439957444134667823469611053502) (1827626094502150093099450180831025562) (19056768383220333219736903164498888890) (46890055182640442636515482658201412818) (43814103680087570827258168756372185156) (88262175613640245965773593812599504184) (139474827664119669922036336172962216986) r3_b2_g0_c1 r3_b2_g1_c1 r3_b2_g2_c1 r3_b2_g3_c1 r3_b2_g4_c1 r3_b2_g5_c1 r3_b2_g6_c1
  omega

private lemma r3_b3_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 131663856 258046918656 inner2Rg0 r3FreqC0).hi ≤ (147002000022040449410605860535536871093847) := by decide +kernel
private lemma r3_b3_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 131663856 258046918656 inner2Rg1 r3FreqC0).hi ≤ (-20389719358100149573675608304264932547824036) := by decide +kernel
private lemma r3_b3_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 131663856 258046918656 inner2Rg2 r3FreqC0).hi ≤ (-189690728000510402710649165827502949781118101) := by decide +kernel
private lemma r3_b3_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 131663856 258046918656 inner2Rg3 r3FreqC0).hi ≤ (192317918137279811112368275641157776781612598) := by decide +kernel
private lemma r3_b3_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 131663856 258046918656 inner2Rg4 r3FreqC0).hi ≤ (-56199812146658564869544413510882109935760781) := by decide +kernel
private lemma r3_b3_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 131663856 258046918656 inner2Rg5 r3FreqC0).hi ≤ (-244719216631964388132280081946803410348835215) := by decide +kernel
private lemma r3_b3_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 131663856 258046918656 inner2Rg6 r3FreqC0).hi ≤ (329808344978609233738187191653912562233958698) := by decide +kernel
private lemma r3_b3_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 131663856 258046918656 inner2Rg0 r3FreqC1).hi ≤ (1249527521743008353544799859608384) := by decide +kernel
private lemma r3_b3_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 131663856 258046918656 inner2Rg1 r3FreqC1).hi ≤ (591559599509165840745919047783864372) := by decide +kernel
private lemma r3_b3_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 131663856 258046918656 inner2Rg2 r3FreqC1).hi ≤ (5843597740486001474902130524533000776) := by decide +kernel
private lemma r3_b3_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 131663856 258046918656 inner2Rg3 r3FreqC1).hi ≤ (14415226584536412126941018378012899434) := by decide +kernel
private lemma r3_b3_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 131663856 258046918656 inner2Rg4 r3FreqC1).hi ≤ (13079797610172530242484522933112794336) := by decide +kernel
private lemma r3_b3_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 131663856 258046918656 inner2Rg5 r3FreqC1).hi ≤ (27228435798969570657950422551651772412) := by decide +kernel
private lemma r3_b3_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 131663856 258046918656 inner2Rg6 r3FreqC1).hi ≤ (43815316595798903507607112706957706338) := by decide +kernel
private lemma r3_blk_3 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 3 inner2RadBlkDef) 11008 16 131663856 258046918656 r3FreqG).hi ≤ 11278801521724552406584409441807399162740736 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_3 _ _ _ _ _ inner2RData_eq_3, r3FreqG_chunks]
  simp only [r3_fast_append]
  have hc0 := r3_rows_chunk_hi (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 r3FreqC0 (147002000022040449410605860535536871093847) (-20389719358100149573675608304264932547824036) (-189690728000510402710649165827502949781118101) (192317918137279811112368275641157776781612598) (-56199812146658564869544413510882109935760781) (-244719216631964388132280081946803410348835215) (329808344978609233738187191653912562233958698) r3_b3_g0_c0 r3_b3_g1_c0 r3_b3_g2_c0 r3_b3_g3_c0 r3_b3_g4_c0 r3_b3_g5_c0 r3_b3_g6_c0
  have hc1 := r3_rows_chunk_hi (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 r3FreqC1 (1249527521743008353544799859608384) (591559599509165840745919047783864372) (5843597740486001474902130524533000776) (14415226584536412126941018378012899434) (13079797610172530242484522933112794336) (27228435798969570657950422551651772412) (43815316595798903507607112706957706338) r3_b3_g0_c1 r3_b3_g1_c1 r3_b3_g2_c1 r3_b3_g3_c1 r3_b3_g4_c1 r3_b3_g5_c1 r3_b3_g6_c1
  omega

private lemma r3_b4_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 131663856 258046918656 inner2Rg0 r3FreqC0).hi ≤ (267127930196797905070961105214331740697375) := by decide +kernel
private lemma r3_b4_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 131663856 258046918656 inner2Rg1 r3FreqC0).hi ≤ (-29963473764481342410641207264457663797871382) := by decide +kernel
private lemma r3_b4_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 131663856 258046918656 inner2Rg2 r3FreqC0).hi ≤ (-270622302370611563924764885209891769375479260) := by decide +kernel
private lemma r3_b4_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 131663856 258046918656 inner2Rg3 r3FreqC0).hi ≤ (274851434791571651976637944321594756800586126) := by decide +kernel
private lemma r3_b4_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 131663856 258046918656 inner2Rg4 r3FreqC0).hi ≤ (-78187684338396784199651898102777208784035044) := by decide +kernel
private lemma r3_b4_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 131663856 258046918656 inner2Rg5 r3FreqC0).hi ≤ (-358913036112184203061078675213565589315513131) := by decide +kernel
private lemma r3_b4_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 131663856 258046918656 inner2Rg6 r3FreqC0).hi ≤ (478742779686623095776313868950069502360012282) := by decide +kernel
private lemma r3_b4_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 131663856 258046918656 inner2Rg0 r3FreqC1).hi ≤ (2286039044133750789503306773503198) := by decide +kernel
private lemma r3_b4_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 131663856 258046918656 inner2Rg1 r3FreqC1).hi ≤ (869370718792753110515901056420987452) := by decide +kernel
private lemma r3_b4_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 131663856 258046918656 inner2Rg2 r3FreqC1).hi ≤ (8354182965243368358868533281510062352) := by decide +kernel
private lemma r3_b4_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 131663856 258046918656 inner2Rg3 r3FreqC1).hi ≤ (20634960444835223740376733084785001090) := by decide +kernel
private lemma r3_b4_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 131663856 258046918656 inner2Rg4 r3FreqC1).hi ≤ (18420482895622482044326224014417035002) := by decide +kernel
private lemma r3_b4_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 131663856 258046918656 inner2Rg5 r3FreqC1).hi ≤ (39057022422111328759950004956955119968) := by decide +kernel
private lemma r3_b4_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 131663856 258046918656 inner2Rg6 r3FreqC1).hi ≤ (63443397768577902208619979316571567268) := by decide +kernel
private lemma r3_blk_4 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 4 inner2RadBlkDef) 11008 16 131663856 258046918656 r3FreqG).hi ≤ 16182059118985710152011706608424021416476672 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_4 _ _ _ _ _ inner2RData_eq_4, r3FreqG_chunks]
  simp only [r3_fast_append]
  have hc0 := r3_rows_chunk_hi (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 r3FreqC0 (267127930196797905070961105214331740697375) (-29963473764481342410641207264457663797871382) (-270622302370611563924764885209891769375479260) (274851434791571651976637944321594756800586126) (-78187684338396784199651898102777208784035044) (-358913036112184203061078675213565589315513131) (478742779686623095776313868950069502360012282) r3_b4_g0_c0 r3_b4_g1_c0 r3_b4_g2_c0 r3_b4_g3_c0 r3_b4_g4_c0 r3_b4_g5_c0 r3_b4_g6_c0
  have hc1 := r3_rows_chunk_hi (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 r3FreqC1 (2286039044133750789503306773503198) (869370718792753110515901056420987452) (8354182965243368358868533281510062352) (20634960444835223740376733084785001090) (18420482895622482044326224014417035002) (39057022422111328759950004956955119968) (63443397768577902208619979316571567268) r3_b4_g0_c1 r3_b4_g1_c1 r3_b4_g2_c1 r3_b4_g3_c1 r3_b4_g4_c1 r3_b4_g5_c1 r3_b4_g6_c1
  omega

private lemma r3_b5_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 131663856 258046918656 inner2Rg0 r3FreqC0).hi ≤ (1052536742776132925452687966827317436190007) := by decide +kernel
private lemma r3_b5_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 131663856 258046918656 inner2Rg1 r3FreqC0).hi ≤ (-85717958045980663397683036841552454023643861) := by decide +kernel
private lemma r3_b5_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 131663856 258046918656 inner2Rg2 r3FreqC0).hi ≤ (-726939874955238211780835750718819224931862443) := by decide +kernel
private lemma r3_b5_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 131663856 258046918656 inner2Rg3 r3FreqC0).hi ≤ (741136167697607806518613303330818661249436416) := by decide +kernel
private lemma r3_b5_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 131663856 258046918656 inner2Rg4 r3FreqC0).hi ≤ (-198248051289824819659683271287271417619471090) := by decide +kernel
private lemma r3_b5_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 131663856 258046918656 inner2Rg5 r3FreqC0).hi ≤ (-1023567323255406684139817341700561415096838310) := by decide +kernel
private lemma r3_b5_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 131663856 258046918656 inner2Rg6 r3FreqC0).hi ≤ (1336296263516175178896017745015346947478615013) := by decide +kernel
private lemma r3_b5_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 131663856 258046918656 inner2Rg0 r3FreqC1).hi ≤ (8257326071795847875655049217121922) := by decide +kernel
private lemma r3_b5_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 131663856 258046918656 inner2Rg1 r3FreqC1).hi ≤ (2234026745084972978305895730065179720) := by decide +kernel
private lemma r3_b5_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 131663856 258046918656 inner2Rg2 r3FreqC1).hi ≤ (20232218008801397730816299161604340248) := by decide +kernel
private lemma r3_b5_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 131663856 258046918656 inner2Rg3 r3FreqC1).hi ≤ (50109987248801779856480510844313057952) := by decide +kernel
private lemma r3_b5_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 131663856 258046918656 inner2Rg4 r3FreqC1).hi ≤ (43047368373564319365456838940149562412) := by decide +kernel
private lemma r3_b5_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 131663856 258046918656 inner2Rg5 r3FreqC1).hi ≤ (95332074940323259907598231553141883880) := by decide +kernel
private lemma r3_b5_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 131663856 258046918656 inner2Rg6 r3FreqC1).hi ≤ (158066234345625020543285247180720313922) := by decide +kernel
private lemma r3_blk_5 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 5 inner2RadBlkDef) 11008 16 131663856 258046918656 r3FreqG).hi ≤ 44031464091179469879150278394774831815983104 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_5 _ _ _ _ _ inner2RData_eq_5, r3FreqG_chunks]
  simp only [r3_fast_append]
  have hc0 := r3_rows_chunk_hi (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 r3FreqC0 (1052536742776132925452687966827317436190007) (-85717958045980663397683036841552454023643861) (-726939874955238211780835750718819224931862443) (741136167697607806518613303330818661249436416) (-198248051289824819659683271287271417619471090) (-1023567323255406684139817341700561415096838310) (1336296263516175178896017745015346947478615013) r3_b5_g0_c0 r3_b5_g1_c0 r3_b5_g2_c0 r3_b5_g3_c0 r3_b5_g4_c0 r3_b5_g5_c0 r3_b5_g6_c0
  have hc1 := r3_rows_chunk_hi (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 r3FreqC1 (8257326071795847875655049217121922) (2234026745084972978305895730065179720) (20232218008801397730816299161604340248) (50109987248801779856480510844313057952) (43047368373564319365456838940149562412) (95332074940323259907598231553141883880) (158066234345625020543285247180720313922) r3_b5_g0_c1 r3_b5_g1_c1 r3_b5_g2_c1 r3_b5_g3_c1 r3_b5_g4_c1 r3_b5_g5_c1 r3_b5_g6_c1
  omega

private lemma r3_b6_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 131663856 258046918656 inner2Rg0 r3FreqC0).hi ≤ (2098553045888856284809417235635775138304882) := by decide +kernel
private lemma r3_b6_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 131663856 258046918656 inner2Rg1 r3FreqC0).hi ≤ (-122998028631128658110615522081787739413443048) := by decide +kernel
private lemma r3_b6_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 131663856 258046918656 inner2Rg2 r3FreqC0).hi ≤ (-941982830662795287158142878167919433300170779) := by decide +kernel
private lemma r3_b6_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 131663856 258046918656 inner2Rg3 r3FreqC0).hi ≤ (966672116920571208858611223062669654775539461) := by decide +kernel
private lemma r3_b6_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 131663856 258046918656 inner2Rg4 r3FreqC0).hi ≤ (-230649400373036185977092892234955461934000781) := by decide +kernel
private lemma r3_b6_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 131663856 258046918656 inner2Rg5 r3FreqC0).hi ≤ (-1465091610587499020209564929576187474267852248) := by decide +kernel
private lemma r3_b6_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 131663856 258046918656 inner2Rg6 r3FreqC0).hi ≤ (1850330697220683113519841366582794853900235255) := by decide +kernel
private lemma r3_b6_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 131663856 258046918656 inner2Rg0 r3FreqC1).hi ≤ (15549265081193285332965754037965950) := by decide +kernel
private lemma r3_b6_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 131663856 258046918656 inner2Rg1 r3FreqC1).hi ≤ (2942473777405258845511523162616140280) := by decide +kernel
private lemma r3_b6_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 131663856 258046918656 inner2Rg2 r3FreqC1).hi ≤ (24238951788917453091971337752750359832) := by decide +kernel
private lemma r3_b6_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 131663856 258046918656 inner2Rg3 r3FreqC1).hi ≤ (60288493736835786427769981771845713972) := by decide +kernel
private lemma r3_b6_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 131663856 258046918656 inner2Rg4 r3FreqC1).hi ≤ (48214760785745275262607381331808663664) := by decide +kernel
private lemma r3_b6_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 131663856 258046918656 inner2Rg5 r3FreqC1).hi ≤ (115871456594698047332161227797991528722) := by decide +kernel
private lemma r3_b6_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 131663856 258046918656 inner2Rg6 r3FreqC1).hi ≤ (198672541059868440568896965749172136768) := by decide +kernel
private lemma r3_blk_6 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 6 inner2RadBlkDef) 11008 16 131663856 258046918656 r3FreqG).hi ≤ 58405822385403548263106295893903907510812672 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_6 _ _ _ _ _ inner2RData_eq_6, r3FreqG_chunks]
  simp only [r3_fast_append]
  have hc0 := r3_rows_chunk_hi (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 r3FreqC0 (2098553045888856284809417235635775138304882) (-122998028631128658110615522081787739413443048) (-941982830662795287158142878167919433300170779) (966672116920571208858611223062669654775539461) (-230649400373036185977092892234955461934000781) (-1465091610587499020209564929576187474267852248) (1850330697220683113519841366582794853900235255) r3_b6_g0_c0 r3_b6_g1_c0 r3_b6_g2_c0 r3_b6_g3_c0 r3_b6_g4_c0 r3_b6_g5_c0 r3_b6_g6_c0
  have hc1 := r3_rows_chunk_hi (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 r3FreqC1 (15549265081193285332965754037965950) (2942473777405258845511523162616140280) (24238951788917453091971337752750359832) (60288493736835786427769981771845713972) (48214760785745275262607381331808663664) (115871456594698047332161227797991528722) (198672541059868440568896965749172136768) r3_b6_g0_c1 r3_b6_g1_c1 r3_b6_g2_c1 r3_b6_g3_c1 r3_b6_g4_c1 r3_b6_g5_c1 r3_b6_g6_c1
  omega

private lemma r3_b7_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 131663856 258046918656 inner2Rg0 r3FreqC0).hi ≤ (1456909907514695554276727672186538578517867) := by decide +kernel
private lemma r3_b7_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 131663856 258046918656 inner2Rg1 r3FreqC0).hi ≤ (-71036519181973758453939917653920930109754066) := by decide +kernel
private lemma r3_b7_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 131663856 258046918656 inner2Rg2 r3FreqC0).hi ≤ (-499495501092351674608051104708503354588172510) := by decide +kernel
private lemma r3_b7_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 131663856 258046918656 inner2Rg3 r3FreqC0).hi ≤ (515554463801307674347591919638567628278519602) := by decide +kernel
private lemma r3_b7_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 131663856 258046918656 inner2Rg4 r3FreqC0).hi ≤ (-109908545342615846773038252735966290486893943) := by decide +kernel
private lemma r3_b7_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 131663856 258046918656 inner2Rg5 r3FreqC0).hi ≤ (-846083193019133608534301065337151052645515769) := by decide +kernel
private lemma r3_b7_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 131663856 258046918656 inner2Rg6 r3FreqC0).hi ≤ (1041158553983126689129493914231886910628397442) := by decide +kernel
private lemma r3_b7_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 131663856 258046918656 inner2Rg0 r3FreqC1).hi ≤ (12582332834590291736124666772713188) := by decide +kernel
private lemma r3_b7_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 131663856 258046918656 inner2Rg1 r3FreqC1).hi ≤ (1944687727896331922923610592482590420) := by decide +kernel
private lemma r3_b7_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 131663856 258046918656 inner2Rg2 r3FreqC1).hi ≤ (14819958883646286539295681995837589584) := by decide +kernel
private lemma r3_b7_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 131663856 258046918656 inner2Rg3 r3FreqC1).hi ≤ (36984065166324464181196853296418555516) := by decide +kernel
private lemma r3_b7_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 131663856 258046918656 inner2Rg4 r3FreqC1).hi ≤ (27496232635868571473393476281447379050) := by decide +kernel
private lemma r3_b7_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 131663856 258046918656 inner2Rg5 r3FreqC1).hi ≤ (71817697783216947159279348738711005476) := by decide +kernel
private lemma r3_b7_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 131663856 258046918656 inner2Rg6 r3FreqC1).hi ≤ (126689449181310314717811982775199209960) := by decide +kernel
private lemma r3_blk_7 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 7 inner2RadBlkDef) 11008 16 131663856 258046918656 r3FreqG).hi ≤ 31660565578199944977886313516807922135334912 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_7 _ _ _ _ _ inner2RData_eq_7, r3FreqG_chunks]
  simp only [r3_fast_append]
  have hc0 := r3_rows_chunk_hi (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 r3FreqC0 (1456909907514695554276727672186538578517867) (-71036519181973758453939917653920930109754066) (-499495501092351674608051104708503354588172510) (515554463801307674347591919638567628278519602) (-109908545342615846773038252735966290486893943) (-846083193019133608534301065337151052645515769) (1041158553983126689129493914231886910628397442) r3_b7_g0_c0 r3_b7_g1_c0 r3_b7_g2_c0 r3_b7_g3_c0 r3_b7_g4_c0 r3_b7_g5_c0 r3_b7_g6_c0
  have hc1 := r3_rows_chunk_hi (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 r3FreqC1 (12582332834590291736124666772713188) (1944687727896331922923610592482590420) (14819958883646286539295681995837589584) (36984065166324464181196853296418555516) (27496232635868571473393476281447379050) (71817697783216947159279348738711005476) (126689449181310314717811982775199209960) r3_b7_g0_c1 r3_b7_g1_c1 r3_b7_g2_c1 r3_b7_g3_c1 r3_b7_g4_c1 r3_b7_g5_c1 r3_b7_g6_c1
  omega

private lemma r3_b8_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 131663856 258046918656 inner2Rg0 r3FreqC0).hi ≤ (1281284295270229324319140658933464638260977) := by decide +kernel
private lemma r3_b8_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 131663856 258046918656 inner2Rg1 r3FreqC0).hi ≤ (-57285402065833363591600125353331448741199728) := by decide +kernel
private lemma r3_b8_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 131663856 258046918656 inner2Rg2 r3FreqC0).hi ≤ (-382478301786772048786445172721243178374597279) := by decide +kernel
private lemma r3_b8_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 131663856 258046918656 inner2Rg3 r3FreqC0).hi ≤ (396203014300917535821791475653499148593028402) := by decide +kernel
private lemma r3_b8_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 131663856 258046918656 inner2Rg4 r3FreqC0).hi ≤ (-78199891855073084288320042281719536616695489) := by decide +kernel
private lemma r3_b8_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 131663856 258046918656 inner2Rg5 r3FreqC0).hi ≤ (-682829228453731506936573873277422682469139974) := by decide +kernel
private lemma r3_b8_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 131663856 258046918656 inner2Rg6 r3FreqC0).hi ≤ (827896251189360884769303339333206271247654904) := by decide +kernel
private lemma r3_b8_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 131663856 258046918656 inner2Rg0 r3FreqC1).hi ≤ (11634588107559675946361474834797046) := by decide +kernel
private lemma r3_b8_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 131663856 258046918656 inner2Rg1 r3FreqC1).hi ≤ (1627512971057198801161858454199989500) := by decide +kernel
private lemma r3_b8_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 131663856 258046918656 inner2Rg2 r3FreqC1).hi ≤ (11831635775631962615765908010426980054) := by decide +kernel
private lemma r3_b8_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 131663856 258046918656 inner2Rg3 r3FreqC1).hi ≤ (29583419582319992273402181620478605702) := by decide +kernel
private lemma r3_b8_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 131663856 258046918656 inner2Rg4 r3FreqC1).hi ≤ (20904224796271775720913956844609828246) := by decide +kernel
private lemma r3_b8_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 131663856 258046918656 inner2Rg5 r3FreqC1).hi ≤ (57866420535873031980727644357775558322) := by decide +kernel
private lemma r3_b8_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 131663856 258046918656 inner2Rg6 r3FreqC1).hi ≤ (103871592402547155200383154117940287574) := by decide +kernel
private lemma r3_blk_8 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 8 inner2RadBlkDef) 11008 16 131663856 258046918656 r3FreqG).hi ≤ 24598955594506877459677247199037747261079552 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_8 _ _ _ _ _ inner2RData_eq_8, r3FreqG_chunks]
  simp only [r3_fast_append]
  have hc0 := r3_rows_chunk_hi (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 r3FreqC0 (1281284295270229324319140658933464638260977) (-57285402065833363591600125353331448741199728) (-382478301786772048786445172721243178374597279) (396203014300917535821791475653499148593028402) (-78199891855073084288320042281719536616695489) (-682829228453731506936573873277422682469139974) (827896251189360884769303339333206271247654904) r3_b8_g0_c0 r3_b8_g1_c0 r3_b8_g2_c0 r3_b8_g3_c0 r3_b8_g4_c0 r3_b8_g5_c0 r3_b8_g6_c0
  have hc1 := r3_rows_chunk_hi (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 r3FreqC1 (11634588107559675946361474834797046) (1627512971057198801161858454199989500) (11831635775631962615765908010426980054) (29583419582319992273402181620478605702) (20904224796271775720913956844609828246) (57866420535873031980727644357775558322) (103871592402547155200383154117940287574) r3_b8_g0_c1 r3_b8_g1_c1 r3_b8_g2_c1 r3_b8_g3_c1 r3_b8_g4_c1 r3_b8_g5_c1 r3_b8_g6_c1
  omega

private lemma r3_b9_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 131663856 258046918656 inner2Rg0 r3FreqC0).hi ≤ (3149716102699084251205937709367389599855778) := by decide +kernel
private lemma r3_b9_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 131663856 258046918656 inner2Rg1 r3FreqC0).hi ≤ (-128029692088510401337697595075868730508370115) := by decide +kernel
private lemma r3_b9_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 131663856 258046918656 inner2Rg2 r3FreqC0).hi ≤ (-797582328289116427968405071245262791276517369) := by decide +kernel
private lemma r3_b9_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 131663856 258046918656 inner2Rg3 r3FreqC0).hi ≤ (830294380170095413161323927687272112096084523) := by decide +kernel
private lemma r3_b9_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 131663856 258046918656 inner2Rg4 r3FreqC0).hi ≤ (-146037018820846876729521889255559635949159447) := by decide +kernel
private lemma r3_b9_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 131663856 258046918656 inner2Rg5 r3FreqC0).hi ≤ (-1528917344224153321676751615536792415163594238) := by decide +kernel
private lemma r3_b9_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 131663856 258046918656 inner2Rg6 r3FreqC0).hi ≤ (1819480794443247610987353422618667878362774528) := by decide +kernel
private lemma r3_b9_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 131663856 258046918656 inner2Rg0 r3FreqC1).hi ≤ (26116309778184685254651731369245876) := by decide +kernel
private lemma r3_b9_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 131663856 258046918656 inner2Rg1 r3FreqC1).hi ≤ (3262052337291713307016479359539153402) := by decide +kernel
private lemma r3_b9_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 131663856 258046918656 inner2Rg2 r3FreqC1).hi ≤ (22270048985310301988058472982753455322) := by decide +kernel
private lemma r3_b9_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 131663856 258046918656 inner2Rg3 r3FreqC1).hi ≤ (55818276064298365010822965027853453028) := by decide +kernel
private lemma r3_b9_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 131663856 258046918656 inner2Rg4 r3FreqC1).hi ≤ (36473950944533074087978095501583013200) := by decide +kernel
private lemma r3_b9_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 131663856 258046918656 inner2Rg5 r3FreqC1).hi ≤ (110390824355517193439375604785727117744) := by decide +kernel
private lemma r3_b9_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 131663856 258046918656 inner2Rg6 r3FreqC1).hi ≤ (202859813674034667624602253829089189282) := by decide +kernel
private lemma r3_blk_9 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 9 inner2RadBlkDef) 11008 16 131663856 258046918656 r3FreqG).hi ≤ 52382456040382276430741116172486370656256000 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_9 _ _ _ _ _ inner2RData_eq_9, r3FreqG_chunks]
  simp only [r3_fast_append]
  have hc0 := r3_rows_chunk_hi (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 r3FreqC0 (3149716102699084251205937709367389599855778) (-128029692088510401337697595075868730508370115) (-797582328289116427968405071245262791276517369) (830294380170095413161323927687272112096084523) (-146037018820846876729521889255559635949159447) (-1528917344224153321676751615536792415163594238) (1819480794443247610987353422618667878362774528) r3_b9_g0_c0 r3_b9_g1_c0 r3_b9_g2_c0 r3_b9_g3_c0 r3_b9_g4_c0 r3_b9_g5_c0 r3_b9_g6_c0
  have hc1 := r3_rows_chunk_hi (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 r3FreqC1 (26116309778184685254651731369245876) (3262052337291713307016479359539153402) (22270048985310301988058472982753455322) (55818276064298365010822965027853453028) (36473950944533074087978095501583013200) (110390824355517193439375604785727117744) (202859813674034667624602253829089189282) r3_b9_g0_c1 r3_b9_g1_c1 r3_b9_g2_c1 r3_b9_g3_c1 r3_b9_g4_c1 r3_b9_g5_c1 r3_b9_g6_c1
  omega

private lemma r3_b10_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 131663856 258046918656 inner2Rg0 r3FreqC0).hi ≤ (71722132593604250260222107410247839558971) := by decide +kernel
private lemma r3_b10_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 131663856 258046918656 inner2Rg1 r3FreqC0).hi ≤ (-2759600807942784301745524690502162021459494) := by decide +kernel
private lemma r3_b10_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 131663856 258046918656 inner2Rg2 r3FreqC0).hi ≤ (-16398336705385606880944333519130357924544857) := by decide +kernel
private lemma r3_b10_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 131663856 258046918656 inner2Rg3 r3FreqC0).hi ≤ (17130091244201581485360387671293571903902428) := by decide +kernel
private lemma r3_b10_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 131663856 258046918656 inner2Rg4 r3FreqC0).hi ≤ (-2756829549358524818292550303974757901161845) := by decide +kernel
private lemma r3_b10_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 131663856 258046918656 inner2Rg5 r3FreqC0).hi ≤ (-33006743985996125794602705345707357053710723) := by decide +kernel
private lemma r3_b10_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 131663856 258046918656 inner2Rg6 r3FreqC0).hi ≤ (38812633185491043928271876853803928714614839) := by decide +kernel
private lemma r3_b10_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 131663856 258046918656 inner2Rg0 r3FreqC1).hi ≤ (703308578433378961521273551781858) := by decide +kernel
private lemma r3_b10_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 131663856 258046918656 inner2Rg1 r3FreqC1).hi ≤ (82156221743080180439195183454598226) := by decide +kernel
private lemma r3_b10_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 131663856 258046918656 inner2Rg2 r3FreqC1).hi ≤ (537311241023965783465860122124338688) := by decide +kernel
private lemma r3_b10_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 131663856 258046918656 inner2Rg3 r3FreqC1).hi ≤ (1348881581272867583498797964857277638) := by decide +kernel
private lemma r3_b10_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 131663856 258046918656 inner2Rg4 r3FreqC1).hi ≤ (828813632886938729488400472447389704) := by decide +kernel
private lemma r3_b10_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 131663856 258046918656 inner2Rg5 r3FreqC1).hi ≤ (2689817414416033533643651291244031734) := by decide +kernel
private lemma r3_b10_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 131663856 258046918656 inner2Rg6 r3FreqC1).hi ≤ (5023601054011402646997427062690407622) := by decide +kernel
private lemma r3_blk_10 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 10 inner2RadBlkDef) 11008 16 131663856 258046918656 r3FreqG).hi ≤ 1093437965836666258973228506009016251449344 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_10 _ _ _ _ _ inner2RData_eq_10, r3FreqG_chunks]
  simp only [r3_fast_append]
  have hc0 := r3_rows_chunk_hi (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 r3FreqC0 (71722132593604250260222107410247839558971) (-2759600807942784301745524690502162021459494) (-16398336705385606880944333519130357924544857) (17130091244201581485360387671293571903902428) (-2756829549358524818292550303974757901161845) (-33006743985996125794602705345707357053710723) (38812633185491043928271876853803928714614839) r3_b10_g0_c0 r3_b10_g1_c0 r3_b10_g2_c0 r3_b10_g3_c0 r3_b10_g4_c0 r3_b10_g5_c0 r3_b10_g6_c0
  have hc1 := r3_rows_chunk_hi (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 r3FreqC1 (703308578433378961521273551781858) (82156221743080180439195183454598226) (537311241023965783465860122124338688) (1348881581272867583498797964857277638) (828813632886938729488400472447389704) (2689817414416033533643651291244031734) (5023601054011402646997427062690407622) r3_b10_g0_c1 r3_b10_g1_c1 r3_b10_g2_c1 r3_b10_g3_c1 r3_b10_g4_c1 r3_b10_g5_c1 r3_b10_g6_c1
  omega

private lemma r3_b11_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 131663856 258046918656 inner2Rg0 r3FreqC0).hi ≤ (2907836435784944673955222031558540166089328) := by decide +kernel
private lemma r3_b11_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 131663856 258046918656 inner2Rg1 r3FreqC0).hi ≤ (-107699151256241522335162113997510194032328997) := by decide +kernel
private lemma r3_b11_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 131663856 258046918656 inner2Rg2 r3FreqC0).hi ≤ (-616520653602233569138256251694136751637626834) := by decide +kernel
private lemma r3_b11_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 131663856 258046918656 inner2Rg3 r3FreqC0).hi ≤ (645805757476459282466170599786747015727610553) := by decide +kernel
private lemma r3_b11_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 131663856 258046918656 inner2Rg4 r3FreqC0).hi ≤ (-96318502024349508540011337270280371109502972) := by decide +kernel
private lemma r3_b11_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 131663856 258046918656 inner2Rg5 r3FreqC0).hi ≤ (-1290108287225995733333827138478705134595919898) := by decide +kernel
private lemma r3_b11_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 131663856 258046918656 inner2Rg6 r3FreqC0).hi ≤ (1503544695945370080690355124445609417429400904) := by decide +kernel
private lemma r3_b11_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 131663856 258046918656 inner2Rg0 r3FreqC1).hi ≤ (25394811932458837187953299601312630) := by decide +kernel
private lemma r3_b11_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 131663856 258046918656 inner2Rg1 r3FreqC1).hi ≤ (2828658028112307759677561186287656974) := by decide +kernel
private lemma r3_b11_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 131663856 258046918656 inner2Rg2 r3FreqC1).hi ≤ (17891639449401061324572588664437311864) := by decide +kernel
private lemma r3_b11_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 131663856 258046918656 inner2Rg3 r3FreqC1).hi ≤ (44967625621301068262832512641219562088) := by decide +kernel
private lemma r3_b11_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 131663856 258046918656 inner2Rg4 r3FreqC1).hi ≤ (26183287975802817110339438803675612488) := by decide +kernel
private lemma r3_b11_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 131663856 258046918656 inner2Rg5 r3FreqC1).hi ≤ (90302397770508486406811656351462995132) := by decide +kernel
private lemma r3_b11_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 131663856 258046918656 inner2Rg6 r3FreqC1).hi ≤ (170804347665323191336872228796131748686) := by decide +kernel
private lemma r3_blk_11 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 11 inner2RadBlkDef) 11008 16 131663856 258046918656 r3FreqG).hi ≤ 41630801846690230292405057912332649251209216 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_11 _ _ _ _ _ inner2RData_eq_11, r3FreqG_chunks]
  simp only [r3_fast_append]
  have hc0 := r3_rows_chunk_hi (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 r3FreqC0 (2907836435784944673955222031558540166089328) (-107699151256241522335162113997510194032328997) (-616520653602233569138256251694136751637626834) (645805757476459282466170599786747015727610553) (-96318502024349508540011337270280371109502972) (-1290108287225995733333827138478705134595919898) (1503544695945370080690355124445609417429400904) r3_b11_g0_c0 r3_b11_g1_c0 r3_b11_g2_c0 r3_b11_g3_c0 r3_b11_g4_c0 r3_b11_g5_c0 r3_b11_g6_c0
  have hc1 := r3_rows_chunk_hi (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 r3FreqC1 (25394811932458837187953299601312630) (2828658028112307759677561186287656974) (17891639449401061324572588664437311864) (44967625621301068262832512641219562088) (26183287975802817110339438803675612488) (90302397770508486406811656351462995132) (170804347665323191336872228796131748686) r3_b11_g0_c1 r3_b11_g1_c1 r3_b11_g2_c1 r3_b11_g3_c1 r3_b11_g4_c1 r3_b11_g5_c1 r3_b11_g6_c1
  omega

private lemma r3_b12_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 131663856 258046918656 inner2Rg0 r3FreqC0).hi ≤ (553317530278400050367806052467947417971623) := by decide +kernel
private lemma r3_b12_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 131663856 258046918656 inner2Rg1 r3FreqC0).hi ≤ (-19706387709938507413453415678231280668463843) := by decide +kernel
private lemma r3_b12_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 131663856 258046918656 inner2Rg2 r3FreqC0).hi ≤ (-108121691647425901030608682533532848094976701) := by decide +kernel
private lemma r3_b12_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 131663856 258046918656 inner2Rg3 r3FreqC0).hi ≤ (113618398366674288553278910553496796806312135) := by decide +kernel
private lemma r3_b12_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 131663856 258046918656 inner2Rg4 r3FreqC0).hi ≤ (-15404966522229023658684702642171390655514329) := by decide +kernel
private lemma r3_b12_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 131663856 258046918656 inner2Rg5 r3FreqC0).hi ≤ (-236489432903251400289107942531944048203208756) := by decide +kernel
private lemma r3_b12_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 131663856 258046918656 inner2Rg6 r3FreqC0).hi ≤ (272957615127855274924628979807349680162956598) := by decide +kernel
private lemma r3_b12_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 131663856 258046918656 inner2Rg0 r3FreqC1).hi ≤ (5469140967983095655859923359029114) := by decide +kernel
private lemma r3_b12_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 131663856 258046918656 inner2Rg1 r3FreqC1).hi ≤ (579420933076919420081592595847257084) := by decide +kernel
private lemma r3_b12_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 131663856 258046918656 inner2Rg2 r3FreqC1).hi ≤ (3526494074644158187630897310895447272) := by decide +kernel
private lemma r3_b12_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 131663856 258046918656 inner2Rg3 r3FreqC1).hi ≤ (8874738427313999372204873806910899618) := by decide +kernel
private lemma r3_b12_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 131663856 258046918656 inner2Rg4 r3FreqC1).hi ≤ (4822819040090436384593008385254858496) := by decide +kernel
private lemma r3_b12_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 131663856 258046918656 inner2Rg5 r3FreqC1).hi ≤ (17975120391121559211018081748356697430) := by decide +kernel
private lemma r3_b12_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 131663856 258046918656 inner2Rg6 r3FreqC1).hi ≤ (34501769705874784068272925225544367322) := by decide +kernel
private lemma r3_blk_12 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 12 inner2RadBlkDef) 11008 16 131663856 258046918656 r3FreqG).hi ≤ 7410264588473267683956176415590960336994304 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_12 _ _ _ _ _ inner2RData_eq_12, r3FreqG_chunks]
  simp only [r3_fast_append]
  have hc0 := r3_rows_chunk_hi (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 r3FreqC0 (553317530278400050367806052467947417971623) (-19706387709938507413453415678231280668463843) (-108121691647425901030608682533532848094976701) (113618398366674288553278910553496796806312135) (-15404966522229023658684702642171390655514329) (-236489432903251400289107942531944048203208756) (272957615127855274924628979807349680162956598) r3_b12_g0_c0 r3_b12_g1_c0 r3_b12_g2_c0 r3_b12_g3_c0 r3_b12_g4_c0 r3_b12_g5_c0 r3_b12_g6_c0
  have hc1 := r3_rows_chunk_hi (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 r3FreqC1 (5469140967983095655859923359029114) (579420933076919420081592595847257084) (3526494074644158187630897310895447272) (8874738427313999372204873806910899618) (4822819040090436384593008385254858496) (17975120391121559211018081748356697430) (34501769705874784068272925225544367322) r3_b12_g0_c1 r3_b12_g1_c1 r3_b12_g2_c1 r3_b12_g3_c1 r3_b12_g4_c1 r3_b12_g5_c1 r3_b12_g6_c1
  omega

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
