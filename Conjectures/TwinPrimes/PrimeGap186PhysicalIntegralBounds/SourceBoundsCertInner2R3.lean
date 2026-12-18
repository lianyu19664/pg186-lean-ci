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
private def inner2Rg3 : List (Fin 11) := [⟨3, by decide⟩, ⟨4, by decide⟩]
private def inner2Rg4 : List (Fin 11) := [⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]
private def inner2Rg5 : List (Fin 11) := [⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩]
private lemma inner2Rg_eq : inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3 ++ inner2Rg4 ++ inner2Rg5 = List.finRange 11 := by decide +kernel

private lemma r3_rows_chunk_hi (blk : Inner2RadBlk) (rData : List (List IBox × ℤ × ℤ))
    (fg : List (ℕ × List (List CBox2))) (h0 h1 h2 h3 h4 h5 : ℤ)
    (b0 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 131663856 258046918656 inner2Rg0 fg).hi ≤ h0)
    (b1 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 131663856 258046918656 inner2Rg1 fg).hi ≤ h1)
    (b2 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 131663856 258046918656 inner2Rg2 fg).hi ≤ h2)
    (b3 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 131663856 258046918656 inner2Rg3 fg).hi ≤ h3)
    (b4 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 131663856 258046918656 inner2Rg4 fg).hi ≤ h4)
    (b5 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 131663856 258046918656 inner2Rg5 fg).hi ≤ h5)
    : (evalInner2RadBlockQuad2FastWithRData blk rData 11008 8 131663856 258046918656 fg).hi ≤ h0 + h1 + h2 + h3 + h4 + h5 := by
  rw [← evalInner2RadBlockQuad2Rows_all, ← inner2Rg_eq]
  have a5 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 131663856 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3 ++ inner2Rg4) inner2Rg5 fg
  have a4 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 131663856 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3) inner2Rg4 fg
  have a3 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 131663856 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2) inner2Rg3 fg
  have a2 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 131663856 258046918656 (inner2Rg0 ++ inner2Rg1) inner2Rg2 fg
  have a1 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 131663856 258046918656 inner2Rg0 inner2Rg1 fg
  omega

private lemma r3_fast_append (blk : Inner2RadBlk) (rData : List (List IBox × ℤ × ℤ))
    (xs ys : List (ℕ × List (List CBox2))) :
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 8 131663856 258046918656 (xs ++ ys)).hi =
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 8 131663856 258046918656 xs).hi +
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 8 131663856 258046918656 ys).hi := by
  rw [← evalInner2RadBlockQuad2Rows_all, ← evalInner2RadBlockQuad2Rows_all, ← evalInner2RadBlockQuad2Rows_all,
      evalInner2RadBlockQuad2Rows_freq_append]
  rfl

private lemma r3_b0_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 131663856 258046918656 inner2Rg0 r3FreqC0).hi ≤ (-95228606674812935184435536026690892192275) := by decide +kernel
private lemma r3_b0_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 131663856 258046918656 inner2Rg1 r3FreqC0).hi ≤ (-32660824957156066872865605839216625767001787) := by decide +kernel
private lemma r3_b0_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 131663856 258046918656 inner2Rg2 r3FreqC0).hi ≤ (-353880232286358063567574298444540255858063317) := by decide +kernel
private lemma r3_b0_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 131663856 258046918656 inner2Rg3 r3FreqC0).hi ≤ (238551204799669467821027951930289579763330741) := by decide +kernel
private lemma r3_b0_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 131663856 258046918656 inner2Rg4 r3FreqC0).hi ≤ (34870337123395309750630083694486773451055300) := by decide +kernel
private lemma r3_b0_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 131663856 258046918656 inner2Rg5 r3FreqC0).hi ≤ (133721703309623585604432617427332812476419889) := by decide +kernel
private lemma r3_b0_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 131663856 258046918656 inner2Rg0 r3FreqC1).hi ≤ (752196537124257402992429000687992) := by decide +kernel
private lemma r3_b0_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 131663856 258046918656 inner2Rg1 r3FreqC1).hi ≤ (912571536805192143332834962971542614) := by decide +kernel
private lemma r3_b0_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 131663856 258046918656 inner2Rg2 r3FreqC1).hi ≤ (10407403926628237269925012790675597196) := by decide +kernel
private lemma r3_b0_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 131663856 258046918656 inner2Rg3 r3FreqC1).hi ≤ (50361678494134514155704460210917545476) := by decide +kernel
private lemma r3_b0_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 131663856 258046918656 inner2Rg4 r3FreqC1).hi ≤ (94887719057352975601334412296429465686) := by decide +kernel
private lemma r3_b0_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 131663856 258046918656 inner2Rg5 r3FreqC1).hi ≤ (26231458584965584198524626968779008826) := by decide +kernel
private lemma r3_blk_0 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 0 inner2RadBlkDef) 11008 8 131663856 258046918656 r3FreqG).hi ≤ 20515925264561369193580707091358031573680128 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_0 _ _ _ _ _ inner2RData_eq_0, r3FreqG_chunks]
  simp only [r3_fast_append]
  have hc0 := r3_rows_chunk_hi (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 r3FreqC0 (-95228606674812935184435536026690892192275) (-32660824957156066872865605839216625767001787) (-353880232286358063567574298444540255858063317) (238551204799669467821027951930289579763330741) (34870337123395309750630083694486773451055300) (133721703309623585604432617427332812476419889) r3_b0_g0_c0 r3_b0_g1_c0 r3_b0_g2_c0 r3_b0_g3_c0 r3_b0_g4_c0 r3_b0_g5_c0
  have hc1 := r3_rows_chunk_hi (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 r3FreqC1 (752196537124257402992429000687992) (912571536805192143332834962971542614) (10407403926628237269925012790675597196) (50361678494134514155704460210917545476) (94887719057352975601334412296429465686) (26231458584965584198524626968779008826) r3_b0_g0_c1 r3_b0_g1_c1 r3_b0_g2_c1 r3_b0_g3_c1 r3_b0_g4_c1 r3_b0_g5_c1
  omega

private lemma r3_b1_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 131663856 258046918656 inner2Rg0 r3FreqC0).hi ≤ (-5001252545636016471693016865407392583210) := by decide +kernel
private lemma r3_b1_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 131663856 258046918656 inner2Rg1 r3FreqC0).hi ≤ (-14379132605106849847493799866643561189511486) := by decide +kernel
private lemma r3_b1_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 131663856 258046918656 inner2Rg2 r3FreqC0).hi ≤ (-150376565969156031367389779098395711928192876) := by decide +kernel
private lemma r3_b1_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 131663856 258046918656 inner2Rg3 r3FreqC0).hi ≤ (102808815118762542815494432080689493950106018) := by decide +kernel
private lemma r3_b1_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 131663856 258046918656 inner2Rg4 r3FreqC0).hi ≤ (11595718684264485202952474971730782433217563) := by decide +kernel
private lemma r3_b1_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 131663856 258046918656 inner2Rg5 r3FreqC0).hi ≤ (59116877107095351384024671018559004688622639) := by decide +kernel
private lemma r3_b1_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 131663856 258046918656 inner2Rg0 r3FreqC1).hi ≤ (41781927045826486327127416027908) := by decide +kernel
private lemma r3_b1_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 131663856 258046918656 inner2Rg1 r3FreqC1).hi ≤ (420340157473292018442770499726814842) := by decide +kernel
private lemma r3_b1_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 131663856 258046918656 inner2Rg2 r3FreqC1).hi ≤ (4635536202572604374999436002058910296) := by decide +kernel
private lemma r3_b1_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 131663856 258046918656 inner2Rg3 r3FreqC1).hi ≤ (22301662830659330650574868053851792424) := by decide +kernel
private lemma r3_b1_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 131663856 258046918656 inner2Rg4 r3FreqC1).hi ≤ (42694139808299770832769913673922662340) := by decide +kernel
private lemma r3_b1_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 131663856 258046918656 inner2Rg5 r3FreqC1).hi ≤ (11775203434803306504194867436389676764) := by decide +kernel
private lemma r3_blk_1 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 1 inner2RadBlkDef) 11008 8 131663856 258046918656 r3FreqG).hi ≤ 8764558137260642187386594811051825237590016 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_1 _ _ _ _ _ inner2RData_eq_1, r3FreqG_chunks]
  simp only [r3_fast_append]
  have hc0 := r3_rows_chunk_hi (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 r3FreqC0 (-5001252545636016471693016865407392583210) (-14379132605106849847493799866643561189511486) (-150376565969156031367389779098395711928192876) (102808815118762542815494432080689493950106018) (11595718684264485202952474971730782433217563) (59116877107095351384024671018559004688622639) r3_b1_g0_c0 r3_b1_g1_c0 r3_b1_g2_c0 r3_b1_g3_c0 r3_b1_g4_c0 r3_b1_g5_c0
  have hc1 := r3_rows_chunk_hi (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 r3FreqC1 (41781927045826486327127416027908) (420340157473292018442770499726814842) (4635536202572604374999436002058910296) (22301662830659330650574868053851792424) (42694139808299770832769913673922662340) (11775203434803306504194867436389676764) r3_b1_g0_c1 r3_b1_g1_c1 r3_b1_g2_c1 r3_b1_g3_c1 r3_b1_g4_c1 r3_b1_g5_c1
  omega

private lemma r3_b2_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 131663856 258046918656 inner2Rg0 r3FreqC0).hi ≤ (255056496063764153084618443212567985881037) := by decide +kernel
private lemma r3_b2_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 131663856 258046918656 inner2Rg1 r3FreqC0).hi ≤ (-71293417374002337683506590350062898355665144) := by decide +kernel
private lemma r3_b2_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 131663856 258046918656 inner2Rg2 r3FreqC0).hi ≤ (-703332841307002618142499153360635736870430956) := by decide +kernel
private lemma r3_b2_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 131663856 258046918656 inner2Rg3 r3FreqC0).hi ≤ (492426321111694192185895117369092657159202056) := by decide +kernel
private lemma r3_b2_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 131663856 258046918656 inner2Rg4 r3FreqC0).hi ≤ (28035566704460492227630766211077890209899447) := by decide +kernel
private lemma r3_b2_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 131663856 258046918656 inner2Rg5 r3FreqC0).hi ≤ (295276968965919545765479646770561632806219309) := by decide +kernel
private lemma r3_b2_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 131663856 258046918656 inner2Rg0 r3FreqC1).hi ≤ (1971223227836579201464770228016380) := by decide +kernel
private lemma r3_b2_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 131663856 258046918656 inner2Rg1 r3FreqC1).hi ≤ (1827889228564642307783164072845262042) := by decide +kernel
private lemma r3_b2_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 131663856 258046918656 inner2Rg2 r3FreqC1).hi ≤ (19059764586711289999586326890368188694) := by decide +kernel
private lemma r3_b2_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 131663856 258046918656 inner2Rg3 r3FreqC1).hi ≤ (90722638447732703853703712171458823568) := by decide +kernel
private lemma r3_b2_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 131663856 258046918656 inner2Rg4 r3FreqC1).hi ≤ (178705571239318847032376276508749514880) := by decide +kernel
private lemma r3_b2_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 131663856 258046918656 inner2Rg5 r3FreqC1).hi ≤ (49067665809313769997676778941313520654) := by decide +kernel
private lemma r3_blk_2 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 2 inner2RadBlkDef) 11008 8 131663856 258046918656 r3FreqG).hi ≤ 41385887239180537195213763036809633126678528 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_2 _ _ _ _ _ inner2RData_eq_2, r3FreqG_chunks]
  simp only [r3_fast_append]
  have hc0 := r3_rows_chunk_hi (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 r3FreqC0 (255056496063764153084618443212567985881037) (-71293417374002337683506590350062898355665144) (-703332841307002618142499153360635736870430956) (492426321111694192185895117369092657159202056) (28035566704460492227630766211077890209899447) (295276968965919545765479646770561632806219309) r3_b2_g0_c0 r3_b2_g1_c0 r3_b2_g2_c0 r3_b2_g3_c0 r3_b2_g4_c0 r3_b2_g5_c0
  have hc1 := r3_rows_chunk_hi (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 r3FreqC1 (1971223227836579201464770228016380) (1827889228564642307783164072845262042) (19059764586711289999586326890368188694) (90722638447732703853703712171458823568) (178705571239318847032376276508749514880) (49067665809313769997676778941313520654) r3_b2_g0_c1 r3_b2_g1_c1 r3_b2_g2_c1 r3_b2_g3_c1 r3_b2_g4_c1 r3_b2_g5_c1
  omega

private lemma r3_b3_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 131663856 258046918656 inner2Rg0 r3FreqC0).hi ≤ (147002000022041888850294184142085423368041) := by decide +kernel
private lemma r3_b3_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 131663856 258046918656 inner2Rg1 r3FreqC0).hi ≤ (-20389719358100144822721542922418555838204915) := by decide +kernel
private lemma r3_b3_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 131663856 258046918656 inner2Rg2 r3FreqC0).hi ≤ (-189690728000510388839314136161255848767972631) := by decide +kernel
private lemma r3_b3_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 131663856 258046918656 inner2Rg3 r3FreqC0).hi ≤ (136118105990621269790008482376435047214945142) := by decide +kernel
private lemma r3_b3_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 131663856 258046918656 inner2Rg4 r3FreqC0).hi ≤ (-5574531095246056892898955771975468684386) := by decide +kernel
private lemma r3_b3_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 131663856 258046918656 inner2Rg5 r3FreqC0).hi ≤ (85094702877740124832270868390144733770098047) := by decide +kernel
private lemma r3_b3_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 131663856 258046918656 inner2Rg0 r3FreqC1).hi ≤ (1249527535502829024966567947908650) := by decide +kernel
private lemma r3_b3_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 131663856 258046918656 inner2Rg1 r3FreqC1).hi ≤ (591559600317559598361324414427890856) := by decide +kernel
private lemma r3_b3_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 131663856 258046918656 inner2Rg2 r3FreqC1).hi ≤ (5843597749138303814964977615615106264) := by decide +kernel
private lemma r3_b3_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 131663856 258046918656 inner2Rg3 r3FreqC1).hi ≤ (27495024248146675764625782587274061994) := by decide +kernel
private lemma r3_b3_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 131663856 258046918656 inner2Rg4 r3FreqC1).hi ≤ (55799358343209430752677092112730831996) := by decide +kernel
private lemma r3_b3_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 131663856 258046918656 inner2Rg5 r3FreqC1).hi ≤ (15244394157517442982074789132933250000) := by decide +kernel
private lemma r3_blk_3 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 3 inner2RadBlkDef) 11008 8 131663856 258046918656 r3FreqG).hi ≤ 11278801521724552406584409441807399162740736 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_3 _ _ _ _ _ inner2RData_eq_3, r3FreqG_chunks]
  simp only [r3_fast_append]
  have hc0 := r3_rows_chunk_hi (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 r3FreqC0 (147002000022041888850294184142085423368041) (-20389719358100144822721542922418555838204915) (-189690728000510388839314136161255848767972631) (136118105990621269790008482376435047214945142) (-5574531095246056892898955771975468684386) (85094702877740124832270868390144733770098047) r3_b3_g0_c0 r3_b3_g1_c0 r3_b3_g2_c0 r3_b3_g3_c0 r3_b3_g4_c0 r3_b3_g5_c0
  have hc1 := r3_rows_chunk_hi (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 r3FreqC1 (1249527535502829024966567947908650) (591559600317559598361324414427890856) (5843597749138303814964977615615106264) (27495024248146675764625782587274061994) (55799358343209430752677092112730831996) (15244394157517442982074789132933250000) r3_b3_g0_c1 r3_b3_g1_c1 r3_b3_g2_c1 r3_b3_g3_c1 r3_b3_g4_c1 r3_b3_g5_c1
  omega

private lemma r3_b4_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 131663856 258046918656 inner2Rg0 r3FreqC0).hi ≤ (267127930196827522121829257079959754918120) := by decide +kernel
private lemma r3_b4_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 131663856 258046918656 inner2Rg1 r3FreqC0).hi ≤ (-29963473764481242915476462712010389028522217) := by decide +kernel
private lemma r3_b4_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 131663856 258046918656 inner2Rg2 r3FreqC0).hi ≤ (-270622302370611280199256892595765422817168253) := by decide +kernel
private lemma r3_b4_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 131663856 258046918656 inner2Rg3 r3FreqC0).hi ≤ (196663750453175351028927656582621806722925479) := by decide +kernel
private lemma r3_b4_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 131663856 258046918656 inner2Rg4 r3FreqC0).hi ≤ (-5723123040138324450291328324249001758766713) := by decide +kernel
private lemma r3_b4_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 131663856 258046918656 inner2Rg5 r3FreqC0).hi ≤ (125552866614577902908180576546350091030246382) := by decide +kernel
private lemma r3_b4_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 131663856 258046918656 inner2Rg0 r3FreqC1).hi ≤ (2286039353571476044242915071434382) := by decide +kernel
private lemma r3_b4_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 131663856 258046918656 inner2Rg1 r3FreqC1).hi ≤ (869370737296325274337606274525764996) := by decide +kernel
private lemma r3_b4_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 131663856 258046918656 inner2Rg2 r3FreqC1).hi ≤ (8354183158690688427907861993251477482) := by decide +kernel
private lemma r3_b4_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 131663856 258046918656 inner2Rg3 r3FreqC1).hi ≤ (39055444534939462707405122166813567658) := by decide +kernel
private lemma r3_b4_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 131663856 258046918656 inner2Rg4 r3FreqC1).hi ≤ (80555021357143356100534573442845185172) := by decide +kernel
private lemma r3_b4_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 131663856 258046918656 inner2Rg5 r3FreqC1).hi ≤ (21945401212570171276701705557332988934) := by decide +kernel
private lemma r3_blk_4 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 4 inner2RadBlkDef) 11008 8 131663856 258046918656 r3FreqG).hi ≤ 16182059118985710152011706608424021416476672 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_4 _ _ _ _ _ inner2RData_eq_4, r3FreqG_chunks]
  simp only [r3_fast_append]
  have hc0 := r3_rows_chunk_hi (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 r3FreqC0 (267127930196827522121829257079959754918120) (-29963473764481242915476462712010389028522217) (-270622302370611280199256892595765422817168253) (196663750453175351028927656582621806722925479) (-5723123040138324450291328324249001758766713) (125552866614577902908180576546350091030246382) r3_b4_g0_c0 r3_b4_g1_c0 r3_b4_g2_c0 r3_b4_g3_c0 r3_b4_g4_c0 r3_b4_g5_c0
  have hc1 := r3_rows_chunk_hi (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 r3FreqC1 (2286039353571476044242915071434382) (869370737296325274337606274525764996) (8354183158690688427907861993251477482) (39055444534939462707405122166813567658) (80555021357143356100534573442845185172) (21945401212570171276701705557332988934) r3_b4_g0_c1 r3_b4_g1_c1 r3_b4_g2_c1 r3_b4_g3_c1 r3_b4_g4_c1 r3_b4_g5_c1
  omega

private lemma r3_b5_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 131663856 258046918656 inner2Rg0 r3FreqC0).hi ≤ (1052536742977090396503039206892843241233280) := by decide +kernel
private lemma r3_b5_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 131663856 258046918656 inner2Rg1 r3FreqC0).hi ≤ (-85717958045293785457782304907268391071704298) := by decide +kernel
private lemma r3_b5_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 131663856 258046918656 inner2Rg2 r3FreqC0).hi ≤ (-726939874953355964223523522936801184398637934) := by decide +kernel
private lemma r3_b5_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 131663856 258046918656 inner2Rg3 r3FreqC0).hi ≤ (542888116411057189688043979327350677235453242) := by decide +kernel
private lemma r3_b5_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 131663856 258046918656 inner2Rg4 r3FreqC0).hi ≤ (-49603363448753743329759776701229436259622188) := by decide +kernel
private lemma r3_b5_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 131663856 258046918656 inner2Rg5 r3FreqC0).hi ≤ (362332303714274658443237779287029689923754033) := by decide +kernel
private lemma r3_b5_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 131663856 258046918656 inner2Rg0 r3FreqC1).hi ≤ (8260912710829635791973381221243648) := by decide +kernel
private lemma r3_b5_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 131663856 258046918656 inner2Rg1 r3FreqC1).hi ≤ (2234247787842079702580929958332770914) := by decide +kernel
private lemma r3_b5_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 131663856 258046918656 inner2Rg2 r3FreqC1).hi ≤ (20234435130412343956883791462079664966) := by decide +kernel
private lemma r3_b5_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 131663856 258046918656 inner2Rg3 r3FreqC1).hi ≤ (93170994050249614989559439286989952432) := by decide +kernel
private lemma r3_b5_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 131663856 258046918656 inner2Rg4 r3FreqC1).hi ≤ (199451948320599309176048440667755101142) := by decide +kernel
private lemma r3_b5_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 131663856 258046918656 inner2Rg5 r3FreqC1).hi ≤ (53973825660279357215180472725910689906) := by decide +kernel
private lemma r3_blk_5 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 5 inner2RadBlkDef) 11008 8 131663856 258046918656 r3FreqG).hi ≤ 44031464091179469879150278394774831815983104 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_5 _ _ _ _ _ inner2RData_eq_5, r3FreqG_chunks]
  simp only [r3_fast_append]
  have hc0 := r3_rows_chunk_hi (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 r3FreqC0 (1052536742977090396503039206892843241233280) (-85717958045293785457782304907268391071704298) (-726939874953355964223523522936801184398637934) (542888116411057189688043979327350677235453242) (-49603363448753743329759776701229436259622188) (362332303714274658443237779287029689923754033) r3_b5_g0_c0 r3_b5_g1_c0 r3_b5_g2_c0 r3_b5_g3_c0 r3_b5_g4_c0 r3_b5_g5_c0
  have hc1 := r3_rows_chunk_hi (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 r3FreqC1 (8260912710829635791973381221243648) (2234247787842079702580929958332770914) (20234435130412343956883791462079664966) (93170994050249614989559439286989952432) (199451948320599309176048440667755101142) (53973825660279357215180472725910689906) r3_b5_g0_c1 r3_b5_g1_c1 r3_b5_g2_c1 r3_b5_g3_c1 r3_b5_g4_c1 r3_b5_g5_c1
  omega

private lemma r3_b6_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 131663856 258046918656 inner2Rg0 r3FreqC0).hi ≤ (2098553047582833983152382651756398617634605) := by decide +kernel
private lemma r3_b6_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 131663856 258046918656 inner2Rg1 r3FreqC0).hi ≤ (-122998028625031560450074306057756059893643059) := by decide +kernel
private lemma r3_b6_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 131663856 258046918656 inner2Rg2 r3FreqC0).hi ≤ (-941982830647379600268490464199210459898455498) := by decide +kernel
private lemma r3_b6_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 131663856 258046918656 inner2Rg3 r3FreqC0).hi ≤ (736022716574624693924719082728430309649417706) := by decide +kernel
private lemma r3_b6_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 131663856 258046918656 inner2Rg4 r3FreqC0).hi ≤ (-142185081765381701151328283904772333042307550) := by decide +kernel
private lemma r3_b6_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 131663856 258046918656 inner2Rg5 r3FreqC0).hi ≤ (527424168438996261938565111074640800358875460) := by decide +kernel
private lemma r3_b6_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 131663856 258046918656 inner2Rg0 r3FreqC1).hi ≤ (15586442581599910801147173465602116) := by decide +kernel
private lemma r3_b6_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 131663856 258046918656 inner2Rg1 r3FreqC1).hi ≤ (2944906338945795504129420229433138226) := by decide +kernel
private lemma r3_b6_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 131663856 258046918656 inner2Rg2 r3FreqC1).hi ≤ (24261483124077177583093130541003257454) := by decide +kernel
private lemma r3_b6_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 131663856 258046918656 inner2Rg3 r3FreqC1).hi ≤ (108641280225148982641073081657033996284) := by decide +kernel
private lemma r3_b6_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 131663856 258046918656 inner2Rg4 r3FreqC1).hi ≤ (248422231386241583535422045468946141730) := by decide +kernel
private lemma r3_b6_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 131663856 258046918656 inner2Rg5 r3FreqC1).hi ≤ (66405580752828316741024617986598336562) := by decide +kernel
private lemma r3_blk_6 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 6 inner2RadBlkDef) 11008 8 131663856 258046918656 r3FreqG).hi ≤ 58405822385403548263106295893903907510812672 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_6 _ _ _ _ _ inner2RData_eq_6, r3FreqG_chunks]
  simp only [r3_fast_append]
  have hc0 := r3_rows_chunk_hi (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 r3FreqC0 (2098553047582833983152382651756398617634605) (-122998028625031560450074306057756059893643059) (-941982830647379600268490464199210459898455498) (736022716574624693924719082728430309649417706) (-142185081765381701151328283904772333042307550) (527424168438996261938565111074640800358875460) r3_b6_g0_c0 r3_b6_g1_c0 r3_b6_g2_c0 r3_b6_g3_c0 r3_b6_g4_c0 r3_b6_g5_c0
  have hc1 := r3_rows_chunk_hi (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 r3FreqC1 (15586442581599910801147173465602116) (2944906338945795504129420229433138226) (24261483124077177583093130541003257454) (108641280225148982641073081657033996284) (248422231386241583535422045468946141730) (66405580752828316741024617986598336562) r3_b6_g0_c1 r3_b6_g1_c1 r3_b6_g2_c1 r3_b6_g3_c1 r3_b6_g4_c1 r3_b6_g5_c1
  omega

private lemma r3_b7_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 131663856 258046918656 inner2Rg0 r3FreqC0).hi ≤ (1456909907518908877496938997775877852582073) := by decide +kernel
private lemma r3_b7_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 131663856 258046918656 inner2Rg1 r3FreqC0).hi ≤ (-71036519181957558691944086942964122377349816) := by decide +kernel
private lemma r3_b7_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 131663856 258046918656 inner2Rg2 r3FreqC0).hi ≤ (-499495501092314281917565353092680511903983959) := by decide +kernel
private lemma r3_b7_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 131663856 258046918656 inner2Rg3 r3FreqC0).hi ≤ (405645918458755927005696805683400948778359170) := by decide +kernel
private lemma r3_b7_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 131663856 258046918656 inner2Rg4 r3FreqC0).hi ≤ (-113172720055499726527643046252273465214993416) := by decide +kernel
private lemma r3_b7_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 131663856 258046918656 inner2Rg5 r3FreqC0).hi ≤ (308248081019589622519058372441183857300046254) := by decide +kernel
private lemma r3_b7_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 131663856 258046918656 inner2Rg0 r3FreqC1).hi ≤ (12582386497947848561586825527506356) := by decide +kernel
private lemma r3_b7_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 131663856 258046918656 inner2Rg1 r3FreqC1).hi ≤ (1944691489238831228082393805346762062) := by decide +kernel
private lemma r3_b7_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 131663856 258046918656 inner2Rg2 r3FreqC1).hi ≤ (14819990907470291955756805141520956936) := by decide +kernel
private lemma r3_b7_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 131663856 258046918656 inner2Rg3 r3FreqC1).hi ≤ (64480493450467825842337142283781050054) := by decide +kernel
private lemma r3_b7_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 131663856 258046918656 inner2Rg4 r3FreqC1).hi ≤ (157030037955418706205678752879972399470) := by decide +kernel
private lemma r3_b7_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 131663856 258046918656 inner2Rg5 r3FreqC1).hi ≤ (41477520603480137877416966721357572868) := by decide +kernel
private lemma r3_blk_7 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 7 inner2RadBlkDef) 11008 8 131663856 258046918656 r3FreqG).hi ≤ 31660565578199944977886313516807922135334912 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_7 _ _ _ _ _ inner2RData_eq_7, r3FreqG_chunks]
  simp only [r3_fast_append]
  have hc0 := r3_rows_chunk_hi (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 r3FreqC0 (1456909907518908877496938997775877852582073) (-71036519181957558691944086942964122377349816) (-499495501092314281917565353092680511903983959) (405645918458755927005696805683400948778359170) (-113172720055499726527643046252273465214993416) (308248081019589622519058372441183857300046254) r3_b7_g0_c0 r3_b7_g1_c0 r3_b7_g2_c0 r3_b7_g3_c0 r3_b7_g4_c0 r3_b7_g5_c0
  have hc1 := r3_rows_chunk_hi (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 r3FreqC1 (12582386497947848561586825527506356) (1944691489238831228082393805346762062) (14819990907470291955756805141520956936) (64480493450467825842337142283781050054) (157030037955418706205678752879972399470) (41477520603480137877416966721357572868) r3_b7_g0_c1 r3_b7_g1_c1 r3_b7_g2_c1 r3_b7_g3_c1 r3_b7_g4_c1 r3_b7_g5_c1
  omega

private lemma r3_b8_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 131663856 258046918656 inner2Rg0 r3FreqC0).hi ≤ (1281284295270552711101438184886869077932119) := by decide +kernel
private lemma r3_b8_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 131663856 258046918656 inner2Rg1 r3FreqC0).hi ≤ (-57285402065832084852732181766683090884101712) := by decide +kernel
private lemma r3_b8_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 131663856 258046918656 inner2Rg2 r3FreqC0).hi ≤ (-382478301786769237091544234267205489714036394) := by decide +kernel
private lemma r3_b8_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 131663856 258046918656 inner2Rg3 r3FreqC0).hi ≤ (318003122445849241924849571419412029324865513) := by decide +kernel
private lemma r3_b8_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 131663856 258046918656 inner2Rg4 r3FreqC0).hi ≤ (-105281157042695303643614455159404391046430961) := by decide +kernel
private lemma r3_b8_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 131663856 258046918656 inner2Rg5 r3FreqC0).hi ≤ (250348179778332010526346690314561035907384648) := by decide +kernel
private lemma r3_b8_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 131663856 258046918656 inner2Rg0 r3FreqC1).hi ≤ (11634591650215155601628741755464792) := by decide +kernel
private lemma r3_b8_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 131663856 258046918656 inner2Rg1 r3FreqC1).hi ≤ (1627513226864557264085921847289040456) := by decide +kernel
private lemma r3_b8_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 131663856 258046918656 inner2Rg2 r3FreqC1).hi ≤ (11831637855734306625017969107111462290) := by decide +kernel
private lemma r3_b8_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 131663856 258046918656 inner2Rg3 r3FreqC1).hi ≤ (50487657062003587677401893940766400410) := by decide +kernel
private lemma r3_b8_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 131663856 258046918656 inner2Rg4 r3FreqC1).hi ≤ (128151305309010842130145247351524343052) := by decide +kernel
private lemma r3_b8_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 131663856 258046918656 inner2Rg5 r3FreqC1).hi ≤ (33586734680430127574614873454559456072) := by decide +kernel
private lemma r3_blk_8 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 8 inner2RadBlkDef) 11008 8 131663856 258046918656 r3FreqG).hi ≤ 24598955594506877459677247199037747261079552 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_8 _ _ _ _ _ inner2RData_eq_8, r3FreqG_chunks]
  simp only [r3_fast_append]
  have hc0 := r3_rows_chunk_hi (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 r3FreqC0 (1281284295270552711101438184886869077932119) (-57285402065832084852732181766683090884101712) (-382478301786769237091544234267205489714036394) (318003122445849241924849571419412029324865513) (-105281157042695303643614455159404391046430961) (250348179778332010526346690314561035907384648) r3_b8_g0_c0 r3_b8_g1_c0 r3_b8_g2_c0 r3_b8_g3_c0 r3_b8_g4_c0 r3_b8_g5_c0
  have hc1 := r3_rows_chunk_hi (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 r3FreqC1 (11634591650215155601628741755464792) (1627513226864557264085921847289040456) (11831637855734306625017969107111462290) (50487657062003587677401893940766400410) (128151305309010842130145247351524343052) (33586734680430127574614873454559456072) r3_b8_g0_c1 r3_b8_g1_c1 r3_b8_g2_c1 r3_b8_g3_c1 r3_b8_g4_c1 r3_b8_g5_c1
  omega

private lemma r3_b9_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 131663856 258046918656 inner2Rg0 r3FreqC0).hi ≤ (3149716102949212719488388332725602204281590) := by decide +kernel
private lemma r3_b9_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 131663856 258046918656 inner2Rg1 r3FreqC0).hi ≤ (-128029692087511717459036269179497035907403023) := by decide +kernel
private lemma r3_b9_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 131663856 258046918656 inner2Rg2 r3FreqC0).hi ≤ (-797582328287015492992444184197268161997227455) := by decide +kernel
private lemma r3_b9_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 131663856 258046918656 inner2Rg3 r3FreqC0).hi ≤ (684257361352882693397425894377331060130265784) := by decide +kernel
private lemma r3_b9_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 131663856 258046918656 inner2Rg4 r3FreqC0).hi ≤ (-274170089039403868128448656816765552585181973) := by decide +kernel
private lemma r3_b9_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 131663856 258046918656 inner2Rg5 r3FreqC0).hi ≤ (564733539264210421600452297565443833530767693) := by decide +kernel
private lemma r3_b9_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 131663856 258046918656 inner2Rg0 r3FreqC1).hi ≤ (26120571674598555722096917691135378) := by decide +kernel
private lemma r3_b9_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 131663856 258046918656 inner2Rg1 r3FreqC1).hi ≤ (3262365742020796247454655013639571126) := by decide +kernel
private lemma r3_b9_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 131663856 258046918656 inner2Rg2 r3FreqC1).hi ≤ (22272485420847949934119408698622387320) := by decide +kernel
private lemma r3_b9_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 131663856 258046918656 inner2Rg3 r3FreqC1).hi ≤ (92306985165701253807617821464865110244) := by decide +kernel
private lemma r3_b9_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 131663856 258046918656 inner2Rg4 r3FreqC1).hi ≤ (248797978526075057594033072763099775360) := by decide +kernel
private lemma r3_b9_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 131663856 258046918656 inner2Rg5 r3FreqC1).hi ≤ (64484711090197617494584415168078597532) := by decide +kernel
private lemma r3_blk_9 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 9 inner2RadBlkDef) 11008 8 131663856 258046918656 r3FreqG).hi ≤ 52382456040382276430741116172486370656256000 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_9 _ _ _ _ _ inner2RData_eq_9, r3FreqG_chunks]
  simp only [r3_fast_append]
  have hc0 := r3_rows_chunk_hi (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 r3FreqC0 (3149716102949212719488388332725602204281590) (-128029692087511717459036269179497035907403023) (-797582328287015492992444184197268161997227455) (684257361352882693397425894377331060130265784) (-274170089039403868128448656816765552585181973) (564733539264210421600452297565443833530767693) r3_b9_g0_c0 r3_b9_g1_c0 r3_b9_g2_c0 r3_b9_g3_c0 r3_b9_g4_c0 r3_b9_g5_c0
  have hc1 := r3_rows_chunk_hi (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 r3FreqC1 (26120571674598555722096917691135378) (3262365742020796247454655013639571126) (22272485420847949934119408698622387320) (92306985165701253807617821464865110244) (248797978526075057594033072763099775360) (64484711090197617494584415168078597532) r3_b9_g0_c1 r3_b9_g1_c1 r3_b9_g2_c1 r3_b9_g3_c1 r3_b9_g4_c1 r3_b9_g5_c1
  omega

private lemma r3_b10_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 131663856 258046918656 inner2Rg0 r3FreqC0).hi ≤ (71722132593604250151772194436022602508512) := by decide +kernel
private lemma r3_b10_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 131663856 258046918656 inner2Rg1 r3FreqC0).hi ≤ (-2759600807942784302860525530796971415403522) := by decide +kernel
private lemma r3_b10_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 131663856 258046918656 inner2Rg2 r3FreqC0).hi ≤ (-16398336705385606883544635941386027448760725) := by decide +kernel
private lemma r3_b10_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 131663856 258046918656 inner2Rg3 r3FreqC0).hi ≤ (14373261694843056663442691837664613058510159) := by decide +kernel
private lemma r3_b10_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 131663856 258046918656 inner2Rg4 r3FreqC0).hi ≤ (-6440941422974524928445723388064609200003028) := by decide +kernel
private lemma r3_b10_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 131663856 258046918656 inner2Rg5 r3FreqC0).hi ≤ (12246830622469443053778923939815226427207125) := by decide +kernel
private lemma r3_b10_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 131663856 258046918656 inner2Rg0 r3FreqC1).hi ≤ (703308578433378962367956751823728) := by decide +kernel
private lemma r3_b10_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 131663856 258046918656 inner2Rg1 r3FreqC1).hi ≤ (82156221743080180502918289001333288) := by decide +kernel
private lemma r3_b10_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 131663856 258046918656 inner2Rg2 r3FreqC1).hi ≤ (537311241023965783935223258607579484) := by decide +kernel
private lemma r3_b10_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 131663856 258046918656 inner2Rg3 r3FreqC1).hi ≤ (2177695214159806315872936345044163942) := by decide +kernel
private lemma r3_b10_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 131663856 258046918656 inner2Rg4 r3FreqC1).hi ≤ (6135872730399574407519733079979551446) := by decide +kernel
private lemma r3_b10_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 131663856 258046918656 inner2Rg5 r3FreqC1).hi ≤ (1577545738027861779387641802142765162) := by decide +kernel
private lemma r3_blk_10 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 10 inner2RadBlkDef) 11008 8 131663856 258046918656 r3FreqG).hi ≤ 1093437965836666258973228506009016251449344 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_10 _ _ _ _ _ inner2RData_eq_10, r3FreqG_chunks]
  simp only [r3_fast_append]
  have hc0 := r3_rows_chunk_hi (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 r3FreqC0 (71722132593604250151772194436022602508512) (-2759600807942784302860525530796971415403522) (-16398336705385606883544635941386027448760725) (14373261694843056663442691837664613058510159) (-6440941422974524928445723388064609200003028) (12246830622469443053778923939815226427207125) r3_b10_g0_c0 r3_b10_g1_c0 r3_b10_g2_c0 r3_b10_g3_c0 r3_b10_g4_c0 r3_b10_g5_c0
  have hc1 := r3_rows_chunk_hi (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 r3FreqC1 (703308578433378962367956751823728) (82156221743080180502918289001333288) (537311241023965783935223258607579484) (2177695214159806315872936345044163942) (6135872730399574407519733079979551446) (1577545738027861779387641802142765162) r3_b10_g0_c1 r3_b10_g1_c1 r3_b10_g2_c1 r3_b10_g3_c1 r3_b10_g4_c1 r3_b10_g5_c1
  omega

private lemma r3_b11_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 131663856 258046918656 inner2Rg0 r3FreqC0).hi ≤ (2907836435806144394052539332300771251586188) := by decide +kernel
private lemma r3_b11_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 131663856 258046918656 inner2Rg1 r3FreqC0).hi ≤ (-107699151256154186260058057848511135348566553) := by decide +kernel
private lemma r3_b11_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 131663856 258046918656 inner2Rg2 r3FreqC0).hi ≤ (-616520653602063426336805774580086130895314922) := by decide +kernel
private lemma r3_b11_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 131663856 258046918656 inner2Rg3 r3FreqC0).hi ≤ (549487255452400384404160371953985925996962168) := by decide +kernel
private lemma r3_b11_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 131663856 258046918656 inner2Rg4 r3FreqC0).hi ≤ (-266781034900803859908163689150210326663853716) := by decide +kernel
private lemma r3_b11_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 131663856 258046918656 inner2Rg5 r3FreqC0).hi ≤ (480217443620646394386988821124957183442428026) := by decide +kernel
private lemma r3_b11_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 131663856 258046918656 inner2Rg0 r3FreqC1).hi ≤ (25395100162031279352065061929351252) := by decide +kernel
private lemma r3_b11_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 131663856 258046918656 inner2Rg1 r3FreqC1).hi ≤ (2828680008033465951011999189826610560) := by decide +kernel
private lemma r3_b11_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 131663856 258046918656 inner2Rg2 r3FreqC1).hi ≤ (17891798368726980786134236527157886270) := by decide +kernel
private lemma r3_b11_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 131663856 258046918656 inner2Rg3 r3FreqC1).hi ≤ (71151869588311905014248605542345316362) := by decide +kernel
private lemma r3_b11_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 131663856 258046918656 inner2Rg4 r3FreqC1).hi ≤ (207984714445035570158855179393172031636) := by decide +kernel
private lemma r3_b11_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 131663856 258046918656 inner2Rg5 r3FreqC1).hi ≤ (53124166361372749962061916975203198340) := by decide +kernel
private lemma r3_blk_11 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 11 inner2RadBlkDef) 11008 8 131663856 258046918656 r3FreqG).hi ≤ 41630801846690230292405057912332649251209216 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_11 _ _ _ _ _ inner2RData_eq_11, r3FreqG_chunks]
  simp only [r3_fast_append]
  have hc0 := r3_rows_chunk_hi (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 r3FreqC0 (2907836435806144394052539332300771251586188) (-107699151256154186260058057848511135348566553) (-616520653602063426336805774580086130895314922) (549487255452400384404160371953985925996962168) (-266781034900803859908163689150210326663853716) (480217443620646394386988821124957183442428026) r3_b11_g0_c0 r3_b11_g1_c0 r3_b11_g2_c0 r3_b11_g3_c0 r3_b11_g4_c0 r3_b11_g5_c0
  have hc1 := r3_rows_chunk_hi (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 r3FreqC1 (25395100162031279352065061929351252) (2828680008033465951011999189826610560) (17891798368726980786134236527157886270) (71151869588311905014248605542345316362) (207984714445035570158855179393172031636) (53124166361372749962061916975203198340) r3_b11_g0_c1 r3_b11_g1_c1 r3_b11_g2_c1 r3_b11_g3_c1 r3_b11_g4_c1 r3_b11_g5_c1
  omega

private lemma r3_b12_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 131663856 258046918656 inner2Rg0 r3FreqC0).hi ≤ (553317530278400053104508947511959673494927) := by decide +kernel
private lemma r3_b12_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 131663856 258046918656 inner2Rg1 r3FreqC0).hi ≤ (-19706387709938507404284016172701585055225977) := by decide +kernel
private lemma r3_b12_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 131663856 258046918656 inner2Rg2 r3FreqC0).hi ≤ (-108121691647425901016749866253797509487497950) := by decide +kernel
private lemma r3_b12_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 131663856 258046918656 inner2Rg3 r3FreqC0).hi ≤ (98213431844445264916697825242857431319768905) := by decide +kernel
private lemma r3_b12_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 131663856 258046918656 inner2Rg4 r3FreqC0).hi ≤ (-51856850608153216626441639121406513320847792) := by decide +kernel
private lemma r3_b12_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 131663856 258046918656 inner2Rg5 r3FreqC0).hi ≤ (88325032832757091294647733100507822202056367) := by decide +kernel
private lemma r3_b12_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 131663856 258046918656 inner2Rg0 r3FreqC1).hi ≤ (5469140968010597841048157631454864) := by decide +kernel
private lemma r3_b12_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 131663856 258046918656 inner2Rg1 r3FreqC1).hi ≤ (579420933079070199840341678829511914) := by decide +kernel
private lemma r3_b12_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 131663856 258046918656 inner2Rg2 r3FreqC1).hi ≤ (3526494074658988178164653494660110290) := by decide +kernel
private lemma r3_b12_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 131663856 258046918656 inner2Rg3 r3FreqC1).hi ≤ (13697557467493429908640537101087155666) := by decide +kernel
private lemma r3_b12_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 131663856 258046918656 inner2Rg4 r3FreqC1).hi ≤ (41866002575101993705343725123554643796) := by decide +kernel
private lemma r3_b12_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 131663856 258046918656 inner2Rg5 r3FreqC1).hi ≤ (10610887522096728289843473485756491722) := by decide +kernel
private lemma r3_blk_12 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 12 inner2RadBlkDef) 11008 8 131663856 258046918656 r3FreqG).hi ≤ 7410264588473267683956176415590960336994304 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_12 _ _ _ _ _ inner2RData_eq_12, r3FreqG_chunks]
  simp only [r3_fast_append]
  have hc0 := r3_rows_chunk_hi (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 r3FreqC0 (553317530278400053104508947511959673494927) (-19706387709938507404284016172701585055225977) (-108121691647425901016749866253797509487497950) (98213431844445264916697825242857431319768905) (-51856850608153216626441639121406513320847792) (88325032832757091294647733100507822202056367) r3_b12_g0_c0 r3_b12_g1_c0 r3_b12_g2_c0 r3_b12_g3_c0 r3_b12_g4_c0 r3_b12_g5_c0
  have hc1 := r3_rows_chunk_hi (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 r3FreqC1 (5469140968010597841048157631454864) (579420933079070199840341678829511914) (3526494074658988178164653494660110290) (13697557467493429908640537101087155666) (41866002575101993705343725123554643796) (10610887522096728289843473485756491722) r3_b12_g0_c1 r3_b12_g1_c1 r3_b12_g2_c1 r3_b12_g3_c1 r3_b12_g4_c1 r3_b12_g5_c1
  omega

lemma r3_blks_ok : ∀ i (hi : i < 13),
    (evalInner2RadBlockQuad2 (inner2RBlks.getD i inner2RadBlkDef) 11008 8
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
