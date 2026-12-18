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

private def r4FreqC0 : List (ℕ × List (List CBox2)) := r4FreqGA ++ r4FreqGB
private def r4FreqC1 : List (ℕ × List (List CBox2)) := r4FreqGC

private lemma r4FreqG_chunks : r4FreqG = r4FreqC0 ++ r4FreqC1 := by
  simp [r4FreqG, r4FreqC0 r4FreqC1, List.append_assoc]

private def inner2Rg0 : List (Fin 11) := [⟨0, by decide⟩]
private def inner2Rg1 : List (Fin 11) := [⟨1, by decide⟩]
private def inner2Rg2 : List (Fin 11) := [⟨2, by decide⟩]
private def inner2Rg3 : List (Fin 11) := [⟨3, by decide⟩, ⟨4, by decide⟩]
private def inner2Rg4 : List (Fin 11) := [⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]
private def inner2Rg5 : List (Fin 11) := [⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩]
private lemma inner2Rg_eq : inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3 ++ inner2Rg4 ++ inner2Rg5 = List.finRange 11 := by decide +kernel

private lemma r4_rows_chunk_hi (blk : Inner2RadBlk) (rData : List (List IBox × ℤ × ℤ))
    (fg : List (ℕ × List (List CBox2))) (h0 h1 h2 h3 h4 h5 : ℤ)
    (b0 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 123434865 258046918656 inner2Rg0 fg).hi ≤ h0)
    (b1 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 123434865 258046918656 inner2Rg1 fg).hi ≤ h1)
    (b2 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 123434865 258046918656 inner2Rg2 fg).hi ≤ h2)
    (b3 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 123434865 258046918656 inner2Rg3 fg).hi ≤ h3)
    (b4 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 123434865 258046918656 inner2Rg4 fg).hi ≤ h4)
    (b5 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 123434865 258046918656 inner2Rg5 fg).hi ≤ h5)
    : (evalInner2RadBlockQuad2FastWithRData blk rData 11008 8 123434865 258046918656 fg).hi ≤ h0 + h1 + h2 + h3 + h4 + h5 := by
  rw [← evalInner2RadBlockQuad2Rows_all, ← inner2Rg_eq]
  have a5 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 123434865 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3 ++ inner2Rg4) inner2Rg5 fg
  have a4 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 123434865 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3) inner2Rg4 fg
  have a3 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 123434865 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2) inner2Rg3 fg
  have a2 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 123434865 258046918656 (inner2Rg0 ++ inner2Rg1) inner2Rg2 fg
  have a1 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 123434865 258046918656 inner2Rg0 inner2Rg1 fg
  omega

private lemma r4_fast_append (blk : Inner2RadBlk) (rData : List (List IBox × ℤ × ℤ))
    (xs ys : List (ℕ × List (List CBox2))) :
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 8 123434865 258046918656 (xs ++ ys)).hi =
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 8 123434865 258046918656 xs).hi +
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 8 123434865 258046918656 ys).hi := by
  rw [← evalInner2RadBlockQuad2Rows_all, ← evalInner2RadBlockQuad2Rows_all, ← evalInner2RadBlockQuad2Rows_all,
      evalInner2RadBlockQuad2Rows_freq_append]
  rfl

private lemma r4_b0_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 123434865 258046918656 inner2Rg0 r4FreqC0).hi ≤ (-2456581604289700378551708163664157212266) := by decide +kernel
private lemma r4_b0_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 123434865 258046918656 inner2Rg1 r4FreqC0).hi ≤ (-897479265289621842964690206913182029509562) := by decide +kernel
private lemma r4_b0_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 123434865 258046918656 inner2Rg2 r4FreqC0).hi ≤ (-10717485430163812300392359045140233025088389) := by decide +kernel
private lemma r4_b0_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 123434865 258046918656 inner2Rg3 r4FreqC0).hi ≤ (7275924712682838607594336241770680438422891) := by decide +kernel
private lemma r4_b0_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 123434865 258046918656 inner2Rg4 r4FreqC0).hi ≤ (195793854324459583679669214920026178403664) := by decide +kernel
private lemma r4_b0_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 123434865 258046918656 inner2Rg5 r4FreqC0).hi ≤ (4701671259170999378221265666892225816155022) := by decide +kernel
private lemma r4_b0_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 123434865 258046918656 inner2Rg0 r4FreqC1).hi ≤ (50026315993860809709122278944028) := by decide +kernel
private lemma r4_b0_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 123434865 258046918656 inner2Rg1 r4FreqC1).hi ≤ (60657965227920872093193224354378954) := by decide +kernel
private lemma r4_b0_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 123434865 258046918656 inner2Rg2 r4FreqC1).hi ≤ (691786432780637570547181608924573064) := by decide +kernel
private lemma r4_b0_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 123434865 258046918656 inner2Rg3 r4FreqC1).hi ≤ (3347582389857844669173553260278502074) := by decide +kernel
private lemma r4_b0_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 123434865 258046918656 inner2Rg4 r4FreqC1).hi ≤ (6307206041341373895037833933126693788) := by decide +kernel
private lemma r4_b0_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 123434865 258046918656 inner2Rg5 r4FreqC1).hi ≤ (1743611907286768340142535901027208132) := by decide +kernel
private lemma r4_blk_0 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 0 inner2RadBlkDef) 11008 8 123434865 258046918656 r4FreqG).hi ≤ 556269373001608284850303291688124757835776 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_0 _ _ _ _ _ inner2RData_eq_0, r4FreqG_chunks]
  simp only [r4_fast_append]
  have hc0 := r4_rows_chunk_hi (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 r4FreqC0 (-2456581604289700378551708163664157212266) (-897479265289621842964690206913182029509562) (-10717485430163812300392359045140233025088389) (7275924712682838607594336241770680438422891) (195793854324459583679669214920026178403664) (4701671259170999378221265666892225816155022) r4_b0_g0_c0 r4_b0_g1_c0 r4_b0_g2_c0 r4_b0_g3_c0 r4_b0_g4_c0 r4_b0_g5_c0
  have hc1 := r4_rows_chunk_hi (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 r4FreqC1 (50026315993860809709122278944028) (60657965227920872093193224354378954) (691786432780637570547181608924573064) (3347582389857844669173553260278502074) (6307206041341373895037833933126693788) (1743611907286768340142535901027208132) r4_b0_g0_c1 r4_b0_g1_c1 r4_b0_g2_c1 r4_b0_g3_c1 r4_b0_g4_c1 r4_b0_g5_c1
  omega

private lemma r4_b1_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 123434865 258046918656 inner2Rg0 r4FreqC0).hi ≤ (-128550611135645178207267284629588148673) := by decide +kernel
private lemma r4_b1_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 123434865 258046918656 inner2Rg1 r4FreqC0).hi ≤ (-393611649507721121653370712669350705760721) := by decide +kernel
private lemma r4_b1_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 123434865 258046918656 inner2Rg2 r4FreqC0).hi ≤ (-4536581173814543147911115660656248122999471) := by decide +kernel
private lemma r4_b1_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 123434865 258046918656 inner2Rg3 r4FreqC0).hi ≤ (3126818411961895024964264677987830817740681) := by decide +kernel
private lemma r4_b1_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 123434865 258046918656 inner2Rg4 r4FreqC0).hi ≤ (-30942409655776066404156012097585373449828) := by decide +kernel
private lemma r4_b1_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 123434865 258046918656 inner2Rg5 r4FreqC0).hi ≤ (2070883591249766364696338895331277548126382) := by decide +kernel
private lemma r4_b1_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 123434865 258046918656 inner2Rg0 r4FreqC1).hi ≤ (2769151240055917047067612275488) := by decide +kernel
private lemma r4_b1_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 123434865 258046918656 inner2Rg1 r4FreqC1).hi ≤ (27837576298446406512834395819930284) := by decide +kernel
private lemma r4_b1_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 123434865 258046918656 inner2Rg2 r4FreqC1).hi ≤ (306995532826239871150696309754785958) := by decide +kernel
private lemma r4_b1_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 123434865 258046918656 inner2Rg3 r4FreqC1).hi ≤ (1476962949887146768862814779214897600) := by decide +kernel
private lemma r4_b1_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 123434865 258046918656 inner2Rg4 r4FreqC1).hi ≤ (2827482150894775206074011483379416316) := by decide +kernel
private lemma r4_b1_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 123434865 258046918656 inner2Rg5 r4FreqC1).hi ≤ (779830351862450622921972243729994812) := by decide +kernel
private lemma r4_blk_1 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 1 inner2RadBlkDef) 11008 8 123434865 258046918656 r4FreqG).hi ≤ 236566918609217396708097310924287233753088 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_1 _ _ _ _ _ inner2RData_eq_1, r4FreqG_chunks]
  simp only [r4_fast_append]
  have hc0 := r4_rows_chunk_hi (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 r4FreqC0 (-128550611135645178207267284629588148673) (-393611649507721121653370712669350705760721) (-4536581173814543147911115660656248122999471) (3126818411961895024964264677987830817740681) (-30942409655776066404156012097585373449828) (2070883591249766364696338895331277548126382) r4_b1_g0_c0 r4_b1_g1_c0 r4_b1_g2_c0 r4_b1_g3_c0 r4_b1_g4_c0 r4_b1_g5_c0
  have hc1 := r4_rows_chunk_hi (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 r4FreqC1 (2769151240055917047067612275488) (27837576298446406512834395819930284) (306995532826239871150696309754785958) (1476962949887146768862814779214897600) (2827482150894775206074011483379416316) (779830351862450622921972243729994812) r4_b1_g0_c1 r4_b1_g1_c1 r4_b1_g2_c1 r4_b1_g3_c1 r4_b1_g4_c1 r4_b1_g5_c1
  omega

private lemma r4_b2_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 123434865 258046918656 inner2Rg0 r4FreqC0).hi ≤ (6497923498154427394099579821619330389298) := by decide +kernel
private lemma r4_b2_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 123434865 258046918656 inner2Rg1 r4FreqC0).hi ≤ (-1938936263546315405661163725772855107218505) := by decide +kernel
private lemma r4_b2_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 123434865 258046918656 inner2Rg2 r4FreqC0).hi ≤ (-21081370751439575354189450810565024527382818) := by decide +kernel
private lemma r4_b2_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 123434865 258046918656 inner2Rg3 r4FreqC0).hi ≤ (14904646112352478325647807182215941305856007) := by decide +kernel
private lemma r4_b2_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 123434865 258046918656 inner2Rg4 r4FreqC0).hi ≤ (-1062139637054720368929948331006747736404195) := by decide +kernel
private lemma r4_b2_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 123434865 258046918656 inner2Rg5 r4FreqC0).hi ≤ (10279337067868683625788912197756127579952331) := by decide +kernel
private lemma r4_b2_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 123434865 258046918656 inner2Rg0 r4FreqC1).hi ≤ (129538268400484069273036211186628) := by decide +kernel
private lemma r4_b2_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 123434865 258046918656 inner2Rg1 r4FreqC1).hi ≤ (120302101404993034086633269157250782) := by decide +kernel
private lemma r4_b2_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 123434865 258046918656 inner2Rg2 r4FreqC1).hi ≤ (1254494018055748482318248479723773070) := by decide +kernel
private lemma r4_b2_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 123434865 258046918656 inner2Rg3 r4FreqC1).hi ≤ (5971336268979283852815433678656136244) := by decide +kernel
private lemma r4_b2_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 123434865 258046918656 inner2Rg4 r4FreqC1).hi ≤ (11761972668067549152257550086692650050) := by decide +kernel
private lemma r4_b2_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 123434865 258046918656 inner2Rg5 r4FreqC1).hi ≤ (3229526613946406813020084469018790080) := by decide +kernel
private lemma r4_blk_2 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 2 inner2RadBlkDef) 11008 8 123434865 258046918656 r4FreqG).hi ≤ 1108639066969272895049884295467455085543424 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_2 _ _ _ _ _ inner2RData_eq_2, r4FreqG_chunks]
  simp only [r4_fast_append]
  have hc0 := r4_rows_chunk_hi (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 r4FreqC0 (6497923498154427394099579821619330389298) (-1938936263546315405661163725772855107218505) (-21081370751439575354189450810565024527382818) (14904646112352478325647807182215941305856007) (-1062139637054720368929948331006747736404195) (10279337067868683625788912197756127579952331) r4_b2_g0_c0 r4_b2_g1_c0 r4_b2_g2_c0 r4_b2_g3_c0 r4_b2_g4_c0 r4_b2_g5_c0
  have hc1 := r4_rows_chunk_hi (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 r4FreqC1 (129538268400484069273036211186628) (120302101404993034086633269157250782) (1254494018055748482318248479723773070) (5971336268979283852815433678656136244) (11761972668067549152257550086692650050) (3229526613946406813020084469018790080) r4_b2_g0_c1 r4_b2_g1_c1 r4_b2_g2_c1 r4_b2_g3_c1 r4_b2_g4_c1 r4_b2_g5_c1
  omega

private lemma r4_b3_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 123434865 258046918656 inner2Rg0 r4FreqC0).hi ≤ (3725620934375293911726247228496614460094) := by decide +kernel
private lemma r4_b3_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 123434865 258046918656 inner2Rg1 r4FreqC0).hi ≤ (-550897895688181772417840328970389454242659) := by decide +kernel
private lemma r4_b3_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 123434865 258046918656 inner2Rg2 r4FreqC0).hi ≤ (-5647765818908538343532092091241549298449662) := by decide +kernel
private lemma r4_b3_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 123434865 258046918656 inner2Rg3 r4FreqC0).hi ≤ (4099523273312217649570901765423268484777278) := by decide +kernel
private lemma r4_b3_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 123434865 258046918656 inner2Rg4 r4FreqC0).hi ≤ (-548857531423625618197936710928642984849076) := by decide +kernel
private lemma r4_b3_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 123434865 258046918656 inner2Rg5 r4FreqC0).hi ≤ (2943899095537063462907892761153803815761987) := by decide +kernel
private lemma r4_b3_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 123434865 258046918656 inner2Rg0 r4FreqC1).hi ≤ (81741354233245565093077612872944) := by decide +kernel
private lemma r4_b3_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 123434865 258046918656 inner2Rg1 r4FreqC1).hi ≤ (38700409060931077590692187065663854) := by decide +kernel
private lemma r4_b3_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 123434865 258046918656 inner2Rg2 r4FreqC1).hi ≤ (382295774657592375926840110662363720) := by decide +kernel
private lemma r4_b3_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 123434865 258046918656 inner2Rg3 r4FreqC1).hi ≤ (1798762284652313651439219921270245382) := by decide +kernel
private lemma r4_b3_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 123434865 258046918656 inner2Rg4 r4FreqC1).hi ≤ (3650460279425411232422921588138207484) := by decide +kernel
private lemma r4_b3_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 123434865 258046918656 inner2Rg5 r4FreqC1).hi ≤ (997306628922803853277797395573782776) := by decide +kernel
private lemma r4_blk_3 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 3 inner2RadBlkDef) 11008 8 123434865 258046918656 r4FreqG).hi ≤ 299792327761065408087696728289033771286528 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_3 _ _ _ _ _ inner2RData_eq_3, r4FreqG_chunks]
  simp only [r4_fast_append]
  have hc0 := r4_rows_chunk_hi (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 r4FreqC0 (3725620934375293911726247228496614460094) (-550897895688181772417840328970389454242659) (-5647765818908538343532092091241549298449662) (4099523273312217649570901765423268484777278) (-548857531423625618197936710928642984849076) (2943899095537063462907892761153803815761987) r4_b3_g0_c0 r4_b3_g1_c0 r4_b3_g2_c0 r4_b3_g3_c0 r4_b3_g4_c0 r4_b3_g5_c0
  have hc1 := r4_rows_chunk_hi (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 r4FreqC1 (81741354233245565093077612872944) (38700409060931077590692187065663854) (382295774657592375926840110662363720) (1798762284652313651439219921270245382) (3650460279425411232422921588138207484) (997306628922803853277797395573782776) r4_b3_g0_c1 r4_b3_g1_c1 r4_b3_g2_c1 r4_b3_g3_c1 r4_b3_g4_c1 r4_b3_g5_c1
  omega

private lemma r4_b4_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 123434865 258046918656 inner2Rg0 r4FreqC0).hi ≤ (6746511795915089144909459843168082571216) := by decide +kernel
private lemma r4_b4_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 123434865 258046918656 inner2Rg1 r4FreqC0).hi ≤ (-806824247866878856898247800069965716073369) := by decide +kernel
private lemma r4_b4_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 123434865 258046918656 inner2Rg2 r4FreqC0).hi ≤ (-8030003262505637551114139760251209311370152) := by decide +kernel
private lemma r4_b4_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 123434865 258046918656 inner2Rg3 r4FreqC0).hi ≤ (5907758119303973423854475448649729804833126) := by decide +kernel
private lemma r4_b4_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 123434865 258046918656 inner2Rg4 r4FreqC0).hi ≤ (-979126913611188300012938004154667243333584) := by decide +kernel
private lemma r4_b4_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 123434865 258046918656 inner2Rg5 r4FreqC0).hi ≤ (4329632946985119283041296803618920569592145) := by decide +kernel
private lemma r4_b4_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 123434865 258046918656 inner2Rg0 r4FreqC1).hi ≤ (149081393239263006348797387286356) := by decide +kernel
private lemma r4_b4_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 123434865 258046918656 inner2Rg1 r4FreqC1).hi ≤ (56698849638326865560715890144237404) := by decide +kernel
private lemma r4_b4_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 123434865 258046918656 inner2Rg2 r4FreqC1).hi ≤ (544850569617077770962715400825261916) := by decide +kernel
private lemma r4_b4_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 123434865 258046918656 inner2Rg3 r4FreqC1).hi ≤ (2547158715251648763692215398042620846) := by decide +kernel
private lemma r4_b4_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 123434865 258046918656 inner2Rg4 r4FreqC1).hi ≤ (5253691055045023560270798216622554030) := by decide +kernel
private lemma r4_b4_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 123434865 258046918656 inner2Rg5 r4FreqC1).hi ≤ (1431251255720304711140463811451856678) := by decide +kernel
private lemma r4_blk_4 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 4 inner2RadBlkDef) 11008 8 123434865 258046918656 r4FreqG).hi ≤ 428420682740421660121360722513300364984320 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_4 _ _ _ _ _ inner2RData_eq_4, r4FreqG_chunks]
  simp only [r4_fast_append]
  have hc0 := r4_rows_chunk_hi (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 r4FreqC0 (6746511795915089144909459843168082571216) (-806824247866878856898247800069965716073369) (-8030003262505637551114139760251209311370152) (5907758119303973423854475448649729804833126) (-979126913611188300012938004154667243333584) (4329632946985119283041296803618920569592145) r4_b4_g0_c0 r4_b4_g1_c0 r4_b4_g2_c0 r4_b4_g3_c0 r4_b4_g4_c0 r4_b4_g5_c0
  have hc1 := r4_rows_chunk_hi (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 r4FreqC1 (149081393239263006348797387286356) (56698849638326865560715890144237404) (544850569617077770962715400825261916) (2547158715251648763692215398042620846) (5253691055045023560270798216622554030) (1431251255720304711140463811451856678) r4_b4_g0_c1 r4_b4_g1_c1 r4_b4_g2_c1 r4_b4_g3_c1 r4_b4_g4_c1 r4_b4_g5_c1
  omega

private lemma r4_b5_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 123434865 258046918656 inner2Rg0 r4FreqC0).hi ≤ (26376391945402524790430533563314670163606) := by decide +kernel
private lemma r4_b5_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 123434865 258046918656 inner2Rg1 r4FreqC0).hi ≤ (-2291269085071660484158309129070481435831289) := by decide +kernel
private lemma r4_b5_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 123434865 258046918656 inner2Rg2 r4FreqC0).hi ≤ (-21413335401165766555893528723532135662272695) := by decide +kernel
private lemma r4_b5_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 123434865 258046918656 inner2Rg3 r4FreqC0).hi ≤ (16217067207170933326253482052798362843044843) := by decide +kernel
private lemma r4_b5_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 123434865 258046918656 inner2Rg4 r4FreqC0).hi ≤ (-3792253569842343826391391145354594713089965) := by decide +kernel
private lemma r4_b5_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 123434865 258046918656 inner2Rg5 r4FreqC0).hi ≤ (12408651599225238740058962480585669478426559) := by decide +kernel
private lemma r4_b5_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 123434865 258046918656 inner2Rg0 r4FreqC1).hi ≤ (534994471709179033479948237199576) := by decide +kernel
private lemma r4_b5_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 123434865 258046918656 inner2Rg1 r4FreqC1).hi ≤ (144737645764772298144339209675068578) := by decide +kernel
private lemma r4_b5_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 123434865 258046918656 inner2Rg2 r4FreqC1).hi ≤ (1310891964133795796294807801423601324) := by decide +kernel
private lemma r4_b5_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 123434865 258046918656 inner2Rg3 r4FreqC1).hi ≤ (6036202907258888200447784900749495286) := by decide +kernel
private lemma r4_b5_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 123434865 258046918656 inner2Rg4 r4FreqC1).hi ≤ (12921245390281903814438765799402214886) := by decide +kernel
private lemma r4_b5_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 123434865 258046918656 inner2Rg5 r4FreqC1).hi ≤ (3496646469784879898076813526456796722) := by decide +kernel
private lemma r4_blk_5 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 5 inner2RadBlkDef) 11008 8 123434865 258046918656 r4FreqG).hi ≤ 1155880247597761474420560753478729551839232 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_5 _ _ _ _ _ inner2RData_eq_5, r4FreqG_chunks]
  simp only [r4_fast_append]
  have hc0 := r4_rows_chunk_hi (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 r4FreqC0 (26376391945402524790430533563314670163606) (-2291269085071660484158309129070481435831289) (-21413335401165766555893528723532135662272695) (16217067207170933326253482052798362843044843) (-3792253569842343826391391145354594713089965) (12408651599225238740058962480585669478426559) r4_b5_g0_c0 r4_b5_g1_c0 r4_b5_g2_c0 r4_b5_g3_c0 r4_b5_g4_c0 r4_b5_g5_c0
  have hc1 := r4_rows_chunk_hi (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 r4FreqC1 (534994471709179033479948237199576) (144737645764772298144339209675068578) (1310891964133795796294807801423601324) (6036202907258888200447784900749495286) (12921245390281903814438765799402214886) (3496646469784879898076813526456796722) r4_b5_g0_c1 r4_b5_g1_c1 r4_b5_g2_c1 r4_b5_g3_c1 r4_b5_g4_c1 r4_b5_g5_c1
  omega

private lemma r4_b6_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 123434865 258046918656 inner2Rg0 r4FreqC0).hi ≤ (51939470451296781908336649435406655959717) := by decide +kernel
private lemma r4_b6_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 123434865 258046918656 inner2Rg1 r4FreqC0).hi ≤ (-3248486839713437874437914245063395502198564) := by decide +kernel
private lemma r4_b6_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 123434865 258046918656 inner2Rg2 r4FreqC0).hi ≤ (-27416502034976961948450034970669155370416161) := by decide +kernel
private lemma r4_b6_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 123434865 258046918656 inner2Rg3 r4FreqC0).hi ≤ (21779743492235896377742041691845427337463786) := by decide +kernel
private lemma r4_b6_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 123434865 258046918656 inner2Rg4 r4FreqC0).hi ≤ (-7514960936122065609142590007421048909764361) := by decide +kernel
private lemma r4_b6_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 123434865 258046918656 inner2Rg5 r4FreqC0).hi ≤ (17859419147775834426506856883925606772560740) := by decide +kernel
private lemma r4_b6_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 123434865 258046918656 inner2Rg0 r4FreqC1).hi ≤ (998434943924565833748791557310002) := by decide +kernel
private lemma r4_b6_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 123434865 258046918656 inner2Rg1 r4FreqC1).hi ≤ (188725306385375652672234498487502590) := by decide +kernel
private lemma r4_b6_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 123434865 258046918656 inner2Rg2 r4FreqC1).hi ≤ (1554998703804015822169437286233933212) := by decide +kernel
private lemma r4_b6_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 123434865 258046918656 inner2Rg3 r4FreqC1).hi ≤ (6963793768003288227872699636374282646) := by decide +kernel
private lemma r4_b6_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 123434865 258046918656 inner2Rg4 r4FreqC1).hi ≤ (15921515707206377706153416496228164736) := by decide +kernel
private lemma r4_b6_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 123434865 258046918656 inner2Rg5 r4FreqC1).hi ≤ (4255916527156896057416855344285988066) := by decide +kernel
private lemma r4_blk_6 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 6 inner2RadBlkDef) 11008 8 123434865 258046918656 r4FreqG).hi ≤ 1512000898669886748512321408360419214491648 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_6 _ _ _ _ _ inner2RData_eq_6, r4FreqG_chunks]
  simp only [r4_fast_append]
  have hc0 := r4_rows_chunk_hi (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 r4FreqC0 (51939470451296781908336649435406655959717) (-3248486839713437874437914245063395502198564) (-27416502034976961948450034970669155370416161) (21779743492235896377742041691845427337463786) (-7514960936122065609142590007421048909764361) (17859419147775834426506856883925606772560740) r4_b6_g0_c0 r4_b6_g1_c0 r4_b6_g2_c0 r4_b6_g3_c0 r4_b6_g4_c0 r4_b6_g5_c0
  have hc1 := r4_rows_chunk_hi (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 r4FreqC1 (998434943924565833748791557310002) (188725306385375652672234498487502590) (1554998703804015822169437286233933212) (6963793768003288227872699636374282646) (15921515707206377706153416496228164736) (4255916527156896057416855344285988066) r4_b6_g0_c1 r4_b6_g1_c1 r4_b6_g2_c1 r4_b6_g3_c1 r4_b6_g4_c1 r4_b6_g5_c1
  omega

private lemma r4_b7_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 123434865 258046918656 inner2Rg0 r4FreqC0).hi ≤ (35689381493010367100590713375857156864164) := by decide +kernel
private lemma r4_b7_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 123434865 258046918656 inner2Rg1 r4FreqC0).hi ≤ (-1857240651533247259871286202470140946967848) := by decide +kernel
private lemma r4_b7_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 123434865 258046918656 inner2Rg2 r4FreqC0).hi ≤ (-14389734427919358476212657868022865338454332) := by decide +kernel
private lemma r4_b7_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 123434865 258046918656 inner2Rg3 r4FreqC0).hi ≤ (11904990977272220007708419824693910541521298) := by decide +kernel
private lemma r4_b7_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 123434865 258046918656 inner2Rg4 r4FreqC0).hi ≤ (-5223350019291595555972796973072358324906432) := by decide +kernel
private lemma r4_b7_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 123434865 258046918656 inner2Rg5 r4FreqC0).hi ≤ (10339185610710045148711504525370763339876746) := by decide +kernel
private lemma r4_b7_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 123434865 258046918656 inner2Rg0 r4FreqC1).hi ≤ (799278227858590410065132468229540) := by decide +kernel
private lemma r4_b7_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 123434865 258046918656 inner2Rg1 r4FreqC1).hi ≤ (123542706118881437589793636838938946) := by decide +kernel
private lemma r4_b7_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 123434865 258046918656 inner2Rg2 r4FreqC1).hi ≤ (941511777587839412918169790243424626) := by decide +kernel
private lemma r4_b7_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 123434865 258046918656 inner2Rg3 r4FreqC1).hi ≤ (4096477981992748750998435411479441178) := by decide +kernel
private lemma r4_b7_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 123434865 258046918656 inner2Rg4 r4FreqC1).hi ≤ (9975975259926589023075143960046220718) := by decide +kernel
private lemma r4_b7_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 123434865 258046918656 inner2Rg5 r4FreqC1).hi ≤ (2635039595409714297643103058694615074) := by decide +kernel
private lemma r4_blk_7 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 7 inner2RadBlkDef) 11008 8 123434865 258046918656 r4FreqG).hi ≤ 810001854019977690228795561101815235739648 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_7 _ _ _ _ _ inner2RData_eq_7, r4FreqG_chunks]
  simp only [r4_fast_append]
  have hc0 := r4_rows_chunk_hi (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 r4FreqC0 (35689381493010367100590713375857156864164) (-1857240651533247259871286202470140946967848) (-14389734427919358476212657868022865338454332) (11904990977272220007708419824693910541521298) (-5223350019291595555972796973072358324906432) (10339185610710045148711504525370763339876746) r4_b7_g0_c0 r4_b7_g1_c0 r4_b7_g2_c0 r4_b7_g3_c0 r4_b7_g4_c0 r4_b7_g5_c0
  have hc1 := r4_rows_chunk_hi (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 r4FreqC1 (799278227858590410065132468229540) (123542706118881437589793636838938946) (941511777587839412918169790243424626) (4096477981992748750998435411479441178) (9975975259926589023075143960046220718) (2635039595409714297643103058694615074) r4_b7_g0_c1 r4_b7_g1_c1 r4_b7_g2_c1 r4_b7_g3_c1 r4_b7_g4_c1 r4_b7_g5_c1
  omega

private lemma r4_b8_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 123434865 258046918656 inner2Rg0 r4FreqC0).hi ≤ (31185188926206224758253404471089070913199) := by decide +kernel
private lemma r4_b8_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 123434865 258046918656 inner2Rg1 r4FreqC0).hi ≤ (-1488491593994228254547392983852537723556299) := by decide +kernel
private lemma r4_b8_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 123434865 258046918656 inner2Rg2 r4FreqC0).hi ≤ (-10950400003985640201171521478210783500303655) := by decide +kernel
private lemma r4_b8_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 123434865 258046918656 inner2Rg3 r4FreqC0).hi ≤ (9284820449709725375551671043737844240609564) := by decide +kernel
private lemma r4_b8_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 123434865 258046918656 inner2Rg4 r4FreqC0).hi ≤ (-4601124112326722376127095097874841486183873) := by decide +kernel
private lemma r4_b8_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 123434865 258046918656 inner2Rg5 r4FreqC0).hi ≤ (8348502505453729112513246027927357910375171) := by decide +kernel
private lemma r4_b8_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 123434865 258046918656 inner2Rg0 r4FreqC1).hi ≤ (735190852669121694625008470077626) := by decide +kernel
private lemma r4_b8_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 123434865 258046918656 inner2Rg1 r4FreqC1).hi ≤ (102845795290895319344976596542767708) := by decide +kernel
private lemma r4_b8_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 123434865 258046918656 inner2Rg2 r4FreqC1).hi ≤ (747676138356168735784212704300355388) := by decide +kernel
private lemma r4_b8_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 123434865 258046918656 inner2Rg3 r4FreqC1).hi ≤ (3190485290876031601031077189051014362) := by decide +kernel
private lemma r4_b8_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 123434865 258046918656 inner2Rg4 r4FreqC1).hi ≤ (8098200453637588753480558452237574564) := by decide +kernel
private lemma r4_b8_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 123434865 258046918656 inner2Rg5 r4FreqC1).hi ≤ (2122435023797692094760907273919058666) := by decide +kernel
private lemma r4_blk_8 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 8 inner2RadBlkDef) 11008 8 123434865 258046918656 r4FreqG).hi ≤ 624850316316541716073005214676474218414080 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_8 _ _ _ _ _ inner2RData_eq_8, r4FreqG_chunks]
  simp only [r4_fast_append]
  have hc0 := r4_rows_chunk_hi (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 r4FreqC0 (31185188926206224758253404471089070913199) (-1488491593994228254547392983852537723556299) (-10950400003985640201171521478210783500303655) (9284820449709725375551671043737844240609564) (-4601124112326722376127095097874841486183873) (8348502505453729112513246027927357910375171) r4_b8_g0_c0 r4_b8_g1_c0 r4_b8_g2_c0 r4_b8_g3_c0 r4_b8_g4_c0 r4_b8_g5_c0
  have hc1 := r4_rows_chunk_hi (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 r4FreqC1 (735190852669121694625008470077626) (102845795290895319344976596542767708) (747676138356168735784212704300355388) (3190485290876031601031077189051014362) (8098200453637588753480558452237574564) (2122435023797692094760907273919058666) r4_b8_g0_c1 r4_b8_g1_c1 r4_b8_g2_c1 r4_b8_g3_c1 r4_b8_g4_c1 r4_b8_g5_c1
  omega

private lemma r4_b9_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 123434865 258046918656 inner2Rg0 r4FreqC0).hi ≤ (75985621957740738389061425507148332221942) := by decide +kernel
private lemma r4_b9_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 123434865 258046918656 inner2Rg1 r4FreqC0).hi ≤ (-3299177689404822763676153048426616663363030) := by decide +kernel
private lemma r4_b9_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 123434865 258046918656 inner2Rg2 r4FreqC0).hi ≤ (-22646816430777869592391415667882527099535825) := by decide +kernel
private lemma r4_b9_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 123434865 258046918656 inner2Rg3 r4FreqC0).hi ≤ (19837038268624529889476460177545014355827566) := by decide +kernel
private lemma r4_b9_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 123434865 258046918656 inner2Rg4 r4FreqC0).hi ≤ (-11335244329584913187702344056550832512939505) := by decide +kernel
private lemma r4_b9_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 123434865 258046918656 inner2Rg5 r4FreqC0).hi ≤ (18685424625741369139374601457685474694810088) := by decide +kernel
private lemma r4_b9_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 123434865 258046918656 inner2Rg0 r4FreqC1).hi ≤ (1638815952341262309713426110222320) := by decide +kernel
private lemma r4_b9_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 123434865 258046918656 inner2Rg1 r4FreqC1).hi ≤ (204707819944993025572438382061311714) := by decide +kernel
private lemma r4_b9_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 123434865 258046918656 inner2Rg2 r4FreqC1).hi ≤ (1397645981342279537581903889203350390) := by decide +kernel
private lemma r4_b9_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 123434865 258046918656 inner2Rg3 r4FreqC1).hi ≤ (5792632749602265110536151022002403680) := by decide +kernel
private lemma r4_b9_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 123434865 258046918656 inner2Rg4 r4FreqC1).hi ≤ (15612143501137854255406394439791710366) := by decide +kernel
private lemma r4_b9_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 123434865 258046918656 inner2Rg5 r4FreqC1).hi ≤ (4046470067122997265159658596327612844) := by decide +kernel
private lemma r4_blk_9 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 9 inner2RadBlkDef) 11008 8 123434865 258046918656 r4FreqG).hi ≤ 1317966220241063558270422422462298991886336 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_9 _ _ _ _ _ inner2RData_eq_9, r4FreqG_chunks]
  simp only [r4_fast_append]
  have hc0 := r4_rows_chunk_hi (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 r4FreqC0 (75985621957740738389061425507148332221942) (-3299177689404822763676153048426616663363030) (-22646816430777869592391415667882527099535825) (19837038268624529889476460177545014355827566) (-11335244329584913187702344056550832512939505) (18685424625741369139374601457685474694810088) r4_b9_g0_c0 r4_b9_g1_c0 r4_b9_g2_c0 r4_b9_g3_c0 r4_b9_g4_c0 r4_b9_g5_c0
  have hc1 := r4_rows_chunk_hi (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 r4FreqC1 (1638815952341262309713426110222320) (204707819944993025572438382061311714) (1397645981342279537581903889203350390) (5792632749602265110536151022002403680) (15612143501137854255406394439791710366) (4046470067122997265159658596327612844) r4_b9_g0_c1 r4_b9_g1_c1 r4_b9_g2_c1 r4_b9_g3_c1 r4_b9_g4_c1 r4_b9_g5_c1
  omega

private lemma r4_b10_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 123434865 258046918656 inner2Rg0 r4FreqC0).hi ≤ (1720243899823019193464076482345066541322) := by decide +kernel
private lemma r4_b10_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 123434865 258046918656 inner2Rg1 r4FreqC0).hi ≤ (-70715268868734701596880697112191319533888) := by decide +kernel
private lemma r4_b10_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 123434865 258046918656 inner2Rg2 r4FreqC0).hi ≤ (-462972189611784595373604817229627985487008) := by decide +kernel
private lemma r4_b10_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 123434865 258046918656 inner2Rg3 r4FreqC0).hi ≤ (414630034186838892608962887902831536275754) := by decide +kernel
private lemma r4_b10_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 123434865 258046918656 inner2Rg4 r4FreqC0).hi ≤ (-258426273636737686501342548473572765936744) := by decide +kernel
private lemma r4_b10_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 123434865 258046918656 inner2Rg5 r4FreqC0).hi ≤ (403080425831760750640175392797455393302934) := by decide +kernel
private lemma r4_b10_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 123434865 258046918656 inner2Rg0 r4FreqC1).hi ≤ (43923272519523072649694961366386) := by decide +kernel
private lemma r4_b10_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 123434865 258046918656 inner2Rg1 r4FreqC1).hi ≤ (5130849204724005348887303710676874) := by decide +kernel
private lemma r4_b10_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 123434865 258046918656 inner2Rg2 r4FreqC1).hi ≤ (33556351173082478887328726609364246) := by decide +kernel
private lemma r4_b10_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 123434865 258046918656 inner2Rg3 r4FreqC1).hi ≤ (136002191741541752289555911970009080) := by decide +kernel
private lemma r4_b10_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 123434865 258046918656 inner2Rg4 r4FreqC1).hi ≤ (383199682925544309019484046650659170) := by decide +kernel
private lemma r4_b10_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 123434865 258046918656 inner2Rg5 r4FreqC1).hi ≤ (98521442067215290695083902222060354) := by decide +kernel
private lemma r4_blk_10 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 10 inner2RadBlkDef) 11008 8 123434865 258046918656 r4FreqG).hi ≤ 27332805641707610584391112778612213809152 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_10 _ _ _ _ _ inner2RData_eq_10, r4FreqG_chunks]
  simp only [r4_fast_append]
  have hc0 := r4_rows_chunk_hi (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 r4FreqC0 (1720243899823019193464076482345066541322) (-70715268868734701596880697112191319533888) (-462972189611784595373604817229627985487008) (414630034186838892608962887902831536275754) (-258426273636737686501342548473572765936744) (403080425831760750640175392797455393302934) r4_b10_g0_c0 r4_b10_g1_c0 r4_b10_g2_c0 r4_b10_g3_c0 r4_b10_g4_c0 r4_b10_g5_c0
  have hc1 := r4_rows_chunk_hi (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 r4FreqC1 (43923272519523072649694961366386) (5130849204724005348887303710676874) (33556351173082478887328726609364246) (136002191741541752289555911970009080) (383199682925544309019484046650659170) (98521442067215290695083902222060354) r4_b10_g0_c1 r4_b10_g1_c1 r4_b10_g2_c1 r4_b10_g3_c1 r4_b10_g4_c1 r4_b10_g5_c1
  omega

private lemma r4_b11_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 123434865 258046918656 inner2Rg0 r4FreqC0).hi ≤ (69410748949879397418720952593350762700207) := by decide +kernel
private lemma r4_b11_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 123434865 258046918656 inner2Rg1 r4FreqC0).hi ≤ (-2747549022960805575731184629372027624340184) := by decide +kernel
private lemma r4_b11_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 123434865 258046918656 inner2Rg2 r4FreqC0).hi ≤ (-17329280793246629039115153968612725761475933) := by decide +kernel
private lemma r4_b11_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 123434865 258046918656 inner2Rg3 r4FreqC0).hi ≤ (15787824279625928657642845171116796487434858) := by decide +kernel
private lemma r4_b11_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 123434865 258046918656 inner2Rg4 r4FreqC0).hi ≤ (-10484238743620557417047883624812506566949861) := by decide +kernel
private lemma r4_b11_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 123434865 258046918656 inner2Rg5 r4FreqC0).hi ≤ (15738601031052349689966488435854794015317355) := by decide +kernel
private lemma r4_b11_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 123434865 258046918656 inner2Rg0 r4FreqC1).hi ≤ (1580028936979856477872788954975682) := by decide +kernel
private lemma r4_b11_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 123434865 258046918656 inner2Rg1 r4FreqC1).hi ≤ (176008167289297017688642053315860522) := by decide +kernel
private lemma r4_b11_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 123434865 258046918656 inner2Rg2 r4FreqC1).hi ≤ (1113319409367016830348487256837400014) := by decide +kernel
private lemma r4_b11_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 123434865 258046918656 inner2Rg3 r4FreqC1).hi ≤ (4427529740805348156828349279891092220) := by decide +kernel
private lemma r4_b11_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 123434865 258046918656 inner2Rg4 r4FreqC1).hi ≤ (12941586347832638923830587863231201994) := by decide +kernel
private lemma r4_b11_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 123434865 258046918656 inner2Rg5 r4FreqC1).hi ≤ (3305614476122704208352097411577456420) := by decide +kernel
private lemma r4_blk_11 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 11 inner2RadBlkDef) 11008 8 123434865 258046918656 r4FreqG).hi ≤ 1035365844325552159425331156443606001123328 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_11 _ _ _ _ _ inner2RData_eq_11, r4FreqG_chunks]
  simp only [r4_fast_append]
  have hc0 := r4_rows_chunk_hi (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 r4FreqC0 (69410748949879397418720952593350762700207) (-2747549022960805575731184629372027624340184) (-17329280793246629039115153968612725761475933) (15787824279625928657642845171116796487434858) (-10484238743620557417047883624812506566949861) (15738601031052349689966488435854794015317355) r4_b11_g0_c0 r4_b11_g1_c0 r4_b11_g2_c0 r4_b11_g3_c0 r4_b11_g4_c0 r4_b11_g5_c0
  have hc1 := r4_rows_chunk_hi (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 r4FreqC1 (1580028936979856477872788954975682) (176008167289297017688642053315860522) (1113319409367016830348487256837400014) (4427529740805348156828349279891092220) (12941586347832638923830587863231201994) (3305614476122704208352097411577456420) r4_b11_g0_c1 r4_b11_g1_c1 r4_b11_g2_c1 r4_b11_g3_c1 r4_b11_g4_c1 r4_b11_g5_c1
  omega

private lemma r4_b12_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 123434865 258046918656 inner2Rg0 r4FreqC0).hi ≤ (13138378024152278500092375336681181992671) := by decide +kernel
private lemma r4_b12_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 123434865 258046918656 inner2Rg1 r4FreqC0).hi ≤ (-500231409217324806497235774600926496978661) := by decide +kernel
private lemma r4_b12_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 123434865 258046918656 inner2Rg2 r4FreqC0).hi ≤ (-3023712371222115700008342246957327552791254) := by decide +kernel
private lemma r4_b12_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 123434865 258046918656 inner2Rg3 r4FreqC0).hi ≤ (2808832608972886578827471031549413978173180) := by decide +kernel
private lemma r4_b12_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 123434865 258046918656 inner2Rg4 r4FreqC0).hi ≤ (-1995935407828203265311314805420890992527411) := by decide +kernel
private lemma r4_b12_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 123434865 258046918656 inner2Rg5 r4FreqC0).hi ≤ (2881032556280429985172224951345962356858788) := by decide +kernel
private lemma r4_b12_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 123434865 258046918656 inner2Rg0 r4FreqC1).hi ≤ (338885348987595468150311217167548) := by decide +kernel
private lemma r4_b12_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 123434865 258046918656 inner2Rg1 r4FreqC1).hi ≤ (35902814939923652334529312082290264) := by decide +kernel
private lemma r4_b12_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 123434865 258046918656 inner2Rg2 r4FreqC1).hi ≤ (218513359234444464089145740773431246) := by decide +kernel
private lemma r4_b12_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 123434865 258046918656 inner2Rg3 r4FreqC1).hi ≤ (848747086221896624606780083549741744) := by decide +kernel
private lemma r4_b12_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 123434865 258046918656 inner2Rg4 r4FreqC1).hi ≤ (2594155732529737070925626188364190078) := by decide +kernel
private lemma r4_b12_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 123434865 258046918656 inner2Rg5 r4FreqC1).hi ≤ (657485781162846915373716566164929784) := by decide +kernel
private lemma r4_blk_12 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 12 inner2RadBlkDef) 11008 8 123434865 258046918656 r4FreqG).hi ≤ 183230989759458356077789512679562101653504 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_12 _ _ _ _ _ inner2RData_eq_12, r4FreqG_chunks]
  simp only [r4_fast_append]
  have hc0 := r4_rows_chunk_hi (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 r4FreqC0 (13138378024152278500092375336681181992671) (-500231409217324806497235774600926496978661) (-3023712371222115700008342246957327552791254) (2808832608972886578827471031549413978173180) (-1995935407828203265311314805420890992527411) (2881032556280429985172224951345962356858788) r4_b12_g0_c0 r4_b12_g1_c0 r4_b12_g2_c0 r4_b12_g3_c0 r4_b12_g4_c0 r4_b12_g5_c0
  have hc1 := r4_rows_chunk_hi (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 r4FreqC1 (338885348987595468150311217167548) (35902814939923652334529312082290264) (218513359234444464089145740773431246) (848747086221896624606780083549741744) (2594155732529737070925626188364190078) (657485781162846915373716566164929784) r4_b12_g0_c1 r4_b12_g1_c1 r4_b12_g2_c1 r4_b12_g3_c1 r4_b12_g4_c1 r4_b12_g5_c1
  omega

lemma r4_blks_ok : ∀ i (hi : i < 13),
    (evalInner2RadBlockQuad2 (inner2RBlks.getD i inner2RadBlkDef) 11008 8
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
