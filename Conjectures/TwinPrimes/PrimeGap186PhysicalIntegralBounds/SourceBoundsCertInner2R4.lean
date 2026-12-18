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
private def inner2Rg3 : List (Fin 11) := [⟨3, by decide⟩]
private def inner2Rg4 : List (Fin 11) := [⟨4, by decide⟩]
private def inner2Rg5 : List (Fin 11) := [⟨5, by decide⟩, ⟨6, by decide⟩]
private def inner2Rg6 : List (Fin 11) := [⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩]
private lemma inner2Rg_eq : inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3 ++ inner2Rg4 ++ inner2Rg5 ++ inner2Rg6 = List.finRange 11 := by decide +kernel

private lemma r4_rows_chunk_hi (blk : Inner2RadBlk) (rData : List (List IBox × ℤ × ℤ))
    (fg : List (ℕ × List (List CBox2))) (h0 h1 h2 h3 h4 h5 h6 : ℤ)
    (b0 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 123434865 258046918656 inner2Rg0 fg).hi ≤ h0)
    (b1 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 123434865 258046918656 inner2Rg1 fg).hi ≤ h1)
    (b2 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 123434865 258046918656 inner2Rg2 fg).hi ≤ h2)
    (b3 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 123434865 258046918656 inner2Rg3 fg).hi ≤ h3)
    (b4 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 123434865 258046918656 inner2Rg4 fg).hi ≤ h4)
    (b5 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 123434865 258046918656 inner2Rg5 fg).hi ≤ h5)
    (b6 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 123434865 258046918656 inner2Rg6 fg).hi ≤ h6)
    : (evalInner2RadBlockQuad2FastWithRData blk rData 11008 16 123434865 258046918656 fg).hi ≤ h0 + h1 + h2 + h3 + h4 + h5 + h6 := by
  rw [← evalInner2RadBlockQuad2Rows_all, ← inner2Rg_eq]
  have a6 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 123434865 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3 ++ inner2Rg4 ++ inner2Rg5) inner2Rg6 fg
  have a5 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 123434865 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3 ++ inner2Rg4) inner2Rg5 fg
  have a4 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 123434865 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3) inner2Rg4 fg
  have a3 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 123434865 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2) inner2Rg3 fg
  have a2 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 123434865 258046918656 (inner2Rg0 ++ inner2Rg1) inner2Rg2 fg
  have a1 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 123434865 258046918656 inner2Rg0 inner2Rg1 fg
  omega

private lemma r4_fast_append (blk : Inner2RadBlk) (rData : List (List IBox × ℤ × ℤ))
    (xs ys : List (ℕ × List (List CBox2))) :
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 16 123434865 258046918656 (xs ++ ys)).hi =
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 16 123434865 258046918656 xs).hi +
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 16 123434865 258046918656 ys).hi := by
  rw [← evalInner2RadBlockQuad2Rows_all, ← evalInner2RadBlockQuad2Rows_all, ← evalInner2RadBlockQuad2Rows_all,
      evalInner2RadBlockQuad2Rows_freq_append]
  rfl

private lemma r4_b0_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 123434865 258046918656 inner2Rg0 r4FreqC0).hi ≤ (-2456581604314371175585083565301691798685) := by decide +kernel
private lemma r4_b0_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 123434865 258046918656 inner2Rg1 r4FreqC0).hi ≤ (-897479265289707579682368878756143414285976) := by decide +kernel
private lemma r4_b0_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 123434865 258046918656 inner2Rg2 r4FreqC0).hi ≤ (-10717485430164078189518627170685694194634680) := by decide +kernel
private lemma r4_b0_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 123434865 258046918656 inner2Rg3 r4FreqC0).hi ≤ (10848433159191742933539351007042904543501655) := by decide +kernel
private lemma r4_b0_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 123434865 258046918656 inner2Rg4 r4FreqC0).hi ≤ (-3572508446509326199890621968468906494141331) := by decide +kernel
private lemma r4_b0_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 123434865 258046918656 inner2Rg5 r4FreqC0).hi ≤ (-14162055081433964975949927705212566341573371) := by decide +kernel
private lemma r4_b0_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 123434865 258046918656 inner2Rg6 r4FreqC0).hi ≤ (19059520194928877161651378394435514796254189) := by decide +kernel
private lemma r4_b0_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 123434865 258046918656 inner2Rg0 r4FreqC1).hi ≤ (50025768108031022250824976173252) := by decide +kernel
private lemma r4_b0_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 123434865 258046918656 inner2Rg1 r4FreqC1).hi ≤ (60657937069040370558087765305192356) := by decide +kernel
private lemma r4_b0_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 123434865 258046918656 inner2Rg2 r4FreqC1).hi ≤ (691786087355326472769398724341834548) := by decide +kernel
private lemma r4_b0_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 123434865 258046918656 inner2Rg3 r4FreqC1).hi ≤ (1694985424241933424835062177082504622) := by decide +kernel
private lemma r4_b0_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 123434865 258046918656 inner2Rg4 r4FreqC1).hi ≤ (1652594829944841551466924563205512238) := by decide +kernel
private lemma r4_b0_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 123434865 258046918656 inner2Rg5 r4FreqC1).hi ≤ (3176129211524974541231305415920848146) := by decide +kernel
private lemma r4_b0_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 123434865 258046918656 inner2Rg6 r4FreqC1).hi ≤ (4874684604854024265282012782872254422) := by decide +kernel
private lemma r4_blk_0 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 0 inner2RadBlkDef) 11008 16 123434865 258046918656 r4FreqG).hi ≤ 556269373001608284850303291688124757835776 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_0 _ _ _ _ _ inner2RData_eq_0, r4FreqG_chunks]
  simp only [r4_fast_append]
  have hc0 := r4_rows_chunk_hi (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 r4FreqC0 (-2456581604314371175585083565301691798685) (-897479265289707579682368878756143414285976) (-10717485430164078189518627170685694194634680) (10848433159191742933539351007042904543501655) (-3572508446509326199890621968468906494141331) (-14162055081433964975949927705212566341573371) (19059520194928877161651378394435514796254189) r4_b0_g0_c0 r4_b0_g1_c0 r4_b0_g2_c0 r4_b0_g3_c0 r4_b0_g4_c0 r4_b0_g5_c0 r4_b0_g6_c0
  have hc1 := r4_rows_chunk_hi (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 r4FreqC1 (50025768108031022250824976173252) (60657937069040370558087765305192356) (691786087355326472769398724341834548) (1694985424241933424835062177082504622) (1652594829944841551466924563205512238) (3176129211524974541231305415920848146) (4874684604854024265282012782872254422) r4_b0_g0_c1 r4_b0_g1_c1 r4_b0_g2_c1 r4_b0_g3_c1 r4_b0_g4_c1 r4_b0_g5_c1 r4_b0_g6_c1
  omega

private lemma r4_b1_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 123434865 258046918656 inner2Rg0 r4FreqC0).hi ≤ (-128550611135653772458490955935336425623) := by decide +kernel
private lemma r4_b1_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 123434865 258046918656 inner2Rg1 r4FreqC0).hi ≤ (-393611649507721152635051942412822815812389) := by decide +kernel
private lemma r4_b1_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 123434865 258046918656 inner2Rg2 r4FreqC0).hi ≤ (-4536581173814543240042989012890391979264649) := by decide +kernel
private lemma r4_b1_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 123434865 258046918656 inner2Rg3 r4FreqC0).hi ≤ (4601099839807367388565511994206915046215243) := by decide +kernel
private lemma r4_b1_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 123434865 258046918656 inner2Rg4 r4FreqC0).hi ≤ (-1474281427845472507174286298337285849949263) := by decide +kernel
private lemma r4_b1_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 123434865 258046918656 inner2Rg5 r4FreqC0).hi ≤ (-6177440197098497308407258181933505431862256) := by decide +kernel
private lemma r4_b1_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 123434865 258046918656 inner2Rg6 r4FreqC0).hi ≤ (8217381378692487421784664937371765655975045) := by decide +kernel
private lemma r4_b1_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 123434865 258046918656 inner2Rg0 r4FreqC1).hi ≤ (2769151095457375085492793395894) := by decide +kernel
private lemma r4_b1_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 123434865 258046918656 inner2Rg1 r4FreqC1).hi ≤ (27837576290767336794727433255012970) := by decide +kernel
private lemma r4_b1_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 123434865 258046918656 inner2Rg2 r4FreqC1).hi ≤ (306995532735262443969344558905028374) := by decide +kernel
private lemma r4_b1_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 123434865 258046918656 inner2Rg3 r4FreqC1).hi ≤ (753387420418979433788066479247244856) := by decide +kernel
private lemma r4_b1_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 123434865 258046918656 inner2Rg4 r4FreqC1).hi ≤ (723575528904767997731399510208196112) := by decide +kernel
private lemma r4_b1_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 123434865 258046918656 inner2Rg5 r4FreqC1).hi ≤ (1413827476762479344450066324909502174) := by decide +kernel
private lemma r4_b1_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 123434865 258046918656 inner2Rg6 r4FreqC1).hi ≤ (2193485024899386696913025852922834284) := by decide +kernel
private lemma r4_blk_1 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 1 inner2RadBlkDef) 11008 16 123434865 258046918656 r4FreqG).hi ≤ 236566918609217396708097310924287233753088 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_1 _ _ _ _ _ inner2RData_eq_1, r4FreqG_chunks]
  simp only [r4_fast_append]
  have hc0 := r4_rows_chunk_hi (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 r4FreqC0 (-128550611135653772458490955935336425623) (-393611649507721152635051942412822815812389) (-4536581173814543240042989012890391979264649) (4601099839807367388565511994206915046215243) (-1474281427845472507174286298337285849949263) (-6177440197098497308407258181933505431862256) (8217381378692487421784664937371765655975045) r4_b1_g0_c0 r4_b1_g1_c0 r4_b1_g2_c0 r4_b1_g3_c0 r4_b1_g4_c0 r4_b1_g5_c0 r4_b1_g6_c0
  have hc1 := r4_rows_chunk_hi (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 r4FreqC1 (2769151095457375085492793395894) (27837576290767336794727433255012970) (306995532735262443969344558905028374) (753387420418979433788066479247244856) (723575528904767997731399510208196112) (1413827476762479344450066324909502174) (2193485024899386696913025852922834284) r4_b1_g0_c1 r4_b1_g1_c1 r4_b1_g2_c1 r4_b1_g3_c1 r4_b1_g4_c1 r4_b1_g5_c1 r4_b1_g6_c1
  omega

private lemma r4_b2_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 123434865 258046918656 inner2Rg0 r4FreqC0).hi ≤ (6497923489239639261346948167083000656470) := by decide +kernel
private lemma r4_b2_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 123434865 258046918656 inner2Rg1 r4FreqC0).hi ≤ (-1938936263579179527527983740865816733139058) := by decide +kernel
private lemma r4_b2_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 123434865 258046918656 inner2Rg2 r4FreqC0).hi ≤ (-21081370751534703722724414618178312407160830) := by decide +kernel
private lemma r4_b2_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 123434865 258046918656 inner2Rg3 r4FreqC0).hi ≤ (21453807762624923610800073537343992294695425) := by decide +kernel
private lemma r4_b2_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 123434865 258046918656 inner2Rg4 r4FreqC0).hi ≤ (-6549161650428460836867495581119129631899742) := by decide +kernel
private lemma r4_b2_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 123434865 258046918656 inner2Rg5 r4FreqC0).hi ≤ (-30202042240558082743815411994202062780295059) := by decide +kernel
private lemma r4_b2_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 123434865 258046918656 inner2Rg6 r4FreqC0).hi ≤ (39419239671162494449909789441763763618502527) := by decide +kernel
private lemma r4_b2_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 123434865 258046918656 inner2Rg0 r4FreqC1).hi ≤ (129236745121739366050345177588978) := by decide +kernel
private lemma r4_b2_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 123434865 258046918656 inner2Rg1 r4FreqC1).hi ≤ (120285524310655044095618024494203542) := by decide +kernel
private lemma r4_b2_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 123434865 258046918656 inner2Rg2 r4FreqC1).hi ≤ (1254305251317405568450535334328518876) := by decide +kernel
private lemma r4_b2_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 123434865 258046918656 inner2Rg3 r4FreqC1).hi ≤ (3086266380603204461820061308374793368) := by decide +kernel
private lemma r4_b2_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 123434865 258046918656 inner2Rg4 r4FreqC1).hi ≤ (2883905480832619276043534291981519226) := by decide +kernel
private lemma r4_b2_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 123434865 258046918656 inner2Rg5 r4FreqC1).hi ≤ (5809324612756837561221720441462058156) := by decide +kernel
private lemma r4_b2_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 123434865 258046918656 inner2Rg6 r4FreqC1).hi ≤ (9179891852972388294369957211226501928) := by decide +kernel
private lemma r4_blk_2 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 2 inner2RadBlkDef) 11008 16 123434865 258046918656 r4FreqG).hi ≤ 1108639066969272895049884295467455085543424 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_2 _ _ _ _ _ inner2RData_eq_2, r4FreqG_chunks]
  simp only [r4_fast_append]
  have hc0 := r4_rows_chunk_hi (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 r4FreqC0 (6497923489239639261346948167083000656470) (-1938936263579179527527983740865816733139058) (-21081370751534703722724414618178312407160830) (21453807762624923610800073537343992294695425) (-6549161650428460836867495581119129631899742) (-30202042240558082743815411994202062780295059) (39419239671162494449909789441763763618502527) r4_b2_g0_c0 r4_b2_g1_c0 r4_b2_g2_c0 r4_b2_g3_c0 r4_b2_g4_c0 r4_b2_g5_c0 r4_b2_g6_c0
  have hc1 := r4_rows_chunk_hi (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 r4FreqC1 (129236745121739366050345177588978) (120285524310655044095618024494203542) (1254305251317405568450535334328518876) (3086266380603204461820061308374793368) (2883905480832619276043534291981519226) (5809324612756837561221720441462058156) (9179891852972388294369957211226501928) r4_b2_g0_c1 r4_b2_g1_c1 r4_b2_g2_c1 r4_b2_g3_c1 r4_b2_g4_c1 r4_b2_g5_c1 r4_b2_g6_c1
  omega

private lemma r4_b3_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 123434865 258046918656 inner2Rg0 r4FreqC0).hi ≤ (3725620934375243776052552966647000483360) := by decide +kernel
private lemma r4_b3_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 123434865 258046918656 inner2Rg1 r4FreqC0).hi ≤ (-550897895688181970512280836893945503785512) := by decide +kernel
private lemma r4_b3_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 123434865 258046918656 inner2Rg2 r4FreqC0).hi ≤ (-5647765818908538875964893104030645712828018) := by decide +kernel
private lemma r4_b3_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 123434865 258046918656 inner2Rg3 r4FreqC0).hi ≤ (5768275521161230077985330945186529098854847) := by decide +kernel
private lemma r4_b3_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 123434865 258046918656 inner2Rg4 r4FreqC0).hi ≤ (-1668752247849013263352897618321149748932749) := by decide +kernel
private lemma r4_b3_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 123434865 258046918656 inner2Rg5 r4FreqC0).hi ≤ (-8527035186681536918154742424142181803016890) := by decide +kernel
private lemma r4_b3_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 123434865 258046918656 inner2Rg6 r4FreqC0).hi ≤ (10922076750794973661207800442197380652592896) := by decide +kernel
private lemma r4_b3_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 123434865 258046918656 inner2Rg0 r4FreqC1).hi ≤ (81741353368378109068227352178246) := by decide +kernel
private lemma r4_b3_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 123434865 258046918656 inner2Rg1 r4FreqC1).hi ≤ (38700409010175034906732213706246700) := by decide +kernel
private lemma r4_b3_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 123434865 258046918656 inner2Rg2 r4FreqC1).hi ≤ (382295774114294576790136892789144784) := by decide +kernel
private lemma r4_b3_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 123434865 258046918656 inner2Rg3 r4FreqC1).hi ≤ (943062675144630496954224282634206458) := by decide +kernel
private lemma r4_b3_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 123434865 258046918656 inner2Rg4 r4FreqC1).hi ≤ (855699606151290314492567303365503526) := by decide +kernel
private lemma r4_b3_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 123434865 258046918656 inner2Rg5 r4FreqC1).hi ≤ (1781318655191058859335336191556708410) := by decide +kernel
private lemma r4_b3_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 123434865 258046918656 inner2Rg6 r4FreqC1).hi ≤ (2866448246503731330364618043674979876) := by decide +kernel
private lemma r4_blk_3 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 3 inner2RadBlkDef) 11008 16 123434865 258046918656 r4FreqG).hi ≤ 299792327761065408087696728289033771286528 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_3 _ _ _ _ _ inner2RData_eq_3, r4FreqG_chunks]
  simp only [r4_fast_append]
  have hc0 := r4_rows_chunk_hi (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 r4FreqC0 (3725620934375243776052552966647000483360) (-550897895688181970512280836893945503785512) (-5647765818908538875964893104030645712828018) (5768275521161230077985330945186529098854847) (-1668752247849013263352897618321149748932749) (-8527035186681536918154742424142181803016890) (10922076750794973661207800442197380652592896) r4_b3_g0_c0 r4_b3_g1_c0 r4_b3_g2_c0 r4_b3_g3_c0 r4_b3_g4_c0 r4_b3_g5_c0 r4_b3_g6_c0
  have hc1 := r4_rows_chunk_hi (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 r4FreqC1 (81741353368378109068227352178246) (38700409010175034906732213706246700) (382295774114294576790136892789144784) (943062675144630496954224282634206458) (855699606151290314492567303365503526) (1781318655191058859335336191556708410) (2866448246503731330364618043674979876) r4_b3_g0_c1 r4_b3_g1_c1 r4_b3_g2_c1 r4_b3_g3_c1 r4_b3_g4_c1 r4_b3_g5_c1 r4_b3_g6_c1
  omega

private lemma r4_b4_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 123434865 258046918656 inner2Rg0 r4FreqC0).hi ≤ (6746511795914061918852466219640383565061) := by decide +kernel
private lemma r4_b4_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 123434865 258046918656 inner2Rg1 r4FreqC0).hi ≤ (-806824247866882988628159122849367881706997) := by decide +kernel
private lemma r4_b4_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 123434865 258046918656 inner2Rg2 r4FreqC0).hi ≤ (-8030003262505648404603492656916640204568319) := by decide +kernel
private lemma r4_b4_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 123434865 258046918656 inner2Rg3 r4FreqC0).hi ≤ (8216801481938458162253672524109427038691231) := by decide +kernel
private lemma r4_b4_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 123434865 258046918656 inner2Rg4 r4FreqC0).hi ≤ (-2309043362634501859302323571464702968931838) := by decide +kernel
private lemma r4_b4_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 123434865 258046918656 inner2Rg5 r4FreqC0).hi ≤ (-12456144345052589646250552065064854578433531) := by decide +kernel
private lemma r4_b4_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 123434865 258046918656 inner2Rg6 r4FreqC0).hi ≤ (15806650378426497823397398921383347703766322) := by decide +kernel
private lemma r4_b4_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 123434865 258046918656 inner2Rg0 r4FreqC1).hi ≤ (149081373860506749569405333947160) := by decide +kernel
private lemma r4_b4_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 123434865 258046918656 inner2Rg1 r4FreqC1).hi ≤ (56698848480751561378838655509507392) := by decide +kernel
private lemma r4_b4_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 123434865 258046918656 inner2Rg2 r4FreqC1).hi ≤ (544850557513893451192811240384856706) := by decide +kernel
private lemma r4_b4_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 123434865 258046918656 inner2Rg3 r4FreqC1).hi ≤ (1345788655712855465547094064367339064) := by decide +kernel
private lemma r4_b4_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 123434865 258046918656 inner2Rg4 r4FreqC1).hi ≤ (1201369984784198602283364665598372832) := by decide +kernel
private lemma r4_b4_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 123434865 258046918656 inner2Rg5 r4FreqC1).hi ≤ (2547252677382307469013275352092741336) := by decide +kernel
private lemma r4_b4_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 123434865 258046918656 inner2Rg6 r4FreqC1).hi ≤ (4137689484537006758976855386352990874) := by decide +kernel
private lemma r4_blk_4 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 4 inner2RadBlkDef) 11008 16 123434865 258046918656 r4FreqG).hi ≤ 428420682740421660121360722513300364984320 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_4 _ _ _ _ _ inner2RData_eq_4, r4FreqG_chunks]
  simp only [r4_fast_append]
  have hc0 := r4_rows_chunk_hi (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 r4FreqC0 (6746511795914061918852466219640383565061) (-806824247866882988628159122849367881706997) (-8030003262505648404603492656916640204568319) (8216801481938458162253672524109427038691231) (-2309043362634501859302323571464702968931838) (-12456144345052589646250552065064854578433531) (15806650378426497823397398921383347703766322) r4_b4_g0_c0 r4_b4_g1_c0 r4_b4_g2_c0 r4_b4_g3_c0 r4_b4_g4_c0 r4_b4_g5_c0 r4_b4_g6_c0
  have hc1 := r4_rows_chunk_hi (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 r4FreqC1 (149081373860506749569405333947160) (56698848480751561378838655509507392) (544850557513893451192811240384856706) (1345788655712855465547094064367339064) (1201369984784198602283364665598372832) (2547252677382307469013275352092741336) (4137689484537006758976855386352990874) r4_b4_g0_c1 r4_b4_g1_c1 r4_b4_g2_c1 r4_b4_g3_c1 r4_b4_g4_c1 r4_b4_g5_c1 r4_b4_g6_c1
  omega

private lemma r4_b5_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 123434865 258046918656 inner2Rg0 r4FreqC0).hi ≤ (26376391938491481265765621245583002486737) := by decide +kernel
private lemma r4_b5_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 123434865 258046918656 inner2Rg1 r4FreqC0).hi ≤ (-2291269085100036359538460936990077108183434) := by decide +kernel
private lemma r4_b5_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 123434865 258046918656 inner2Rg2 r4FreqC0).hi ≤ (-21413335401237824021286659482354453739443305) := by decide +kernel
private lemma r4_b5_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 123434865 258046918656 inner2Rg3 r4FreqC0).hi ≤ (22002548629409074125031820075852084855864996) := by decide +kernel
private lemma r4_b5_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 123434865 258046918656 inner2Rg4 r4FreqC0).hi ≤ (-5785481422356147962922440460101532578925433) := by decide +kernel
private lemma r4_b5_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 123434865 258046918656 inner2Rg5 r4FreqC0).hi ≤ (-35221936986847208778616125513719089345625753) := by decide +kernel
private lemma r4_b5_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 123434865 258046918656 inner2Rg6 r4FreqC0).hi ≤ (43838335016067192872557785609091725689199784) := by decide +kernel
private lemma r4_b5_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 123434865 258046918656 inner2Rg0 r4FreqC1).hi ≤ (534771936157913493760885611928700) := by decide +kernel
private lemma r4_b5_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 123434865 258046918656 inner2Rg1 r4FreqC1).hi ≤ (144723938327345929117202258307592376) := by decide +kernel
private lemma r4_b5_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 123434865 258046918656 inner2Rg2 r4FreqC1).hi ≤ (1310754465767991436688331224110919304) := by decide +kernel
private lemma r4_b5_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 123434865 258046918656 inner2Rg3 r4FreqC1).hi ≤ (3246392015304805593878603761512787118) := by decide +kernel
private lemma r4_b5_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 123434865 258046918656 inner2Rg4 r4FreqC1).hi ≤ (2788964959814574652796516230145217332) := by decide +kernel
private lemma r4_b5_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 123434865 258046918656 inner2Rg5 r4FreqC1).hi ≤ (6176085579686749648166967719840149974) := by decide +kernel
private lemma r4_b5_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 123434865 258046918656 inner2Rg6 r4FreqC1).hi ≤ (10240103023484091657926356099627262886) := by decide +kernel
private lemma r4_blk_5 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 5 inner2RadBlkDef) 11008 16 123434865 258046918656 r4FreqG).hi ≤ 1155880247597761474420560753478729551839232 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_5 _ _ _ _ _ inner2RData_eq_5, r4FreqG_chunks]
  simp only [r4_fast_append]
  have hc0 := r4_rows_chunk_hi (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 r4FreqC0 (26376391938491481265765621245583002486737) (-2291269085100036359538460936990077108183434) (-21413335401237824021286659482354453739443305) (22002548629409074125031820075852084855864996) (-5785481422356147962922440460101532578925433) (-35221936986847208778616125513719089345625753) (43838335016067192872557785609091725689199784) r4_b5_g0_c0 r4_b5_g1_c0 r4_b5_g2_c0 r4_b5_g3_c0 r4_b5_g4_c0 r4_b5_g5_c0 r4_b5_g6_c0
  have hc1 := r4_rows_chunk_hi (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 r4FreqC1 (534771936157913493760885611928700) (144723938327345929117202258307592376) (1310754465767991436688331224110919304) (3246392015304805593878603761512787118) (2788964959814574652796516230145217332) (6176085579686749648166967719840149974) (10240103023484091657926356099627262886) r4_b5_g0_c1 r4_b5_g1_c1 r4_b5_g2_c1 r4_b5_g3_c1 r4_b5_g4_c1 r4_b5_g5_c1 r4_b5_g6_c1
  omega

private lemma r4_b6_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 123434865 258046918656 inner2Rg0 r4FreqC0).hi ≤ (51939470393820659803293157582077283198812) := by decide +kernel
private lemma r4_b6_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 123434865 258046918656 inner2Rg1 r4FreqC0).hi ≤ (-3248486839962626820908462797186548773489653) := by decide +kernel
private lemma r4_b6_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 123434865 258046918656 inner2Rg2 r4FreqC0).hi ≤ (-27416502035562745232939331204517787890094212) := by decide +kernel
private lemma r4_b6_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 123434865 258046918656 inner2Rg3 r4FreqC0).hi ≤ (28373175874322844206646144542116742511929619) := by decide +kernel
private lemma r4_b6_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 123434865 258046918656 inner2Rg4 r4FreqC0).hi ≤ (-6593432383064189174330855377152329481840279) := by decide +kernel
private lemma r4_b6_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 123434865 258046918656 inner2Rg5 r4FreqC0).hi ≤ (-49729471668297439466494863592420425752643328) := by decide +kernel
private lemma r4_b6_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 123434865 258046918656 inner2Rg6 r4FreqC0).hi ≤ (60073929878555736545398053207468545876177775) := by decide +kernel
private lemma r4_b6_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 123434865 258046918656 inner2Rg0 r4FreqC1).hi ≤ (996155265962260249535579260013196) := by decide +kernel
private lemma r4_b6_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 123434865 258046918656 inner2Rg1 r4FreqC1).hi ≤ (188576194002647762578292547907228180) := by decide +kernel
private lemma r4_b6_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 123434865 258046918656 inner2Rg2 r4FreqC1).hi ≤ (1553617590471438639564982005358379702) := by decide +kernel
private lemma r4_b6_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 123434865 258046918656 inner2Rg3 r4FreqC1).hi ≤ (3864207683950794739043332969895727112) := by decide +kernel
private lemma r4_b6_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 123434865 258046918656 inner2Rg4 r4FreqC1).hi ≤ (3091124049744359221157625580567225246) := by decide +kernel
private lemma r4_b6_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 123434865 258046918656 inner2Rg5 r4FreqC1).hi ≤ (7426950814905473046330974863694967008) := by decide +kernel
private lemma r4_b6_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 123434865 258046918656 inner2Rg6 r4FreqC1).hi ≤ (12733083729700644386450860668239744904) := by decide +kernel
private lemma r4_blk_6 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 6 inner2RadBlkDef) 11008 16 123434865 258046918656 r4FreqG).hi ≤ 1512000898669886748512321408360419214491648 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_6 _ _ _ _ _ inner2RData_eq_6, r4FreqG_chunks]
  simp only [r4_fast_append]
  have hc0 := r4_rows_chunk_hi (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 r4FreqC0 (51939470393820659803293157582077283198812) (-3248486839962626820908462797186548773489653) (-27416502035562745232939331204517787890094212) (28373175874322844206646144542116742511929619) (-6593432383064189174330855377152329481840279) (-49729471668297439466494863592420425752643328) (60073929878555736545398053207468545876177775) r4_b6_g0_c0 r4_b6_g1_c0 r4_b6_g2_c0 r4_b6_g3_c0 r4_b6_g4_c0 r4_b6_g5_c0 r4_b6_g6_c0
  have hc1 := r4_rows_chunk_hi (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 r4FreqC1 (996155265962260249535579260013196) (188576194002647762578292547907228180) (1553617590471438639564982005358379702) (3864207683950794739043332969895727112) (3091124049744359221157625580567225246) (7426950814905473046330974863694967008) (12733083729700644386450860668239744904) r4_b6_g0_c1 r4_b6_g1_c1 r4_b6_g2_c1 r4_b6_g3_c1 r4_b6_g4_c1 r4_b6_g5_c1 r4_b6_g6_c1
  omega

private lemma r4_b7_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 123434865 258046918656 inner2Rg0 r4FreqC0).hi ≤ (35689381492869026858844436403940325179037) := by decide +kernel
private lemma r4_b7_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 123434865 258046918656 inner2Rg1 r4FreqC0).hi ≤ (-1857240651533901432717842469948968027420325) := by decide +kernel
private lemma r4_b7_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 123434865 258046918656 inner2Rg2 r4FreqC0).hi ≤ (-14389734427920754823398464235719273412534174) := by decide +kernel
private lemma r4_b7_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 123434865 258046918656 inner2Rg3 r4FreqC0).hi ≤ (14987639845857846620989051256686702071277830) := by decide +kernel
private lemma r4_b7_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 123434865 258046918656 inner2Rg4 r4FreqC0).hi ≤ (-3082648868587861983968487333160261224319131) := by decide +kernel
private lemma r4_b7_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 123434865 258046918656 inner2Rg5 r4FreqC0).hi ≤ (-28395808658444967447901823891127883791780024) := by decide +kernel
private lemma r4_b7_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 123434865 258046918656 inner2Rg6 r4FreqC0).hi ≤ (33511644249860229245511989956237285555963911) := by decide +kernel
private lemma r4_b7_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 123434865 258046918656 inner2Rg0 r4FreqC1).hi ≤ (799274958552802572970732724360000) := by decide +kernel
private lemma r4_b7_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 123434865 258046918656 inner2Rg1 r4FreqC1).hi ≤ (123542477085241120953812009502611312) := by decide +kernel
private lemma r4_b7_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 123434865 258046918656 inner2Rg2 r4FreqC1).hi ≤ (941509827399309129718429139919790996) := by decide +kernel
private lemma r4_b7_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 123434865 258046918656 inner2Rg3 r4FreqC1).hi ≤ (2349589706779521197331175088875919436) := by decide +kernel
private lemma r4_b7_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 123434865 258046918656 inner2Rg4 r4FreqC1).hi ≤ (1746876357827627754245899281998918854) := by decide +kernel
private lemma r4_b7_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 123434865 258046918656 inner2Rg5 r4FreqC1).hi ≤ (4562545362847274775559037212659419434) := by decide +kernel
private lemma r4_b7_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 123434865 258046918656 inner2Rg6 r4FreqC1).hi ≤ (8048444428043859438772680972117188670) := by decide +kernel
private lemma r4_blk_7 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 7 inner2RadBlkDef) 11008 16 123434865 258046918656 r4FreqG).hi ≤ 810001854019977690228795561101815235739648 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_7 _ _ _ _ _ inner2RData_eq_7, r4FreqG_chunks]
  simp only [r4_fast_append]
  have hc0 := r4_rows_chunk_hi (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 r4FreqC0 (35689381492869026858844436403940325179037) (-1857240651533901432717842469948968027420325) (-14389734427920754823398464235719273412534174) (14987639845857846620989051256686702071277830) (-3082648868587861983968487333160261224319131) (-28395808658444967447901823891127883791780024) (33511644249860229245511989956237285555963911) r4_b7_g0_c0 r4_b7_g1_c0 r4_b7_g2_c0 r4_b7_g3_c0 r4_b7_g4_c0 r4_b7_g5_c0 r4_b7_g6_c0
  have hc1 := r4_rows_chunk_hi (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 r4FreqC1 (799274958552802572970732724360000) (123542477085241120953812009502611312) (941509827399309129718429139919790996) (2349589706779521197331175088875919436) (1746876357827627754245899281998918854) (4562545362847274775559037212659419434) (8048444428043859438772680972117188670) r4_b7_g0_c1 r4_b7_g1_c1 r4_b7_g2_c1 r4_b7_g3_c1 r4_b7_g4_c1 r4_b7_g5_c1 r4_b7_g6_c1
  omega

private lemma r4_b8_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 123434865 258046918656 inner2Rg0 r4FreqC0).hi ≤ (31185188926195451469016508198082575810571) := by decide +kernel
private lemma r4_b8_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 123434865 258046918656 inner2Rg1 r4FreqC0).hi ≤ (-1488491593994279560551281898210364130618031) := by decide +kernel
private lemma r4_b8_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 123434865 258046918656 inner2Rg2 r4FreqC0).hi ≤ (-10950400003985744419221968997279692267200120) := by decide +kernel
private lemma r4_b8_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 123434865 258046918656 inner2Rg3 r4FreqC0).hi ≤ (11451661956418322636978620609560680781890701) := by decide +kernel
private lemma r4_b8_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 123434865 258046918656 inner2Rg4 r4FreqC0).hi ≤ (-2166841506708762536805688402583536545768550) := by decide +kernel
private lemma r4_b8_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 123434865 258046918656 inner2Rg5 r4FreqC0).hi ≤ (-22761603830718398115528682606470511655675331) := by decide +kernel
private lemma r4_b8_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 123434865 258046918656 inner2Rg6 r4FreqC0).hi ≤ (26508982223845166822310011872576379797434493) := by decide +kernel
private lemma r4_b8_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 123434865 258046918656 inner2Rg0 r4FreqC1).hi ≤ (735190637872209788414762758208684) := by decide +kernel
private lemma r4_b8_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 123434865 258046918656 inner2Rg1 r4FreqC1).hi ≤ (102845779789138927896466509523124898) := by decide +kernel
private lemma r4_b8_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 123434865 258046918656 inner2Rg2 r4FreqC1).hi ≤ (747676012288917070779164670166699098) := by decide +kernel
private lemma r4_b8_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 123434865 258046918656 inner2Rg3 r4FreqC1).hi ≤ (1869462523456697651995432958753828728) := by decide +kernel
private lemma r4_b8_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 123434865 258046918656 inner2Rg4 r4FreqC1).hi ≤ (1321021998498785288743842767985893512) := by decide +kernel
private lemma r4_b8_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 123434865 258046918656 inner2Rg5 r4FreqC1).hi ≤ (3656738697795397627169369332810285564) := by decide +kernel
private lemma r4_b8_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 123434865 258046918656 inner2Rg6 r4FreqC1).hi ≤ (6563895140259378116613179590407463902) := by decide +kernel
private lemma r4_blk_8 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 8 inner2RadBlkDef) 11008 16 123434865 258046918656 r4FreqG).hi ≤ 624850316316541716073005214676474218414080 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_8 _ _ _ _ _ inner2RData_eq_8, r4FreqG_chunks]
  simp only [r4_fast_append]
  have hc0 := r4_rows_chunk_hi (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 r4FreqC0 (31185188926195451469016508198082575810571) (-1488491593994279560551281898210364130618031) (-10950400003985744419221968997279692267200120) (11451661956418322636978620609560680781890701) (-2166841506708762536805688402583536545768550) (-22761603830718398115528682606470511655675331) (26508982223845166822310011872576379797434493) r4_b8_g0_c0 r4_b8_g1_c0 r4_b8_g2_c0 r4_b8_g3_c0 r4_b8_g4_c0 r4_b8_g5_c0 r4_b8_g6_c0
  have hc1 := r4_rows_chunk_hi (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 r4FreqC1 (735190637872209788414762758208684) (102845779789138927896466509523124898) (747676012288917070779164670166699098) (1869462523456697651995432958753828728) (1321021998498785288743842767985893512) (3656738697795397627169369332810285564) (6563895140259378116613179590407463902) r4_b8_g0_c1 r4_b8_g1_c1 r4_b8_g2_c1 r4_b8_g3_c1 r4_b8_g4_c1 r4_b8_g5_c1 r4_b8_g6_c1
  omega

private lemma r4_b9_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 123434865 258046918656 inner2Rg0 r4FreqC0).hi ≤ (75985621949485087387808050503564152135855) := by decide +kernel
private lemma r4_b9_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 123434865 258046918656 inner2Rg1 r4FreqC0).hi ≤ (-3299177689444650053008910484131076102669390) := by decide +kernel
private lemma r4_b9_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 123434865 258046918656 inner2Rg2 r4FreqC0).hi ≤ (-22646816430855670533544975426359900256260275) := by decide +kernel
private lemma r4_b9_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 123434865 258046918656 inner2Rg3 r4FreqC0).hi ≤ (23816076572202751113458840230292491039707960) := by decide +kernel
private lemma r4_b9_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 123434865 258046918656 inner2Rg4 r4FreqC0).hi ≤ (-3979038303705202248811515425752780939223974) := by decide +kernel
private lemma r4_b9_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 123434865 258046918656 inner2Rg5 r4FreqC0).hi ≤ (-50507747933159253517771520495080708143105373) := by decide +kernel
private lemma r4_b9_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 123434865 258046918656 inner2Rg6 r4FreqC0).hi ≤ (57857928229125826822454618018791149160071520) := by decide +kernel
private lemma r4_b9_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 123434865 258046918656 inner2Rg0 r4FreqC1).hi ≤ (1638559885488485711035964148855566) := by decide +kernel
private lemma r4_b9_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 123434865 258046918656 inner2Rg1 r4FreqC1).hi ≤ (204688994456363696862142860440891438) := by decide +kernel
private lemma r4_b9_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 123434865 258046918656 inner2Rg2 r4FreqC1).hi ≤ (1397499619295465488514338579950180220) := by decide +kernel
private lemma r4_b9_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 123434865 258046918656 inner2Rg3 r4FreqC1).hi ≤ (3502724442829233787293790083019918902) := by decide +kernel
private lemma r4_b9_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 123434865 258046918656 inner2Rg4 r4FreqC1).hi ≤ (2289021596186763140606454192695741658) := by decide +kernel
private lemma r4_b9_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 123434865 258046918656 inner2Rg5 r4FreqC1).hi ≤ (6927199855784497188339770594230779492) := by decide +kernel
private lemma r4_b9_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 123434865 258046918656 inner2Rg6 r4FreqC1).hi ≤ (12729488375998275440442296211491732526) := by decide +kernel
private lemma r4_blk_9 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 9 inner2RadBlkDef) 11008 16 123434865 258046918656 r4FreqG).hi ≤ 1317966220241063558270422422462298991886336 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_9 _ _ _ _ _ inner2RData_eq_9, r4FreqG_chunks]
  simp only [r4_fast_append]
  have hc0 := r4_rows_chunk_hi (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 r4FreqC0 (75985621949485087387808050503564152135855) (-3299177689444650053008910484131076102669390) (-22646816430855670533544975426359900256260275) (23816076572202751113458840230292491039707960) (-3979038303705202248811515425752780939223974) (-50507747933159253517771520495080708143105373) (57857928229125826822454618018791149160071520) r4_b9_g0_c0 r4_b9_g1_c0 r4_b9_g2_c0 r4_b9_g3_c0 r4_b9_g4_c0 r4_b9_g5_c0 r4_b9_g6_c0
  have hc1 := r4_rows_chunk_hi (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 r4FreqC1 (1638559885488485711035964148855566) (204688994456363696862142860440891438) (1397499619295465488514338579950180220) (3502724442829233787293790083019918902) (2289021596186763140606454192695741658) (6927199855784497188339770594230779492) (12729488375998275440442296211491732526) r4_b9_g0_c1 r4_b9_g1_c1 r4_b9_g2_c1 r4_b9_g3_c1 r4_b9_g4_c1 r4_b9_g5_c1 r4_b9_g6_c1
  omega

private lemma r4_b10_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 123434865 258046918656 inner2Rg0 r4FreqC0).hi ≤ (1720243899823019200009798806652750891805) := by decide +kernel
private lemma r4_b10_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 123434865 258046918656 inner2Rg1 r4FreqC0).hi ≤ (-70715268868734701552745457839694436632909) := by decide +kernel
private lemma r4_b10_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 123434865 258046918656 inner2Rg2 r4FreqC0).hi ≤ (-462972189611784595283639295493146443115798) := by decide +kernel
private lemma r4_b10_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 123434865 258046918656 inner2Rg3 r4FreqC0).hi ≤ (488800869279739635292374852433662548259710) := by decide +kernel
private lemma r4_b10_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 123434865 258046918656 inner2Rg4 r4FreqC0).hi ≤ (-74170835092900742554827293673820319272929) := by decide +kernel
private lemma r4_b10_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 123434865 258046918656 inner2Rg5 r4FreqC0).hi ≤ (-1083836486900850011637548224210311107005825) := by decide +kernel
private lemma r4_b10_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 123434865 258046918656 inner2Rg6 r4FreqC0).hi ≤ (1228490639095873076061846943396743171817137) := by decide +kernel
private lemma r4_b10_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 123434865 258046918656 inner2Rg0 r4FreqC1).hi ≤ (43923272519523072599132885413492) := by decide +kernel
private lemma r4_b10_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 123434865 258046918656 inner2Rg1 r4FreqC1).hi ≤ (5130849204724005345089702880532708) := by decide +kernel
private lemma r4_b10_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 123434865 258046918656 inner2Rg2 r4FreqC1).hi ≤ (33556351173082478859341782258810498) := by decide +kernel
private lemma r4_b10_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 123434865 258046918656 inner2Rg3 r4FreqC1).hi ≤ (84240828281032842464579858123081050) := by decide +kernel
private lemma r4_b10_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 123434865 258046918656 inner2Rg4 r4FreqC1).hi ≤ (51761363460508909652655982624454208) := by decide +kernel
private lemma r4_b10_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 123434865 258046918656 inner2Rg5 r4FreqC1).hi ≤ (167985424982524671001157565807069660) := by decide +kernel
private lemma r4_b10_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 123434865 258046918656 inner2Rg6 r4FreqC1).hi ≤ (313735700010234928339886286902642026) := by decide +kernel
private lemma r4_blk_10 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 10 inner2RadBlkDef) 11008 16 123434865 258046918656 r4FreqG).hi ≤ 27332805641707610584391112778612213809152 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_10 _ _ _ _ _ inner2RData_eq_10, r4FreqG_chunks]
  simp only [r4_fast_append]
  have hc0 := r4_rows_chunk_hi (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 r4FreqC0 (1720243899823019200009798806652750891805) (-70715268868734701552745457839694436632909) (-462972189611784595283639295493146443115798) (488800869279739635292374852433662548259710) (-74170835092900742554827293673820319272929) (-1083836486900850011637548224210311107005825) (1228490639095873076061846943396743171817137) r4_b10_g0_c0 r4_b10_g1_c0 r4_b10_g2_c0 r4_b10_g3_c0 r4_b10_g4_c0 r4_b10_g5_c0 r4_b10_g6_c0
  have hc1 := r4_rows_chunk_hi (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 r4FreqC1 (43923272519523072599132885413492) (5130849204724005345089702880532708) (33556351173082478859341782258810498) (84240828281032842464579858123081050) (51761363460508909652655982624454208) (167985424982524671001157565807069660) (313735700010234928339886286902642026) r4_b10_g0_c1 r4_b10_g1_c1 r4_b10_g2_c1 r4_b10_g3_c1 r4_b10_g4_c1 r4_b10_g5_c1 r4_b10_g6_c1
  omega

private lemma r4_b11_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 123434865 258046918656 inner2Rg0 r4FreqC0).hi ≤ (69410748949187544403240309656544511429774) := by decide +kernel
private lemma r4_b11_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 123434865 258046918656 inner2Rg1 r4FreqC0).hi ≤ (-2747549022964252810210605910348577402737187) := by decide +kernel
private lemma r4_b11_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 123434865 258046918656 inner2Rg2 r4FreqC0).hi ≤ (-17329280793252854730863234982477278161187802) := by decide +kernel
private lemma r4_b11_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 123434865 258046918656 inner2Rg3 r4FreqC0).hi ≤ (18353771919836921733560422379173754421935721) := by decide +kernel
private lemma r4_b11_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 123434865 258046918656 inner2Rg4 r4FreqC0).hi ≤ (-2565947640220970180584340855024852708822787) := by decide +kernel
private lemma r4_b11_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 123434865 258046918656 inner2Rg5 r4FreqC0).hi ≤ (-42162211085712894053632409758854007223485952) := by decide +kernel
private lemma r4_b11_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 123434865 258046918656 inner2Rg6 r4FreqC0).hi ≤ (47416573373129469876953618790934320438615944) := by decide +kernel
private lemma r4_b11_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 123434865 258046918656 inner2Rg0 r4FreqC1).hi ≤ (1580011752924293914269120830209522) := by decide +kernel
private lemma r4_b11_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 123434865 258046918656 inner2Rg1 r4FreqC1).hi ≤ (176006856953927757505522455908129874) := by decide +kernel
private lemma r4_b11_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 123434865 258046918656 inner2Rg2 r4FreqC1).hi ≤ (1113309934438940360467566915695407306) := by decide +kernel
private lemma r4_b11_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 123434865 258046918656 inner2Rg3 r4FreqC1).hi ≤ (2798113704330902960146885474888340960) := by decide +kernel
private lemma r4_b11_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 123434865 258046918656 inner2Rg4 r4FreqC1).hi ≤ (1629359025868751194651648155394120074) := by decide +kernel
private lemma r4_b11_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 123434865 258046918656 inner2Rg5 r4FreqC1).hi ≤ (5619022437625386708302949351880972038) := by decide +kernel
private lemma r4_b11_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 123434865 258046918656 inner2Rg6 r4FreqC1).hi ≤ (10628051082611164625268067634379785828) := by decide +kernel
private lemma r4_blk_11 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 11 inner2RadBlkDef) 11008 16 123434865 258046918656 r4FreqG).hi ≤ 1035365844325552159425331156443606001123328 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_11 _ _ _ _ _ inner2RData_eq_11, r4FreqG_chunks]
  simp only [r4_fast_append]
  have hc0 := r4_rows_chunk_hi (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 r4FreqC0 (69410748949187544403240309656544511429774) (-2747549022964252810210605910348577402737187) (-17329280793252854730863234982477278161187802) (18353771919836921733560422379173754421935721) (-2565947640220970180584340855024852708822787) (-42162211085712894053632409758854007223485952) (47416573373129469876953618790934320438615944) r4_b11_g0_c0 r4_b11_g1_c0 r4_b11_g2_c0 r4_b11_g3_c0 r4_b11_g4_c0 r4_b11_g5_c0 r4_b11_g6_c0
  have hc1 := r4_rows_chunk_hi (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 r4FreqC1 (1580011752924293914269120830209522) (176006856953927757505522455908129874) (1113309934438940360467566915695407306) (2798113704330902960146885474888340960) (1629359025868751194651648155394120074) (5619022437625386708302949351880972038) (10628051082611164625268067634379785828) r4_b11_g0_c1 r4_b11_g1_c1 r4_b11_g2_c1 r4_b11_g3_c1 r4_b11_g4_c1 r4_b11_g5_c1 r4_b11_g6_c1
  omega

private lemma r4_b12_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 123434865 258046918656 inner2Rg0 r4FreqC0).hi ≤ (13138378024152278410695727171097853891248) := by decide +kernel
private lemma r4_b12_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 123434865 258046918656 inner2Rg1 r4FreqC0).hi ≤ (-500231409217324806921085719234709247341762) := by decide +kernel
private lemma r4_b12_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 123434865 258046918656 inner2Rg2 r4FreqC0).hi ≤ (-3023712371222115700666197242971339721526651) := by decide +kernel
private lemma r4_b12_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 123434865 258046918656 inner2Rg3 r4FreqC0).hi ≤ (3214232363328717244376359699578526675969380) := by decide +kernel
private lemma r4_b12_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 123434865 258046918656 inner2Rg4 r4FreqC0).hi ≤ (-405399754355830666486392339684601289688202) := by decide +kernel
private lemma r4_b12_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 123434865 258046918656 inner2Rg5 r4FreqC0).hi ≤ (-7687866352745598718019654289072103278361268) := by decide +kernel
private lemma r4_b12_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 123434865 258046918656 inner2Rg6 r4FreqC0).hi ≤ (8572963501197825436591723532401632360502748) := by decide +kernel
private lemma r4_b12_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 123434865 258046918656 inner2Rg0 r4FreqC1).hi ≤ (338885348985958516238260076010086) := by decide +kernel
private lemma r4_b12_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 123434865 258046918656 inner2Rg1 r4FreqC1).hi ≤ (35902814939795680547061549758124306) := by decide +kernel
private lemma r4_b12_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 123434865 258046918656 inner2Rg2 r4FreqC1).hi ≤ (218513359233561940059572249044087940) := by decide +kernel
private lemma r4_b12_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 123434865 258046918656 inner2Rg3 r4FreqC1).hi ≤ (549908433281114064202685566662367662) := by decide +kernel
private lemma r4_b12_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 123434865 258046918656 inner2Rg4 r4FreqC1).hi ≤ (298838652935484389739838881184534606) := by decide +kernel
private lemma r4_b12_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 123434865 258046918656 inner2Rg5 r4FreqC1).hi ≤ (1113798188107319416255435047910782276) := by decide +kernel
private lemma r4_b12_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 123434865 258046918656 inner2Rg6 r4FreqC1).hi ≤ (2137843325573222402769370195809318900) := by decide +kernel
private lemma r4_blk_12 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 12 inner2RadBlkDef) 11008 16 123434865 258046918656 r4FreqG).hi ≤ 183230989759458356077789512679562101653504 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_12 _ _ _ _ _ inner2RData_eq_12, r4FreqG_chunks]
  simp only [r4_fast_append]
  have hc0 := r4_rows_chunk_hi (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 r4FreqC0 (13138378024152278410695727171097853891248) (-500231409217324806921085719234709247341762) (-3023712371222115700666197242971339721526651) (3214232363328717244376359699578526675969380) (-405399754355830666486392339684601289688202) (-7687866352745598718019654289072103278361268) (8572963501197825436591723532401632360502748) r4_b12_g0_c0 r4_b12_g1_c0 r4_b12_g2_c0 r4_b12_g3_c0 r4_b12_g4_c0 r4_b12_g5_c0 r4_b12_g6_c0
  have hc1 := r4_rows_chunk_hi (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 r4FreqC1 (338885348985958516238260076010086) (35902814939795680547061549758124306) (218513359233561940059572249044087940) (549908433281114064202685566662367662) (298838652935484389739838881184534606) (1113798188107319416255435047910782276) (2137843325573222402769370195809318900) r4_b12_g0_c1 r4_b12_g1_c1 r4_b12_g2_c1 r4_b12_g3_c1 r4_b12_g4_c1 r4_b12_g5_c1 r4_b12_g6_c1
  omega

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
