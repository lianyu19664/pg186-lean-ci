import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2VolterraBridge
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2RData
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R1PeA
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R1PeB
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R1PeC
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R1PeD

set_option Elab.async false

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set

namespace PrimeGap186

def r1FreqG : List (ℕ × List (List CBox2)) :=
  r1FreqGA ++ r1FreqGB ++ r1FreqGC ++ r1FreqGD

def r1PrefBox : IBox2 := ⟨4162589823897511657472, 4162589823905837350912⟩
def r1BlkHi : List ℤ := [650073898478315151429477141442899365241078429421991362560, 290183716420368689114999572735861204373023970925960232960, 1474480642401373613587877071621913154310155302476888145920, 432536276705823787346568097585913154364680925122152890368, 644273193210762444501465993201541816397074471658369056768, 1899110262582349516884795689558943392928798259642294599680, 2866461930926259696383392492172698640356347164434800574464, 1729295571084337341401672545194116874988201277444283432960, 1432964853867493181661412760355132405594033501885941415936, 3323898969444269334749095319391867319487205318892084789248, 73462841123215273169529138848597905295467383222970613760, 2925918656805256983477948952093294415253024566605175062528, 547693746904471462349319033509280045896069618827316428800]
def r1HiScaled : ℤ := 119238481810422938487061381607637770629017965229993108100

lemma r1_freq_ms : r1FreqG.map Prod.fst = List.range 112 := by decide +kernel

private def r1FreqC0 : List (ℕ × List (List CBox2)) := r1FreqGA ++ r1FreqGB
private def r1FreqC1 : List (ℕ × List (List CBox2)) := r1FreqGC ++ r1FreqGD

private lemma r1FreqG_chunks : r1FreqG = r1FreqC0 ++ r1FreqC1 := by
  simp [r1FreqG, r1FreqC0 r1FreqC1, List.append_assoc]

private def inner2Rg0 : List (Fin 11) := [⟨0, by decide⟩]
private def inner2Rg1 : List (Fin 11) := [⟨1, by decide⟩]
private def inner2Rg2 : List (Fin 11) := [⟨2, by decide⟩]
private def inner2Rg3 : List (Fin 11) := [⟨3, by decide⟩, ⟨4, by decide⟩]
private def inner2Rg4 : List (Fin 11) := [⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]
private def inner2Rg5 : List (Fin 11) := [⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩]
private lemma inner2Rg_eq : inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3 ++ inner2Rg4 ++ inner2Rg5 = List.finRange 11 := by decide +kernel

private lemma r1_rows_chunk_hi (blk : Inner2RadBlk) (rData : List (List IBox × ℤ × ℤ))
    (fg : List (ℕ × List (List CBox2))) (h0 h1 h2 h3 h4 h5 : ℤ)
    (b0 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 227668751 258046918656 inner2Rg0 fg).hi ≤ h0)
    (b1 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 227668751 258046918656 inner2Rg1 fg).hi ≤ h1)
    (b2 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 227668751 258046918656 inner2Rg2 fg).hi ≤ h2)
    (b3 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 227668751 258046918656 inner2Rg3 fg).hi ≤ h3)
    (b4 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 227668751 258046918656 inner2Rg4 fg).hi ≤ h4)
    (b5 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 227668751 258046918656 inner2Rg5 fg).hi ≤ h5)
    : (evalInner2RadBlockQuad2FastWithRData blk rData 11008 8 227668751 258046918656 fg).hi ≤ h0 + h1 + h2 + h3 + h4 + h5 := by
  rw [← evalInner2RadBlockQuad2Rows_all, ← inner2Rg_eq]
  have a5 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 227668751 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3 ++ inner2Rg4) inner2Rg5 fg
  have a4 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 227668751 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3) inner2Rg4 fg
  have a3 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 227668751 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2) inner2Rg3 fg
  have a2 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 227668751 258046918656 (inner2Rg0 ++ inner2Rg1) inner2Rg2 fg
  have a1 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 227668751 258046918656 inner2Rg0 inner2Rg1 fg
  omega

private lemma r1_fast_append (blk : Inner2RadBlk) (rData : List (List IBox × ℤ × ℤ))
    (xs ys : List (ℕ × List (List CBox2))) :
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 8 227668751 258046918656 (xs ++ ys)).hi =
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 8 227668751 258046918656 xs).hi +
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 8 227668751 258046918656 ys).hi := by
  rw [← evalInner2RadBlockQuad2Rows_all, ← evalInner2RadBlockQuad2Rows_all, ← evalInner2RadBlockQuad2Rows_all,
      evalInner2RadBlockQuad2Rows_freq_append]
  rfl

private lemma r1_b0_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 227668751 258046918656 inner2Rg0 r1FreqC0).hi ≤ (-3076982799059830666123782076697659714983232175838267154) := by decide +kernel
private lemma r1_b0_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 227668751 258046918656 inner2Rg1 r1FreqC0).hi ≤ (-953339606869862077757717893945880136650798255723222201624) := by decide +kernel
private lemma r1_b0_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 227668751 258046918656 inner2Rg2 r1FreqC0).hi ≤ (-8439432946050466765888749276881161846092387474507009240119) := by decide +kernel
private lemma r1_b0_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 227668751 258046918656 inner2Rg3 r1FreqC0).hi ≤ (5545592731153404855306476415296986651297758387145329070625) := by decide +kernel
private lemma r1_b0_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 227668751 258046918656 inner2Rg4 r1FreqC0).hi ≤ (2043706386542524446276314664706350526412250969381397464919) := by decide +kernel
private lemma r1_b0_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 227668751 258046918656 inner2Rg5 r1FreqC0).hi ≤ (2456431061888210625580675086274271259497812991616931273042) := by decide +kernel
private lemma r1_b0_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 227668751 258046918656 inner2Rg0 r1FreqC1).hi ≤ (61030941685571701175731081766637225848285066092) := by decide +kernel
private lemma r1_b0_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 227668751 258046918656 inner2Rg1 r1FreqC1).hi ≤ (74348575456940692351229802646014102190017054426464) := by decide +kernel
private lemma r1_b0_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 227668751 258046918656 inner2Rg2 r1FreqC1).hi ≤ (847622401046822635824838476252450312978409497275256) := by decide +kernel
private lemma r1_b0_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 227668751 258046918656 inner2Rg3 r1FreqC1).hi ≤ (4101437510497209771742823022608543082616524693799100) := by decide +kernel
private lemma r1_b0_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 227668751 258046918656 inner2Rg4 r1FreqC1).hi ≤ (7728820972960345960258806045409454719668587132991680) := by decide +kernel
private lemma r1_b0_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 227668751 258046918656 inner2Rg5 r1FreqC1).hi ≤ (2136568421073555566403936773327192309301071134075796) := by decide +kernel
private lemma r1_blk_0 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 0 inner2RadBlkDef) 11008 8 227668751 258046918656 r1FreqG).hi ≤ 650073898478315151429477141442899365241078429421991362560 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_0 _ _ _ _ _ inner2RData_eq_0, r1FreqG_chunks]
  simp only [r1_fast_append]
  have hc0 := r1_rows_chunk_hi (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 r1FreqC0 (-3076982799059830666123782076697659714983232175838267154) (-953339606869862077757717893945880136650798255723222201624) (-8439432946050466765888749276881161846092387474507009240119) (5545592731153404855306476415296986651297758387145329070625) (2043706386542524446276314664706350526412250969381397464919) (2456431061888210625580675086274271259497812991616931273042) r1_b0_g0_c0 r1_b0_g1_c0 r1_b0_g2_c0 r1_b0_g3_c0 r1_b0_g4_c0 r1_b0_g5_c0
  have hc1 := r1_rows_chunk_hi (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 r1FreqC1 (61030941685571701175731081766637225848285066092) (74348575456940692351229802646014102190017054426464) (847622401046822635824838476252450312978409497275256) (4101437510497209771742823022608543082616524693799100) (7728820972960345960258806045409454719668587132991680) (2136568421073555566403936773327192309301071134075796) r1_b0_g0_c1 r1_b0_g1_c1 r1_b0_g2_c1 r1_b0_g3_c1 r1_b0_g4_c1 r1_b0_g5_c1
  omega

private lemma r1_b1_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 227668751 258046918656 inner2Rg0 r1FreqC0).hi ≤ (-168380887854082087634550307182677454134856532775563383) := by decide +kernel
private lemma r1_b1_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 227668751 258046918656 inner2Rg1 r1FreqC0).hi ≤ (-438251795333021578735388498665893895730007137295301256628) := by decide +kernel
private lemma r1_b1_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 227668751 258046918656 inner2Rg2 r1FreqC0).hi ≤ (-3747854618211983032331800757039524770723274776908016079483) := by decide +kernel
private lemma r1_b1_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 227668751 258046918656 inner2Rg3 r1FreqC0).hi ≤ (2493866442288372773996386733106936719416360496159602020063) := by decide +kernel
private lemma r1_b1_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 227668751 258046918656 inner2Rg4 r1FreqC0).hi ≤ (847271999293763472126248688897639419783442836465309151038) := by decide +kernel
private lemma r1_b1_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 227668751 258046918656 inner2Rg5 r1FreqC0).hi ≤ (1135233275693887765734921031008092990217021969075204781258) := by decide +kernel
private lemma r1_b1_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 227668751 258046918656 inner2Rg0 r1FreqC1).hi ≤ (3519138842438574334111142145789844485644191738) := by decide +kernel
private lemma r1_b1_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 227668751 258046918656 inner2Rg1 r1FreqC1).hi ≤ (35711340772269571483992299428117742213282913597448) := by decide +kernel
private lemma r1_b1_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 227668751 258046918656 inner2Rg2 r1FreqC1).hi ≤ (393808442978484629657451060094423541322938652563084) := by decide +kernel
private lemma r1_b1_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 227668751 258046918656 inner2Rg3 r1FreqC1).hi ≤ (1894604925322797041890019519388159592439839371889314) := by decide +kernel
private lemma r1_b1_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 227668751 258046918656 inner2Rg4 r1FreqC1).hi ≤ (3627100119172548130411199867843669160073333403140568) := by decide +kernel
private lemma r1_b1_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 227668751 258046918656 inner2Rg5 r1FreqC1).hi ≤ (1000364424706005181911099603942959341541486330896402) := by decide +kernel
private lemma r1_blk_1 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 1 inner2RadBlkDef) 11008 8 227668751 258046918656 r1FreqG).hi ≤ 290183716420368689114999572735861204373023970925960232960 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_1 _ _ _ _ _ inner2RData_eq_1, r1FreqG_chunks]
  simp only [r1_fast_append]
  have hc0 := r1_rows_chunk_hi (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 r1FreqC0 (-168380887854082087634550307182677454134856532775563383) (-438251795333021578735388498665893895730007137295301256628) (-3747854618211983032331800757039524770723274776908016079483) (2493866442288372773996386733106936719416360496159602020063) (847271999293763472126248688897639419783442836465309151038) (1135233275693887765734921031008092990217021969075204781258) r1_b1_g0_c0 r1_b1_g1_c0 r1_b1_g2_c0 r1_b1_g3_c0 r1_b1_g4_c0 r1_b1_g5_c0
  have hc1 := r1_rows_chunk_hi (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 r1FreqC1 (3519138842438574334111142145789844485644191738) (35711340772269571483992299428117742213282913597448) (393808442978484629657451060094423541322938652563084) (1894604925322797041890019519388159592439839371889314) (3627100119172548130411199867843669160073333403140568) (1000364424706005181911099603942959341541486330896402) r1_b1_g0_c1 r1_b1_g1_c1 r1_b1_g2_c1 r1_b1_g3_c1 r1_b1_g4_c1 r1_b1_g5_c1
  omega

private lemma r1_b2_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 227668751 258046918656 inner2Rg0 r1FreqC0).hi ≤ (9486880228876179027309527689489891872599924675614862706) := by decide +kernel
private lemma r1_b2_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 227668751 258046918656 inner2Rg1 r1FreqC0).hi ≤ (-2337858271622520776806692197919561398336004966783039722419) := by decide +kernel
private lemma r1_b2_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 227668751 258046918656 inner2Rg2 r1FreqC0).hi ≤ (-18864723697176579210750178688204082955521523490438863326927) := by decide +kernel
private lemma r1_b2_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 227668751 258046918656 inner2Rg3 r1FreqC0).hi ≤ (12828774996071491239247127279837768649249422968607789479225) := by decide +kernel
private lemma r1_b2_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 227668751 258046918656 inner2Rg4 r1FreqC0).hi ≤ (3724323605836927757515374792915976862465255391520296486072) := by decide +kernel
private lemma r1_b2_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 227668751 258046918656 inner2Rg5 r1FreqC0).hi ≤ (6114039155050904620231839593764959367521051223339249542925) := by decide +kernel
private lemma r1_b2_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 227668751 258046918656 inner2Rg0 r1FreqC1).hi ≤ (181413293279445898088857164010146129474173278512) := by decide +kernel
private lemma r1_b2_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 227668751 258046918656 inner2Rg1 r1FreqC1).hi ≤ (162758598741741002414605139856963940801548619859722) := by decide +kernel
private lemma r1_b2_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 227668751 258046918656 inner2Rg2 r1FreqC1).hi ≤ (1695870346225417424043440884877219134337113123859446) := by decide +kernel
private lemma r1_b2_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 227668751 258046918656 inner2Rg3 r1FreqC1).hi ≤ (8072297596187420394338929178639845228693716841950706) := by decide +kernel
private lemma r1_b2_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 227668751 258046918656 inner2Rg4 r1FreqC1).hi ≤ (15904066717037733351591652761631897140764738513387742) := by decide +kernel
private lemma r1_b2_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 227668751 258046918656 inner2Rg5 r1FreqC1).hi ≤ (4367431776806077111877952986587539469808577313443714) := by decide +kernel
private lemma r1_blk_2 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 2 inner2RadBlkDef) 11008 8 227668751 258046918656 r1FreqG).hi ≤ 1474480642401373613587877071621913154310155302476888145920 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_2 _ _ _ _ _ inner2RData_eq_2, r1FreqG_chunks]
  simp only [r1_fast_append]
  have hc0 := r1_rows_chunk_hi (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 r1FreqC0 (9486880228876179027309527689489891872599924675614862706) (-2337858271622520776806692197919561398336004966783039722419) (-18864723697176579210750178688204082955521523490438863326927) (12828774996071491239247127279837768649249422968607789479225) (3724323605836927757515374792915976862465255391520296486072) (6114039155050904620231839593764959367521051223339249542925) r1_b2_g0_c0 r1_b2_g1_c0 r1_b2_g2_c0 r1_b2_g3_c0 r1_b2_g4_c0 r1_b2_g5_c0
  have hc1 := r1_rows_chunk_hi (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 r1FreqC1 (181413293279445898088857164010146129474173278512) (162758598741741002414605139856963940801548619859722) (1695870346225417424043440884877219134337113123859446) (8072297596187420394338929178639845228693716841950706) (15904066717037733351591652761631897140764738513387742) (4367431776806077111877952986587539469808577313443714) r1_b2_g0_c1 r1_b2_g1_c1 r1_b2_g2_c1 r1_b2_g3_c1 r1_b2_g4_c1 r1_b2_g5_c1
  omega

private lemma r1_b3_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 227668751 258046918656 inner2Rg0 r1FreqC0).hi ≤ (5786456992403579571581389227355962441106503894146148280) := by decide +kernel
private lemma r1_b3_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 227668751 258046918656 inner2Rg1 r1FreqC0).hi ≤ (-718553505281918259878661819782703272292968134645605523498) := by decide +kernel
private lemma r1_b3_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 227668751 258046918656 inner2Rg2 r1FreqC0).hi ≤ (-5478755101467817583996090851093179360184586456086801495809) := by decide +kernel
private lemma r1_b3_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 227668751 258046918656 inner2Rg3 r1FreqC0).hi ≤ (3808443914269795226665824628335279351532246246022789631401) := by decide +kernel
private lemma r1_b3_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 227668751 258046918656 inner2Rg4 r1FreqC0).hi ≤ (918253754951659059603423498972959582051764520213260370501) := by decide +kernel
private lemma r1_b3_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 227668751 258046918656 inner2Rg5 r1FreqC0).hi ≤ (1897230185828197441516793587495822455772768780198841046457) := by decide +kernel
private lemma r1_b3_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 227668751 258046918656 inner2Rg0 r1FreqC1).hi ≤ (123306587551746655943108277889995401173894956412) := by decide +kernel
private lemma r1_b3_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 227668751 258046918656 inner2Rg1 r1FreqC1).hi ≤ (58349398131732010617517792932925577792863325650380) := by decide +kernel
private lemma r1_b3_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 227668751 258046918656 inner2Rg2 r1FreqC1).hi ≤ (576355235727541190771812865084200070589726049998868) := by decide +kernel
private lemma r1_b3_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 227668751 258046918656 inner2Rg3 r1FreqC1).hi ≤ (2711803366747212013277422805985199138085589156206796) := by decide +kernel
private lemma r1_b3_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 227668751 258046918656 inner2Rg4 r1FreqC1).hi ≤ (5503616804362530680147839678229958509923561065412408) := by decide +kernel
private lemma r1_b3_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 227668751 258046918656 inner2Rg5 r1FreqC1).hi ≤ (1503581085516557687351429297830145229808327317423774) := by decide +kernel
private lemma r1_blk_3 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 3 inner2RadBlkDef) 11008 8 227668751 258046918656 r1FreqG).hi ≤ 432536276705823787346568097585913154364680925122152890368 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_3 _ _ _ _ _ inner2RData_eq_3, r1FreqG_chunks]
  simp only [r1_fast_append]
  have hc0 := r1_rows_chunk_hi (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 r1FreqC0 (5786456992403579571581389227355962441106503894146148280) (-718553505281918259878661819782703272292968134645605523498) (-5478755101467817583996090851093179360184586456086801495809) (3808443914269795226665824628335279351532246246022789631401) (918253754951659059603423498972959582051764520213260370501) (1897230185828197441516793587495822455772768780198841046457) r1_b3_g0_c0 r1_b3_g1_c0 r1_b3_g2_c0 r1_b3_g3_c0 r1_b3_g4_c0 r1_b3_g5_c0
  have hc1 := r1_rows_chunk_hi (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 r1FreqC1 (123306587551746655943108277889995401173894956412) (58349398131732010617517792932925577792863325650380) (576355235727541190771812865084200070589726049998868) (2711803366747212013277422805985199138085589156206796) (5503616804362530680147839678229958509923561065412408) (1503581085516557687351429297830145229808327317423774) r1_b3_g0_c1 r1_b3_g1_c1 r1_b3_g2_c1 r1_b3_g3_c1 r1_b3_g4_c1 r1_b3_g5_c1
  omega

private lemma r1_b4_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 227668751 258046918656 inner2Rg0 r1FreqC0).hi ≤ (10918744632134288325654680814310982973008207741265162703) := by decide +kernel
private lemma r1_b4_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 227668751 258046918656 inner2Rg1 r1FreqC0).hi ≤ (-1095813757468174126092395044872338231197119980528069077523) := by decide +kernel
private lemma r1_b4_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 227668751 258046918656 inner2Rg2 r1FreqC0).hi ≤ (-8115771549105486928906414035382850368043888365219881753859) := by decide +kernel
private lemma r1_b4_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 227668751 258046918656 inner2Rg3 r1FreqC0).hi ≤ (5706876955240566376273294034493937785563579692874592188381) := by decide +kernel
private lemma r1_b4_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 227668751 258046918656 inner2Rg4 r1FreqC0).hi ≤ (1229719683087754787615481362102743333926767642327486057023) := by decide +kernel
private lemma r1_b4_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 227668751 258046918656 inner2Rg5 r1FreqC0).hi ≤ (2908148418189457932588982129888206904338569447550123246547) := by decide +kernel
private lemma r1_b4_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 227668751 258046918656 inner2Rg0 r1FreqC1).hi ≤ (230842517476342906977418999119591353600198923098) := by decide +kernel
private lemma r1_b4_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 227668751 258046918656 inner2Rg1 r1FreqC1).hi ≤ (87714306117520210183107639002749526278615596784048) := by decide +kernel
private lemma r1_b4_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 227668751 258046918656 inner2Rg2 r1FreqC1).hi ≤ (842786043245942899436962923355724654986089777667892) := by decide +kernel
private lemma r1_b4_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 227668751 258046918656 inner2Rg3 r1FreqC1).hi ≤ (3939875049356368746252976699940704315027863880750970) := by decide +kernel
private lemma r1_b4_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 227668751 258046918656 inner2Rg4 r1FreqC1).hi ≤ (8126894974674257947855668004962958386786156117540980) := by decide +kernel
private lemma r1_b4_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 227668751 258046918656 inner2Rg5 r1FreqC1).hi ≤ (2213961551615296959197730221685058712932239885825734) := by decide +kernel
private lemma r1_blk_4 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 4 inner2RadBlkDef) 11008 8 227668751 258046918656 r1FreqG).hi ≤ 644273193210762444501465993201541816397074471658369056768 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_4 _ _ _ _ _ inner2RData_eq_4, r1FreqG_chunks]
  simp only [r1_fast_append]
  have hc0 := r1_rows_chunk_hi (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 r1FreqC0 (10918744632134288325654680814310982973008207741265162703) (-1095813757468174126092395044872338231197119980528069077523) (-8115771549105486928906414035382850368043888365219881753859) (5706876955240566376273294034493937785563579692874592188381) (1229719683087754787615481362102743333926767642327486057023) (2908148418189457932588982129888206904338569447550123246547) r1_b4_g0_c0 r1_b4_g1_c0 r1_b4_g2_c0 r1_b4_g3_c0 r1_b4_g4_c0 r1_b4_g5_c0
  have hc1 := r1_rows_chunk_hi (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 r1FreqC1 (230842517476342906977418999119591353600198923098) (87714306117520210183107639002749526278615596784048) (842786043245942899436962923355724654986089777667892) (3939875049356368746252976699940704315027863880750970) (8126894974674257947855668004962958386786156117540980) (2213961551615296959197730221685058712932239885825734) r1_b4_g0_c1 r1_b4_g1_c1 r1_b4_g2_c1 r1_b4_g3_c1 r1_b4_g4_c1 r1_b4_g5_c1
  omega

private lemma r1_b5_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 227668751 258046918656 inner2Rg0 r1FreqC0).hi ≤ (46747641316103637853229336272548064141658713021802888763) := by decide +kernel
private lemma r1_b5_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 227668751 258046918656 inner2Rg1 r1FreqC0).hi ≤ (-3394481850900412757294933305264610854384348596368551324276) := by decide +kernel
private lemma r1_b5_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 227668751 258046918656 inner2Rg2 r1FreqC0).hi ≤ (-23619922316075335456515514102171859065756181985711533819128) := by decide +kernel
private lemma r1_b5_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 227668751 258046918656 inner2Rg3 r1FreqC0).hi ≤ (17033715766503667590886704578852124481042221446471250203586) := by decide +kernel
private lemma r1_b5_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 227668751 258046918656 inner2Rg4 r1FreqC0).hi ≤ (2722001856747439332554062736144635733123196894612751584017) := by decide +kernel
private lemma r1_b5_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 227668751 258046918656 inner2Rg5 r1FreqC0).hi ≤ (9110478459911303447696151858707205214561166214659846001278) := by decide +kernel
private lemma r1_b5_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 227668751 258046918656 inner2Rg0 r1FreqC1).hi ≤ (883497177047818393363028601322044556017306156170) := by decide +kernel
private lemma r1_b5_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 227668751 258046918656 inner2Rg1 r1FreqC1).hi ≤ (237468825220721211474403955693474074827592964666592) := by decide +kernel
private lemma r1_b5_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 227668751 258046918656 inner2Rg2 r1FreqC1).hi ≤ (2149541689724519635814532011286789772586535327403808) := by decide +kernel
private lemma r1_b5_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 227668751 258046918656 inner2Rg3 r1FreqC1).hi ≤ (9898020413111104094480157387290210758137586392638994) := by decide +kernel
private lemma r1_b5_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 227668751 258046918656 inner2Rg4 r1FreqC1).hi ≤ (21192028756098338011024992320584512536029202048339020) := by decide +kernel
private lemma r1_b5_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 227668751 258046918656 inner2Rg5 r1FreqC1).hi ≤ (5735534782190625657291111035339922383767826704839024) := by decide +kernel
private lemma r1_blk_5 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 5 inner2RadBlkDef) 11008 8 227668751 258046918656 r1FreqG).hi ≤ 1899110262582349516884795689558943392928798259642294599680 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_5 _ _ _ _ _ inner2RData_eq_5, r1FreqG_chunks]
  simp only [r1_fast_append]
  have hc0 := r1_rows_chunk_hi (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 r1FreqC0 (46747641316103637853229336272548064141658713021802888763) (-3394481850900412757294933305264610854384348596368551324276) (-23619922316075335456515514102171859065756181985711533819128) (17033715766503667590886704578852124481042221446471250203586) (2722001856747439332554062736144635733123196894612751584017) (9110478459911303447696151858707205214561166214659846001278) r1_b5_g0_c0 r1_b5_g1_c0 r1_b5_g2_c0 r1_b5_g3_c0 r1_b5_g4_c0 r1_b5_g5_c0
  have hc1 := r1_rows_chunk_hi (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 r1FreqC1 (883497177047818393363028601322044556017306156170) (237468825220721211474403955693474074827592964666592) (2149541689724519635814532011286789772586535327403808) (9898020413111104094480157387290210758137586392638994) (21192028756098338011024992320584512536029202048339020) (5735534782190625657291111035339922383767826704839024) r1_b5_g0_c1 r1_b5_g1_c1 r1_b5_g2_c1 r1_b5_g3_c1 r1_b5_g4_c1 r1_b5_g5_c1
  omega

private lemma r1_b6_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 227668751 258046918656 inner2Rg0 r1FreqC0).hi ≤ (106016264257471493164404081500289448637642434974598416460) := by decide +kernel
private lemma r1_b6_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 227668751 258046918656 inner2Rg1 r1FreqC0).hi ≤ (-5534932629109205570457758913305820108752506179438445332833) := by decide +kernel
private lemma r1_b6_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 227668751 258046918656 inner2Rg2 r1FreqC0).hi ≤ (-34840577581246261219963586280058745072378406020611504319298) := by decide +kernel
private lemma r1_b6_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 227668751 258046918656 inner2Rg3 r1FreqC0).hi ≤ (26201954449431992574936269375773274442975734787441947704193) := by decide +kernel
private lemma r1_b6_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 227668751 258046918656 inner2Rg4 r1FreqC0).hi ≤ (1802173732815721507615074288588660878407729996534597436366) := by decide +kernel
private lemma r1_b6_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 227668751 258046918656 inner2Rg5 r1FreqC0).hi ≤ (15130966070404828116971575947602063265769975153025901597236) := by decide +kernel
private lemma r1_b6_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 227668751 258046918656 inner2Rg0 r1FreqC1).hi ≤ (1909331792022812911139846951044956016469360299538) := by decide +kernel
private lemma r1_b6_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 227668751 258046918656 inner2Rg1 r1FreqC1).hi ≤ (356898379101389116825708908571004870460077585021620) := by decide +kernel
private lemma r1_b6_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 227668751 258046918656 inner2Rg2 r1FreqC1).hi ≤ (2938833440176488494060524748073270694122312495984092) := by decide +kernel
private lemma r1_b6_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 227668751 258046918656 inner2Rg3 r1FreqC1).hi ≤ (13169415347851955719433491229819932578099232115135964) := by decide +kernel
private lemma r1_b6_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 227668751 258046918656 inner2Rg4 r1FreqC1).hi ≤ (30092171846523687614886828391356386831710702702409714) := by decide +kernel
private lemma r1_b6_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 227668751 258046918656 inner2Rg5 r1FreqC1).hi ≤ (8054490788298704938189937250337586282730899002470932) := by decide +kernel
private lemma r1_blk_6 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 6 inner2RadBlkDef) 11008 8 227668751 258046918656 r1FreqG).hi ≤ 2866461930926259696383392492172698640356347164434800574464 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_6 _ _ _ _ _ inner2RData_eq_6, r1FreqG_chunks]
  simp only [r1_fast_append]
  have hc0 := r1_rows_chunk_hi (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 r1FreqC0 (106016264257471493164404081500289448637642434974598416460) (-5534932629109205570457758913305820108752506179438445332833) (-34840577581246261219963586280058745072378406020611504319298) (26201954449431992574936269375773274442975734787441947704193) (1802173732815721507615074288588660878407729996534597436366) (15130966070404828116971575947602063265769975153025901597236) r1_b6_g0_c0 r1_b6_g1_c0 r1_b6_g2_c0 r1_b6_g3_c0 r1_b6_g4_c0 r1_b6_g5_c0
  have hc1 := r1_rows_chunk_hi (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 r1FreqC1 (1909331792022812911139846951044956016469360299538) (356898379101389116825708908571004870460077585021620) (2938833440176488494060524748073270694122312495984092) (13169415347851955719433491229819932578099232115135964) (30092171846523687614886828391356386831710702702409714) (8054490788298704938189937250337586282730899002470932) r1_b6_g0_c1 r1_b6_g1_c1 r1_b6_g2_c1 r1_b6_g3_c1 r1_b6_g4_c1 r1_b6_g5_c1
  omega

private lemma r1_b7_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 227668751 258046918656 inner2Rg0 r1FreqC0).hi ≤ (81583809184781603004385259833195484810863160201662810504) := by decide +kernel
private lemma r1_b7_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 227668751 258046918656 inner2Rg1 r1FreqC0).hi ≤ (-3549809378407167783786158331920444448005426421343097847723) := by decide +kernel
private lemma r1_b7_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 227668751 258046918656 inner2Rg2 r1FreqC0).hi ≤ (-20574354639359868393823689547783671435598898611689274307361) := by decide +kernel
private lemma r1_b7_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 227668751 258046918656 inner2Rg3 r1FreqC0).hi ≤ (16034484837090080389130683938205910898698905321520087399810) := by decide +kernel
private lemma r1_b7_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 227668751 258046918656 inner2Rg4 r1FreqC0).hi ≤ (-114946139583250391873159214084048533335334739498961280066) := by decide +kernel
private lemma r1_b7_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 227668751 258046918656 inner2Rg5 r1FreqC0).hi ≤ (9851809591450316882562142748944421674950415254409013602292) := by decide +kernel
private lemma r1_b7_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 227668751 258046918656 inner2Rg0 r1FreqC1).hi ≤ (1728471599509788324154458724869569221608649524024) := by decide +kernel
private lemma r1_b7_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 227668751 258046918656 inner2Rg1 r1FreqC1).hi ≤ (267024921379430149360332563559052989061347937793402) := by decide +kernel
private lemma r1_b7_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 227668751 258046918656 inner2Rg2 r1FreqC1).hi ≤ (2034928637428547674202839143852982375358675824978986) := by decide +kernel
private lemma r1_b7_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 227668751 258046918656 inner2Rg3 r1FreqC1).hi ≤ (8853853478755022259710221444143007835492682708847362) := by decide +kernel
private lemma r1_b7_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 227668751 258046918656 inner2Rg4 r1FreqC1).hi ≤ (21561845641426286519906900545531656721944954260629404) := by decide +kernel
private lemma r1_b7_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 227668751 258046918656 inner2Rg5 r1FreqC1).hi ≤ (5695396571876689170643542389548923447644375068605198) := by decide +kernel
private lemma r1_blk_7 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 7 inner2RadBlkDef) 11008 8 227668751 258046918656 r1FreqG).hi ≤ 1729295571084337341401672545194116874988201277444283432960 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_7 _ _ _ _ _ inner2RData_eq_7, r1FreqG_chunks]
  simp only [r1_fast_append]
  have hc0 := r1_rows_chunk_hi (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 r1FreqC0 (81583809184781603004385259833195484810863160201662810504) (-3549809378407167783786158331920444448005426421343097847723) (-20574354639359868393823689547783671435598898611689274307361) (16034484837090080389130683938205910898698905321520087399810) (-114946139583250391873159214084048533335334739498961280066) (9851809591450316882562142748944421674950415254409013602292) r1_b7_g0_c0 r1_b7_g1_c0 r1_b7_g2_c0 r1_b7_g3_c0 r1_b7_g4_c0 r1_b7_g5_c0
  have hc1 := r1_rows_chunk_hi (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 r1FreqC1 (1728471599509788324154458724869569221608649524024) (267024921379430149360332563559052989061347937793402) (2034928637428547674202839143852982375358675824978986) (8853853478755022259710221444143007835492682708847362) (21561845641426286519906900545531656721944954260629404) (5695396571876689170643542389548923447644375068605198) r1_b7_g0_c1 r1_b7_g1_c1 r1_b7_g2_c1 r1_b7_g3_c1 r1_b7_g4_c1 r1_b7_g5_c1
  omega

private lemma r1_b8_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 227668751 258046918656 inner2Rg0 r1FreqC0).hi ≤ (76459254402318638082291700096435933302940561407802534922) := by decide +kernel
private lemma r1_b8_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 227668751 258046918656 inner2Rg1 r1FreqC0).hi ≤ (-3049959028764301737333271361422511126427806805198467039219) := by decide +kernel
private lemma r1_b8_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 227668751 258046918656 inner2Rg2 r1FreqC0).hi ≤ (-16807655955198139021275479005774109811421093330891349412176) := by decide +kernel
private lemma r1_b8_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 227668751 258046918656 inner2Rg3 r1FreqC0).hi ≤ (13391836784359080725523775800274592738337272511305261426567) := by decide +kernel
private lemma r1_b8_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 227668751 258046918656 inner2Rg4 r1FreqC0).hi ≤ (-720801250117632572091667998653394003645968397267713005802) := by decide +kernel
private lemma r1_b8_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 227668751 258046918656 inner2Rg5 r1FreqC0).hi ≤ (8542645930289424401792029713114101360257430124709811582395) := by decide +kernel
private lemma r1_b8_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 227668751 258046918656 inner2Rg0 r1FreqC1).hi ≤ (1705882978503134877544778660880786291748427790878) := by decide +kernel
private lemma r1_b8_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 227668751 258046918656 inner2Rg1 r1FreqC1).hi ≤ (238540539821539422116607512489591012716435962986886) := by decide +kernel
private lemma r1_b8_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 227668751 258046918656 inner2Rg2 r1FreqC1).hi ≤ (1733808414097734050695432239884681414848230115584130) := by decide +kernel
private lemma r1_b8_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 227668751 258046918656 inner2Rg3 r1FreqC1).hi ≤ (7397862924318460240635896740767201099468079881763134) := by decide +kernel
private lemma r1_b8_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 227668751 258046918656 inner2Rg4 r1FreqC1).hi ≤ (18780971091038905148262312036707881655382695820339852) := by decide +kernel
private lemma r1_b8_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 227668751 258046918656 inner2Rg5 r1FreqC1).hi ≤ (4922083704048602896215556970221346127008678872045380) := by decide +kernel
private lemma r1_blk_8 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 8 inner2RadBlkDef) 11008 8 227668751 258046918656 r1FreqG).hi ≤ 1432964853867493181661412760355132405594033501885941415936 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_8 _ _ _ _ _ inner2RData_eq_8, r1FreqG_chunks]
  simp only [r1_fast_append]
  have hc0 := r1_rows_chunk_hi (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 r1FreqC0 (76459254402318638082291700096435933302940561407802534922) (-3049959028764301737333271361422511126427806805198467039219) (-16807655955198139021275479005774109811421093330891349412176) (13391836784359080725523775800274592738337272511305261426567) (-720801250117632572091667998653394003645968397267713005802) (8542645930289424401792029713114101360257430124709811582395) r1_b8_g0_c0 r1_b8_g1_c0 r1_b8_g2_c0 r1_b8_g3_c0 r1_b8_g4_c0 r1_b8_g5_c0
  have hc1 := r1_rows_chunk_hi (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 r1FreqC1 (1705882978503134877544778660880786291748427790878) (238540539821539422116607512489591012716435962986886) (1733808414097734050695432239884681414848230115584130) (7397862924318460240635896740767201099468079881763134) (18780971091038905148262312036707881655382695820339852) (4922083704048602896215556970221346127008678872045380) r1_b8_g0_c1 r1_b8_g1_c1 r1_b8_g2_c1 r1_b8_g3_c1 r1_b8_g4_c1 r1_b8_g5_c1
  omega

private lemma r1_b9_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 227668751 258046918656 inner2Rg0 r1FreqC0).hi ≤ (204881549325010035407269499084685036609919321326468774139) := by decide +kernel
private lemma r1_b9_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 227668751 258046918656 inner2Rg1 r1FreqC0).hi ≤ (-7419283363380619846737403930660076663020199230707025110722) := by decide +kernel
private lemma r1_b9_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 227668751 258046918656 inner2Rg2 r1FreqC0).hi ≤ (-38184949812954558973023915197818934844489976783491484729853) := by decide +kernel
private lemma r1_b9_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 227668751 258046918656 inner2Rg3 r1FreqC0).hi ≤ (31357321936193847174419735329205385493766532550159520843164) := by decide +kernel
private lemma r1_b9_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 227668751 258046918656 inner2Rg4 r1FreqC0).hi ≤ (-3672746346476610479441829775590371192030949063223766449986) := by decide +kernel
private lemma r1_b9_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 227668751 258046918656 inner2Rg5 r1FreqC0).hi ≤ (21037664310651299608800342618971478575189142265863687036474) := by decide +kernel
private lemma r1_b9_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 227668751 258046918656 inner2Rg0 r1FreqC1).hi ≤ (4084821880181502004964165375991607792985741079220) := by decide +kernel
private lemma r1_b9_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 227668751 258046918656 inner2Rg1 r1FreqC1).hi ≤ (508943434257433197752950788743790543638368299949546) := by decide +kernel
private lemma r1_b9_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 227668751 258046918656 inner2Rg2 r1FreqC1).hi ≤ (3470997543321888784231070087613794483016682208589668) := by decide +kernel
private lemma r1_b9_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 227668751 258046918656 inner2Rg3 r1FreqC1).hi ≤ (14380683559306580075375803472759748522423297272637252) := by decide +kernel
private lemma r1_b9_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 227668751 258046918656 inner2Rg4 r1FreqC1).hi ≤ (38792809174995825840537184723304208559028041710163886) := by decide +kernel
private lemma r1_b9_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 227668751 258046918656 inner2Rg5 r1FreqC1).hi ≤ (10053921942422849285333453968049118044680072747492708) := by decide +kernel
private lemma r1_blk_9 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 9 inner2RadBlkDef) 11008 8 227668751 258046918656 r1FreqG).hi ≤ 3323898969444269334749095319391867319487205318892084789248 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_9 _ _ _ _ _ inner2RData_eq_9, r1FreqG_chunks]
  simp only [r1_fast_append]
  have hc0 := r1_rows_chunk_hi (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 r1FreqC0 (204881549325010035407269499084685036609919321326468774139) (-7419283363380619846737403930660076663020199230707025110722) (-38184949812954558973023915197818934844489976783491484729853) (31357321936193847174419735329205385493766532550159520843164) (-3672746346476610479441829775590371192030949063223766449986) (21037664310651299608800342618971478575189142265863687036474) r1_b9_g0_c0 r1_b9_g1_c0 r1_b9_g2_c0 r1_b9_g3_c0 r1_b9_g4_c0 r1_b9_g5_c0
  have hc1 := r1_rows_chunk_hi (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 r1FreqC1 (4084821880181502004964165375991607792985741079220) (508943434257433197752950788743790543638368299949546) (3470997543321888784231070087613794483016682208589668) (14380683559306580075375803472759748522423297272637252) (38792809174995825840537184723304208559028041710163886) (10053921942422849285333453968049118044680072747492708) r1_b9_g0_c1 r1_b9_g1_c1 r1_b9_g2_c1 r1_b9_g3_c1 r1_b9_g4_c1 r1_b9_g5_c1
  omega

private lemma r1_b10_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 227668751 258046918656 inner2Rg0 r1FreqC0).hi ≤ (4929476009153523232341262033017684089292625563142113183) := by decide +kernel
private lemma r1_b10_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 227668751 258046918656 inner2Rg1 r1FreqC0).hi ≤ (-169077453785316966140814513745347901296170723745507584610) := by decide +kernel
private lemma r1_b10_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 227668751 258046918656 inner2Rg2 r1FreqC0).hi ≤ (-831688943806218973951062830866535722687397220032627253269) := by decide +kernel
private lemma r1_b10_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 227668751 258046918656 inner2Rg3 r1FreqC0).hi ≤ (696933789044321664317630961876894520894445191945253916924) := by decide +kernel
private lemma r1_b10_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 227668751 258046918656 inner2Rg4 r1FreqC0).hi ≤ (-110882220944737711047540809791348924186914288517491288254) := by decide +kernel
private lemma r1_b10_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 227668751 258046918656 inner2Rg5 r1FreqC0).hi ≤ (483225573100238807400776656721743456426043219778804973754) := by decide +kernel
private lemma r1_b10_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 227668751 258046918656 inner2Rg0 r1FreqC1).hi ≤ (117182421967327537173958957714070587538805225600) := by decide +kernel
private lemma r1_b10_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 227668751 258046918656 inner2Rg1 r1FreqC1).hi ≤ (13688532504311395609283852880148796859320577035096) := by decide +kernel
private lemma r1_b10_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 227668751 258046918656 inner2Rg2 r1FreqC1).hi ≤ (89524576871113341784043157665372019835069328136434) := by decide +kernel
private lemma r1_b10_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 227668751 258046918656 inner2Rg3 r1FreqC1).hi ≤ (362838532850929655972731594239516232420374881575106) := by decide +kernel
private lemma r1_b10_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 227668751 258046918656 inner2Rg4 r1FreqC1).hi ≤ (1022333840639032827688914605914864831245590722245094) := by decide +kernel
private lemma r1_b10_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 227668751 258046918656 inner2Rg5 r1FreqC1).hi ≤ (262844163337184736619430028161091695884965039344628) := by decide +kernel
private lemma r1_blk_10 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 10 inner2RadBlkDef) 11008 8 227668751 258046918656 r1FreqG).hi ≤ 73462841123215273169529138848597905295467383222970613760 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_10 _ _ _ _ _ inner2RData_eq_10, r1FreqG_chunks]
  simp only [r1_fast_append]
  have hc0 := r1_rows_chunk_hi (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 r1FreqC0 (4929476009153523232341262033017684089292625563142113183) (-169077453785316966140814513745347901296170723745507584610) (-831688943806218973951062830866535722687397220032627253269) (696933789044321664317630961876894520894445191945253916924) (-110882220944737711047540809791348924186914288517491288254) (483225573100238807400776656721743456426043219778804973754) r1_b10_g0_c0 r1_b10_g1_c0 r1_b10_g2_c0 r1_b10_g3_c0 r1_b10_g4_c0 r1_b10_g5_c0
  have hc1 := r1_rows_chunk_hi (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 r1FreqC1 (117182421967327537173958957714070587538805225600) (13688532504311395609283852880148796859320577035096) (89524576871113341784043157665372019835069328136434) (362838532850929655972731594239516232420374881575106) (1022333840639032827688914605914864831245590722245094) (262844163337184736619430028161091695884965039344628) r1_b10_g0_c1 r1_b10_g1_c1 r1_b10_g2_c1 r1_b10_g3_c1 r1_b10_g4_c1 r1_b10_g5_c1
  omega

private lemma r1_b11_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 227668751 258046918656 inner2Rg0 r1FreqC0).hi ≤ (209180753841502235797892107979762344977430988012708611927) := by decide +kernel
private lemma r1_b11_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 227668751 258046918656 inner2Rg1 r1FreqC0).hi ≤ (-6900409801039200617895080875536995067042023632895345219611) := by decide +kernel
private lemma r1_b11_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 227668751 258046918656 inner2Rg2 r1FreqC0).hi ≤ (-32711315991329341910432807708639605229714011710165471965995) := by decide +kernel
private lemma r1_b11_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 227668751 258046918656 inner2Rg3 r1FreqC0).hi ≤ (27865881779025234686677107679655547248262258273424767268270) := by decide +kernel
private lemma r1_b11_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 227668751 258046918656 inner2Rg4 r1FreqC0).hi ≤ (-5386158634184842246095325779858520280740471670104124858590) := by decide +kernel
private lemma r1_b11_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 227668751 258046918656 inner2Rg5 r1FreqC0).hi ≤ (19847846361642775760805869585542874140791082529098188640544) := by decide +kernel
private lemma r1_b11_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 227668751 258046918656 inner2Rg0 r1FreqC1).hi ≤ (4526115704988611801685538083560773797333964167968) := by decide +kernel
private lemma r1_b11_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 227668751 258046918656 inner2Rg1 r1FreqC1).hi ≤ (503270207881883223570143453324214413100439776886912) := by decide +kernel
private lemma r1_b11_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 227668751 258046918656 inner2Rg2 r1FreqC1).hi ≤ (3179512707686517795795710084671759093654780217565388) := by decide +kernel
private lemma r1_b11_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 227668751 258046918656 inner2Rg3 r1FreqC1).hi ≤ (12636025421945946389178455201973119848387517844305212) := by decide +kernel
private lemma r1_b11_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 227668751 258046918656 inner2Rg4 r1FreqC1).hi ≤ (36983382514974567323177054294039294875177583867904636) := by decide +kernel
private lemma r1_b11_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 227668751 258046918656 inner2Rg5 r1FreqC1).hi ≤ (9444669466467516028376395758436414514464710949101936) := by decide +kernel
private lemma r1_blk_11 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 11 inner2RadBlkDef) 11008 8 227668751 258046918656 r1FreqG).hi ≤ 2925918656805256983477948952093294415253024566605175062528 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_11 _ _ _ _ _ inner2RData_eq_11, r1FreqG_chunks]
  simp only [r1_fast_append]
  have hc0 := r1_rows_chunk_hi (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 r1FreqC0 (209180753841502235797892107979762344977430988012708611927) (-6900409801039200617895080875536995067042023632895345219611) (-32711315991329341910432807708639605229714011710165471965995) (27865881779025234686677107679655547248262258273424767268270) (-5386158634184842246095325779858520280740471670104124858590) (19847846361642775760805869585542874140791082529098188640544) r1_b11_g0_c0 r1_b11_g1_c0 r1_b11_g2_c0 r1_b11_g3_c0 r1_b11_g4_c0 r1_b11_g5_c0
  have hc1 := r1_rows_chunk_hi (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 r1FreqC1 (4526115704988611801685538083560773797333964167968) (503270207881883223570143453324214413100439776886912) (3179512707686517795795710084671759093654780217565388) (12636025421945946389178455201973119848387517844305212) (36983382514974567323177054294039294875177583867904636) (9444669466467516028376395758436414514464710949101936) r1_b11_g0_c1 r1_b11_g1_c1 r1_b11_g2_c1 r1_b11_g3_c1 r1_b11_g4_c1 r1_b11_g5_c1
  omega

private lemma r1_b12_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 227668751 258046918656 inner2Rg0 r1FreqC0).hi ≤ (41808957533517012425752643473722704237655282114907060733) := by decide +kernel
private lemma r1_b12_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 227668751 258046918656 inner2Rg1 r1FreqC0).hi ≤ (-1326327504740526482792048245984171930747163887624758886324) := by decide +kernel
private lemma r1_b12_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 227668751 258046918656 inner2Rg2 r1FreqC0).hi ≤ (-6035307897866036402175271470803529361674971628921054945297) := by decide +kernel
private lemma r1_b12_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 227668751 258046918656 inner2Rg3 r1FreqC0).hi ≤ (5236421822205997919966521602052246587442907526726020885085) := by decide +kernel
private lemma r1_b12_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 227668751 258046918656 inner2Rg4 r1FreqC0).hi ≤ (-1210372930433499650142733395049907614323378693302162683033) := by decide +kernel
private lemma r1_b12_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 227668751 258046918656 inner2Rg5 r1FreqC0).hi ≤ (3841302965519775817254158752554396435797680359924262206985) := by decide +kernel
private lemma r1_b12_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 227668751 258046918656 inner2Rg0 r1FreqC1).hi ≤ (987490952456396998616255181406257407572023801420) := by decide +kernel
private lemma r1_b12_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 227668751 258046918656 inner2Rg1 r1FreqC1).hi ≤ (104616915400812031363346594980489736775683317586036) := by decide +kernel
private lemma r1_b12_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 227668751 258046918656 inner2Rg2 r1FreqC1).hi ≤ (636716136619997070414450702646278839552340421398002) := by decide +kernel
private lemma r1_b12_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 227668751 258046918656 inner2Rg3 r1FreqC1).hi ≤ (2473105305095490633472501673015868923565383869030858) := by decide +kernel
private lemma r1_b12_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 227668751 258046918656 inner2Rg4 r1FreqC1).hi ≤ (7559046060574148171191343723040680488811145865869224) := by decide +kernel
private lemma r1_b12_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 227668751 258046918656 inner2Rg5 r1FreqC1).hi ≤ (1915826487446917637329917951326307678468257356359520) := by decide +kernel
private lemma r1_blk_12 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 12 inner2RadBlkDef) 11008 8 227668751 258046918656 r1FreqG).hi ≤ 547693746904471462349319033509280045896069618827316428800 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_12 _ _ _ _ _ inner2RData_eq_12, r1FreqG_chunks]
  simp only [r1_fast_append]
  have hc0 := r1_rows_chunk_hi (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 r1FreqC0 (41808957533517012425752643473722704237655282114907060733) (-1326327504740526482792048245984171930747163887624758886324) (-6035307897866036402175271470803529361674971628921054945297) (5236421822205997919966521602052246587442907526726020885085) (-1210372930433499650142733395049907614323378693302162683033) (3841302965519775817254158752554396435797680359924262206985) r1_b12_g0_c0 r1_b12_g1_c0 r1_b12_g2_c0 r1_b12_g3_c0 r1_b12_g4_c0 r1_b12_g5_c0
  have hc1 := r1_rows_chunk_hi (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 r1FreqC1 (987490952456396998616255181406257407572023801420) (104616915400812031363346594980489736775683317586036) (636716136619997070414450702646278839552340421398002) (2473105305095490633472501673015868923565383869030858) (7559046060574148171191343723040680488811145865869224) (1915826487446917637329917951326307678468257356359520) r1_b12_g0_c1 r1_b12_g1_c1 r1_b12_g2_c1 r1_b12_g3_c1 r1_b12_g4_c1 r1_b12_g5_c1
  omega

lemma r1_blks_ok : ∀ i (hi : i < 13),
    (evalInner2RadBlockQuad2 (inner2RBlks.getD i inner2RadBlkDef) 11008 8
      227668751 258046918656 r1FreqG).hi ≤ r1BlkHi[i]'(by simp [r1BlkHi]; omega) := by
  intro i hi
  interval_cases i
  · exact r1_blk_0
  · exact r1_blk_1
  · exact r1_blk_2
  · exact r1_blk_3
  · exact r1_blk_4
  · exact r1_blk_5
  · exact r1_blk_6
  · exact r1_blk_7
  · exact r1_blk_8
  · exact r1_blk_9
  · exact r1_blk_10
  · exact r1_blk_11
  · exact r1_blk_12

lemma r1_final_ok :
    let loBox := r1PrefBox.mulFast ⟨0, max 0 r1BlkHi.sum⟩
    (loBox.hi + r1HiScaled) * 40 * (10 : ℤ) ^ 22 ≤
      (1511410893 : ℤ) * 23685317815 * (8 * (11008 : ℤ)) * (10 : ℤ) ^ 59 := by
  decide

end PrimeGap186
