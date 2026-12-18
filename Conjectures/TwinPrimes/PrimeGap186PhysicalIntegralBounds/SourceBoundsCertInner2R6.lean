import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2VolterraBridge
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2RData
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R6PeA
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R6PeB
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R6PeC
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R6PeD
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R6PeE

set_option Elab.async false

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set

namespace PrimeGap186

def r6FreqG : List (ℕ × List (List CBox2)) :=
  r6FreqGA ++ r6FreqGB ++ r6FreqGC ++ r6FreqGD ++ r6FreqGE

def r6PrefBox : IBox2 := ⟨4712950105571526297718, 4712950105571526297719⟩
def r6BlkHi : List ℤ := [604568360687257015366606642490139851963798388736, 282041051311261741446644599897112755416151883776, 1540193927642079288195480832552436878141737140224, 483478405832704812072452127758788282974818271232, 744814092606690743150589882544811477394916376576, 2353709663595591683978439759283663654029080133632, 3943419762071701417233047148420542257594290405376, 2574726010075134657703385690736454709021862002688, 2231818380069432268886205444964312107163175616512, 5480571592770434480580037675959873922233138151424, 125524047235474436013406823587701275466984849408, 5138567544018221653241164026273774286503946485760, 990392056243630103058740236069872737822472929280]
def r6HiScaled : ℤ := 11581143892425451917855590753989279863084747

lemma r6_freq_ms : r6FreqG.map Prod.fst = List.range 144 := by decide +kernel

private def r6FreqC0 : List (ℕ × List (List CBox2)) := r6FreqGA ++ r6FreqGB
private def r6FreqC1 : List (ℕ × List (List CBox2)) := r6FreqGC ++ r6FreqGD
private def r6FreqC2 : List (ℕ × List (List CBox2)) := r6FreqGE

private lemma r6FreqG_chunks : r6FreqG = r6FreqC0 ++ r6FreqC1 ++ r6FreqC2 := by
  simp [r6FreqG, r6FreqC0 r6FreqC1 r6FreqC2, List.append_assoc]

private def inner2Rg0 : List (Fin 11) := [⟨0, by decide⟩]
private def inner2Rg1 : List (Fin 11) := [⟨1, by decide⟩]
private def inner2Rg2 : List (Fin 11) := [⟨2, by decide⟩]
private def inner2Rg3 : List (Fin 11) := [⟨3, by decide⟩, ⟨4, by decide⟩]
private def inner2Rg4 : List (Fin 11) := [⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]
private def inner2Rg5 : List (Fin 11) := [⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩]
private lemma inner2Rg_eq : inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3 ++ inner2Rg4 ++ inner2Rg5 = List.finRange 11 := by decide +kernel

private lemma r6_rows_chunk_hi (blk : Inner2RadBlk) (rData : List (List IBox × ℤ × ℤ))
    (fg : List (ℕ × List (List CBox2))) (h0 h1 h2 h3 h4 h5 : ℤ)
    (b0 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 164579820 258046918656 inner2Rg0 fg).hi ≤ h0)
    (b1 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 164579820 258046918656 inner2Rg1 fg).hi ≤ h1)
    (b2 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 164579820 258046918656 inner2Rg2 fg).hi ≤ h2)
    (b3 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 164579820 258046918656 inner2Rg3 fg).hi ≤ h3)
    (b4 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 164579820 258046918656 inner2Rg4 fg).hi ≤ h4)
    (b5 : (evalInner2RadBlockQuad2Rows blk rData 11008 8 164579820 258046918656 inner2Rg5 fg).hi ≤ h5)
    : (evalInner2RadBlockQuad2FastWithRData blk rData 11008 8 164579820 258046918656 fg).hi ≤ h0 + h1 + h2 + h3 + h4 + h5 := by
  rw [← evalInner2RadBlockQuad2Rows_all, ← inner2Rg_eq]
  have a5 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 164579820 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3 ++ inner2Rg4) inner2Rg5 fg
  have a4 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 164579820 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3) inner2Rg4 fg
  have a3 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 164579820 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2) inner2Rg3 fg
  have a2 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 164579820 258046918656 (inner2Rg0 ++ inner2Rg1) inner2Rg2 fg
  have a1 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 8 164579820 258046918656 inner2Rg0 inner2Rg1 fg
  omega

private lemma r6_fast_append (blk : Inner2RadBlk) (rData : List (List IBox × ℤ × ℤ))
    (xs ys : List (ℕ × List (List CBox2))) :
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 8 164579820 258046918656 (xs ++ ys)).hi =
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 8 164579820 258046918656 xs).hi +
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 8 164579820 258046918656 ys).hi := by
  rw [← evalInner2RadBlockQuad2Rows_all, ← evalInner2RadBlockQuad2Rows_all, ← evalInner2RadBlockQuad2Rows_all,
      evalInner2RadBlockQuad2Rows_freq_append]
  rfl

private lemma r6_b0_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 164579820 258046918656 inner2Rg0 r6FreqC0).hi ≤ (-1025291856043292257416173754712734785366827000) := by decide +kernel
private lemma r6_b0_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 164579820 258046918656 inner2Rg1 r6FreqC0).hi ≤ (-534503342363371257398871428365816305405697614220) := by decide +kernel
private lemma r6_b0_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 164579820 258046918656 inner2Rg2 r6FreqC0).hi ≤ (-7314650824171937667433010652894753612516134007788) := by decide +kernel
private lemma r6_b0_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 164579820 258046918656 inner2Rg3 r6FreqC0).hi ≤ (4302673407243388998223751171089219629307877488866) := by decide +kernel
private lemma r6_b0_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 164579820 258046918656 inner2Rg4 r6FreqC0).hi ≤ (-5918268215732953721601396101439350978585497677545) := by decide +kernel
private lemma r6_b0_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 164579820 258046918656 inner2Rg5 r6FreqC0).hi ≤ (10070323183466436447738609045315784433826072144764) := by decide +kernel
private lemma r6_b0_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 164579820 258046918656 inner2Rg0 r6FreqC1).hi ≤ (764107534675844375104787689185764402) := by decide +kernel
private lemma r6_b0_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 164579820 258046918656 inner2Rg1 r6FreqC1).hi ≤ (927348460580211252782878281357327075462) := by decide +kernel
private lemma r6_b0_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 164579820 258046918656 inner2Rg2 r6FreqC1).hi ≤ (10574072269067659497943832902097111462158) := by decide +kernel
private lemma r6_b0_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 164579820 258046918656 inner2Rg3 r6FreqC1).hi ≤ (51166880669682958018315696688445705847540) := by decide +kernel
private lemma r6_b0_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 164579820 258046918656 inner2Rg4 r6FreqC1).hi ≤ (96412255904550826392677282291662442910108) := by decide +kernel
private lemma r6_b0_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 164579820 258046918656 inner2Rg5 r6FreqC1).hi ≤ (26652560918069146445237571394770304108320) := by decide +kernel
private lemma r6_b0_g0_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 164579820 258046918656 inner2Rg0 r6FreqC2).hi ≤ (181014874099242226790371028099040820) := by decide +kernel
private lemma r6_b0_g1_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 164579820 258046918656 inner2Rg1 r6FreqC2).hi ≤ (220009211864186779725642842639141453122) := by decide +kernel
private lemma r6_b0_g2_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 164579820 258046918656 inner2Rg2 r6FreqC2).hi ≤ (2507798331608857262479207148733547318798) := by decide +kernel
private lemma r6_b0_g3_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 164579820 258046918656 inner2Rg3 r6FreqC2).hi ≤ (12134379929299894156071014802005370562368) := by decide +kernel
private lemma r6_b0_g4_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 164579820 258046918656 inner2Rg4 r6FreqC2).hi ≤ (22868018097599109321187014373258335624398) := by decide +kernel
private lemma r6_b0_g5_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 8 164579820 258046918656 inner2Rg5 r6FreqC2).hi ≤ (6321878217297372172411037254441574553396) := by decide +kernel
private lemma r6_blk_0 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 0 inner2RadBlkDef) 11008 8 164579820 258046918656 r6FreqG).hi ≤ 604568360687257015366606642490139851963798388736 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_0 _ _ _ _ _ inner2RData_eq_0, r6FreqG_chunks]
  simp only [r6_fast_append]
  have hc0 := r6_rows_chunk_hi (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 r6FreqC0 (-1025291856043292257416173754712734785366827000) (-534503342363371257398871428365816305405697614220) (-7314650824171937667433010652894753612516134007788) (4302673407243388998223751171089219629307877488866) (-5918268215732953721601396101439350978585497677545) (10070323183466436447738609045315784433826072144764) r6_b0_g0_c0 r6_b0_g1_c0 r6_b0_g2_c0 r6_b0_g3_c0 r6_b0_g4_c0 r6_b0_g5_c0
  have hc1 := r6_rows_chunk_hi (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 r6FreqC1 (764107534675844375104787689185764402) (927348460580211252782878281357327075462) (10574072269067659497943832902097111462158) (51166880669682958018315696688445705847540) (96412255904550826392677282291662442910108) (26652560918069146445237571394770304108320) r6_b0_g0_c1 r6_b0_g1_c1 r6_b0_g2_c1 r6_b0_g3_c1 r6_b0_g4_c1 r6_b0_g5_c1
  have hc2 := r6_rows_chunk_hi (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 r6FreqC2 (181014874099242226790371028099040820) (220009211864186779725642842639141453122) (2507798331608857262479207148733547318798) (12134379929299894156071014802005370562368) (22868018097599109321187014373258335624398) (6321878217297372172411037254441574553396) r6_b0_g0_c2 r6_b0_g1_c2 r6_b0_g2_c2 r6_b0_g3_c2 r6_b0_g4_c2 r6_b0_g5_c2
  omega

private lemma r6_b1_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 164579820 258046918656 inner2Rg0 r6FreqC0).hi ≤ (-58658568968925697361737836353291599609750122) := by decide +kernel
private lemma r6_b1_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 164579820 258046918656 inner2Rg1 r6FreqC0).hi ≤ (-256422775644414343105789476311420325909703597872) := by decide +kernel
private lemma r6_b1_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 164579820 258046918656 inner2Rg2 r6FreqC0).hi ≤ (-3379331495684333282118996790870271428668073413429) := by decide +kernel
private lemma r6_b1_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 164579820 258046918656 inner2Rg3 r6FreqC0).hi ≤ (2050533464950310929753161078720301109411907504591) := by decide +kernel
private lemma r6_b1_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 164579820 258046918656 inner2Rg4 r6FreqC0).hi ≤ (-2935163721482711080526368109683483574630741015262) := by decide +kernel
private lemma r6_b1_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 164579820 258046918656 inner2Rg5 r6FreqC0).hi ≤ (4802475777225773386008791188900435817282686200425) := by decide +kernel
private lemma r6_b1_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 164579820 258046918656 inner2Rg0 r6FreqC1).hi ≤ (43086398341421165982359541610928110) := by decide +kernel
private lemma r6_b1_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 164579820 258046918656 inner2Rg1 r6FreqC1).hi ≤ (433460380678968390672492510333379789910) := by decide +kernel
private lemma r6_b1_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 164579820 258046918656 inner2Rg2 r6FreqC1).hi ≤ (4780102513738154690238812035581060725488) := by decide +kernel
private lemma r6_b1_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 164579820 258046918656 inner2Rg3 r6FreqC1).hi ≤ (22997067250054229952778682984961828242388) := by decide +kernel
private lemma r6_b1_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 164579820 258046918656 inner2Rg4 r6FreqC1).hi ≤ (44025974474169583335098755363378566088630) := by decide +kernel
private lemma r6_b1_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 164579820 258046918656 inner2Rg5 r6FreqC1).hi ≤ (12142505825677773935429446895785328313388) := by decide +kernel
private lemma r6_b1_g0_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 164579820 258046918656 inner2Rg0 r6FreqC2).hi ≤ (10847432930429671263904922461403378) := by decide +kernel
private lemma r6_b1_g1_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 164579820 258046918656 inner2Rg1 r6FreqC2).hi ≤ (106498340083825908755867430205617425932) := by decide +kernel
private lemma r6_b1_g2_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 164579820 258046918656 inner2Rg2 r6FreqC2).hi ≤ (1174526257597224756690495153599105718772) := by decide +kernel
private lemma r6_b1_g3_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 164579820 258046918656 inner2Rg3 r6FreqC2).hi ≤ (5650719435852389752038355656574132415740) := by decide +kernel
private lemma r6_b1_g4_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 164579820 258046918656 inner2Rg4 r6FreqC2).hi ≤ (10817442748899743812481554439732994265218) := by decide +kernel
private lemma r6_b1_g5_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 8 164579820 258046918656 inner2Rg5 r6FreqC2).hi ≤ (2983502065763391955841488663251756696596) := by decide +kernel
private lemma r6_blk_1 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 1 inner2RadBlkDef) 11008 8 164579820 258046918656 r6FreqG).hi ≤ 282041051311261741446644599897112755416151883776 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_1 _ _ _ _ _ inner2RData_eq_1, r6FreqG_chunks]
  simp only [r6_fast_append]
  have hc0 := r6_rows_chunk_hi (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 r6FreqC0 (-58658568968925697361737836353291599609750122) (-256422775644414343105789476311420325909703597872) (-3379331495684333282118996790870271428668073413429) (2050533464950310929753161078720301109411907504591) (-2935163721482711080526368109683483574630741015262) (4802475777225773386008791188900435817282686200425) r6_b1_g0_c0 r6_b1_g1_c0 r6_b1_g2_c0 r6_b1_g3_c0 r6_b1_g4_c0 r6_b1_g5_c0
  have hc1 := r6_rows_chunk_hi (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 r6FreqC1 (43086398341421165982359541610928110) (433460380678968390672492510333379789910) (4780102513738154690238812035581060725488) (22997067250054229952778682984961828242388) (44025974474169583335098755363378566088630) (12142505825677773935429446895785328313388) r6_b1_g0_c1 r6_b1_g1_c1 r6_b1_g2_c1 r6_b1_g3_c1 r6_b1_g4_c1 r6_b1_g5_c1
  have hc2 := r6_rows_chunk_hi (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 r6FreqC2 (10847432930429671263904922461403378) (106498340083825908755867430205617425932) (1174526257597224756690495153599105718772) (5650719435852389752038355656574132415740) (10817442748899743812481554439732994265218) (2983502065763391955841488663251756696596) r6_b1_g0_c2 r6_b1_g1_c2 r6_b1_g2_c2 r6_b1_g3_c2 r6_b1_g4_c2 r6_b1_g5_c2
  omega

private lemma r6_b2_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 164579820 258046918656 inner2Rg0 r6FreqC0).hi ≤ (3670264060825631424879642985266494261547315645) := by decide +kernel
private lemma r6_b2_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 164579820 258046918656 inner2Rg1 r6FreqC0).hi ≤ (-1467927752990638237343477834737357141850003797216) := by decide +kernel
private lemma r6_b2_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 164579820 258046918656 inner2Rg2 r6FreqC0).hi ≤ (-18136068444808626685199511188343910537040237583701) := by decide +kernel
private lemma r6_b2_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 164579820 258046918656 inner2Rg3 r6FreqC0).hi ≤ (11595898907189811919664072792314328799370223878491) := by decide +kernel
private lemma r6_b2_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 164579820 258046918656 inner2Rg4 r6FreqC0).hi ≤ (-17681644003348913853094575120913494770099393124018) := by decide +kernel
private lemma r6_b2_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 164579820 258046918656 inner2Rg5 r6FreqC0).hi ≤ (27226224048113834972880425053204550723778299330632) := by decide +kernel
private lemma r6_b2_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 164579820 258046918656 inner2Rg0 r6FreqC1).hi ≤ (2061653761272365034872043560513573294) := by decide +kernel
private lemma r6_b2_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 164579820 258046918656 inner2Rg1 r6FreqC1).hi ≤ (1829339381955735421051436621439580881464) := by decide +kernel
private lemma r6_b2_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 164579820 258046918656 inner2Rg2 r6FreqC1).hi ≤ (19070559001135972802585377674299917252094) := by decide +kernel
private lemma r6_b2_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 164579820 258046918656 inner2Rg3 r6FreqC1).hi ≤ (90805639183426876617332824340452041029572) := by decide +kernel
private lemma r6_b2_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 164579820 258046918656 inner2Rg4 r6FreqC1).hi ≤ (178810510209722518089482758002993948258446) := by decide +kernel
private lemma r6_b2_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 164579820 258046918656 inner2Rg5 r6FreqC1).hi ≤ (49119559936612178799880186888865052312800) := by decide +kernel
private lemma r6_b2_g0_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 164579820 258046918656 inner2Rg0 r6FreqC2).hi ≤ (542866232348946761203218316100600562) := by decide +kernel
private lemma r6_b2_g1_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 164579820 258046918656 inner2Rg1 r6FreqC2).hi ≤ (377532080596162411216733352613839399156) := by decide +kernel
private lemma r6_b2_g2_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 164579820 258046918656 inner2Rg2 r6FreqC2).hi ≤ (3939953984606442027025155104340640093386) := by decide +kernel
private lemma r6_b2_g3_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 164579820 258046918656 inner2Rg3 r6FreqC2).hi ≤ (18843001253924901884217559509422701069136) := by decide +kernel
private lemma r6_b2_g4_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 164579820 258046918656 inner2Rg4 r6FreqC2).hi ≤ (36908364429009699792117420819011359919690) := by decide +kernel
private lemma r6_b2_g5_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 8 164579820 258046918656 inner2Rg5 r6FreqC2).hi ≤ (10192411592127726710030157048917985282912) := by decide +kernel
private lemma r6_blk_2 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 2 inner2RadBlkDef) 11008 8 164579820 258046918656 r6FreqG).hi ≤ 1540193927642079288195480832552436878141737140224 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_2 _ _ _ _ _ inner2RData_eq_2, r6FreqG_chunks]
  simp only [r6_fast_append]
  have hc0 := r6_rows_chunk_hi (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 r6FreqC0 (3670264060825631424879642985266494261547315645) (-1467927752990638237343477834737357141850003797216) (-18136068444808626685199511188343910537040237583701) (11595898907189811919664072792314328799370223878491) (-17681644003348913853094575120913494770099393124018) (27226224048113834972880425053204550723778299330632) r6_b2_g0_c0 r6_b2_g1_c0 r6_b2_g2_c0 r6_b2_g3_c0 r6_b2_g4_c0 r6_b2_g5_c0
  have hc1 := r6_rows_chunk_hi (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 r6FreqC1 (2061653761272365034872043560513573294) (1829339381955735421051436621439580881464) (19070559001135972802585377674299917252094) (90805639183426876617332824340452041029572) (178810510209722518089482758002993948258446) (49119559936612178799880186888865052312800) r6_b2_g0_c1 r6_b2_g1_c1 r6_b2_g2_c1 r6_b2_g3_c1 r6_b2_g4_c1 r6_b2_g5_c1
  have hc2 := r6_rows_chunk_hi (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 r6FreqC2 (542866232348946761203218316100600562) (377532080596162411216733352613839399156) (3939953984606442027025155104340640093386) (18843001253924901884217559509422701069136) (36908364429009699792117420819011359919690) (10192411592127726710030157048917985282912) r6_b2_g0_c2 r6_b2_g1_c2 r6_b2_g2_c2 r6_b2_g3_c2 r6_b2_g4_c2 r6_b2_g5_c2
  omega

private lemma r6_b3_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 164579820 258046918656 inner2Rg0 r6FreqC0).hi ≤ (2367832463235348216938009824363337772235962033) := by decide +kernel
private lemma r6_b3_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 164579820 258046918656 inner2Rg1 r6FreqC0).hi ≤ (-481506146295422557254010381319749855824364223645) := by decide +kernel
private lemma r6_b3_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 164579820 258046918656 inner2Rg2 r6FreqC0).hi ≤ (-5595163164906608077130111159430802192313912320894) := by decide +kernel
private lemma r6_b3_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 164579820 258046918656 inner2Rg3 r6FreqC0).hi ≤ (3757545460811649164180215100633148042698584908218) := by decide +kernel
private lemma r6_b3_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 164579820 258046918656 inner2Rg4 r6FreqC0).hi ≤ (-6052492614276798154684199361457791910443751998840) := by decide +kernel
private lemma r6_b3_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 164579820 258046918656 inner2Rg5 r6FreqC0).hi ≤ (8852715498766127036260268239998248726283157144878) := by decide +kernel
private lemma r6_b3_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 164579820 258046918656 inner2Rg0 r6FreqC1).hi ≤ (1365042280512076703185676369396284242) := by decide +kernel
private lemma r6_b3_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 164579820 258046918656 inner2Rg1 r6FreqC1).hi ≤ (646276180057443876688004466159323927018) := by decide +kernel
private lemma r6_b3_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 164579820 258046918656 inner2Rg2 r6FreqC1).hi ≤ (6384038505651196374594655317134696884712) := by decide +kernel
private lemma r6_b3_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 164579820 258046918656 inner2Rg3 r6FreqC1).hi ≤ (30037811325465950954389326789092427220366) := by decide +kernel
private lemma r6_b3_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 164579820 258046918656 inner2Rg4 r6FreqC1).hi ≤ (60960121999408940883722331577976204708922) := by decide +kernel
private lemma r6_b3_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 164579820 258046918656 inner2Rg5 r6FreqC1).hi ≤ (16654278116267781078268639845227733483276) := by decide +kernel
private lemma r6_b3_g0_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 164579820 258046918656 inner2Rg0 r6FreqC2).hi ≤ (333955658688426738441374924604078186) := by decide +kernel
private lemma r6_b3_g1_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 164579820 258046918656 inner2Rg1 r6FreqC2).hi ≤ (158069110626481262075630798720229000388) := by decide +kernel
private lemma r6_b3_g2_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 164579820 258046918656 inner2Rg2 r6FreqC2).hi ≤ (1561580238142685846897971149156916227380) := by decide +kernel
private lemma r6_b3_g3_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 164579820 258046918656 inner2Rg3 r6FreqC2).hi ≤ (7347613191216763754869845755442943936616) := by decide +kernel
private lemma r6_b3_g4_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 164579820 258046918656 inner2Rg4 r6FreqC2).hi ≤ (14910836145703172248804450305763338014554) := by decide +kernel
private lemma r6_b3_g5_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 8 164579820 258046918656 inner2Rg5 r6FreqC2).hi ≤ (4073733995565141902413606957353537430688) := by decide +kernel
private lemma r6_blk_3 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 3 inner2RadBlkDef) 11008 8 164579820 258046918656 r6FreqG).hi ≤ 483478405832704812072452127758788282974818271232 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_3 _ _ _ _ _ inner2RData_eq_3, r6FreqG_chunks]
  simp only [r6_fast_append]
  have hc0 := r6_rows_chunk_hi (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 r6FreqC0 (2367832463235348216938009824363337772235962033) (-481506146295422557254010381319749855824364223645) (-5595163164906608077130111159430802192313912320894) (3757545460811649164180215100633148042698584908218) (-6052492614276798154684199361457791910443751998840) (8852715498766127036260268239998248726283157144878) r6_b3_g0_c0 r6_b3_g1_c0 r6_b3_g2_c0 r6_b3_g3_c0 r6_b3_g4_c0 r6_b3_g5_c0
  have hc1 := r6_rows_chunk_hi (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 r6FreqC1 (1365042280512076703185676369396284242) (646276180057443876688004466159323927018) (6384038505651196374594655317134696884712) (30037811325465950954389326789092427220366) (60960121999408940883722331577976204708922) (16654278116267781078268639845227733483276) r6_b3_g0_c1 r6_b3_g1_c1 r6_b3_g2_c1 r6_b3_g3_c1 r6_b3_g4_c1 r6_b3_g5_c1
  have hc2 := r6_rows_chunk_hi (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 r6FreqC2 (333955658688426738441374924604078186) (158069110626481262075630798720229000388) (1561580238142685846897971149156916227380) (7347613191216763754869845755442943936616) (14910836145703172248804450305763338014554) (4073733995565141902413606957353537430688) r6_b3_g0_c2 r6_b3_g1_c2 r6_b3_g2_c2 r6_b3_g3_c2 r6_b3_g4_c2 r6_b3_g5_c2
  omega

private lemma r6_b4_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 164579820 258046918656 inner2Rg0 r6FreqC0).hi ≤ (4635081387750836710031340140191384390703096856) := by decide +kernel
private lemma r6_b4_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 164579820 258046918656 inner2Rg1 r6FreqC0).hi ≤ (-758694601690359834704859954297990869605210677933) := by decide +kernel
private lemma r6_b4_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 164579820 258046918656 inner2Rg2 r6FreqC0).hi ≤ (-8539114541453278809926059891966587706029372285250) := by decide +kernel
private lemma r6_b4_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 164579820 258046918656 inner2Rg3 r6FreqC0).hi ≤ (5880383921088001331580740360790298528402966404911) := by decide +kernel
private lemma r6_b4_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 164579820 258046918656 inner2Rg4 r6FreqC0).hi ≤ (-9729996424359623131637839921620801839177885549796) := by decide +kernel
private lemma r6_b4_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 164579820 258046918656 inner2Rg5 r6FreqC0).hi ≤ (13887583862714716554724352543327684942664195272112) := by decide +kernel
private lemma r6_b4_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 164579820 258046918656 inner2Rg0 r6FreqC1).hi ≤ (2485657652833694330247503921689340188) := by decide +kernel
private lemma r6_b4_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 164579820 258046918656 inner2Rg1 r6FreqC1).hi ≤ (944708650601703001056874880997217794036) := by decide +kernel
private lemma r6_b4_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 164579820 258046918656 inner2Rg2 r6FreqC1).hi ≤ (9077354797854170793660007773786327025380) := by decide +kernel
private lemma r6_b4_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 164579820 258046918656 inner2Rg3 r6FreqC1).hi ≤ (42435364255130567992906516531015090238400) := by decide +kernel
private lemma r6_b4_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 164579820 258046918656 inner2Rg4 r6FreqC1).hi ≤ (87530900813469722976677316150085114862124) := by decide +kernel
private lemma r6_b4_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 164579820 258046918656 inner2Rg5 r6FreqC1).hi ≤ (23845607141604622293359999127891117576282) := by decide +kernel
private lemma r6_b4_g0_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 164579820 258046918656 inner2Rg0 r6FreqC2).hi ≤ (615444996129010220916917857831135558) := by decide +kernel
private lemma r6_b4_g1_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 164579820 258046918656 inner2Rg1 r6FreqC2).hi ≤ (233390086043389227992279353360617257988) := by decide +kernel
private lemma r6_b4_g2_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 164579820 258046918656 inner2Rg2 r6FreqC2).hi ≤ (2241853032206721320912943863193864810624) := by decide +kernel
private lemma r6_b4_g3_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 164579820 258046918656 inner2Rg3 r6FreqC2).hi ≤ (10479563052496658032297140081059176945664) := by decide +kernel
private lemma r6_b4_g4_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 164579820 258046918656 inner2Rg4 r6FreqC2).hi ≤ (21620126544911302814073015350502849309698) := by decide +kernel
private lemma r6_b4_g5_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 8 164579820 258046918656 inner2Rg5 r6FreqC2).hi ≤ (5889670751923310939324157225639010244160) := by decide +kernel
private lemma r6_blk_4 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 4 inner2RadBlkDef) 11008 8 164579820 258046918656 r6FreqG).hi ≤ 744814092606690743150589882544811477394916376576 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_4 _ _ _ _ _ inner2RData_eq_4, r6FreqG_chunks]
  simp only [r6_fast_append]
  have hc0 := r6_rows_chunk_hi (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 r6FreqC0 (4635081387750836710031340140191384390703096856) (-758694601690359834704859954297990869605210677933) (-8539114541453278809926059891966587706029372285250) (5880383921088001331580740360790298528402966404911) (-9729996424359623131637839921620801839177885549796) (13887583862714716554724352543327684942664195272112) r6_b4_g0_c0 r6_b4_g1_c0 r6_b4_g2_c0 r6_b4_g3_c0 r6_b4_g4_c0 r6_b4_g5_c0
  have hc1 := r6_rows_chunk_hi (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 r6FreqC1 (2485657652833694330247503921689340188) (944708650601703001056874880997217794036) (9077354797854170793660007773786327025380) (42435364255130567992906516531015090238400) (87530900813469722976677316150085114862124) (23845607141604622293359999127891117576282) r6_b4_g0_c1 r6_b4_g1_c1 r6_b4_g2_c1 r6_b4_g3_c1 r6_b4_g4_c1 r6_b4_g5_c1
  have hc2 := r6_rows_chunk_hi (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 r6FreqC2 (615444996129010220916917857831135558) (233390086043389227992279353360617257988) (2241853032206721320912943863193864810624) (10479563052496658032297140081059176945664) (21620126544911302814073015350502849309698) (5889670751923310939324157225639010244160) r6_b4_g0_c2 r6_b4_g1_c2 r6_b4_g2_c2 r6_b4_g3_c2 r6_b4_g4_c2 r6_b4_g5_c2
  omega

private lemma r6_b5_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 164579820 258046918656 inner2Rg0 r6FreqC0).hi ≤ (21466474626640926053672414063193482596701652826) := by decide +kernel
private lemma r6_b5_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 164579820 258046918656 inner2Rg1 r6FreqC0).hi ≤ (-2515109077629812079899527665477250732848140867258) := by decide +kernel
private lemma r6_b5_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 164579820 258046918656 inner2Rg2 r6FreqC0).hi ≤ (-26422401625713966943129404987738236500112706311597) := by decide +kernel
private lemma r6_b5_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 164579820 258046918656 inner2Rg3 r6FreqC0).hi ≤ (19187129712242241317775528756708513244955836490044) := by decide +kernel
private lemma r6_b5_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 164579820 258046918656 inner2Rg4 r6FreqC0).hi ≤ (-33533068105194081070220471091421922005851522272816) := by decide +kernel
private lemma r6_b5_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 164579820 258046918656 inner2Rg5 r6FreqC0).hi ≤ (45615645365413593111735455170274234996666779885320) := by decide +kernel
private lemma r6_b5_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 164579820 258046918656 inner2Rg0 r6FreqC1).hi ≤ (8856433516765454257237248429886501464) := by decide +kernel
private lemma r6_b5_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 164579820 258046918656 inner2Rg1 r6FreqC1).hi ≤ (2375622671295012759883985150975700756578) := by decide +kernel
private lemma r6_b5_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 164579820 258046918656 inner2Rg2 r6FreqC1).hi ≤ (21506356975438080232934152331846411553662) := by decide +kernel
private lemma r6_b5_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 164579820 258046918656 inner2Rg3 r6FreqC1).hi ≤ (99053434118169302634505529533324897954260) := by decide +kernel
private lemma r6_b5_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 164579820 258046918656 inner2Rg4 r6FreqC1).hi ≤ (212006130177410928814249732267541834598562) := by decide +kernel
private lemma r6_b5_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 164579820 258046918656 inner2Rg5 r6FreqC1).hi ≤ (57391467395141913989336439827617245451262) := by decide +kernel
private lemma r6_b5_g0_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 164579820 258046918656 inner2Rg0 r6FreqC2).hi ≤ (1899798732204656491733951679310865382) := by decide +kernel
private lemma r6_b5_g1_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 164579820 258046918656 inner2Rg1 r6FreqC2).hi ≤ (499579976334356930399358313713619178318) := by decide +kernel
private lemma r6_b5_g2_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 164579820 258046918656 inner2Rg2 r6FreqC2).hi ≤ (4536918635251047668308699457143161827896) := by decide +kernel
private lemma r6_b5_g3_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 164579820 258046918656 inner2Rg3 r6FreqC2).hi ≤ (20978287984172604886074607621791007959184) := by decide +kernel
private lemma r6_b5_g4_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 164579820 258046918656 inner2Rg4 r6FreqC2).hi ≤ (44651486845279788114459208769987570150224) := by decide +kernel
private lemma r6_b5_g5_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 8 164579820 258046918656 inner2Rg5 r6FreqC2).hi ≤ (12129783468160132471130827867270850642996) := by decide +kernel
private lemma r6_blk_5 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 5 inner2RadBlkDef) 11008 8 164579820 258046918656 r6FreqG).hi ≤ 2353709663595591683978439759283663654029080133632 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_5 _ _ _ _ _ inner2RData_eq_5, r6FreqG_chunks]
  simp only [r6_fast_append]
  have hc0 := r6_rows_chunk_hi (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 r6FreqC0 (21466474626640926053672414063193482596701652826) (-2515109077629812079899527665477250732848140867258) (-26422401625713966943129404987738236500112706311597) (19187129712242241317775528756708513244955836490044) (-33533068105194081070220471091421922005851522272816) (45615645365413593111735455170274234996666779885320) r6_b5_g0_c0 r6_b5_g1_c0 r6_b5_g2_c0 r6_b5_g3_c0 r6_b5_g4_c0 r6_b5_g5_c0
  have hc1 := r6_rows_chunk_hi (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 r6FreqC1 (8856433516765454257237248429886501464) (2375622671295012759883985150975700756578) (21506356975438080232934152331846411553662) (99053434118169302634505529533324897954260) (212006130177410928814249732267541834598562) (57391467395141913989336439827617245451262) r6_b5_g0_c1 r6_b5_g1_c1 r6_b5_g2_c1 r6_b5_g3_c1 r6_b5_g4_c1 r6_b5_g5_c1
  have hc2 := r6_rows_chunk_hi (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 r6FreqC2 (1899798732204656491733951679310865382) (499579976334356930399358313713619178318) (4536918635251047668308699457143161827896) (20978287984172604886074607621791007959184) (44651486845279788114459208769987570150224) (12129783468160132471130827867270850642996) r6_b5_g0_c2 r6_b5_g1_c2 r6_b5_g2_c2 r6_b5_g3_c2 r6_b5_g4_c2 r6_b5_g5_c2
  omega

private lemma r6_b6_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 164579820 258046918656 inner2Rg0 r6FreqC0).hi ≤ (54550479392409731298017122550279335224090475024) := by decide +kernel
private lemma r6_b6_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 164579820 258046918656 inner2Rg1 r6FreqC0).hi ≤ (-4537203123326986281948486823715318983630377305324) := by decide +kernel
private lemma r6_b6_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 164579820 258046918656 inner2Rg2 r6FreqC0).hi ≤ (-42703146838304947567469953134418303281620949138978) := by decide +kernel
private lemma r6_b6_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 164579820 258046918656 inner2Rg3 r6FreqC0).hi ≤ (33646488569453336630326322509438308582702742523336) := by decide +kernel
private lemma r6_b6_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 164579820 258046918656 inner2Rg4 r6FreqC0).hi ≤ (-63663040728200952078826386265262507421893624866081) := by decide +kernel
private lemma r6_b6_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 164579820 258046918656 inner2Rg5 r6FreqC0).hi ≤ (81145706866495151064542960706869190771344908574945) := by decide +kernel
private lemma r6_b6_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 164579820 258046918656 inner2Rg0 r6FreqC1).hi ≤ (17384586457139954548277093099360834400) := by decide +kernel
private lemma r6_b6_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 164579820 258046918656 inner2Rg1 r6FreqC1).hi ≤ (3217571178540640968374657673083607939930) := by decide +kernel
private lemma r6_b6_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 164579820 258046918656 inner2Rg2 r6FreqC1).hi ≤ (26511899232440233043988176726246823286956) := by decide +kernel
private lemma r6_b6_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 164579820 258046918656 inner2Rg3 r6FreqC1).hi ≤ (119056823836087035359831420346582440532936) := by decide +kernel
private lemma r6_b6_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 164579820 258046918656 inner2Rg4 r6FreqC1).hi ≤ (271325372068788382780316392003900292852182) := by decide +kernel
private lemma r6_b6_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 164579820 258046918656 inner2Rg5 r6FreqC1).hi ≤ (72746431548120951864394135380196289024336) := by decide +kernel
private lemma r6_b6_g0_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 164579820 258046918656 inner2Rg0 r6FreqC2).hi ≤ (4067634827378136703416293161549897078) := by decide +kernel
private lemma r6_b6_g1_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 164579820 258046918656 inner2Rg1 r6FreqC2).hi ≤ (647594384425713769070988915776799810372) := by decide +kernel
private lemma r6_b6_g2_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 164579820 258046918656 inner2Rg2 r6FreqC2).hi ≤ (5417447402498947907403670789290276121066) := by decide +kernel
private lemma r6_b6_g3_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 164579820 258046918656 inner2Rg3 r6FreqC2).hi ≤ (25280802009557905623613387696132964750480) := by decide +kernel
private lemma r6_b6_g4_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 164579820 258046918656 inner2Rg4 r6FreqC2).hi ≤ (54807234485439667228963518274608265117314) := by decide +kernel
private lemma r6_b6_g5_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 8 164579820 258046918656 inner2Rg5 r6FreqC2).hi ≤ (15185370592626341788259857055961361328256) := by decide +kernel
private lemma r6_blk_6 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 6 inner2RadBlkDef) 11008 8 164579820 258046918656 r6FreqG).hi ≤ 3943419762071701417233047148420542257594290405376 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_6 _ _ _ _ _ inner2RData_eq_6, r6FreqG_chunks]
  simp only [r6_fast_append]
  have hc0 := r6_rows_chunk_hi (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 r6FreqC0 (54550479392409731298017122550279335224090475024) (-4537203123326986281948486823715318983630377305324) (-42703146838304947567469953134418303281620949138978) (33646488569453336630326322509438308582702742523336) (-63663040728200952078826386265262507421893624866081) (81145706866495151064542960706869190771344908574945) r6_b6_g0_c0 r6_b6_g1_c0 r6_b6_g2_c0 r6_b6_g3_c0 r6_b6_g4_c0 r6_b6_g5_c0
  have hc1 := r6_rows_chunk_hi (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 r6FreqC1 (17384586457139954548277093099360834400) (3217571178540640968374657673083607939930) (26511899232440233043988176726246823286956) (119056823836087035359831420346582440532936) (271325372068788382780316392003900292852182) (72746431548120951864394135380196289024336) r6_b6_g0_c1 r6_b6_g1_c1 r6_b6_g2_c1 r6_b6_g3_c1 r6_b6_g4_c1 r6_b6_g5_c1
  have hc2 := r6_rows_chunk_hi (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 r6FreqC2 (4067634827378136703416293161549897078) (647594384425713769070988915776799810372) (5417447402498947907403670789290276121066) (25280802009557905623613387696132964750480) (54807234485439667228963518274608265117314) (15185370592626341788259857055961361328256) r6_b6_g0_c2 r6_b6_g1_c2 r6_b6_g2_c2 r6_b6_g3_c2 r6_b6_g4_c2 r6_b6_g5_c2
  omega

private lemma r6_b7_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 164579820 258046918656 inner2Rg0 r6FreqC0).hi ≤ (45654315949005703520359470588068636781815308341) := by decide +kernel
private lemma r6_b7_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 164579820 258046918656 inner2Rg1 r6FreqC0).hi ≤ (-3138821050899968123374701869731855827988921458508) := by decide +kernel
private lemma r6_b7_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 164579820 258046918656 inner2Rg2 r6FreqC0).hi ≤ (-27016228511272972631766201998610074966852833739660) := by decide +kernel
private lemma r6_b7_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 164579820 258046918656 inner2Rg3 r6FreqC0).hi ≤ (22680706315622839544279429896001126249808053511579) := by decide +kernel
private lemma r6_b7_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 164579820 258046918656 inner2Rg4 r6FreqC0).hi ≤ (-45524747300723988791155869710518034258035773644498) := by decide +kernel
private lemma r6_b7_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 164579820 258046918656 inner2Rg5 r6FreqC0).hi ≤ (55528125309348412401665088801568216881531150346181) := by decide +kernel
private lemma r6_b7_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 164579820 258046918656 inner2Rg0 r6FreqC1).hi ≤ (15207899178807880058506335723138828248) := by decide +kernel
private lemma r6_b7_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 164579820 258046918656 inner2Rg1 r6FreqC1).hi ≤ (2351359957590287559951874384341130017960) := by decide +kernel
private lemma r6_b7_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 164579820 258046918656 inner2Rg2 r6FreqC1).hi ≤ (17923046189964263229298197438106186094442) := by decide +kernel
private lemma r6_b7_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 164579820 258046918656 inner2Rg3 r6FreqC1).hi ≤ (77988979453798599388002178244002749919230) := by decide +kernel
private lemma r6_b7_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 164579820 258046918656 inner2Rg4 r6FreqC1).hi ≤ (189889883630420926146750240688055385320916) := by decide +kernel
private lemma r6_b7_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 164579820 258046918656 inner2Rg5 r6FreqC1).hi ≤ (50159136061041915073920716218344561067256) := by decide +kernel
private lemma r6_b7_g0_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 164579820 258046918656 inner2Rg0 r6FreqC2).hi ≤ (3613826736574101034962330693285168290) := by decide +kernel
private lemma r6_b7_g1_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 164579820 258046918656 inner2Rg1 r6FreqC2).hi ≤ (558481263026647833060956164452182907260) := by decide +kernel
private lemma r6_b7_g2_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 164579820 258046918656 inner2Rg2 r6FreqC2).hi ≤ (4257101642756238768040253111678050402214) := by decide +kernel
private lemma r6_b7_g3_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 164579820 258046918656 inner2Rg3 r6FreqC2).hi ≤ (18525263442294551729679502764501744312044) := by decide +kernel
private lemma r6_b7_g4_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 164579820 258046918656 inner2Rg4 r6FreqC2).hi ≤ (45101784906831088216678792696982981790428) := by decide +kernel
private lemma r6_b7_g5_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 8 164579820 258046918656 inner2Rg5 r6FreqC2).hi ≤ (11914170674482677305425346214990011141602) := by decide +kernel
private lemma r6_blk_7 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 7 inner2RadBlkDef) 11008 8 164579820 258046918656 r6FreqG).hi ≤ 2574726010075134657703385690736454709021862002688 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_7 _ _ _ _ _ inner2RData_eq_7, r6FreqG_chunks]
  simp only [r6_fast_append]
  have hc0 := r6_rows_chunk_hi (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 r6FreqC0 (45654315949005703520359470588068636781815308341) (-3138821050899968123374701869731855827988921458508) (-27016228511272972631766201998610074966852833739660) (22680706315622839544279429896001126249808053511579) (-45524747300723988791155869710518034258035773644498) (55528125309348412401665088801568216881531150346181) r6_b7_g0_c0 r6_b7_g1_c0 r6_b7_g2_c0 r6_b7_g3_c0 r6_b7_g4_c0 r6_b7_g5_c0
  have hc1 := r6_rows_chunk_hi (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 r6FreqC1 (15207899178807880058506335723138828248) (2351359957590287559951874384341130017960) (17923046189964263229298197438106186094442) (77988979453798599388002178244002749919230) (189889883630420926146750240688055385320916) (50159136061041915073920716218344561067256) r6_b7_g0_c1 r6_b7_g1_c1 r6_b7_g2_c1 r6_b7_g3_c1 r6_b7_g4_c1 r6_b7_g5_c1
  have hc2 := r6_rows_chunk_hi (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 r6FreqC2 (3613826736574101034962330693285168290) (558481263026647833060956164452182907260) (4257101642756238768040253111678050402214) (18525263442294551729679502764501744312044) (45101784906831088216678792696982981790428) (11914170674482677305425346214990011141602) r6_b7_g0_c2 r6_b7_g1_c2 r6_b7_g2_c2 r6_b7_g3_c2 r6_b7_g4_c2 r6_b7_g5_c2
  omega

private lemma r6_b8_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 164579820 258046918656 inner2Rg0 r6FreqC0).hi ≤ (44956731697023358761709303275097337215964653076) := by decide +kernel
private lemma r6_b8_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 164579820 258046918656 inner2Rg1 r6FreqC0).hi ≤ (-2816157038369536662345215262839434180572879908795) := by decide +kernel
private lemma r6_b8_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 164579820 258046918656 inner2Rg2 r6FreqC0).hi ≤ (-22944726177645337450715300028178092731608143146730) := by decide +kernel
private lemma r6_b8_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 164579820 258046918656 inner2Rg3 r6FreqC0).hi ≤ (19993014047846129161870341291277076757744339378053) := by decide +kernel
private lemma r6_b8_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 164579820 258046918656 inner2Rg4 r6FreqC0).hi ≤ (-41539005981573666599385440981490944966259912958902) := by decide +kernel
private lemma r6_b8_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 164579820 258046918656 inner2Rg5 r6FreqC0).hi ≤ (49493707426681838681325500422652065953897428298673) := by decide +kernel
private lemma r6_b8_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 164579820 258046918656 inner2Rg0 r6FreqC1).hi ≤ (14421071427992420585987919318474102540) := by decide +kernel
private lemma r6_b8_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 164579820 258046918656 inner2Rg1 r6FreqC1).hi ≤ (2016965014134886247723026107622892587622) := by decide +kernel
private lemma r6_b8_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 164579820 258046918656 inner2Rg2 r6FreqC1).hi ≤ (14661625021952994613166323162913817715990) := by decide +kernel
private lemma r6_b8_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 164579820 258046918656 inner2Rg3 r6FreqC1).hi ≤ (62561462482816043500318362702505923198026) := by decide +kernel
private lemma r6_b8_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 164579820 258046918656 inner2Rg4 r6FreqC1).hi ≤ (158809918163167349331179509784583311523472) := by decide +kernel
private lemma r6_b8_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 164579820 258046918656 inner2Rg5 r6FreqC1).hi ≤ (41621366480396264212456773313495250535540) := by decide +kernel
private lemma r6_b8_g0_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 164579820 258046918656 inner2Rg0 r6FreqC2).hi ≤ (3470905008823979940480025518372786338) := by decide +kernel
private lemma r6_b8_g1_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 164579820 258046918656 inner2Rg1 r6FreqC2).hi ≤ (485362381581158447585244252246482071762) := by decide +kernel
private lemma r6_b8_g2_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 164579820 258046918656 inner2Rg2 r6FreqC2).hi ≤ (3527871136940355063110232676913926271542) := by decide +kernel
private lemma r6_b8_g3_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 164579820 258046918656 inner2Rg3 r6FreqC2).hi ≤ (15053009059598381650329028629598011328756) := by decide +kernel
private lemma r6_b8_g4_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 164579820 258046918656 inner2Rg4 r6FreqC2).hi ≤ (38214262389958197129021021892469262554106) := by decide +kernel
private lemma r6_b8_g5_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 8 164579820 258046918656 inner2Rg5 r6FreqC2).hi ≤ (10015190531952939484859748732509881776870) := by decide +kernel
private lemma r6_blk_8 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 8 inner2RadBlkDef) 11008 8 164579820 258046918656 r6FreqG).hi ≤ 2231818380069432268886205444964312107163175616512 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_8 _ _ _ _ _ inner2RData_eq_8, r6FreqG_chunks]
  simp only [r6_fast_append]
  have hc0 := r6_rows_chunk_hi (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 r6FreqC0 (44956731697023358761709303275097337215964653076) (-2816157038369536662345215262839434180572879908795) (-22944726177645337450715300028178092731608143146730) (19993014047846129161870341291277076757744339378053) (-41539005981573666599385440981490944966259912958902) (49493707426681838681325500422652065953897428298673) r6_b8_g0_c0 r6_b8_g1_c0 r6_b8_g2_c0 r6_b8_g3_c0 r6_b8_g4_c0 r6_b8_g5_c0
  have hc1 := r6_rows_chunk_hi (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 r6FreqC1 (14421071427992420585987919318474102540) (2016965014134886247723026107622892587622) (14661625021952994613166323162913817715990) (62561462482816043500318362702505923198026) (158809918163167349331179509784583311523472) (41621366480396264212456773313495250535540) r6_b8_g0_c1 r6_b8_g1_c1 r6_b8_g2_c1 r6_b8_g3_c1 r6_b8_g4_c1 r6_b8_g5_c1
  have hc2 := r6_rows_chunk_hi (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 r6FreqC2 (3470905008823979940480025518372786338) (485362381581158447585244252246482071762) (3527871136940355063110232676913926271542) (15053009059598381650329028629598011328756) (38214262389958197129021021892469262554106) (10015190531952939484859748732509881776870) r6_b8_g0_c2 r6_b8_g1_c2 r6_b8_g2_c2 r6_b8_g3_c2 r6_b8_g4_c2 r6_b8_g5_c2
  omega

private lemma r6_b9_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 164579820 258046918656 inner2Rg0 r6FreqC0).hi ≤ (128477935609769703787443832180522978450517972310) := by decide +kernel
private lemma r6_b9_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 164579820 258046918656 inner2Rg1 r6FreqC0).hi ≤ (-7238212513671399234562174852702150652434634980043) := by decide +kernel
private lemma r6_b9_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 164579820 258046918656 inner2Rg2 r6FreqC0).hi ≤ (-54723757779712790463047287591202984205017495426457) := by decide +kernel
private lemma r6_b9_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 164579820 258046918656 inner2Rg3 r6FreqC0).hi ≤ (50041655505273279503122866481454734741677808635491) := by decide +kernel
private lemma r6_b9_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 164579820 258046918656 inner2Rg4 r6FreqC0).hi ≤ (-108812201456925200875089231725890154245166666472318) := by decide +kernel
private lemma r6_b9_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 164579820 258046918656 inner2Rg5 r6FreqC0).hi ≤ (126084545757763036295995506393781978996798344701091) := by decide +kernel
private lemma r6_b9_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 164579820 258046918656 inner2Rg0 r6FreqC1).hi ≤ (31990439057689181707801044666427455312) := by decide +kernel
private lemma r6_b9_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 164579820 258046918656 inner2Rg1 r6FreqC1).hi ≤ (3985936421570592927150602303028460965510) := by decide +kernel
private lemma r6_b9_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 164579820 258046918656 inner2Rg2 r6FreqC1).hi ≤ (27195702484811248981189078365697738070310) := by decide +kernel
private lemma r6_b9_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 164579820 258046918656 inner2Rg3 r6FreqC1).hi ≤ (112737151967816571195107563478482533196630) := by decide +kernel
private lemma r6_b9_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 164579820 258046918656 inner2Rg4 r6FreqC1).hi ≤ (303862111948357435461737112203802475974888) := by decide +kernel
private lemma r6_b9_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 164579820 258046918656 inner2Rg5 r6FreqC1).hi ≤ (78771900788972131744675371903184351220404) := by decide +kernel
private lemma r6_b9_g0_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 164579820 258046918656 inner2Rg0 r6FreqC2).hi ≤ (6872376531670845815648228845646312788) := by decide +kernel
private lemma r6_b9_g1_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 164579820 258046918656 inner2Rg1 r6FreqC2).hi ≤ (848497218470550183405191009417041147172) := by decide +kernel
private lemma r6_b9_g2_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 164579820 258046918656 inner2Rg2 r6FreqC2).hi ≤ (5787780551085816256486776295285546335286) := by decide +kernel
private lemma r6_b9_g3_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 164579820 258046918656 inner2Rg3 r6FreqC2).hi ≤ (24082806050594958596395251134700525921360) := by decide +kernel
private lemma r6_b9_g4_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 164579820 258046918656 inner2Rg4 r6FreqC2).hi ≤ (64638866272279081136023685880855934240120) := by decide +kernel
private lemma r6_b9_g5_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 8 164579820 258046918656 inner2Rg5 r6FreqC2).hi ≤ (16799263946008738732692491514582712661158) := by decide +kernel
private lemma r6_blk_9 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 9 inner2RadBlkDef) 11008 8 164579820 258046918656 r6FreqG).hi ≤ 5480571592770434480580037675959873922233138151424 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_9 _ _ _ _ _ inner2RData_eq_9, r6FreqG_chunks]
  simp only [r6_fast_append]
  have hc0 := r6_rows_chunk_hi (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 r6FreqC0 (128477935609769703787443832180522978450517972310) (-7238212513671399234562174852702150652434634980043) (-54723757779712790463047287591202984205017495426457) (50041655505273279503122866481454734741677808635491) (-108812201456925200875089231725890154245166666472318) (126084545757763036295995506393781978996798344701091) r6_b9_g0_c0 r6_b9_g1_c0 r6_b9_g2_c0 r6_b9_g3_c0 r6_b9_g4_c0 r6_b9_g5_c0
  have hc1 := r6_rows_chunk_hi (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 r6FreqC1 (31990439057689181707801044666427455312) (3985936421570592927150602303028460965510) (27195702484811248981189078365697738070310) (112737151967816571195107563478482533196630) (303862111948357435461737112203802475974888) (78771900788972131744675371903184351220404) r6_b9_g0_c1 r6_b9_g1_c1 r6_b9_g2_c1 r6_b9_g3_c1 r6_b9_g4_c1 r6_b9_g5_c1
  have hc2 := r6_rows_chunk_hi (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 r6FreqC2 (6872376531670845815648228845646312788) (848497218470550183405191009417041147172) (5787780551085816256486776295285546335286) (24082806050594958596395251134700525921360) (64638866272279081136023685880855934240120) (16799263946008738732692491514582712661158) r6_b9_g0_c2 r6_b9_g1_c2 r6_b9_g2_c2 r6_b9_g3_c2 r6_b9_g4_c2 r6_b9_g5_c2
  omega

private lemma r6_b10_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 164579820 258046918656 inner2Rg0 r6FreqC0).hi ≤ (3213074974219954202574620629270667753820881461) := by decide +kernel
private lemma r6_b10_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 164579820 258046918656 inner2Rg1 r6FreqC0).hi ≤ (-170632522921775680052519124751007619901922385943) := by decide +kernel
private lemma r6_b10_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 164579820 258046918656 inner2Rg2 r6FreqC0).hi ≤ (-1228794530883966626658042326765041805522685052261) := by decide +kernel
private lemma r6_b10_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 164579820 258046918656 inner2Rg3 r6FreqC0).hi ≤ (1158333959927947674312590997541239386470375196793) := by decide +kernel
private lemma r6_b10_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 164579820 258046918656 inner2Rg4 r6FreqC0).hi ≤ (-2592022240257890168698218934265465997954800403647) := by decide +kernel
private lemma r6_b10_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 164579820 258046918656 inner2Rg5 r6FreqC0).hi ≤ (2955424935114356213815165575047655376969310875841) := by decide +kernel
private lemma r6_b10_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 164579820 258046918656 inner2Rg0 r6FreqC1).hi ≤ (902982692925656605192421910399982502) := by decide +kernel
private lemma r6_b10_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 164579820 258046918656 inner2Rg1 r6FreqC1).hi ≤ (105480927616406964828209258836351818098) := by decide +kernel
private lemma r6_b10_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 164579820 258046918656 inner2Rg2 r6FreqC1).hi ≤ (689857496925032944219475263250417884302) := by decide +kernel
private lemma r6_b10_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 164579820 258046918656 inner2Rg3 r6FreqC1).hi ≤ (2795957383226995060869476560053797406712) := by decide +kernel
private lemma r6_b10_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 164579820 258046918656 inner2Rg4 r6FreqC1).hi ≤ (7877888238877731640549272249930786760470) := by decide +kernel
private lemma r6_b10_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 164579820 258046918656 inner2Rg5 r6FreqC1).hi ≤ (2025421557931378835959156553321886410802) := by decide +kernel
private lemma r6_b10_g0_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 164579820 258046918656 inner2Rg0 r6FreqC2).hi ≤ (224188682713989955821978916517872750) := by decide +kernel
private lemma r6_b10_g1_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 164579820 258046918656 inner2Rg1 r6FreqC2).hi ≤ (26188317185334074579429403425396175424) := by decide +kernel
private lemma r6_b10_g2_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 164579820 258046918656 inner2Rg2 r6FreqC2).hi ≤ (171274469031527574993199183672103223622) := by decide +kernel
private lemma r6_b10_g3_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 164579820 258046918656 inner2Rg3 r6FreqC2).hi ≤ (694166362695778944974034126239057997742) := by decide +kernel
private lemma r6_b10_g4_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 164579820 258046918656 inner2Rg4 r6FreqC2).hi ≤ (1955884801097810591787419148981033713450) := by decide +kernel
private lemma r6_b10_g5_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 8 164579820 258046918656 inner2Rg5 r6FreqC2).hi ≤ (502861985481038133020805919708123885468) := by decide +kernel
private lemma r6_blk_10 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 10 inner2RadBlkDef) 11008 8 164579820 258046918656 r6FreqG).hi ≤ 125524047235474436013406823587701275466984849408 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_10 _ _ _ _ _ inner2RData_eq_10, r6FreqG_chunks]
  simp only [r6_fast_append]
  have hc0 := r6_rows_chunk_hi (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 r6FreqC0 (3213074974219954202574620629270667753820881461) (-170632522921775680052519124751007619901922385943) (-1228794530883966626658042326765041805522685052261) (1158333959927947674312590997541239386470375196793) (-2592022240257890168698218934265465997954800403647) (2955424935114356213815165575047655376969310875841) r6_b10_g0_c0 r6_b10_g1_c0 r6_b10_g2_c0 r6_b10_g3_c0 r6_b10_g4_c0 r6_b10_g5_c0
  have hc1 := r6_rows_chunk_hi (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 r6FreqC1 (902982692925656605192421910399982502) (105480927616406964828209258836351818098) (689857496925032944219475263250417884302) (2795957383226995060869476560053797406712) (7877888238877731640549272249930786760470) (2025421557931378835959156553321886410802) r6_b10_g0_c1 r6_b10_g1_c1 r6_b10_g2_c1 r6_b10_g3_c1 r6_b10_g4_c1 r6_b10_g5_c1
  have hc2 := r6_rows_chunk_hi (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 r6FreqC2 (224188682713989955821978916517872750) (26188317185334074579429403425396175424) (171274469031527574993199183672103223622) (694166362695778944974034126239057997742) (1955884801097810591787419148981033713450) (502861985481038133020805919708123885468) r6_b10_g0_c2 r6_b10_g1_c2 r6_b10_g2_c2 r6_b10_g3_c2 r6_b10_g4_c2 r6_b10_g5_c2
  omega

private lemma r6_b11_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 164579820 258046918656 inner2Rg0 r6FreqC0).hi ≤ (140709875375977059340692152407540228146125043212) := by decide +kernel
private lemma r6_b11_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 164579820 258046918656 inner2Rg1 r6FreqC0).hi ≤ (-7150769858947286178048777227540434674036572469599) := by decide +kernel
private lemma r6_b11_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 164579820 258046918656 inner2Rg2 r6FreqC0).hi ≤ (-49456135929806106667799734089639105422292250304497) := by decide +kernel
private lemma r6_b11_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 164579820 258046918656 inner2Rg3 r6FreqC0).hi ≤ (47747889208809973112148400232947716229492328019850) := by decide +kernel
private lemma r6_b11_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 164579820 258046918656 inner2Rg4 r6FreqC0).hi ≤ (-109407098520712013500322752310718437966160139820410) := by decide +kernel
private lemma r6_b11_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 164579820 258046918656 inner2Rg5 r6FreqC0).hi ≤ (123263919883945489681762455227113893039845599592679) := by decide +kernel
private lemma r6_b11_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 164579820 258046918656 inner2Rg0 r6FreqC1).hi ≤ (33694744820387230313619701694736011258) := by decide +kernel
private lemma r6_b11_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 164579820 258046918656 inner2Rg1 r6FreqC1).hi ≤ (3751630791403169613018539767389335303872) := by decide +kernel
private lemma r6_b11_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 164579820 258046918656 inner2Rg2 r6FreqC1).hi ≤ (23723523963122613024997128252006215031542) := by decide +kernel
private lemma r6_b11_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 164579820 258046918656 inner2Rg3 r6FreqC1).hi ≤ (94333149012318659990523217508494610979220) := by decide +kernel
private lemma r6_b11_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 164579820 258046918656 inner2Rg4 r6FreqC1).hi ≤ (275813280421440190730785208821881718533988) := by decide +kernel
private lemma r6_b11_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 164579820 258046918656 inner2Rg5 r6FreqC1).hi ≤ (70446778604586256628672502011352889450528) := by decide +kernel
private lemma r6_b11_g0_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 164579820 258046918656 inner2Rg0 r6FreqC2).hi ≤ (7321439386838523524190316459592500458) := by decide +kernel
private lemma r6_b11_g1_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 164579820 258046918656 inner2Rg1 r6FreqC2).hi ≤ (814820979841504594229915823549804885362) := by decide +kernel
private lemma r6_b11_g2_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 164579820 258046918656 inner2Rg2 r6FreqC2).hi ≤ (5155368270773968358607162690717558633750) := by decide +kernel
private lemma r6_b11_g3_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 164579820 258046918656 inner2Rg3 r6FreqC2).hi ≤ (20512377670279746581606263113155455163208) := by decide +kernel
private lemma r6_b11_g4_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 164579820 258046918656 inner2Rg4 r6FreqC2).hi ≤ (59917772609478433593053886682580257727768) := by decide +kernel
private lemma r6_b11_g5_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 8 164579820 258046918656 inner2Rg5 r6FreqC2).hi ≤ (15308910062961890803085820055673026516560) := by decide +kernel
private lemma r6_blk_11 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 11 inner2RadBlkDef) 11008 8 164579820 258046918656 r6FreqG).hi ≤ 5138567544018221653241164026273774286503946485760 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_11 _ _ _ _ _ inner2RData_eq_11, r6FreqG_chunks]
  simp only [r6_fast_append]
  have hc0 := r6_rows_chunk_hi (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 r6FreqC0 (140709875375977059340692152407540228146125043212) (-7150769858947286178048777227540434674036572469599) (-49456135929806106667799734089639105422292250304497) (47747889208809973112148400232947716229492328019850) (-109407098520712013500322752310718437966160139820410) (123263919883945489681762455227113893039845599592679) r6_b11_g0_c0 r6_b11_g1_c0 r6_b11_g2_c0 r6_b11_g3_c0 r6_b11_g4_c0 r6_b11_g5_c0
  have hc1 := r6_rows_chunk_hi (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 r6FreqC1 (33694744820387230313619701694736011258) (3751630791403169613018539767389335303872) (23723523963122613024997128252006215031542) (94333149012318659990523217508494610979220) (275813280421440190730785208821881718533988) (70446778604586256628672502011352889450528) r6_b11_g0_c1 r6_b11_g1_c1 r6_b11_g2_c1 r6_b11_g3_c1 r6_b11_g4_c1 r6_b11_g5_c1
  have hc2 := r6_rows_chunk_hi (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 r6FreqC2 (7321439386838523524190316459592500458) (814820979841504594229915823549804885362) (5155368270773968358607162690717558633750) (20512377670279746581606263113155455163208) (59917772609478433593053886682580257727768) (15308910062961890803085820055673026516560) r6_b11_g0_c2 r6_b11_g1_c2 r6_b11_g2_c2 r6_b11_g3_c2 r6_b11_g4_c2 r6_b11_g5_c2
  omega

private lemma r6_b12_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 164579820 258046918656 inner2Rg0 r6FreqC0).hi ≤ (29051779088686127446434412519205673028493853929) := by decide +kernel
private lemma r6_b12_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 164579820 258046918656 inner2Rg1 r6FreqC0).hi ≤ (-1413184434251296854126944916782044710531160591243) := by decide +kernel
private lemma r6_b12_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 164579820 258046918656 inner2Rg2 r6FreqC0).hi ≤ (-9352249110290291557057344080784783634042558876715) := by decide +kernel
private lemma r6_b12_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 164579820 258046918656 inner2Rg3 r6FreqC0).hi ≤ (9262220515129618075535091672104416779816882243497) := by decide +kernel
private lemma r6_b12_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 164579820 258046918656 inner2Rg4 r6FreqC0).hi ≤ (-21770320590218425423673873948552258573108350780801) := by decide +kernel
private lemma r6_b12_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 164579820 258046918656 inner2Rg5 r6FreqC0).hi ≤ (24234864312043788631313183059945657393931037299534) := by decide +kernel
private lemma r6_b12_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 164579820 258046918656 inner2Rg0 r6FreqC1).hi ≤ (7331783835646492498934441284734022066) := by decide +kernel
private lemma r6_b12_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 164579820 258046918656 inner2Rg1 r6FreqC1).hi ≤ (776737780849222881173444379285168522930) := by decide +kernel
private lemma r6_b12_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 164579820 258046918656 inner2Rg2 r6FreqC1).hi ≤ (4727321764862377633077797957789853068142) := by decide +kernel
private lemma r6_b12_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 164579820 258046918656 inner2Rg3 r6FreqC1).hi ≤ (18361572021700316899586958149757898348820) := by decide +kernel
private lemma r6_b12_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 164579820 258046918656 inner2Rg4 r6FreqC1).hi ≤ (56122639055131653246177041892389244741754) := by decide +kernel
private lemma r6_b12_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 164579820 258046918656 inner2Rg5 r6FreqC1).hi ≤ (14224159274293095311154130860497442315630) := by decide +kernel
private lemma r6_b12_g0_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 164579820 258046918656 inner2Rg0 r6FreqC2).hi ≤ (1788257597028147028256879101431159354) := by decide +kernel
private lemma r6_b12_g1_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 164579820 258046918656 inner2Rg1 r6FreqC2).hi ≤ (189474424836777071285695465112199006240) := by decide +kernel
private lemma r6_b12_g2_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 164579820 258046918656 inner2Rg2 r6FreqC2).hi ≤ (1153283294408817387928964540233446490960) := by decide +kernel
private lemma r6_b12_g3_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 164579820 258046918656 inner2Rg3 r6FreqC2).hi ≤ (4479806857985901978384807000297910797906) := by decide +kernel
private lemma r6_b12_g4_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 164579820 258046918656 inner2Rg4 r6FreqC2).hi ≤ (13690965671589521594538045540404364774258) := by decide +kernel
private lemma r6_b12_g5_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 8 164579820 258046918656 inner2Rg5 r6FreqC2).hi ≤ (3470018422845589986753008897371311667020) := by decide +kernel
private lemma r6_blk_12 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 12 inner2RadBlkDef) 11008 8 164579820 258046918656 r6FreqG).hi ≤ 990392056243630103058740236069872737822472929280 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_12 _ _ _ _ _ inner2RData_eq_12, r6FreqG_chunks]
  simp only [r6_fast_append]
  have hc0 := r6_rows_chunk_hi (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 r6FreqC0 (29051779088686127446434412519205673028493853929) (-1413184434251296854126944916782044710531160591243) (-9352249110290291557057344080784783634042558876715) (9262220515129618075535091672104416779816882243497) (-21770320590218425423673873948552258573108350780801) (24234864312043788631313183059945657393931037299534) r6_b12_g0_c0 r6_b12_g1_c0 r6_b12_g2_c0 r6_b12_g3_c0 r6_b12_g4_c0 r6_b12_g5_c0
  have hc1 := r6_rows_chunk_hi (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 r6FreqC1 (7331783835646492498934441284734022066) (776737780849222881173444379285168522930) (4727321764862377633077797957789853068142) (18361572021700316899586958149757898348820) (56122639055131653246177041892389244741754) (14224159274293095311154130860497442315630) r6_b12_g0_c1 r6_b12_g1_c1 r6_b12_g2_c1 r6_b12_g3_c1 r6_b12_g4_c1 r6_b12_g5_c1
  have hc2 := r6_rows_chunk_hi (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 r6FreqC2 (1788257597028147028256879101431159354) (189474424836777071285695465112199006240) (1153283294408817387928964540233446490960) (4479806857985901978384807000297910797906) (13690965671589521594538045540404364774258) (3470018422845589986753008897371311667020) r6_b12_g0_c2 r6_b12_g1_c2 r6_b12_g2_c2 r6_b12_g3_c2 r6_b12_g4_c2 r6_b12_g5_c2
  omega

lemma r6_blks_ok : ∀ i (hi : i < 13),
    (evalInner2RadBlockQuad2 (inner2RBlks.getD i inner2RadBlkDef) 11008 8
      164579820 258046918656 r6FreqG).hi ≤ r6BlkHi[i]'(by simp [r6BlkHi]; omega) := by
  intro i hi
  interval_cases i
  · exact r6_blk_0
  · exact r6_blk_1
  · exact r6_blk_2
  · exact r6_blk_3
  · exact r6_blk_4
  · exact r6_blk_5
  · exact r6_blk_6
  · exact r6_blk_7
  · exact r6_blk_8
  · exact r6_blk_9
  · exact r6_blk_10
  · exact r6_blk_11
  · exact r6_blk_12

lemma r6_final_ok :
    let loBox := r6PrefBox.mulFast ⟨0, max 0 r6BlkHi.sum⟩
    (loBox.hi + r6HiScaled) * 40 * (10 : ℤ) ^ 22 ≤
      (23946432 : ℤ) * 23685317815 * (8 * (11008 : ℤ)) * (10 : ℤ) ^ 52 := by
  decide

end PrimeGap186
