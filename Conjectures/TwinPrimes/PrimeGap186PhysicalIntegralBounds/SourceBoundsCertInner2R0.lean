import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2VolterraBridge
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2RData
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R0PeA
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R0PeB
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R0PeC
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R0PeD
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R0PeE

set_option Elab.async false

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set

namespace PrimeGap186

def r0FreqG : List (ℕ × List (List CBox2)) :=
  r0FreqGA ++ r0FreqGB ++ r0FreqGC ++ r0FreqGD ++ r0FreqGE

def r0PrefBox : IBox2 := ⟨6727658857052842754048, 6727658857066299129856⟩
def r0BlkHi : List ℤ := [21449123862540438188284795683997944293676667635473431298694073027521085158333091938304, 10449886887931716676021926908014386661243944161455178881771083294407336224741759385600, 61730823432718871722327786676108147781241255759788791478063948423921291833171398098944, 20923867403426144668359755172904480543653622090562139651529594903978062892325014601728, 33607756365212190955763213506042765735468129667111895183492315902520711824484316741632, 116621295547258955399141943546753398500141232052145475473566055138269367007542400516096, 228369048416914535817591822710879095421261695244655190983632912986904510943858241044480, 169974801838264743678607064701472870939219624524766817628934463916877189156816577101824, 160072989434958080338672925527675672864295706598930153219626278224260211183113729998848, 441411163493514421115103231711887421120046304469292791328835912038467105006557264347136, 10896504543859616146389672307839856810979238668155582982162638379715720329148720218112, 475600416838977479211275216894844445684712751456188154336818622684397265689855616090112, 98221878250684764216661425090195901381315345865477556908786323979857297283947385847808]
def r0HiScaled : ℤ := 8383033573289303250725122794389361367864378138089668513085705321918997707299323104905

lemma r0_freq_ms : r0FreqG.map Prod.fst = List.range 144 := by decide +kernel

private lemma foldl_ibox2_add_shift {α : Type} (f : α → IBox2) (xs : List α) (a : IBox2) :
    xs.foldl (fun acc x => acc.add (f x)) a =
    a.add (xs.foldl (fun acc x => acc.add (f x)) (IBox2.ofInt 0)) := by
  induction xs generalizing a with
  | nil => cases a; simp [IBox2.add, IBox2.ofInt]
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (a := (IBox2.ofInt 0).add (f x))]
    cases a; cases f x; cases (xs.foldl (fun acc x => acc.add (f x)) (IBox2.ofInt 0))
    simp [IBox2.add, IBox2.ofInt]; omega

private lemma evalInner2RadBlockQuad2FastWithRData_append (blk : Inner2RadBlk)
    (rData : List (List IBox × ℤ × ℤ)) (K_oct Nt : ℕ)
    (sigRadNum sigRadDen : ℤ) (xs ys : List (ℕ × List (List CBox2))) :
    evalInner2RadBlockQuad2FastWithRData blk rData K_oct Nt sigRadNum sigRadDen (xs ++ ys) =
    (evalInner2RadBlockQuad2FastWithRData blk rData K_oct Nt sigRadNum sigRadDen xs).add
    (evalInner2RadBlockQuad2FastWithRData blk rData K_oct Nt sigRadNum sigRadDen ys) := by
  unfold evalInner2RadBlockQuad2FastWithRData evalInner2RadWithPre
  dsimp only
  rw [List.foldl_append, foldl_ibox2_add_shift]

private lemma r0_blk_0_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16
      425164535 258046918656 r0FreqGA).hi ≤ 21443366340841096014649668565132021090132560485169806116338834651657577484803856209493 := by decide +kernel
private lemma r0_blk_0_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16
      425164535 258046918656 r0FreqGB).hi ≤ 188168919745112873191590499822099862436715908223239040740662099050325855425640978 := by decide +kernel
private lemma r0_blk_0_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16
      425164535 258046918656 r0FreqGC).hi ≤ 180104211921653258222575561149469303105782587474489704450688092274796987692850472 := by decide +kernel
private lemma r0_blk_0_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16
      425164535 258046918656 r0FreqGD).hi ≤ 177228039486162508319471136135353501312753812130193710816762191695173169623158556 := by decide +kernel
private lemma r0_blk_0_e :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16
      425164535 258046918656 r0FreqGE).hi ≤ 84846544551864456858626075337066491028952174374116969528412636920856864532639052 := by decide +kernel
private lemma r0_blk_0 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 0 inner2RadBlkDef) 11008 16
      425164535 258046918656 r0FreqG).hi ≤ 21449123862540438188284795683997944293676667635473431298694073027521085158333091938304 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_0 _ _ _ _ _ inner2RData_eq_0]
  unfold r0FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r0_blk_0_a
  have hb := r0_blk_0_b
  have hc := r0_blk_0_c
  have hd := r0_blk_0_d
  have he := r0_blk_0_e
  omega
private lemma r0_blk_1_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16
      425164535 258046918656 r0FreqGA).hi ≤ 10447063717314893325670929492188145214861337249061155000560089676034865411037229488728 := by decide +kernel
private lemma r0_blk_1_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16
      425164535 258046918656 r0FreqGB).hi ≤ 92215010549908830276264056068720652566852611614818617189228100453179515656498808 := by decide +kernel
private lemma r0_blk_1_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16
      425164535 258046918656 r0FreqGC).hi ≤ 91806107311010794670153181868944958202764764429027488709972970225524071115391886 := by decide +kernel
private lemma r0_blk_1_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16
      425164535 258046918656 r0FreqGD).hi ≤ 90312352462599174223242622650467509856613585430528428763725426691876094582957850 := by decide +kernel
private lemma r0_blk_1_e :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16
      425164535 258046918656 r0FreqGE).hi ≤ 44736580258854334127586161001684550111982706392095823093089716508283845458761444 := by decide +kernel
private lemma r0_blk_1 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 1 inner2RadBlkDef) 11008 16
      425164535 258046918656 r0FreqG).hi ≤ 10449886887931716676021926908014386661243944161455178881771083294407336224741759385600 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_1 _ _ _ _ _ inner2RData_eq_1]
  unfold r0FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r0_blk_1_a
  have hb := r0_blk_1_b
  have hc := r0_blk_1_c
  have hd := r0_blk_1_d
  have he := r0_blk_1_e
  omega
private lemma r0_blk_2_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16
      425164535 258046918656 r0FreqGA).hi ≤ 61714364419467647779991657137331165660282200011406161921686521523060273482065673516842 := by decide +kernel
private lemma r0_blk_2_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16
      425164535 258046918656 r0FreqGB).hi ≤ 518795013860895569181563890961783795883696158656818192483416006627368611390464712 := by decide +kernel
private lemma r0_blk_2_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16
      425164535 258046918656 r0FreqGC).hi ≤ 476629401413346343471202728372271418416616517732261813046167436413169719017392490 := by decide +kernel
private lemma r0_blk_2_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16
      425164535 258046918656 r0FreqGD).hi ≤ 417229907333087996316790969326836366208206431615097024702306831778228864134938652 := by decide +kernel
private lemma r0_blk_2_e :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16
      425164535 258046918656 r0FreqGE).hi ≤ 181936669843676967064477270530560531637026253544749001705752073497574592037784264 := by decide +kernel
private lemma r0_blk_2 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 2 inner2RadBlkDef) 11008 16
      425164535 258046918656 r0FreqG).hi ≤ 61730823432718871722327786676108147781241255759788791478063948423921291833171398098944 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_2 _ _ _ _ _ inner2RData_eq_2]
  unfold r0FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r0_blk_2_a
  have hb := r0_blk_2_b
  have hc := r0_blk_2_c
  have hd := r0_blk_2_d
  have he := r0_blk_2_e
  omega
private lemma r0_blk_3_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16
      425164535 258046918656 r0FreqGA).hi ≤ 20918171528854193780148803546123780999909052190002575321819377830496295181485066624955 := by decide +kernel
private lemma r0_blk_3_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16
      425164535 258046918656 r0FreqGB).hi ≤ 181973366768497159160266626082552372806487975208768285221025004374748825122364108 := by decide +kernel
private lemma r0_blk_3_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16
      425164535 258046918656 r0FreqGC).hi ≤ 182237059629339406674272871494459465943448786910233913520120652801216489816291020 := by decide +kernel
private lemma r0_blk_3_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16
      425164535 258046918656 r0FreqGD).hi ≤ 182428442587878924349431932698209414205766398927084953910237809700192136340619238 := by decide +kernel
private lemma r0_blk_3_e :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16
      425164535 258046918656 r0FreqGE).hi ≤ 89192462894037039675653603964662500110347515464321412383324676064978155534198498 := by decide +kernel
private lemma r0_blk_3 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 3 inner2RadBlkDef) 11008 16
      425164535 258046918656 r0FreqG).hi ≤ 20923867403426144668359755172904480543653622090562139651529594903978062892325014601728 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_3 _ _ _ _ _ inner2RData_eq_3]
  unfold r0FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r0_blk_3_a
  have hb := r0_blk_3_b
  have hc := r0_blk_3_c
  have hd := r0_blk_3_d
  have he := r0_blk_3_e
  omega
private lemma r0_blk_4_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16
      425164535 258046918656 r0FreqGA).hi ≤ 33598602883989210357034410909105155923194859881674451511674608927372198874409436062908 := by decide +kernel
private lemma r0_blk_4_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16
      425164535 258046918656 r0FreqGB).hi ≤ 291769058463851585251103664244393070745679684695097007883036080083071113179665550 := by decide +kernel
private lemma r0_blk_4_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16
      425164535 258046918656 r0FreqGC).hi ≤ 292435942104041471229469280144640122541250683950284041955075413965908399287421826 := by decide +kernel
private lemma r0_blk_4_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16
      425164535 258046918656 r0FreqGD).hi ≤ 282542221403281627542559044604494155259197047963756056313128120525585903541120314 := by decide +kernel
private lemma r0_blk_4_e :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16
      425164535 258046918656 r0FreqGE).hi ≤ 142169097067966624963857456319006337770618035875323182371400984180282463900260114 := by decide +kernel
private lemma r0_blk_4 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 4 inner2RadBlkDef) 11008 16
      425164535 258046918656 r0FreqG).hi ≤ 33607756365212190955763213506042765735468129667111895183492315902520711824484316741632 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_4 _ _ _ _ _ inner2RData_eq_4]
  unfold r0FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r0_blk_4_a
  have hb := r0_blk_4_b
  have hc := r0_blk_4_c
  have hd := r0_blk_4_d
  have he := r0_blk_4_e
  omega
private lemma r0_blk_5_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16
      425164535 258046918656 r0FreqGA).hi ≤ 116589872116710235287503997888314694944234639090301328258171383484380374694387487338422 := by decide +kernel
private lemma r0_blk_5_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16
      425164535 258046918656 r0FreqGB).hi ≤ 980951350294129553923682309832170573310799645239390808539355982716170308759735836 := by decide +kernel
private lemma r0_blk_5_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16
      425164535 258046918656 r0FreqGC).hi ≤ 911520386116783216814652153731812103998282720046218611285345975394978067567701356 := by decide +kernel
private lemma r0_blk_5_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16
      425164535 258046918656 r0FreqGD).hi ≤ 796690202114627413741124697811800452828654863735379587109070368579047930746303276 := by decide +kernel
private lemma r0_blk_5_e :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16
      425164535 258046918656 r0FreqGE).hi ≤ 353288244870232256825753899631651123370867559396760467595897987189684452902007112 := by decide +kernel
private lemma r0_blk_5 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 5 inner2RadBlkDef) 11008 16
      425164535 258046918656 r0FreqG).hi ≤ 116621295547258955399141943546753398500141232052145475473566055138269367007542400516096 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_5 _ _ _ _ _ inner2RData_eq_5]
  unfold r0FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r0_blk_5_a
  have hb := r0_blk_5_b
  have hc := r0_blk_5_c
  have hd := r0_blk_5_d
  have he := r0_blk_5_e
  omega
private lemma r0_blk_6_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16
      425164535 258046918656 r0FreqGA).hi ≤ 228307783951562565933243984172747054531512026480489208739220070691214260861601667826624 := by decide +kernel
private lemma r0_blk_6_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16
      425164535 258046918656 r0FreqGB).hi ≤ 1838224664858412472906929901032007328959027824004985090724915897208838432781848252 := by decide +kernel
private lemma r0_blk_6_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16
      425164535 258046918656 r0FreqGC).hi ≤ 1636532134169207081626570334877461767080988223003349108226157202493621627439658812 := by decide +kernel
private lemma r0_blk_6_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16
      425164535 258046918656 r0FreqGD).hi ≤ 1364890070008523290299489910721667398240820607843554184849304382050759221668754126 := by decide +kernel
private lemma r0_blk_6_e :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16
      425164535 258046918656 r0FreqGE).hi ≤ 541234185707799682441912587115687935119505608206247218248011821329655631783675000 := by decide +kernel
private lemma r0_blk_6 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 6 inner2RadBlkDef) 11008 16
      425164535 258046918656 r0FreqG).hi ≤ 228369048416914535817591822710879095421261695244655190983632912986904510943858241044480 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_6 _ _ _ _ _ inner2RData_eq_6]
  unfold r0FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r0_blk_6_a
  have hb := r0_blk_6_b
  have hc := r0_blk_6_c
  have hd := r0_blk_6_d
  have he := r0_blk_6_e
  omega
private lemma r0_blk_7_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16
      425164535 258046918656 r0FreqGA).hi ≤ 169928227238807003606240295772030597139093191349197533221955476993705972677603762222235 := by decide +kernel
private lemma r0_blk_7_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16
      425164535 258046918656 r0FreqGB).hi ≤ 1466803056530862925402276462813268401616363632140315578056396165427279287905899872 := by decide +kernel
private lemma r0_blk_7_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16
      425164535 258046918656 r0FreqGC).hi ≤ 1385562547807155184948683484840983680251562112835024534358807638789189579420749126 := by decide +kernel
private lemma r0_blk_7_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16
      425164535 258046918656 r0FreqGD).hi ≤ 1340619469435492926268868543043322078552919672550400359948111127845611790755027182 := by decide +kernel
private lemma r0_blk_7_e :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16
      425164535 258046918656 r0FreqGE).hi ≤ 647762746692346039925114506112792661607603666109346608938933427879578839425870428 := by decide +kernel
private lemma r0_blk_7 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 7 inner2RadBlkDef) 11008 16
      425164535 258046918656 r0FreqG).hi ≤ 169974801838264743678607064701472870939219624524766817628934463916877189156816577101824 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_7 _ _ _ _ _ inner2RData_eq_7]
  unfold r0FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r0_blk_7_a
  have hb := r0_blk_7_b
  have hc := r0_blk_7_c
  have hd := r0_blk_7_d
  have he := r0_blk_7_e
  omega
private lemma r0_blk_8_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16
      425164535 258046918656 r0FreqGA).hi ≤ 160028951934708721597140826036084427805329195920566313497534423606872156371707192912188 := by decide +kernel
private lemma r0_blk_8_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16
      425164535 258046918656 r0FreqGB).hi ≤ 1366735197315796846666487203519998752685670706910669273502133340308591397806995154 := by decide +kernel
private lemma r0_blk_8_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16
      425164535 258046918656 r0FreqGC).hi ≤ 1349637193444492943265338770765802226957184064559644820766803111284878404569806028 := by decide +kernel
private lemma r0_blk_8_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16
      425164535 258046918656 r0FreqGD).hi ≤ 1317563187365742755422130310539655375771195785154162567454730139904918347336638600 := by decide +kernel
private lemma r0_blk_8_e :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16
      425164535 258046918656 r0FreqGE).hi ≤ 641968330402867409557800999408810845267617352531520254921324560935951729226468694 := by decide +kernel
private lemma r0_blk_8 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 8 inner2RadBlkDef) 11008 16
      425164535 258046918656 r0FreqG).hi ≤ 160072989434958080338672925527675672864295706598930153219626278224260211183113729998848 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_8 _ _ _ _ _ inner2RData_eq_8]
  unfold r0FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r0_blk_8_a
  have hb := r0_blk_8_b
  have hc := r0_blk_8_c
  have hd := r0_blk_8_d
  have he := r0_blk_8_e
  omega
private lemma r0_blk_9_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16
      425164535 258046918656 r0FreqGA).hi ≤ 441291212177995081540203575440454180038531735351785935898087551734328489755460638352069 := by decide +kernel
private lemma r0_blk_9_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16
      425164535 258046918656 r0FreqGB).hi ≤ 3632943815410180610713998424903941564181373035474087262580785430530422345799897280 := by decide +kernel
private lemma r0_blk_9_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16
      425164535 258046918656 r0FreqGC).hi ≤ 3323715988380979472484103140835798395862405311652096587423229376848429259806051698 := by decide +kernel
private lemma r0_blk_9_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16
      425164535 258046918656 r0FreqGD).hi ≤ 2977557091877093896866382196157052230783956659337241971274309454804898910232254404 := by decide +kernel
private lemma r0_blk_9_e :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16
      425164535 258046918656 r0FreqGE).hi ≤ 1337667116609968156221315439585697954922156796300873765916790355031142452832293478 := by decide +kernel
private lemma r0_blk_9 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 9 inner2RadBlkDef) 11008 16
      425164535 258046918656 r0FreqG).hi ≤ 441411163493514421115103231711887421120046304469292791328835912038467105006557264347136 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_9 _ _ _ _ _ inner2RData_eq_9]
  unfold r0FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r0_blk_9_a
  have hb := r0_blk_9_b
  have hc := r0_blk_9_c
  have hd := r0_blk_9_d
  have he := r0_blk_9_e
  omega
private lemma r0_blk_10_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16
      425164535 258046918656 r0FreqGA).hi ≤ 10893494714993183123593877377804010079817107942528461950794598146213525763976361097387 := by decide +kernel
private lemma r0_blk_10_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16
      425164535 258046918656 r0FreqGB).hi ≤ 92789974842133376344762413752892718422730174116032380870893631111311075369441708 := by decide +kernel
private lemma r0_blk_10_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16
      425164535 258046918656 r0FreqGC).hi ≤ 95590795199769466446696468376552693836420961060374952479860978473241041611254144 := by decide +kernel
private lemma r0_blk_10_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16
      425164535 258046918656 r0FreqGD).hi ≤ 91109338826558907390202118698432321790137696677986355486704123222059058529180090 := by decide +kernel
private lemma r0_blk_10_e :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16
      425164535 258046918656 r0FreqGE).hi ≤ 46353165202669045294210061519963298901677388312898041024340297676312152727449308 := by decide +kernel
private lemma r0_blk_10 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 10 inner2RadBlkDef) 11008 16
      425164535 258046918656 r0FreqG).hi ≤ 10896504543859616146389672307839856810979238668155582982162638379715720329148720218112 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_10 _ _ _ _ _ inner2RData_eq_10]
  unfold r0FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r0_blk_10_a
  have hb := r0_blk_10_b
  have hc := r0_blk_10_c
  have hd := r0_blk_10_d
  have he := r0_blk_10_e
  omega
private lemma r0_blk_11_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16
      425164535 258046918656 r0FreqGA).hi ≤ 475470281133108620822516131556843171465847531331129891335220323484238710534318111662633 := by decide +kernel
private lemma r0_blk_11_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16
      425164535 258046918656 r0FreqGB).hi ≤ 4110897726542109893652902313915090831090566789013036955608194916309313553339310478 := by decide +kernel
private lemma r0_blk_11_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16
      425164535 258046918656 r0FreqGC).hi ≤ 3669727870105179989032874338956638888542607967272377069542187798822066036591844296 := by decide +kernel
private lemma r0_blk_11_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16
      425164535 258046918656 r0FreqGD).hi ≤ 3624502657743608213975548478505352697883981494145205849477291985295967489337858916 := by decide +kernel
private lemma r0_blk_11_e :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16
      425164535 258046918656 r0FreqGE).hi ≤ 1584544752776628888341687452380445869164017024911111991142140544259161431129419392 := by decide +kernel
private lemma r0_blk_11 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 11 inner2RadBlkDef) 11008 16
      425164535 258046918656 r0FreqG).hi ≤ 475600416838977479211275216894844445684712751456188154336818622684397265689855616090112 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_11 _ _ _ _ _ inner2RData_eq_11]
  unfold r0FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r0_blk_11_a
  have hb := r0_blk_11_b
  have hc := r0_blk_11_c
  have hd := r0_blk_11_d
  have he := r0_blk_11_e
  omega
private lemma r0_blk_12_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16
      425164535 258046918656 r0FreqGA).hi ≤ 98194749518531983150997835804137506944028968832356346042260659008349352101657768463170 := by decide +kernel
private lemma r0_blk_12_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16
      425164535 258046918656 r0FreqGB).hi ≤ 861325507474989185009514361890523729076765332799045621985367792612628041712103910 := by decide +kernel
private lemma r0_blk_12_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16
      425164535 258046918656 r0FreqGC).hi ≤ 846122964423321239486579315513415288190084738409936545529004889084064105132638926 := by decide +kernel
private lemma r0_blk_12_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16
      425164535 258046918656 r0FreqGD).hi ≤ 825995666282127896464540311002972337486479382863991622185489449198381077084775514 := by decide +kernel
private lemma r0_blk_12_e :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16
      425164535 258046918656 r0FreqGE).hi ≤ 407776966557777647448830311228704485757085066299297717979402941383944552356045064 := by decide +kernel
private lemma r0_blk_12 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 12 inner2RadBlkDef) 11008 16
      425164535 258046918656 r0FreqG).hi ≤ 98221878250684764216661425090195901381315345865477556908786323979857297283947385847808 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_12 _ _ _ _ _ inner2RData_eq_12]
  unfold r0FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r0_blk_12_a
  have hb := r0_blk_12_b
  have hc := r0_blk_12_c
  have hd := r0_blk_12_d
  have he := r0_blk_12_e
  omega

lemma r0_blks_ok : ∀ i (hi : i < 13),
    (evalInner2RadBlockQuad2 (inner2RBlks.getD i inner2RadBlkDef) 11008 16
      425164535 258046918656 r0FreqG).hi ≤ r0BlkHi[i]'(by simp [r0BlkHi]; omega) := by
  intro i hi
  interval_cases i
  · exact r0_blk_0
  · exact r0_blk_1
  · exact r0_blk_2
  · exact r0_blk_3
  · exact r0_blk_4
  · exact r0_blk_5
  · exact r0_blk_6
  · exact r0_blk_7
  · exact r0_blk_8
  · exact r0_blk_9
  · exact r0_blk_10
  · exact r0_blk_11
  · exact r0_blk_12

lemma r0_final_ok :
    let loBox := r0PrefBox.mulFast ⟨0, max 0 r0BlkHi.sum⟩
    (loBox.hi + r0HiScaled) * 40 * (10 : ℤ) ^ 22 ≤
      (25777 : ℤ) * 23685317815 * (8 * (11008 : ℤ)) * (10 : ℤ) ^ 93 := by
  decide

end PrimeGap186
