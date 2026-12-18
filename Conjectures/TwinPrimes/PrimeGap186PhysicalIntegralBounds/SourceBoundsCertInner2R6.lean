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

private lemma r6_blk_0_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16
      164579820 258046918656 r6FreqGA).hi ≤ 604548819009971482824977582512460697977240092466 := by decide +kernel
private lemma r6_blk_0_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16
      164579820 258046918656 r6FreqGB).hi ≤ 97279379007275690307934316338194322392442 := by decide +kernel
private lemma r6_blk_0_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16
      164579820 258046918656 r6FreqGC).hi ≤ 93643132710002674907211499440767414942928 := by decide +kernel
private lemma r6_blk_0_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16
      164579820 258046918656 r6FreqGD).hi ≤ 92089898901731255906153116788761945860186 := by decide +kernel
private lemma r6_blk_0_e :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16
      164579820 258046918656 r6FreqGE).hi ≤ 44050598823468495282412994007432195648850 := by decide +kernel
private lemma r6_blk_0 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 0 inner2RadBlkDef) 11008 16
      164579820 258046918656 r6FreqG).hi ≤ 604568360687257015366606642490139851963798388736 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_0 _ _ _ _ _ inner2RData_eq_0]
  unfold r6FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r6_blk_0_a
  have hb := r6_blk_0_b
  have hc := r6_blk_0_c
  have hd := r6_blk_0_d
  have he := r6_blk_0_e
  omega
private lemma r6_blk_1_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16
      164579820 258046918656 r6FreqGA).hi ≤ 282032548213483223074851650978024554409010216138 := by decide +kernel
private lemma r6_blk_1_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16
      164579820 258046918656 r6FreqGB).hi ≤ 42582067688773370961500987390196210599680 := by decide +kernel
private lemma r6_blk_1_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16
      164579820 258046918656 r6FreqGC).hi ≤ 42537360085027420102804717639680280914344 := by decide +kernel
private lemma r6_blk_1_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16
      164579820 258046918656 r6FreqGD).hi ≤ 41841793238846107180343392281868974336416 := by decide +kernel
private lemma r6_blk_1_e :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16
      164579820 258046918656 r6FreqGE).hi ≤ 20732699321222000162302658720654772687874 := by decide +kernel
private lemma r6_blk_1 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 1 inner2RadBlkDef) 11008 16
      164579820 258046918656 r6FreqG).hi ≤ 282041051311261741446644599897112755416151883776 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_1 _ _ _ _ _ inner2RData_eq_1]
  unfold r6FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r6_blk_1_a
  have hb := r6_blk_1_b
  have hc := r6_blk_1_c
  have hd := r6_blk_1_d
  have he := r6_blk_1_e
  omega
private lemma r6_blk_2_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16
      164579820 258046918656 r6FreqGA).hi ≤ 1540152708893109532330509284308902504538518435275 := by decide +kernel
private lemma r6_blk_2_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16
      164579820 258046918656 r6FreqGB).hi ≤ 196999119777176261770425932050719155888916 := by decide +kernel
private lemma r6_blk_2_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16
      164579820 258046918656 r6FreqGC).hi ≤ 180822329404995337564177573339059477379908 := by decide +kernel
private lemma r6_blk_2_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16
      164579820 258046918656 r6FreqGD).hi ≤ 158239338786984153439243008414242023554962 := by decide +kernel
private lemma r6_blk_2_e :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16
      164579820 258046918656 r6FreqGE).hi ≤ 68998975797764251694354017963579511237384 := by decide +kernel
private lemma r6_blk_2 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 2 inner2RadBlkDef) 11008 16
      164579820 258046918656 r6FreqG).hi ≤ 1540193927642079288195480832552436878141737140224 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_2 _ _ _ _ _ inner2RData_eq_2]
  unfold r6FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r6_blk_2_a
  have hb := r6_blk_2_b
  have hc := r6_blk_2_c
  have hd := r6_blk_2_d
  have he := r6_blk_2_e
  omega
private lemma r6_blk_3_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16
      164579820 258046918656 r6FreqGA).hi ≤ 483466809122365057697828721735454535436744272788 := by decide +kernel
private lemma r6_blk_3_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16
      164579820 258046918656 r6FreqGB).hi ≤ 57439164805279216395054423209447474816936 := by decide +kernel
private lemma r6_blk_3_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16
      164579820 258046918656 r6FreqGC).hi ≤ 57307814027466576846243639703353052056352 := by decide +kernel
private lemma r6_blk_3_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16
      164579820 258046918656 r6FreqGD).hi ≤ 57376075797666058670376623963332622212530 := by decide +kernel
private lemma r6_blk_3_e :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16
      164579820 258046918656 r6FreqGE).hi ≤ 28052164175629914045505364361178096096400 := by decide +kernel
private lemma r6_blk_3 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 3 inner2RadBlkDef) 11008 16
      164579820 258046918656 r6FreqG).hi ≤ 483478405832704812072452127758788282974818271232 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_3 _ _ _ _ _ inner2RData_eq_3]
  unfold r6FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r6_blk_3_a
  have hb := r6_blk_3_b
  have hc := r6_blk_3_c
  have hd := r6_blk_3_d
  have he := r6_blk_3_e
  omega
private lemma r6_blk_4_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16
      164579820 258046918656 r6FreqGA).hi ≤ 744797214113401833110500279049803263948571560056 := by decide +kernel
private lemma r6_blk_4_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16
      164579820 258046918656 r6FreqGB).hi ≤ 83560247360053153294953632936999071657008 := by decide +kernel
private lemma r6_blk_4_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16
      164579820 258046918656 r6FreqGC).hi ≤ 83341742895692923655835482065814696679580 := by decide +kernel
private lemma r6_blk_4_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16
      164579820 258046918656 r6FreqGD).hi ≤ 80494646786680782445826503854093649589914 := by decide +kernel
private lemma r6_blk_4_e :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16
      164579820 258046918656 r6FreqGE).hi ≤ 40465159371948922133025251214110776247180 := by decide +kernel
private lemma r6_blk_4 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 4 inner2RadBlkDef) 11008 16
      164579820 258046918656 r6FreqG).hi ≤ 744814092606690743150589882544811477394916376576 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_4 _ _ _ _ _ inner2RData_eq_4]
  unfold r6FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r6_blk_4_a
  have hb := r6_blk_4_b
  have hc := r6_blk_4_c
  have hd := r6_blk_4_d
  have he := r6_blk_4_e
  omega
private lemma r6_blk_5_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16
      164579820 258046918656 r6FreqGA).hi ≤ 2353662422399573568129508562712984104195150502495 := by decide +kernel
private lemma r6_blk_5_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16
      164579820 258046918656 r6FreqGB).hi ≤ 227578933675357676831330930618638282996504 := by decide +kernel
private lemma r6_blk_5_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16
      164579820 258046918656 r6FreqGC).hi ≤ 209506990393254257417471668432631474898788 := by decide +kernel
private lemma r6_blk_5_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16
      164579820 258046918656 r6FreqGD).hi ≤ 182379491935935330061368990166216267292338 := by decide +kernel
private lemma r6_blk_5_e :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16
      164579820 258046918656 r6FreqGE).hi ≤ 81809226766840522368218891867022223794632 := by decide +kernel
private lemma r6_blk_5 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 5 inner2RadBlkDef) 11008 16
      164579820 258046918656 r6FreqG).hi ≤ 2353709663595591683978439759283663654029080133632 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_5 _ _ _ _ _ inner2RData_eq_5]
  unfold r6FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r6_blk_5_a
  have hb := r6_blk_5_b
  have hc := r6_blk_5_c
  have hd := r6_blk_5_d
  have he := r6_blk_5_e
  omega
private lemma r6_blk_6_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16
      164579820 258046918656 r6FreqGA).hi ≤ 3943354108998296884211608533422295303036509566621 := by decide +kernel
private lemma r6_blk_6_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16
      164579820 258046918656 r6FreqGB).hi ≤ 303319399445998128885694313907452483693992 := by decide +kernel
private lemma r6_blk_6_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16
      164579820 258046918656 r6FreqGC).hi ≤ 266817820598387383943806836797485141193886 := by decide +kernel
private lemma r6_blk_6_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16
      164579820 258046918656 r6FreqGD).hi ≤ 220774541303511071017471234801072109295702 := by decide +kernel
private lemma r6_blk_6_e :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16
      164579820 258046918656 r6FreqGE).hi ≤ 89204056189549143770415632768202329214770 := by decide +kernel
private lemma r6_blk_6 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 6 inner2RadBlkDef) 11008 16
      164579820 258046918656 r6FreqG).hi ≤ 3943419762071701417233047148420542257594290405376 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_6 _ _ _ _ _ inner2RData_eq_6]
  unfold r6FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r6_blk_6_a
  have hb := r6_blk_6_b
  have hc := r6_blk_6_c
  have hd := r6_blk_6_d
  have he := r6_blk_6_e
  omega
private lemma r6_blk_7_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16
      164579820 258046918656 r6FreqGA).hi ≤ 2574688893490766777482901000464977143560114562242 := by decide +kernel
private lemma r6_blk_7_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16
      164579820 258046918656 r6FreqGB).hi ≤ 182477811721074330299462382805482101102440 := by decide +kernel
private lemma r6_blk_7_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16
      164579820 258046918656 r6FreqGC).hi ≤ 171752979216688078248971520989443505195618 := by decide +kernel
private lemma r6_blk_7_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16
      164579820 258046918656 r6FreqGD).hi ≤ 166568158850965747419299622107306257946550 := by decide +kernel
private lemma r6_blk_7_e :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16
      164579820 258046918656 r6FreqGE).hi ≤ 80347460507254937932664493247202518162954 := by decide +kernel
private lemma r6_blk_7 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 7 inner2RadBlkDef) 11008 16
      164579820 258046918656 r6FreqG).hi ≤ 2574726010075134657703385690736454709021862002688 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_7 _ _ _ _ _ inner2RData_eq_7]
  unfold r6FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r6_blk_7_a
  have hb := r6_blk_7_b
  have hc := r6_blk_7_c
  have hd := r6_blk_7_d
  have he := r6_blk_7_e
  omega
private lemma r6_blk_8_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16
      164579820 258046918656 r6FreqGA).hi ≤ 2231788865503422629434322444403738625415890593402 := by decide +kernel
private lemma r6_blk_8_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16
      164579820 258046918656 r6FreqGB).hi ≤ 142974374285817395199085609192971334792024 := by decide +kernel
private lemma r6_blk_8_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16
      164579820 258046918656 r6FreqGC).hi ≤ 141534906046322604212840794644070363862970 := by decide +kernel
private lemma r6_blk_8_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16
      164579820 258046918656 r6FreqGD).hi ≤ 138150440707218804461471578786820835202536 := by decide +kernel
private lemma r6_blk_8_e :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16
      164579820 258046918656 r6FreqGE).hi ≤ 67298373779989703197503229499442488516846 := by decide +kernel
private lemma r6_blk_8 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 8 inner2RadBlkDef) 11008 16
      164579820 258046918656 r6FreqG).hi ≤ 2231818380069432268886205444964312107163175616512 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_8 _ _ _ _ _ inner2RData_eq_8]
  unfold r6FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r6_blk_8_a
  have hb := r6_blk_8_b
  have hc := r6_blk_8_c
  have hd := r6_blk_8_d
  have he := r6_blk_8_e
  omega
private lemma r6_blk_9_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16
      164579820 258046918656 r6FreqGA).hi ≤ 5480507023997604156653274558693766090501046132916 := by decide +kernel
private lemma r6_blk_9_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16
      164579820 258046918656 r6FreqGB).hi ≤ 300515020104829945670661868680639809592702 := by decide +kernel
private lemma r6_blk_9_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16
      164579820 258046918656 r6FreqGC).hi ≤ 278042828562270644795450994568469944646786 := by decide +kernel
private lemma r6_blk_9_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16
      164579820 258046918656 r6FreqGD).hi ≤ 247954182796947097276415469866756224344894 := by decide +kernel
private lemma r6_blk_9_e :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16
      164579820 258046918656 r6FreqGE).hi ≤ 110888632057409689291016210027819635705174 := by decide +kernel
private lemma r6_blk_9 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 9 inner2RadBlkDef) 11008 16
      164579820 258046918656 r6FreqG).hi ≤ 5480571592770434480580037675959873922233138151424 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_9 _ _ _ _ _ inner2RData_eq_9]
  unfold r6FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r6_blk_9_a
  have hb := r6_blk_9_b
  have hc := r6_blk_9_c
  have hd := r6_blk_9_d
  have he := r6_blk_9_e
  omega
private lemma r6_blk_10_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16
      164579820 258046918656 r6FreqGA).hi ≤ 125522669362000418160130103672272418211769818815 := by decide +kernel
private lemma r6_blk_10_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16
      164579820 258046918656 r6FreqGB).hi ≤ 6590890965841873602901250528921498050210 := by decide +kernel
private lemma r6_blk_10_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16
      164579820 258046918656 r6FreqGC).hi ≤ 6909722350216525832610101327968003825816 := by decide +kernel
private lemma r6_blk_10_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16
      164579820 258046918656 r6FreqGD).hi ≤ 6585786237053945181493672652433623824244 := by decide +kernel
private lemma r6_blk_10_e :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16
      164579820 258046918656 r6FreqGE).hi ≤ 3350600124174203155117617849136644164438 := by decide +kernel
private lemma r6_blk_10 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 10 inner2RadBlkDef) 11008 16
      164579820 258046918656 r6FreqG).hi ≤ 125524047235474436013406823587701275466984849408 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_10 _ _ _ _ _ inner2RData_eq_10]
  unfold r6FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r6_blk_10_a
  have hb := r6_blk_10_b
  have hc := r6_blk_10_c
  have hd := r6_blk_10_d
  have he := r6_blk_10_e
  omega
private lemma r6_blk_11_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16
      164579820 258046918656 r6FreqGA).hi ≤ 5138514390447487729626425537759926782815696370820 := by decide +kernel
private lemma r6_blk_11_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16
      164579820 258046918656 r6FreqGB).hi ≤ 257740557027827410059727190214483057459770 := by decide +kernel
private lemma r6_blk_11_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16
      164579820 258046918656 r6FreqGC).hi ≤ 235479546174776638008350835131460699442836 := by decide +kernel
private lemma r6_blk_11_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16
      164579820 258046918656 r6FreqGD).hi ≤ 232585392171889554000610152607689507033684 := by decide +kernel
private lemma r6_blk_11_e :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16
      164579820 258046918656 r6FreqGE).hi ≤ 101640402711240839474287369519734420094786 := by decide +kernel
private lemma r6_blk_11 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 11 inner2RadBlkDef) 11008 16
      164579820 258046918656 r6FreqG).hi ≤ 5138567544018221653241164026273774286503946485760 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_11 _ _ _ _ _ inner2RData_eq_11]
  unfold r6FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r6_blk_11_a
  have hb := r6_blk_11_b
  have hc := r6_blk_11_c
  have hd := r6_blk_11_d
  have he := r6_blk_11_e
  omega
private lemma r6_blk_12_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16
      164579820 258046918656 r6FreqGA).hi ≤ 990382424207024869075344168992550287912347899991 := by decide +kernel
private lemma r6_blk_12_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16
      164579820 258046918656 r6FreqGB).hi ≤ 47295052500446090895327972173261799929544 := by decide +kernel
private lemma r6_blk_12_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16
      164579820 258046918656 r6FreqGC).hi ≤ 47679265782160916488602293625485751409110 := by decide +kernel
private lemma r6_blk_12_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16
      164579820 258046918656 r6FreqGD).hi ≤ 46540495895586963682981390994542520006186 := by decide +kernel
private lemma r6_blk_12_e :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16
      164579820 258046918656 r6FreqGE).hi ≤ 22985336924106424082329393093422963996518 := by decide +kernel
private lemma r6_blk_12 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 12 inner2RadBlkDef) 11008 16
      164579820 258046918656 r6FreqG).hi ≤ 990392056243630103058740236069872737822472929280 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_12 _ _ _ _ _ inner2RData_eq_12]
  unfold r6FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r6_blk_12_a
  have hb := r6_blk_12_b
  have hc := r6_blk_12_c
  have hd := r6_blk_12_d
  have he := r6_blk_12_e
  omega

lemma r6_blks_ok : ∀ i (hi : i < 13),
    (evalInner2RadBlockQuad2 (inner2RBlks.getD i inner2RadBlkDef) 11008 16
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
