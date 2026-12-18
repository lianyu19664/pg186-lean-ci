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
private def inner2Rg3 : List (Fin 11) := [⟨3, by decide⟩]
private def inner2Rg4 : List (Fin 11) := [⟨4, by decide⟩]
private def inner2Rg5 : List (Fin 11) := [⟨5, by decide⟩, ⟨6, by decide⟩]
private def inner2Rg6 : List (Fin 11) := [⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩]
private lemma inner2Rg_eq : inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3 ++ inner2Rg4 ++ inner2Rg5 ++ inner2Rg6 = List.finRange 11 := by decide +kernel

private lemma r6_rows_chunk_hi (blk : Inner2RadBlk) (rData : List (List IBox × ℤ × ℤ))
    (fg : List (ℕ × List (List CBox2))) (h0 h1 h2 h3 h4 h5 h6 : ℤ)
    (b0 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 164579820 258046918656 inner2Rg0 fg).hi ≤ h0)
    (b1 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 164579820 258046918656 inner2Rg1 fg).hi ≤ h1)
    (b2 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 164579820 258046918656 inner2Rg2 fg).hi ≤ h2)
    (b3 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 164579820 258046918656 inner2Rg3 fg).hi ≤ h3)
    (b4 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 164579820 258046918656 inner2Rg4 fg).hi ≤ h4)
    (b5 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 164579820 258046918656 inner2Rg5 fg).hi ≤ h5)
    (b6 : (evalInner2RadBlockQuad2Rows blk rData 11008 16 164579820 258046918656 inner2Rg6 fg).hi ≤ h6)
    : (evalInner2RadBlockQuad2FastWithRData blk rData 11008 16 164579820 258046918656 fg).hi ≤ h0 + h1 + h2 + h3 + h4 + h5 + h6 := by
  rw [← evalInner2RadBlockQuad2Rows_all, ← inner2Rg_eq]
  have a6 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 164579820 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3 ++ inner2Rg4 ++ inner2Rg5) inner2Rg6 fg
  have a5 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 164579820 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3 ++ inner2Rg4) inner2Rg5 fg
  have a4 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 164579820 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2 ++ inner2Rg3) inner2Rg4 fg
  have a3 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 164579820 258046918656 (inner2Rg0 ++ inner2Rg1 ++ inner2Rg2) inner2Rg3 fg
  have a2 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 164579820 258046918656 (inner2Rg0 ++ inner2Rg1) inner2Rg2 fg
  have a1 := evalInner2RadBlockQuad2Rows_rows_append_hi blk rData 11008 16 164579820 258046918656 inner2Rg0 inner2Rg1 fg
  omega

private lemma r6_fast_append (blk : Inner2RadBlk) (rData : List (List IBox × ℤ × ℤ))
    (xs ys : List (ℕ × List (List CBox2))) :
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 16 164579820 258046918656 (xs ++ ys)).hi =
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 16 164579820 258046918656 xs).hi +
    (evalInner2RadBlockQuad2FastWithRData blk rData 11008 16 164579820 258046918656 ys).hi := by
  rw [← evalInner2RadBlockQuad2Rows_all, ← evalInner2RadBlockQuad2Rows_all, ← evalInner2RadBlockQuad2Rows_all,
      evalInner2RadBlockQuad2Rows_freq_append]
  rfl

private lemma r6_b0_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 164579820 258046918656 inner2Rg0 r6FreqC0).hi ≤ (-1025291856230532790921902226588519057502134636) := by decide +kernel
private lemma r6_b0_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 164579820 258046918656 inner2Rg1 r6FreqC0).hi ≤ (-534503342367502050268427907281912950543328930108) := by decide +kernel
private lemma r6_b0_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 164579820 258046918656 inner2Rg2 r6FreqC0).hi ≤ (-7314650824202769690198215297200581130980304437339) := by decide +kernel
private lemma r6_b0_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 164579820 258046918656 inner2Rg3 r6FreqC0).hi ≤ (7585317010679951811138287010429169978547540738898) := by decide +kernel
private lemma r6_b0_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 164579820 258046918656 inner2Rg4 r6FreqC0).hi ≤ (-3282643603538993371203919949629136938803732724717) := by decide +kernel
private lemma r6_b0_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 164579820 258046918656 inner2Rg5 r6FreqC0).hi ≤ (-18164042500471822867583481538895369237351902763100) := by decide +kernel
private lemma r6_b0_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 164579820 258046918656 inner2Rg6 r6FreqC0).hi ≤ (22316097468046717191007347475251195834360792735910) := by decide +kernel
private lemma r6_b0_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 164579820 258046918656 inner2Rg0 r6FreqC1).hi ≤ (764037512304492969866705167301850542) := by decide +kernel
private lemma r6_b0_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 164579820 258046918656 inner2Rg1 r6FreqC1).hi ≤ (927344852541873290301808529068058820362) := by decide +kernel
private lemma r6_b0_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 164579820 258046918656 inner2Rg2 r6FreqC1).hi ≤ (10574028017250500617213420299070224683192) := by decide +kernel
private lemma r6_b0_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 164579820 258046918656 inner2Rg3 r6FreqC1).hi ≤ (25908283342861814691802098110898584174850) := by decide +kernel
private lemma r6_b0_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 164579820 258046918656 inner2Rg4 r6FreqC1).hi ≤ (25258323877298474417435401106855898111932) := by decide +kernel
private lemma r6_b0_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 164579820 258046918656 inner2Rg5 r6FreqC1).hi ≤ (48548355809614900830264972196334069557136) := by decide +kernel
private lemma r6_b0_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 164579820 258046918656 inner2Rg6 r6FreqC1).hi ≤ (74515931674654062473377049282135223605100) := by decide +kernel
private lemma r6_b0_g0_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 164579820 258046918656 inner2Rg0 r6FreqC2).hi ≤ (180877776103183150777438470356826872) := by decide +kernel
private lemma r6_b0_g1_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 164579820 258046918656 inner2Rg1 r6FreqC2).hi ≤ (220002145919371045423486275362860640708) := by decide +kernel
private lemma r6_b0_g2_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 164579820 258046918656 inner2Rg2 r6FreqC2).hi ≤ (2507711670870148887287164576266458431602) := by decide +kernel
private lemma r6_b0_g3_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 164579820 258046918656 inner2Rg3 r6FreqC2).hi ≤ (6144451663640957588740737319549667556146) := by decide +kernel
private lemma r6_b0_g4_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 164579820 258046918656 inner2Rg4 r6FreqC2).hi ≤ (5989392780941614484139974640941900764248) := by decide +kernel
private lemma r6_b0_g5_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 164579820 258046918656 inner2Rg5 r6FreqC2).hi ≤ (11513987960288238862709334273211586680180) := by decide +kernel
private lemma r6_b0_g6_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16 164579820 258046918656 inner2Rg6 r6FreqC2).hi ≤ (17674871724032061230961519483629364749094) := by decide +kernel
private lemma r6_blk_0 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 0 inner2RadBlkDef) 11008 16 164579820 258046918656 r6FreqG).hi ≤ 604568360687257015366606642490139851963798388736 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_0 _ _ _ _ _ inner2RData_eq_0, r6FreqG_chunks]
  simp only [r6_fast_append]
  have hc0 := r6_rows_chunk_hi (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 r6FreqC0 (-1025291856230532790921902226588519057502134636) (-534503342367502050268427907281912950543328930108) (-7314650824202769690198215297200581130980304437339) (7585317010679951811138287010429169978547540738898) (-3282643603538993371203919949629136938803732724717) (-18164042500471822867583481538895369237351902763100) (22316097468046717191007347475251195834360792735910) r6_b0_g0_c0 r6_b0_g1_c0 r6_b0_g2_c0 r6_b0_g3_c0 r6_b0_g4_c0 r6_b0_g5_c0 r6_b0_g6_c0
  have hc1 := r6_rows_chunk_hi (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 r6FreqC1 (764037512304492969866705167301850542) (927344852541873290301808529068058820362) (10574028017250500617213420299070224683192) (25908283342861814691802098110898584174850) (25258323877298474417435401106855898111932) (48548355809614900830264972196334069557136) (74515931674654062473377049282135223605100) r6_b0_g0_c1 r6_b0_g1_c1 r6_b0_g2_c1 r6_b0_g3_c1 r6_b0_g4_c1 r6_b0_g5_c1 r6_b0_g6_c1
  have hc2 := r6_rows_chunk_hi (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 r6FreqC2 (180877776103183150777438470356826872) (220002145919371045423486275362860640708) (2507711670870148887287164576266458431602) (6144451663640957588740737319549667556146) (5989392780941614484139974640941900764248) (11513987960288238862709334273211586680180) (17674871724032061230961519483629364749094) r6_b0_g0_c2 r6_b0_g1_c2 r6_b0_g2_c2 r6_b0_g3_c2 r6_b0_g4_c2 r6_b0_g5_c2 r6_b0_g6_c2
  omega

private lemma r6_b1_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 164579820 258046918656 inner2Rg0 r6FreqC0).hi ≤ (-58658568968991872980209530772826509123526177) := by decide +kernel
private lemma r6_b1_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 164579820 258046918656 inner2Rg1 r6FreqC0).hi ≤ (-256422775644415864101114030081453529845013767699) := by decide +kernel
private lemma r6_b1_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 164579820 258046918656 inner2Rg2 r6FreqC0).hi ≤ (-3379331495684344238701981837884728195559214143879) := by decide +kernel
private lemma r6_b1_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 164579820 258046918656 inner2Rg3 r6FreqC0).hi ≤ (3516625852689317075493877103921365752835665921599) := by decide +kernel
private lemma r6_b1_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 164579820 258046918656 inner2Rg4 r6FreqC0).hi ≤ (-1466092387739042560086729599027899821826732420918) := by decide +kernel
private lemma r6_b1_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 164579820 258046918656 inner2Rg5 r6FreqC0).hi ≤ (-8568749927065396702591881883364052683914151288392) := by decide +kernel
private lemma r6_b1_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 164579820 258046918656 inner2Rg6 r6FreqC0).hi ≤ (10436061982808402193709033068446553249423790041284) := by decide +kernel
private lemma r6_b1_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 164579820 258046918656 inner2Rg0 r6FreqC1).hi ≤ (43086381374239782149738355492080058) := by decide +kernel
private lemma r6_b1_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 164579820 258046918656 inner2Rg1 r6FreqC1).hi ≤ (433460379774767725869559057136550035572) := by decide +kernel
private lemma r6_b1_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 164579820 258046918656 inner2Rg2 r6FreqC1).hi ≤ (4780102503028205794949948395008157890718) := by decide +kernel
private lemma r6_b1_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 164579820 258046918656 inner2Rg3 r6FreqC1).hi ≤ (11730705358389836452933849289975503012326) := by decide +kernel
private lemma r6_b1_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 164579820 258046918656 inner2Rg4 r6FreqC1).hi ≤ (11266361825388515446894099746081099454408) := by decide +kernel
private lemma r6_b1_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 164579820 258046918656 inner2Rg5 r6FreqC1).hi ≤ (22014194028410535830333957179526859974680) := by decide +kernel
private lemma r6_b1_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 164579820 258046918656 inner2Rg6 r6FreqC1).hi ≤ (34154286142500291792384546515465592802998) := by decide +kernel
private lemma r6_b1_g0_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 164579820 258046918656 inner2Rg0 r6FreqC2).hi ≤ (10847402136905387658179324265710210) := by decide +kernel
private lemma r6_b1_g1_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 164579820 258046918656 inner2Rg1 r6FreqC2).hi ≤ (106498338447889924984985689924845018750) := by decide +kernel
private lemma r6_b1_g2_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 164579820 258046918656 inner2Rg2 r6FreqC2).hi ≤ (1174526238216014659528388270525420621664) := by decide +kernel
private lemma r6_b1_g3_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 164579820 258046918656 inner2Rg3 r6FreqC2).hi ≤ (2882359339550759681803490794741083832852) := by decide +kernel
private lemma r6_b1_g4_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 164579820 258046918656 inner2Rg4 r6FreqC2).hi ≤ (2768359976288017759614083375775704162344) := by decide +kernel
private lemma r6_b1_g5_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 164579820 258046918656 inner2Rg5 r6FreqC2).hi ≤ (5409102945707418172285915548439203787554) := by decide +kernel
private lemma r6_b1_g6_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16 164579820 258046918656 inner2Rg6 r6FreqC2).hi ≤ (8391841635609763058698136861924249554500) := by decide +kernel
private lemma r6_blk_1 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 1 inner2RadBlkDef) 11008 16 164579820 258046918656 r6FreqG).hi ≤ 282041051311261741446644599897112755416151883776 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_1 _ _ _ _ _ inner2RData_eq_1, r6FreqG_chunks]
  simp only [r6_fast_append]
  have hc0 := r6_rows_chunk_hi (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 r6FreqC0 (-58658568968991872980209530772826509123526177) (-256422775644415864101114030081453529845013767699) (-3379331495684344238701981837884728195559214143879) (3516625852689317075493877103921365752835665921599) (-1466092387739042560086729599027899821826732420918) (-8568749927065396702591881883364052683914151288392) (10436061982808402193709033068446553249423790041284) r6_b1_g0_c0 r6_b1_g1_c0 r6_b1_g2_c0 r6_b1_g3_c0 r6_b1_g4_c0 r6_b1_g5_c0 r6_b1_g6_c0
  have hc1 := r6_rows_chunk_hi (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 r6FreqC1 (43086381374239782149738355492080058) (433460379774767725869559057136550035572) (4780102503028205794949948395008157890718) (11730705358389836452933849289975503012326) (11266361825388515446894099746081099454408) (22014194028410535830333957179526859974680) (34154286142500291792384546515465592802998) r6_b1_g0_c1 r6_b1_g1_c1 r6_b1_g2_c1 r6_b1_g3_c1 r6_b1_g4_c1 r6_b1_g5_c1 r6_b1_g6_c1
  have hc2 := r6_rows_chunk_hi (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 r6FreqC2 (10847402136905387658179324265710210) (106498338447889924984985689924845018750) (1174526238216014659528388270525420621664) (2882359339550759681803490794741083832852) (2768359976288017759614083375775704162344) (5409102945707418172285915548439203787554) (8391841635609763058698136861924249554500) r6_b1_g0_c2 r6_b1_g1_c2 r6_b1_g2_c2 r6_b1_g3_c2 r6_b1_g4_c2 r6_b1_g5_c2 r6_b1_g6_c2
  omega

private lemma r6_b2_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 164579820 258046918656 inner2Rg0 r6FreqC0).hi ≤ (3670263989344489643800852390178624858797676523) := by decide +kernel
private lemma r6_b2_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 164579820 258046918656 inner2Rg1 r6FreqC0).hi ≤ (-1467927754664803961951707238608955346885769030806) := by decide +kernel
private lemma r6_b2_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 164579820 258046918656 inner2Rg2 r6FreqC0).hi ≤ (-18136068456407210576979430428058350024657289844872) := by decide +kernel
private lemma r6_b2_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 164579820 258046918656 inner2Rg3 r6FreqC0).hi ≤ (18990008535715606329531573560914967938437524278629) := by decide +kernel
private lemma r6_b2_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 164579820 258046918656 inner2Rg4 r6FreqC0).hi ≤ (-7394109667048847517571036629865039518012888528025) := by decide +kernel
private lemma r6_b2_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 164579820 258046918656 inner2Rg5 r6FreqC0).hi ≤ (-47742002954450706049892386357475172347095039240484) := by decide +kernel
private lemma r6_b2_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 164579820 258046918656 inner2Rg6 r6FreqC0).hi ≤ (57286582938758846596725957295437205228612339013226) := by decide +kernel
private lemma r6_b2_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 164579820 258046918656 inner2Rg0 r6FreqC1).hi ≤ (2014199150246759951485562051953144468) := by decide +kernel
private lemma r6_b2_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 164579820 258046918656 inner2Rg1 r6FreqC1).hi ≤ (1826724421995899095779165754451761812594) := by decide +kernel
private lemma r6_b2_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 164579820 258046918656 inner2Rg2 r6FreqC1).hi ≤ (19040787996638145071552238896828431953574) := by decide +kernel
private lemma r6_b2_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 164579820 258046918656 inner2Rg3 r6FreqC1).hi ≤ (46851543931295857930089395227379195735140) := by decide +kernel
private lemma r6_b2_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 164579820 258046918656 inner2Rg4 r6FreqC1).hi ≤ (43770547747701212466944700199596740027982) := by decide +kernel
private lemma r6_b2_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 164579820 258046918656 inner2Rg5 r6FreqC1).hi ≤ (88191205597655428213797574455794501829270) := by decide +kernel
private lemma r6_b2_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 164579820 258046918656 inner2Rg6 r6FreqC1).hi ≤ (139378844297542701465306021657198916431842) := by decide +kernel
private lemma r6_b2_g0_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 164579820 258046918656 inner2Rg0 r6FreqC2).hi ≤ (438857623997379004490148715185769796) := by decide +kernel
private lemma r6_b2_g1_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 164579820 258046918656 inner2Rg1 r6FreqC2).hi ≤ (371798645564763316650987868964389247292) := by decide +kernel
private lemma r6_b2_g2_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 164579820 258046918656 inner2Rg2 r6FreqC2).hi ≤ (3874682020999478157488113097884721230400) := by decide +kernel
private lemma r6_b2_g3_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 164579820 258046918656 inner2Rg3 r6FreqC2).hi ≤ (9534109786116529728006203674434163292772) := by decide +kernel
private lemma r6_b2_g4_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 164579820 258046918656 inner2Rg4 r6FreqC2).hi ≤ (8906500556568620380143073084867244852636) := by decide +kernel
private lemma r6_b2_g5_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 164579820 258046918656 inner2Rg5 r6FreqC2).hi ≤ (17946557785383480450966980116790786032044) := by decide +kernel
private lemma r6_b2_g6_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16 164579820 258046918656 inner2Rg6 r6FreqC2).hi ≤ (28364888145507382282094169971923020812444) := by decide +kernel
private lemma r6_blk_2 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 2 inner2RadBlkDef) 11008 16 164579820 258046918656 r6FreqG).hi ≤ 1540193927642079288195480832552436878141737140224 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_2 _ _ _ _ _ inner2RData_eq_2, r6FreqG_chunks]
  simp only [r6_fast_append]
  have hc0 := r6_rows_chunk_hi (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 r6FreqC0 (3670263989344489643800852390178624858797676523) (-1467927754664803961951707238608955346885769030806) (-18136068456407210576979430428058350024657289844872) (18990008535715606329531573560914967938437524278629) (-7394109667048847517571036629865039518012888528025) (-47742002954450706049892386357475172347095039240484) (57286582938758846596725957295437205228612339013226) r6_b2_g0_c0 r6_b2_g1_c0 r6_b2_g2_c0 r6_b2_g3_c0 r6_b2_g4_c0 r6_b2_g5_c0 r6_b2_g6_c0
  have hc1 := r6_rows_chunk_hi (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 r6FreqC1 (2014199150246759951485562051953144468) (1826724421995899095779165754451761812594) (19040787996638145071552238896828431953574) (46851543931295857930089395227379195735140) (43770547747701212466944700199596740027982) (88191205597655428213797574455794501829270) (139378844297542701465306021657198916431842) r6_b2_g0_c1 r6_b2_g1_c1 r6_b2_g2_c1 r6_b2_g3_c1 r6_b2_g4_c1 r6_b2_g5_c1 r6_b2_g6_c1
  have hc2 := r6_rows_chunk_hi (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 r6FreqC2 (438857623997379004490148715185769796) (371798645564763316650987868964389247292) (3874682020999478157488113097884721230400) (9534109786116529728006203674434163292772) (8906500556568620380143073084867244852636) (17946557785383480450966980116790786032044) (28364888145507382282094169971923020812444) r6_b2_g0_c2 r6_b2_g1_c2 r6_b2_g2_c2 r6_b2_g3_c2 r6_b2_g4_c2 r6_b2_g5_c2 r6_b2_g6_c2
  omega

private lemma r6_b3_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 164579820 258046918656 inner2Rg0 r6FreqC0).hi ≤ (2367832463234940931538096307239666959959813432) := by decide +kernel
private lemma r6_b3_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 164579820 258046918656 inner2Rg1 r6FreqC0).hi ≤ (-481506146295432818362893802896854542649689402214) := by decide +kernel
private lemma r6_b3_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 164579820 258046918656 inner2Rg2 r6FreqC0).hi ≤ (-5595163164906674823722075003930782486322569383222) := by decide +kernel
private lemma r6_b3_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 164579820 258046918656 inner2Rg3 r6FreqC0).hi ≤ (5894764393772210876834044952047326494205718750406) := by decide +kernel
private lemma r6_b3_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 164579820 258046918656 inner2Rg4 r6FreqC0).hi ≤ (-2137218932960783513654354786079284071970955387628) := by decide +kernel
private lemma r6_b3_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 164579820 258046918656 inner2Rg5 r6FreqC0).hi ≤ (-15287312004313308302982983195837958113269806569545) := by decide +kernel
private lemma r6_b3_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 164579820 258046918656 inner2Rg6 r6FreqC0).hi ≤ (18087534888802283503933768857180190797931561268495) := by decide +kernel
private lemma r6_b3_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 164579820 258046918656 inner2Rg0 r6FreqC1).hi ≤ (1365042170987536853263679579507553880) := by decide +kernel
private lemma r6_b3_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 164579820 258046918656 inner2Rg1 r6FreqC1).hi ≤ (646276173623819437419323803894020040552) := by decide +kernel
private lemma r6_b3_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 164579820 258046918656 inner2Rg2 r6FreqC1).hi ≤ (6384038436790507353858213804312297584016) := by decide +kernel
private lemma r6_b3_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 164579820 258046918656 inner2Rg3 r6FreqC1).hi ≤ (15748415212877659880247491444732697398828) := by decide +kernel
private lemma r6_b3_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 164579820 258046918656 inner2Rg4 r6FreqC1).hi ≤ (14289395687277328124253915116030496408878) := by decide +kernel
private lemma r6_b3_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 164579820 258046918656 inner2Rg5 r6FreqC1).hi ≤ (29746670172762982475775013523324464113852) := by decide +kernel
private lemma r6_b3_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 164579820 258046918656 inner2Rg6 r6FreqC1).hi ≤ (47867729099629350708213042294812191168876) := by decide +kernel
private lemma r6_b3_g0_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 164579820 258046918656 inner2Rg0 r6FreqC2).hi ≤ (333955457718034804815505881442915466) := by decide +kernel
private lemma r6_b3_g1_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 164579820 258046918656 inner2Rg1 r6FreqC2).hi ≤ (158069098849170396446330334946952003382) := by decide +kernel
private lemma r6_b3_g2_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 164579820 258046918656 inner2Rg2 r6FreqC2).hi ≤ (1561580112062709043367979259098534421818) := by decide +kernel
private lemma r6_b3_g3_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 164579820 258046918656 inner2Rg3 r6FreqC2).hi ≤ (3852156013633361978893097758602619427588) := by decide +kernel
private lemma r6_b3_g4_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 164579820 258046918656 inner2Rg4 r6FreqC2).hi ≤ (3495456398426431968304475397160329205992) := by decide +kernel
private lemma r6_b3_g5_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 164579820 258046918656 inner2Rg5 r6FreqC2).hi ≤ (7276171953170895441742313353557426960650) := by decide +kernel
private lemma r6_b3_g6_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16 164579820 258046918656 inner2Rg6 r6FreqC2).hi ≤ (11708396644029627181946352751930791161504) := by decide +kernel
private lemma r6_blk_3 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 3 inner2RadBlkDef) 11008 16 164579820 258046918656 r6FreqG).hi ≤ 483478405832704812072452127758788282974818271232 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_3 _ _ _ _ _ inner2RData_eq_3, r6FreqG_chunks]
  simp only [r6_fast_append]
  have hc0 := r6_rows_chunk_hi (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 r6FreqC0 (2367832463234940931538096307239666959959813432) (-481506146295432818362893802896854542649689402214) (-5595163164906674823722075003930782486322569383222) (5894764393772210876834044952047326494205718750406) (-2137218932960783513654354786079284071970955387628) (-15287312004313308302982983195837958113269806569545) (18087534888802283503933768857180190797931561268495) r6_b3_g0_c0 r6_b3_g1_c0 r6_b3_g2_c0 r6_b3_g3_c0 r6_b3_g4_c0 r6_b3_g5_c0 r6_b3_g6_c0
  have hc1 := r6_rows_chunk_hi (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 r6FreqC1 (1365042170987536853263679579507553880) (646276173623819437419323803894020040552) (6384038436790507353858213804312297584016) (15748415212877659880247491444732697398828) (14289395687277328124253915116030496408878) (29746670172762982475775013523324464113852) (47867729099629350708213042294812191168876) r6_b3_g0_c1 r6_b3_g1_c1 r6_b3_g2_c1 r6_b3_g3_c1 r6_b3_g4_c1 r6_b3_g5_c1 r6_b3_g6_c1
  have hc2 := r6_rows_chunk_hi (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 r6FreqC2 (333955457718034804815505881442915466) (158069098849170396446330334946952003382) (1561580112062709043367979259098534421818) (3852156013633361978893097758602619427588) (3495456398426431968304475397160329205992) (7276171953170895441742313353557426960650) (11708396644029627181946352751930791161504) r6_b3_g0_c2 r6_b3_g1_c2 r6_b3_g2_c2 r6_b3_g3_c2 r6_b3_g4_c2 r6_b3_g5_c2 r6_b3_g6_c2
  omega

private lemma r6_b4_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 164579820 258046918656 inner2Rg0 r6FreqC0).hi ≤ (4635081387742356609485432192628414558615109089) := by decide +kernel
private lemma r6_b4_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 164579820 258046918656 inner2Rg1 r6FreqC0).hi ≤ (-758694601690577386442749622628182486933890268965) := by decide +kernel
private lemma r6_b4_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 164579820 258046918656 inner2Rg2 r6FreqC0).hi ≤ (-8539114541454660663804019613156220138038521247644) := by decide +kernel
private lemma r6_b4_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 164579820 258046918656 inner2Rg3 r6FreqC0).hi ≤ (9026072453080425936857602550230832041161771130924) := by decide +kernel
private lemma r6_b4_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 164579820 258046918656 inner2Rg4 r6FreqC0).hi ≤ (-3145688531997014794723446030424671019646994472497) := by decide +kernel
private lemma r6_b4_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 164579820 258046918656 inner2Rg5 r6FreqC0).hi ≤ (-23804810248677368393474567540351372615610786999941) := by decide +kernel
private lemma r6_b4_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 164579820 258046918656 inner2Rg6 r6FreqC0).hi ≤ (27962397687025102138141348398140422005457449966098) := by decide +kernel
private lemma r6_b4_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 164579820 258046918656 inner2Rg0 r6FreqC1).hi ≤ (2485655071297336292865995585243315850) := by decide +kernel
private lemma r6_b4_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 164579820 258046918656 inner2Rg1 r6FreqC1).hi ≤ (944708495931711987333700540510121242134) := by decide +kernel
private lemma r6_b4_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 164579820 258046918656 inner2Rg2 r6FreqC1).hi ≤ (9077353181136984323733110954333526870922) := by decide +kernel
private lemma r6_b4_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 164579820 258046918656 inner2Rg3 r6FreqC1).hi ≤ (22421292546732531305486606200349668722012) := by decide +kernel
private lemma r6_b4_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 164579820 258046918656 inner2Rg4 r6FreqC1).hi ≤ (20014061730767281849707895363777343532382) := by decide +kernel
private lemma r6_b4_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 164579820 258046918656 inner2Rg5 r6FreqC1).hi ≤ (42438403462722634744656741526622064252846) := by decide +kernel
private lemma r6_b4_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 164579820 258046918656 inner2Rg6 r6FreqC1).hi ≤ (68938084610011264554451065338730378333348) := by decide +kernel
private lemma r6_b4_g0_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 164579820 258046918656 inner2Rg0 r6FreqC2).hi ≤ (615440136850105292401264764130106538) := by decide +kernel
private lemma r6_b4_g1_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 164579820 258046918656 inner2Rg1 r6FreqC2).hi ≤ (233389794932987163300524458365502545896) := by decide +kernel
private lemma r6_b4_g2_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 164579820 258046918656 inner2Rg2 r6FreqC2).hi ≤ (2241849989285144197241936588955008089810) := by decide +kernel
private lemma r6_b4_g3_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 164579820 258046918656 inner2Rg3 r6FreqC2).hi ≤ (5537507678473661613148721635641620915076) := by decide +kernel
private lemma r6_b4_g4_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 164579820 258046918656 inner2Rg4 r6FreqC2).hi ≤ (4942036594028370211137242245854385515934) := by decide +kernel
private lemma r6_b4_g5_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 164579820 258046918656 inner2Rg5 r6FreqC2).hi ≤ (10481496962210118923475353185882770376204) := by decide +kernel
private lemma r6_b4_g6_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16 164579820 258046918656 inner2Rg6 r6FreqC2).hi ≤ (17028262912881789919429071834647358697722) := by decide +kernel
private lemma r6_blk_4 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 4 inner2RadBlkDef) 11008 16 164579820 258046918656 r6FreqG).hi ≤ 744814092606690743150589882544811477394916376576 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_4 _ _ _ _ _ inner2RData_eq_4, r6FreqG_chunks]
  simp only [r6_fast_append]
  have hc0 := r6_rows_chunk_hi (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 r6FreqC0 (4635081387742356609485432192628414558615109089) (-758694601690577386442749622628182486933890268965) (-8539114541454660663804019613156220138038521247644) (9026072453080425936857602550230832041161771130924) (-3145688531997014794723446030424671019646994472497) (-23804810248677368393474567540351372615610786999941) (27962397687025102138141348398140422005457449966098) r6_b4_g0_c0 r6_b4_g1_c0 r6_b4_g2_c0 r6_b4_g3_c0 r6_b4_g4_c0 r6_b4_g5_c0 r6_b4_g6_c0
  have hc1 := r6_rows_chunk_hi (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 r6FreqC1 (2485655071297336292865995585243315850) (944708495931711987333700540510121242134) (9077353181136984323733110954333526870922) (22421292546732531305486606200349668722012) (20014061730767281849707895363777343532382) (42438403462722634744656741526622064252846) (68938084610011264554451065338730378333348) r6_b4_g0_c1 r6_b4_g1_c1 r6_b4_g2_c1 r6_b4_g3_c1 r6_b4_g4_c1 r6_b4_g5_c1 r6_b4_g6_c1
  have hc2 := r6_rows_chunk_hi (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 r6FreqC2 (615440136850105292401264764130106538) (233389794932987163300524458365502545896) (2241849989285144197241936588955008089810) (5537507678473661613148721635641620915076) (4942036594028370211137242245854385515934) (10481496962210118923475353185882770376204) (17028262912881789919429071834647358697722) r6_b4_g0_c2 r6_b4_g1_c2 r6_b4_g2_c2 r6_b4_g3_c2 r6_b4_g4_c2 r6_b4_g5_c2 r6_b4_g6_c2
  omega

private lemma r6_b5_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 164579820 258046918656 inner2Rg0 r6FreqC0).hi ≤ (21466474567060985077124011706652619298140113358) := by decide +kernel
private lemma r6_b5_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 164579820 258046918656 inner2Rg1 r6FreqC0).hi ≤ (-2515109079189912626232674345406075521756148648820) := by decide +kernel
private lemma r6_b5_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 164579820 258046918656 inner2Rg2 r6FreqC0).hi ≤ (-26422401635224478255130473467936254023604011963734) := by decide +kernel
private lemma r6_b5_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 164579820 258046918656 inner2Rg3 r6FreqC0).hi ≤ (28134951036821800396105762977269505419446103327099) := by decide +kernel
private lemma r6_b5_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 164579820 258046918656 inner2Rg4 r6FreqC0).hi ≤ (-8947821356135719955850374336816146205818321075797) := by decide +kernel
private lemma r6_b5_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 164579820 258046918656 inner2Rg5 r6FreqC0).hi ≤ (-77049188454435052411483421690757338873866740644290) := by decide +kernel
private lemma r6_b5_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 164579820 258046918656 inner2Rg6 r6FreqC0).hi ≤ (89131765663574809111001242245983571309134412391183) := by decide +kernel
private lemma r6_b5_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 164579820 258046918656 inner2Rg0 r6FreqC1).hi ≤ (8818981025845434273067210034052853824) := by decide +kernel
private lemma r6_b5_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 164579820 258046918656 inner2Rg1 r6FreqC1).hi ≤ (2373309986709913234906448474088104918766) := by decide +kernel
private lemma r6_b5_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 164579820 258046918656 inner2Rg2 r6FreqC1).hi ≤ (21483167446344137477982517850458306950494) := by decide +kernel
private lemma r6_b5_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 164579820 258046918656 inner2Rg3 r6FreqC1).hi ≤ (53209035283120860252647942613511905460748) := by decide +kernel
private lemma r6_b5_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 164579820 258046918656 inner2Rg4 r6FreqC1).hi ≤ (45701831716520665128814410733125003648670) := by decide +kernel
private lemma r6_b5_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 164579820 258046918656 inner2Rg5 r6FreqC1).hi ≤ (101233180480049781276101437881572928789786) := by decide +kernel
private lemma r6_b5_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 164579820 258046918656 inner2Rg6 r6FreqC1).hi ≤ (167877138435418384674114833836057439568838) := by decide +kernel
private lemma r6_b5_g0_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 164579820 258046918656 inner2Rg0 r6FreqC2).hi ≤ (1818464723778174381402517148567095646) := by decide +kernel
private lemma r6_b5_g1_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 164579820 258046918656 inner2Rg1 r6FreqC2).hi ≤ (494559081162314544604337472777991727530) := by decide +kernel
private lemma r6_b5_g2_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 164579820 258046918656 inner2Rg2 r6FreqC2).hi ≤ (4486568973170427219044595838912381773414) := by decide +kernel
private lemma r6_b5_g3_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 164579820 258046918656 inner2Rg3 r6FreqC2).hi ≤ (11111256553123349172621500843563651286802) := by decide +kernel
private lemma r6_b5_g4_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 164579820 258046918656 inner2Rg4 r6FreqC2).hi ≤ (9557475707404793072434711179474331922504) := by decide +kernel
private lemma r6_b5_g5_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 164579820 258046918656 inner2Rg5 r6FreqC2).hi ≤ (21135124330853164286657112036306850450300) := by decide +kernel
private lemma r6_b5_g6_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16 164579820 258046918656 inner2Rg6 r6FreqC2).hi ≤ (35022423656402695898475231978838449538436) := by decide +kernel
private lemma r6_blk_5 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 5 inner2RadBlkDef) 11008 16 164579820 258046918656 r6FreqG).hi ≤ 2353709663595591683978439759283663654029080133632 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_5 _ _ _ _ _ inner2RData_eq_5, r6FreqG_chunks]
  simp only [r6_fast_append]
  have hc0 := r6_rows_chunk_hi (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 r6FreqC0 (21466474567060985077124011706652619298140113358) (-2515109079189912626232674345406075521756148648820) (-26422401635224478255130473467936254023604011963734) (28134951036821800396105762977269505419446103327099) (-8947821356135719955850374336816146205818321075797) (-77049188454435052411483421690757338873866740644290) (89131765663574809111001242245983571309134412391183) r6_b5_g0_c0 r6_b5_g1_c0 r6_b5_g2_c0 r6_b5_g3_c0 r6_b5_g4_c0 r6_b5_g5_c0 r6_b5_g6_c0
  have hc1 := r6_rows_chunk_hi (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 r6FreqC1 (8818981025845434273067210034052853824) (2373309986709913234906448474088104918766) (21483167446344137477982517850458306950494) (53209035283120860252647942613511905460748) (45701831716520665128814410733125003648670) (101233180480049781276101437881572928789786) (167877138435418384674114833836057439568838) r6_b5_g0_c1 r6_b5_g1_c1 r6_b5_g2_c1 r6_b5_g3_c1 r6_b5_g4_c1 r6_b5_g5_c1 r6_b5_g6_c1
  have hc2 := r6_rows_chunk_hi (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 r6FreqC2 (1818464723778174381402517148567095646) (494559081162314544604337472777991727530) (4486568973170427219044595838912381773414) (11111256553123349172621500843563651286802) (9557475707404793072434711179474331922504) (21135124330853164286657112036306850450300) (35022423656402695898475231978838449538436) r6_b5_g0_c2 r6_b5_g1_c2 r6_b5_g2_c2 r6_b5_g3_c2 r6_b5_g4_c2 r6_b5_g5_c2 r6_b5_g6_c2
  omega

private lemma r6_b6_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 164579820 258046918656 inner2Rg0 r6FreqC0).hi ≤ (54550478869343928702505941957401702890288312849) := by decide +kernel
private lemma r6_b6_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 164579820 258046918656 inner2Rg1 r6FreqC0).hi ≤ (-4537203137812283986956474338743654985223859724494) := by decide +kernel
private lemma r6_b6_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 164579820 258046918656 inner2Rg2 r6FreqC0).hi ≤ (-42703146919816157146910125248106118291702184410477) := by decide +kernel
private lemma r6_b6_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 164579820 258046918656 inner2Rg3 r6FreqC0).hi ≤ (46035834555457298742573371715556632022792651199267) := by decide +kernel
private lemma r6_b6_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 164579820 258046918656 inner2Rg4 r6FreqC0).hi ≤ (-12389346255907917465822094037854584264701198382771) := by decide +kernel
private lemma r6_b6_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 164579820 258046918656 inner2Rg5 r6FreqC0).hi ≤ (-134333813308917009894714171230720387794610920104272) := by decide +kernel
private lemma r6_b6_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 164579820 258046918656 inner2Rg6 r6FreqC0).hi ≤ (151816479000444422153336724617027320821044216370511) := by decide +kernel
private lemma r6_b6_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 164579820 258046918656 inner2Rg0 r6FreqC1).hi ≤ (16945478242277622345134851062936096058) := by decide +kernel
private lemma r6_b6_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 164579820 258046918656 inner2Rg1 r6FreqC1).hi ≤ (3188798743544951041896778047650372752424) := by decide +kernel
private lemma r6_b6_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 164579820 258046918656 inner2Rg2 r6FreqC1).hi ≤ (26245487115599974262007663963220645996858) := by decide +kernel
private lemma r6_b6_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 164579820 258046918656 inner2Rg3 r6FreqC1).hi ≤ (65281259735736897656286688498173751955002) := by decide +kernel
private lemma r6_b6_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 164579820 258046918656 inner2Rg4 r6FreqC1).hi ≤ (52144168921766916836219605847244990463462) := by decide +kernel
private lemma r6_b6_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 164579820 258046918656 inner2Rg5 r6FreqC1).hi ≤ (125473905312982510162317695606579818674620) := by decide +kernel
private lemma r6_b6_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 164579820 258046918656 inner2Rg6 r6FreqC1).hi ≤ (215241796594024927380204504784624734551164) := by decide +kernel
private lemma r6_b6_g0_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 164579820 258046918656 inner2Rg0 r6FreqC2).hi ≤ (3058876049437219474365602392657615506) := by decide +kernel
private lemma r6_b6_g1_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 164579820 258046918656 inner2Rg1 r6FreqC2).hi ≤ (581495174586506410080663550901206846644) := by decide +kernel
private lemma r6_b6_g2_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 164579820 258046918656 inner2Rg2 r6FreqC2).hi ≤ (4805336297583642308887634325700400597570) := by decide +kernel
private lemma r6_b6_g3_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 164579820 258046918656 inner2Rg3 r6FreqC2).hi ≤ (11950494458591856594112914934149058576290) := by decide +kernel
private lemma r6_b6_g4_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 164579820 258046918656 inner2Rg4 r6FreqC2).hi ≤ (9582117652810796259572085084215231217780) := by decide +kernel
private lemma r6_b6_g5_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 164579820 258046918656 inner2Rg5 r6FreqC2).hi ≤ (22957525598636330031334880445598771403698) := by decide +kernel
private lemma r6_b6_g6_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16 164579820 258046918656 inner2Rg6 r6FreqC2).hi ≤ (39324028131290574946953088825245002957282) := by decide +kernel
private lemma r6_blk_6 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 6 inner2RadBlkDef) 11008 16 164579820 258046918656 r6FreqG).hi ≤ 3943419762071701417233047148420542257594290405376 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_6 _ _ _ _ _ inner2RData_eq_6, r6FreqG_chunks]
  simp only [r6_fast_append]
  have hc0 := r6_rows_chunk_hi (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 r6FreqC0 (54550478869343928702505941957401702890288312849) (-4537203137812283986956474338743654985223859724494) (-42703146919816157146910125248106118291702184410477) (46035834555457298742573371715556632022792651199267) (-12389346255907917465822094037854584264701198382771) (-134333813308917009894714171230720387794610920104272) (151816479000444422153336724617027320821044216370511) r6_b6_g0_c0 r6_b6_g1_c0 r6_b6_g2_c0 r6_b6_g3_c0 r6_b6_g4_c0 r6_b6_g5_c0 r6_b6_g6_c0
  have hc1 := r6_rows_chunk_hi (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 r6FreqC1 (16945478242277622345134851062936096058) (3188798743544951041896778047650372752424) (26245487115599974262007663963220645996858) (65281259735736897656286688498173751955002) (52144168921766916836219605847244990463462) (125473905312982510162317695606579818674620) (215241796594024927380204504784624734551164) r6_b6_g0_c1 r6_b6_g1_c1 r6_b6_g2_c1 r6_b6_g3_c1 r6_b6_g4_c1 r6_b6_g5_c1 r6_b6_g6_c1
  have hc2 := r6_rows_chunk_hi (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 r6FreqC2 (3058876049437219474365602392657615506) (581495174586506410080663550901206846644) (4805336297583642308887634325700400597570) (11950494458591856594112914934149058576290) (9582117652810796259572085084215231217780) (22957525598636330031334880445598771403698) (39324028131290574946953088825245002957282) r6_b6_g0_c2 r6_b6_g1_c2 r6_b6_g2_c2 r6_b6_g3_c2 r6_b6_g4_c2 r6_b6_g5_c2 r6_b6_g6_c2
  omega

private lemma r6_b7_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 164579820 258046918656 inner2Rg0 r6FreqC0).hi ≤ (45654315947683122929332514626878710788786838746) := by decide +kernel
private lemma r6_b7_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 164579820 258046918656 inner2Rg1 r6FreqC0).hi ≤ (-3138821050939246543874165911283681347444983086036) := by decide +kernel
private lemma r6_b7_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 164579820 258046918656 inner2Rg2 r6FreqC0).hi ≤ (-27016228511475883779764140139814768946287681398606) := by decide +kernel
private lemma r6_b7_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 164579820 258046918656 inner2Rg3 r6FreqC0).hi ≤ (29435218621682769600044209215076892747134654213760) := by decide +kernel
private lemma r6_b7_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 164579820 258046918656 inner2Rg4 r6FreqC0).hi ≤ (-6754512306730306712374727169067658988770129777273) := by decide +kernel
private lemma r6_b7_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 164579820 258046918656 inner2Rg5 r6FreqC0).hi ≤ (-90689576796317803259273481298468596884004891995935) := by decide +kernel
private lemma r6_b7_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 164579820 258046918656 inner2Rg6 r6FreqC0).hi ≤ (100692954803801366070870204088858294657626460870026) := by decide +kernel
private lemma r6_b7_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 164579820 258046918656 inner2Rg0 r6FreqC1).hi ≤ (15207358885075088150683727638839341314) := by decide +kernel
private lemma r6_b7_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 164579820 258046918656 inner2Rg1 r6FreqC1).hi ≤ (2351322083830253808961907516191655168196) := by decide +kernel
private lemma r6_b7_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 164579820 258046918656 inner2Rg2 r6FreqC1).hi ≤ (17922723742462340828650081933510399345472) := by decide +kernel
private lemma r6_b7_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 164579820 258046918656 inner2Rg3 r6FreqC1).hi ≤ (44726788395010977041985669414121914031242) := by decide +kernel
private lemma r6_b7_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 164579820 258046918656 inner2Rg4 r6FreqC1).hi ≤ (33260221203115152667556015450941644639818) := by decide +kernel
private lemma r6_b7_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 164579820 258046918656 inner2Rg5 r6FreqC1).hi ≤ (86850064377987766496466939320075380164714) := by decide +kernel
private lemma r6_b7_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 164579820 258046918656 inner2Rg6 r6FreqC1).hi ≤ (153194810906362259736499845734269930451412) := by decide +kernel
private lemma r6_b7_g0_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 164579820 258046918656 inner2Rg0 r6FreqC2).hi ≤ (3612745503865288389109807806009014206) := by decide +kernel
private lemma r6_b7_g1_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 164579820 258046918656 inner2Rg1 r6FreqC2).hi ≤ (558405488354941738460299372852285574848) := by decide +kernel
private lemma r6_b7_g2_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 164579820 258046918656 inner2Rg2 r6FreqC2).hi ≤ (4256456509547274977827637630369140580494) := by decide +kernel
private lemma r6_b7_g3_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 164579820 258046918656 inner2Rg3 r6FreqC2).hi ≤ (10622131083337565567477612446214393973590) := by decide +kernel
private lemma r6_b7_g4_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 164579820 258046918656 inner2Rg4 r6FreqC2).hi ≤ (7899190981443818231863028748302843787866) := by decide +kernel
private lemma r6_b7_g5_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 164579820 258046918656 inner2Rg5 r6FreqC2).hi ≤ (20625839102207358565422005761508251591026) := by decide +kernel
private lemma r6_b7_g6_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16 164579820 258046918656 inner2Rg6 r6FreqC2).hi ≤ (36381824596860113563224799480149593640924) := by decide +kernel
private lemma r6_blk_7 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 7 inner2RadBlkDef) 11008 16 164579820 258046918656 r6FreqG).hi ≤ 2574726010075134657703385690736454709021862002688 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_7 _ _ _ _ _ inner2RData_eq_7, r6FreqG_chunks]
  simp only [r6_fast_append]
  have hc0 := r6_rows_chunk_hi (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 r6FreqC0 (45654315947683122929332514626878710788786838746) (-3138821050939246543874165911283681347444983086036) (-27016228511475883779764140139814768946287681398606) (29435218621682769600044209215076892747134654213760) (-6754512306730306712374727169067658988770129777273) (-90689576796317803259273481298468596884004891995935) (100692954803801366070870204088858294657626460870026) r6_b7_g0_c0 r6_b7_g1_c0 r6_b7_g2_c0 r6_b7_g3_c0 r6_b7_g4_c0 r6_b7_g5_c0 r6_b7_g6_c0
  have hc1 := r6_rows_chunk_hi (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 r6FreqC1 (15207358885075088150683727638839341314) (2351322083830253808961907516191655168196) (17922723742462340828650081933510399345472) (44726788395010977041985669414121914031242) (33260221203115152667556015450941644639818) (86850064377987766496466939320075380164714) (153194810906362259736499845734269930451412) r6_b7_g0_c1 r6_b7_g1_c1 r6_b7_g2_c1 r6_b7_g3_c1 r6_b7_g4_c1 r6_b7_g5_c1 r6_b7_g6_c1
  have hc2 := r6_rows_chunk_hi (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 r6FreqC2 (3612745503865288389109807806009014206) (558405488354941738460299372852285574848) (4256456509547274977827637630369140580494) (10622131083337565567477612446214393973590) (7899190981443818231863028748302843787866) (20625839102207358565422005761508251591026) (36381824596860113563224799480149593640924) r6_b7_g0_c2 r6_b7_g1_c2 r6_b7_g2_c2 r6_b7_g3_c2 r6_b7_g4_c2 r6_b7_g5_c2 r6_b7_g6_c2
  omega

private lemma r6_b8_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 164579820 258046918656 inner2Rg0 r6FreqC0).hi ≤ (44956731696920420969311719297765657002082616690) := by decide +kernel
private lemma r6_b8_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 164579820 258046918656 inner2Rg1 r6FreqC0).hi ≤ (-2816157038372688215551921812075548509041297034898) := by decide +kernel
private lemma r6_b8_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 164579820 258046918656 inner2Rg2 r6FreqC0).hi ≤ (-22944726177660873783411275874884918345829378028161) := by decide +kernel
private lemma r6_b8_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 164579820 258046918656 inner2Rg3 r6FreqC0).hi ≤ (25167907965740983253212888378637474463894688951197) := by decide +kernel
private lemma r6_b8_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 164579820 258046918656 inner2Rg4 r6FreqC0).hi ≤ (-5174893917946075738033844800511093707174637282273) := by decide +kernel
private lemma r6_b8_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 164579820 258046918656 inner2Rg5 r6FreqC0).hi ≤ (-80268590694208162669340719699587374174312707104790) := by decide +kernel
private lemma r6_b8_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 164579820 258046918656 inner2Rg6 r6FreqC0).hi ≤ (88223292139227693647407279732613042433848473267661) := by decide +kernel
private lemma r6_b8_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 164579820 258046918656 inner2Rg0 r6FreqC1).hi ≤ (14421036796101414708375872246841167894) := by decide +kernel
private lemma r6_b8_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 164579820 258046918656 inner2Rg1 r6FreqC1).hi ≤ (2016962511842734333908993503227863312242) := by decide +kernel
private lemma r6_b8_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 164579820 258046918656 inner2Rg2 r6FreqC1).hi ≤ (14661604677285307568469334811281735154936) := by decide +kernel
private lemma r6_b8_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 164579820 258046918656 inner2Rg3 r6FreqC1).hi ≤ (36659503278109190813150984537209916699626) := by decide +kernel
private lemma r6_b8_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 164579820 258046918656 inner2Rg4 r6FreqC1).hi ≤ (25901835196958117364911126010766154695452) := by decide +kernel
private lemma r6_b8_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 164579820 258046918656 inner2Rg5 r6FreqC1).hi ≤ (71708512532355964319737995171805431463432) := by decide +kernel
private lemma r6_b8_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 164579820 258046918656 inner2Rg6 r6FreqC1).hi ≤ (128722507520193992859425563524353256571924) := by decide +kernel
private lemma r6_b8_g0_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 164579820 258046918656 inner2Rg0 r6FreqC2).hi ≤ (3470838283475003208382880042549825924) := by decide +kernel
private lemma r6_b8_g1_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 164579820 258046918656 inner2Rg1 r6FreqC2).hi ≤ (485357561979453478175695933460679981204) := by decide +kernel
private lemma r6_b8_g2_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 164579820 258046918656 inner2Rg2 r6FreqC2).hi ≤ (3527831948825867584175744803801850640936) := by decide +kernel
private lemma r6_b8_g3_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 164579820 258046918656 inner2Rg3 r6FreqC2).hi ≤ (8820933286192836725566918357813070828484) := by decide +kernel
private lemma r6_b8_g4_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 164579820 258046918656 inner2Rg4 r6FreqC2).hi ≤ (6231836865284876616046882091568679637698) := by decide +kernel
private lemma r6_b8_g5_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 164579820 258046918656 inner2Rg5 r6FreqC2).hi ≤ (17254586633236325705749633542925865768912) := by decide +kernel
private lemma r6_b8_g6_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16 164579820 258046918656 inner2Rg6 r6FreqC2).hi ≤ (30974356646186868084579971889829791833688) := by decide +kernel
private lemma r6_blk_8 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 8 inner2RadBlkDef) 11008 16 164579820 258046918656 r6FreqG).hi ≤ 2231818380069432268886205444964312107163175616512 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_8 _ _ _ _ _ inner2RData_eq_8, r6FreqG_chunks]
  simp only [r6_fast_append]
  have hc0 := r6_rows_chunk_hi (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 r6FreqC0 (44956731696920420969311719297765657002082616690) (-2816157038372688215551921812075548509041297034898) (-22944726177660873783411275874884918345829378028161) (25167907965740983253212888378637474463894688951197) (-5174893917946075738033844800511093707174637282273) (-80268590694208162669340719699587374174312707104790) (88223292139227693647407279732613042433848473267661) r6_b8_g0_c0 r6_b8_g1_c0 r6_b8_g2_c0 r6_b8_g3_c0 r6_b8_g4_c0 r6_b8_g5_c0 r6_b8_g6_c0
  have hc1 := r6_rows_chunk_hi (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 r6FreqC1 (14421036796101414708375872246841167894) (2016962511842734333908993503227863312242) (14661604677285307568469334811281735154936) (36659503278109190813150984537209916699626) (25901835196958117364911126010766154695452) (71708512532355964319737995171805431463432) (128722507520193992859425563524353256571924) r6_b8_g0_c1 r6_b8_g1_c1 r6_b8_g2_c1 r6_b8_g3_c1 r6_b8_g4_c1 r6_b8_g5_c1 r6_b8_g6_c1
  have hc2 := r6_rows_chunk_hi (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 r6FreqC2 (3470838283475003208382880042549825924) (485357561979453478175695933460679981204) (3527831948825867584175744803801850640936) (8820933286192836725566918357813070828484) (6231836865284876616046882091568679637698) (17254586633236325705749633542925865768912) (30974356646186868084579971889829791833688) r6_b8_g0_c2 r6_b8_g1_c2 r6_b8_g2_c2 r6_b8_g3_c2 r6_b8_g4_c2 r6_b8_g5_c2 r6_b8_g6_c2
  omega

private lemma r6_b9_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 164579820 258046918656 inner2Rg0 r6FreqC0).hi ≤ (128477935527449024819919699948522580013825897164) := by decide +kernel
private lemma r6_b9_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 164579820 258046918656 inner2Rg1 r6FreqC0).hi ≤ (-7238212516225698229379460029742448266179530901568) := by decide +kernel
private lemma r6_b9_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 164579820 258046918656 inner2Rg2 r6FreqC0).hi ≤ (-54723757791752665141274382713607630642045462672008) := by decide +kernel
private lemma r6_b9_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 164579820 258046918656 inner2Rg3 r6FreqC0).hi ≤ (60592454376021665571801844943631115027277576244061) := by decide +kernel
private lemma r6_b9_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 164579820 258046918656 inner2Rg4 r6FreqC0).hi ≤ (-10550798910294709041901015719078610475194657907066) := by decide +kernel
private lemma r6_b9_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 164579820 258046918656 inner2Rg5 r6FreqC0).hi ≤ (-202838962052610873666898302397466535366354179937370) := by decide +kernel
private lemma r6_b9_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 164579820 258046918656 inner2Rg6 r6FreqC0).hi ≤ (220111306283847455744314616445671221913623285002405) := by decide +kernel
private lemma r6_b9_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 164579820 258046918656 inner2Rg0 r6FreqC1).hi ≤ (31939921566259864795820521802396784228) := by decide +kernel
private lemma r6_b9_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 164579820 258046918656 inner2Rg1 r6FreqC1).hi ≤ (3982217438349996240414253478160333745550) := by decide +kernel
private lemma r6_b9_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 164579820 258046918656 inner2Rg2 r6FreqC1).hi ≤ (27166805469526982122414465618163282417426) := by decide +kernel
private lemma r6_b9_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 164579820 258046918656 inner2Rg3 r6FreqC1).hi ≤ (68093606061586375021947667682759403453722) := by decide +kernel
private lemma r6_b9_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 164579820 258046918656 inner2Rg4 r6FreqC1).hi ≤ (44468644916828325022588665048683136455414) := by decide +kernel
private lemma r6_b9_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 164579820 258046918656 inner2Rg5 r6FreqC1).hi ≤ (134684340294184262193987545264918836126216) := by decide +kernel
private lemma r6_b9_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 164579820 258046918656 inner2Rg6 r6FreqC1).hi ≤ (247569457257175541605718046820738780009124) := by decide +kernel
private lemma r6_b9_g0_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 164579820 258046918656 inner2Rg0 r6FreqC2).hi ≤ (6762777322682478305929422686988897898) := by decide +kernel
private lemma r6_b9_g1_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 164579820 258046918656 inner2Rg1 r6FreqC2).hi ≤ (840427587007661150896262979447392352690) := by decide +kernel
private lemma r6_b9_g2_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 164579820 258046918656 inner2Rg2 r6FreqC2).hi ≤ (5725073059275066324433924831318282224574) := by decide +kernel
private lemma r6_b9_g3_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 164579820 258046918656 inner2Rg3 r6FreqC2).hi ≤ (14350729682945982381758512667112041515978) := by decide +kernel
private lemma r6_b9_g4_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 164579820 258046918656 inner2Rg4 r6FreqC2).hi ≤ (9352622862534219032616925528975892314720) := by decide +kernel
private lemma r6_b9_g5_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 164579820 258046918656 inner2Rg5 r6FreqC2).hi ≤ (28392718501665683725907168923252199715696) := by decide +kernel
private lemma r6_b9_g6_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16 164579820 258046918656 inner2Rg6 r6FreqC2).hi ≤ (52220297586658394197097485675026838683618) := by decide +kernel
private lemma r6_blk_9 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 9 inner2RadBlkDef) 11008 16 164579820 258046918656 r6FreqG).hi ≤ 5480571592770434480580037675959873922233138151424 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_9 _ _ _ _ _ inner2RData_eq_9, r6FreqG_chunks]
  simp only [r6_fast_append]
  have hc0 := r6_rows_chunk_hi (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 r6FreqC0 (128477935527449024819919699948522580013825897164) (-7238212516225698229379460029742448266179530901568) (-54723757791752665141274382713607630642045462672008) (60592454376021665571801844943631115027277576244061) (-10550798910294709041901015719078610475194657907066) (-202838962052610873666898302397466535366354179937370) (220111306283847455744314616445671221913623285002405) r6_b9_g0_c0 r6_b9_g1_c0 r6_b9_g2_c0 r6_b9_g3_c0 r6_b9_g4_c0 r6_b9_g5_c0 r6_b9_g6_c0
  have hc1 := r6_rows_chunk_hi (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 r6FreqC1 (31939921566259864795820521802396784228) (3982217438349996240414253478160333745550) (27166805469526982122414465618163282417426) (68093606061586375021947667682759403453722) (44468644916828325022588665048683136455414) (134684340294184262193987545264918836126216) (247569457257175541605718046820738780009124) r6_b9_g0_c1 r6_b9_g1_c1 r6_b9_g2_c1 r6_b9_g3_c1 r6_b9_g4_c1 r6_b9_g5_c1 r6_b9_g6_c1
  have hc2 := r6_rows_chunk_hi (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 r6FreqC2 (6762777322682478305929422686988897898) (840427587007661150896262979447392352690) (5725073059275066324433924831318282224574) (14350729682945982381758512667112041515978) (9352622862534219032616925528975892314720) (28392718501665683725907168923252199715696) (52220297586658394197097485675026838683618) r6_b9_g0_c2 r6_b9_g1_c2 r6_b9_g2_c2 r6_b9_g3_c2 r6_b9_g4_c2 r6_b9_g5_c2 r6_b9_g6_c2
  omega

private lemma r6_b10_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 164579820 258046918656 inner2Rg0 r6FreqC0).hi ≤ (3213074974219954211102131482299881447923864395) := by decide +kernel
private lemma r6_b10_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 164579820 258046918656 inner2Rg1 r6FreqC0).hi ≤ (-170632522921775679631881536554952273659900826068) := by decide +kernel
private lemma r6_b10_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 164579820 258046918656 inner2Rg2 r6FreqC0).hi ≤ (-1228794530883966625001722799779820610939165283338) := by decide +kernel
private lemma r6_b10_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 164579820 258046918656 inner2Rg3 r6FreqC0).hi ≤ (1369154473208782061630437216899634683801234708373) := by decide +kernel
private lemma r6_b10_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 164579820 258046918656 inner2Rg4 r6FreqC0).hi ≤ (-210820513280834383386511992940898583881969292967) := by decide +kernel
private lemma r6_b10_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 164579820 258046918656 inner2Rg5 r6FreqC0).hi ≤ (-4732914624778388116561407369863760903242078005829) := by decide +kernel
private lemma r6_b10_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 164579820 258046918656 inner2Rg6 r6FreqC0).hi ≤ (5096317319634854172741988057331020753607222704459) := by decide +kernel
private lemma r6_b10_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 164579820 258046918656 inner2Rg0 r6FreqC1).hi ≤ (902982692925656597452908872989191812) := by decide +kernel
private lemma r6_b10_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 164579820 258046918656 inner2Rg1 r6FreqC1).hi ≤ (105480927616406964240948938819259589004) := by decide +kernel
private lemma r6_b10_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 164579820 258046918656 inner2Rg2 r6FreqC1).hi ≤ (689857496925032939905446804285019737642) := by decide +kernel
private lemma r6_b10_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 164579820 258046918656 inner2Rg3 r6FreqC1).hi ≤ (1731838088995615606080674074118283010654) := by decide +kernel
private lemma r6_b10_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 164579820 258046918656 inner2Rg4 r6FreqC1).hi ≤ (1064119294231379428457825011228370334688) := by decide +kernel
private lemma r6_b10_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 164579820 258046918656 inner2Rg5 r6FreqC1).hi ≤ (3453474611273162894772011153799126719674) := by decide +kernel
private lemma r6_b10_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 164579820 258046918656 inner2Rg6 r6FreqC1).hi ≤ (6449835185535947524049415089278579066586) := by decide +kernel
private lemma r6_b10_g0_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 164579820 258046918656 inner2Rg0 r6FreqC2).hi ≤ (224188682713989942406452629180339812) := by decide +kernel
private lemma r6_b10_g1_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 164579820 258046918656 inner2Rg1 r6FreqC2).hi ≤ (26188317185334073560893014366925715296) := by decide +kernel
private lemma r6_b10_g2_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 164579820 258046918656 inner2Rg2 r6FreqC2).hi ≤ (171274469031527567512398172257218534054) := by decide +kernel
private lemma r6_b10_g3_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 164579820 258046918656 inner2Rg3 r6FreqC2).hi ≤ (429972364557105928303787407548830854506) := by decide +kernel
private lemma r6_b10_g4_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 164579820 258046918656 inner2Rg4 r6FreqC2).hi ≤ (264193998138672971034007663366320136554) := by decide +kernel
private lemma r6_b10_g5_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 164579820 258046918656 inner2Rg5 r6FreqC2).hi ≤ (857412097588104151622184015575074245102) := by decide +kernel
private lemma r6_b10_g6_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16 164579820 258046918656 inner2Rg6 r6FreqC2).hi ≤ (1601334688990744473141941123393094339114) := by decide +kernel
private lemma r6_blk_10 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 10 inner2RadBlkDef) 11008 16 164579820 258046918656 r6FreqG).hi ≤ 125524047235474436013406823587701275466984849408 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_10 _ _ _ _ _ inner2RData_eq_10, r6FreqG_chunks]
  simp only [r6_fast_append]
  have hc0 := r6_rows_chunk_hi (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 r6FreqC0 (3213074974219954211102131482299881447923864395) (-170632522921775679631881536554952273659900826068) (-1228794530883966625001722799779820610939165283338) (1369154473208782061630437216899634683801234708373) (-210820513280834383386511992940898583881969292967) (-4732914624778388116561407369863760903242078005829) (5096317319634854172741988057331020753607222704459) r6_b10_g0_c0 r6_b10_g1_c0 r6_b10_g2_c0 r6_b10_g3_c0 r6_b10_g4_c0 r6_b10_g5_c0 r6_b10_g6_c0
  have hc1 := r6_rows_chunk_hi (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 r6FreqC1 (902982692925656597452908872989191812) (105480927616406964240948938819259589004) (689857496925032939905446804285019737642) (1731838088995615606080674074118283010654) (1064119294231379428457825011228370334688) (3453474611273162894772011153799126719674) (6449835185535947524049415089278579066586) r6_b10_g0_c1 r6_b10_g1_c1 r6_b10_g2_c1 r6_b10_g3_c1 r6_b10_g4_c1 r6_b10_g5_c1 r6_b10_g6_c1
  have hc2 := r6_rows_chunk_hi (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 r6FreqC2 (224188682713989942406452629180339812) (26188317185334073560893014366925715296) (171274469031527567512398172257218534054) (429972364557105928303787407548830854506) (264193998138672971034007663366320136554) (857412097588104151622184015575074245102) (1601334688990744473141941123393094339114) r6_b10_g0_c2 r6_b10_g1_c2 r6_b10_g2_c2 r6_b10_g3_c2 r6_b10_g4_c2 r6_b10_g5_c2 r6_b10_g6_c2
  omega

private lemma r6_b11_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 164579820 258046918656 inner2Rg0 r6FreqC0).hi ≤ (140709875368845676065893258716503091259987028590) := by decide +kernel
private lemma r6_b11_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 164579820 258046918656 inner2Rg1 r6FreqC0).hi ≤ (-7150769859176593913929408456630057257106934586336) := by decide +kernel
private lemma r6_b11_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 164579820 258046918656 inner2Rg2 r6FreqC0).hi ≤ (-49456135930810310219201424662388665505150415192628) := by decide +kernel
private lemma r6_b11_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 164579820 258046918656 inner2Rg3 r6FreqC0).hi ≤ (55395671352019838777384371695820510259885119134067) := by decide +kernel
private lemma r6_b11_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 164579820 258046918656 inner2Rg4 r6FreqC0).hi ≤ (-7647782146489775743764734280560992707389655699659) := by decide +kernel
private lemma r6_b11_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 164579820 258046918656 inner2Rg5 r6FreqC0).hi ≤ (-196763568511830546039083521757308770652640663186393) := by decide +kernel
private lemma r6_b11_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 164579820 258046918656 inner2Rg6 r6FreqC0).hi ≤ (210620389869106586219982659799838589768441316332949) := by decide +kernel
private lemma r6_b11_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 164579820 258046918656 inner2Rg0 r6FreqC1).hi ≤ (33691477826302475888323482280362395616) := by decide +kernel
private lemma r6_b11_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 164579820 258046918656 inner2Rg1 r6FreqC1).hi ≤ (3751381404514681939701545191555716157398) := by decide +kernel
private lemma r6_b11_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 164579820 258046918656 inner2Rg2 r6FreqC1).hi ≤ (23721721222591361362567979652410131345060) := by decide +kernel
private lemma r6_b11_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 164579820 258046918656 inner2Rg3 r6FreqC1).hi ≤ (59621138024897594750265939709438129951224) := by decide +kernel
private lemma r6_b11_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 164579820 258046918656 inner2Rg4 r6FreqC1).hi ≤ (34701172998972374856334252815830198150498) := by decide +kernel
private lemma r6_b11_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 164579820 258046918656 inner2Rg5 r6FreqC1).hi ≤ (119735880544832152914017831547521343316762) := by decide +kernel
private lemma r6_b11_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 164579820 258046918656 inner2Rg6 r6FreqC1).hi ≤ (226499952673031723710185115340114325159962) := by decide +kernel
private lemma r6_b11_g0_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 164579820 258046918656 inner2Rg0 r6FreqC2).hi ≤ (7314734038156269268279997422917075348) := by decide +kernel
private lemma r6_b11_g1_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 164579820 258046918656 inner2Rg1 r6FreqC2).hi ≤ (814309227249342011540403096100653485454) := by decide +kernel
private lemma r6_b11_g2_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 164579820 258046918656 inner2Rg2 r6FreqC2).hi ≤ (5151669078980438372997171084751710540666) := by decide +kernel
private lemma r6_b11_g3_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 164579820 258046918656 inner2Rg3 r6FreqC2).hi ≤ (12947789937495217165890827245520293144570) := by decide +kernel
private lemma r6_b11_g4_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 164579820 258046918656 inner2Rg4 r6FreqC2).hi ≤ (7542349814667336719140592100903191993278) := by decide +kernel
private lemma r6_b11_g5_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 164579820 258046918656 inner2Rg5 r6FreqC2).hi ≤ (26000252585331064701467249665908663745730) := by decide +kernel
private lemma r6_b11_g6_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16 164579820 258046918656 inner2Rg6 r6FreqC2).hi ≤ (49176717333479284233982846329126990109740) := by decide +kernel
private lemma r6_blk_11 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 11 inner2RadBlkDef) 11008 16 164579820 258046918656 r6FreqG).hi ≤ 5138567544018221653241164026273774286503946485760 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_11 _ _ _ _ _ inner2RData_eq_11, r6FreqG_chunks]
  simp only [r6_fast_append]
  have hc0 := r6_rows_chunk_hi (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 r6FreqC0 (140709875368845676065893258716503091259987028590) (-7150769859176593913929408456630057257106934586336) (-49456135930810310219201424662388665505150415192628) (55395671352019838777384371695820510259885119134067) (-7647782146489775743764734280560992707389655699659) (-196763568511830546039083521757308770652640663186393) (210620389869106586219982659799838589768441316332949) r6_b11_g0_c0 r6_b11_g1_c0 r6_b11_g2_c0 r6_b11_g3_c0 r6_b11_g4_c0 r6_b11_g5_c0 r6_b11_g6_c0
  have hc1 := r6_rows_chunk_hi (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 r6FreqC1 (33691477826302475888323482280362395616) (3751381404514681939701545191555716157398) (23721721222591361362567979652410131345060) (59621138024897594750265939709438129951224) (34701172998972374856334252815830198150498) (119735880544832152914017831547521343316762) (226499952673031723710185115340114325159962) r6_b11_g0_c1 r6_b11_g1_c1 r6_b11_g2_c1 r6_b11_g3_c1 r6_b11_g4_c1 r6_b11_g5_c1 r6_b11_g6_c1
  have hc2 := r6_rows_chunk_hi (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 r6FreqC2 (7314734038156269268279997422917075348) (814309227249342011540403096100653485454) (5151669078980438372997171084751710540666) (12947789937495217165890827245520293144570) (7542349814667336719140592100903191993278) (26000252585331064701467249665908663745730) (49176717333479284233982846329126990109740) r6_b11_g0_c2 r6_b11_g1_c2 r6_b11_g2_c2 r6_b11_g3_c2 r6_b11_g4_c2 r6_b11_g5_c2 r6_b11_g6_c2
  omega

private lemma r6_b12_g0_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 164579820 258046918656 inner2Rg0 r6FreqC0).hi ≤ (29051779088686126320008699801970942934561759365) := by decide +kernel
private lemma r6_b12_g1_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 164579820 258046918656 inner2Rg1 r6FreqC0).hi ≤ (-1413184434251296891125208202408257847226215981425) := by decide +kernel
private lemma r6_b12_g2_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 164579820 258046918656 inner2Rg2 r6FreqC0).hi ≤ (-9352249110290291711623181659410098194591708959889) := by decide +kernel
private lemma r6_b12_g3_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 164579820 258046918656 inner2Rg3 r6FreqC0).hi ≤ (10536801909428921790875130195316476765924696370252) := by decide +kernel
private lemma r6_b12_g4_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 164579820 258046918656 inner2Rg4 r6FreqC0).hi ≤ (-1274581394299304219995208628168653965200189589747) := by decide +kernel
private lemma r6_b12_g5_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 164579820 258046918656 inner2Rg5 r6FreqC0).hi ≤ (-38563065046207037657404554211447142993401402478615) := by decide +kernel
private lemma r6_b12_g6_c0 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 164579820 258046918656 inner2Rg6 r6FreqC0).hi ≤ (41027608768032399932474448870636227752734406709594) := by decide +kernel
private lemma r6_b12_g0_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 164579820 258046918656 inner2Rg0 r6FreqC1).hi ≤ (7331783835385765061579379965356797274) := by decide +kernel
private lemma r6_b12_g1_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 164579820 258046918656 inner2Rg1 r6FreqC1).hi ≤ (776737780828817697816896897817480236238) := by decide +kernel
private lemma r6_b12_g2_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 164579820 258046918656 inner2Rg2 r6FreqC1).hi ≤ (4727321764721727490204880445079920512198) := by decide +kernel
private lemma r6_b12_g3_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 164579820 258046918656 inner2Rg3 r6FreqC1).hi ≤ (11896736253337363938101062589058667734616) := by decide +kernel
private lemma r6_b12_g4_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 164579820 258046918656 inner2Rg4 r6FreqC1).hi ≤ (6464835767519667875438345979550697064424) := by decide +kernel
private lemma r6_b12_g5_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 164579820 258046918656 inner2Rg5 r6FreqC1).hi ≤ (24096057120914413266332760842033140997502) := by decide +kernel
private lemma r6_b12_g6_c1 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 164579820 258046918656 inner2Rg6 r6FreqC1).hi ≤ (46250741206590504138628158486523008073044) := by decide +kernel
private lemma r6_b12_g0_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 164579820 258046918656 inner2Rg0 r6FreqC2).hi ≤ (1788257596567980951392943484301093652) := by decide +kernel
private lemma r6_b12_g1_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 164579820 258046918656 inner2Rg1 r6FreqC2).hi ≤ (189474424800834521931509125864621193834) := by decide +kernel
private lemma r6_b12_g2_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 164579820 258046918656 inner2Rg2 r6FreqC2).hi ≤ (1153283294160850773520606512360129045382) := by decide +kernel
private lemma r6_b12_g3_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 164579820 258046918656 inner2Rg3 r6FreqC2).hi ≤ (2902332909432650990078054077362195233630) := by decide +kernel
private lemma r6_b12_g4_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 164579820 258046918656 inner2Rg4 r6FreqC2).hi ≤ (1577473947063036446987952753223497953118) := by decide +kernel
private lemma r6_b12_g5_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 164579820 258046918656 inner2Rg5 r6FreqC2).hi ≤ (5878344774471889746907067071441448651930) := by decide +kernel
private lemma r6_b12_g6_c2 : (evalInner2RadBlockQuad2Rows (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16 164579820 258046918656 inner2Rg6 r6FreqC2).hi ≤ (11282639316580593621952810609686770824972) := by decide +kernel
private lemma r6_blk_12 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 12 inner2RadBlkDef) 11008 16 164579820 258046918656 r6FreqG).hi ≤ 990392056243630103058740236069872737822472929280 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_12 _ _ _ _ _ inner2RData_eq_12, r6FreqG_chunks]
  simp only [r6_fast_append]
  have hc0 := r6_rows_chunk_hi (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 r6FreqC0 (29051779088686126320008699801970942934561759365) (-1413184434251296891125208202408257847226215981425) (-9352249110290291711623181659410098194591708959889) (10536801909428921790875130195316476765924696370252) (-1274581394299304219995208628168653965200189589747) (-38563065046207037657404554211447142993401402478615) (41027608768032399932474448870636227752734406709594) r6_b12_g0_c0 r6_b12_g1_c0 r6_b12_g2_c0 r6_b12_g3_c0 r6_b12_g4_c0 r6_b12_g5_c0 r6_b12_g6_c0
  have hc1 := r6_rows_chunk_hi (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 r6FreqC1 (7331783835385765061579379965356797274) (776737780828817697816896897817480236238) (4727321764721727490204880445079920512198) (11896736253337363938101062589058667734616) (6464835767519667875438345979550697064424) (24096057120914413266332760842033140997502) (46250741206590504138628158486523008073044) r6_b12_g0_c1 r6_b12_g1_c1 r6_b12_g2_c1 r6_b12_g3_c1 r6_b12_g4_c1 r6_b12_g5_c1 r6_b12_g6_c1
  have hc2 := r6_rows_chunk_hi (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 r6FreqC2 (1788257596567980951392943484301093652) (189474424800834521931509125864621193834) (1153283294160850773520606512360129045382) (2902332909432650990078054077362195233630) (1577473947063036446987952753223497953118) (5878344774471889746907067071441448651930) (11282639316580593621952810609686770824972) r6_b12_g0_c2 r6_b12_g1_c2 r6_b12_g2_c2 r6_b12_g3_c2 r6_b12_g4_c2 r6_b12_g5_c2 r6_b12_g6_c2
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
