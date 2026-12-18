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

private lemma r3_blk_0_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16
      131663856 258046918656 r3FreqGA).hi ≤ 20506768890555840354539627395544348896665179 := by decide +kernel
private lemma r3_blk_0_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16
      131663856 258046918656 r3FreqGB).hi ≤ 190491906433532160387903891708075596196 := by decide +kernel
private lemma r3_blk_0_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16
      131663856 258046918656 r3FreqGC).hi ≤ 182801479592146682048358250377354061476 := by decide +kernel
private lemma r3_blk_0 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 0 inner2RadBlkDef) 11008 16
      131663856 258046918656 r3FreqG).hi ≤ 20515925264561369193580707091358031573680128 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_0 _ _ _ _ _ inner2RData_eq_0]
  unfold r3FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r3_blk_0_a
  have hb := r3_blk_0_b
  have hc := r3_blk_0_c
  omega
private lemma r3_blk_1_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16
      131663856 258046918656 r3FreqGA).hi ≤ 8760629048979417079242902412444431763674847 := by decide +kernel
private lemma r3_blk_1_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16
      131663856 258046918656 r3FreqGB).hi ≤ 82034334432193438930251176856697639612 := by decide +kernel
private lemma r3_blk_1_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16
      131663856 258046918656 r3FreqGC).hi ≤ 81826924188088129966023751418214071732 := by decide +kernel
private lemma r3_blk_1 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 1 inner2RadBlkDef) 11008 16
      131663856 258046918656 r3FreqG).hi ≤ 8764558137260642187386594811051825237590016 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_1 _ _ _ _ _ inner2RData_eq_1]
  unfold r3FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r3_blk_1_a
  have hb := r3_blk_1_b
  have hc := r3_blk_1_c
  omega
private lemma r3_blk_2_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16
      131663856 258046918656 r3FreqGA).hi ≤ 41367285381007239040316129711814637495349307 := by decide +kernel
private lemma r3_blk_2_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16
      131663856 258046918656 r3FreqGB).hi ≤ 369202389843674893834698720529409416232 := by decide +kernel
private lemma r3_blk_2_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16
      131663856 258046918656 r3FreqGC).hi ≤ 339327523058167856799087758215076287098 := by decide +kernel
private lemma r3_blk_2 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 2 inner2RadBlkDef) 11008 16
      131663856 258046918656 r3FreqG).hi ≤ 41385887239180537195213763036809633126678528 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_2 _ _ _ _ _ inner2RData_eq_2]
  unfold r3FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r3_blk_2_a
  have hb := r3_blk_2_b
  have hc := r3_blk_2_c
  omega
private lemma r3_blk_3_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16
      131663856 258046918656 r3FreqGA).hi ≤ 11273684172136946174823382872760504763449500 := by decide +kernel
private lemma r3_blk_3_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16
      131663856 258046918656 r3FreqGB).hi ≤ 104806540633838993420693391968509677510 := by decide +kernel
private lemma r3_blk_3_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16
      131663856 258046918656 r3FreqGC).hi ≤ 104975183456994326858984670941911646052 := by decide +kernel
private lemma r3_blk_3 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 3 inner2RadBlkDef) 11008 16
      131663856 258046918656 r3FreqG).hi ≤ 11278801521724552406584409441807399162740736 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_3 _ _ _ _ _ inner2RData_eq_3]
  unfold r3FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r3_blk_3_a
  have hb := r3_blk_3_b
  have hc := r3_blk_3_c
  omega
private lemma r3_blk_4_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16
      131663856 258046918656 r3FreqGA).hi ≤ 16174695369108736055207967738302384466648774 := by decide +kernel
private lemma r3_blk_4_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16
      131663856 258046918656 r3FreqGB).hi ≤ 150453608916006678140847883975161748192 := by decide +kernel
private lemma r3_blk_4_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16
      131663856 258046918656 r3FreqGC).hi ≤ 150781703254227191973446879017433276330 := by decide +kernel
private lemma r3_blk_4 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 4 inner2RadBlkDef) 11008 16
      131663856 258046918656 r3FreqG).hi ≤ 16182059118985710152011706608424021416476672 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_4 _ _ _ _ _ inner2RData_eq_4]
  unfold r3FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r3_blk_4_a
  have hb := r3_blk_4_b
  have hc := r3_blk_4_c
  omega
private lemma r3_blk_5_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16
      131663856 258046918656 r3FreqGA).hi ≤ 44011361605909947756490617548072926842054430 := by decide +kernel
private lemma r3_blk_5_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16
      131663856 258046918656 r3FreqGB).hi ≤ 398804198791605573718216715487650371302 := by decide +kernel
private lemma r3_blk_5_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16
      131663856 258046918656 r3FreqGC).hi ≤ 369030166988272546229818678459211460056 := by decide +kernel
private lemma r3_blk_5 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 5 inner2RadBlkDef) 11008 16
      131663856 258046918656 r3FreqG).hi ≤ 44031464091179469879150278394774831815983104 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_5 _ _ _ _ _ inner2RData_eq_5]
  unfold r3FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r3_blk_5_a
  have hb := r3_blk_5_b
  have hc := r3_blk_5_c
  omega
private lemma r3_blk_6_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16
      131663856 258046918656 r3FreqGA).hi ≤ 58378986731929567145182238824311907722223942 := by decide +kernel
private lemma r3_blk_6_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16
      131663856 258046918656 r3FreqGB).hi ≤ 510200754460062663545995938267176388800 := by decide +kernel
private lemma r3_blk_6_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16
      131663856 258046918656 r3FreqGC).hi ≤ 450244227008551454814251383320222509188 := by decide +kernel
private lemma r3_blk_6 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 6 inner2RadBlkDef) 11008 16
      131663856 258046918656 r3FreqG).hi ≤ 58405822385403548263106295893903907510812672 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_6 _ _ _ _ _ inner2RData_eq_6]
  unfold r3FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r3_blk_6_a
  have hb := r3_blk_6_b
  have hc := r3_blk_6_c
  omega
private lemma r3_blk_7_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16
      131663856 258046918656 r3FreqGA).hi ≤ 31645871815771135159928976217037686924616777 := by decide +kernel
private lemma r3_blk_7_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16
      131663856 258046918656 r3FreqGB).hi ≤ 297240103035502103244890061762730481846 := by decide +kernel
private lemma r3_blk_7_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16
      131663856 258046918656 r3FreqGC).hi ≤ 279764673711097506285637078346869043194 := by decide +kernel
private lemma r3_blk_7 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 7 inner2RadBlkDef) 11008 16
      131663856 258046918656 r3FreqG).hi ≤ 31660565578199944977886313516807922135334912 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_7 _ _ _ _ _ inner2RData_eq_7]
  unfold r3FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r3_blk_7_a
  have hb := r3_blk_7_b
  have hc := r3_blk_7_c
  omega
private lemma r3_blk_8_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16
      131663856 258046918656 r3FreqGA).hi ≤ 24587497201001426393641513135938285036955759 := by decide +kernel
private lemma r3_blk_8_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16
      131663856 258046918656 r3FreqGB).hi ≤ 228423137219918833228875983753240356054 := by decide +kernel
private lemma r3_blk_8_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16
      131663856 258046918656 r3FreqGC).hi ≤ 225696440651808676268301064880266046444 := by decide +kernel
private lemma r3_blk_8 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 8 inner2RadBlkDef) 11008 16
      131663856 258046918656 r3FreqG).hi ≤ 24598955594506877459677247199037747261079552 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_8 _ _ _ _ _ inner2RData_eq_8]
  unfold r3FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r3_blk_8_a
  have hb := r3_blk_8_b
  have hc := r3_blk_8_c
  omega
private lemma r3_blk_9_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16
      131663856 258046918656 r3FreqGA).hi ≤ 52358039570652716844173112822281260424349458 := by decide +kernel
private lemma r3_blk_9_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16
      131663856 258046918656 r3FreqGB).hi ≤ 467722762363843334004079542546736724202 := by decide +kernel
private lemma r3_blk_9_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16
      131663856 258046918656 r3FreqGC).hi ≤ 431101082670763500143108523217914627854 := by decide +kernel
private lemma r3_blk_9 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 9 inner2RadBlkDef) 11008 16
      131663856 258046918656 r3FreqG).hi ≤ 52382456040382276430741116172486370656256000 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_9 _ _ _ _ _ inner2RData_eq_9]
  unfold r3FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r3_blk_9_a
  have hb := r3_blk_9_b
  have hc := r3_blk_9_c
  omega
private lemma r3_blk_10_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16
      131663856 258046918656 r3FreqGA).hi ≤ 1092925444563239186875739847208797304793515 := by decide +kernel
private lemma r3_blk_10_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16
      131663856 258046918656 r3FreqGB).hi ≤ 10069039948681431632925984316252405804 := by decide +kernel
private lemma r3_blk_10_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16
      131663856 258046918656 r3FreqGC).hi ≤ 10511284453932721836494853370369825470 := by decide +kernel
private lemma r3_blk_10 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 10 inner2RadBlkDef) 11008 16
      131663856 258046918656 r3FreqG).hi ≤ 1093437965836666258973228506009016251449344 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_10 _ _ _ _ _ inner2RData_eq_10]
  unfold r3FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r3_blk_10_a
  have hb := r3_blk_10_b
  have hc := r3_blk_10_c
  omega
private lemma r3_blk_11_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16
      131663856 258046918656 r3FreqGA).hi ≤ 41611307873978658150396792956785472203195652 := by decide +kernel
private lemma r3_blk_11_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16
      131663856 258046918656 r3FreqGB).hi ≤ 387874815316332827311866497049744526432 := by decide +kernel
private lemma r3_blk_11_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16
      131663856 258046918656 r3FreqGC).hi ≤ 353003351322381391038293939742816199862 := by decide +kernel
private lemma r3_blk_11 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 11 inner2RadBlkDef) 11008 16
      131663856 258046918656 r3FreqG).hi ≤ 41630801846690230292405057912332649251209216 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_11 _ _ _ _ _ inner2RData_eq_11]
  unfold r3FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r3_blk_11_a
  have hb := r3_blk_11_b
  have hc := r3_blk_11_c
  omega
private lemma r3_blk_12_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16
      131663856 258046918656 r3FreqGA).hi ≤ 7406782274628241835776803175320178825794367 := by decide +kernel
private lemma r3_blk_12_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16
      131663856 258046918656 r3FreqGB).hi ≤ 69967334889300644149852114677939282360 := by decide +kernel
private lemma r3_blk_12_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16
      131663856 258046918656 r3FreqGC).hi ≤ 70285831713089839739457238996168556336 := by decide +kernel
private lemma r3_blk_12 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 12 inner2RadBlkDef) 11008 16
      131663856 258046918656 r3FreqG).hi ≤ 7410264588473267683956176415590960336994304 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_12 _ _ _ _ _ inner2RData_eq_12]
  unfold r3FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r3_blk_12_a
  have hb := r3_blk_12_b
  have hc := r3_blk_12_c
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
