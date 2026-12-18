import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2VolterraBridge
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2RData
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R5PeA
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R5PeB
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R5PeC

set_option Elab.async false

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set

namespace PrimeGap186

def r5FreqG : List (ℕ × List (List CBox2)) :=
  r5FreqGA ++ r5FreqGB ++ r5FreqGC

def r5PrefBox : IBox2 := ⟨4712950105571526297718, 4712950105571526297719⟩
def r5BlkHi : List ℤ := [10702936420708355476976702774224325967872, 4681900094479908067247528480640080019456, 22969809558288819791318410236526944321536, 6500937417671729345876476674395732967424, 9502793990640677558063934697112323751936, 26878035445992003681285189344038230163456, 37859062009615857587350779126043119714304, 21524800568231673676703705070901693251584, 17190920503158871433073218751609341739008, 37917820319465519572083646197838829846528, 809997393003908165941328935865152438272, 31383866689141569455002872533365643280384, 5695697818543324947563967262738440257536]
def r5HiScaled : ℤ := 1325476229165242225143056108781166257096

lemma r5_freq_ms : r5FreqG.map Prod.fst = List.range 96 := by decide +kernel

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

private lemma r5_blk_0_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16
      109719880 258046918656 r5FreqGA).hi ≤ 10675074236113711435643596976878355315885 := by decide +kernel
private lemma r5_blk_0_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16
      109719880 258046918656 r5FreqGB).hi ≤ 138103722711484543093599789221224738 := by decide +kernel
private lemma r5_blk_0_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16
      109719880 258046918656 r5FreqGC).hi ≤ 132532988242684218992641640877963196 := by decide +kernel
private lemma r5_blk_0 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 0 inner2RadBlkDef) 11008 16
      109719880 258046918656 r5FreqG).hi ≤ 10702936420708355476976702774224325967872 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_0 _ _ _ _ _ inner2RData_eq_0]
  unfold r5FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r5_blk_0_a
  have hb := r5_blk_0_b
  have hc := r5_blk_0_c
  omega
private lemma r5_blk_1_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16
      109719880 258046918656 r5FreqGA).hi ≤ 4670076318542677032242638332894802574543 := by decide +kernel
private lemma r5_blk_1_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16
      109719880 258046918656 r5FreqGB).hi ≤ 58895360937780968887728679604700398 := by decide +kernel
private lemma r5_blk_1_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16
      109719880 258046918656 r5FreqGC).hi ≤ 58746436358003541137273421984704858 := by decide +kernel
private lemma r5_blk_1 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 1 inner2RadBlkDef) 11008 16
      109719880 258046918656 r5FreqG).hi ≤ 4681900094479908067247528480640080019456 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_1 _ _ _ _ _ inner2RData_eq_1]
  unfold r5FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r5_blk_1_a
  have hb := r5_blk_1_b
  have hc := r5_blk_1_c
  omega
private lemma r5_blk_2_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16
      109719880 258046918656 r5FreqGA).hi ≤ 22914677501198033695717333583566444963060 := by decide +kernel
private lemma r5_blk_2_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16
      109719880 258046918656 r5FreqGB).hi ≤ 260762552156073796262296103826697738 := by decide +kernel
private lemma r5_blk_2_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16
      109719880 258046918656 r5FreqGC).hi ≤ 239639323338736293320926685395312582 := by decide +kernel
private lemma r5_blk_2 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 2 inner2RadBlkDef) 11008 16
      109719880 258046918656 r5FreqG).hi ≤ 22969809558288819791318410236526944321536 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_2 _ _ _ _ _ inner2RData_eq_2]
  unfold r5FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r5_blk_2_a
  have hb := r5_blk_2_b
  have hc := r5_blk_2_c
  omega
private lemma r5_blk_3_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16
      109719880 258046918656 r5FreqGA).hi ≤ 6486083378086049353648766342352579901837 := by decide +kernel
private lemma r5_blk_3_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16
      109719880 258046918656 r5FreqGB).hi ≤ 72829140415681790012924067405012902 := by decide +kernel
private lemma r5_blk_3_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16
      109719880 258046918656 r5FreqGC).hi ≤ 72946418289474070168591962596641422 := by decide +kernel
private lemma r5_blk_3 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 3 inner2RadBlkDef) 11008 16
      109719880 258046918656 r5FreqG).hi ≤ 6500937417671729345876476674395732967424 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_3 _ _ _ _ _ inner2RData_eq_3]
  unfold r5FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r5_blk_3_a
  have hb := r5_blk_3_b
  have hc := r5_blk_3_c
  omega
private lemma r5_blk_4_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16
      109719880 258046918656 r5FreqGA).hi ≤ 9481617644791498394039745879375587882763 := by decide +kernel
private lemma r5_blk_4_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16
      109719880 258046918656 r5FreqGB).hi ≤ 103685561681428924519134931797379088 := by decide +kernel
private lemma r5_blk_4_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16
      109719880 258046918656 r5FreqGC).hi ≤ 103914673986736672832497547804956918 := by decide +kernel
private lemma r5_blk_4 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 4 inner2RadBlkDef) 11008 16
      109719880 258046918656 r5FreqG).hi ≤ 9502793990640677558063934697112323751936 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_4 _ _ _ _ _ inner2RData_eq_4]
  unfold r5FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r5_blk_4_a
  have hb := r5_blk_4_b
  have hc := r5_blk_4_c
  omega
private lemma r5_blk_5_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16
      109719880 258046918656 r5FreqGA).hi ≤ 26821248873815078883101534526844179224188 := by decide +kernel
private lemma r5_blk_5_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16
      109719880 258046918656 r5FreqGB).hi ≤ 270067871873899915497216598038335862 := by decide +kernel
private lemma r5_blk_5_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16
      109719880 258046918656 r5FreqGC).hi ≤ 249841367258639154941998810998983414 := by decide +kernel
private lemma r5_blk_5 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 5 inner2RadBlkDef) 11008 16
      109719880 258046918656 r5FreqG).hi ≤ 26878035445992003681285189344038230163456 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_5 _ _ _ _ _ inner2RData_eq_5]
  unfold r5FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r5_blk_5_a
  have hb := r5_blk_5_b
  have hc := r5_blk_5_c
  omega
private lemma r5_blk_6_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16
      109719880 258046918656 r5FreqGA).hi ≤ 37785541541541671485645303352251886131164 := by decide +kernel
private lemma r5_blk_6_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16
      109719880 258046918656 r5FreqGB).hi ≤ 335788482777902158703224046195940288 := by decide +kernel
private lemma r5_blk_6_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16
      109719880 258046918656 r5FreqGC).hi ≤ 296262233045190278492744038466010596 := by decide +kernel
private lemma r5_blk_6 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 6 inner2RadBlkDef) 11008 16
      109719880 258046918656 r5FreqG).hi ≤ 37859062009615857587350779126043119714304 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_6 _ _ _ _ _ inner2RData_eq_6]
  unfold r5FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r5_blk_6_a
  have hb := r5_blk_6_b
  have hc := r5_blk_6_c
  omega
private lemma r5_blk_7_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16
      109719880 258046918656 r5FreqGA).hi ≤ 21485734519077739640270283328186160784909 := by decide +kernel
private lemma r5_blk_7_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16
      109719880 258046918656 r5FreqGB).hi ≤ 191021166319192003530228467089876602 := by decide +kernel
private lemma r5_blk_7_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16
      109719880 258046918656 r5FreqGC).hi ≤ 179775323396314467730745530366406668 := by decide +kernel
private lemma r5_blk_7 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 7 inner2RadBlkDef) 11008 16
      109719880 258046918656 r5FreqG).hi ≤ 21524800568231673676703705070901693251584 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_7 _ _ _ _ _ inner2RData_eq_7]
  unfold r5FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r5_blk_7_a
  have hb := r5_blk_7_b
  have hc := r5_blk_7_c
  omega
private lemma r5_blk_8_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16
      109719880 258046918656 r5FreqGA).hi ≤ 17160960603249009050382757290777674579731 := by decide +kernel
private lemma r5_blk_8_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16
      109719880 258046918656 r5FreqGB).hi ≤ 144718040408186770760246312575741680 := by decide +kernel
private lemma r5_blk_8_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16
      109719880 258046918656 r5FreqGC).hi ≤ 142989925045396728472950792476520548 := by decide +kernel
private lemma r5_blk_8 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 8 inner2RadBlkDef) 11008 16
      109719880 258046918656 r5FreqG).hi ≤ 17190920503158871433073218751609341739008 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_8 _ _ _ _ _ inner2RData_eq_8]
  unfold r5FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r5_blk_8_a
  have hb := r5_blk_8_b
  have hc := r5_blk_8_c
  omega
private lemma r5_blk_9_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16
      109719880 258046918656 r5FreqGA).hi ≤ 37855213037821246602760109574403985623620 := by decide +kernel
private lemma r5_blk_9_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16
      109719880 258046918656 r5FreqGB).hi ≤ 290856532051247331373288506879329080 := by decide +kernel
private lemma r5_blk_9_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16
      109719880 258046918656 r5FreqGC).hi ≤ 268071566512175358742343593953108662 := by decide +kernel
private lemma r5_blk_9 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 9 inner2RadBlkDef) 11008 16
      109719880 258046918656 r5FreqG).hi ≤ 37917820319465519572083646197838829846528 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_9 _ _ _ _ _ inner2RData_eq_9]
  unfold r5FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r5_blk_9_a
  have hb := r5_blk_9_b
  have hc := r5_blk_9_c
  omega
private lemma r5_blk_10_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16
      109719880 258046918656 r5FreqGA).hi ≤ 808705879718573725904321352894160971722 := by decide +kernel
private lemma r5_blk_10_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16
      109719880 258046918656 r5FreqGB).hi ≤ 6181869074877051905816952884330504 := by decide +kernel
private lemma r5_blk_10_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16
      109719880 258046918656 r5FreqGC).hi ≤ 6453360532507990668915793061623234 := by decide +kernel
private lemma r5_blk_10 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 10 inner2RadBlkDef) 11008 16
      109719880 258046918656 r5FreqG).hi ≤ 809997393003908165941328935865152438272 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_10 _ _ _ _ _ inner2RData_eq_10]
  unfold r5FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r5_blk_10_a
  have hb := r5_blk_10_b
  have hc := r5_blk_10_c
  omega
private lemma r5_blk_11_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16
      109719880 258046918656 r5FreqGA).hi ≤ 31335222721229115487266393379500910239025 := by decide +kernel
private lemma r5_blk_11_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16
      109719880 258046918656 r5FreqGB).hi ≤ 235797105762142336276231824068319010 := by decide +kernel
private lemma r5_blk_11_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16
      109719880 258046918656 r5FreqGC).hi ≤ 214624513901833353840515541736773410 := by decide +kernel
private lemma r5_blk_11 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 11 inner2RadBlkDef) 11008 16
      109719880 258046918656 r5FreqG).hi ≤ 31383866689141569455002872533365643280384 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_11 _ _ _ _ _ inner2RData_eq_11]
  unfold r5FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r5_blk_11_a
  have hb := r5_blk_11_b
  have hc := r5_blk_11_c
  omega
private lemma r5_blk_12_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16
      109719880 258046918656 r5FreqGA).hi ≤ 5687136087685100023992573727477534946265 := by decide +kernel
private lemma r5_blk_12_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16
      109719880 258046918656 r5FreqGB).hi ≤ 42065307103410349402316742490854820 := by decide +kernel
private lemma r5_blk_12_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16
      109719880 258046918656 r5FreqGC).hi ≤ 42256524158489411931256878395118202 := by decide +kernel
private lemma r5_blk_12 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 12 inner2RadBlkDef) 11008 16
      109719880 258046918656 r5FreqG).hi ≤ 5695697818543324947563967262738440257536 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_12 _ _ _ _ _ inner2RData_eq_12]
  unfold r5FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r5_blk_12_a
  have hb := r5_blk_12_b
  have hc := r5_blk_12_c
  omega

lemma r5_blks_ok : ∀ i (hi : i < 13),
    (evalInner2RadBlockQuad2 (inner2RBlks.getD i inner2RadBlkDef) 11008 16
      109719880 258046918656 r5FreqG).hi ≤ r5BlkHi[i]'(by simp [r5BlkHi]; omega) := by
  intro i hi
  interval_cases i
  · exact r5_blk_0
  · exact r5_blk_1
  · exact r5_blk_2
  · exact r5_blk_3
  · exact r5_blk_4
  · exact r5_blk_5
  · exact r5_blk_6
  · exact r5_blk_7
  · exact r5_blk_8
  · exact r5_blk_9
  · exact r5_blk_10
  · exact r5_blk_11
  · exact r5_blk_12

lemma r5_final_ok :
    let loBox := r5PrefBox.mulFast ⟨0, max 0 r5BlkHi.sum⟩
    (loBox.hi + r5HiScaled) * 40 * (10 : ℤ) ^ 22 ≤
      (4871216699917 : ℤ) * 23685317815 * (8 * (11008 : ℤ)) * (10 : ℤ) ^ 39 := by
  decide

end PrimeGap186
