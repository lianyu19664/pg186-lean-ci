import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2VolterraBridge
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2RData
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R2PeA
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R2PeB
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R2PeC
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R2PeD

set_option Elab.async false

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set

namespace PrimeGap186

def r2FreqG : List (ℕ × List (List CBox2)) :=
  r2FreqGA ++ r2FreqGB ++ r2FreqGC ++ r2FreqGD

def r2PrefBox : IBox2 := ⟨1939895375329112883200, 1939895375332992614400⟩
def r2BlkHi : List ℤ := [2252990622503790306283137568425708599978242342912, 979539077250134214808894835241209416524903743488, 4762326146137281472305589706533727461669303484416, 1336904667307547301783186530354956722999648059392, 1947168637475018661230968891532827208767758139392, 5471024891469101645091548191881638601659768635392, 7645163724177478962088102138528193045853605199872, 4328627208523593940416998669660179701320063647744, 3452477653275616431652051737940886640781072269312, 7612011647069945902650563803055847031219746242560, 162667906764527021710405523380318030084687527936, 6308158164276764831298689817211298053960289484800, 1146338636751331785517205297036641358010828980224]
def r2HiScaled : ℤ := 8756871875145695189114802646271051511299826718

lemma r2_freq_ms : r2FreqG.map Prod.fst = List.range 112 := by decide +kernel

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

private lemma r2_blk_0_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16
      170065814 258046918656 r2FreqGA).hi ≤ 2251956177877136564876576556230319148611562589036 := by decide +kernel
private lemma r2_blk_0_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16
      170065814 258046918656 r2FreqGB).hi ≤ 59472522622539147124630947313771392854876706 := by decide +kernel
private lemma r2_blk_0_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16
      170065814 258046918656 r2FreqGC).hi ≤ 57068104529600740613817311936172871844221154 := by decide +kernel
private lemma r2_blk_0_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16
      170065814 258046918656 r2FreqGD).hi ≤ 28274843228889130176658382959443424963719414 := by decide +kernel
private lemma r2_blk_0 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 0 inner2RadBlkDef) 11008 16
      170065814 258046918656 r2FreqG).hi ≤ 2252990622503790306283137568425708599978242342912 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_0 _ _ _ _ _ inner2RData_eq_0]
  unfold r2FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r2_blk_0_a
  have hb := r2_blk_0_b
  have hc := r2_blk_0_c
  have hd := r2_blk_0_d
  omega
private lemma r2_blk_1_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16
      170065814 258046918656 r2FreqGA).hi ≤ 979086190676836525146155378178637893485502548838 := by decide +kernel
private lemma r2_blk_1_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16
      170065814 258046918656 r2FreqGB).hi ≤ 26052320743982203852890270379412154828788408 := by decide +kernel
private lemma r2_blk_1_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16
      170065814 258046918656 r2FreqGC).hi ≤ 25986623128201363137791088358473658827565494 := by decide +kernel
private lemma r2_blk_1_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16
      170065814 258046918656 r2FreqGD).hi ≤ 12854809525797238898885069707244014784611732 := by decide +kernel
private lemma r2_blk_1 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 1 inner2RadBlkDef) 11008 16
      170065814 258046918656 r2FreqG).hi ≤ 979539077250134214808894835241209416524903743488 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_1 _ _ _ _ _ inner2RData_eq_1]
  unfold r2FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r2_blk_1_a
  have hb := r2_blk_1_b
  have hc := r2_blk_1_c
  have hd := r2_blk_1_d
  omega
private lemma r2_blk_2_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16
      170065814 258046918656 r2FreqGA).hi ≤ 4760146921869540651371566250782777019483111560733 := by decide +kernel
private lemma r2_blk_2_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16
      170065814 258046918656 r2FreqGB).hi ≤ 120670508943407032993315749165776741224946642 := by decide +kernel
private lemma r2_blk_2_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16
      170065814 258046918656 r2FreqGC).hi ≤ 110924903010048824298153951746793995602367608 := by decide +kernel
private lemma r2_blk_2_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16
      170065814 258046918656 r2FreqGD).hi ≤ 50488067163720325509044547711521211689473754 := by decide +kernel
private lemma r2_blk_2 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 2 inner2RadBlkDef) 11008 16
      170065814 258046918656 r2FreqG).hi ≤ 4762326146137281472305589706533727461669303484416 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_2 _ _ _ _ _ inner2RData_eq_2]
  unfold r2FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r2_blk_2_a
  have hb := r2_blk_2_b
  have hc := r2_blk_2_c
  have hd := r2_blk_2_d
  omega
private lemma r2_blk_3_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16
      170065814 258046918656 r2FreqGA).hi ≤ 1336280815261116617736191782424445520220213768679 := by decide +kernel
private lemma r2_blk_3_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16
      170065814 258046918656 r2FreqGB).hi ≤ 35239699411222480973468693607687180123153368 := by decide +kernel
private lemma r2_blk_3_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16
      170065814 258046918656 r2FreqGC).hi ≤ 35296806640922350982850328195894337186908808 := by decide +kernel
private lemma r2_blk_3_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16
      170065814 258046918656 r2FreqGD).hi ≤ 17805983665108396140510627341228031056886482 := by decide +kernel
private lemma r2_blk_3 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 3 inner2RadBlkDef) 11008 16
      170065814 258046918656 r2FreqG).hi ≤ 1336904667307547301783186530354956722999648059392 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_3 _ _ _ _ _ inner2RData_eq_3]
  unfold r2FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r2_blk_3_a
  have hb := r2_blk_3_b
  have hc := r2_blk_3_c
  have hd := r2_blk_3_d
  omega
private lemma r2_blk_4_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16
      170065814 258046918656 r2FreqGA).hi ≤ 1946258994409470412295699680801246856420146017281 := by decide +kernel
private lemma r2_blk_4_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16
      170065814 258046918656 r2FreqGB).hi ≤ 51327740387970871898993573835917079093675292 := by decide +kernel
private lemma r2_blk_4_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16
      170065814 258046918656 r2FreqGC).hi ≤ 51437789957195676439298093633690648687061006 := by decide +kernel
private lemma r2_blk_4_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16
      170065814 258046918656 r2FreqGD).hi ≤ 24901584213337550924099820542465392343270752 := by decide +kernel
private lemma r2_blk_4 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 4 inner2RadBlkDef) 11008 16
      170065814 258046918656 r2FreqG).hi ≤ 1947168637475018661230968891532827208767758139392 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_4 _ _ _ _ _ inner2RData_eq_4]
  unfold r2FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r2_blk_4_a
  have hb := r2_blk_4_b
  have hc := r2_blk_4_c
  have hd := r2_blk_4_d
  omega
private lemma r2_blk_5_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16
      170065814 258046918656 r2FreqGA).hi ≤ 5468488628852609268195133815257962816674655480200 := by decide +kernel
private lemma r2_blk_5_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16
      170065814 258046918656 r2FreqGB).hi ≤ 140303728772630544357235983410379327421139468 := by decide +kernel
private lemma r2_blk_5_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16
      170065814 258046918656 r2FreqGC).hi ≤ 129885058202310563323079346213099460171765636 := by decide +kernel
private lemma r2_blk_5_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16
      170065814 258046918656 r2FreqGD).hi ≤ 57797070307146364540189348850009355377827448 := by decide +kernel
private lemma r2_blk_5 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 5 inner2RadBlkDef) 11008 16
      170065814 258046918656 r2FreqG).hi ≤ 5471024891469101645091548191881638601659768635392 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_5 _ _ _ _ _ inner2RData_eq_5]
  unfold r2FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r2_blk_5_a
  have hb := r2_blk_5_b
  have hc := r2_blk_5_c
  have hd := r2_blk_5_d
  omega
private lemma r2_blk_6_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16
      170065814 258046918656 r2FreqGA).hi ≤ 7641626412569727119369985011583333384824099995536 := by decide +kernel
private lemma r2_blk_6_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16
      170065814 258046918656 r2FreqGB).hi ≤ 188698590635911785658602868795428931370931192 := by decide +kernel
private lemma r2_blk_6_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16
      170065814 258046918656 r2FreqGC).hi ≤ 166604753838758613307160957770363115288728388 := by decide +kernel
private lemma r2_blk_6_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16
      170065814 258046918656 r2FreqGD).hi ≤ 74766980183063872409398585157819189006513370 := by decide +kernel
private lemma r2_blk_6 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 6 inner2RadBlkDef) 11008 16
      170065814 258046918656 r2FreqG).hi ≤ 7645163724177478962088102138528193045853605199872 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_6 _ _ _ _ _ inner2RData_eq_6]
  unfold r2FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r2_blk_6_a
  have hb := r2_blk_6_b
  have hc := r2_blk_6_c
  have hd := r2_blk_6_d
  omega
private lemma r2_blk_7_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16
      170065814 258046918656 r2FreqGA).hi ≤ 4326584881510562651189574879285461197756289367783 := by decide +kernel
private lemma r2_blk_7_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16
      170065814 258046918656 r2FreqGB).hi ≤ 114597645049941665322780874554533906377998236 := by decide +kernel
private lemma r2_blk_7_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16
      170065814 258046918656 r2FreqGC).hi ≤ 107876039436328188700186093046574537323247002 := by decide +kernel
private lemma r2_blk_7_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16
      170065814 258046918656 r2FreqGD).hi ≤ 52576603927129143976458077157958628652253766 := by decide +kernel
private lemma r2_blk_7 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 7 inner2RadBlkDef) 11008 16
      170065814 258046918656 r2FreqG).hi ≤ 4328627208523593940416998669660179701320063647744 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_7 _ _ _ _ _ inner2RData_eq_7]
  unfold r2FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r2_blk_7_a
  have hb := r2_blk_7_b
  have hc := r2_blk_7_c
  have hd := r2_blk_7_d
  omega
private lemma r2_blk_8_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16
      170065814 258046918656 r2FreqGA).hi ≤ 3450841804536335635175618732706806097455740579280 := by decide +kernel
private lemma r2_blk_8_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16
      170065814 258046918656 r2FreqGB).hi ≤ 90289203550881137927886972882455658736673970 := by decide +kernel
private lemma r2_blk_8_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16
      170065814 258046918656 r2FreqGC).hi ≤ 89211572790021039927623130850073884335965184 := by decide +kernel
private lemma r2_blk_8_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16
      170065814 258046918656 r2FreqGD).hi ≤ 43870831585049854071538042192662065998495650 := by decide +kernel
private lemma r2_blk_8 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 8 inner2RadBlkDef) 11008 16
      170065814 258046918656 r2FreqG).hi ≤ 3452477653275616431652051737940886640781072269312 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_8 _ _ _ _ _ inner2RData_eq_8]
  unfold r2FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r2_blk_8_a
  have hb := r2_blk_8_b
  have hc := r2_blk_8_c
  have hd := r2_blk_8_d
  omega
private lemma r2_blk_9_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16
      170065814 258046918656 r2FreqGA).hi ≤ 7608443341768102881480312817686700443039591893841 := by decide +kernel
private lemma r2_blk_9_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16
      170065814 258046918656 r2FreqGB).hi ≤ 191031561661882180758641876416709822321229056 := by decide +kernel
private lemma r2_blk_9_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16
      170065814 258046918656 r2FreqGC).hi ≤ 176078121242675596035628744832763048860732992 := by decide +kernel
private lemma r2_blk_9_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16
      170065814 258046918656 r2FreqGD).hi ≤ 81128395045203170219615818832548707168080506 := by decide +kernel
private lemma r2_blk_9 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 9 inner2RadBlkDef) 11008 16
      170065814 258046918656 r2FreqG).hi ≤ 7612011647069945902650563803055847031219746242560 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_9 _ _ _ _ _ inner2RData_eq_9]
  unfold r2FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r2_blk_9_a
  have hb := r2_blk_9_b
  have hc := r2_blk_9_c
  have hd := r2_blk_9_d
  omega
private lemma r2_blk_10_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16
      170065814 258046918656 r2FreqGA).hi ≤ 162590480321944561260662889884083074584059718583 := by decide +kernel
private lemma r2_blk_10_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16
      170065814 258046918656 r2FreqGB).hi ≤ 4204971231717312472075155698020550632955280 := by decide +kernel
private lemma r2_blk_10_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16
      170065814 258046918656 r2FreqGC).hi ≤ 4389631529792669554195966682448424783351652 := by decide +kernel
private lemma r2_blk_10_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16
      170065814 258046918656 r2FreqGD).hi ≤ 2099905765979673305056524495462213050228930 := by decide +kernel
private lemma r2_blk_10 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 10 inner2RadBlkDef) 11008 16
      170065814 258046918656 r2FreqG).hi ≤ 162667906764527021710405523380318030084687527936 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_10 _ _ _ _ _ inner2RData_eq_10]
  unfold r2FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r2_blk_10_a
  have hb := r2_blk_10_b
  have hc := r2_blk_10_c
  have hd := r2_blk_10_d
  omega
private lemma r2_blk_11_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16
      170065814 258046918656 r2FreqGA).hi ≤ 6305178463543868222406443852402118153062895083441 := by decide +kernel
private lemma r2_blk_11_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16
      170065814 258046918656 r2FreqGB).hi ≤ 164815285545294183697496365825240685081450474 := by decide +kernel
private lemma r2_blk_11_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16
      170065814 258046918656 r2FreqGC).hi ≤ 149963407168387208690653096538450673118093096 := by decide +kernel
private lemma r2_blk_11_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16
      170065814 258046918656 r2FreqGD).hi ≤ 76495981813316776130961342326816250740833366 := by decide +kernel
private lemma r2_blk_11 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 11 inner2RadBlkDef) 11008 16
      170065814 258046918656 r2FreqG).hi ≤ 6308158164276764831298689817211298053960289484800 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_11 _ _ _ _ _ inner2RData_eq_11]
  unfold r2FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r2_blk_11_a
  have hb := r2_blk_11_b
  have hc := r2_blk_11_c
  have hd := r2_blk_11_d
  omega
private lemma r2_blk_12_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16
      170065814 258046918656 r2FreqGA).hi ≤ 1145793433779813682632839656646959775806634582441 := by decide +kernel
private lemma r2_blk_12_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16
      170065814 258046918656 r2FreqGB).hi ≤ 30311098129686515768042530689609941787180970 := by decide +kernel
private lemma r2_blk_12_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16
      170065814 258046918656 r2FreqGC).hi ≤ 30449016839125920212145563527038758138819622 := by decide +kernel
private lemma r2_blk_12_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16
      170065814 258046918656 r2FreqGD).hi ≤ 14056317742753610946733827962244618078918730 := by decide +kernel
private lemma r2_blk_12 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 12 inner2RadBlkDef) 11008 16
      170065814 258046918656 r2FreqG).hi ≤ 1146338636751331785517205297036641358010828980224 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_12 _ _ _ _ _ inner2RData_eq_12]
  unfold r2FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r2_blk_12_a
  have hb := r2_blk_12_b
  have hc := r2_blk_12_c
  have hd := r2_blk_12_d
  omega

lemma r2_blks_ok : ∀ i (hi : i < 13),
    (evalInner2RadBlockQuad2 (inner2RBlks.getD i inner2RadBlkDef) 11008 16
      170065814 258046918656 r2FreqG).hi ≤ r2BlkHi[i]'(by simp [r2BlkHi]; omega) := by
  intro i hi
  interval_cases i
  · exact r2_blk_0
  · exact r2_blk_1
  · exact r2_blk_2
  · exact r2_blk_3
  · exact r2_blk_4
  · exact r2_blk_5
  · exact r2_blk_6
  · exact r2_blk_7
  · exact r2_blk_8
  · exact r2_blk_9
  · exact r2_blk_10
  · exact r2_blk_11
  · exact r2_blk_12

lemma r2_final_ok :
    let loBox := r2PrefBox.mulFast ⟨0, max 0 r2BlkHi.sum⟩
    (loBox.hi + r2HiScaled) * 40 * (10 : ℤ) ^ 22 ≤
      (18120016651 : ℤ) * 23685317815 * (8 * (11008 : ℤ)) * (10 : ℤ) ^ 49 := by
  decide

end PrimeGap186
