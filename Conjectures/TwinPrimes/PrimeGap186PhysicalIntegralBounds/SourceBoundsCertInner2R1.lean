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

private lemma r1_blk_0_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16
      227668751 258046918656 r1FreqGA).hi ≤ 649870267193112040710985944965700680499206816608126763551 := by decide +kernel
private lemma r1_blk_0_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16
      227668751 258046918656 r1FreqGB).hi ≤ 10376651451525515814967771933843744930141260118892814 := by decide +kernel
private lemma r1_blk_0_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16
      227668751 258046918656 r1FreqGC).hi ≤ 9955264565567641161552322338077298447200013259644234 := by decide +kernel
private lemma r1_blk_0_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16
      227668751 258046918656 r1FreqGD).hi ≤ 4933558979117348646293729873602070229879398846915686 := by decide +kernel
private lemma r1_blk_0 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 0 inner2RadBlkDef) 11008 16
      227668751 258046918656 r1FreqG).hi ≤ 650073898478315151429477141442899365241078429421991362560 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_0 _ _ _ _ _ inner2RData_eq_0]
  unfold r1FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r1_blk_0_a
  have hb := r1_blk_0_b
  have hc := r1_blk_0_c
  have hd := r1_blk_0_d
  omega
private lemma r1_blk_1_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16
      227668751 258046918656 r1FreqGA).hi ≤ 290092259700385037473510408506839962945687633885712622844 := by decide +kernel
private lemma r1_blk_1_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16
      227668751 258046918656 r1FreqGB).hi ≤ 4663142772876683996407376754519119224783042717765798 := by decide +kernel
private lemma r1_blk_1_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16
      227668751 258046918656 r1FreqGC).hi ≤ 4650902044580325316701199123628640126908966438701522 := by decide +kernel
private lemma r1_blk_1_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16
      227668751 258046918656 r1FreqGD).hi ≤ 2300690718296744222891075936201346351110574787490566 := by decide +kernel
private lemma r1_blk_1 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 1 inner2RadBlkDef) 11008 16
      227668751 258046918656 r1FreqG).hi ≤ 290183716420368689114999572735861204373023970925960232960 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_1 _ _ _ _ _ inner2RData_eq_1]
  unfold r1FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r1_blk_1_a
  have hb := r1_blk_1_b
  have hc := r1_blk_1_c
  have hd := r1_blk_1_d
  omega
private lemma r1_blk_2_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16
      227668751 258046918656 r1FreqGA).hi ≤ 1474020102116239068244328772328747180158840199126243206807 := by decide +kernel
private lemma r1_blk_2_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16
      227668751 258046918656 r1FreqGB).hi ≤ 22557945740623532936613245302195691824223730616589580 := by decide +kernel
private lemma r1_blk_2_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16
      227668751 258046918656 r1FreqGC).hi ≤ 20738191806539277494604189864345449758974968522252758 := by decide +kernel
private lemma r1_blk_2_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16
      227668751 258046918656 r1FreqGD).hi ≤ 9440156735842960160140503209807427695130730917010054 := by decide +kernel
private lemma r1_blk_2 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 2 inner2RadBlkDef) 11008 16
      227668751 258046918656 r1FreqG).hi ≤ 1474480642401373613587877071621913154310155302476888145920 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_2 _ _ _ _ _ inner2RData_eq_2]
  unfold r1FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r1_blk_2_a
  have hb := r1_blk_2_b
  have hc := r1_blk_2_c
  have hd := r1_blk_2_d
  omega
private lemma r1_blk_3_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16
      227668751 258046918656 r1FreqGA).hi ≤ 432398833696334185949504164993237456266946668619974002534 := by decide +kernel
private lemma r1_blk_3_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16
      227668751 258046918656 r1FreqGB).hi ≤ 6871595934905957428793368767426610792109022662220642 := by decide +kernel
private lemma r1_blk_3_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16
      227668751 258046918656 r1FreqGC).hi ≤ 6882058839096272495648375099356063652224418021538212 := by decide +kernel
private lemma r1_blk_3_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16
      227668751 258046918656 r1FreqGD).hi ≤ 3471770292596096637981586321217798388670932067371742 := by decide +kernel
private lemma r1_blk_3 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 3 inner2RadBlkDef) 11008 16
      227668751 258046918656 r1FreqG).hi ≤ 432536276705823787346568097585913154364680925122152890368 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_3 _ _ _ _ _ inner2RData_eq_3]
  unfold r1FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r1_blk_3_a
  have hb := r1_blk_3_b
  have hc := r1_blk_3_c
  have hd := r1_blk_3_d
  omega
private lemma r1_blk_4_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16
      227668751 258046918656 r1FreqGA).hi ≤ 644068265423649326126979294460962871958571690795415185251 := by decide +kernel
private lemma r1_blk_4_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16
      227668751 258046918656 r1FreqGB).hi ≤ 10229151529384754100770257093971986869062337609297400 := by decide +kernel
private lemma r1_blk_4_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16
      227668751 258046918656 r1FreqGC).hi ≤ 10249484754737932951202030471791504012293139675334756 := by decide +kernel
private lemma r1_blk_4_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16
      227668751 258046918656 r1FreqGD).hi ≤ 4961976459283968356097439877833513254371859299006578 := by decide +kernel
private lemma r1_blk_4 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 4 inner2RadBlkDef) 11008 16
      227668751 258046918656 r1FreqG).hi ≤ 644273193210762444501465993201541816397074471658369056768 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_4 _ _ _ _ _ inner2RData_eq_4]
  unfold r1FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r1_blk_4_a
  have hb := r1_blk_4_b
  have hc := r1_blk_4_c
  have hd := r1_blk_4_d
  omega
private lemma r1_blk_5_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16
      227668751 258046918656 r1FreqGA).hi ≤ 1898510257739411877520320309886335395907579941838219045643 := by decide +kernel
private lemma r1_blk_5_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16
      227668751 258046918656 r1FreqGB).hi ≤ 29291875858121673274312659065914681072456824103149108 := by decide +kernel
private lemma r1_blk_5_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16
      227668751 258046918656 r1FreqGC).hi ≤ 27128437730661294056757915266654055637121781892153968 := by decide +kernel
private lemma r1_blk_5_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16
      227668751 258046918656 r1FreqGD).hi ≤ 12063278313694072139743745009669745027157177384458460 := by decide +kernel
private lemma r1_blk_5 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 5 inner2RadBlkDef) 11008 16
      227668751 258046918656 r1FreqG).hi ≤ 1899110262582349516884795689558943392928798259642294599680 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_5 _ _ _ _ _ inner2RData_eq_5]
  unfold r1FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r1_blk_5_a
  have hb := r1_blk_5_b
  have hc := r1_blk_5_c
  have hd := r1_blk_5_d
  omega
private lemma r1_blk_6_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16
      227668751 258046918656 r1FreqGA).hi ≤ 2865557768435272627287549086121624329280735030357234487948 := by decide +kernel
private lemma r1_blk_6_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16
      227668751 258046918656 r1FreqGB).hi ≤ 42463335594014849609466841124420169889938354619988554 := by decide +kernel
private lemma r1_blk_6_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16
      227668751 258046918656 r1FreqGC).hi ≤ 37523653999682266514798241479297295352037934558494308 := by decide +kernel
private lemma r1_blk_6_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16
      227668751 258046918656 r1FreqGD).hi ≤ 16824388727712353864619267155693168162099392668279990 := by decide +kernel
private lemma r1_blk_6 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 6 inner2RadBlkDef) 11008 16
      227668751 258046918656 r1FreqG).hi ≤ 2866461930926259696383392492172698640356347164434800574464 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_6 _ _ _ _ _ inner2RData_eq_6]
  unfold r1FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r1_blk_6_a
  have hb := r1_blk_6_b
  have hc := r1_blk_6_c
  have hd := r1_blk_6_d
  omega
private lemma r1_blk_7_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16
      227668751 258046918656 r1FreqGA).hi ≤ 1728740645576127382423198099508690355339926786005049959795 := by decide +kernel
private lemma r1_blk_7_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16
      227668751 258046918656 r1FreqGB).hi ≤ 27434597401008714565046633579922002285873918830772104 := by decide +kernel
private lemma r1_blk_7_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16
      227668751 258046918656 r1FreqGC).hi ≤ 25833232599918120276677099661672611445818566391753778 := by decide +kernel
private lemma r1_blk_7_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16
      227668751 258046918656 r1FreqGD).hi ≤ 12581168977834398537916219008665064757082221595962084 := by decide +kernel
private lemma r1_blk_7 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 7 inner2RadBlkDef) 11008 16
      227668751 258046918656 r1FreqG).hi ≤ 1729295571084337341401672545194116874988201277444283432960 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_7 _ _ _ _ _ inner2RData_eq_7]
  unfold r1FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r1_blk_7_a
  have hb := r1_blk_7_b
  have hc := r1_blk_7_c
  have hd := r1_blk_7_d
  omega
private lemma r1_blk_8_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16
      227668751 258046918656 r1FreqGA).hi ≤ 1432503297865814277598169076261235269984505692565751171484 := by decide +kernel
private lemma r1_blk_8_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16
      227668751 258046918656 r1FreqGB).hi ≤ 22437088731686901334164882985293490832106491101308916 := by decide +kernel
private lemma r1_blk_8_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16
      227668751 258046918656 r1FreqGC).hi ≤ 22171566076992438904142254415917004419900416517727494 := by decide +kernel
private lemma r1_blk_8_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16
      227668751 258046918656 r1FreqGD).hi ≤ 10903381057250807811509784823796127804502624347987776 := by decide +kernel
private lemma r1_blk_8 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 8 inner2RadBlkDef) 11008 16
      227668751 258046918656 r1FreqG).hi ≤ 1432964853867493181661412760355132405594033501885941415936 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_8 _ _ _ _ _ inner2RData_eq_8]
  unfold r1FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r1_blk_8_a
  have hb := r1_blk_8_b
  have hc := r1_blk_8_c
  have hd := r1_blk_8_d
  omega
private lemma r1_blk_9_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16
      227668751 258046918656 r1FreqGA).hi ≤ 3322838385658865485007709668129697512702800234741450834011 := by decide +kernel
private lemma r1_blk_9_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16
      227668751 258046918656 r1FreqGB).hi ≤ 49874232435207632063341243200964448360028408842775140 := by decide +kernel
private lemma r1_blk_9_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16
      227668751 258046918656 r1FreqGC).hi ≤ 45974942180572312181630268433244444662977169580561672 := by decide +kernel
private lemma r1_blk_9_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16
      227668751 258046918656 r1FreqGD).hi ≤ 21200572077218564572872016012294330060679423963820706 := by decide +kernel
private lemma r1_blk_9 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 9 inner2RadBlkDef) 11008 16
      227668751 258046918656 r1FreqG).hi ≤ 3323898969444269334749095319391867319487205318892084789248 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_9 _ _ _ _ _ inner2RData_eq_9]
  unfold r1FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r1_blk_9_a
  have hb := r1_blk_9_b
  have hc := r1_blk_9_c
  have hd := r1_blk_9_d
  omega
private lemma r1_blk_10_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16
      227668751 258046918656 r1FreqGA).hi ≤ 73439084912590977185667140496617521232306369022790427804 := by decide +kernel
private lemma r1_blk_10_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16
      227668751 258046918656 r1FreqGB).hi ≤ 1134704849367223779344561360579100717391736857401050 := by decide +kernel
private lemma r1_blk_10_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16
      227668751 258046918656 r1FreqGC).hi ≤ 1184640389896921940931492503827841728524457270912140 := by decide +kernel
private lemma r1_blk_10_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16
      227668751 258046918656 r1FreqGD).hi ≤ 566706438727617337891098538525155057988232745721174 := by decide +kernel
private lemma r1_blk_10 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 10 inner2RadBlkDef) 11008 16
      227668751 258046918656 r1FreqG).hi ≤ 73462841123215273169529138848597905295467383222970613760 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_10 _ _ _ _ _ inner2RData_eq_10]
  unfold r1FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r1_blk_10_a
  have hb := r1_blk_10_b
  have hc := r1_blk_10_c
  have hd := r1_blk_10_d
  omega
private lemma r1_blk_11_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16
      227668751 258046918656 r1FreqGA).hi ≤ 2924978810966568149868219634560103856437171665364514599693 := by decide +kernel
private lemma r1_blk_11_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16
      227668751 258046918656 r1FreqGB).hi ≤ 45655772696640982284979687574814347336562567814281456 := by decide +kernel
private lemma r1_blk_11_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16
      227668751 258046918656 r1FreqGC).hi ≤ 41530960854257829976609931886649840798318740264705428 := by decide +kernel
private lemma r1_blk_11_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16
      227668751 258046918656 r1FreqGD).hi ≤ 21217925397423864898684533444223357327447882454214766 := by decide +kernel
private lemma r1_blk_11 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 11 inner2RadBlkDef) 11008 16
      227668751 258046918656 r1FreqG).hi ≤ 2925918656805256983477948952093294415253024566605175062528 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_11 _ _ _ _ _ inner2RData_eq_11]
  unfold r1FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r1_blk_11_a
  have hb := r1_blk_11_b
  have hc := r1_blk_11_c
  have hd := r1_blk_11_d
  omega
private lemma r1_blk_12_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16
      227668751 258046918656 r1FreqGA).hi ≤ 547516769837064920938854774192298396645791136622384917634 := by decide +kernel
private lemma r1_blk_12_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16
      227668751 258046918656 r1FreqGB).hi ≤ 8642382163094558527777226220461688919202390616718062 := by decide +kernel
private lemma r1_blk_12_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16
      227668751 258046918656 r1FreqGC).hi ≤ 8682279927612205992062847362156524949999388976576182 := by decide +kernel
private lemma r1_blk_12_d :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16
      227668751 258046918656 r1FreqGD).hi ≤ 4008018468258832566554719484557810724071414398079328 := by decide +kernel
private lemma r1_blk_12 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 12 inner2RadBlkDef) 11008 16
      227668751 258046918656 r1FreqG).hi ≤ 547693746904471462349319033509280045896069618827316428800 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_12 _ _ _ _ _ inner2RData_eq_12]
  unfold r1FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r1_blk_12_a
  have hb := r1_blk_12_b
  have hc := r1_blk_12_c
  have hd := r1_blk_12_d
  omega

lemma r1_blks_ok : ∀ i (hi : i < 13),
    (evalInner2RadBlockQuad2 (inner2RBlks.getD i inner2RadBlkDef) 11008 16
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
