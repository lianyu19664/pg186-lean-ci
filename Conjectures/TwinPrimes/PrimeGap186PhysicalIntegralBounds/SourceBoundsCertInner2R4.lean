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

private lemma r4_blk_0_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16
      123434865 258046918656 r4FreqGA).hi ≤ 555955887203728858163238492254895505285771 := by decide +kernel
private lemma r4_blk_0_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16
      123434865 258046918656 r4FreqGB).hi ≤ 12661915499920810360102534911698036030 := by decide +kernel
private lemma r4_blk_0_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 0 inner2RadBlkDef) inner2RData_0 11008 16
      123434865 258046918656 r4FreqGC).hi ≤ 12150888120758248657165042253704319584 := by decide +kernel
private lemma r4_blk_0 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 0 inner2RadBlkDef) 11008 16
      123434865 258046918656 r4FreqG).hi ≤ 556269373001608284850303291688124757835776 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_0 _ _ _ _ _ inner2RData_eq_0]
  unfold r4FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r4_blk_0_a
  have hb := r4_blk_0_b
  have hc := r4_blk_0_c
  omega
private lemma r4_blk_1_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16
      123434865 258046918656 r4FreqGA).hi ≤ 236432786774502057514809628917380849930326 := by decide +kernel
private lemma r4_blk_1_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16
      123434865 258046918656 r4FreqGB).hi ≤ 5432847982890803323376131358438945782 := by decide +kernel
private lemma r4_blk_1_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 1 inner2RadBlkDef) inner2RData_1 11008 16
      123434865 258046918656 r4FreqGC).hi ≤ 5419111329162738711021715652241214664 := by decide +kernel
private lemma r4_blk_1 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 1 inner2RadBlkDef) 11008 16
      123434865 258046918656 r4FreqG).hi ≤ 236566918609217396708097310924287233753088 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_1 _ _ _ _ _ inner2RData_eq_1]
  unfold r4FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r4_blk_1_a
  have hb := r4_blk_1_b
  have hc := r4_blk_1_c
  omega
private lemma r4_blk_2_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16
      123434865 258046918656 r4FreqGA).hi ≤ 1108010149915824128266791528293562772565849 := by decide +kernel
private lemma r4_blk_2_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16
      123434865 258046918656 r4FreqGB).hi ≤ 24301260406740769112464615954588793884 := by decide +kernel
private lemma r4_blk_2_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 2 inner2RadBlkDef) inner2RData_2 11008 16
      123434865 258046918656 r4FreqGC).hi ≤ 22334108339538231945367476957045184074 := by decide +kernel
private lemma r4_blk_2 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 2 inner2RadBlkDef) 11008 16
      123434865 258046918656 r4FreqG).hi ≤ 1108639066969272895049884295467455085543424 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_2 _ _ _ _ _ inner2RData_eq_2]
  unfold r4FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r4_blk_2_a
  have hb := r4_blk_2_b
  have hc := r4_blk_2_c
  omega
private lemma r4_blk_3_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16
      123434865 258046918656 r4FreqGA).hi ≤ 299619887211584479176863909460922839014690 := by decide +kernel
private lemma r4_blk_3_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16
      123434865 258046918656 r4FreqGB).hi ≤ 6856551723475807506047501711144353244 := by decide +kernel
private lemma r4_blk_3_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 3 inner2RadBlkDef) inner2RData_3 11008 16
      123434865 258046918656 r4FreqGC).hi ≤ 6867607107468548990952683155078968000 := by decide +kernel
private lemma r4_blk_3 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 3 inner2RadBlkDef) 11008 16
      123434865 258046918656 r4FreqG).hi ≤ 299792327761065408087696728289033771286528 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_3 _ _ _ _ _ inner2RData_eq_3]
  unfold r4FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r4_blk_3_a
  have hb := r4_blk_3_b
  have hc := r4_blk_3_c
  omega
private lemma r4_blk_4_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16
      123434865 258046918656 r4FreqGA).hi ≤ 428173341839071413357301933177284025021303 := by decide +kernel
private lemma r4_blk_4_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16
      123434865 258046918656 r4FreqGB).hi ≤ 9812262175735428094562239565467360626 := by decide +kernel
private lemma r4_blk_4_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 4 inner2RadBlkDef) inner2RData_4 11008 16
      123434865 258046918656 r4FreqGC).hi ≤ 9833799289784873815141808769639755364 := by decide +kernel
private lemma r4_blk_4 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 4 inner2RadBlkDef) 11008 16
      123434865 258046918656 r4FreqG).hi ≤ 428420682740421660121360722513300364984320 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_4 _ _ _ _ _ inner2RData_eq_4]
  unfold r4FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r4_blk_4_a
  have hb := r4_blk_4_b
  have hc := r4_blk_4_c
  omega
private lemma r4_blk_5_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16
      123434865 258046918656 r4FreqGA).hi ≤ 1155211303043450664790584840620001154447372 := by decide +kernel
private lemma r4_blk_5_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16
      123434865 258046918656 r4FreqGB).hi ≤ 25838830090691701100072404239620926220 := by decide +kernel
private lemma r4_blk_5_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 5 inner2RadBlkDef) inner2RData_5 11008 16
      123434865 258046918656 r4FreqGC).hi ≤ 23907558754321716832067738179155857690 := by decide +kernel
private lemma r4_blk_5 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 5 inner2RadBlkDef) 11008 16
      123434865 258046918656 r4FreqG).hi ≤ 1155880247597761474420560753478729551839232 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_5 _ _ _ _ _ inner2RData_eq_5]
  unfold r4FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r4_blk_5_a
  have hb := r4_blk_5_b
  have hc := r4_blk_5_c
  omega
private lemma r4_blk_6_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16
      123434865 258046918656 r4FreqGA).hi ≤ 1511119591994279767246416950605322552212010 := by decide +kernel
private lemma r4_blk_6_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16
      123434865 258046918656 r4FreqGB).hi ≤ 32704391120949927560985284951221026724 := by decide +kernel
private lemma r4_blk_6_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 6 inner2RadBlkDef) inner2RData_6 11008 16
      123434865 258046918656 r4FreqGC).hi ≤ 28858556218041320055375604214923285348 := by decide +kernel
private lemma r4_blk_6 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 6 inner2RadBlkDef) 11008 16
      123434865 258046918656 r4FreqG).hi ≤ 1512000898669886748512321408360419214491648 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_6 _ _ _ _ _ inner2RData_eq_6]
  unfold r4FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r4_blk_6_a
  have hb := r4_blk_6_b
  have hc := r4_blk_6_c
  omega
private lemma r4_blk_7_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16
      123434865 258046918656 r4FreqGA).hi ≤ 809521986617869265763487808614093787839512 := by decide +kernel
private lemma r4_blk_7_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16
      123434865 258046918656 r4FreqGB).hi ≤ 18884105589939609779910757447708527612 := by decide +kernel
private lemma r4_blk_7_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 7 inner2RadBlkDef) inner2RData_7 11008 16
      123434865 258046918656 r4FreqGC).hi ≤ 17773307434941386219154004437798208702 := by decide +kernel
private lemma r4_blk_7 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 7 inner2RadBlkDef) 11008 16
      123434865 258046918656 r4FreqG).hi ≤ 810001854019977690228795561101815235739648 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_7 _ _ _ _ _ inner2RData_eq_7]
  unfold r4FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r4_blk_7_a
  have hb := r4_blk_7_b
  have hc := r4_blk_7_c
  omega
private lemma r4_blk_8_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16
      123434865 258046918656 r4FreqGA).hi ≤ 624477999057484684386164687454103431073079 := by decide +kernel
private lemma r4_blk_8_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16
      123434865 258046918656 r4FreqGB).hi ≤ 14434725015594263862398336935124800654 := by decide +kernel
private lemma r4_blk_8_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 8 inner2RadBlkDef) inner2RData_8 11008 16
      123434865 258046918656 r4FreqGC).hi ≤ 14262375342726186892985870592405504386 := by decide +kernel
private lemma r4_blk_8 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 8 inner2RadBlkDef) 11008 16
      123434865 258046918656 r4FreqG).hi ≤ 624850316316541716073005214676474218414080 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_8 _ _ _ _ _ inner2RData_eq_8]
  unfold r4FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r4_blk_8_a
  have hb := r4_blk_8_b
  have hc := r4_blk_8_c
  omega
private lemma r4_blk_9_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16
      123434865 258046918656 r4FreqGA).hi ≤ 1317180715281642951964483496500758705757505 := by decide +kernel
private lemma r4_blk_9_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16
      123434865 258046918656 r4FreqGB).hi ≤ 29350831643718199860971761980204898818 := by decide +kernel
private lemma r4_blk_9_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 9 inner2RadBlkDef) inner2RData_9 11008 16
      123434865 258046918656 r4FreqGC).hi ≤ 27052261444436087227769828485978099802 := by decide +kernel
private lemma r4_blk_9 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 9 inner2RadBlkDef) 11008 16
      123434865 258046918656 r4FreqG).hi ≤ 1317966220241063558270422422462298991886336 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_9 _ _ _ _ _ inner2RData_eq_9]
  unfold r4FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r4_blk_9_a
  have hb := r4_blk_9_b
  have hc := r4_blk_9_c
  omega
private lemma r4_blk_10_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16
      123434865 258046918656 r4FreqGA).hi ≤ 27316342962253731515214581250971168474669 := by decide +kernel
private lemma r4_blk_10_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16
      123434865 258046918656 r4FreqGB).hi ≤ 628838911948010256742169114996466522 := by decide +kernel
private lemma r4_blk_10_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 10 inner2RadBlkDef) inner2RData_10 11008 16
      123434865 258046918656 r4FreqGC).hi ≤ 656454440384627358735310311482003642 := by decide +kernel
private lemma r4_blk_10 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 10 inner2RadBlkDef) 11008 16
      123434865 258046918656 r4FreqG).hi ≤ 27332805641707610584391112778612213809152 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_10 _ _ _ _ _ inner2RData_eq_10]
  unfold r4FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r4_blk_10_a
  have hb := r4_blk_10_b
  have hc := r4_blk_10_c
  omega
private lemma r4_blk_11_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16
      123434865 258046918656 r4FreqGA).hi ≤ 1034743365466497513775331176906656118396257 := by decide +kernel
private lemma r4_blk_11_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16
      123434865 258046918656 r4FreqGB).hi ≤ 24134298109865851358796153247757351454 := by decide +kernel
private lemma r4_blk_11_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 11 inner2RadBlkDef) inner2RData_11 11008 16
      123434865 258046918656 r4FreqGC).hi ≤ 21965443053581997900256909108976965602 := by decide +kernel
private lemma r4_blk_11 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 11 inner2RadBlkDef) 11008 16
      123434865 258046918656 r4FreqG).hi ≤ 1035365844325552159425331156443606001123328 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_11 _ _ _ _ _ inner2RData_eq_11]
  unfold r4FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r4_blk_11_a
  have hb := r4_blk_11_b
  have hc := r4_blk_11_c
  omega
private lemma r4_blk_12_a :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16
      123434865 258046918656 r4FreqGA).hi ≤ 183120019570041833221754616916788562676587 := by decide +kernel
private lemma r4_blk_12_b :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16
      123434865 258046918656 r4FreqGB).hi ≤ 4335439783234063694751271714790768906 := by decide +kernel
private lemma r4_blk_12_c :
    (evalInner2RadBlockQuad2FastWithRData (inner2RBlks.getD 12 inner2RadBlkDef) inner2RData_12 11008 16
      123434865 258046918656 r4FreqGC).hi ≤ 4355143659419483852090201750445225776 := by decide +kernel
private lemma r4_blk_12 :
    (evalInner2RadBlockQuad2 (inner2RBlks.getD 12 inner2RadBlkDef) 11008 16
      123434865 258046918656 r4FreqG).hi ≤ 183230989759458356077789512679562101653504 := by
  rw [← evalInner2RadBlockQuad2FastWithRData_eq _ inner2RData_12 _ _ _ _ _ inner2RData_eq_12]
  unfold r4FreqG
  simp only [evalInner2RadBlockQuad2FastWithRData_append, IBox2.add]
  have ha := r4_blk_12_a
  have hb := r4_blk_12_b
  have hc := r4_blk_12_c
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
