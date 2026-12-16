import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCapFast
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap44976PeA
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap44976PeB

set_option Elab.async false

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186 Complex

def cap44976PeMain : List (ℕ × List CBox) := cap44976PeMainA ++ cap44976PeMainB

def cap44976MaskBox : ℕ → IBox
  | 0 => maskOneBox | 1 => maskAlphaPlusBox | 2 => maskNegC2Box | 3 => maskC1Box | _ => maskC0Box

structure Cap44976RBlk where
  a : ℕ
  b : ℕ
  rc : ℕ
  W : ℕ
  mid : ℕ
  sh0 : ℕ × ℕ × ℕ × ℕ
  sh1 : ℕ × ℕ × ℕ × ℕ
  sh2 : ℕ × ℕ × ℕ × ℕ
  lo : ℤ

def cap44976RBlkDef : Cap44976RBlk := ⟨0, 0, 0, 1, 0, (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), 0⟩

private def cap44976RBlks_0 : List Cap44976RBlk := [
  ⟨85162, 85471, 85316, 155, 3, (0, 0, 1, 20), (1, 20, 1, 29), (1, 29, 1, 31), 7306039478723328676581179592486015413472⟩,
  ⟨85471, 85552, 85511, 41, 3, (0, 0, 1, 20), (1, 20, 1, 28), (1, 28, 1, 31), 1870789591052415440946162915345291049039⟩,
  ⟨85552, 85666, 85609, 57, 3, (0, 0, 1, 19), (1, 19, 1, 28), (1, 28, 1, 31), 2601557593291345473792466737156581266435⟩,
  ⟨85666, 85964, 85815, 149, 3, (0, 0, 1, 19), (1, 19, 1, 28), (1, 28, 1, 30), 6626293209416681319403839795464357262881⟩,
  ⟨85964, 86335, 86149, 186, 3, (0, 0, 1, 18), (1, 18, 1, 28), (1, 28, 1, 30), 7895006307516863706723657518017073441690⟩,
  ⟨86335, 86526, 86430, 96, 3, (0, 0, 1, 17), (1, 17, 1, 28), (1, 28, 1, 30), 3910419638738341179993638274794253756271⟩,
  ⟨86526, 86670, 86598, 72, 3, (0, 0, 1, 17), (1, 17, 1, 27), (1, 27, 1, 30), 2878707752263089857543910268474188193465⟩,
  ⟨86670, 86965, 86817, 148, 3, (0, 0, 1, 16), (1, 16, 1, 27), (1, 27, 1, 30), 5710663955069286391559317781974955616962⟩,
  ⟨86965, 86971, 86968, 3, 3, (0, 0, 1, 16), (1, 16, 1, 27), (1, 27, 1, 29), 113545304753733725027813729415820100109⟩,
  ⟨86971, 87243, 87107, 136, 3, (0, 0, 1, 15), (1, 15, 1, 27), (1, 27, 1, 29), 5038460338227928961604650875576904131051⟩,
  ⟨87243, 87250, 87246, 4, 3, (0, 0, 1, 14), (1, 14, 1, 27), (1, 27, 1, 29), 126855285866653734199662459609260716734⟩
]
def cap44976RBlks : List Cap44976RBlk := cap44976RBlks_0

def cap44976BlkL1 (blk : Cap44976RBlk) (s₁ s₂ : Fin 11) : ℤ :=
  let mAbs := (cap44976MaskBox blk.mid).absHi
  let r012 := k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  (evalKernelL1BlockBox blk.a blk.b mAbs r012.2.2 s₁ s₂).hi

private def cap44976BlkL1Mat (blk : Cap44976RBlk) : List (List ℤ) :=
  let mAbs := (cap44976MaskBox blk.mid).absHi
  let r012 := k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      cdivNat (evalKernelL1BlockBox blk.a blk.b mAbs r012.2.2 s₁ s₂).hi 1000000000000

private def cap44976MatAdd (A B : List (List ℤ)) : List (List ℤ) :=
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      ((A.getD s₁.1 []).getD s₂.1 0) + ((B.getD s₁.1 []).getD s₂.1 0)
private def cap44976MatGet (A : List (List ℤ)) (s₁ s₂ : Fin 11) : ℤ := (A.getD s₁.1 []).getD s₂.1 0
private def cap44976L1Fold (xs : List Cap44976RBlk) : List (List ℤ) :=
  xs.foldl (fun acc b => cap44976MatAdd acc (cap44976BlkL1Mat b)) []

private lemma cap44976MatGet_add (A B : List (List ℤ)) (s₁ s₂ : Fin 11) :
    cap44976MatGet (cap44976MatAdd A B) s₁ s₂ = cap44976MatGet A s₁ s₂ + cap44976MatGet B s₁ s₂ := by
  unfold cap44976MatGet cap44976MatAdd
  simp [List.getD_eq_getElem]

private lemma cap44976MatGet_blkL1Mat (blk : Cap44976RBlk) (s₁ s₂ : Fin 11) :
    cap44976MatGet (cap44976BlkL1Mat blk) s₁ s₂ = cdivNat (cap44976BlkL1 blk s₁ s₂) 1000000000000 := by
  unfold cap44976MatGet cap44976BlkL1Mat cap44976BlkL1
  dsimp only
  simp [List.getD_eq_getElem]

private lemma cap44976MatGet_foldl (xs : List Cap44976RBlk) (init : List (List ℤ)) (s₁ s₂ : Fin 11) :
    cap44976MatGet (xs.foldl (fun acc b => cap44976MatAdd acc (cap44976BlkL1Mat b)) init) s₁ s₂ =
      cap44976MatGet init s₁ s₂ + (xs.map (fun b => cdivNat (cap44976BlkL1 b s₁ s₂) 1000000000000)).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, cap44976MatGet_add, cap44976MatGet_blkL1Mat]
    ring

def cap44976BlkCheck (blk : Cap44976RBlk) : Bool :=
  let r012 := k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  let ev := evalBlockMChunk10Fast blk.a blk.b blk.rc blk.W 10 16 35 (cap44976MaskBox blk.mid) r012.1 r012.2.1 cap44976PeMain
  decide (blk.lo ≤ ev.lo)

def cap44976BlkMetaOk (blk : Cap44976RBlk) : Bool :=
  decide (blk.a ≤ blk.b) && (decide (0 < blk.W) && (decide (blk.b ≤ 98264) && (decide (blk.W ≤ 1400) && (decide (blk.rc ≤ blk.a + blk.W) && (decide (blk.b ≤ blk.rc + blk.W + 1) && ((decide (blk.mid = 3) && (decide (85162 ≤ blk.a) && (decide (blk.b ≤ 87250)))) && (checkMpRadialEval 0 blk.sh0.1 blk.sh0.2.1 0 blk.a blk.b && (checkMpRadialEval 0 blk.sh0.2.2.1 blk.sh0.2.2.2 89197 blk.a blk.b && (checkMpRadialEval 1 blk.sh1.1 blk.sh1.2.1 89197 blk.a blk.b && (checkMpRadialEval 1 blk.sh1.2.2.1 blk.sh1.2.2.2 95599 blk.a blk.b && (checkMpRadialEval 2 blk.sh2.1 blk.sh2.2.1 95599 blk.a blk.b && (checkMpRadialEval 2 blk.sh2.2.2.1 blk.sh2.2.2.2 98264 blk.a blk.b))))))))))))

lemma cap44976RBlks_meta :
    0 < cap44976RBlks.length ∧
    (cap44976RBlks.getD 0 cap44976RBlkDef).a = 85162 ∧
    (cap44976RBlks.getD (cap44976RBlks.length - 1) cap44976RBlkDef).b = 87250 ∧
    (List.range (cap44976RBlks.length - 1)).all (fun i =>
      decide ((cap44976RBlks.getD i cap44976RBlkDef).b = (cap44976RBlks.getD (i + 1) cap44976RBlkDef).a)) = true ∧
    cap44976RBlks.all cap44976BlkMetaOk = true ∧
    (cap44976RBlks.map (fun b => b.lo)).sum = 44078338454919668467376299948314700948109 := by
  decide +kernel

private lemma cap44976RBlk_chk_0_a : cap44976BlkCheck (cap44976RBlks.getD 0 cap44976RBlkDef) = true := by decide +kernel
private lemma cap44976RBlk_chk_0_b : cap44976BlkCheck (cap44976RBlks.getD 1 cap44976RBlkDef) = true := by decide +kernel
private lemma cap44976RBlk_chk_0 : (List.range 2).all (fun j => cap44976BlkCheck (cap44976RBlks.getD (0 + j) cap44976RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap44976RBlk_chk_0_a, cap44976RBlk_chk_0_b⟩
private lemma cap44976RBlk_chk_1_a : cap44976BlkCheck (cap44976RBlks.getD 2 cap44976RBlkDef) = true := by decide +kernel
private lemma cap44976RBlk_chk_1_b : cap44976BlkCheck (cap44976RBlks.getD 3 cap44976RBlkDef) = true := by decide +kernel
private lemma cap44976RBlk_chk_1 : (List.range 2).all (fun j => cap44976BlkCheck (cap44976RBlks.getD (2 + j) cap44976RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap44976RBlk_chk_1_a, cap44976RBlk_chk_1_b⟩
private lemma cap44976RBlk_chk_2_a : cap44976BlkCheck (cap44976RBlks.getD 4 cap44976RBlkDef) = true := by decide +kernel
private lemma cap44976RBlk_chk_2_b : cap44976BlkCheck (cap44976RBlks.getD 5 cap44976RBlkDef) = true := by decide +kernel
private lemma cap44976RBlk_chk_2 : (List.range 2).all (fun j => cap44976BlkCheck (cap44976RBlks.getD (4 + j) cap44976RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap44976RBlk_chk_2_a, cap44976RBlk_chk_2_b⟩
private lemma cap44976RBlk_chk_3_a : cap44976BlkCheck (cap44976RBlks.getD 6 cap44976RBlkDef) = true := by decide +kernel
private lemma cap44976RBlk_chk_3_b : cap44976BlkCheck (cap44976RBlks.getD 7 cap44976RBlkDef) = true := by decide +kernel
private lemma cap44976RBlk_chk_3 : (List.range 2).all (fun j => cap44976BlkCheck (cap44976RBlks.getD (6 + j) cap44976RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap44976RBlk_chk_3_a, cap44976RBlk_chk_3_b⟩
private lemma cap44976RBlk_chk_4_a : cap44976BlkCheck (cap44976RBlks.getD 8 cap44976RBlkDef) = true := by decide +kernel
private lemma cap44976RBlk_chk_4_b : cap44976BlkCheck (cap44976RBlks.getD 9 cap44976RBlkDef) = true := by decide +kernel
private lemma cap44976RBlk_chk_4 : (List.range 2).all (fun j => cap44976BlkCheck (cap44976RBlks.getD (8 + j) cap44976RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap44976RBlk_chk_4_a, cap44976RBlk_chk_4_b⟩
private lemma cap44976RBlk_chk_5 : cap44976BlkCheck (cap44976RBlks.getD 10 cap44976RBlkDef) = true := by decide +kernel

lemma cap44976RBlks_all_chk : ∀ blk ∈ cap44976RBlks, cap44976BlkCheck blk = true := by
  have hlen : cap44976RBlks.length = 11 := by decide
  intro blk hblk
  rcases List.mem_iff_getElem.mp hblk with ⟨k, hk, rfl⟩
  rw [← List.getD_eq_getElem cap44976RBlks cap44976RBlkDef hk]
  by_cases h_0_6 : k < 6
  · by_cases h_0_3 : k < 2
    · have h := List.all_eq_true.mp cap44976RBlk_chk_0 (k - 0) (List.mem_range.mpr (by omega))
      rwa [show 0 + (k - 0) = k by omega] at h
    · by_cases h_1_3 : k < 4
      · have h := List.all_eq_true.mp cap44976RBlk_chk_1 (k - 2) (List.mem_range.mpr (by omega))
        rwa [show 2 + (k - 2) = k by omega] at h
      · have h := List.all_eq_true.mp cap44976RBlk_chk_2 (k - 4) (List.mem_range.mpr (by omega))
        rwa [show 4 + (k - 4) = k by omega] at h
  · by_cases h_3_6 : k < 8
    · have h := List.all_eq_true.mp cap44976RBlk_chk_3 (k - 6) (List.mem_range.mpr (by omega))
      rwa [show 6 + (k - 6) = k by omega] at h
    · by_cases h_4_6 : k < 10
      · have h := List.all_eq_true.mp cap44976RBlk_chk_4 (k - 8) (List.mem_range.mpr (by omega))
        rwa [show 8 + (k - 8) = k by omega] at h
      · rw [show k = 10 by omega]; exact cap44976RBlk_chk_5

private def cap44976RBd32List : List (List ℤ) := [
  [1081632275355893947, 144128155812058705997, 1103219896182718401204, 2894704764862570500491, 2308885885441503001490, 2044008871505736345464, 4902661688519383377823, 11779631982656103526060, 10059481375738036862727, 4394225468084345986115, 1462882619298601296420],
  [144128155812058693199, 21903282540224014145833, 178585761876036743254234, 467489976496605973776581, 397012213308154817176040, 344802436716608874285918, 776756398318099859455993, 1841410939314213478134904, 1616802175228285466126892, 713866823316752538322727, 204186856451373194677975],
  [1103219896182718298739, 178585761876036743154946, 1495375584084333692805477, 3910785980159172119218749, 3403158119848708014939475, 2934343256437974373651988, 6446955695445180505662393, 15197217314816986287194247, 13498912224206383055351638, 5986127478147676945910859, 1600395031143445441914629],
  [2894704764862570227673, 467489976496605973518131, 3910785980159172119100239, 10228044296012648572196207, 8892908447625567381928146, 7669688785927692728933915, 16865665957259548396438340, 39764916212860775626354971, 35306715544806250686932844, 15654437955368037048840307, 4195448330879052708139504],
  [2308885885441502780889, 397012213308154816956718, 3403158119848708014856334, 8892908447625567381975410, 7899100733505684217672860, 6770005016808358684281884, 14560097827467076626714444, 34151999379007569188221260, 30644058058963899788695921, 13639941256465507916026129, 3428972516082737443343867],
  [2044008871505736151895, 344802436716608874086725, 2934343256437974373557897, 7669688785927692728914512, 6770005016808358684223953, 5813248363942448342814235, 12583904688701550132894305, 29561989954650384067398726, 26442594609047089847151552, 11756555685316630294061354, 3012956297283860068574363],
  [4902661688519382916731, 776756398318099859004724, 6446955695445180505360139, 16865665957259548396172316, 14560097827467076626426630, 12583904688701550132745920, 27875587858225821109070374, 65833636741854581770794837, 58252960721541628286617932, 25795572803061230003969837, 7054324347574188772118580],
  [11779631982656102437497, 1841410939314213477031169, 15197217314816986286348774, 39764916212860775625389860, 34151999379007569187271806, 29561989954650384066790959, 65833636741854581770250776, 155666071982491331171620342, 137402610039791900974803277, 60788585076615626667385745, 16864158432431594242943710],
  [10059481375738035925677, 1616802175228285465176187, 13498912224206383054650289, 35306715544806250686194217, 30644058058963899787935685, 26442594609047089846698324, 58252960721541628286314865, 137402610039791900975195377, 121894454457605655400119556, 54028974218021586042479757, 14553040108313090465055165],
  [4394225468084345580032, 713866823316752537903968, 5986127478147676945628470, 15654437955368037048561877, 13639941256465507915737378, 11756555685316630293897278, 25795572803061230003913432, 60788585076615626667752616, 54028974218021586042650101, 23964878169789156965094901, 6383268882508046108664926],
  [1462882619298601163586, 204186856451373194566614, 1600395031143445441894678, 4195448330879052708226242, 3428972516082737443422975, 3012956297283860068653105, 7054324347574188772378086, 16864158432431594243712580, 14553040108313090465705157, 6383268882508046108935963, 2010364872643674470370851]
]
def cap44976RBd32 (s₁ s₂ : Fin 11) : ℤ := (cap44976RBd32List.getD s₁.1 []).getD s₂.1 0

lemma cap44976RBd32_nn : ∀ s₁ s₂ : Fin 11, 0 ≤ cap44976RBd32 s₁ s₂ := by decide +kernel

private def cap44976RowLe : List ℤ → List ℤ → Bool
  | [], _ => true
  | a :: as, b :: bs => decide (a ≤ b) && cap44976RowLe as bs
  | _ :: _, [] => false

private def cap44976MatLe : List (List ℤ) → List (List ℤ) → Bool
  | [], _ => true
  | r :: rs, s :: ss => cap44976RowLe r s && cap44976MatLe rs ss
  | _ :: _, [] => false

private lemma cap44976RowLe_getD : ∀ (r s : List ℤ) (j : ℕ),
    cap44976RowLe r s = true → 0 ≤ s.getD j 0 → r.getD j 0 ≤ s.getD j 0
  | [], _, _, _, h0 => by simpa using h0
  | a :: as, b :: bs, 0, h, _ => by
      simp only [cap44976RowLe, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa using h.1
  | a :: as, b :: bs, j + 1, h, h0 => by
      simp only [cap44976RowLe, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa using cap44976RowLe_getD as bs j h.2 (by simpa using h0)
  | _ :: _, [], _, h, _ => by simp [cap44976RowLe] at h

private lemma cap44976MatLe_get : ∀ (A B : List (List ℤ)) (i j : ℕ),
    cap44976MatLe A B = true → 0 ≤ (B.getD i []).getD j 0 →
    (A.getD i []).getD j 0 ≤ (B.getD i []).getD j 0
  | [], _, _, _, _, h0 => by simpa using h0
  | r :: rs, s :: ss, 0, j, h, h0 => by
      simp only [cap44976MatLe, Bool.and_eq_true] at h
      simpa using cap44976RowLe_getD r s j h.1 (by simpa using h0)
  | r :: rs, s :: ss, i + 1, j, h, h0 => by
      simp only [cap44976MatLe, Bool.and_eq_true] at h
      simpa using cap44976MatLe_get rs ss i j h.2 (by simpa using h0)
  | _ :: _, [], _, _, h, _ => by simp [cap44976MatLe] at h

private lemma cap44976L1Fold_ok : cap44976MatLe (cap44976L1Fold cap44976RBlks_0) cap44976RBd32List = true := by decide +kernel

lemma cap44976RBd32_sum_ok : ∀ s₁ s₂ : Fin 11, (cap44976RBlks.map (fun b => cdivNat (cap44976BlkL1 b s₁ s₂) 1000000000000)).sum ≤ cap44976RBd32 s₁ s₂ := by
  intro s₁ s₂
  have hle : cap44976MatGet (cap44976L1Fold cap44976RBlks_0) s₁ s₂ ≤ cap44976RBd32 s₁ s₂ :=
    cap44976MatLe_get (cap44976L1Fold cap44976RBlks_0) cap44976RBd32List s₁.1 s₂.1 cap44976L1Fold_ok (cap44976RBd32_nn s₁ s₂)
  have hfold := cap44976MatGet_foldl cap44976RBlks_0 [] s₁ s₂
  have h0 : cap44976MatGet [] s₁ s₂ = 0 := by simp [cap44976MatGet]
  change (cap44976RBlks_0.map (fun b => cdivNat (cap44976BlkL1 b s₁ s₂) 1000000000000)).sum ≤ cap44976RBd32 s₁ s₂
  unfold cap44976L1Fold at hle
  linarith

end PrimeGap186PhysicalIntegralBounds
