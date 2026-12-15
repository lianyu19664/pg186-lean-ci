import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap35265PeA
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap35265PeB

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186 Complex

def cap35265PeMain : List (ℕ × List CBox) := cap35265PeMainA ++ cap35265PeMainB

private def cap35265MaskBox : ℕ → IBox
  | 0 => maskOneBox | 1 => maskAlphaPlusBox | 2 => maskNegC2Box | 3 => maskC1Box | _ => maskC0Box

private structure Cap35265RBlk where
  a : ℕ
  b : ℕ
  rc : ℕ
  W : ℕ
  mid : ℕ
  sh0 : ℕ × ℕ × ℕ × ℕ
  sh1 : ℕ × ℕ × ℕ × ℕ
  sh2 : ℕ × ℕ × ℕ × ℕ
  lo : ℤ

private def cap35265RBlkDef : Cap35265RBlk := ⟨0, 0, 0, 1, 0, (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), 0⟩

private def cap35265RBlks_0 : List Cap35265RBlk := [
  ⟨87195, 87243, 87219, 24, 4, (0, 0, 1, 15), (1, 15, 1, 27), (1, 27, 1, 29), 7669053620102541910192546150495464111⟩,
  ⟨87243, 87476, 87359, 117, 4, (0, 0, 1, 14), (1, 14, 1, 27), (1, 27, 1, 29), 36390315635026137181531595715857685448⟩,
  ⟨87476, 87488, 87482, 6, 4, (0, 0, 1, 14), (1, 14, 1, 26), (1, 26, 1, 29), 1836686957444484788194211128835680688⟩,
  ⟨87488, 87708, 87598, 110, 4, (0, 0, 1, 13), (1, 13, 1, 26), (1, 26, 1, 29), 33024115776441673710425709094887040011⟩,
  ⟨87708, 87907, 87807, 100, 4, (0, 0, 1, 12), (1, 12, 1, 26), (1, 26, 1, 29), 28816933089452703353690856492927877352⟩,
  ⟨87907, 88086, 87996, 90, 4, (0, 0, 1, 11), (1, 11, 1, 26), (1, 26, 1, 29), 25070707115556345819403287022738723451⟩,
  ⟨88086, 88136, 88111, 25, 4, (0, 0, 1, 10), (1, 10, 1, 26), (1, 26, 1, 29), 6859980870164260447821564273298780211⟩,
  ⟨88136, 88247, 88191, 56, 4, (0, 0, 1, 10), (1, 10, 1, 26), (1, 26, 1, 28), 15007111027104747224812025661534683962⟩,
  ⟨88247, 88332, 88289, 43, 4, (0, 0, 1, 9), (1, 9, 1, 26), (1, 26, 1, 28), 11285780268372837199362477140865664879⟩,
  ⟨88332, 88392, 88362, 30, 4, (0, 0, 1, 9), (1, 9, 1, 25), (1, 25, 1, 28), 7859265360303952949026854965730628366⟩,
  ⟨88392, 88523, 88457, 66, 4, (0, 0, 1, 8), (1, 8, 1, 25), (1, 25, 1, 28), 16852792017987849004677067511408200392⟩,
  ⟨88523, 88641, 88582, 59, 4, (0, 0, 1, 7), (1, 7, 1, 25), (1, 25, 1, 28), 14822581838785180632064929216234682317⟩,
  ⟨88641, 88747, 88694, 53, 4, (0, 0, 1, 6), (1, 6, 1, 25), (1, 25, 1, 28), 13028277505280296820812962730723193892⟩,
  ⟨88747, 88843, 88795, 48, 4, (0, 0, 1, 5), (1, 5, 1, 25), (1, 25, 1, 28), 11566596485181387279342216771654927196⟩,
  ⟨88843, 88929, 88886, 43, 4, (0, 0, 1, 4), (1, 4, 1, 25), (1, 25, 1, 28), 10175331659673586169800723070170018743⟩,
  ⟨88929, 89007, 88968, 39, 4, (0, 0, 1, 3), (1, 3, 1, 25), (1, 25, 1, 28), 9077463743062421716108444060597533553⟩,
  ⟨89007, 89077, 89042, 35, 4, (0, 0, 1, 2), (1, 2, 1, 25), (1, 25, 1, 28), 8024661209561552384426214872891257802⟩,
  ⟨89077, 89103, 89090, 13, 4, (0, 0, 1, 1), (1, 1, 1, 25), (1, 25, 1, 28), 2951391126375972450460500445161161019⟩,
  ⟨89103, 89140, 89121, 19, 4, (0, 0, 1, 1), (1, 1, 1, 24), (1, 24, 1, 28), 4172893690014731202224017743909559447⟩,
  ⟨89140, 89191, 89165, 26, 4, (0, 0, 1, 0), (1, 0, 1, 24), (1, 24, 1, 28), 5699703642072962770554562952942138056⟩,
  ⟨89191, 89197, 89194, 3, 4, (0, 0, 1, 0), (1, 0, 1, 24), (1, 24, 1, 27), 666592602630234205450566456426837834⟩,
  ⟨89197, 89525, 89361, 164, 4, (0, 0, 0, 0), (0, 0, 1, 24), (1, 24, 1, 27), 35186900767551968649596844903592602136⟩
]
private def cap35265RBlks : List Cap35265RBlk := cap35265RBlks_0

private def cap35265BlkL1 (blk : Cap35265RBlk) (s₁ s₂ : Fin 11) : ℤ :=
  let mAbs := (cap35265MaskBox blk.mid).absHi
  let r012 := k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  (evalKernelL1BlockBox blk.a blk.b mAbs r012.2.2 s₁ s₂).hi

private def cap35265BlkL1Mat (blk : Cap35265RBlk) : List (List ℤ) :=
  let mAbs := (cap35265MaskBox blk.mid).absHi
  let r012 := k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      cdivNat (evalKernelL1BlockBox blk.a blk.b mAbs r012.2.2 s₁ s₂).hi 1000000000000

private def cap35265MatAdd (A B : List (List ℤ)) : List (List ℤ) :=
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      ((A.getD s₁.1 []).getD s₂.1 0) + ((B.getD s₁.1 []).getD s₂.1 0)
private def cap35265MatGet (A : List (List ℤ)) (s₁ s₂ : Fin 11) : ℤ := (A.getD s₁.1 []).getD s₂.1 0
private def cap35265L1Fold (xs : List Cap35265RBlk) : List (List ℤ) :=
  xs.foldl (fun acc b => cap35265MatAdd acc (cap35265BlkL1Mat b)) []

private lemma cap35265MatGet_add (A B : List (List ℤ)) (s₁ s₂ : Fin 11) :
    cap35265MatGet (cap35265MatAdd A B) s₁ s₂ = cap35265MatGet A s₁ s₂ + cap35265MatGet B s₁ s₂ := by
  unfold cap35265MatGet cap35265MatAdd
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rfl

private lemma cap35265MatGet_blkL1Mat (blk : Cap35265RBlk) (s₁ s₂ : Fin 11) :
    cap35265MatGet (cap35265BlkL1Mat blk) s₁ s₂ = cdivNat (cap35265BlkL1 blk s₁ s₂) 1000000000000 := by
  unfold cap35265MatGet cap35265BlkL1Mat cap35265BlkL1
  dsimp only
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rfl

private lemma cap35265MatGet_foldl (xs : List Cap35265RBlk) (init : List (List ℤ)) (s₁ s₂ : Fin 11) :
    cap35265MatGet (xs.foldl (fun acc b => cap35265MatAdd acc (cap35265BlkL1Mat b)) init) s₁ s₂ =
      cap35265MatGet init s₁ s₂ + (xs.map (fun b => cdivNat (cap35265BlkL1 b s₁ s₂) 1000000000000)).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, cap35265MatGet_add, cap35265MatGet_blkL1Mat]
    ring

private def cap35265BlkCheck (blk : Cap35265RBlk) : Bool :=
  let r012 := k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  let ev := evalBlockMChunk10Tight blk.a blk.b blk.rc blk.W 10 16 35 (cap35265MaskBox blk.mid) r012.1 r012.2.1 cap35265PeMain
  decide (blk.lo ≤ ev.lo)

private def cap35265BlkMetaOk (blk : Cap35265RBlk) : Bool :=
  decide (blk.a ≤ blk.b) && (decide (0 < blk.W) && (decide (blk.b ≤ 98264) && (decide (blk.W ≤ 1400) && (decide (blk.rc ≤ blk.a + blk.W) && (decide (blk.b ≤ blk.rc + blk.W + 1) && ((decide (blk.mid = 4) && (decide (87195 ≤ blk.a) && (decide (blk.b ≤ 89525)))) && (checkMpRadialEval 0 blk.sh0.1 blk.sh0.2.1 0 blk.a blk.b && (checkMpRadialEval 0 blk.sh0.2.2.1 blk.sh0.2.2.2 89197 blk.a blk.b && (checkMpRadialEval 1 blk.sh1.1 blk.sh1.2.1 89197 blk.a blk.b && (checkMpRadialEval 1 blk.sh1.2.2.1 blk.sh1.2.2.2 95599 blk.a blk.b && (checkMpRadialEval 2 blk.sh2.1 blk.sh2.2.1 95599 blk.a blk.b && (checkMpRadialEval 2 blk.sh2.2.2.1 blk.sh2.2.2.2 98264 blk.a blk.b))))))))))))

private lemma cap35265RBlks_meta :
    0 < cap35265RBlks.length ∧
    (cap35265RBlks.getD 0 cap35265RBlkDef).a = 87195 ∧
    (cap35265RBlks.getD (cap35265RBlks.length - 1) cap35265RBlkDef).b = 89525 ∧
    (List.range (cap35265RBlks.length - 1)).all (fun i =>
      decide ((cap35265RBlks.getD i cap35265RBlkDef).b = (cap35265RBlks.getD (i + 1) cap35265RBlkDef).a)) = true ∧
    cap35265RBlks.all cap35265BlkMetaOk = true ∧
    (cap35265RBlks.map (fun b => b.lo)).sum = 306045136008147827869980178382884340866 := by
  decide +kernel

private lemma cap35265RBlk_chk_0 : (List.range 2).all (fun j => cap35265BlkCheck (cap35265RBlks.getD (0 + j) cap35265RBlkDef)) = true := by decide +kernel
private lemma cap35265RBlk_chk_1 : (List.range 2).all (fun j => cap35265BlkCheck (cap35265RBlks.getD (2 + j) cap35265RBlkDef)) = true := by decide +kernel
private lemma cap35265RBlk_chk_2 : (List.range 2).all (fun j => cap35265BlkCheck (cap35265RBlks.getD (4 + j) cap35265RBlkDef)) = true := by decide +kernel
private lemma cap35265RBlk_chk_3 : (List.range 2).all (fun j => cap35265BlkCheck (cap35265RBlks.getD (6 + j) cap35265RBlkDef)) = true := by decide +kernel
private lemma cap35265RBlk_chk_4 : (List.range 2).all (fun j => cap35265BlkCheck (cap35265RBlks.getD (8 + j) cap35265RBlkDef)) = true := by decide +kernel
private lemma cap35265RBlk_chk_5 : (List.range 2).all (fun j => cap35265BlkCheck (cap35265RBlks.getD (10 + j) cap35265RBlkDef)) = true := by decide +kernel
private lemma cap35265RBlk_chk_6 : (List.range 2).all (fun j => cap35265BlkCheck (cap35265RBlks.getD (12 + j) cap35265RBlkDef)) = true := by decide +kernel
private lemma cap35265RBlk_chk_7 : (List.range 2).all (fun j => cap35265BlkCheck (cap35265RBlks.getD (14 + j) cap35265RBlkDef)) = true := by decide +kernel
private lemma cap35265RBlk_chk_8 : (List.range 2).all (fun j => cap35265BlkCheck (cap35265RBlks.getD (16 + j) cap35265RBlkDef)) = true := by decide +kernel
private lemma cap35265RBlk_chk_9 : (List.range 2).all (fun j => cap35265BlkCheck (cap35265RBlks.getD (18 + j) cap35265RBlkDef)) = true := by decide +kernel
private lemma cap35265RBlk_chk_10 : (List.range 2).all (fun j => cap35265BlkCheck (cap35265RBlks.getD (20 + j) cap35265RBlkDef)) = true := by decide +kernel

private lemma cap35265RBlks_all_chk : ∀ blk ∈ cap35265RBlks, cap35265BlkCheck blk = true := by
  have hlen : cap35265RBlks.length = 22 := by decide
  intro blk hblk
  rcases List.mem_iff_getElem.mp hblk with ⟨k, hk, rfl⟩
  rw [← List.getD_eq_getElem cap35265RBlks cap35265RBlkDef hk]
  by_cases h_0_11 : k < 10
  · by_cases h_0_5 : k < 4
    · by_cases h_0_2 : k < 2
      · have h := List.all_eq_true.mp cap35265RBlk_chk_0 (k - 0) (List.mem_range.mpr (by omega))
        rwa [show 0 + (k - 0) = k by omega] at h
      · have h := List.all_eq_true.mp cap35265RBlk_chk_1 (k - 2) (List.mem_range.mpr (by omega))
        rwa [show 2 + (k - 2) = k by omega] at h
    · by_cases h_2_5 : k < 6
      · have h := List.all_eq_true.mp cap35265RBlk_chk_2 (k - 4) (List.mem_range.mpr (by omega))
        rwa [show 4 + (k - 4) = k by omega] at h
      · by_cases h_3_5 : k < 8
        · have h := List.all_eq_true.mp cap35265RBlk_chk_3 (k - 6) (List.mem_range.mpr (by omega))
          rwa [show 6 + (k - 6) = k by omega] at h
        · have h := List.all_eq_true.mp cap35265RBlk_chk_4 (k - 8) (List.mem_range.mpr (by omega))
          rwa [show 8 + (k - 8) = k by omega] at h
  · by_cases h_5_11 : k < 16
    · by_cases h_5_8 : k < 12
      · have h := List.all_eq_true.mp cap35265RBlk_chk_5 (k - 10) (List.mem_range.mpr (by omega))
        rwa [show 10 + (k - 10) = k by omega] at h
      · by_cases h_6_8 : k < 14
        · have h := List.all_eq_true.mp cap35265RBlk_chk_6 (k - 12) (List.mem_range.mpr (by omega))
          rwa [show 12 + (k - 12) = k by omega] at h
        · have h := List.all_eq_true.mp cap35265RBlk_chk_7 (k - 14) (List.mem_range.mpr (by omega))
          rwa [show 14 + (k - 14) = k by omega] at h
    · by_cases h_8_11 : k < 18
      · have h := List.all_eq_true.mp cap35265RBlk_chk_8 (k - 16) (List.mem_range.mpr (by omega))
        rwa [show 16 + (k - 16) = k by omega] at h
      · by_cases h_9_11 : k < 20
        · have h := List.all_eq_true.mp cap35265RBlk_chk_9 (k - 18) (List.mem_range.mpr (by omega))
          rwa [show 18 + (k - 18) = k by omega] at h
        · have h := List.all_eq_true.mp cap35265RBlk_chk_10 (k - 20) (List.mem_range.mpr (by omega))
          rwa [show 20 + (k - 20) = k by omega] at h

private def cap35265RBd32List : List (List ℤ) := [
  [97558197426565182, 7094090099245122614, 29174421193715667901, 77078770673290860152, 32240580256307687075, 28838120536878566616, 172210537741990423501, 475124294726279905920, 285106945141905001558, 115332289874084383385, 119493407473793222229],
  [7094090099245092391, 524892442432853189795, 2224956961143219323139, 5879587420887961700898, 2408943139622740095348, 2309116537137070681198, 12919126541311024737664, 35413740421580586371982, 21664710528890008669913, 8787751035841506855409, 8690371557443788224057],
  [29174421193715539448, 2224956961143219225993, 9917535386472507221641, 26215974115534011300713, 10492615775395836659600, 11076119691624816103446, 56062079175140377634316, 152015465178164401401119, 96006184314378737828170, 39116568254770658373641, 35752689634026003122734],
  [77078770673290536387, 5879587420887961413365, 26215974115534011145604, 69299527501426045544943, 27708241384150804253825, 29290528424691581993505, 148169429940830093028175, 401742020843559165828988, 253774042060653323318588, 103399001017221485980281, 94457760165574816509674],
  [32240580256307581427, 2408943139622740015357, 10492615775395836633260, 27708241384150804374561, 14542474622312636978751, 11433421027263329968883, 60067284787176836737452, 163702053635486197298291, 101745912984719738450939, 41500437711240391866898, 39637871104363779550465],
  [28838120536878439558, 2309116537137070575342, 11076119691624816079682, 29290528424691582152401, 11433421027263329999529, 13573269170224594769327, 60277228114013535899797, 160830658975308216148042, 106357410149947004777652, 43606141164452550909520, 35366889804424086048786],
  [172210537741989729687, 12919126541311024059992, 56062079175140377062231, 148169429940830092431069, 60067284787176836210850, 60277228114013535378201, 321450337121720951634565, 876715972899372875152512, 544380763367093606030055, 221280765721135179983604, 210998026367457046552032],
  [475124294726277986786, 35413740421580584512306, 152015465178164399629762, 401742020843559163633679, 163702053635486195605544, 160830658975308214476641, 876715972899372873949173, 2396748562881796431406481, 1477994940157576200552961, 600195712112717913961738, 582091407339440655138789],
  [285106945141903808129, 21664710528890007489177, 96006184314378736751300, 253774042060653322071989, 101745912984719737483485, 106357410149947003771925, 544380763367093605465199, 1477994940157576201138446, 930004170166571382086229, 378722440521781264635537, 349372804823125220282203],
  [115332289874083893133, 8787751035841506389761, 39116568254770658002797, 103399001017221485668754, 41500437711240391545789, 43606141164452550578357, 221280765721135180167158, 600195712112717915324789, 378722440521781265359850, 154291219030997905476076, 141339757086270945972063],
  [119493407473792758746, 8690371557443787804483, 35752689634026002810808, 94457760165574816239343, 39637871104363779266346, 35366889804424085762018, 210998026367457046916931, 582091407339440656862440, 349372804823125221197668, 141339757086270946068457, 146366997819595535531006]
]
private def cap35265RBd32 (s₁ s₂ : Fin 11) : ℤ := (cap35265RBd32List.getD s₁.1 []).getD s₂.1 0

private lemma cap35265RBd32_nn : ∀ s₁ s₂ : Fin 11, 0 ≤ cap35265RBd32 s₁ s₂ := by decide +kernel

private lemma cap35265L1Fold_ok : (List.finRange 11).all (fun s₁ => (List.finRange 11).all (fun s₂ => decide (cap35265MatGet (cap35265L1Fold cap35265RBlks_0) s₁ s₂ ≤ cap35265RBd32 s₁ s₂))) = true := by decide +kernel

private lemma cap35265RBd32_sum_ok : ∀ s₁ s₂ : Fin 11, (cap35265RBlks.map (fun b => cdivNat (cap35265BlkL1 b s₁ s₂) 1000000000000)).sum ≤ cap35265RBd32 s₁ s₂ := by
  intro s₁ s₂
  have hle := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp cap35265L1Fold_ok s₁ (List.mem_finRange s₁)) s₂ (List.mem_finRange s₂))
  have hfold := cap35265MatGet_foldl cap35265RBlks_0 [] s₁ s₂
  have h0 : cap35265MatGet [] s₁ s₂ = 0 := by simp [cap35265MatGet]
  change (cap35265RBlks_0.map (fun b => cdivNat (cap35265BlkL1 b s₁ s₂) 1000000000000)).sum ≤ cap35265RBd32 s₁ s₂
  unfold cap35265L1Fold at hle
  linarith

private lemma cap35265PeMain_mem :
    ∀ pair ∈ cap35265PeMain, pair.1 < 112 ∧ ∀ e < 13,
      (pair.2.getD e (CBox.ofIBox (IBox.ofInt 0))).mem
        (((10 : ℝ) ^ e : ℂ) * shellGenPolyN 89525 (fun j => 8 * normWeightLo 35265 j) e
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1)) := by
  intro pair hp
  rcases List.mem_append.mp hp with hA | hB
  · exact cap35265PeMainA_mem pair hA
  · exact cap35265PeMainB_mem pair hB

private lemma cap35265PeMain_idx : cap35265PeMain.map Prod.fst = List.range 94 := by decide +kernel

private noncomputable def cap35265MaskVal : ℕ → ℝ
  | 0 => 1 | 1 => jAlphaPlus | 2 => -jC2 | 3 => jC1 | _ => jC0

private lemma cap35265Mask_mem (id : ℕ) : (cap35265MaskBox id).mem (cap35265MaskVal id) := by
  match id with
  | 0 => exact mem_maskOneBox
  | 1 => exact mem_maskAlphaPlusBox
  | 2 => exact mem_maskNegC2Box
  | 3 => exact mem_maskC1Box
  | _ + 4 => exact mem_maskC0Box

private lemma cap35265Mask_eq (id a b : ℕ) (h : id = 4 ∧ 87195 ≤ a ∧ b ≤ 89525) :
    ∀ r ∈ Finset.Ico a b, (if 87195 ≤ r ∧ r < 89525 then jC0 else 0) = cap35265MaskVal id := by
  intro r hr; rw [Finset.mem_Ico] at hr; rcases h with ⟨rfl, ha, hb⟩
  simp [cap35265MaskVal, show 87195 ≤ r ∧ r < 89525 by omega]

private def cap35265Mid1List : List ℤ := [1441387771697281, 1179944682619509, 966966991264427, 793276467572010, 651469913159384, 535568763287324, 440739154066516, 363068166049864, 299384744168739, 247115949403761, 204171951999387, 168853617457266, 139777938689526, 115817994393037, 96054542901044, 79736970420681, 66251702730763, 55096641463661, 45860566899759, 38206350303966, 31857325180519, 26586219286395, 22206155853428, 18563330798288, 15531024686209, 13004747887370, 10898269457546, 9140358013388, 7672118801110, 6444813328004, 5418073297471, 4558432928656, 3838121912934, 3234082083172, 2727150421080, 2301387377290, 1943523527882, 1642503265734, 1389108503895, 1175645574322, 995689314399, 843869974351, 715696031743, 607407682134, 515855179372, 438397929366]
private def cap35265Mid1Bound (m : ℕ) : ℤ := cap35265Mid1List.getD (m - 94) 0

private lemma cap35265Mid1_chk_0 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (0 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (0 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_1 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (2 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (2 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_2 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (4 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (4 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_3 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (6 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (6 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_4 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (8 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (8 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_5 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (10 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (10 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_6 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (12 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (12 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_7 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (14 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (14 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_8 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (16 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (16 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_9 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (18 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (18 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_10 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (20 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (20 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_11 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (22 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (22 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_12 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (24 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (24 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_13 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (26 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (26 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_14 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (28 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (28 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_15 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (30 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (30 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_16 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (32 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (32 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_17 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (34 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (34 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_18 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (36 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (36 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_19 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (38 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (38 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_20 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (40 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (40 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_21 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (42 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (42 + j)))) = true := by decide +kernel
private lemma cap35265Mid1_chk_22 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 (94 + (44 + j)) cap35265TailBlocks)).hi ≤ cap35265Mid1Bound (94 + (44 + j)))) = true := by decide +kernel

private lemma cap35265Mid1_all_ok : ∀ m ∈ Finset.Ico 94 140, (evalMid1TermBoxMid cap35265RBd32 (evalCapPeMidFull140 m cap35265TailBlocks)).hi ≤ cap35265Mid1Bound m := by
  intro m hm; rw [Finset.mem_Ico] at hm
  set i := m - 94
  have hmi : 94 + i = m := by omega
  rw [← hmi]
  by_cases h_0_23 : i < 22
  · by_cases h_0_11 : i < 10
    · by_cases h_0_5 : i < 4
      · by_cases h_0_2 : i < 2
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_0 (i - 0) (List.mem_range.mpr (by omega)))
          rwa [show 0 + (i - 0) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_1 (i - 2) (List.mem_range.mpr (by omega)))
          rwa [show 2 + (i - 2) = i by omega] at h
      · by_cases h_2_5 : i < 6
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_2 (i - 4) (List.mem_range.mpr (by omega)))
          rwa [show 4 + (i - 4) = i by omega] at h
        · by_cases h_3_5 : i < 8
          · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_3 (i - 6) (List.mem_range.mpr (by omega)))
            rwa [show 6 + (i - 6) = i by omega] at h
          · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_4 (i - 8) (List.mem_range.mpr (by omega)))
            rwa [show 8 + (i - 8) = i by omega] at h
    · by_cases h_5_11 : i < 16
      · by_cases h_5_8 : i < 12
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_5 (i - 10) (List.mem_range.mpr (by omega)))
          rwa [show 10 + (i - 10) = i by omega] at h
        · by_cases h_6_8 : i < 14
          · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_6 (i - 12) (List.mem_range.mpr (by omega)))
            rwa [show 12 + (i - 12) = i by omega] at h
          · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_7 (i - 14) (List.mem_range.mpr (by omega)))
            rwa [show 14 + (i - 14) = i by omega] at h
      · by_cases h_8_11 : i < 18
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_8 (i - 16) (List.mem_range.mpr (by omega)))
          rwa [show 16 + (i - 16) = i by omega] at h
        · by_cases h_9_11 : i < 20
          · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_9 (i - 18) (List.mem_range.mpr (by omega)))
            rwa [show 18 + (i - 18) = i by omega] at h
          · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_10 (i - 20) (List.mem_range.mpr (by omega)))
            rwa [show 20 + (i - 20) = i by omega] at h
  · by_cases h_11_23 : i < 34
    · by_cases h_11_17 : i < 28
      · by_cases h_11_14 : i < 24
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_11 (i - 22) (List.mem_range.mpr (by omega)))
          rwa [show 22 + (i - 22) = i by omega] at h
        · by_cases h_12_14 : i < 26
          · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_12 (i - 24) (List.mem_range.mpr (by omega)))
            rwa [show 24 + (i - 24) = i by omega] at h
          · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_13 (i - 26) (List.mem_range.mpr (by omega)))
            rwa [show 26 + (i - 26) = i by omega] at h
      · by_cases h_14_17 : i < 30
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_14 (i - 28) (List.mem_range.mpr (by omega)))
          rwa [show 28 + (i - 28) = i by omega] at h
        · by_cases h_15_17 : i < 32
          · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_15 (i - 30) (List.mem_range.mpr (by omega)))
            rwa [show 30 + (i - 30) = i by omega] at h
          · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_16 (i - 32) (List.mem_range.mpr (by omega)))
            rwa [show 32 + (i - 32) = i by omega] at h
    · by_cases h_17_23 : i < 40
      · by_cases h_17_20 : i < 36
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_17 (i - 34) (List.mem_range.mpr (by omega)))
          rwa [show 34 + (i - 34) = i by omega] at h
        · by_cases h_18_20 : i < 38
          · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_18 (i - 36) (List.mem_range.mpr (by omega)))
            rwa [show 36 + (i - 36) = i by omega] at h
          · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_19 (i - 38) (List.mem_range.mpr (by omega)))
            rwa [show 38 + (i - 38) = i by omega] at h
      · by_cases h_20_23 : i < 42
        · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_20 (i - 40) (List.mem_range.mpr (by omega)))
          rwa [show 40 + (i - 40) = i by omega] at h
        · by_cases h_21_23 : i < 44
          · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_21 (i - 42) (List.mem_range.mpr (by omega)))
            rwa [show 42 + (i - 42) = i by omega] at h
          · have h := of_decide_eq_true (List.all_eq_true.mp cap35265Mid1_chk_22 (i - 44) (List.mem_range.mpr (by omega)))
            rwa [show 44 + (i - 44) = i by omega] at h

private lemma cap35265Mid1_sum : ∑ m ∈ Finset.Ico 94 140, cap35265Mid1Bound m = 8123000188843963 := by decide +kernel
private lemma cap35265Mid2_ok : (evalMid2BoundBox140 cap35265RBd32).hi ≤ 512487101 := by decide +kernel
private lemma cap35265Hi_ok : (evalHiBoundBox cap35265RBd32).hi ≤ 1959207821 := by decide +kernel
private lemma cap35265Alias_ok : (evalAliasBoundBox cap35265RBd32).hi ≤ 1960698287 := by decide +kernel

theorem cap35265_lower : (702645106 : ℝ) / (10 : ℝ) ^ 9 ≤ jCapSum 89525 (normWeightLo 35265) jWeight35265 := by
  have hmeta := cap35265RBlks_meta
  have hW0 : ∀ s₁ s₂ r, r < 87195 ∨ 89525 ≤ r → jWeight35265 s₁ s₂ r = 0 := by
    intro s₁ s₂ r hr; unfold jWeight35265
    have hnot : ¬ (87195 ≤ r ∧ r < 89525) := by omega
    simp [hnot]
  have hblk_re : ∀ b ∈ cap35265RBlks.map (fun blk => (blk.a, blk.b, blk.lo)),
      (b.2.2 : ℝ) / (iScale : ℝ) ≤
      (cap35265PeMain.map (fun pair =>
        (if pair.1 = 0 then (1 : ℝ) else 2) *
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Ico b.1 b.2.1, (((jWeight35265 s₁ s₂ r / (10 : ℝ) ^ 20 : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) *
          (((pairTuples39 s₁ s₂).map (fun q =>
            (q.1 : ℂ) * blockGenPoly39 89525 (fun j => 8 * normWeightLo 35265 j) q.2
              (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum))).re)).sum := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨blk, hblk, rfl⟩
    have hm_ok := List.all_eq_true.mp hmeta.2.2.2.2.1 blk hblk
    unfold cap35265BlkMetaOk at hm_ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hm_ok
    rcases hm_ok with ⟨hab, hW, hb98, hWle, hrc1, hrc2, hmask, hsh0A, hsh0B, hsh1A, hsh1B, hsh2A, hsh2B⟩
    have hchk := of_decide_eq_true (cap35265RBlks_all_chk blk hblk)
    unfold cap35265BlkCheck at hchk
    dsimp only at hchk
    have hdist := dist_le_of_bounds hrc1 hrc2
    have hmeq := cap35265Mask_eq blk.mid blk.a blk.b hmask
    rcases mem_k012PolyBox hW hdist hsh0A hsh0B hsh1A hsh1B hsh2A hsh2B (L := 10) with ⟨p012, hlen012, hp012, herr012, _, hk012, _⟩
    have hev := mem_evalBlockMChunk10Tight (N_tr := 89525) hab hW hb98 hWle (by decide) hdist (cap35265Mask_mem blk.mid) hlen012 hp012 herr012 hk012 cap35265PeMain cap35265PeMain_mem
    have hlo_le := (div_le_div_of_nonneg_right (Int.cast_le.mpr hchk) iScale_pos.le).trans hev.1
    refine hlo_le.trans_eq (congrArg List.sum (List.map_congr_left fun pair _ => ?_))
    congr 1
    refine congrArg Complex.re (Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_)
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    congr 1
    exact congrArg Complex.ofReal (by unfold jWeight35265; rw [hmeq r hr]; ring)
  have hmain_sc : (306045136008147827869980178382884340866 : ℝ) / (iScale : ℝ) ≤
      ∑ m ∈ Finset.range 94, (if m = 0 then (1 : ℝ) else 2) *
        (jFreqTerm (2 * jH) (7 / 20000) 89525 (fun j => 8 * normWeightLo 35265 j)
          (fun s₁ s₂ r => jWeight35265 s₁ s₂ r / (10 : ℝ) ^ 20) m).re := by
    have h1 := sum_block_re_ge_jFreqTerm20 (N_tr := 89525) (K := 94) (A0 := 87195) (B0 := 89525)
      (by decide) (by decide) hW0 cap35265PeMain cap35265PeMain_idx
      (cap35265RBlks.map (fun blk => (blk.a, blk.b, blk.lo)))
      (by simp [hmeta.1])
      (by have h := hmeta.2.1; rw [List.getD_eq_getElem _ _ (by simp [hmeta.1]), List.getElem_map]; rw [List.getD_eq_getElem _ _ hmeta.1] at h; exact h)
      (by have hne := hmeta.1; have h := hmeta.2.2.1; rw [List.length_map, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]; rw [List.getD_eq_getElem _ _ (by omega)] at h; exact h)
      (fun b hb => by rcases List.mem_map.mp hb with ⟨blk, hblk, rfl⟩; have hm := List.all_eq_true.mp hmeta.2.2.2.2.1 blk hblk; unfold cap35265BlkMetaOk at hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.1)
      (fun i hi => by
        have hi' : i + 1 < cap35265RBlks.length := by simpa using hi
        have hl := of_decide_eq_true (List.all_eq_true.mp hmeta.2.2.2.1 i (List.mem_range.mpr (by omega)))
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hl
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_map]; exact hl)
      hblk_re
    have hsum_eq : ((cap35265RBlks.map (fun blk => (blk.a, blk.b, blk.lo))).map (fun b => b.2.2)).sum = 306045136008147827869980178382884340866 := by
      simpa [List.map_map] using hmeta.2.2.2.2.2
    rwa [hsum_eq] at h1
  have hblk_l1 : ∀ b ∈ cap35265RBlks.map (fun blk => (blk.a, blk.b, cap35265BlkL1 blk)), ∀ s₁ s₂ : Fin 11,
      ∑ r ∈ Finset.Ico b.1 b.2.1, |jWeight35265 s₁ s₂ r / (10 : ℝ) ^ 20| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤
        (b.2.2 s₁ s₂ : ℝ) / (iScale : ℝ) := by
    intro b hb s₁ s₂
    rcases List.mem_map.mp hb with ⟨blk, hblk, rfl⟩
    have hm_ok := List.all_eq_true.mp hmeta.2.2.2.2.1 blk hblk
    unfold cap35265BlkMetaOk at hm_ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hm_ok
    rcases hm_ok with ⟨hab, hW, hb98, hWle, hrc1, hrc2, hmask, hsh0A, hsh0B, hsh1A, hsh1B, hsh2A, hsh2B⟩
    have hdist := dist_le_of_bounds hrc1 hrc2
    have hmeq := cap35265Mask_eq blk.mid blk.a blk.b hmask
    have hmask_abs := IBox.abs_le_absHi (cap35265Mask_mem blk.mid)
    have hmask_nn : (0 : ℤ) ≤ (cap35265MaskBox blk.mid).absHi := by
      have h := (abs_nonneg (cap35265MaskVal blk.mid)).trans hmask_abs
      rw [le_div_iff₀ iScale_pos, zero_mul] at h; exact_mod_cast h
    rcases mem_k012PolyBox hW hdist hsh0A hsh0B hsh1A hsh1B hsh2A hsh2B (L := 10) with ⟨_, _, _, _, hk_nn, _, hkmax⟩
    have hl1 := mem_evalKernelL1BlockBox hab hb98 hmask_nn hmask_abs hk_nn hkmax s₁ s₂
    refine (le_of_eq (Finset.sum_congr rfl fun r hr => ?_)).trans hl1
    congr 1; exact congrArg abs (by unfold jWeight35265; rw [hmeq r hr]; ring)
  have hR : ∀ s₁ s₂ : Fin 11, ∑ r ∈ Finset.range 89525, |jWeight35265 s₁ s₂ r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤
      ((cap35265RBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) * (10 : ℝ) ^ 32 := by
    refine sum_rBd32_of_l1_blocks (N_tr := 89525) (A0 := 87195) (B0 := 89525) (by decide) (by decide) hW0
      (cap35265RBlks.map (fun blk => (blk.a, blk.b, cap35265BlkL1 blk)))
      (by simp [hmeta.1])
      (by have h := hmeta.2.1; rw [List.getD_eq_getElem _ _ (by simp [hmeta.1]), List.getElem_map]; rw [List.getD_eq_getElem _ _ hmeta.1] at h; exact h)
      (by have hne := hmeta.1; have h := hmeta.2.2.1; rw [List.length_map, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]; rw [List.getD_eq_getElem _ _ (by omega)] at h; exact h)
      (fun b hb => by rcases List.mem_map.mp hb with ⟨blk, hblk, rfl⟩; have hm := List.all_eq_true.mp hmeta.2.2.2.2.1 blk hblk; unfold cap35265BlkMetaOk at hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.1)
      (fun i hi => by
        have hi' : i + 1 < cap35265RBlks.length := by simpa using hi
        have hl := of_decide_eq_true (List.all_eq_true.mp hmeta.2.2.2.1 i (List.mem_range.mpr (by omega)))
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hl
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_map]; exact hl)
      hblk_l1 cap35265RBd32 (fun s₁ s₂ => by simpa [List.map_map] using cap35265RBd32_sum_ok s₁ s₂)
  have hb : ∀ m ∈ Finset.Ico 94 140,
      ‖jFreqTerm (2 * jH) (7 / 20000) 89525 (normWeightLo 35265) jWeight35265 m‖ ≤ (cap35265Mid1Bound m : ℝ) / (iScale : ℝ) := by
    intro m hm
    have hm140 : m < 140 := (Finset.mem_Ico.mp hm).2
    have htmeta := cap35265Tail_meta
    have htlink : ∀ i, i + 1 < cap35265TailBlocks.length →
        (cap35265TailBlocks.getD i (0, 0, 0, [])).2.1 = (cap35265TailBlocks.getD (i + 1) (0, 0, 0, [])).1 := fun i hi =>
      of_decide_eq_true (List.all_eq_true.mp htmeta.2.2.2 i (List.mem_range.mpr (by omega)))
    have hpe7 := (mem_evalCapPeMidFull140 (N_tr := 89525) hm140 (by decide) (normWeightLo_nonneg 35265) (fun j hj => normWeightLo_eq_of_lt (by decide : 0 < 35265) (lt_of_lt_of_le hj (by decide)))
      htmeta.1 htmeta.2.1 htmeta.2.2.1 htlink (fun blk hblk => by
        have h := cap35265TailBlocks_mem blk hblk
        exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)).2
    have hbd := mem_evalMid1TermBoxMid (C := 35265) (N_tr := 89525) (by decide) (normWeightLo_nonneg 35265) (normWeightLo_le (by decide : 0 < 35265)) (fun j hj => normWeightLo_eq_of_lt (by decide : 0 < 35265) (lt_of_lt_of_le hj (by decide)))
      jWeight35265 cap35265RBd32_nn hR hpe7
    exact hbd.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (cap35265Mid1_all_ok m hm)) iScale_pos.le)
  refine certifyCapLower_scale1 (C := 35265) (N_tr := 89525) (K := 94)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (normWeightLo_nonneg 35265) (fun _ _ h => normWeightLo_antitone (by decide : 0 < 35265) h) (jW0Lo_le (by decide : 0 < 35265)) (normWeightLo_le (by decide : 0 < 35265)) (fun j hj => normWeightLo_eq_of_lt (by decide : 0 < 35265) (lt_of_lt_of_le hj (by decide)))
    jWeight35265 cap35265RBd32 cap35265RBd32_nn hR hmain_sc hb ?_
  rw [cap35265Mid1_sum]
  have hm2 : ((evalMid2BoundBox140 cap35265RBd32).hi : ℝ) / (iScale : ℝ) ≤ (512487101 : ℝ) / (iScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr cap35265Mid2_ok) iScale_pos.le
  have hhi : ((evalHiBoundBox cap35265RBd32).hi : ℝ) / (iScale : ℝ) ≤ (1959207821 : ℝ) / (iScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr cap35265Hi_ok) iScale_pos.le
  have hal : ((evalAliasBoundBox cap35265RBd32).hi : ℝ) / (iScale : ℝ) ≤ (1960698287 : ℝ) / (iScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr cap35265Alias_ok) iScale_pos.le
  have hnum : (702645106 : ℝ) / (10 : ℝ) ^ 9 ≤
      (1 / ((2 * jH : ℕ) : ℝ)) * (((10 : ℝ) ^ 20 / (8 : ℝ) ^ 39) * ((306045136008147827869980178382884340866 : ℝ) / (iScale : ℝ))) -
      (1 / ((2 * jH : ℕ) : ℝ)) * (2 * ((8123000188843963 : ℤ) : ℝ) / (iScale : ℝ)) -
      (512487101 : ℝ) / (iScale : ℝ) -
      (1959207821 : ℝ) / (iScale : ℝ) -
      (1960698287 : ℝ) / (iScale : ℝ) := by
    unfold jH iScale; norm_num
  linarith

end PrimeGap186PhysicalIntegralBounds
