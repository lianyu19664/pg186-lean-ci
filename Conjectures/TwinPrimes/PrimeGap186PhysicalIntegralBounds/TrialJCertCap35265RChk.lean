import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCapFast
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap35265PeA
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap35265PeB
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap35265RData

set_option Elab.async false

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186 Complex

def cap35265PeMain : List (ℕ × List CBox) := cap35265PeMainA ++ cap35265PeMainB

def cap35265MaskBox : ℕ → IBox
  | 0 => maskOneBox | 1 => maskAlphaPlusBox | 2 => maskNegC2Box | 3 => maskC1Box | _ => maskC0Box

def cap35265PolyTightMax (cs : List IBox) (err : ℤ) : ℤ := (cs.map IBox.absHi).sum + err

def cap35265BlkL1 (blk : Cap35265RBlk) (s₁ s₂ : Fin 11) : ℤ :=
  let mAbs := (cap35265MaskBox blk.mid).absHi
  let r012 := k012PolyBoxMR blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  let kMax : Fin 11 → ℤ := fun s => cap35265PolyTightMax (r012.1 s) (r012.2.1 s)
  (evalKernelL1BlockBox blk.a blk.b mAbs kMax s₁ s₂).hi

private def cap35265BlkL1MatOf (k : ℕ) : List (List ℤ) :=
  let blk := cap35265RBlks.getD k cap35265RBlkDef
  let mAbs := (cap35265MaskBox blk.mid).absHi
  let rData := cap35265RDataList.getD k []
  let kMax : Fin 11 → ℤ := fun s =>
    let e := rData.getD s.1 ([], 0, 0)
    cap35265PolyTightMax e.1 e.2.1
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      cdivNat (evalKernelL1BlockBox blk.a blk.b mAbs kMax s₁ s₂).hi 1000000000000

private def cap35265MatAdd (A B : List (List ℤ)) : List (List ℤ) :=
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      ((A.getD s₁.1 []).getD s₂.1 0) + ((B.getD s₁.1 []).getD s₂.1 0)
def cap35265MatGet (A : List (List ℤ)) (s₁ s₂ : Fin 11) : ℤ := (A.getD s₁.1 []).getD s₂.1 0
def cap35265L1FoldIdx (ks : List ℕ) : List (List ℤ) :=
  ks.foldl (fun acc k => cap35265MatAdd acc (cap35265BlkL1MatOf k)) []

private lemma cap35265MatGet_add (A B : List (List ℤ)) (s₁ s₂ : Fin 11) :
    cap35265MatGet (cap35265MatAdd A B) s₁ s₂ = cap35265MatGet A s₁ s₂ + cap35265MatGet B s₁ s₂ := by
  unfold cap35265MatGet cap35265MatAdd; simp

private lemma cap35265MatGet_blkL1MatOf (k : ℕ) (hk : k < 22) (s₁ s₂ : Fin 11) :
    cap35265MatGet (cap35265BlkL1MatOf k) s₁ s₂ =
      cdivNat (cap35265BlkL1 (cap35265RBlks.getD k cap35265RBlkDef) s₁ s₂) 1000000000000 := by
  unfold cap35265MatGet cap35265BlkL1MatOf cap35265BlkL1
  dsimp only
  simp only [List.getD_eq_getElem, List.length_map, List.length_finRange, s₁.2, s₂.2,
    List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
  rw [cap35265RDataList_eq k hk]
  rfl

private lemma cap35265MatGet_foldIdx (ks : List ℕ) (hks : ∀ k ∈ ks, k < 22) (init : List (List ℤ)) (s₁ s₂ : Fin 11) :
    cap35265MatGet (ks.foldl (fun acc k => cap35265MatAdd acc (cap35265BlkL1MatOf k)) init) s₁ s₂ =
      cap35265MatGet init s₁ s₂ + (ks.map (fun k => cdivNat (cap35265BlkL1 (cap35265RBlks.getD k cap35265RBlkDef) s₁ s₂) 1000000000000)).sum := by
  induction ks generalizing init with
  | nil => simp
  | cons k ks ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (fun x hx => hks x (List.mem_cons_of_mem k hx)), cap35265MatGet_add,
        cap35265MatGet_blkL1MatOf k (hks k (List.mem_cons_self ..))]
    ring

def cap35265Nt8Lo : List ℤ := [7669053613370000000000000000000000000, 36390315585980000000000000000000000000, 1836686955470000000000000000000000000, 33024115717150000000000000000000000000, 28816933027970000000000000000000000000, 25070707055750000000000000000000000000, 6859980859310000000000000000000000000, 15007111002200000000000000000000000000, 11285780248530000000000000000000000000, 7859265345680000000000000000000000000, 16852791964340000000000000000000000000, 14822581789560000000000000000000000000, 13028277459660000000000000000000000000, 11566596441450000000000000000000000000, 10175331620080000000000000000000000000, 9077463704980000000000000000000000000, 8024661175050000000000000000000000000, 2951391117830000000000000000000000000, 4172893677810000000000000000000000000, 5699703620840000000000000000000000000, 666592600530000000000000000000000000, 35186900637320000000000000000000000000]

def cap35265BlkMetaOk (blk : Cap35265RBlk) : Bool :=
  decide (blk.a ≤ blk.b) && (decide (0 < blk.W) && (decide (blk.b ≤ 98264) && (decide (blk.W ≤ 1400) && (decide (blk.rc ≤ blk.a + blk.W) && (decide (blk.b ≤ blk.rc + blk.W + 1) && ((decide (blk.mid = 4) && (decide (87195 ≤ blk.a) && (decide (blk.b ≤ 89525)))) && (checkMpRadialEval 0 blk.sh0.1 blk.sh0.2.1 0 blk.a blk.b && (checkMpRadialEval 0 blk.sh0.2.2.1 blk.sh0.2.2.2 89197 blk.a blk.b && (checkMpRadialEval 1 blk.sh1.1 blk.sh1.2.1 89197 blk.a blk.b && (checkMpRadialEval 1 blk.sh1.2.2.1 blk.sh1.2.2.2 95599 blk.a blk.b && (checkMpRadialEval 2 blk.sh2.1 blk.sh2.2.1 95599 blk.a blk.b && (checkMpRadialEval 2 blk.sh2.2.2.1 blk.sh2.2.2.2 98264 blk.a blk.b))))))))))))

lemma cap35265RBlks_meta :
    0 < cap35265RBlks.length ∧
    (cap35265RBlks.getD 0 cap35265RBlkDef).a = 87195 ∧
    (cap35265RBlks.getD (cap35265RBlks.length - 1) cap35265RBlkDef).b = 89525 ∧
    (List.range (cap35265RBlks.length - 1)).all (fun i =>
      decide ((cap35265RBlks.getD i cap35265RBlkDef).b = (cap35265RBlks.getD (i + 1) cap35265RBlkDef).a)) = true ∧
    cap35265RBlks.all cap35265BlkMetaOk = true ∧
    cap35265Nt8Lo.sum = 306045135220860000000000000000000000000 := by
  decide +kernel

def cap35265RBd32List : List (List ℤ) := [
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
def cap35265RBd32 (s₁ s₂ : Fin 11) : ℤ := (cap35265RBd32List.getD s₁.1 []).getD s₂.1 0

lemma cap35265RBd32_nn : ∀ s₁ s₂ : Fin 11, 0 ≤ cap35265RBd32 s₁ s₂ := by decide +kernel

private def cap35265RowLe : List ℤ → List ℤ → Bool
  | [], _ => true
  | a :: as, b :: bs => decide (a ≤ b) && cap35265RowLe as bs
  | _ :: _, [] => false

private def cap35265MatLe : List (List ℤ) → List (List ℤ) → Bool
  | [], _ => true
  | r :: rs, s :: ss => cap35265RowLe r s && cap35265MatLe rs ss
  | _ :: _, [] => false

private lemma cap35265RowLe_getD : ∀ (r s : List ℤ) (j : ℕ),
    cap35265RowLe r s = true → 0 ≤ s.getD j 0 → r.getD j 0 ≤ s.getD j 0
  | [], _, _, _, h0 => by simpa using h0
  | a :: as, b :: bs, 0, h, _ => by
      simp only [cap35265RowLe, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa using h.1
  | a :: as, b :: bs, j + 1, h, h0 => by
      simp only [cap35265RowLe, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa using cap35265RowLe_getD as bs j h.2 (by simpa using h0)
  | _ :: _, [], _, h, _ => by simp [cap35265RowLe] at h

private lemma cap35265MatLe_get : ∀ (A B : List (List ℤ)) (i j : ℕ),
    cap35265MatLe A B = true → 0 ≤ (B.getD i []).getD j 0 →
    (A.getD i []).getD j 0 ≤ (B.getD i []).getD j 0
  | [], _, _, _, _, h0 => by simpa using h0
  | r :: rs, s :: ss, 0, j, h, h0 => by
      simp only [cap35265MatLe, Bool.and_eq_true] at h
      simpa using cap35265RowLe_getD r s j h.1 (by simpa using h0)
  | r :: rs, s :: ss, i + 1, j, h, h0 => by
      simp only [cap35265MatLe, Bool.and_eq_true] at h
      simpa using cap35265MatLe_get rs ss i j h.2 (by simpa using h0)
  | _ :: _, [], _, _, h, _ => by simp [cap35265MatLe] at h

private lemma cap35265L1Fold_ok : cap35265MatLe (cap35265L1FoldIdx (List.range 22)) cap35265RBd32List = true := by decide +kernel

lemma cap35265RBd32_sum_ok : ∀ s₁ s₂ : Fin 11, (cap35265RBlks.map (fun b => cdivNat (cap35265BlkL1 b s₁ s₂) 1000000000000)).sum ≤ cap35265RBd32 s₁ s₂ := by
  intro s₁ s₂
  have hle : cap35265MatGet (cap35265L1FoldIdx (List.range 22)) s₁ s₂ ≤ cap35265RBd32 s₁ s₂ :=
    cap35265MatLe_get _ cap35265RBd32List s₁.1 s₂.1 cap35265L1Fold_ok (cap35265RBd32_nn s₁ s₂)
  have hfold := cap35265MatGet_foldIdx (List.range 22) (fun k hk => List.mem_range.mp hk) [] s₁ s₂
  have h0 : cap35265MatGet [] s₁ s₂ = 0 := by simp [cap35265MatGet]
  have hmap : (List.range 22).map (fun k => cdivNat (cap35265BlkL1 (cap35265RBlks.getD k cap35265RBlkDef) s₁ s₂) 1000000000000) =
      cap35265RBlks.map (fun b => cdivNat (cap35265BlkL1 b s₁ s₂) 1000000000000) := by
    apply List.ext_getElem
    · simp [cap35265RBlks, cap35265RBlks_0]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem cap35265RBlks cap35265RBlkDef hi2]
  unfold cap35265L1FoldIdx at hle
  rw [hfold, h0, zero_add, hmap] at hle
  exact hle

def cap35265PrecompMR (blk : Cap35265RBlk) : BlockPrecompMR :=
  let rData := k012PolyBoxDataMR blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  mkBlockPrecompMR blk.a blk.b blk.rc blk.W 10 8 27 (cap35265MaskBox blk.mid) rData

def cap35265PrecompOf (k : ℕ) : BlockPrecompMR :=
  let blk := cap35265RBlks.getD k cap35265RBlkDef
  mkBlockPrecompMR blk.a blk.b blk.rc blk.W 10 8 27 (cap35265MaskBox blk.mid) (cap35265RDataList.getD k [])

private lemma cap35265PrecompOf_eq (k : ℕ) (hk : k < 22) :
    cap35265PrecompOf k = cap35265PrecompMR (cap35265RBlks.getD k cap35265RBlkDef) := by
  unfold cap35265PrecompOf cap35265PrecompMR
  rw [cap35265RDataList_eq k hk]

def cap35265EvalBlkMR (blk : Cap35265RBlk) : IBox :=
  evalBlockWithPreMR (cap35265PrecompMR blk) cap35265PeMain

private def cap35265PeC4 (j : ℕ) : List (ℕ × List CBox) := (cap35265PeMain.drop (j * 24)).take 24

private lemma cap35265PeMain_split4 :
    cap35265PeMain = cap35265PeC4 0 ++ cap35265PeC4 1 ++ cap35265PeC4 2 ++ cap35265PeC4 3 := by
  have hlen : cap35265PeMain.length ≤ 4 * 24 := by decide +kernel
  have hdrop : ∀ k, (cap35265PeMain.drop (k * 24)).take 24 ++ cap35265PeMain.drop ((k + 1) * 24) = cap35265PeMain.drop (k * 24) := by
    intro k
    have h1 : (k + 1) * 24 = 24 + k * 24 := by ring
    rw [h1, ← List.drop_drop, List.take_append_drop]
  have h4 : cap35265PeMain.drop (4 * 24) = [] := List.drop_eq_nil_of_le hlen
  have h3 := hdrop 3; rw [h4, List.append_nil] at h3
  have h2 := hdrop 2; rw [← h3] at h2
  have h1 := hdrop 1; rw [← h2] at h1
  have h0 := hdrop 0; rw [← h1] at h0
  unfold cap35265PeC4; simpa [List.append_assoc] using h0.symm

private def cap35265PairChunkMR (p j : ℕ) (q0 q1 : ℤ) : Bool :=
  let res := evalBlocksByFreqMR [cap35265PrecompOf (2 * p), cap35265PrecompOf (2 * p + 1)] (cap35265PeC4 j)
  decide (q0 * 10000000000000000000000000 ≤ (res.getD 0 (IBox.ofInt 0)).lo) &&
  decide (q1 * 10000000000000000000000000 ≤ (res.getD 1 (IBox.ofInt 0)).lo)

private lemma cap35265PairChunkMR_fst {p j : ℕ} {q0 q1 : ℤ} (h : cap35265PairChunkMR p j q0 q1 = true) :
    q0 * 10000000000000000000000000 ≤ (evalBlockWithPreMR (cap35265PrecompOf (2 * p)) (cap35265PeC4 j)).lo := by
  unfold cap35265PairChunkMR at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hget := evalBlocksByFreqMR_getD [cap35265PrecompOf (2 * p), cap35265PrecompOf (2 * p + 1)] (cap35265PeC4 j) 0 (by simp)
  rw [evalBlockWithPreMR_eq]; simpa [hget] using h.1

private lemma cap35265PairChunkMR_snd {p j : ℕ} {q0 q1 : ℤ} (h : cap35265PairChunkMR p j q0 q1 = true) :
    q1 * 10000000000000000000000000 ≤ (evalBlockWithPreMR (cap35265PrecompOf (2 * p + 1)) (cap35265PeC4 j)).lo := by
  unfold cap35265PairChunkMR at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hget := evalBlocksByFreqMR_getD [cap35265PrecompOf (2 * p), cap35265PrecompOf (2 * p + 1)] (cap35265PeC4 j) 1 (by simp)
  rw [evalBlockWithPreMR_eq]; simpa [hget] using h.2

private lemma cap35265_blk_lo_ge_4 (k : ℕ) (hk : k < 22) (q0 q1 q2 q3 : ℤ)
    (h0 : q0 * 10000000000000000000000000 ≤ (evalBlockWithPreMR (cap35265PrecompOf k) (cap35265PeC4 0)).lo)
    (h1 : q1 * 10000000000000000000000000 ≤ (evalBlockWithPreMR (cap35265PrecompOf k) (cap35265PeC4 1)).lo)
    (h2 : q2 * 10000000000000000000000000 ≤ (evalBlockWithPreMR (cap35265PrecompOf k) (cap35265PeC4 2)).lo)
    (h3 : q3 * 10000000000000000000000000 ≤ (evalBlockWithPreMR (cap35265PrecompOf k) (cap35265PeC4 3)).lo)
    (hsum : decide (cap35265Nt8Lo.getD k 0 ≤ (q0 + q1 + q2 + q3) * 10000000000000000000000000) = true) :
    cap35265Nt8Lo.getD k 0 ≤ (cap35265EvalBlkMR (cap35265RBlks.getD k cap35265RBlkDef)).lo := by
  unfold cap35265EvalBlkMR; rw [← cap35265PrecompOf_eq k hk, cap35265PeMain_split4]
  simp only [evalBlockWithPreMR_append, IBox.add]; simp only [decide_eq_true_eq] at hsum; linarith

private lemma p35265_0_0 : cap35265PairChunkMR 0 0 (767321255031) (3638484030340) = true := by decide +kernel
private lemma p35265_0_1 : cap35265PairChunkMR 0 1 (-410578531) (577816300) = true := by decide +kernel
private lemma p35265_0_2 : cap35265PairChunkMR 0 2 (-5310389) (-30274540) = true := by decide +kernel
private lemma p35265_0_3 : cap35265PairChunkMR 0 3 (-4774) (-13502) = true := by decide +kernel
private lemma cap35265BlkOk_0 : cap35265Nt8Lo.getD 0 0 ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 0 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_4 0 (by decide) (767321255031) (-410578531) (-5310389) (-4774) (cap35265PairChunkMR_fst p35265_0_0) (cap35265PairChunkMR_fst p35265_0_1) (cap35265PairChunkMR_fst p35265_0_2) (cap35265PairChunkMR_fst p35265_0_3) (by decide +kernel)
private lemma cap35265BlkOk_1 : cap35265Nt8Lo.getD 1 0 ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 1 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_4 1 (by decide) (3638484030340) (577816300) (-30274540) (-13502) (cap35265PairChunkMR_snd p35265_0_0) (cap35265PairChunkMR_snd p35265_0_1) (cap35265PairChunkMR_snd p35265_0_2) (cap35265PairChunkMR_snd p35265_0_3) (by decide +kernel)

private lemma p35265_1_0 : cap35265PairChunkMR 1 0 (183493242278) (3295623956198) = true := by decide +kernel
private lemma p35265_1_1 : cap35265PairChunkMR 1 1 (177208369) (6822774583) = true := by decide +kernel
private lemma p35265_1_2 : cap35265PairChunkMR 1 2 (-1754977) (-35170634) = true := by decide +kernel
private lemma p35265_1_3 : cap35265PairChunkMR 1 3 (-123) (11568) = true := by decide +kernel
private lemma cap35265BlkOk_2 : cap35265Nt8Lo.getD 2 0 ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 2 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_4 2 (by decide) (183493242278) (177208369) (-1754977) (-123) (cap35265PairChunkMR_fst p35265_1_0) (cap35265PairChunkMR_fst p35265_1_1) (cap35265PairChunkMR_fst p35265_1_2) (cap35265PairChunkMR_fst p35265_1_3) (by decide +kernel)
private lemma cap35265BlkOk_3 : cap35265Nt8Lo.getD 3 0 ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 3 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_4 3 (by decide) (3295623956198) (6822774583) (-35170634) (11568) (cap35265PairChunkMR_snd p35265_1_0) (cap35265PairChunkMR_snd p35265_1_1) (cap35265PairChunkMR_snd p35265_1_2) (cap35265PairChunkMR_snd p35265_1_3) (by decide +kernel)

private lemma p35265_2_0 : cap35265PairChunkMR 2 0 (2867916843948) (2486172571798) = true := by decide +kernel
private lemma p35265_2_1 : cap35265PairChunkMR 2 1 (13812004008) (20931290970) = true := by decide +kernel
private lemma p35265_2_2 : cap35265PairChunkMR 2 2 (-35583204) (-33217732) = true := by decide +kernel
private lemma p35265_2_3 : cap35265PairChunkMR 2 3 (38045) (60539) = true := by decide +kernel
private lemma cap35265BlkOk_4 : cap35265Nt8Lo.getD 4 0 ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 4 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_4 4 (by decide) (2867916843948) (13812004008) (-35583204) (38045) (cap35265PairChunkMR_fst p35265_2_0) (cap35265PairChunkMR_fst p35265_2_1) (cap35265PairChunkMR_fst p35265_2_2) (cap35265PairChunkMR_fst p35265_2_3) (by decide +kernel)
private lemma cap35265BlkOk_5 : cap35265Nt8Lo.getD 5 0 ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 5 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_4 5 (by decide) (2486172571798) (20931290970) (-33217732) (60539) (cap35265PairChunkMR_snd p35265_2_0) (cap35265PairChunkMR_snd p35265_2_1) (cap35265PairChunkMR_snd p35265_2_2) (cap35265PairChunkMR_snd p35265_2_3) (by decide +kernel)

private lemma p35265_3_0 : cap35265PairChunkMR 3 0 (678405909913) (1480691315429) = true := by decide +kernel
private lemma p35265_3_1 : cap35265PairChunkMR 3 1 (7601337266) (20039514855) = true := by decide +kernel
private lemma p35265_3_2 : cap35265PairChunkMR 3 2 (-9182766) (-19784785) = true := by decide +kernel
private lemma p35265_3_3 : cap35265PairChunkMR 3 3 (21518) (54721) = true := by decide +kernel
private lemma cap35265BlkOk_6 : cap35265Nt8Lo.getD 6 0 ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 6 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_4 6 (by decide) (678405909913) (7601337266) (-9182766) (21518) (cap35265PairChunkMR_fst p35265_3_0) (cap35265PairChunkMR_fst p35265_3_1) (cap35265PairChunkMR_fst p35265_3_2) (cap35265PairChunkMR_fst p35265_3_3) (by decide +kernel)
private lemma cap35265BlkOk_7 : cap35265Nt8Lo.getD 7 0 ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 7 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_4 7 (by decide) (1480691315429) (20039514855) (-19784785) (54721) (cap35265PairChunkMR_snd p35265_3_0) (cap35265PairChunkMR_snd p35265_3_1) (cap35265PairChunkMR_snd p35265_3_2) (cap35265PairChunkMR_snd p35265_3_3) (by decide +kernel)

private lemma p35265_4_0 : cap35265PairChunkMR 4 0 (1109991223696) (770933152714) = true := by decide +kernel
private lemma p35265_4_1 : cap35265PairChunkMR 4 1 (18600999919) (15002728916) = true := by decide +kernel
private lemma p35265_4_2 : cap35265PairChunkMR 4 2 (-14246707) (-9383709) = true := by decide +kernel
private lemma p35265_4_3 : cap35265PairChunkMR 4 3 (47945) (36647) = true := by decide +kernel
private lemma cap35265BlkOk_8 : cap35265Nt8Lo.getD 8 0 ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 8 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_4 8 (by decide) (1109991223696) (18600999919) (-14246707) (47945) (cap35265PairChunkMR_fst p35265_4_0) (cap35265PairChunkMR_fst p35265_4_1) (cap35265PairChunkMR_fst p35265_4_2) (cap35265PairChunkMR_fst p35265_4_3) (by decide +kernel)
private lemma cap35265BlkOk_9 : cap35265Nt8Lo.getD 9 0 ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 9 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_4 9 (by decide) (770933152714) (15002728916) (-9383709) (36647) (cap35265PairChunkMR_snd p35265_4_0) (cap35265PairChunkMR_snd p35265_4_1) (cap35265PairChunkMR_snd p35265_4_2) (cap35265PairChunkMR_snd p35265_4_3) (by decide +kernel)

private lemma p35265_5_0 : cap35265PairChunkMR 5 0 (1646595711166) (1439662188513) = true := by decide +kernel
private lemma p35265_5_1 : cap35265PairChunkMR 5 1 (38701279695) (42608015549) = true := by decide +kernel
private lemma p35265_5_2 : cap35265PairChunkMR 5 2 (-17880959) (-12108053) = true := by decide +kernel
private lemma p35265_5_3 : cap35265PairChunkMR 5 3 (86532) (82947) = true := by decide +kernel
private lemma cap35265BlkOk_10 : cap35265Nt8Lo.getD 10 0 ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 10 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_4 10 (by decide) (1646595711166) (38701279695) (-17880959) (86532) (cap35265PairChunkMR_fst p35265_5_0) (cap35265PairChunkMR_fst p35265_5_1) (cap35265PairChunkMR_fst p35265_5_2) (cap35265PairChunkMR_fst p35265_5_3) (by decide +kernel)
private lemma cap35265BlkOk_11 : cap35265Nt8Lo.getD 11 0 ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 11 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_4 11 (by decide) (1439662188513) (42608015549) (-12108053) (82947) (cap35265PairChunkMR_snd p35265_5_0) (cap35265PairChunkMR_snd p35265_5_1) (cap35265PairChunkMR_snd p35265_5_2) (cap35265PairChunkMR_snd p35265_5_3) (by decide +kernel)

private lemma p35265_6_0 : cap35265PairChunkMR 6 0 (1257561939938) (1109385411291) = true := by decide +kernel
private lemma p35265_6_1 : cap35265PairChunkMR 6 1 (45272467077) (47276199356) = true := by decide +kernel
private lemma p35265_6_2 : cap35265PairChunkMR 6 2 (-6736564) (-2033059) = true := by decide +kernel
private lemma p35265_6_3 : cap35265PairChunkMR 6 3 (75515) (66557) = true := by decide +kernel
private lemma cap35265BlkOk_12 : cap35265Nt8Lo.getD 12 0 ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 12 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_4 12 (by decide) (1257561939938) (45272467077) (-6736564) (75515) (cap35265PairChunkMR_fst p35265_6_0) (cap35265PairChunkMR_fst p35265_6_1) (cap35265PairChunkMR_fst p35265_6_2) (cap35265PairChunkMR_fst p35265_6_3) (by decide +kernel)
private lemma cap35265BlkOk_13 : cap35265Nt8Lo.getD 13 0 ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 13 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_4 13 (by decide) (1109385411291) (47276199356) (-2033059) (66557) (cap35265PairChunkMR_snd p35265_6_0) (cap35265PairChunkMR_snd p35265_6_1) (cap35265PairChunkMR_snd p35265_6_2) (cap35265PairChunkMR_snd p35265_6_3) (by decide +kernel)

private lemma p35265_7_0 : cap35265PairChunkMR 7 0 (969699466965) (859569351189) = true := by decide +kernel
private lemma p35265_7_1 : cap35265PairChunkMR 7 1 (47831677229) (48171739833) = true := by decide +kernel
private lemma p35265_7_2 : cap35265PairChunkMR 7 2 (1961822) (5233361) = true := by decide +kernel
private lemma p35265_7_3 : cap35265PairChunkMR 7 3 (55992) (46115) = true := by decide +kernel
private lemma cap35265BlkOk_14 : cap35265Nt8Lo.getD 14 0 ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 14 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_4 14 (by decide) (969699466965) (47831677229) (1961822) (55992) (cap35265PairChunkMR_fst p35265_7_0) (cap35265PairChunkMR_fst p35265_7_1) (cap35265PairChunkMR_fst p35265_7_2) (cap35265PairChunkMR_fst p35265_7_3) (by decide +kernel)
private lemma cap35265BlkOk_15 : cap35265Nt8Lo.getD 15 0 ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 15 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_4 15 (by decide) (859569351189) (48171739833) (5233361) (46115) (cap35265PairChunkMR_snd p35265_7_0) (cap35265PairChunkMR_snd p35265_7_1) (cap35265PairChunkMR_snd p35265_7_2) (cap35265PairChunkMR_snd p35265_7_3) (by decide +kernel)

private lemma p35265_8_0 : cap35265PairChunkMR 8 0 (755120155658) (276522197698) = true := by decide +kernel
private lemma p35265_8_1 : cap35265PairChunkMR 8 1 (47338176348) (18613244406) = true := by decide +kernel
private lemma p35265_8_2 : cap35265PairChunkMR 8 2 (7749179) (3657643) = true := by decide +kernel
private lemma p35265_8_3 : cap35265PairChunkMR 8 3 (36320) (12036) = true := by decide +kernel
private lemma cap35265BlkOk_16 : cap35265Nt8Lo.getD 16 0 ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 16 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_4 16 (by decide) (755120155658) (47338176348) (7749179) (36320) (cap35265PairChunkMR_fst p35265_8_0) (cap35265PairChunkMR_fst p35265_8_1) (cap35265PairChunkMR_fst p35265_8_2) (cap35265PairChunkMR_fst p35265_8_3) (by decide +kernel)
private lemma cap35265BlkOk_17 : cap35265Nt8Lo.getD 17 0 ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 17 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_4 17 (by decide) (276522197698) (18613244406) (3657643) (12036) (cap35265PairChunkMR_snd p35265_8_0) (cap35265PairChunkMR_snd p35265_8_1) (cap35265PairChunkMR_snd p35265_8_2) (cap35265PairChunkMR_snd p35265_8_3) (by decide +kernel)

private lemma p35265_9_0 : cap35265PairChunkMR 9 0 (389803701792) (530125875577) = true := by decide +kernel
private lemma p35265_9_1 : cap35265PairChunkMR 9 1 (27479687372) (39834742339) = true := by decide +kernel
private lemma p35265_9_2 : cap35265PairChunkMR 9 2 (5963012) (9725862) = true := by decide +kernel
private lemma p35265_9_3 : cap35265PairChunkMR 9 3 (15605) (18306) = true := by decide +kernel
private lemma cap35265BlkOk_18 : cap35265Nt8Lo.getD 18 0 ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 18 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_4 18 (by decide) (389803701792) (27479687372) (5963012) (15605) (cap35265PairChunkMR_fst p35265_9_0) (cap35265PairChunkMR_fst p35265_9_1) (cap35265PairChunkMR_fst p35265_9_2) (cap35265PairChunkMR_fst p35265_9_3) (by decide +kernel)
private lemma cap35265BlkOk_19 : cap35265Nt8Lo.getD 19 0 ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 19 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_4 19 (by decide) (530125875577) (39834742339) (9725862) (18306) (cap35265PairChunkMR_snd p35265_9_0) (cap35265PairChunkMR_snd p35265_9_1) (cap35265PairChunkMR_snd p35265_9_2) (cap35265PairChunkMR_snd p35265_9_3) (by decide +kernel)

private lemma p35265_10_0 : cap35265PairChunkMR 10 0 (61819383546) (3201433430251) = true := by decide +kernel
private lemma p35265_10_1 : cap35265PairChunkMR 10 1 (4838612721) (317146781117) = true := by decide +kernel
private lemma p35265_10_2 : cap35265PairChunkMR 10 2 (1261895) (109852730) = true := by decide +kernel
private lemma p35265_10_3 : cap35265PairChunkMR 10 3 (1891) (-366) = true := by decide +kernel
private lemma cap35265BlkOk_20 : cap35265Nt8Lo.getD 20 0 ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 20 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_4 20 (by decide) (61819383546) (4838612721) (1261895) (1891) (cap35265PairChunkMR_fst p35265_10_0) (cap35265PairChunkMR_fst p35265_10_1) (cap35265PairChunkMR_fst p35265_10_2) (cap35265PairChunkMR_fst p35265_10_3) (by decide +kernel)
private lemma cap35265BlkOk_21 : cap35265Nt8Lo.getD 21 0 ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 21 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_4 21 (by decide) (3201433430251) (317146781117) (109852730) (-366) (cap35265PairChunkMR_snd p35265_10_0) (cap35265PairChunkMR_snd p35265_10_1) (cap35265PairChunkMR_snd p35265_10_2) (cap35265PairChunkMR_snd p35265_10_3) (by decide +kernel)

lemma cap35265RBlks_mr_chk (k : ℕ) (hk : k < 22) :
    cap35265Nt8Lo.getD k 0 ≤ (cap35265EvalBlkMR (cap35265RBlks.getD k cap35265RBlkDef)).lo := by
  interval_cases k
  · exact cap35265BlkOk_0
  · exact cap35265BlkOk_1
  · exact cap35265BlkOk_2
  · exact cap35265BlkOk_3
  · exact cap35265BlkOk_4
  · exact cap35265BlkOk_5
  · exact cap35265BlkOk_6
  · exact cap35265BlkOk_7
  · exact cap35265BlkOk_8
  · exact cap35265BlkOk_9
  · exact cap35265BlkOk_10
  · exact cap35265BlkOk_11
  · exact cap35265BlkOk_12
  · exact cap35265BlkOk_13
  · exact cap35265BlkOk_14
  · exact cap35265BlkOk_15
  · exact cap35265BlkOk_16
  · exact cap35265BlkOk_17
  · exact cap35265BlkOk_18
  · exact cap35265BlkOk_19
  · exact cap35265BlkOk_20
  · exact cap35265BlkOk_21

end PrimeGap186PhysicalIntegralBounds
