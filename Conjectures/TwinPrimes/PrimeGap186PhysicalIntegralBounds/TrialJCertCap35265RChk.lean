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

def cap35265BlkL1 (blk : Cap35265RBlk) (s₁ s₂ : Fin 11) : ℤ :=
  let mAbs := (cap35265MaskBox blk.mid).absHi
  let r012 := k012PolyBoxMR blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  (evalKernelL1BlockBox blk.a blk.b mAbs r012.2.2 s₁ s₂).hi

private def cap35265BlkL1MatOf (k : ℕ) : List (List ℤ) :=
  let blk := cap35265RBlks.getD k cap35265RBlkDef
  let mAbs := (cap35265MaskBox blk.mid).absHi
  let rData := cap35265RDataList.getD k []
  let kMax : Fin 11 → ℤ := fun s => (rData.getD s.1 ([], 0, 0)).2.2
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

def cap35265BlkMetaOk (blk : Cap35265RBlk) : Bool :=
  decide (blk.a ≤ blk.b) && (decide (0 < blk.W) && (decide (blk.b ≤ 98264) && (decide (blk.W ≤ 1400) && (decide (blk.rc ≤ blk.a + blk.W) && (decide (blk.b ≤ blk.rc + blk.W + 1) && ((decide (blk.mid = 4) && (decide (87195 ≤ blk.a) && (decide (blk.b ≤ 89525)))) && (checkMpRadialEval 0 blk.sh0.1 blk.sh0.2.1 0 blk.a blk.b && (checkMpRadialEval 0 blk.sh0.2.2.1 blk.sh0.2.2.2 89197 blk.a blk.b && (checkMpRadialEval 1 blk.sh1.1 blk.sh1.2.1 89197 blk.a blk.b && (checkMpRadialEval 1 blk.sh1.2.2.1 blk.sh1.2.2.2 95599 blk.a blk.b && (checkMpRadialEval 2 blk.sh2.1 blk.sh2.2.1 95599 blk.a blk.b && (checkMpRadialEval 2 blk.sh2.2.2.1 blk.sh2.2.2.2 98264 blk.a blk.b))))))))))))

lemma cap35265RBlks_meta :
    0 < cap35265RBlks.length ∧
    (cap35265RBlks.getD 0 cap35265RBlkDef).a = 87195 ∧
    (cap35265RBlks.getD (cap35265RBlks.length - 1) cap35265RBlkDef).b = 89525 ∧
    (List.range (cap35265RBlks.length - 1)).all (fun i =>
      decide ((cap35265RBlks.getD i cap35265RBlkDef).b = (cap35265RBlks.getD (i + 1) cap35265RBlkDef).a)) = true ∧
    cap35265RBlks.all cap35265BlkMetaOk = true ∧
    (cap35265RBlks.map (fun b => b.lo)).sum = 306045135240260000000000000000000000000 := by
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
      rw [List.getD_eq_getElem _ _ hi2]
  unfold cap35265L1FoldIdx at hle
  rw [hfold, h0, zero_add, hmap] at hle
  exact hle

def cap35265PrecompMR (blk : Cap35265RBlk) : BlockPrecompMR :=
  let rData := k012PolyBoxDataMR blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  mkBlockPrecompMR blk.a blk.b blk.rc blk.W 10 16 35 (cap35265MaskBox blk.mid) rData

def cap35265PrecompOf (k : ℕ) : BlockPrecompMR :=
  let blk := cap35265RBlks.getD k cap35265RBlkDef
  mkBlockPrecompMR blk.a blk.b blk.rc blk.W 10 16 35 (cap35265MaskBox blk.mid) (cap35265RDataList.getD k [])

private lemma cap35265PrecompOf_eq (k : ℕ) (hk : k < 22) :
    cap35265PrecompOf k = cap35265PrecompMR (cap35265RBlks.getD k cap35265RBlkDef) := by
  unfold cap35265PrecompOf cap35265PrecompMR
  rw [cap35265RDataList_eq k hk]

def cap35265EvalBlkMR (blk : Cap35265RBlk) : IBox :=
  evalBlockWithPreMR (cap35265PrecompMR blk) cap35265PeMain

private def cap35265PeC (j : ℕ) : List (ℕ × List CBox) := (cap35265PeMain.drop (j * 12)).take 12

private lemma cap35265PeMain_split8 :
    cap35265PeMain = cap35265PeC 0 ++ cap35265PeC 1 ++ cap35265PeC 2 ++ cap35265PeC 3 ++
      cap35265PeC 4 ++ cap35265PeC 5 ++ cap35265PeC 6 ++ cap35265PeC 7 := by
  have hlen : cap35265PeMain.length ≤ 8 * 12 := by decide +kernel
  have hdrop : ∀ k, (cap35265PeMain.drop (k * 12)).take 12 ++ cap35265PeMain.drop ((k + 1) * 12) = cap35265PeMain.drop (k * 12) := by
    intro k
    have h1 : (k + 1) * 12 = 12 + k * 12 := by ring
    rw [h1, ← List.drop_drop, List.take_append_drop]
  have h8 : cap35265PeMain.drop (8 * 12) = [] := List.drop_eq_nil_of_le hlen
  have h7 := hdrop 7; rw [h8, List.append_nil] at h7
  have h6 := hdrop 6; rw [← h7] at h6
  have h5 := hdrop 5; rw [← h6] at h5
  have h4 := hdrop 4; rw [← h5] at h4
  have h3 := hdrop 3; rw [← h4] at h3
  have h2 := hdrop 2; rw [← h3] at h2
  have h1 := hdrop 1; rw [← h2] at h1
  have h0 := hdrop 0; rw [← h1] at h0
  unfold cap35265PeC
  simpa [List.append_assoc] using h0.symm

private def cap35265PairChunkMR (p j : ℕ) (q0 q1 : ℤ) : Bool :=
  let res := evalBlocksByFreqMR [cap35265PrecompOf (2 * p), cap35265PrecompOf (2 * p + 1)] (cap35265PeC j)
  decide (q0 * 10000000000000000000000000 ≤ (res.getD 0 (IBox.ofInt 0)).lo) &&
  decide (q1 * 10000000000000000000000000 ≤ (res.getD 1 (IBox.ofInt 0)).lo)

private lemma cap35265PairChunkMR_fst {p j : ℕ} {q0 q1 : ℤ} (h : cap35265PairChunkMR p j q0 q1 = true) :
    q0 * 10000000000000000000000000 ≤ (evalBlockWithPreMR (cap35265PrecompOf (2 * p)) (cap35265PeC j)).lo := by
  unfold cap35265PairChunkMR at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hget := evalBlocksByFreqMR_getD [cap35265PrecompOf (2 * p), cap35265PrecompOf (2 * p + 1)] (cap35265PeC j) 0 (by simp)
  rw [evalBlockWithPreMR_eq]
  simpa only [hget] using h.1

private lemma cap35265PairChunkMR_snd {p j : ℕ} {q0 q1 : ℤ} (h : cap35265PairChunkMR p j q0 q1 = true) :
    q1 * 10000000000000000000000000 ≤ (evalBlockWithPreMR (cap35265PrecompOf (2 * p + 1)) (cap35265PeC j)).lo := by
  unfold cap35265PairChunkMR at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hget := evalBlocksByFreqMR_getD [cap35265PrecompOf (2 * p), cap35265PrecompOf (2 * p + 1)] (cap35265PeC j) 1 (by simp)
  rw [evalBlockWithPreMR_eq]
  simpa only [hget] using h.2

private lemma cap35265_blk_lo_ge_8 (k : ℕ) (hk : k < 22)
    (q0 q1 q2 q3 q4 q5 q6 q7 : ℤ)
    (h0 : q0 * 10000000000000000000000000 ≤ (evalBlockWithPreMR (cap35265PrecompOf k) (cap35265PeC 0)).lo)
    (h1 : q1 * 10000000000000000000000000 ≤ (evalBlockWithPreMR (cap35265PrecompOf k) (cap35265PeC 1)).lo)
    (h2 : q2 * 10000000000000000000000000 ≤ (evalBlockWithPreMR (cap35265PrecompOf k) (cap35265PeC 2)).lo)
    (h3 : q3 * 10000000000000000000000000 ≤ (evalBlockWithPreMR (cap35265PrecompOf k) (cap35265PeC 3)).lo)
    (h4 : q4 * 10000000000000000000000000 ≤ (evalBlockWithPreMR (cap35265PrecompOf k) (cap35265PeC 4)).lo)
    (h5 : q5 * 10000000000000000000000000 ≤ (evalBlockWithPreMR (cap35265PrecompOf k) (cap35265PeC 5)).lo)
    (h6 : q6 * 10000000000000000000000000 ≤ (evalBlockWithPreMR (cap35265PrecompOf k) (cap35265PeC 6)).lo)
    (h7 : q7 * 10000000000000000000000000 ≤ (evalBlockWithPreMR (cap35265PrecompOf k) (cap35265PeC 7)).lo)
    (hsum : decide ((cap35265RBlks.getD k cap35265RBlkDef).lo ≤ (q0 + q1 + q2 + q3 + q4 + q5 + q6 + q7) * 10000000000000000000000000) = true) :
    (cap35265RBlks.getD k cap35265RBlkDef).lo ≤ (cap35265EvalBlkMR (cap35265RBlks.getD k cap35265RBlkDef)).lo := by
  unfold cap35265EvalBlkMR
  rw [← cap35265PrecompOf_eq k hk, cap35265PeMain_split8]
  simp only [evalBlockWithPreMR_append, IBox.add]
  simp only [decide_eq_true_eq] at hsum
  linarith

private lemma p35265_0_0 : cap35265PairChunkMR 0 0 (-91225271725) (-703176622844) = true := by decide +kernel
private lemma p35265_0_1 : cap35265PairChunkMR 0 1 (858546526755) (4341660653230) = true := by decide +kernel
private lemma p35265_0_2 : cap35265PairChunkMR 0 2 (-624244167) (-602608652) = true := by decide +kernel
private lemma p35265_0_3 : cap35265PairChunkMR 0 3 (213665635) (1180424953) = true := by decide +kernel
private lemma p35265_0_4 : cap35265PairChunkMR 0 4 (-5514958) (-31334956) = true := by decide +kernel
private lemma p35265_0_5 : cap35265PairChunkMR 0 5 (204569) (1060415) = true := by decide +kernel
private lemma p35265_0_6 : cap35265PairChunkMR 0 6 (-4422) (-10813) = true := by decide +kernel
private lemma p35265_0_7 : cap35265PairChunkMR 0 7 (-353) (-2691) = true := by decide +kernel
private lemma cap35265BlkOk_0 : (cap35265RBlks.getD 0 cap35265RBlkDef).lo ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 0 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_8 0 (by decide) (-91225271725) (858546526755) (-624244167) (213665635) (-5514958) (204569) (-4422) (-353) (cap35265PairChunkMR_fst p35265_0_0) (cap35265PairChunkMR_fst p35265_0_1) (cap35265PairChunkMR_fst p35265_0_2) (cap35265PairChunkMR_fst p35265_0_3) (cap35265PairChunkMR_fst p35265_0_4) (cap35265PairChunkMR_fst p35265_0_5) (cap35265PairChunkMR_fst p35265_0_6) (cap35265PairChunkMR_fst p35265_0_7) (by decide)
private lemma cap35265BlkOk_1 : (cap35265RBlks.getD 1 cap35265RBlkDef).lo ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 1 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_8 1 (by decide) (-703176622844) (4341660653230) (-602608652) (1180424953) (-31334956) (1060415) (-10813) (-2691) (cap35265PairChunkMR_snd p35265_0_0) (cap35265PairChunkMR_snd p35265_0_1) (cap35265PairChunkMR_snd p35265_0_2) (cap35265PairChunkMR_snd p35265_0_3) (cap35265PairChunkMR_snd p35265_0_4) (cap35265PairChunkMR_snd p35265_0_5) (cap35265PairChunkMR_snd p35265_0_6) (cap35265PairChunkMR_snd p35265_0_7) (by decide)

private lemma p35265_1_0 : cap35265PairChunkMR 1 0 (-48489061810) (-1121100045727) = true := by decide +kernel
private lemma p35265_1_1 : cap35265PairChunkMR 1 1 (231982304088) (4416724001952) = true := by decide +kernel
private lemma p35265_1_2 : cap35265PairChunkMR 1 2 (110064806) (5488703199) = true := by decide +kernel
private lemma p35265_1_3 : cap35265PairChunkMR 1 3 (67143563) (1334071385) = true := by decide +kernel
private lemma p35265_1_4 : cap35265PairChunkMR 1 4 (-1810904) (-36158265) = true := by decide +kernel
private lemma p35265_1_5 : cap35265PairChunkMR 1 5 (55926) (987630) = true := by decide +kernel
private lemma p35265_1_6 : cap35265PairChunkMR 1 6 (62) (15646) = true := by decide +kernel
private lemma p35265_1_7 : cap35265PairChunkMR 1 7 (-185) (-4079) = true := by decide +kernel
private lemma cap35265BlkOk_2 : (cap35265RBlks.getD 2 cap35265RBlkDef).lo ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 2 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_8 2 (by decide) (-48489061810) (231982304088) (110064806) (67143563) (-1810904) (55926) (62) (-185) (cap35265PairChunkMR_fst p35265_1_0) (cap35265PairChunkMR_fst p35265_1_1) (cap35265PairChunkMR_fst p35265_1_2) (cap35265PairChunkMR_fst p35265_1_3) (cap35265PairChunkMR_fst p35265_1_4) (cap35265PairChunkMR_fst p35265_1_5) (cap35265PairChunkMR_fst p35265_1_6) (cap35265PairChunkMR_fst p35265_1_7) (by decide)
private lemma cap35265BlkOk_3 : (cap35265RBlks.getD 3 cap35265RBlkDef).lo ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 3 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_8 3 (by decide) (-1121100045727) (4416724001952) (5488703199) (1334071385) (-36158265) (987630) (15646) (-4079) (cap35265PairChunkMR_snd p35265_1_0) (cap35265PairChunkMR_snd p35265_1_1) (cap35265PairChunkMR_snd p35265_1_2) (cap35265PairChunkMR_snd p35265_1_3) (cap35265PairChunkMR_snd p35265_1_4) (cap35265PairChunkMR_snd p35265_1_5) (cap35265PairChunkMR_snd p35265_1_6) (cap35265PairChunkMR_snd p35265_1_7) (by decide)

private lemma p35265_2_0 : cap35265PairChunkMR 2 0 (-1428601644646) (-1668523323374) = true := by decide +kernel
private lemma p35265_2_1 : cap35265PairChunkMR 2 1 (4296518488606) (4154695895177) = true := by decide +kernel
private lemma p35265_2_2 : cap35265PairChunkMR 2 2 (12458457850) (19631699172) = true := by decide +kernel
private lemma p35265_2_3 : cap35265PairChunkMR 2 3 (1353546159) (1299591799) = true := by decide +kernel
private lemma p35265_2_4 : cap35265PairChunkMR 2 4 (-36299999) (-33571703) = true := by decide +kernel
private lemma p35265_2_5 : cap35265PairChunkMR 2 5 (716794) (353970) = true := by decide +kernel
private lemma p35265_2_6 : cap35265PairChunkMR 2 6 (42585) (64730) = true := by decide +kernel
private lemma p35265_2_7 : cap35265PairChunkMR 2 7 (-4541) (-4191) = true := by decide +kernel
private lemma cap35265BlkOk_4 : (cap35265RBlks.getD 4 cap35265RBlkDef).lo ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 4 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_8 4 (by decide) (-1428601644646) (4296518488606) (12458457850) (1353546159) (-36299999) (716794) (42585) (-4541) (cap35265PairChunkMR_fst p35265_2_0) (cap35265PairChunkMR_fst p35265_2_1) (cap35265PairChunkMR_fst p35265_2_2) (cap35265PairChunkMR_fst p35265_2_3) (cap35265PairChunkMR_fst p35265_2_4) (cap35265PairChunkMR_fst p35265_2_5) (cap35265PairChunkMR_fst p35265_2_6) (cap35265PairChunkMR_fst p35265_2_7) (by decide)
private lemma cap35265BlkOk_5 : (cap35265RBlks.getD 5 cap35265RBlkDef).lo ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 5 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_8 5 (by decide) (-1668523323374) (4154695895177) (19631699172) (1299591799) (-33571703) (353970) (64730) (-4191) (cap35265PairChunkMR_snd p35265_2_0) (cap35265PairChunkMR_snd p35265_2_1) (cap35265PairChunkMR_snd p35265_2_2) (cap35265PairChunkMR_snd p35265_2_3) (cap35265PairChunkMR_snd p35265_2_4) (cap35265PairChunkMR_snd p35265_2_5) (cap35265PairChunkMR_snd p35265_2_6) (cap35265PairChunkMR_snd p35265_2_7) (by decide)

private lemma p35265_3_0 : cap35265PairChunkMR 3 0 (-537697433629) (-1314975965213) = true := by decide +kernel
private lemma p35265_3_1 : cap35265PairChunkMR 3 1 (1216103343541) (2795667280642) = true := by decide +kernel
private lemma p35265_3_2 : cap35265PairChunkMR 3 2 (7230678922) (19214384236) = true := by decide +kernel
private lemma p35265_3_3 : cap35265PairChunkMR 3 3 (370658344) (825130620) = true := by decide +kernel
private lemma p35265_3_4 : cap35265PairChunkMR 3 4 (-9213166) (-19721441) = true := by decide +kernel
private lemma p35265_3_5 : cap35265PairChunkMR 3 5 (30399) (-63346) = true := by decide +kernel
private lemma p35265_3_6 : cap35265PairChunkMR 3 6 (22609) (56873) = true := by decide +kernel
private lemma p35265_3_7 : cap35265PairChunkMR 3 7 (-1092) (-2153) = true := by decide +kernel
private lemma cap35265BlkOk_6 : (cap35265RBlks.getD 6 cap35265RBlkDef).lo ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 6 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_8 6 (by decide) (-537697433629) (1216103343541) (7230678922) (370658344) (-9213166) (30399) (22609) (-1092) (cap35265PairChunkMR_fst p35265_3_0) (cap35265PairChunkMR_fst p35265_3_1) (cap35265PairChunkMR_fst p35265_3_2) (cap35265PairChunkMR_fst p35265_3_3) (cap35265PairChunkMR_fst p35265_3_4) (cap35265PairChunkMR_fst p35265_3_5) (cap35265PairChunkMR_fst p35265_3_6) (cap35265PairChunkMR_fst p35265_3_7) (by decide)
private lemma cap35265BlkOk_7 : (cap35265RBlks.getD 7 cap35265RBlkDef).lo ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 7 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_8 7 (by decide) (-1314975965213) (2795667280642) (19214384236) (825130620) (-19721441) (-63346) (56873) (-2153) (cap35265PairChunkMR_snd p35265_3_0) (cap35265PairChunkMR_snd p35265_3_1) (cap35265PairChunkMR_snd p35265_3_2) (cap35265PairChunkMR_snd p35265_3_3) (cap35265PairChunkMR_snd p35265_3_4) (cap35265PairChunkMR_snd p35265_3_5) (cap35265PairChunkMR_snd p35265_3_6) (cap35265PairChunkMR_snd p35265_3_7) (by decide)

private lemma p35265_4_0 : cap35265PairChunkMR 4 0 (-1127077207623) (-862399716382) = true := by decide +kernel
private lemma p35265_4_1 : cap35265PairChunkMR 4 1 (2237068431318) (1633332869095) = true := by decide +kernel
private lemma p35265_4_2 : cap35265PairChunkMR 4 2 (17974587198) (14567914933) = true := by decide +kernel
private lemma p35265_4_3 : cap35265PairChunkMR 4 3 (626412721) (434813984) = true := by decide +kernel
private lemma p35265_4_4 : cap35265PairChunkMR 4 4 (-14060759) (-9172779) = true := by decide +kernel
private lemma p35265_4_5 : cap35265PairChunkMR 4 5 (-185950) (-210932) = true := by decide +kernel
private lemma p35265_4_6 : cap35265PairChunkMR 4 6 (49239) (37319) = true := by decide +kernel
private lemma p35265_4_7 : cap35265PairChunkMR 4 7 (-1295) (-672) = true := by decide +kernel
private lemma cap35265BlkOk_8 : (cap35265RBlks.getD 8 cap35265RBlkDef).lo ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 8 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_8 8 (by decide) (-1127077207623) (2237068431318) (17974587198) (626412721) (-14060759) (-185950) (49239) (-1295) (cap35265PairChunkMR_fst p35265_4_0) (cap35265PairChunkMR_fst p35265_4_1) (cap35265PairChunkMR_fst p35265_4_2) (cap35265PairChunkMR_fst p35265_4_3) (cap35265PairChunkMR_fst p35265_4_4) (cap35265PairChunkMR_fst p35265_4_5) (cap35265PairChunkMR_fst p35265_4_6) (cap35265PairChunkMR_fst p35265_4_7) (by decide)
private lemma cap35265BlkOk_9 : (cap35265RBlks.getD 9 cap35265RBlkDef).lo ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 9 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_8 9 (by decide) (-862399716382) (1633332869095) (14567914933) (434813984) (-9172779) (-210932) (37319) (-672) (cap35265PairChunkMR_snd p35265_4_0) (cap35265PairChunkMR_snd p35265_4_1) (cap35265PairChunkMR_snd p35265_4_2) (cap35265PairChunkMR_snd p35265_4_3) (cap35265PairChunkMR_snd p35265_4_4) (cap35265PairChunkMR_snd p35265_4_5) (cap35265PairChunkMR_snd p35265_4_6) (cap35265PairChunkMR_snd p35265_4_7) (by decide)

private lemma p35265_5_0 : cap35265PairChunkMR 5 0 (-2088821402070) (-2142908005959) = true := by decide +kernel
private lemma p35265_5_1 : cap35265PairChunkMR 5 1 (3735417113236) (3582570194472) = true := by decide +kernel
private lemma p35265_5_2 : cap35265PairChunkMR 5 2 (37788689740) (41851694007) = true := by decide +kernel
private lemma p35265_5_3 : cap35265PairChunkMR 5 3 (912589956) (756321542) = true := by decide +kernel
private lemma p35265_5_4 : cap35265PairChunkMR 5 4 (-17169704) (-11149888) = true := by decide +kernel
private lemma p35265_5_5 : cap35265PairChunkMR 5 5 (-711256) (-958166) = true := by decide +kernel
private lemma p35265_5_6 : cap35265PairChunkMR 5 6 (87130) (82260) = true := by decide +kernel
private lemma p35265_5_7 : cap35265PairChunkMR 5 7 (-598) (687) = true := by decide +kernel
private lemma cap35265BlkOk_10 : (cap35265RBlks.getD 10 cap35265RBlkDef).lo ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 10 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_8 10 (by decide) (-2088821402070) (3735417113236) (37788689740) (912589956) (-17169704) (-711256) (87130) (-598) (cap35265PairChunkMR_fst p35265_5_0) (cap35265PairChunkMR_fst p35265_5_1) (cap35265PairChunkMR_fst p35265_5_2) (cap35265PairChunkMR_fst p35265_5_3) (cap35265PairChunkMR_fst p35265_5_4) (cap35265PairChunkMR_fst p35265_5_5) (cap35265PairChunkMR_fst p35265_5_6) (cap35265PairChunkMR_fst p35265_5_7) (by decide)
private lemma cap35265BlkOk_11 : (cap35265RBlks.getD 11 cap35265RBlkDef).lo ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 11 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_8 11 (by decide) (-2142908005959) (3582570194472) (41851694007) (756321542) (-11149888) (-958166) (82260) (687) (cap35265PairChunkMR_snd p35265_5_0) (cap35265PairChunkMR_snd p35265_5_1) (cap35265PairChunkMR_snd p35265_5_2) (cap35265PairChunkMR_snd p35265_5_3) (cap35265PairChunkMR_snd p35265_5_4) (cap35265PairChunkMR_snd p35265_5_5) (cap35265PairChunkMR_snd p35265_5_6) (cap35265PairChunkMR_snd p35265_5_7) (by decide)

private lemma p35265_6_0 : cap35265PairChunkMR 6 0 (-2155877986749) (-2156792087988) = true := by decide +kernel
private lemma p35265_6_1 : cap35265PairChunkMR 6 1 (3413439926686) (3266177499278) = true := by decide +kernel
private lemma p35265_6_2 : cap35265PairChunkMR 6 2 (44668996357) (46809902642) = true := by decide +kernel
private lemma p35265_6_3 : cap35265PairChunkMR 6 3 (603470720) (466296714) = true := by decide +kernel
private lemma p35265_6_4 : cap35265PairChunkMR 6 4 (-5604417) (-781434) = true := by decide +kernel
private lemma p35265_6_5 : cap35265PairChunkMR 6 5 (-1132149) (-1251627) = true := by decide +kernel
private lemma p35265_6_6 : cap35265PairChunkMR 6 6 (73750) (63944) = true := by decide +kernel
private lemma p35265_6_7 : cap35265PairChunkMR 6 7 (1765) (2614) = true := by decide +kernel
private lemma cap35265BlkOk_12 : (cap35265RBlks.getD 12 cap35265RBlkDef).lo ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 12 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_8 12 (by decide) (-2155877986749) (3413439926686) (44668996357) (603470720) (-5604417) (-1132149) (73750) (1765) (cap35265PairChunkMR_fst p35265_6_0) (cap35265PairChunkMR_fst p35265_6_1) (cap35265PairChunkMR_fst p35265_6_2) (cap35265PairChunkMR_fst p35265_6_3) (cap35265PairChunkMR_fst p35265_6_4) (cap35265PairChunkMR_fst p35265_6_5) (cap35265PairChunkMR_fst p35265_6_6) (cap35265PairChunkMR_fst p35265_6_7) (by decide)
private lemma cap35265BlkOk_13 : (cap35265RBlks.getD 13 cap35265RBlkDef).lo ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 13 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_8 13 (by decide) (-2156792087988) (3266177499278) (46809902642) (466296714) (-781434) (-1251627) (63944) (2614) (cap35265PairChunkMR_snd p35265_6_0) (cap35265PairChunkMR_snd p35265_6_1) (cap35265PairChunkMR_snd p35265_6_2) (cap35265PairChunkMR_snd p35265_6_3) (cap35265PairChunkMR_snd p35265_6_4) (cap35265PairChunkMR_snd p35265_6_5) (cap35265PairChunkMR_snd p35265_6_6) (cap35265PairChunkMR_snd p35265_6_7) (by decide)

private lemma p35265_7_0 : cap35265PairChunkMR 7 0 (-2109285196578) (-2067478532646) = true := by decide +kernel
private lemma p35265_7_1 : cap35265PairChunkMR 7 1 (3078984663543) (2927047883835) = true := by decide +kernel
private lemma p35265_7_2 : cap35265PairChunkMR 7 2 (47492779611) (47939634945) = true := by decide +kernel
private lemma p35265_7_3 : cap35265PairChunkMR 7 3 (338897618) (232104889) = true := by decide +kernel
private lemma p35265_7_4 : cap35265PairChunkMR 7 4 (3264249) (6558070) = true := by decide +kernel
private lemma p35265_7_5 : cap35265PairChunkMR 7 5 (-1302428) (-1324709) = true := by decide +kernel
private lemma p35265_7_6 : cap35265PairChunkMR 7 6 (52807) (42544) = true := by decide +kernel
private lemma p35265_7_7 : cap35265PairChunkMR 7 7 (3185) (3571) = true := by decide +kernel
private lemma cap35265BlkOk_14 : (cap35265RBlks.getD 14 cap35265RBlkDef).lo ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 14 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_8 14 (by decide) (-2109285196578) (3078984663543) (47492779611) (338897618) (3264249) (-1302428) (52807) (3185) (cap35265PairChunkMR_fst p35265_7_0) (cap35265PairChunkMR_fst p35265_7_1) (cap35265PairChunkMR_fst p35265_7_2) (cap35265PairChunkMR_fst p35265_7_3) (cap35265PairChunkMR_fst p35265_7_4) (cap35265PairChunkMR_fst p35265_7_5) (cap35265PairChunkMR_fst p35265_7_6) (cap35265PairChunkMR_fst p35265_7_7) (by decide)
private lemma cap35265BlkOk_15 : (cap35265RBlks.getD 15 cap35265RBlkDef).lo ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 15 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_8 15 (by decide) (-2067478532646) (2927047883835) (47939634945) (232104889) (6558070) (-1324709) (42544) (3571) (cap35265PairChunkMR_snd p35265_7_0) (cap35265PairChunkMR_snd p35265_7_1) (cap35265PairChunkMR_snd p35265_7_2) (cap35265PairChunkMR_snd p35265_7_3) (cap35265PairChunkMR_snd p35265_7_4) (cap35265PairChunkMR_snd p35265_7_5) (cap35265PairChunkMR_snd p35265_7_6) (cap35265PairChunkMR_snd p35265_7_7) (by decide)

private lemma p35265_8_0 : cap35265PairChunkMR 8 0 (-1987873243073) (-771641455353) = true := by decide +kernel
private lemma p35265_8_1 : cap35265PairChunkMR 8 1 (2742993398730) (1048163653051) = true := by decide +kernel
private lemma p35265_8_2 : cap35265PairChunkMR 8 2 (47198996483) (18579693508) = true := by decide +kernel
private lemma p35265_8_3 : cap35265PairChunkMR 8 3 (139179866) (33550899) = true := by decide +kernel
private lemma p35265_8_4 : cap35265PairChunkMR 8 4 (9048300) (4165319) = true := by decide +kernel
private lemma p35265_8_5 : cap35265PairChunkMR 8 5 (-1299121) (-507677) = true := by decide +kernel
private lemma p35265_8_6 : cap35265PairChunkMR 8 6 (32587) (10530) = true := by decide +kernel
private lemma p35265_8_7 : cap35265PairChunkMR 8 7 (3733) (1507) = true := by decide +kernel
private lemma cap35265BlkOk_16 : (cap35265RBlks.getD 16 cap35265RBlkDef).lo ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 16 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_8 16 (by decide) (-1987873243073) (2742993398730) (47198996483) (139179866) (9048300) (-1299121) (32587) (3733) (cap35265PairChunkMR_fst p35265_8_0) (cap35265PairChunkMR_fst p35265_8_1) (cap35265PairChunkMR_fst p35265_8_2) (cap35265PairChunkMR_fst p35265_8_3) (cap35265PairChunkMR_fst p35265_8_4) (cap35265PairChunkMR_fst p35265_8_5) (cap35265PairChunkMR_fst p35265_8_6) (cap35265PairChunkMR_fst p35265_8_7) (by decide)
private lemma cap35265BlkOk_17 : (cap35265RBlks.getD 17 cap35265RBlkDef).lo ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 17 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_8 17 (by decide) (-771641455353) (1048163653051) (18579693508) (33550899) (4165319) (-507677) (10530) (1507) (cap35265PairChunkMR_snd p35265_8_0) (cap35265PairChunkMR_snd p35265_8_1) (cap35265PairChunkMR_snd p35265_8_2) (cap35265PairChunkMR_snd p35265_8_3) (cap35265PairChunkMR_snd p35265_8_4) (cap35265PairChunkMR_snd p35265_8_5) (cap35265PairChunkMR_snd p35265_8_6) (cap35265PairChunkMR_snd p35265_8_7) (by decide)

private lemma p35265_9_0 : cap35265PairChunkMR 9 0 (-1130209778200) (-1621393800013) = true := by decide +kernel
private lemma p35265_9_1 : cap35265PairChunkMR 9 1 (1520013479992) (2151519675590) = true := by decide +kernel
private lemma p35265_9_2 : cap35265PairChunkMR 9 2 (27449965365) (39830270320) = true := by decide +kernel
private lemma p35265_9_3 : cap35265PairChunkMR 9 3 (29722008) (4472019) = true := by decide +kernel
private lemma p35265_9_4 : cap35265PairChunkMR 9 4 (6707720) (10792821) = true := by decide +kernel
private lemma p35265_9_5 : cap35265PairChunkMR 9 5 (-744709) (-1066960) = true := by decide +kernel
private lemma p35265_9_6 : cap35265PairChunkMR 9 6 (13356) (15016) = true := by decide +kernel
private lemma p35265_9_7 : cap35265PairChunkMR 9 7 (2250) (3291) = true := by decide +kernel
private lemma cap35265BlkOk_18 : (cap35265RBlks.getD 18 cap35265RBlkDef).lo ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 18 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_8 18 (by decide) (-1130209778200) (1520013479992) (27449965365) (29722008) (6707720) (-744709) (13356) (2250) (cap35265PairChunkMR_fst p35265_9_0) (cap35265PairChunkMR_fst p35265_9_1) (cap35265PairChunkMR_fst p35265_9_2) (cap35265PairChunkMR_fst p35265_9_3) (cap35265PairChunkMR_fst p35265_9_4) (cap35265PairChunkMR_fst p35265_9_5) (cap35265PairChunkMR_fst p35265_9_6) (cap35265PairChunkMR_fst p35265_9_7) (by decide)
private lemma cap35265BlkOk_19 : (cap35265RBlks.getD 19 cap35265RBlkDef).lo ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 19 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_8 19 (by decide) (-1621393800013) (2151519675590) (39830270320) (4472019) (10792821) (-1066960) (15016) (3291) (cap35265PairChunkMR_snd p35265_9_0) (cap35265PairChunkMR_snd p35265_9_1) (cap35265PairChunkMR_snd p35265_9_2) (cap35265PairChunkMR_snd p35265_9_3) (cap35265PairChunkMR_snd p35265_9_4) (cap35265PairChunkMR_snd p35265_9_5) (cap35265PairChunkMR_snd p35265_9_6) (cap35265PairChunkMR_snd p35265_9_7) (by decide)

private lemma p35265_10_0 : cap35265PairChunkMR 10 0 (-195704201937) (-12438336730649) = true := by decide +kernel
private lemma p35265_10_1 : cap35265PairChunkMR 10 1 (257523585483) (15639770162713) = true := by decide +kernel
private lemma p35265_10_2 : cap35265PairChunkMR 10 2 (4840980937) (318352203239) = true := by decide +kernel
private lemma p35265_10_3 : cap35265PairChunkMR 10 3 (-2368216) (-1205422063) = true := by decide +kernel
private lemma p35265_10_4 : cap35265PairChunkMR 10 4 (1390343) (117538172) = true := by decide +kernel
private lemma p35265_10_5 : cap35265PairChunkMR 10 5 (-128448) (-7685441) = true := by decide +kernel
private lemma p35265_10_6 : cap35265PairChunkMR 10 6 (1492) (-24915) = true := by decide +kernel
private lemma p35265_10_7 : cap35265PairChunkMR 10 7 (400) (24548) = true := by decide +kernel
private lemma cap35265BlkOk_20 : (cap35265RBlks.getD 20 cap35265RBlkDef).lo ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 20 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_8 20 (by decide) (-195704201937) (257523585483) (4840980937) (-2368216) (1390343) (-128448) (1492) (400) (cap35265PairChunkMR_fst p35265_10_0) (cap35265PairChunkMR_fst p35265_10_1) (cap35265PairChunkMR_fst p35265_10_2) (cap35265PairChunkMR_fst p35265_10_3) (cap35265PairChunkMR_fst p35265_10_4) (cap35265PairChunkMR_fst p35265_10_5) (cap35265PairChunkMR_fst p35265_10_6) (cap35265PairChunkMR_fst p35265_10_7) (by decide)
private lemma cap35265BlkOk_21 : (cap35265RBlks.getD 21 cap35265RBlkDef).lo ≤ (cap35265EvalBlkMR (cap35265RBlks.getD 21 cap35265RBlkDef)).lo :=
  cap35265_blk_lo_ge_8 21 (by decide) (-12438336730649) (15639770162713) (318352203239) (-1205422063) (117538172) (-7685441) (-24915) (24548) (cap35265PairChunkMR_snd p35265_10_0) (cap35265PairChunkMR_snd p35265_10_1) (cap35265PairChunkMR_snd p35265_10_2) (cap35265PairChunkMR_snd p35265_10_3) (cap35265PairChunkMR_snd p35265_10_4) (cap35265PairChunkMR_snd p35265_10_5) (cap35265PairChunkMR_snd p35265_10_6) (cap35265PairChunkMR_snd p35265_10_7) (by decide)

lemma cap35265RBlks_mr_chk : ∀ blk ∈ cap35265RBlks, blk.lo ≤ (cap35265EvalBlkMR blk).lo := by
  intro blk hblk
  rcases List.mem_iff_getElem.mp hblk with ⟨k, hk, rfl⟩
  have hk22 : k < 22 := by simpa [cap35265RBlks, cap35265RBlks_0] using hk
  have hget : cap35265RBlks[k]'hk = cap35265RBlks.getD k cap35265RBlkDef := (List.getD_eq_getElem _ _ hk).symm
  rw [hget]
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
