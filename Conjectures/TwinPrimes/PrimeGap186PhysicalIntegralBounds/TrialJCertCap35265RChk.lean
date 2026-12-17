import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCapFast
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap35265PeA
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap35265PeB

set_option Elab.async false

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186 Complex

def cap35265PeMain : List (ℕ × List CBox) := cap35265PeMainA ++ cap35265PeMainB

def cap35265MaskBox : ℕ → IBox
  | 0 => maskOneBox | 1 => maskAlphaPlusBox | 2 => maskNegC2Box | 3 => maskC1Box | _ => maskC0Box

structure Cap35265RBlk where
  a : ℕ
  b : ℕ
  rc : ℕ
  W : ℕ
  mid : ℕ
  sh0 : ℕ × ℕ × ℕ × ℕ
  sh1 : ℕ × ℕ × ℕ × ℕ
  sh2 : ℕ × ℕ × ℕ × ℕ
  lo : ℤ

def cap35265RBlkDef : Cap35265RBlk := ⟨0, 0, 0, 1, 0, (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), 0⟩

def cap35265RBlks_0 : List Cap35265RBlk := [
  ⟨87195, 87243, 87219, 24, 4, (0, 0, 1, 15), (1, 15, 1, 27), (1, 27, 1, 29), 7669053619500000000000000000000000000⟩,
  ⟨87243, 87476, 87359, 117, 4, (0, 0, 1, 14), (1, 14, 1, 27), (1, 27, 1, 29), 36390315634600000000000000000000000000⟩,
  ⟨87476, 87488, 87482, 6, 4, (0, 0, 1, 14), (1, 14, 1, 26), (1, 26, 1, 29), 1836686957000000000000000000000000000⟩,
  ⟨87488, 87708, 87598, 110, 4, (0, 0, 1, 13), (1, 13, 1, 26), (1, 26, 1, 29), 33024115776000000000000000000000000000⟩,
  ⟨87708, 87907, 87807, 100, 4, (0, 0, 1, 12), (1, 12, 1, 26), (1, 26, 1, 29), 28816933089100000000000000000000000000⟩,
  ⟨87907, 88086, 87996, 90, 4, (0, 0, 1, 11), (1, 11, 1, 26), (1, 26, 1, 29), 25070707115200000000000000000000000000⟩,
  ⟨88086, 88136, 88111, 25, 4, (0, 0, 1, 10), (1, 10, 1, 26), (1, 26, 1, 29), 6859980869600000000000000000000000000⟩,
  ⟨88136, 88247, 88191, 56, 4, (0, 0, 1, 10), (1, 10, 1, 26), (1, 26, 1, 28), 15007111026800000000000000000000000000⟩,
  ⟨88247, 88332, 88289, 43, 4, (0, 0, 1, 9), (1, 9, 1, 26), (1, 26, 1, 28), 11285780267900000000000000000000000000⟩,
  ⟨88332, 88392, 88362, 30, 4, (0, 0, 1, 9), (1, 9, 1, 25), (1, 25, 1, 28), 7859265359800000000000000000000000000⟩,
  ⟨88392, 88523, 88457, 66, 4, (0, 0, 1, 8), (1, 8, 1, 25), (1, 25, 1, 28), 16852792017600000000000000000000000000⟩,
  ⟨88523, 88641, 88582, 59, 4, (0, 0, 1, 7), (1, 7, 1, 25), (1, 25, 1, 28), 14822581838400000000000000000000000000⟩,
  ⟨88641, 88747, 88694, 53, 4, (0, 0, 1, 6), (1, 6, 1, 25), (1, 25, 1, 28), 13028277505000000000000000000000000000⟩,
  ⟨88747, 88843, 88795, 48, 4, (0, 0, 1, 5), (1, 5, 1, 25), (1, 25, 1, 28), 11566596484800000000000000000000000000⟩,
  ⟨88843, 88929, 88886, 43, 4, (0, 0, 1, 4), (1, 4, 1, 25), (1, 25, 1, 28), 10175331659200000000000000000000000000⟩,
  ⟨88929, 89007, 88968, 39, 4, (0, 0, 1, 3), (1, 3, 1, 25), (1, 25, 1, 28), 9077463742700000000000000000000000000⟩,
  ⟨89007, 89077, 89042, 35, 4, (0, 0, 1, 2), (1, 2, 1, 25), (1, 25, 1, 28), 8024661209200000000000000000000000000⟩,
  ⟨89077, 89103, 89090, 13, 4, (0, 0, 1, 1), (1, 1, 1, 25), (1, 25, 1, 28), 2951391125900000000000000000000000000⟩,
  ⟨89103, 89140, 89121, 19, 4, (0, 0, 1, 1), (1, 1, 1, 24), (1, 24, 1, 28), 4172893689700000000000000000000000000⟩,
  ⟨89140, 89191, 89165, 26, 4, (0, 0, 1, 0), (1, 0, 1, 24), (1, 24, 1, 28), 5699703641700000000000000000000000000⟩,
  ⟨89191, 89197, 89194, 3, 4, (0, 0, 1, 0), (1, 0, 1, 24), (1, 24, 1, 27), 666592602300000000000000000000000000⟩,
  ⟨89197, 89525, 89361, 164, 4, (0, 0, 0, 0), (0, 0, 1, 24), (1, 24, 1, 27), 35186900767200000000000000000000000000⟩
]
def cap35265RBlks : List Cap35265RBlk := cap35265RBlks_0

def cap35265BlkL1 (blk : Cap35265RBlk) (s₁ s₂ : Fin 11) : ℤ :=
  let mAbs := (cap35265MaskBox blk.mid).absHi
  let r012 := k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  (evalKernelL1BlockBox blk.a blk.b mAbs r012.2.2 s₁ s₂).hi

private def cap35265BlkL1Mat (blk : Cap35265RBlk) : List (List ℤ) :=
  let mAbs := (cap35265MaskBox blk.mid).absHi
  let rData := k012PolyBoxData blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  let kMax : Fin 11 → ℤ := fun s => (rData.getD s.1 ([], 0, 0)).2.2
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      cdivNat (evalKernelL1BlockBox blk.a blk.b mAbs kMax s₁ s₂).hi 1000000000000

private def cap35265MatAdd (A B : List (List ℤ)) : List (List ℤ) :=
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      ((A.getD s₁.1 []).getD s₂.1 0) + ((B.getD s₁.1 []).getD s₂.1 0)
def cap35265MatGet (A : List (List ℤ)) (s₁ s₂ : Fin 11) : ℤ := (A.getD s₁.1 []).getD s₂.1 0
def cap35265L1Fold (xs : List Cap35265RBlk) : List (List ℤ) :=
  xs.foldl (fun acc b => cap35265MatAdd acc (cap35265BlkL1Mat b)) []

private lemma cap35265MatGet_add (A B : List (List ℤ)) (s₁ s₂ : Fin 11) :
    cap35265MatGet (cap35265MatAdd A B) s₁ s₂ = cap35265MatGet A s₁ s₂ + cap35265MatGet B s₁ s₂ := by
  unfold cap35265MatGet cap35265MatAdd
  simp

private lemma cap35265MatGet_blkL1Mat (blk : Cap35265RBlk) (s₁ s₂ : Fin 11) :
    cap35265MatGet (cap35265BlkL1Mat blk) s₁ s₂ = cdivNat (cap35265BlkL1 blk s₁ s₂) 1000000000000 := by
  unfold cap35265MatGet cap35265BlkL1Mat cap35265BlkL1
  dsimp only
  simp only [List.getD_eq_getElem, List.length_map, List.length_finRange, s₁.2, s₂.2,
    List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
  have hk : (fun s : Fin 11 => ((k012PolyBoxData blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10).getD s.1 ([], 0, 0)).2.2) =
      (k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10).2.2 := by
    funext s; rw [k012PolyBoxData_getD]
  rw [hk]

lemma cap35265MatGet_foldl (xs : List Cap35265RBlk) (init : List (List ℤ)) (s₁ s₂ : Fin 11) :
    cap35265MatGet (xs.foldl (fun acc b => cap35265MatAdd acc (cap35265BlkL1Mat b)) init) s₁ s₂ =
      cap35265MatGet init s₁ s₂ + (xs.map (fun b => cdivNat (cap35265BlkL1 b s₁ s₂) 1000000000000)).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, cap35265MatGet_add, cap35265MatGet_blkL1Mat]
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
    (cap35265RBlks.map (fun b => b.lo)).sum = 306045135999200000000000000000000000000 := by
  decide +kernel

def cap35265PrecompMR (blk : Cap35265RBlk) : BlockPrecompMR :=
  let rData := k012PolyBoxData blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  mkBlockPrecompMR blk.a blk.b blk.rc blk.W 10 16 35 (cap35265MaskBox blk.mid) rData

def cap35265EvalBlkMR (blk : Cap35265RBlk) : IBox :=
  evalBlockWithPreMR (cap35265PrecompMR blk) cap35265PeMain

private def cap35265PeC (j : ℕ) : List (ℕ × List CBox) := (cap35265PeMain.drop (j * 24)).take 24

private lemma cap35265PeMain_split4 :
    cap35265PeMain = cap35265PeC 0 ++ cap35265PeC 1 ++ cap35265PeC 2 ++ cap35265PeC 3 := by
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
  unfold cap35265PeC
  simpa [List.append_assoc] using h0.symm

private def cap35265ChunkMR (k j : ℕ) (q : ℤ) : Bool :=
  decide (q * 10000000000000000000000000 ≤ (evalBlockWithPreMR (cap35265PrecompMR (cap35265RBlks.getD k cap35265RBlkDef)) (cap35265PeC j)).lo)

private lemma c35265_0_0 : cap35265ChunkMR 0 0 (767321255698) = true := by decide +kernel
private lemma c35265_0_1 : cap35265ChunkMR 0 1 (-410578532) = true := by decide +kernel
private lemma c35265_0_2 : cap35265ChunkMR 0 2 (-5310389) = true := by decide +kernel
private lemma c35265_0_3 : cap35265ChunkMR 0 3 (-4774) = true := by decide +kernel
private lemma cap35265BlkOk_0 :
    (cap35265RBlks.getD 0 cap35265RBlkDef).lo ≤
      (cap35265EvalBlkMR (cap35265RBlks.getD 0 cap35265RBlkDef)).lo :=
  evalBlockWithPreMR_lo_ge_4 _ cap35265PeMain (cap35265PeC 0) (cap35265PeC 1) (cap35265PeC 2) (cap35265PeC 3)
    cap35265PeMain_split4 (767321255698 * 10000000000000000000000000) (-410578532 * 10000000000000000000000000) (-5310389 * 10000000000000000000000000) (-4774 * 10000000000000000000000000) _
    c35265_0_0 c35265_0_1 c35265_0_2 c35265_0_3 (by decide)

private lemma c35265_1_0 : cap35265ChunkMR 1 0 (3638484035239) = true := by decide +kernel
private lemma c35265_1_1 : cap35265ChunkMR 1 1 (577816300) = true := by decide +kernel
private lemma c35265_1_2 : cap35265ChunkMR 1 2 (-30274540) = true := by decide +kernel
private lemma c35265_1_3 : cap35265ChunkMR 1 3 (-13502) = true := by decide +kernel
private lemma cap35265BlkOk_1 :
    (cap35265RBlks.getD 1 cap35265RBlkDef).lo ≤
      (cap35265EvalBlkMR (cap35265RBlks.getD 1 cap35265RBlkDef)).lo :=
  evalBlockWithPreMR_lo_ge_4 _ cap35265PeMain (cap35265PeC 0) (cap35265PeC 1) (cap35265PeC 2) (cap35265PeC 3)
    cap35265PeMain_split4 (3638484035239 * 10000000000000000000000000) (577816300 * 10000000000000000000000000) (-30274540 * 10000000000000000000000000) (-13502 * 10000000000000000000000000) _
    c35265_1_0 c35265_1_1 c35265_1_2 c35265_1_3 (by decide)

private lemma c35265_2_0 : cap35265ChunkMR 2 0 (183493242470) = true := by decide +kernel
private lemma c35265_2_1 : cap35265ChunkMR 2 1 (177208369) = true := by decide +kernel
private lemma c35265_2_2 : cap35265ChunkMR 2 2 (-1754977) = true := by decide +kernel
private lemma c35265_2_3 : cap35265ChunkMR 2 3 (-123) = true := by decide +kernel
private lemma cap35265BlkOk_2 :
    (cap35265RBlks.getD 2 cap35265RBlkDef).lo ≤
      (cap35265EvalBlkMR (cap35265RBlks.getD 2 cap35265RBlkDef)).lo :=
  evalBlockWithPreMR_lo_ge_4 _ cap35265PeMain (cap35265PeC 0) (cap35265PeC 1) (cap35265PeC 2) (cap35265PeC 3)
    cap35265PeMain_split4 (183493242470 * 10000000000000000000000000) (177208369 * 10000000000000000000000000) (-1754977 * 10000000000000000000000000) (-123 * 10000000000000000000000000) _
    c35265_2_0 c35265_2_1 c35265_2_2 c35265_2_3 (by decide)

private lemma c35265_3_0 : cap35265ChunkMR 3 0 (3295623962121) = true := by decide +kernel
private lemma c35265_3_1 : cap35265ChunkMR 3 1 (6822774583) = true := by decide +kernel
private lemma c35265_3_2 : cap35265ChunkMR 3 2 (-35170634) = true := by decide +kernel
private lemma c35265_3_3 : cap35265ChunkMR 3 3 (11568) = true := by decide +kernel
private lemma cap35265BlkOk_3 :
    (cap35265RBlks.getD 3 cap35265RBlkDef).lo ≤
      (cap35265EvalBlkMR (cap35265RBlks.getD 3 cap35265RBlkDef)).lo :=
  evalBlockWithPreMR_lo_ge_4 _ cap35265PeMain (cap35265PeC 0) (cap35265PeC 1) (cap35265PeC 2) (cap35265PeC 3)
    cap35265PeMain_split4 (3295623962121 * 10000000000000000000000000) (6822774583 * 10000000000000000000000000) (-35170634 * 10000000000000000000000000) (11568 * 10000000000000000000000000) _
    c35265_3_0 c35265_3_1 c35265_3_2 c35265_3_3 (by decide)

private lemma c35265_4_0 : cap35265ChunkMR 4 0 (2867916850090) = true := by decide +kernel
private lemma c35265_4_1 : cap35265ChunkMR 4 1 (13812004009) = true := by decide +kernel
private lemma c35265_4_2 : cap35265ChunkMR 4 2 (-35583204) = true := by decide +kernel
private lemma c35265_4_3 : cap35265ChunkMR 4 3 (38045) = true := by decide +kernel
private lemma cap35265BlkOk_4 :
    (cap35265RBlks.getD 4 cap35265RBlkDef).lo ≤
      (cap35265EvalBlkMR (cap35265RBlks.getD 4 cap35265RBlkDef)).lo :=
  evalBlockWithPreMR_lo_ge_4 _ cap35265PeMain (cap35265PeC 0) (cap35265PeC 1) (cap35265PeC 2) (cap35265PeC 3)
    cap35265PeMain_split4 (2867916850090 * 10000000000000000000000000) (13812004009 * 10000000000000000000000000) (-35583204 * 10000000000000000000000000) (38045 * 10000000000000000000000000) _
    c35265_4_0 c35265_4_1 c35265_4_2 c35265_4_3 (by decide)

private lemma c35265_5_0 : cap35265ChunkMR 5 0 (2486172577771) = true := by decide +kernel
private lemma c35265_5_1 : cap35265ChunkMR 5 1 (20931290972) = true := by decide +kernel
private lemma c35265_5_2 : cap35265ChunkMR 5 2 (-33217732) = true := by decide +kernel
private lemma c35265_5_3 : cap35265ChunkMR 5 3 (60539) = true := by decide +kernel
private lemma cap35265BlkOk_5 :
    (cap35265RBlks.getD 5 cap35265RBlkDef).lo ≤
      (cap35265EvalBlkMR (cap35265RBlks.getD 5 cap35265RBlkDef)).lo :=
  evalBlockWithPreMR_lo_ge_4 _ cap35265PeMain (cap35265PeC 0) (cap35265PeC 1) (cap35265PeC 2) (cap35265PeC 3)
    cap35265PeMain_split4 (2486172577771 * 10000000000000000000000000) (20931290972 * 10000000000000000000000000) (-33217732 * 10000000000000000000000000) (60539 * 10000000000000000000000000) _
    c35265_5_0 c35265_5_1 c35265_5_2 c35265_5_3 (by decide)

private lemma c35265_6_0 : cap35265ChunkMR 6 0 (678405910992) = true := by decide +kernel
private lemma c35265_6_1 : cap35265ChunkMR 6 1 (7601337266) = true := by decide +kernel
private lemma c35265_6_2 : cap35265ChunkMR 6 2 (-9182766) = true := by decide +kernel
private lemma c35265_6_3 : cap35265ChunkMR 6 3 (21518) = true := by decide +kernel
private lemma cap35265BlkOk_6 :
    (cap35265RBlks.getD 6 cap35265RBlkDef).lo ≤
      (cap35265EvalBlkMR (cap35265RBlks.getD 6 cap35265RBlkDef)).lo :=
  evalBlockWithPreMR_lo_ge_4 _ cap35265PeMain (cap35265PeC 0) (cap35265PeC 1) (cap35265PeC 2) (cap35265PeC 3)
    cap35265PeMain_split4 (678405910992 * 10000000000000000000000000) (7601337266 * 10000000000000000000000000) (-9182766 * 10000000000000000000000000) (21518 * 10000000000000000000000000) _
    c35265_6_0 c35265_6_1 c35265_6_2 c35265_6_3 (by decide)

private lemma c35265_7_0 : cap35265ChunkMR 7 0 (1480691317913) = true := by decide +kernel
private lemma c35265_7_1 : cap35265ChunkMR 7 1 (20039514856) = true := by decide +kernel
private lemma c35265_7_2 : cap35265ChunkMR 7 2 (-19784785) = true := by decide +kernel
private lemma c35265_7_3 : cap35265ChunkMR 7 3 (54721) = true := by decide +kernel
private lemma cap35265BlkOk_7 :
    (cap35265RBlks.getD 7 cap35265RBlkDef).lo ≤
      (cap35265EvalBlkMR (cap35265RBlks.getD 7 cap35265RBlkDef)).lo :=
  evalBlockWithPreMR_lo_ge_4 _ cap35265PeMain (cap35265PeC 0) (cap35265PeC 1) (cap35265PeC 2) (cap35265PeC 3)
    cap35265PeMain_split4 (1480691317913 * 10000000000000000000000000) (20039514856 * 10000000000000000000000000) (-19784785 * 10000000000000000000000000) (54721 * 10000000000000000000000000) _
    c35265_7_0 c35265_7_1 c35265_7_2 c35265_7_3 (by decide)

private lemma c35265_8_0 : cap35265ChunkMR 8 0 (1109991225673) = true := by decide +kernel
private lemma c35265_8_1 : cap35265ChunkMR 8 1 (18600999920) = true := by decide +kernel
private lemma c35265_8_2 : cap35265ChunkMR 8 2 (-14246707) = true := by decide +kernel
private lemma c35265_8_3 : cap35265ChunkMR 8 3 (47945) = true := by decide +kernel
private lemma cap35265BlkOk_8 :
    (cap35265RBlks.getD 8 cap35265RBlkDef).lo ≤
      (cap35265EvalBlkMR (cap35265RBlks.getD 8 cap35265RBlkDef)).lo :=
  evalBlockWithPreMR_lo_ge_4 _ cap35265PeMain (cap35265PeC 0) (cap35265PeC 1) (cap35265PeC 2) (cap35265PeC 3)
    cap35265PeMain_split4 (1109991225673 * 10000000000000000000000000) (18600999920 * 10000000000000000000000000) (-14246707 * 10000000000000000000000000) (47945 * 10000000000000000000000000) _
    c35265_8_0 c35265_8_1 c35265_8_2 c35265_8_3 (by decide)

private lemma c35265_9_0 : cap35265ChunkMR 9 0 (770933154169) = true := by decide +kernel
private lemma c35265_9_1 : cap35265ChunkMR 9 1 (15002728917) = true := by decide +kernel
private lemma c35265_9_2 : cap35265ChunkMR 9 2 (-9383709) = true := by decide +kernel
private lemma c35265_9_3 : cap35265ChunkMR 9 3 (36647) = true := by decide +kernel
private lemma cap35265BlkOk_9 :
    (cap35265RBlks.getD 9 cap35265RBlkDef).lo ≤
      (cap35265EvalBlkMR (cap35265RBlks.getD 9 cap35265RBlkDef)).lo :=
  evalBlockWithPreMR_lo_ge_4 _ cap35265PeMain (cap35265PeC 0) (cap35265PeC 1) (cap35265PeC 2) (cap35265PeC 3)
    cap35265PeMain_split4 (770933154169 * 10000000000000000000000000) (15002728917 * 10000000000000000000000000) (-9383709 * 10000000000000000000000000) (36647 * 10000000000000000000000000) _
    c35265_9_0 c35265_9_1 c35265_9_2 c35265_9_3 (by decide)

private lemma c35265_10_0 : cap35265ChunkMR 10 0 (1646595716522) = true := by decide +kernel
private lemma c35265_10_1 : cap35265ChunkMR 10 1 (38701279697) = true := by decide +kernel
private lemma c35265_10_2 : cap35265ChunkMR 10 2 (-17880959) = true := by decide +kernel
private lemma c35265_10_3 : cap35265ChunkMR 10 3 (86532) = true := by decide +kernel
private lemma cap35265BlkOk_10 :
    (cap35265RBlks.getD 10 cap35265RBlkDef).lo ≤
      (cap35265EvalBlkMR (cap35265RBlks.getD 10 cap35265RBlkDef)).lo :=
  evalBlockWithPreMR_lo_ge_4 _ cap35265PeMain (cap35265PeC 0) (cap35265PeC 1) (cap35265PeC 2) (cap35265PeC 3)
    cap35265PeMain_split4 (1646595716522 * 10000000000000000000000000) (38701279697 * 10000000000000000000000000) (-17880959 * 10000000000000000000000000) (86532 * 10000000000000000000000000) _
    c35265_10_0 c35265_10_1 c35265_10_2 c35265_10_3 (by decide)

private lemma c35265_11_0 : cap35265ChunkMR 11 0 (1439662193427) = true := by decide +kernel
private lemma c35265_11_1 : cap35265ChunkMR 11 1 (42608015551) = true := by decide +kernel
private lemma c35265_11_2 : cap35265ChunkMR 11 2 (-12108053) = true := by decide +kernel
private lemma c35265_11_3 : cap35265ChunkMR 11 3 (82947) = true := by decide +kernel
private lemma cap35265BlkOk_11 :
    (cap35265RBlks.getD 11 cap35265RBlkDef).lo ≤
      (cap35265EvalBlkMR (cap35265RBlks.getD 11 cap35265RBlkDef)).lo :=
  evalBlockWithPreMR_lo_ge_4 _ cap35265PeMain (cap35265PeC 0) (cap35265PeC 1) (cap35265PeC 2) (cap35265PeC 3)
    cap35265PeMain_split4 (1439662193427 * 10000000000000000000000000) (42608015551 * 10000000000000000000000000) (-12108053 * 10000000000000000000000000) (82947 * 10000000000000000000000000) _
    c35265_11_0 c35265_11_1 c35265_11_2 c35265_11_3 (by decide)

private lemma c35265_12_0 : cap35265ChunkMR 12 0 (1257561944492) = true := by decide +kernel
private lemma c35265_12_1 : cap35265ChunkMR 12 1 (45272467079) = true := by decide +kernel
private lemma c35265_12_2 : cap35265ChunkMR 12 2 (-6736564) = true := by decide +kernel
private lemma c35265_12_3 : cap35265ChunkMR 12 3 (75515) = true := by decide +kernel
private lemma cap35265BlkOk_12 :
    (cap35265RBlks.getD 12 cap35265RBlkDef).lo ≤
      (cap35265EvalBlkMR (cap35265RBlks.getD 12 cap35265RBlkDef)).lo :=
  evalBlockWithPreMR_lo_ge_4 _ cap35265PeMain (cap35265PeC 0) (cap35265PeC 1) (cap35265PeC 2) (cap35265PeC 3)
    cap35265PeMain_split4 (1257561944492 * 10000000000000000000000000) (45272467079 * 10000000000000000000000000) (-6736564 * 10000000000000000000000000) (75515 * 10000000000000000000000000) _
    c35265_12_0 c35265_12_1 c35265_12_2 c35265_12_3 (by decide)

private lemma c35265_13_0 : cap35265ChunkMR 13 0 (1109385415656) = true := by decide +kernel
private lemma c35265_13_1 : cap35265ChunkMR 13 1 (47276199358) = true := by decide +kernel
private lemma c35265_13_2 : cap35265ChunkMR 13 2 (-2033059) = true := by decide +kernel
private lemma c35265_13_3 : cap35265ChunkMR 13 3 (66557) = true := by decide +kernel
private lemma cap35265BlkOk_13 :
    (cap35265RBlks.getD 13 cap35265RBlkDef).lo ≤
      (cap35265EvalBlkMR (cap35265RBlks.getD 13 cap35265RBlkDef)).lo :=
  evalBlockWithPreMR_lo_ge_4 _ cap35265PeMain (cap35265PeC 0) (cap35265PeC 1) (cap35265PeC 2) (cap35265PeC 3)
    cap35265PeMain_split4 (1109385415656 * 10000000000000000000000000) (47276199358 * 10000000000000000000000000) (-2033059 * 10000000000000000000000000) (66557 * 10000000000000000000000000) _
    c35265_13_0 c35265_13_1 c35265_13_2 c35265_13_3 (by decide)

private lemma c35265_14_0 : cap35265ChunkMR 14 0 (969699470916) = true := by decide +kernel
private lemma c35265_14_1 : cap35265ChunkMR 14 1 (47831677231) = true := by decide +kernel
private lemma c35265_14_2 : cap35265ChunkMR 14 2 (1961822) = true := by decide +kernel
private lemma c35265_14_3 : cap35265ChunkMR 14 3 (55992) = true := by decide +kernel
private lemma cap35265BlkOk_14 :
    (cap35265RBlks.getD 14 cap35265RBlkDef).lo ≤
      (cap35265EvalBlkMR (cap35265RBlks.getD 14 cap35265RBlkDef)).lo :=
  evalBlockWithPreMR_lo_ge_4 _ cap35265PeMain (cap35265PeC 0) (cap35265PeC 1) (cap35265PeC 2) (cap35265PeC 3)
    cap35265PeMain_split4 (969699470916 * 10000000000000000000000000) (47831677231 * 10000000000000000000000000) (1961822 * 10000000000000000000000000) (55992 * 10000000000000000000000000) _
    c35265_14_0 c35265_14_1 c35265_14_2 c35265_14_3 (by decide)

private lemma c35265_15_0 : cap35265ChunkMR 15 0 (859569354988) = true := by decide +kernel
private lemma c35265_15_1 : cap35265ChunkMR 15 1 (48171739835) = true := by decide +kernel
private lemma c35265_15_2 : cap35265ChunkMR 15 2 (5233361) = true := by decide +kernel
private lemma c35265_15_3 : cap35265ChunkMR 15 3 (46115) = true := by decide +kernel
private lemma cap35265BlkOk_15 :
    (cap35265RBlks.getD 15 cap35265RBlkDef).lo ≤
      (cap35265EvalBlkMR (cap35265RBlks.getD 15 cap35265RBlkDef)).lo :=
  evalBlockWithPreMR_lo_ge_4 _ cap35265PeMain (cap35265PeC 0) (cap35265PeC 1) (cap35265PeC 2) (cap35265PeC 3)
    cap35265PeMain_split4 (859569354988 * 10000000000000000000000000) (48171739835 * 10000000000000000000000000) (5233361 * 10000000000000000000000000) (46115 * 10000000000000000000000000) _
    c35265_15_0 c35265_15_1 c35265_15_2 c35265_15_3 (by decide)

private lemma c35265_16_0 : cap35265ChunkMR 16 0 (755120159101) = true := by decide +kernel
private lemma c35265_16_1 : cap35265ChunkMR 16 1 (47338176351) = true := by decide +kernel
private lemma c35265_16_2 : cap35265ChunkMR 16 2 (7749179) = true := by decide +kernel
private lemma c35265_16_3 : cap35265ChunkMR 16 3 (36320) = true := by decide +kernel
private lemma cap35265BlkOk_16 :
    (cap35265RBlks.getD 16 cap35265RBlkDef).lo ≤
      (cap35265EvalBlkMR (cap35265RBlks.getD 16 cap35265RBlkDef)).lo :=
  evalBlockWithPreMR_lo_ge_4 _ cap35265PeMain (cap35265PeC 0) (cap35265PeC 1) (cap35265PeC 2) (cap35265PeC 3)
    cap35265PeMain_split4 (755120159101 * 10000000000000000000000000) (47338176351 * 10000000000000000000000000) (7749179 * 10000000000000000000000000) (36320 * 10000000000000000000000000) _
    c35265_16_0 c35265_16_1 c35265_16_2 c35265_16_3 (by decide)

private lemma c35265_17_0 : cap35265ChunkMR 17 0 (276522198545) = true := by decide +kernel
private lemma c35265_17_1 : cap35265ChunkMR 17 1 (18613244407) = true := by decide +kernel
private lemma c35265_17_2 : cap35265ChunkMR 17 2 (3657643) = true := by decide +kernel
private lemma c35265_17_3 : cap35265ChunkMR 17 3 (12036) = true := by decide +kernel
private lemma cap35265BlkOk_17 :
    (cap35265RBlks.getD 17 cap35265RBlkDef).lo ≤
      (cap35265EvalBlkMR (cap35265RBlks.getD 17 cap35265RBlkDef)).lo :=
  evalBlockWithPreMR_lo_ge_4 _ cap35265PeMain (cap35265PeC 0) (cap35265PeC 1) (cap35265PeC 2) (cap35265PeC 3)
    cap35265PeMain_split4 (276522198545 * 10000000000000000000000000) (18613244407 * 10000000000000000000000000) (3657643 * 10000000000000000000000000) (12036 * 10000000000000000000000000) _
    c35265_17_0 c35265_17_1 c35265_17_2 c35265_17_3 (by decide)

private lemma c35265_18_0 : cap35265ChunkMR 18 0 (389803703005) = true := by decide +kernel
private lemma c35265_18_1 : cap35265ChunkMR 18 1 (27479687373) = true := by decide +kernel
private lemma c35265_18_2 : cap35265ChunkMR 18 2 (5963012) = true := by decide +kernel
private lemma c35265_18_3 : cap35265ChunkMR 18 3 (15605) = true := by decide +kernel
private lemma cap35265BlkOk_18 :
    (cap35265RBlks.getD 18 cap35265RBlkDef).lo ≤
      (cap35265EvalBlkMR (cap35265RBlks.getD 18 cap35265RBlkDef)).lo :=
  evalBlockWithPreMR_lo_ge_4 _ cap35265PeMain (cap35265PeC 0) (cap35265PeC 1) (cap35265PeC 2) (cap35265PeC 3)
    cap35265PeMain_split4 (389803703005 * 10000000000000000000000000) (27479687373 * 10000000000000000000000000) (5963012 * 10000000000000000000000000) (15605 * 10000000000000000000000000) _
    c35265_18_0 c35265_18_1 c35265_18_2 c35265_18_3 (by decide)

private lemma c35265_19_0 : cap35265ChunkMR 19 0 (530125877692) = true := by decide +kernel
private lemma c35265_19_1 : cap35265ChunkMR 19 1 (39834742341) = true := by decide +kernel
private lemma c35265_19_2 : cap35265ChunkMR 19 2 (9725862) = true := by decide +kernel
private lemma c35265_19_3 : cap35265ChunkMR 19 3 (18306) = true := by decide +kernel
private lemma cap35265BlkOk_19 :
    (cap35265RBlks.getD 19 cap35265RBlkDef).lo ≤
      (cap35265EvalBlkMR (cap35265RBlks.getD 19 cap35265RBlkDef)).lo :=
  evalBlockWithPreMR_lo_ge_4 _ cap35265PeMain (cap35265PeC 0) (cap35265PeC 1) (cap35265PeC 2) (cap35265PeC 3)
    cap35265PeMain_split4 (530125877692 * 10000000000000000000000000) (39834742341 * 10000000000000000000000000) (9725862 * 10000000000000000000000000) (18306 * 10000000000000000000000000) _
    c35265_19_0 c35265_19_1 c35265_19_2 c35265_19_3 (by decide)

private lemma c35265_20_0 : cap35265ChunkMR 20 0 (61819383749) = true := by decide +kernel
private lemma c35265_20_1 : cap35265ChunkMR 20 1 (4838612722) = true := by decide +kernel
private lemma c35265_20_2 : cap35265ChunkMR 20 2 (1261895) = true := by decide +kernel
private lemma c35265_20_3 : cap35265ChunkMR 20 3 (1891) = true := by decide +kernel
private lemma cap35265BlkOk_20 :
    (cap35265RBlks.getD 20 cap35265RBlkDef).lo ≤
      (cap35265EvalBlkMR (cap35265RBlks.getD 20 cap35265RBlkDef)).lo :=
  evalBlockWithPreMR_lo_ge_4 _ cap35265PeMain (cap35265PeC 0) (cap35265PeC 1) (cap35265PeC 2) (cap35265PeC 3)
    cap35265PeMain_split4 (61819383749 * 10000000000000000000000000) (4838612722 * 10000000000000000000000000) (1261895 * 10000000000000000000000000) (1891 * 10000000000000000000000000) _
    c35265_20_0 c35265_20_1 c35265_20_2 c35265_20_3 (by decide)

private lemma c35265_21_0 : cap35265ChunkMR 21 0 (3201433443195) = true := by decide +kernel
private lemma c35265_21_1 : cap35265ChunkMR 21 1 (317146781189) = true := by decide +kernel
private lemma c35265_21_2 : cap35265ChunkMR 21 2 (109852731) = true := by decide +kernel
private lemma c35265_21_3 : cap35265ChunkMR 21 3 (-366) = true := by decide +kernel
private lemma cap35265BlkOk_21 :
    (cap35265RBlks.getD 21 cap35265RBlkDef).lo ≤
      (cap35265EvalBlkMR (cap35265RBlks.getD 21 cap35265RBlkDef)).lo :=
  evalBlockWithPreMR_lo_ge_4 _ cap35265PeMain (cap35265PeC 0) (cap35265PeC 1) (cap35265PeC 2) (cap35265PeC 3)
    cap35265PeMain_split4 (3201433443195 * 10000000000000000000000000) (317146781189 * 10000000000000000000000000) (109852731 * 10000000000000000000000000) (-366 * 10000000000000000000000000) _
    c35265_21_0 c35265_21_1 c35265_21_2 c35265_21_3 (by decide)

lemma cap35265RBlks_mr_chk : ∀ blk ∈ cap35265RBlks,
    blk.lo ≤ (cap35265EvalBlkMR blk).lo := by
  intro blk hblk
  rw [List.mem_iff_getElem] at hblk
  rcases hblk with ⟨k, hk, rfl⟩
  have hlen : cap35265RBlks.length = 22 := by decide
  have hk22 : k < 22 := by omega
  have hget : cap35265RBlks[k]'hk = cap35265RBlks.getD k cap35265RBlkDef := by
    rw [List.getD_eq_getElem _ _ hk]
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

private lemma cap35265L1Fold_ok : cap35265MatLe (cap35265L1Fold cap35265RBlks_0) cap35265RBd32List = true := by decide +kernel

lemma cap35265RBd32_sum_ok : ∀ s₁ s₂ : Fin 11, (cap35265RBlks.map (fun b => cdivNat (cap35265BlkL1 b s₁ s₂) 1000000000000)).sum ≤ cap35265RBd32 s₁ s₂ := by
  intro s₁ s₂
  have hle : cap35265MatGet (cap35265L1Fold cap35265RBlks_0) s₁ s₂ ≤ cap35265RBd32 s₁ s₂ :=
    cap35265MatLe_get (cap35265L1Fold cap35265RBlks_0) cap35265RBd32List s₁.1 s₂.1 cap35265L1Fold_ok (cap35265RBd32_nn s₁ s₂)
  have hfold := cap35265MatGet_foldl cap35265RBlks_0 [] s₁ s₂
  have h0 : cap35265MatGet [] s₁ s₂ = 0 := by simp [cap35265MatGet]
  change (cap35265RBlks_0.map (fun b => cdivNat (cap35265BlkL1 b s₁ s₂) 1000000000000)).sum ≤ cap35265RBd32 s₁ s₂
  unfold cap35265L1Fold at hle
  linarith

end PrimeGap186PhysicalIntegralBounds
