import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCapFast
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap35419PeA
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap35419PeB

set_option Elab.async false

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186 Complex

def cap35419PeMain : List (ℕ × List CBox) := cap35419PeMainA ++ cap35419PeMainB

def cap35419MaskBox : ℕ → IBox
  | 0 => maskOneBox | 1 => maskAlphaPlusBox | 2 => maskNegC2Box | 3 => maskC1Box | _ => maskC0Box

structure Cap35419RBlk where
  a : ℕ
  b : ℕ
  rc : ℕ
  W : ℕ
  mid : ℕ
  sh0 : ℕ × ℕ × ℕ × ℕ
  sh1 : ℕ × ℕ × ℕ × ℕ
  sh2 : ℕ × ℕ × ℕ × ℕ
  lo : ℤ

def cap35419RBlkDef : Cap35419RBlk := ⟨0, 0, 0, 1, 0, (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), 0⟩

def cap35419RBlks_0 : List Cap35419RBlk := [
  ⟨87250, 87476, 87363, 113, 3, (0, 0, 1, 14), (1, 14, 1, 27), (1, 27, 1, 29), 3941986889561300000000000000000000000000⟩,
  ⟨87476, 87488, 87482, 6, 3, (0, 0, 1, 14), (1, 14, 1, 26), (1, 26, 1, 29), 205240820059700000000000000000000000000⟩,
  ⟨87488, 87708, 87598, 110, 3, (0, 0, 1, 13), (1, 13, 1, 26), (1, 26, 1, 29), 3690309454520300000000000000000000000000⟩,
  ⟨87708, 87907, 87807, 100, 3, (0, 0, 1, 12), (1, 12, 1, 26), (1, 26, 1, 29), 3220214726508600000000000000000000000000⟩,
  ⟨87907, 88086, 87996, 90, 3, (0, 0, 1, 11), (1, 11, 1, 26), (1, 26, 1, 29), 2801616441002200000000000000000000000000⟩,
  ⟨88086, 88136, 88111, 25, 3, (0, 0, 1, 10), (1, 10, 1, 26), (1, 26, 1, 29), 766598707802600000000000000000000000000⟩,
  ⟨88136, 88247, 88191, 56, 3, (0, 0, 1, 10), (1, 10, 1, 26), (1, 26, 1, 28), 1677043967680100000000000000000000000000⟩,
  ⟨88247, 88332, 88289, 43, 3, (0, 0, 1, 9), (1, 9, 1, 26), (1, 26, 1, 28), 1261193186274000000000000000000000000000⟩,
  ⟨88332, 88392, 88362, 30, 3, (0, 0, 1, 9), (1, 9, 1, 25), (1, 25, 1, 28), 878281972137700000000000000000000000000⟩,
  ⟨88392, 88523, 88457, 66, 3, (0, 0, 1, 8), (1, 8, 1, 25), (1, 25, 1, 28), 1883330375377000000000000000000000000000⟩,
  ⟨88523, 88641, 88582, 59, 3, (0, 0, 1, 7), (1, 7, 1, 25), (1, 25, 1, 28), 1656463916374200000000000000000000000000⟩,
  ⟨88641, 88747, 88694, 53, 3, (0, 0, 1, 6), (1, 6, 1, 25), (1, 25, 1, 28), 1455956099926300000000000000000000000000⟩,
  ⟨88747, 88843, 88795, 48, 3, (0, 0, 1, 5), (1, 5, 1, 25), (1, 25, 1, 28), 1292616628793400000000000000000000000000⟩,
  ⟨88843, 88929, 88886, 43, 3, (0, 0, 1, 4), (1, 4, 1, 25), (1, 25, 1, 28), 1137143673929500000000000000000000000000⟩,
  ⟨88929, 89007, 88968, 39, 3, (0, 0, 1, 3), (1, 3, 1, 25), (1, 25, 1, 28), 1014457043713900000000000000000000000000⟩,
  ⟨89007, 89077, 89042, 35, 3, (0, 0, 1, 2), (1, 2, 1, 25), (1, 25, 1, 28), 896804962501100000000000000000000000000⟩,
  ⟨89077, 89103, 89090, 13, 3, (0, 0, 1, 1), (1, 1, 1, 25), (1, 25, 1, 28), 329837076969400000000000000000000000000⟩,
  ⟨89103, 89140, 89121, 19, 3, (0, 0, 1, 1), (1, 1, 1, 24), (1, 24, 1, 28), 466348896688800000000000000000000000000⟩,
  ⟨89140, 89191, 89165, 26, 3, (0, 0, 1, 0), (1, 0, 1, 24), (1, 24, 1, 28), 636982069938000000000000000000000000000⟩,
  ⟨89191, 89197, 89194, 3, 3, (0, 0, 1, 0), (1, 0, 1, 24), (1, 24, 1, 27), 74496568580000000000000000000000000000⟩,
  ⟨89197, 89798, 89497, 301, 3, (0, 0, 0, 0), (0, 0, 1, 24), (1, 24, 1, 27), 6999996477061900000000000000000000000000⟩,
  ⟨89798, 89915, 89856, 59, 3, (0, 0, 0, 0), (0, 0, 1, 23), (1, 23, 1, 27), 1259011246935400000000000000000000000000⟩
]
def cap35419RBlks : List Cap35419RBlk := cap35419RBlks_0

def cap35419BlkL1 (blk : Cap35419RBlk) (s₁ s₂ : Fin 11) : ℤ :=
  let mAbs := (cap35419MaskBox blk.mid).absHi
  let r012 := k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  (evalKernelL1BlockBox blk.a blk.b mAbs r012.2.2 s₁ s₂).hi

private def cap35419BlkL1Mat (blk : Cap35419RBlk) : List (List ℤ) :=
  let mAbs := (cap35419MaskBox blk.mid).absHi
  let r012 := k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      cdivNat (evalKernelL1BlockBox blk.a blk.b mAbs r012.2.2 s₁ s₂).hi 1000000000000

private def cap35419MatAdd (A B : List (List ℤ)) : List (List ℤ) :=
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      ((A.getD s₁.1 []).getD s₂.1 0) + ((B.getD s₁.1 []).getD s₂.1 0)
def cap35419MatGet (A : List (List ℤ)) (s₁ s₂ : Fin 11) : ℤ := (A.getD s₁.1 []).getD s₂.1 0
def cap35419L1Fold (xs : List Cap35419RBlk) : List (List ℤ) :=
  xs.foldl (fun acc b => cap35419MatAdd acc (cap35419BlkL1Mat b)) []

private lemma cap35419MatGet_add (A B : List (List ℤ)) (s₁ s₂ : Fin 11) :
    cap35419MatGet (cap35419MatAdd A B) s₁ s₂ = cap35419MatGet A s₁ s₂ + cap35419MatGet B s₁ s₂ := by
  unfold cap35419MatGet cap35419MatAdd
  simp [List.getD_eq_getElem]

private lemma cap35419MatGet_blkL1Mat (blk : Cap35419RBlk) (s₁ s₂ : Fin 11) :
    cap35419MatGet (cap35419BlkL1Mat blk) s₁ s₂ = cdivNat (cap35419BlkL1 blk s₁ s₂) 1000000000000 := by
  unfold cap35419MatGet cap35419BlkL1Mat cap35419BlkL1
  dsimp only
  simp [List.getD_eq_getElem]

lemma cap35419MatGet_foldl (xs : List Cap35419RBlk) (init : List (List ℤ)) (s₁ s₂ : Fin 11) :
    cap35419MatGet (xs.foldl (fun acc b => cap35419MatAdd acc (cap35419BlkL1Mat b)) init) s₁ s₂ =
      cap35419MatGet init s₁ s₂ + (xs.map (fun b => cdivNat (cap35419BlkL1 b s₁ s₂) 1000000000000)).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, cap35419MatGet_add, cap35419MatGet_blkL1Mat]
    ring

def cap35419BlkCheck (blk : Cap35419RBlk) : Bool :=
  let r012 := k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  let ev := evalBlockMChunk10Fast blk.a blk.b blk.rc blk.W 10 16 35 (cap35419MaskBox blk.mid) r012.1 r012.2.1 cap35419PeMain
  decide (blk.lo ≤ ev.lo)

def cap35419BlkMetaOk (blk : Cap35419RBlk) : Bool :=
  decide (blk.a ≤ blk.b) && (decide (0 < blk.W) && (decide (blk.b ≤ 98264) && (decide (blk.W ≤ 1400) && (decide (blk.rc ≤ blk.a + blk.W) && (decide (blk.b ≤ blk.rc + blk.W + 1) && ((decide (blk.mid = 3) && (decide (87250 ≤ blk.a) && (decide (blk.b ≤ 89915)))) && (checkMpRadialEval 0 blk.sh0.1 blk.sh0.2.1 0 blk.a blk.b && (checkMpRadialEval 0 blk.sh0.2.2.1 blk.sh0.2.2.2 89197 blk.a blk.b && (checkMpRadialEval 1 blk.sh1.1 blk.sh1.2.1 89197 blk.a blk.b && (checkMpRadialEval 1 blk.sh1.2.2.1 blk.sh1.2.2.2 95599 blk.a blk.b && (checkMpRadialEval 2 blk.sh2.1 blk.sh2.2.1 95599 blk.a blk.b && (checkMpRadialEval 2 blk.sh2.2.2.1 blk.sh2.2.2.2 98264 blk.a blk.b))))))))))))

lemma cap35419RBlks_meta :
    0 < cap35419RBlks.length ∧
    (cap35419RBlks.getD 0 cap35419RBlkDef).a = 87250 ∧
    (cap35419RBlks.getD (cap35419RBlks.length - 1) cap35419RBlkDef).b = 89915 ∧
    (List.range (cap35419RBlks.length - 1)).all (fun i =>
      decide ((cap35419RBlks.getD i cap35419RBlkDef).b = (cap35419RBlks.getD (i + 1) cap35419RBlkDef).a)) = true ∧
    cap35419RBlks.all cap35419BlkMetaOk = true ∧
    (cap35419RBlks.map (fun b => b.lo)).sum = 37545931202335400000000000000000000000000 := by
  decide +kernel

private def cap35419PeC (j : ℕ) : List (ℕ × List CBox) := (cap35419PeMain.drop (j * 14)).take 14

private lemma cap35419PeMain_split8 :
    cap35419PeMain = cap35419PeC 0 ++ cap35419PeC 1 ++ cap35419PeC 2 ++ cap35419PeC 3 ++
      cap35419PeC 4 ++ cap35419PeC 5 ++ cap35419PeC 6 ++ cap35419PeC 7 := by
  have hlen : cap35419PeMain.length ≤ 8 * 14 := by decide +kernel
  have hdrop : ∀ k, (cap35419PeMain.drop (k * 14)).take 14 ++ cap35419PeMain.drop ((k + 1) * 14) = cap35419PeMain.drop (k * 14) := by
    intro k
    have h1 : (k + 1) * 14 = 14 + k * 14 := by ring
    rw [h1, ← List.drop_drop, List.take_append_drop]
  have h8 : cap35419PeMain.drop (8 * 14) = [] := List.drop_eq_nil_of_le hlen
  have h7 := hdrop 7; rw [h8, List.append_nil] at h7
  have h6 := hdrop 6; rw [← h7] at h6
  have h5 := hdrop 5; rw [← h6] at h5
  have h4 := hdrop 4; rw [← h5] at h4
  have h3 := hdrop 3; rw [← h4] at h3
  have h2 := hdrop 2; rw [← h3] at h2
  have h1 := hdrop 1; rw [← h2] at h1
  have h0 := hdrop 0; rw [← h1] at h0
  unfold cap35419PeC
  simpa [List.append_assoc] using h0.symm

private def cap35419ChunkOk (blk : Cap35419RBlk) (j : ℕ) (q : ℤ) : Bool :=
  let r012 := k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  decide (q * 100000000000000000000000000 ≤ (evalBlockMChunk10Fast blk.a blk.b blk.rc blk.W 10 16 35 (cap35419MaskBox blk.mid) r012.1 r012.2.1 (cap35419PeC j)).lo)

private lemma cap35419BlkCheck_of_8 (blk : Cap35419RBlk) (q0 q1 q2 q3 q4 q5 q6 q7 : ℤ)
    (h0 : cap35419ChunkOk blk 0 q0 = true)
    (h1 : cap35419ChunkOk blk 1 q1 = true)
    (h2 : cap35419ChunkOk blk 2 q2 = true)
    (h3 : cap35419ChunkOk blk 3 q3 = true)
    (h4 : cap35419ChunkOk blk 4 q4 = true)
    (h5 : cap35419ChunkOk blk 5 q5 = true)
    (h6 : cap35419ChunkOk blk 6 q6 = true)
    (h7 : cap35419ChunkOk blk 7 q7 = true)
    (hsum : decide (blk.lo ≤ q0 * 100000000000000000000000000 + q1 * 100000000000000000000000000 + q2 * 100000000000000000000000000 + q3 * 100000000000000000000000000 + q4 * 100000000000000000000000000 + q5 * 100000000000000000000000000 + q6 * 100000000000000000000000000 + q7 * 100000000000000000000000000) = true) :
    cap35419BlkCheck blk = true := by
  unfold cap35419BlkCheck
  dsimp only
  exact evalBlockMChunk10Fast_lo_ge_8 _ _ _ _ _ _ _ _ _ _ cap35419PeMain
    (cap35419PeC 0) (cap35419PeC 1) (cap35419PeC 2) (cap35419PeC 3)
    (cap35419PeC 4) (cap35419PeC 5) (cap35419PeC 6) (cap35419PeC 7)
    cap35419PeMain_split8 _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 hsum

private abbrev C35419 (k j : ℕ) (q : ℤ) : Bool := cap35419ChunkOk (cap35419RBlks.getD k cap35419RBlkDef) j q

private lemma h0_0 : C35419 0 0 57370012888219 = true := by decide +kernel
private lemma h0_1 : C35419 0 1 (-18021706891441) = true := by decide +kernel
private lemma h0_2 : C35419 0 2 71620985748 = true := by decide +kernel
private lemma h0_3 : C35419 0 3 (-82699390) = true := by decide +kernel
private lemma h0_4 : C35419 0 4 23782634 = true := by decide +kernel
private lemma h0_5 : C35419 0 5 864191 = true := by decide +kernel
private lemma h0_6 : C35419 0 6 (-34409) = true := by decide +kernel
private lemma h0_7 : C35419 0 7 61 = true := by decide +kernel
private lemma cap35419RBlk_chk_0 : cap35419BlkCheck (cap35419RBlks.getD 0 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h0_0 h0_1 h0_2 h0_3 h0_4 h0_5 h0_6 h0_7 (by decide +kernel)
private lemma h1_0 : C35419 1 0 3026898192425 = true := by decide +kernel
private lemma h1_1 : C35419 1 1 (-979255092480) = true := by decide +kernel
private lemma h1_2 : C35419 1 2 4756821744 = true := by decide +kernel
private lemma h1_3 : C35419 1 3 6592649 = true := by decide +kernel
private lemma h1_4 : C35419 1 4 1644042 = true := by decide +kernel
private lemma h1_5 : C35419 1 5 44550 = true := by decide +kernel
private lemma h1_6 : C35419 1 6 (-2372) = true := by decide +kernel
private lemma h1_7 : C35419 1 7 39 = true := by decide +kernel
private lemma cap35419RBlk_chk_1 : cap35419BlkCheck (cap35419RBlks.getD 1 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h1_0 h1_1 h1_2 h1_3 h1_4 h1_5 h1_6 h1_7 (by decide +kernel)
private lemma h2_0 : C35419 2 0 55256024207739 = true := by decide +kernel
private lemma h2_1 : C35419 2 1 (-18461292091861) = true := by decide +kernel
private lemma h2_2 : C35419 2 2 107941420994 = true := by decide +kernel
private lemma h2_3 : C35419 2 3 382749611 = true := by decide +kernel
private lemma h2_4 : C35419 2 4 37592558 = true := by decide +kernel
private lemma h2_5 : C35419 2 5 716700 = true := by decide +kernel
private lemma h2_6 : C35419 2 6 (-52053) = true := by decide +kernel
private lemma h2_7 : C35419 2 7 1515 = true := by decide +kernel
private lemma cap35419RBlk_chk_2 : cap35419BlkCheck (cap35419RBlks.getD 2 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h2_0 h2_1 h2_2 h2_3 h2_4 h2_5 h2_6 h2_7 (by decide +kernel)
private lemma h3_0 : C35419 3 0 49804909137144 = true := by decide +kernel
private lemma h3_1 : C35419 3 1 (-17741333571342) = true := by decide +kernel
private lemma h3_2 : C35419 3 2 137643396130 = true := by decide +kernel
private lemma h3_3 : C35419 3 3 881542407 = true := by decide +kernel
private lemma h3_4 : C35419 3 4 46467199 = true := by decide +kernel
private lemma h3_5 : C35419 3 5 347426 = true := by decide +kernel
private lemma h3_6 : C35419 3 6 (-56570) = true := by decide +kernel
private lemma h3_7 : C35419 3 7 2692 = true := by decide +kernel
private lemma cap35419RBlk_chk_3 : cap35419BlkCheck (cap35419RBlks.getD 3 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h3_0 h3_1 h3_2 h3_3 h3_4 h3_5 h3_6 h3_7 (by decide +kernel)
private lemma h4_0 : C35419 4 0 44945644802544 = true := by decide +kernel
private lemma h4_1 : C35419 4 1 (-17094436374576) = true := by decide +kernel
private lemma h4_2 : C35419 4 2 163554680924 = true := by decide +kernel
private lemma h4_3 : C35419 4 3 1350157219 = true := by decide +kernel
private lemma h4_4 : C35419 4 4 51285667 = true := by decide +kernel
private lemma h4_5 : C35419 4 5 (-94443) = true := by decide +kernel
private lemma h4_6 : C35419 4 6 (-50594) = true := by decide +kernel
private lemma h4_7 : C35419 4 7 3281 = true := by decide +kernel
private lemma cap35419RBlk_chk_4 : cap35419BlkCheck (cap35419RBlks.getD 4 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h4_0 h4_1 h4_2 h4_3 h4_4 h4_5 h4_6 h4_7 (by decide +kernel)
private lemma h5_0 : C35419 5 0 12621763343130 = true := by decide +kernel
private lemma h5_1 : C35419 5 1 (-5009604177163) = true := by decide +kernel
private lemma h5_2 : C35419 5 2 53326428306 = true := by decide +kernel
private lemma h5_3 : C35419 5 3 485896569 = true := by decide +kernel
private lemma h5_4 : C35419 5 4 15713236 = true := by decide +kernel
private lemma h5_5 : C35419 5 5 (-114265) = true := by decide +kernel
private lemma h5_6 : C35419 5 6 (-12787) = true := by decide +kernel
private lemma h5_7 : C35419 5 7 1000 = true := by decide +kernel
private lemma cap35419RBlk_chk_5 : cap35419BlkCheck (cap35419RBlks.getD 5 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h5_0 h5_1 h5_2 h5_3 h5_4 h5_5 h5_6 h5_7 (by decide +kernel)
private lemma h6_0 : C35419 6 0 28185738154322 = true := by decide +kernel
private lemma h6_1 : C35419 6 1 (-11548057936748) = true := by decide +kernel
private lemma h6_2 : C35419 6 2 131458184616 = true := by decide +kernel
private lemma h6_3 : C35419 6 3 1265094663 = true := by decide +kernel
private lemma h6_4 : C35419 6 4 36613446 = true := by decide +kernel
private lemma h6_5 : C35419 6 5 (-411298) = true := by decide +kernel
private lemma h6_6 : C35419 6 6 (-24439) = true := by decide +kernel
private lemma h6_7 : C35419 6 7 2239 = true := by decide +kernel
private lemma cap35419RBlk_chk_6 : cap35419BlkCheck (cap35419RBlks.getD 6 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h6_0 h6_1 h6_2 h6_3 h6_4 h6_5 h6_6 h6_7 (by decide +kernel)
private lemma h7_0 : C35419 7 0 21783412675677 = true := by decide +kernel
private lemma h7_1 : C35419 7 1 (-9286286927955) = true := by decide +kernel
private lemma h7_2 : C35419 7 2 113624656643 = true := by decide +kernel
private lemma h7_3 : C35419 7 3 1152679893 = true := by decide +kernel
private lemma h7_4 : C35419 7 4 29263476 = true := by decide +kernel
private lemma h7_5 : C35419 7 5 (-472899) = true := by decide +kernel
private lemma h7_6 : C35419 7 6 (-13735) = true := by decide +kernel
private lemma h7_7 : C35419 7 7 1640 = true := by decide +kernel
private lemma cap35419RBlk_chk_7 : cap35419BlkCheck (cap35419RBlks.getD 7 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h7_0 h7_1 h7_2 h7_3 h7_4 h7_5 h7_6 h7_7 (by decide +kernel)
private lemma h8_0 : C35419 8 0 15507451953983 = true := by decide +kernel
private lemma h8_1 : C35419 8 1 (-6812954212607) = true := by decide +kernel
private lemma h8_2 : C35419 8 2 87386709665 = true := by decide +kernel
private lemma h8_3 : C35419 8 3 914646476 = true := by decide +kernel
private lemma h8_4 : C35419 8 4 21049997 = true := by decide +kernel
private lemma h8_5 : C35419 8 5 (-420809) = true := by decide +kernel
private lemma h8_6 : C35419 8 6 (-6393) = true := by decide +kernel
private lemma h8_7 : C35419 8 7 1065 = true := by decide +kernel
private lemma cap35419RBlk_chk_8 : cap35419BlkCheck (cap35419RBlks.getD 8 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h8_0 h8_1 h8_2 h8_3 h8_4 h8_5 h8_6 h8_7 (by decide +kernel)
private lemma h9_0 : C35419 9 0 34324652551198 = true := by decide +kernel
private lemma h9_1 : C35419 9 1 (-15706391805250) = true := by decide +kernel
private lemma h9_2 : C35419 9 2 212697928843 = true := by decide +kernel
private lemma h9_3 : C35419 9 3 2300072385 = true := by decide +kernel
private lemma h9_4 : C35419 9 4 46183189 = true := by decide +kernel
private lemma h9_5 : C35419 9 5 (-1176068) = true := by decide +kernel
private lemma h9_6 : C35419 9 6 (-2408) = true := by decide +kernel
private lemma h9_7 : C35419 9 7 1881 = true := by decide +kernel
private lemma cap35419RBlk_chk_9 : cap35419BlkCheck (cap35419RBlks.getD 9 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h9_0 h9_1 h9_2 h9_3 h9_4 h9_5 h9_6 h9_7 (by decide +kernel)
private lemma h10_0 : C35419 10 0 31595627427724 = true := by decide +kernel
private lemma h10_1 : C35419 10 1 (-15252357573863) = true := by decide +kernel
private lemma h10_2 : C35419 10 2 218890171613 = true := by decide +kernel
private lemma h10_3 : C35419 10 3 2439994229 = true := by decide +kernel
private lemma h10_4 : C35419 10 4 40489218 = true := by decide +kernel
private lemma h10_5 : C35419 10 5 (-1359867) = true := by decide +kernel
private lemma h10_6 : C35419 10 6 13746 = true := by decide +kernel
private lemma h10_7 : C35419 10 7 942 = true := by decide +kernel
private lemma cap35419RBlk_chk_10 : cap35419BlkCheck (cap35419RBlks.getD 10 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h10_0 h10_1 h10_2 h10_3 h10_4 h10_5 h10_6 h10_7 (by decide +kernel)
private lemma h11_0 : C35419 11 0 29060474254614 = true := by decide +kernel
private lemma h11_1 : C35419 11 1 (-14723510424208) = true := by decide +kernel
private lemma h11_2 : C35419 11 2 220068823622 = true := by decide +kernel
private lemma h11_3 : C35419 11 3 2495732443 = true := by decide +kernel
private lemma h11_4 : C35419 11 4 34036609 = true := by decide +kernel
private lemma h11_5 : C35419 11 5 (-1450742) = true := by decide +kernel
private lemma h11_6 : C35419 11 6 26882 = true := by decide +kernel
private lemma h11_7 : C35419 11 7 43 = true := by decide +kernel
private lemma cap35419RBlk_chk_11 : cap35419BlkCheck (cap35419RBlks.getD 11 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h11_0 h11_1 h11_2 h11_3 h11_4 h11_5 h11_6 h11_7 (by decide +kernel)
private lemma h12_0 : C35419 12 0 26977692292240 = true := by decide +kernel
private lemma h12_1 : C35419 12 1 (-14273434820783) = true := by decide +kernel
private lemma h12_2 : C35419 12 2 219373996564 = true := by decide +kernel
private lemma h12_3 : C35419 12 3 2508515232 = true := by decide +kernel
private lemma h12_4 : C35419 12 4 27748875 = true := by decide +kernel
private lemma h12_5 : C35419 12 5 (-1480361) = true := by decide +kernel
private lemma h12_6 : C35419 12 6 36898 = true := by decide +kernel
private lemma h12_7 : C35419 12 7 (-731) = true := by decide +kernel
private lemma cap35419RBlk_chk_12 : cap35419BlkCheck (cap35419RBlks.getD 12 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h12_0 h12_1 h12_2 h12_3 h12_4 h12_5 h12_6 h12_7 (by decide +kernel)
private lemma h13_0 : C35419 13 0 24781534765727 = true := by decide +kernel
private lemma h13_1 : C35419 13 1 (-13625878840343) = true := by decide +kernel
private lemma h13_2 : C35419 13 2 213316553161 = true := by decide +kernel
private lemma h13_3 : C35419 13 3 2444188608 = true := by decide +kernel
private lemma h13_4 : C35419 13 4 21468425 = true := by decide +kernel
private lemma h13_5 : C35419 13 5 (-1438191) = true := by decide +kernel
private lemma h13_6 : C35419 13 6 43239 = true := by decide +kernel
private lemma h13_7 : C35419 13 7 (-1331) = true := by decide +kernel
private lemma cap35419RBlk_chk_13 : cap35419BlkCheck (cap35419RBlks.getD 13 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h13_0 h13_1 h13_2 h13_3 h13_4 h13_5 h13_6 h13_7 (by decide +kernel)
private lemma h14_0 : C35419 14 0 23042882896242 = true := by decide +kernel
private lemma h14_1 : C35419 14 1 (-13108281783073) = true := by decide +kernel
private lemma h14_2 : C35419 14 2 207581825819 = true := by decide +kernel
private lemma h14_3 : C35419 14 3 2372821316 = true := by decide +kernel
private lemma h14_4 : C35419 14 4 16005934 = true := by decide +kernel
private lemma h14_5 : C35419 14 5 (-1374565) = true := by decide +kernel
private lemma h14_6 : C35419 14 6 47240 = true := by decide +kernel
private lemma h14_7 : C35419 14 7 (-1774) = true := by decide +kernel
private lemma cap35419RBlk_chk_14 : cap35419BlkCheck (cap35419RBlks.getD 14 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h14_0 h14_1 h14_2 h14_3 h14_4 h14_5 h14_6 h14_7 (by decide +kernel)
private lemma h15_0 : C35419 15 0 21188332344280 = true := by decide +kernel
private lemma h15_1 : C35419 15 1 (-12420496796643) = true := by decide +kernel
private lemma h15_2 : C35419 15 2 197953856536 = true := by decide +kernel
private lemma h15_3 : C35419 15 3 2250403802 = true := by decide +kernel
private lemma h15_4 : C35419 15 4 11042284 = true := by decide +kernel
private lemma h15_5 : C35419 15 5 (-1271639) = true := by decide +kernel
private lemma h15_6 : C35419 15 6 48436 = true := by decide +kernel
private lemma h15_7 : C35419 15 7 (-2045) = true := by decide +kernel
private lemma cap35419RBlk_chk_15 : cap35419BlkCheck (cap35419RBlks.getD 15 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h15_0 h15_1 h15_2 h15_3 h15_4 h15_5 h15_6 h15_7 (by decide +kernel)
private lemma h16_0 : C35419 16 0 8001875227907 = true := by decide +kernel
private lemma h16_1 : C35419 16 1 (-4780742066022) = true := by decide +kernel
private lemma h16_2 : C35419 16 2 76371081060 = true := by decide +kernel
private lemma h16_3 : C35419 16 3 863777483 = true := by decide +kernel
private lemma h16_4 : C35419 16 4 3208505 = true := by decide +kernel
private lemma h16_5 : C35419 16 5 (-477702) = true := by decide +kernel
private lemma h16_6 : C35419 16 6 19328 = true := by decide +kernel
private lemma h16_7 : C35419 16 7 (-865) = true := by decide +kernel
private lemma cap35419RBlk_chk_16 : cap35419BlkCheck (cap35419RBlks.getD 16 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h16_0 h16_1 h16_2 h16_3 h16_4 h16_5 h16_6 h16_7 (by decide +kernel)
private lemma h17_0 : C35419 17 0 11517376319635 = true := by decide +kernel
private lemma h17_1 : C35419 17 1 (-6966504987173) = true := by decide +kernel
private lemma h17_2 : C35419 17 2 111360364696 = true := by decide +kernel
private lemma h17_3 : C35419 17 3 1254257877 = true := by decide +kernel
private lemma h17_4 : C35419 17 4 3666416 = true := by decide +kernel
private lemma h17_5 : C35419 17 5 (-681890) = true := by decide +kernel
private lemma h17_6 : C35419 17 6 28651 = true := by decide +kernel
private lemma h17_7 : C35419 17 7 (-1324) = true := by decide +kernel
private lemma cap35419RBlk_chk_17 : cap35419BlkCheck (cap35419RBlks.getD 17 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h17_0 h17_1 h17_2 h17_3 h17_4 h17_5 h17_6 h17_7 (by decide +kernel)
private lemma h18_0 : C35419 18 0 16137475264051 = true := by decide +kernel
private lemma h18_1 : C35419 18 1 (-9928114147710) = true := by decide +kernel
private lemma h18_2 : C35419 18 2 158682156247 = true := by decide +kernel
private lemma h18_3 : C35419 18 3 1775111249 = true := by decide +kernel
private lemma h18_4 : C35419 18 4 3214789 = true := by decide +kernel
private lemma h18_5 : C35419 18 5 (-938748) = true := by decide +kernel
private lemma h18_6 : C35419 18 6 41496 = true := by decide +kernel
private lemma h18_7 : C35419 18 7 (-1994) = true := by decide +kernel
private lemma cap35419RBlk_chk_18 : cap35419BlkCheck (cap35419RBlks.getD 18 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h18_0 h18_1 h18_2 h18_3 h18_4 h18_5 h18_6 h18_7 (by decide +kernel)
private lemma h19_0 : C35419 19 0 1919253511070 = true := by decide +kernel
private lemma h19_1 : C35419 19 1 (-1193565332695) = true := by decide +kernel
private lemma h19_2 : C35419 19 2 19065149896 = true := by decide +kernel
private lemma h19_3 : C35419 19 3 212231340 = true := by decide +kernel
private lemma h19_4 : C35419 19 4 231433 = true := by decide +kernel
private lemma h19_5 : C35419 19 5 (-110017) = true := by decide +kernel
private lemma h19_6 : C35419 19 6 5020 = true := by decide +kernel
private lemma h19_7 : C35419 19 7 (-247) = true := by decide +kernel
private lemma cap35419RBlk_chk_19 : cap35419BlkCheck (cap35419RBlks.getD 19 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h19_0 h19_1 h19_2 h19_3 h19_4 h19_5 h19_6 h19_7 (by decide +kernel)
private lemma h20_0 : C35419 20 0 220531776393864 = true := by decide +kernel
private lemma h20_1 : C35419 20 1 (-152885377250983) = true := by decide +kernel
private lemma h20_2 : C35419 20 2 2330279033257 = true := by decide +kernel
private lemma h20_3 : C35419 20 3 23469533866 = true := by decide +kernel
private lemma h20_4 : C35419 20 4 (-175700646) = true := by decide +kernel
private lemma h20_5 : C35419 20 5 (-7714610) = true := by decide +kernel
private lemma h20_6 : C35419 20 6 504102 = true := by decide +kernel
private lemma h20_7 : C35419 20 7 (-28231) = true := by decide +kernel
private lemma cap35419RBlk_chk_20 : cap35419BlkCheck (cap35419RBlks.getD 20 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h20_0 h20_1 h20_2 h20_3 h20_4 h20_5 h20_6 h20_7 (by decide +kernel)
private lemma h21_0 : C35419 21 0 51176284767721 = true := by decide +kernel
private lemma h21_1 : C35419 21 1 (-39136054522140) = true := by decide +kernel
private lemma h21_2 : C35419 21 2 545370612521 = true := by decide +kernel
private lemma h21_3 : C35419 21 3 4598926502 = true := by decide +kernel
private lemma h21_4 : C35419 21 4 (-87367609) = true := by decide +kernel
private lemma h21_5 : C35419 21 5 2170 = true := by decide +kernel
private lemma h21_6 : C35419 21 6 53380 = true := by decide +kernel
private lemma h21_7 : C35419 21 7 (-3191) = true := by decide +kernel
private lemma cap35419RBlk_chk_21 : cap35419BlkCheck (cap35419RBlks.getD 21 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h21_0 h21_1 h21_2 h21_3 h21_4 h21_5 h21_6 h21_7 (by decide +kernel)

lemma cap35419RBlks_all_chk : ∀ blk ∈ cap35419RBlks, cap35419BlkCheck blk = true := by
  intro blk hblk
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hblk
  have hlen : cap35419RBlks.length = 22 := by decide
  have hk' : k < 22 := by omega
  have hget : cap35419RBlks[k]'hk = cap35419RBlks.getD k cap35419RBlkDef := by
    rw [List.getD_eq_getElem _ _ hk]
  rw [hget]
  match k, hk' with
  | 0, _ => exact cap35419RBlk_chk_0
  | 1, _ => exact cap35419RBlk_chk_1
  | 2, _ => exact cap35419RBlk_chk_2
  | 3, _ => exact cap35419RBlk_chk_3
  | 4, _ => exact cap35419RBlk_chk_4
  | 5, _ => exact cap35419RBlk_chk_5
  | 6, _ => exact cap35419RBlk_chk_6
  | 7, _ => exact cap35419RBlk_chk_7
  | 8, _ => exact cap35419RBlk_chk_8
  | 9, _ => exact cap35419RBlk_chk_9
  | 10, _ => exact cap35419RBlk_chk_10
  | 11, _ => exact cap35419RBlk_chk_11
  | 12, _ => exact cap35419RBlk_chk_12
  | 13, _ => exact cap35419RBlk_chk_13
  | 14, _ => exact cap35419RBlk_chk_14
  | 15, _ => exact cap35419RBlk_chk_15
  | 16, _ => exact cap35419RBlk_chk_16
  | 17, _ => exact cap35419RBlk_chk_17
  | 18, _ => exact cap35419RBlk_chk_18
  | 19, _ => exact cap35419RBlk_chk_19
  | 20, _ => exact cap35419RBlk_chk_20
  | 21, _ => exact cap35419RBlk_chk_21
  | _ + 22, h => omega

private def cap35419RBd32List : List (List ℤ) := [
  [15223116863290932154, 1044689190052064512687, 3968756080553160204379, 10469697633572526398904, 6189640676672595434402, 3462014942033890046122, 24489177641460150319402, 68698624738153655407108, 39131465287508471673734, 15766616623177953067269, 18735313922515175805648],
  [1044689190052064477149, 73152574505359773901315, 288064329205150510270823, 760274286544569437411663, 419577117987795577420492, 268378949669641523294328, 1741863209011033553717386, 4849920928686376378777917, 2827846501235989531361217, 1142504868419059338646144, 1284955439580941087948226],
  [3968756080553160064058, 288064329205150510213345, 1207010687224715623524834, 3187966903302822102666153, 1586512459536161312249054, 1242095846316885570718342, 7052564275129724106916309, 19379826495383812922131719, 11762770039700736267637126, 4774407523626487391979722, 4877507620705579798541234],
  [10469697633572526034233, 760274286544569437114674, 3187966903302822102332760, 8420202204370887522533225, 4180753815901325636824407, 3283904159011127618866427, 18619730301641820742806887, 51157247574661013888814439, 31065479752319481570889689, 12609640755369621312158107, 12866656248116562528828126],
  [6189640676672595242215, 419577117987795577281453, 1586512459536161312111035, 4180753815901325637065766, 3117582715034007043716942, 1394758783424784658374344, 9819066580165344728637593, 27572215200179856054350969, 15634234032592762840685187, 6320462309154367593712768, 7647321225000869981397503],
  [3462014942033889881576, 268378949669641523214528, 1242095846316885570703369, 3283904159011127619101331, 1394758783424784658418694, 1459762825105573142442701, 6883890678698327761215846, 18512238252629389424140185, 11972426137018441824906416, 4895048325820213632018562, 4249301742667603292945390],
  [24489177641460149518288, 1741863209011033552983667, 7052564275129724105958338, 18619730301641820742360465, 9819066580165344727801655, 6883890678698327760581617, 41990799402222557527664518, 116232715996251549246403229, 69003670297952346235349909, 27937691151428636210036101, 30110894296864722402356442],
  [68698624738153653230612, 4849920928686376376651923, 19379826495383812919145400, 51157247574661013886791666, 27572215200179856051621465, 18512238252629389422072552, 116232715996251549244761125, 322635000514637570816097162, 189912033877860576827489163, 76814284124996836839697051, 84483472231250636499265445],
  [39131465287508470334941, 2827846501235989530138217, 11762770039700736266029642, 31065479752319481569873326, 15634234032592762839239391, 11972426137018441823751374, 69003670297952346234752453, 189912033877860576828622861, 114729255634921633655897351, 46541899098600900635742193, 48095667116356579928802846],
  [15766616623177952536280, 1142504868419059338173945, 4774407523626487391424384, 12609640755369621311898919, 6320462309154367593131728, 4895048325820213631605163, 27937691151428636210064618, 76814284124996836840931459, 46541899098600900636296641, 18888267754459639988446784, 19378381709786133287908544],
  [18735313922515175285891, 1284955439580941087409976, 4877507620705579797803495, 12866656248116562528579597, 7647321225000869980736288, 4249301742667603292513660, 30110894296864722402524672, 84483472231250636500832688, 48095667116356579929512242, 19378381709786133288028323, 23059559179482839332624356]
]
def cap35419RBd32 (s₁ s₂ : Fin 11) : ℤ := (cap35419RBd32List.getD s₁.1 []).getD s₂.1 0

lemma cap35419RBd32_nn : ∀ s₁ s₂ : Fin 11, 0 ≤ cap35419RBd32 s₁ s₂ := by decide +kernel

private def cap35419RowLe : List ℤ → List ℤ → Bool
  | [], _ => true
  | a :: as, b :: bs => decide (a ≤ b) && cap35419RowLe as bs
  | _ :: _, [] => false

private def cap35419MatLe : List (List ℤ) → List (List ℤ) → Bool
  | [], _ => true
  | r :: rs, s :: ss => cap35419RowLe r s && cap35419MatLe rs ss
  | _ :: _, [] => false

private lemma cap35419RowLe_getD : ∀ (r s : List ℤ) (j : ℕ),
    cap35419RowLe r s = true → 0 ≤ s.getD j 0 → r.getD j 0 ≤ s.getD j 0
  | [], _, _, _, h0 => by simpa using h0
  | a :: as, b :: bs, 0, h, _ => by
      simp only [cap35419RowLe, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa using h.1
  | a :: as, b :: bs, j + 1, h, h0 => by
      simp only [cap35419RowLe, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa using cap35419RowLe_getD as bs j h.2 (by simpa using h0)
  | _ :: _, [], _, h, _ => by simp [cap35419RowLe] at h

private lemma cap35419MatLe_get : ∀ (A B : List (List ℤ)) (i j : ℕ),
    cap35419MatLe A B = true → 0 ≤ (B.getD i []).getD j 0 →
    (A.getD i []).getD j 0 ≤ (B.getD i []).getD j 0
  | [], _, _, _, _, h0 => by simpa using h0
  | r :: rs, s :: ss, 0, j, h, h0 => by
      simp only [cap35419MatLe, Bool.and_eq_true] at h
      simpa using cap35419RowLe_getD r s j h.1 (by simpa using h0)
  | r :: rs, s :: ss, i + 1, j, h, h0 => by
      simp only [cap35419MatLe, Bool.and_eq_true] at h
      simpa using cap35419MatLe_get rs ss i j h.2 (by simpa using h0)
  | _ :: _, [], _, _, h, _ => by simp [cap35419MatLe] at h

private lemma cap35419L1Fold_ok : cap35419MatLe (cap35419L1Fold cap35419RBlks_0) cap35419RBd32List = true := by decide +kernel

lemma cap35419RBd32_sum_ok : ∀ s₁ s₂ : Fin 11, (cap35419RBlks.map (fun b => cdivNat (cap35419BlkL1 b s₁ s₂) 1000000000000)).sum ≤ cap35419RBd32 s₁ s₂ := by
  intro s₁ s₂
  have hle : cap35419MatGet (cap35419L1Fold cap35419RBlks_0) s₁ s₂ ≤ cap35419RBd32 s₁ s₂ :=
    cap35419MatLe_get (cap35419L1Fold cap35419RBlks_0) cap35419RBd32List s₁.1 s₂.1 cap35419L1Fold_ok (cap35419RBd32_nn s₁ s₂)
  have hfold := cap35419MatGet_foldl cap35419RBlks_0 [] s₁ s₂
  have h0 : cap35419MatGet [] s₁ s₂ = 0 := by simp [cap35419MatGet]
  change (cap35419RBlks_0.map (fun b => cdivNat (cap35419BlkL1 b s₁ s₂) 1000000000000)).sum ≤ cap35419RBd32 s₁ s₂
  unfold cap35419L1Fold at hle
  linarith

end PrimeGap186PhysicalIntegralBounds
