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

private lemma cap35419RBlk_chk_0 : cap35419BlkCheck (cap35419RBlks.getD 0 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ 57370012888219 (-18021706891441) 71620985748 (-82699390) 23782634 864191 (-34409) 61
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap35419RBlk_chk_1 : cap35419BlkCheck (cap35419RBlks.getD 1 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ 3026898192425 (-979255092480) 4756821744 6592649 1644042 44550 (-2372) 39
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap35419RBlk_chk_2 : cap35419BlkCheck (cap35419RBlks.getD 2 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ 55256024207739 (-18461292091861) 107941420994 382749611 37592558 716700 (-52053) 1515
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap35419RBlk_chk_3 : cap35419BlkCheck (cap35419RBlks.getD 3 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ 49804909137144 (-17741333571342) 137643396130 881542407 46467199 347426 (-56570) 2692
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap35419RBlk_chk_4 : cap35419BlkCheck (cap35419RBlks.getD 4 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ 44945644802544 (-17094436374576) 163554680924 1350157219 51285667 (-94443) (-50594) 3281
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap35419RBlk_chk_5 : cap35419BlkCheck (cap35419RBlks.getD 5 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ 12621763343130 (-5009604177163) 53326428306 485896569 15713236 (-114265) (-12787) 1000
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap35419RBlk_chk_6 : cap35419BlkCheck (cap35419RBlks.getD 6 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ 28185738154322 (-11548057936748) 131458184616 1265094663 36613446 (-411298) (-24439) 2239
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap35419RBlk_chk_7 : cap35419BlkCheck (cap35419RBlks.getD 7 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ 21783412675677 (-9286286927955) 113624656643 1152679893 29263476 (-472899) (-13735) 1640
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap35419RBlk_chk_8 : cap35419BlkCheck (cap35419RBlks.getD 8 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ 15507451953983 (-6812954212607) 87386709665 914646476 21049997 (-420809) (-6393) 1065
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap35419RBlk_chk_9 : cap35419BlkCheck (cap35419RBlks.getD 9 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ 34324652551198 (-15706391805250) 212697928843 2300072385 46183189 (-1176068) (-2408) 1881
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap35419RBlk_chk_10 : cap35419BlkCheck (cap35419RBlks.getD 10 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ 31595627427724 (-15252357573863) 218890171613 2439994229 40489218 (-1359867) 13746 942
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap35419RBlk_chk_11 : cap35419BlkCheck (cap35419RBlks.getD 11 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ 29060474254614 (-14723510424208) 220068823622 2495732443 34036609 (-1450742) 26882 43
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap35419RBlk_chk_12 : cap35419BlkCheck (cap35419RBlks.getD 12 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ 26977692292240 (-14273434820783) 219373996564 2508515232 27748875 (-1480361) 36898 (-731)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap35419RBlk_chk_13 : cap35419BlkCheck (cap35419RBlks.getD 13 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ 24781534765727 (-13625878840343) 213316553161 2444188608 21468425 (-1438191) 43239 (-1331)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap35419RBlk_chk_14 : cap35419BlkCheck (cap35419RBlks.getD 14 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ 23042882896242 (-13108281783073) 207581825819 2372821316 16005934 (-1374565) 47240 (-1774)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap35419RBlk_chk_15 : cap35419BlkCheck (cap35419RBlks.getD 15 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ 21188332344280 (-12420496796643) 197953856536 2250403802 11042284 (-1271639) 48436 (-2045)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap35419RBlk_chk_16 : cap35419BlkCheck (cap35419RBlks.getD 16 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ 8001875227907 (-4780742066022) 76371081060 863777483 3208505 (-477702) 19328 (-865)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap35419RBlk_chk_17 : cap35419BlkCheck (cap35419RBlks.getD 17 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ 11517376319635 (-6966504987173) 111360364696 1254257877 3666416 (-681890) 28651 (-1324)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap35419RBlk_chk_18 : cap35419BlkCheck (cap35419RBlks.getD 18 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ 16137475264051 (-9928114147710) 158682156247 1775111249 3214789 (-938748) 41496 (-1994)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap35419RBlk_chk_19 : cap35419BlkCheck (cap35419RBlks.getD 19 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ 1919253511070 (-1193565332695) 19065149896 212231340 231433 (-110017) 5020 (-247)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap35419RBlk_chk_20 : cap35419BlkCheck (cap35419RBlks.getD 20 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ 220531776393864 (-152885377250983) 2330279033257 23469533866 (-175700646) (-7714610) 504102 (-28231)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap35419RBlk_chk_21 : cap35419BlkCheck (cap35419RBlks.getD 21 cap35419RBlkDef) = true :=
  cap35419BlkCheck_of_8 _ 51176284767721 (-39136054522140) 545370612521 4598926502 (-87367609) 2170 53380 (-3191)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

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
