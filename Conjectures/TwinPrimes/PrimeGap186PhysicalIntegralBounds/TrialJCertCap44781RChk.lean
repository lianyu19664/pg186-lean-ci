import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCapFast
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap44781PeA
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap44781PeB

set_option Elab.async false

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186 Complex

def cap44781PeMain : List (ℕ × List CBox) := cap44781PeMainA ++ cap44781PeMainB

def cap44781MaskBox : ℕ → IBox
  | 0 => maskOneBox | 1 => maskAlphaPlusBox | 2 => maskNegC2Box | 3 => maskC1Box | _ => maskC0Box

structure Cap44781RBlk where
  a : ℕ
  b : ℕ
  rc : ℕ
  W : ℕ
  mid : ℕ
  sh0 : ℕ × ℕ × ℕ × ℕ
  sh1 : ℕ × ℕ × ℕ × ℕ
  sh2 : ℕ × ℕ × ℕ × ℕ
  lo : ℤ

def cap44781RBlkDef : Cap44781RBlk := ⟨0, 0, 0, 1, 0, (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), 0⟩

private def cap44781RBlks_0 : List Cap44781RBlk := [
  ⟨84931, 85094, 85012, 82, 4, (0, 0, 1, 21), (1, 21, 1, 29), (1, 29, 1, 31), 35746303724800000000000000000000000000⟩,
  ⟨85094, 85162, 85128, 34, 4, (0, 0, 1, 20), (1, 20, 1, 29), (1, 29, 1, 31), 14717308966500000000000000000000000000⟩,
  ⟨85162, 85471, 85316, 155, 4, (0, 0, 1, 20), (1, 20, 1, 29), (1, 29, 1, 31), 65419219773800000000000000000000000000⟩,
  ⟨85471, 85552, 85511, 41, 4, (0, 0, 1, 20), (1, 20, 1, 28), (1, 28, 1, 31), 16751238114900000000000000000000000000⟩,
  ⟨85552, 85666, 85609, 57, 4, (0, 0, 1, 19), (1, 19, 1, 28), (1, 28, 1, 31), 23294570811200000000000000000000000000⟩,
  ⟨85666, 85964, 85815, 149, 4, (0, 0, 1, 19), (1, 19, 1, 28), (1, 28, 1, 30), 59332195437500000000000000000000000000⟩,
  ⟨85964, 86335, 86149, 186, 4, (0, 0, 1, 18), (1, 18, 1, 28), (1, 28, 1, 30), 70691913497200000000000000000000000000⟩,
  ⟨86335, 86526, 86430, 96, 4, (0, 0, 1, 17), (1, 17, 1, 28), (1, 28, 1, 30), 35013733856300000000000000000000000000⟩,
  ⟨86526, 86670, 86598, 72, 4, (0, 0, 1, 17), (1, 17, 1, 27), (1, 27, 1, 30), 25775749185100000000000000000000000000⟩,
  ⟨86670, 86965, 86817, 148, 4, (0, 0, 1, 16), (1, 16, 1, 27), (1, 27, 1, 30), 51132677088800000000000000000000000000⟩,
  ⟨86965, 86971, 86968, 3, 4, (0, 0, 1, 16), (1, 16, 1, 27), (1, 27, 1, 29), 1016669607100000000000000000000000000⟩,
  ⟨86971, 87195, 87083, 112, 4, (0, 0, 1, 15), (1, 15, 1, 27), (1, 27, 1, 29), 37290972403100000000000000000000000000⟩
]
def cap44781RBlks : List Cap44781RBlk := cap44781RBlks_0

def cap44781BlkL1 (blk : Cap44781RBlk) (s₁ s₂ : Fin 11) : ℤ :=
  let mAbs := (cap44781MaskBox blk.mid).absHi
  let r012 := k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  (evalKernelL1BlockBox blk.a blk.b mAbs r012.2.2 s₁ s₂).hi

private def cap44781BlkL1Mat (blk : Cap44781RBlk) : List (List ℤ) :=
  let mAbs := (cap44781MaskBox blk.mid).absHi
  let r012 := k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      cdivNat (evalKernelL1BlockBox blk.a blk.b mAbs r012.2.2 s₁ s₂).hi 1000000000000

private def cap44781MatAdd (A B : List (List ℤ)) : List (List ℤ) :=
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      ((A.getD s₁.1 []).getD s₂.1 0) + ((B.getD s₁.1 []).getD s₂.1 0)
private def cap44781MatGet (A : List (List ℤ)) (s₁ s₂ : Fin 11) : ℤ := (A.getD s₁.1 []).getD s₂.1 0
private def cap44781L1Fold (xs : List Cap44781RBlk) : List (List ℤ) :=
  xs.foldl (fun acc b => cap44781MatAdd acc (cap44781BlkL1Mat b)) []

private lemma cap44781MatGet_add (A B : List (List ℤ)) (s₁ s₂ : Fin 11) :
    cap44781MatGet (cap44781MatAdd A B) s₁ s₂ = cap44781MatGet A s₁ s₂ + cap44781MatGet B s₁ s₂ := by
  unfold cap44781MatGet cap44781MatAdd
  simp [List.getD_eq_getElem]

private lemma cap44781MatGet_blkL1Mat (blk : Cap44781RBlk) (s₁ s₂ : Fin 11) :
    cap44781MatGet (cap44781BlkL1Mat blk) s₁ s₂ = cdivNat (cap44781BlkL1 blk s₁ s₂) 1000000000000 := by
  unfold cap44781MatGet cap44781BlkL1Mat cap44781BlkL1
  dsimp only
  simp [List.getD_eq_getElem]

private lemma cap44781MatGet_foldl (xs : List Cap44781RBlk) (init : List (List ℤ)) (s₁ s₂ : Fin 11) :
    cap44781MatGet (xs.foldl (fun acc b => cap44781MatAdd acc (cap44781BlkL1Mat b)) init) s₁ s₂ =
      cap44781MatGet init s₁ s₂ + (xs.map (fun b => cdivNat (cap44781BlkL1 b s₁ s₂) 1000000000000)).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, cap44781MatGet_add, cap44781MatGet_blkL1Mat]
    ring

def cap44781BlkCheck (blk : Cap44781RBlk) : Bool :=
  let r012 := k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  let ev := evalBlockMChunk10Fast blk.a blk.b blk.rc blk.W 10 16 35 (cap44781MaskBox blk.mid) r012.1 r012.2.1 cap44781PeMain
  decide (blk.lo ≤ ev.lo)

def cap44781BlkMetaOk (blk : Cap44781RBlk) : Bool :=
  decide (blk.a ≤ blk.b) && (decide (0 < blk.W) && (decide (blk.b ≤ 98264) && (decide (blk.W ≤ 1400) && (decide (blk.rc ≤ blk.a + blk.W) && (decide (blk.b ≤ blk.rc + blk.W + 1) && ((decide (blk.mid = 4) && (decide (84931 ≤ blk.a) && (decide (blk.b ≤ 87195)))) && (checkMpRadialEval 0 blk.sh0.1 blk.sh0.2.1 0 blk.a blk.b && (checkMpRadialEval 0 blk.sh0.2.2.1 blk.sh0.2.2.2 89197 blk.a blk.b && (checkMpRadialEval 1 blk.sh1.1 blk.sh1.2.1 89197 blk.a blk.b && (checkMpRadialEval 1 blk.sh1.2.2.1 blk.sh1.2.2.2 95599 blk.a blk.b && (checkMpRadialEval 2 blk.sh2.1 blk.sh2.2.1 95599 blk.a blk.b && (checkMpRadialEval 2 blk.sh2.2.2.1 blk.sh2.2.2.2 98264 blk.a blk.b))))))))))))

lemma cap44781RBlks_meta :
    0 < cap44781RBlks.length ∧
    (cap44781RBlks.getD 0 cap44781RBlkDef).a = 84931 ∧
    (cap44781RBlks.getD (cap44781RBlks.length - 1) cap44781RBlkDef).b = 87195 ∧
    (List.range (cap44781RBlks.length - 1)).all (fun i =>
      decide ((cap44781RBlks.getD i cap44781RBlkDef).b = (cap44781RBlks.getD (i + 1) cap44781RBlkDef).a)) = true ∧
    cap44781RBlks.all cap44781BlkMetaOk = true ∧
    (cap44781RBlks.map (fun b => b.lo)).sum = 436182552466300000000000000000000000000 := by
  decide +kernel

private def cap44781PeC (j : ℕ) : List (ℕ × List CBox) := (cap44781PeMain.drop (j * 12)).take 12

private lemma cap44781PeMain_split8 :
    cap44781PeMain = cap44781PeC 0 ++ cap44781PeC 1 ++ cap44781PeC 2 ++ cap44781PeC 3 ++
      cap44781PeC 4 ++ cap44781PeC 5 ++ cap44781PeC 6 ++ cap44781PeC 7 := by
  have hlen : cap44781PeMain.length ≤ 8 * 12 := by decide +kernel
  have hdrop : ∀ k, (cap44781PeMain.drop (k * 12)).take 12 ++ cap44781PeMain.drop ((k + 1) * 12) = cap44781PeMain.drop (k * 12) := by
    intro k
    have h1 : (k + 1) * 12 = 12 + k * 12 := by ring
    rw [h1, ← List.drop_drop, List.take_append_drop]
  have h8 : cap44781PeMain.drop (8 * 12) = [] := List.drop_eq_nil_of_le hlen
  have h7 := hdrop 7; rw [h8, List.append_nil] at h7
  have h6 := hdrop 6; rw [← h7] at h6
  have h5 := hdrop 5; rw [← h6] at h5
  have h4 := hdrop 4; rw [← h5] at h4
  have h3 := hdrop 3; rw [← h4] at h3
  have h2 := hdrop 2; rw [← h3] at h2
  have h1 := hdrop 1; rw [← h2] at h1
  have h0 := hdrop 0; rw [← h1] at h0
  unfold cap44781PeC
  simpa [List.append_assoc] using h0.symm

private def cap44781ChunkOk (blk : Cap44781RBlk) (j : ℕ) (q : ℤ) : Bool :=
  let r012 := k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  decide (q * 100000000000000000000000000 ≤ (evalBlockMChunk10Fast blk.a blk.b blk.rc blk.W 10 16 35 (cap44781MaskBox blk.mid) r012.1 r012.2.1 (cap44781PeC j)).lo)

private lemma cap44781BlkCheck_of_8 (blk : Cap44781RBlk) (q0 q1 q2 q3 q4 q5 q6 q7 : ℤ)
    (h0 : cap44781ChunkOk blk 0 q0 = true)
    (h1 : cap44781ChunkOk blk 1 q1 = true)
    (h2 : cap44781ChunkOk blk 2 q2 = true)
    (h3 : cap44781ChunkOk blk 3 q3 = true)
    (h4 : cap44781ChunkOk blk 4 q4 = true)
    (h5 : cap44781ChunkOk blk 5 q5 = true)
    (h6 : cap44781ChunkOk blk 6 q6 = true)
    (h7 : cap44781ChunkOk blk 7 q7 = true)
    (hsum : decide (blk.lo ≤ q0 * 100000000000000000000000000 + q1 * 100000000000000000000000000 + q2 * 100000000000000000000000000 + q3 * 100000000000000000000000000 + q4 * 100000000000000000000000000 + q5 * 100000000000000000000000000 + q6 * 100000000000000000000000000 + q7 * 100000000000000000000000000) = true) :
    cap44781BlkCheck blk = true := by
  unfold cap44781BlkCheck
  dsimp only
  exact evalBlockMChunk10Fast_lo_ge_8 _ _ _ _ _ _ _ _ _ _ cap44781PeMain
    (cap44781PeC 0) (cap44781PeC 1) (cap44781PeC 2) (cap44781PeC 3)
    (cap44781PeC 4) (cap44781PeC 5) (cap44781PeC 6) (cap44781PeC 7)
    cap44781PeMain_split8 _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 hsum

private abbrev C44781 (k j : ℕ) (q : ℤ) : Bool := cap44781ChunkOk (cap44781RBlks.getD k cap44781RBlkDef) j q

private lemma h0_0 : C44781 0 0 207105180922 = true := by decide +kernel
private lemma h0_1 : C44781 0 1 150108142498 = true := by decide +kernel
private lemma h0_2 : C44781 0 2 248148654 = true := by decide +kernel
private lemma h0_3 : C44781 0 3 1578942 = true := by decide +kernel
private lemma h0_4 : C44781 0 4 (-14006) = true := by decide +kernel
private lemma h0_5 : C44781 0 5 244 = true := by decide +kernel
private lemma h0_6 : C44781 0 6 (-5) = true := by decide +kernel
private lemma h0_7 : C44781 0 7 (-1) = true := by decide +kernel
private lemma cap44781RBlk_chk_0 : cap44781BlkCheck (cap44781RBlks.getD 0 cap44781RBlkDef) = true :=
  cap44781BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h0_0 h0_1 h0_2 h0_3 h0_4 h0_5 h0_6 h0_7 (by decide +kernel)
private lemma h1_0 : C44781 1 0 81302995026 = true := by decide +kernel
private lemma h1_1 : C44781 1 1 65773178499 = true := by decide +kernel
private lemma h1_2 : C44781 1 2 96010567 = true := by decide +kernel
private lemma h1_3 : C44781 1 3 912244 = true := by decide +kernel
private lemma h1_4 : C44781 1 4 (-6780) = true := by decide +kernel
private lemma h1_5 : C44781 1 5 114 = true := by decide +kernel
private lemma h1_6 : C44781 1 6 (-5) = true := by decide +kernel
private lemma h1_7 : C44781 1 7 0 = true := by decide +kernel
private lemma cap44781RBlk_chk_1 : cap44781BlkCheck (cap44781RBlks.getD 1 cap44781RBlkDef) = true :=
  cap44781BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h1_0 h1_1 h1_2 h1_3 h1_4 h1_5 h1_6 h1_7 (by decide +kernel)
private lemma h2_0 : C44781 2 0 331925017234 = true := by decide +kernel
private lemma h2_1 : C44781 2 1 321903440797 = true := by decide +kernel
private lemma h2_2 : C44781 2 2 357527194 = true := by decide +kernel
private lemma h2_3 : C44781 2 3 6240772 = true := by decide +kernel
private lemma h2_4 : C44781 2 4 (-28353) = true := by decide +kernel
private lemma h2_5 : C44781 2 5 118 = true := by decide +kernel
private lemma h2_6 : C44781 2 6 (-27) = true := by decide +kernel
private lemma h2_7 : C44781 2 7 3 = true := by decide +kernel
private lemma cap44781RBlk_chk_2 : cap44781BlkCheck (cap44781RBlks.getD 2 cap44781RBlkDef) = true :=
  cap44781BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h2_0 h2_1 h2_2 h2_3 h2_4 h2_5 h2_6 h2_7 (by decide +kernel)
private lemma h3_0 : C44781 3 0 76913423126 = true := by decide +kernel
private lemma h3_1 : C44781 3 1 90530270713 = true := by decide +kernel
private lemma h3_2 : C44781 3 2 66357083 = true := by decide +kernel
private lemma h3_3 : C44781 3 3 2337092 = true := by decide +kernel
private lemma h3_4 : C44781 3 4 (-6768) = true := by decide +kernel
private lemma h3_5 : C44781 3 5 (-84) = true := by decide +kernel
private lemma h3_6 : C44781 3 6 (-15) = true := by decide +kernel
private lemma h3_7 : C44781 3 7 2 = true := by decide +kernel
private lemma cap44781RBlk_chk_3 : cap44781BlkCheck (cap44781RBlks.getD 3 cap44781RBlkDef) = true :=
  cap44781BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h3_0 h3_1 h3_2 h3_3 h3_4 h3_5 h3_6 h3_7 (by decide +kernel)
private lemma h4_0 : C44781 4 0 101212105352 = true := by decide +kernel
private lemma h4_1 : C44781 4 1 131660343674 = true := by decide +kernel
private lemma h4_2 : C44781 4 2 69316568 = true := by decide +kernel
private lemma h4_3 : C44781 4 3 3954022 = true := by decide +kernel
private lemma h4_4 : C44781 4 4 (-11390) = true := by decide +kernel
private lemma h4_5 : C44781 4 5 (-79) = true := by decide +kernel
private lemma h4_6 : C44781 4 6 (-40) = true := by decide +kernel
private lemma h4_7 : C44781 4 7 5 = true := by decide +kernel
private lemma cap44781RBlk_chk_4 : cap44781BlkCheck (cap44781RBlks.getD 4 cap44781RBlkDef) = true :=
  cap44781BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h4_0 h4_1 h4_2 h4_3 h4_4 h4_5 h4_6 h4_7 (by decide +kernel)
private lemma h5_0 : C44781 5 0 226064926293 = true := by decide +kernel
private lemma h5_1 : C44781 5 1 367217056885 = true := by decide +kernel
private lemma h5_2 : C44781 5 2 24548982 = true := by decide +kernel
private lemma h5_3 : C44781 5 3 15496712 = true := by decide +kernel
private lemma h5_4 : C44781 5 4 (-76077) = true := by decide +kernel
private lemma h5_5 : C44781 5 5 1904 = true := by decide +kernel
private lemma h5_6 : C44781 5 6 (-357) = true := by decide +kernel
private lemma h5_7 : C44781 5 7 33 = true := by decide +kernel
private lemma cap44781RBlk_chk_5 : cap44781BlkCheck (cap44781RBlks.getD 5 cap44781RBlkDef) = true :=
  cap44781BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h5_0 h5_1 h5_2 h5_3 h5_4 h5_5 h5_6 h5_7 (by decide +kernel)
private lemma h6_0 : C44781 6 0 204355622856 = true := by decide +kernel
private lemma h6_1 : C44781 6 1 502861477028 = true := by decide +kernel
private lemma h6_2 : C44781 6 2 (-334000340) = true := by decide +kernel
private lemma h6_3 : C44781 6 3 36418264 = true := by decide +kernel
private lemma h6_4 : C44781 6 4 (-398645) = true := by decide +kernel
private lemma h6_5 : C44781 6 5 17267 = true := by decide +kernel
private lemma h6_6 : C44781 6 6 (-1553) = true := by decide +kernel
private lemma h6_7 : C44781 6 7 95 = true := by decide +kernel
private lemma cap44781RBlk_chk_6 : cap44781BlkCheck (cap44781RBlks.getD 6 cap44781RBlkDef) = true :=
  cap44781BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h6_0 h6_1 h6_2 h6_3 h6_4 h6_5 h6_6 h6_7 (by decide +kernel)
private lemma h7_0 : C44781 7 0 71834355766 = true := by decide +kernel
private lemma h7_1 : C44781 7 1 278599508220 = true := by decide +kernel
private lemma h7_2 : C44781 7 2 (-326248966) = true := by decide +kernel
private lemma h7_3 : C44781 7 3 30187340 = true := by decide +kernel
private lemma h7_4 : C44781 7 4 (-484491) = true := by decide +kernel
private lemma h7_5 : C44781 7 5 22149 = true := by decide +kernel
private lemma h7_6 : C44781 7 6 (-1520) = true := by decide +kernel
private lemma h7_7 : C44781 7 7 65 = true := by decide +kernel
private lemma cap44781RBlk_chk_7 : cap44781BlkCheck (cap44781RBlks.getD 7 cap44781RBlkDef) = true :=
  cap44781BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h7_0 h7_1 h7_2 h7_3 h7_4 h7_5 h7_6 h7_7 (by decide +kernel)
private lemma h8_0 : C44781 8 0 38912660278 = true := by decide +kernel
private lemma h8_1 : C44781 8 1 219115085934 = true := by decide +kernel
private lemma h8_2 : C44781 8 2 (-299303226) = true := by decide +kernel
private lemma h8_3 : C44781 8 3 29583413 = true := by decide +kernel
private lemma h8_4 : C44781 8 4 (-558388) = true := by decide +kernel
private lemma h8_5 : C44781 8 5 25276 = true := by decide +kernel
private lemma h8_6 : C44781 8 6 (-1480) = true := by decide +kernel
private lemma h8_7 : C44781 8 7 44 = true := by decide +kernel
private lemma cap44781RBlk_chk_8 : cap44781BlkCheck (cap44781RBlks.getD 8 cap44781RBlkDef) = true :=
  cap44781BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h8_0 h8_1 h8_2 h8_3 h8_4 h8_5 h8_6 h8_7 (by decide +kernel)
private lemma h9_0 : C44781 9 0 37371028028 = true := by decide +kernel
private lemma h9_1 : C44781 9 1 474543241032 = true := by decide +kernel
private lemma h9_2 : C44781 9 2 (-668625516) = true := by decide +kernel
private lemma h9_3 : C44781 9 3 82879714 = true := by decide +kernel
private lemma h9_4 : C44781 9 4 (-1827732) = true := by decide +kernel
private lemma h9_5 : C44781 9 5 78936 = true := by decide +kernel
private lemma h9_6 : C44781 9 6 (-3607) = true := by decide +kernel
private lemma h9_7 : C44781 9 7 33 = true := by decide +kernel
private lemma cap44781RBlk_chk_9 : cap44781BlkCheck (cap44781RBlks.getD 9 cap44781RBlkDef) = true :=
  cap44781BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h9_0 h9_1 h9_2 h9_3 h9_4 h9_5 h9_6 h9_7 (by decide +kernel)
private lemma h10_0 : C44781 10 0 148993726 = true := by decide +kernel
private lemma h10_1 : C44781 10 1 10028848116 = true := by decide +kernel
private lemma h10_2 : C44781 10 2 (-13130811) = true := by decide +kernel
private lemma h10_3 : C44781 10 3 2031289 = true := by decide +kernel
private lemma h10_4 : C44781 10 4 (-48169) = true := by decide +kernel
private lemma h10_5 : C44781 10 5 1997 = true := by decide +kernel
private lemma h10_6 : C44781 10 6 (-76) = true := by decide +kernel
private lemma h10_7 : C44781 10 7 (-1) = true := by decide +kernel
private lemma cap44781RBlk_chk_10 : cap44781BlkCheck (cap44781RBlks.getD 10 cap44781RBlkDef) = true :=
  cap44781BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h10_0 h10_1 h10_2 h10_3 h10_4 h10_5 h10_6 h10_7 (by decide +kernel)
private lemma h11_0 : C44781 11 0 (-12841922432) = true := by decide +kernel
private lemma h11_1 : C44781 11 1 386086789898 = true := by decide +kernel
private lemma h11_2 : C44781 11 2 (-419683007) = true := by decide +kernel
private lemma h11_3 : C44781 11 3 86605370 = true := by decide +kernel
private lemma h11_4 : C44781 11 4 (-2147960) = true := by decide +kernel
private lemma h11_5 : C44781 11 5 84826 = true := by decide +kernel
private lemma h11_6 : C44781 11 6 (-2579) = true := by decide +kernel
private lemma h11_7 : C44781 11 7 (-85) = true := by decide +kernel
private lemma cap44781RBlk_chk_11 : cap44781BlkCheck (cap44781RBlks.getD 11 cap44781RBlkDef) = true :=
  cap44781BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h11_0 h11_1 h11_2 h11_3 h11_4 h11_5 h11_6 h11_7 (by decide +kernel)

lemma cap44781RBlks_all_chk : ∀ blk ∈ cap44781RBlks, cap44781BlkCheck blk = true := by
  intro blk hblk
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hblk
  have hlen : cap44781RBlks.length = 12 := by decide
  have hk' : k < 12 := by omega
  have hget : cap44781RBlks[k]'hk = cap44781RBlks.getD k cap44781RBlkDef := by
    rw [List.getD_eq_getElem _ _ hk]
  rw [hget]
  match k, hk' with
  | 0, _ => exact cap44781RBlk_chk_0
  | 1, _ => exact cap44781RBlk_chk_1
  | 2, _ => exact cap44781RBlk_chk_2
  | 3, _ => exact cap44781RBlk_chk_3
  | 4, _ => exact cap44781RBlk_chk_4
  | 5, _ => exact cap44781RBlk_chk_5
  | 6, _ => exact cap44781RBlk_chk_6
  | 7, _ => exact cap44781RBlk_chk_7
  | 8, _ => exact cap44781RBlk_chk_8
  | 9, _ => exact cap44781RBlk_chk_9
  | 10, _ => exact cap44781RBlk_chk_10
  | 11, _ => exact cap44781RBlk_chk_11
  | _ + 12, h => omega

private def cap44781RBd32List : List (List ℤ) := [
  [8888767574721562, 1222260370563763161, 9497413051751106051, 24907342476215854879, 20175536500414041316, 17767807032729998790, 41991334658589488780, 100576456743984982155, 86458650036538039128, 37858669293418954687, 12128494852426811512],
  [1222260370563751852, 199856890891305359814, 1681998961518485753712, 4397726045614410116206, 3838133426134995641909, 3310048286932792577310, 7243178535520675295639, 17061111965303998018411, 15174953387434741439207, 6734996768750390262693, 1769634881072888364041],
  [9497413051751009931, 1681998961518485658178, 14604059766465661063228, 38140351294370746545909, 34176493271141789442606, 29265525394473750194642, 62267238782718330318825, 145719658925965596325592, 131316485244643956853889, 58574225099608865540800, 14158232922579546373491],
  [24907342476215614781, 4397726045614409857615, 38140351294370746427527, 99612465134146160605534, 89177197291364559287565, 76381296168003605170097, 162676657550341195983547, 380790029371828681997824, 342991095573968746879884, 152964839858018729940443, 37088490764052161367552],
  [20175536500413824648, 3838133426134995401133, 34176493271141789303392, 89177197291364559204437, 81553952411486118759362, 69455184298893787411840, 144569446891391502299008, 336556117666335866129266, 306496529324601129818001, 137254277349991566883633, 30915793211654909454758],
  [17767807032729819266, 3310048286932792367937, 29265525394473750133442, 76381296168003605229431, 69455184298893787514479, 59245021379220120269754, 124071891592458380007844, 289266649459534403469109, 262646608907209432160908, 117489540415790547962367, 27002777101403267820764],
  [41991334658589088856, 7243178535520674860334, 62267238782718330023173, 162676657550341195705897, 144569446891391502209844, 124071891592458379709478, 266326988190587776014740, 624558381732960718047927, 560486152058969450431745, 249611953550526663842695, 61986157822195203035859],
  [100576456743984044087, 17061111965303996986771, 145719658925965595500221, 380790029371828681005935, 336556117666335865606881, 289266649459534402511965, 624558381732960717486894, 1466624406641102796467549, 1312580250981999000413354, 583948064622421491007425, 147557888835607051407881],
  [86458650036537197164, 15174953387434740491274, 131316485244643956130015, 342991095573968746054480, 306496529324601129390380, 262646608907209431331881, 560486152058969450008702, 1312580250981999000592851, 1181190674058473028352438, 526593451170289391092444, 128456173253206239028438],
  [37858669293418582793, 6734996768750389856703, 58574225099608865279390, 152964839858018729732272, 137254277349991566817351, 117489540415790547714890, 249611953550526663906992, 583948064622421491718505, 526593451170289391646745, 234951104618991258829956, 56532976719025769610853],
  [12128494852426718276, 1769634881072888272108, 14158232922579546392776, 37088490764052161513918, 30915793211654909638557, 27002777101403267917723, 61986157822195203383722, 147557888835607052348085, 128456173253206239863852, 56532976719025769907662, 16885943980340366638927]
]
def cap44781RBd32 (s₁ s₂ : Fin 11) : ℤ := (cap44781RBd32List.getD s₁.1 []).getD s₂.1 0

lemma cap44781RBd32_nn : ∀ s₁ s₂ : Fin 11, 0 ≤ cap44781RBd32 s₁ s₂ := by decide +kernel

private def cap44781RowLe : List ℤ → List ℤ → Bool
  | [], _ => true
  | a :: as, b :: bs => decide (a ≤ b) && cap44781RowLe as bs
  | _ :: _, [] => false

private def cap44781MatLe : List (List ℤ) → List (List ℤ) → Bool
  | [], _ => true
  | r :: rs, s :: ss => cap44781RowLe r s && cap44781MatLe rs ss
  | _ :: _, [] => false

private lemma cap44781RowLe_getD : ∀ (r s : List ℤ) (j : ℕ),
    cap44781RowLe r s = true → 0 ≤ s.getD j 0 → r.getD j 0 ≤ s.getD j 0
  | [], _, _, _, h0 => by simpa using h0
  | a :: as, b :: bs, 0, h, _ => by
      simp only [cap44781RowLe, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa using h.1
  | a :: as, b :: bs, j + 1, h, h0 => by
      simp only [cap44781RowLe, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa using cap44781RowLe_getD as bs j h.2 (by simpa using h0)
  | _ :: _, [], _, h, _ => by simp [cap44781RowLe] at h

private lemma cap44781MatLe_get : ∀ (A B : List (List ℤ)) (i j : ℕ),
    cap44781MatLe A B = true → 0 ≤ (B.getD i []).getD j 0 →
    (A.getD i []).getD j 0 ≤ (B.getD i []).getD j 0
  | [], _, _, _, _, h0 => by simpa using h0
  | r :: rs, s :: ss, 0, j, h, h0 => by
      simp only [cap44781MatLe, Bool.and_eq_true] at h
      simpa using cap44781RowLe_getD r s j h.1 (by simpa using h0)
  | r :: rs, s :: ss, i + 1, j, h, h0 => by
      simp only [cap44781MatLe, Bool.and_eq_true] at h
      simpa using cap44781MatLe_get rs ss i j h.2 (by simpa using h0)
  | _ :: _, [], _, _, h, _ => by simp [cap44781MatLe] at h

private lemma cap44781L1Fold_ok : cap44781MatLe (cap44781L1Fold cap44781RBlks_0) cap44781RBd32List = true := by decide +kernel

lemma cap44781RBd32_sum_ok : ∀ s₁ s₂ : Fin 11, (cap44781RBlks.map (fun b => cdivNat (cap44781BlkL1 b s₁ s₂) 1000000000000)).sum ≤ cap44781RBd32 s₁ s₂ := by
  intro s₁ s₂
  have hle : cap44781MatGet (cap44781L1Fold cap44781RBlks_0) s₁ s₂ ≤ cap44781RBd32 s₁ s₂ :=
    cap44781MatLe_get (cap44781L1Fold cap44781RBlks_0) cap44781RBd32List s₁.1 s₂.1 cap44781L1Fold_ok (cap44781RBd32_nn s₁ s₂)
  have hfold := cap44781MatGet_foldl cap44781RBlks_0 [] s₁ s₂
  have h0 : cap44781MatGet [] s₁ s₂ = 0 := by simp [cap44781MatGet]
  change (cap44781RBlks_0.map (fun b => cdivNat (cap44781BlkL1 b s₁ s₂) 1000000000000)).sum ≤ cap44781RBd32 s₁ s₂
  unfold cap44781L1Fold at hle
  linarith

end PrimeGap186PhysicalIntegralBounds
