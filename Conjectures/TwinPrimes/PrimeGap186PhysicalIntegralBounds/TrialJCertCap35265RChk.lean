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
  simp [List.getD_eq_getElem]

private lemma cap35265MatGet_blkL1Mat (blk : Cap35265RBlk) (s₁ s₂ : Fin 11) :
    cap35265MatGet (cap35265BlkL1Mat blk) s₁ s₂ = cdivNat (cap35265BlkL1 blk s₁ s₂) 1000000000000 := by
  unfold cap35265MatGet cap35265BlkL1Mat cap35265BlkL1
  dsimp only
  simp only [List.getD_eq_getElem, List.length_map, List.length_finRange, s₁.2, s₂.2, ↓reduceDIte,
    List.getElem_map, List.getElem_finRange]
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

def cap35265BlkCheck (blk : Cap35265RBlk) : Bool :=
  let r012 := k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  let ev := evalBlockMChunk10Fast blk.a blk.b blk.rc blk.W 10 16 35 (cap35265MaskBox blk.mid) r012.1 r012.2.1 cap35265PeMain
  decide (blk.lo ≤ ev.lo)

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

private def cap35265ChunkOk (blk : Cap35265RBlk) (j : ℕ) (q : ℤ) : Bool :=
  let rData := k012PolyBoxData blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  decide (q * 100000000000000000000000000 ≤ (evalBlockMChunk10FastData blk.a blk.b blk.rc blk.W 10 16 35 (cap35265MaskBox blk.mid) rData (cap35265PeC j)).lo)

private lemma cap35265BlkCheck_of_8 (blk : Cap35265RBlk) (q0 q1 q2 q3 q4 q5 q6 q7 : ℤ)
    (h0 : cap35265ChunkOk blk 0 q0 = true)
    (h1 : cap35265ChunkOk blk 1 q1 = true)
    (h2 : cap35265ChunkOk blk 2 q2 = true)
    (h3 : cap35265ChunkOk blk 3 q3 = true)
    (h4 : cap35265ChunkOk blk 4 q4 = true)
    (h5 : cap35265ChunkOk blk 5 q5 = true)
    (h6 : cap35265ChunkOk blk 6 q6 = true)
    (h7 : cap35265ChunkOk blk 7 q7 = true)
    (hsum : decide (blk.lo ≤ q0 * 100000000000000000000000000 + q1 * 100000000000000000000000000 + q2 * 100000000000000000000000000 + q3 * 100000000000000000000000000 + q4 * 100000000000000000000000000 + q5 * 100000000000000000000000000 + q6 * 100000000000000000000000000 + q7 * 100000000000000000000000000) = true) :
    cap35265BlkCheck blk = true := by
  unfold cap35265BlkCheck
  unfold cap35265ChunkOk at h0 h1 h2 h3 h4 h5 h6 h7
  have heq : ∀ ms,
      evalBlockMChunk10FastData blk.a blk.b blk.rc blk.W 10 16 35 (cap35265MaskBox blk.mid)
        (k012PolyBoxData blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10) ms =
      evalBlockMChunk10Fast blk.a blk.b blk.rc blk.W 10 16 35 (cap35265MaskBox blk.mid)
        (k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10).1
        (k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10).2.1 ms := fun ms =>
    evalBlockMChunk10FastData_eq _ _ _ _ _ _ _ _ _ _ _ _ (k012PolyBoxData_len ..) (k012PolyBoxData_getD ..) ms
  dsimp only at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  rw [heq] at h0 h1 h2 h3 h4 h5 h6 h7
  exact evalBlockMChunk10Fast_lo_ge_8 _ _ _ _ _ _ _ _ _ _ cap35265PeMain
    (cap35265PeC 0) (cap35265PeC 1) (cap35265PeC 2) (cap35265PeC 3)
    (cap35265PeC 4) (cap35265PeC 5) (cap35265PeC 6) (cap35265PeC 7)
    cap35265PeMain_split8 _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 hsum

private abbrev C35265 (k j : ℕ) (q : ℤ) : Bool := cap35265ChunkOk (cap35265RBlks.getD k cap35265RBlkDef) j q

private lemma h0_0 : C35265 0 0 (-9122527109) = true := by decide +kernel
private lemma h0_1 : C35265 0 1 85854652677 = true := by decide +kernel
private lemma h0_2 : C35265 0 2 (-62424417) = true := by decide +kernel
private lemma h0_3 : C35265 0 3 21366563 = true := by decide +kernel
private lemma h0_4 : C35265 0 4 (-551496) = true := by decide +kernel
private lemma h0_5 : C35265 0 5 20456 = true := by decide +kernel
private lemma h0_6 : C35265 0 6 (-443) = true := by decide +kernel
private lemma h0_7 : C35265 0 7 (-36) = true := by decide +kernel
private lemma cap35265RBlk_chk_0 : cap35265BlkCheck (cap35265RBlks.getD 0 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h0_0 h0_1 h0_2 h0_3 h0_4 h0_5 h0_6 h0_7 (by decide +kernel)
private lemma h1_0 : C35265 1 0 (-70317661814) = true := by decide +kernel
private lemma h1_1 : C35265 1 1 434166065337 = true := by decide +kernel
private lemma h1_2 : C35265 1 2 (-60260866) = true := by decide +kernel
private lemma h1_3 : C35265 1 3 118042495 = true := by decide +kernel
private lemma h1_4 : C35265 1 4 (-3133496) = true := by decide +kernel
private lemma h1_5 : C35265 1 5 106041 = true := by decide +kernel
private lemma h1_6 : C35265 1 6 (-1082) = true := by decide +kernel
private lemma h1_7 : C35265 1 7 (-269) = true := by decide +kernel
private lemma cap35265RBlk_chk_1 : cap35265BlkCheck (cap35265RBlks.getD 1 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h1_0 h1_1 h1_2 h1_3 h1_4 h1_5 h1_6 h1_7 (by decide +kernel)
private lemma h2_0 : C35265 2 0 (-4848906163) = true := by decide +kernel
private lemma h2_1 : C35265 2 1 23198230409 = true := by decide +kernel
private lemma h2_2 : C35265 2 2 11006480 = true := by decide +kernel
private lemma h2_3 : C35265 2 3 6714356 = true := by decide +kernel
private lemma h2_4 : C35265 2 4 (-181091) = true := by decide +kernel
private lemma h2_5 : C35265 2 5 5592 = true := by decide +kernel
private lemma h2_6 : C35265 2 6 6 = true := by decide +kernel
private lemma h2_7 : C35265 2 7 (-19) = true := by decide +kernel
private lemma cap35265RBlk_chk_2 : cap35265BlkCheck (cap35265RBlks.getD 2 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h2_0 h2_1 h2_2 h2_3 h2_4 h2_5 h2_6 h2_7 (by decide +kernel)
private lemma h3_0 : C35265 3 0 (-112110004001) = true := by decide +kernel
private lemma h3_1 : C35265 3 1 441672400212 = true := by decide +kernel
private lemma h3_2 : C35265 3 2 548870319 = true := by decide +kernel
private lemma h3_3 : C35265 3 3 133407138 = true := by decide +kernel
private lemma h3_4 : C35265 3 4 (-3615827) = true := by decide +kernel
private lemma h3_5 : C35265 3 5 98763 = true := by decide +kernel
private lemma h3_6 : C35265 3 6 1564 = true := by decide +kernel
private lemma h3_7 : C35265 3 7 (-408) = true := by decide +kernel
private lemma cap35265RBlk_chk_3 : cap35265BlkCheck (cap35265RBlks.getD 3 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h3_0 h3_1 h3_2 h3_3 h3_4 h3_5 h3_6 h3_7 (by decide +kernel)
private lemma h4_0 : C35265 4 0 (-142860163872) = true := by decide +kernel
private lemma h4_1 : C35265 4 1 429651848880 = true := by decide +kernel
private lemma h4_2 : C35265 4 2 1245845785 = true := by decide +kernel
private lemma h4_3 : C35265 4 3 135354615 = true := by decide +kernel
private lemma h4_4 : C35265 4 4 (-3630000) = true := by decide +kernel
private lemma h4_5 : C35265 4 5 71679 = true := by decide +kernel
private lemma h4_6 : C35265 4 6 4258 = true := by decide +kernel
private lemma h4_7 : C35265 4 7 (-454) = true := by decide +kernel
private lemma cap35265RBlk_chk_4 : cap35265BlkCheck (cap35265RBlks.getD 4 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h4_0 h4_1 h4_2 h4_3 h4_4 h4_5 h4_6 h4_7 (by decide +kernel)
private lemma h5_0 : C35265 5 0 (-166852331762) = true := by decide +kernel
private lemma h5_1 : C35265 5 1 415469589538 = true := by decide +kernel
private lemma h5_2 : C35265 5 2 1963169917 = true := by decide +kernel
private lemma h5_3 : C35265 5 3 129959179 = true := by decide +kernel
private lemma h5_4 : C35265 5 4 (-3357171) = true := by decide +kernel
private lemma h5_5 : C35265 5 5 35397 = true := by decide +kernel
private lemma h5_6 : C35265 5 6 6473 = true := by decide +kernel
private lemma h5_7 : C35265 5 7 (-419) = true := by decide +kernel
private lemma cap35265RBlk_chk_5 : cap35265BlkCheck (cap35265RBlks.getD 5 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h5_0 h5_1 h5_2 h5_3 h5_4 h5_5 h5_6 h5_7 (by decide +kernel)
private lemma h6_0 : C35265 6 0 (-53769743261) = true := by decide +kernel
private lemma h6_1 : C35265 6 1 121610334359 = true := by decide +kernel
private lemma h6_2 : C35265 6 2 723067892 = true := by decide +kernel
private lemma h6_3 : C35265 6 3 37065834 = true := by decide +kernel
private lemma h6_4 : C35265 6 4 (-921317) = true := by decide +kernel
private lemma h6_5 : C35265 6 5 3039 = true := by decide +kernel
private lemma h6_6 : C35265 6 6 2260 = true := by decide +kernel
private lemma h6_7 : C35265 6 7 (-110) = true := by decide +kernel
private lemma cap35265RBlk_chk_6 : cap35265BlkCheck (cap35265RBlks.getD 6 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h6_0 h6_1 h6_2 h6_3 h6_4 h6_5 h6_6 h6_7 (by decide +kernel)
private lemma h7_0 : C35265 7 0 (-131497596286) = true := by decide +kernel
private lemma h7_1 : C35265 7 1 279566728077 = true := by decide +kernel
private lemma h7_2 : C35265 7 2 1921438423 = true := by decide +kernel
private lemma h7_3 : C35265 7 3 82513062 = true := by decide +kernel
private lemma h7_4 : C35265 7 4 (-1972144) = true := by decide +kernel
private lemma h7_5 : C35265 7 5 (-6335) = true := by decide +kernel
private lemma h7_6 : C35265 7 6 5687 = true := by decide +kernel
private lemma h7_7 : C35265 7 7 (-216) = true := by decide +kernel
private lemma cap35265RBlk_chk_7 : cap35265BlkCheck (cap35265RBlks.getD 7 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h7_0 h7_1 h7_2 h7_3 h7_4 h7_5 h7_6 h7_7 (by decide +kernel)
private lemma h8_0 : C35265 8 0 (-112707720576) = true := by decide +kernel
private lemma h8_1 : C35265 8 1 223706843142 = true := by decide +kernel
private lemma h8_2 : C35265 8 2 1797458719 = true := by decide +kernel
private lemma h8_3 : C35265 8 3 62641272 = true := by decide +kernel
private lemma h8_4 : C35265 8 4 (-1406076) = true := by decide +kernel
private lemma h8_5 : C35265 8 5 (-18595) = true := by decide +kernel
private lemma h8_6 : C35265 8 6 4923 = true := by decide +kernel
private lemma h8_7 : C35265 8 7 (-130) = true := by decide +kernel
private lemma cap35265RBlk_chk_8 : cap35265BlkCheck (cap35265RBlks.getD 8 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h8_0 h8_1 h8_2 h8_3 h8_4 h8_5 h8_6 h8_7 (by decide +kernel)
private lemma h9_0 : C35265 9 0 (-86239971501) = true := by decide +kernel
private lemma h9_1 : C35265 9 1 163333286917 = true := by decide +kernel
private lemma h9_2 : C35265 9 2 1456791493 = true := by decide +kernel
private lemma h9_3 : C35265 9 3 43481398 = true := by decide +kernel
private lemma h9_4 : C35265 9 4 (-917278) = true := by decide +kernel
private lemma h9_5 : C35265 9 5 (-21094) = true := by decide +kernel
private lemma h9_6 : C35265 9 6 3731 = true := by decide +kernel
private lemma h9_7 : C35265 9 7 (-68) = true := by decide +kernel
private lemma cap35265RBlk_chk_9 : cap35265BlkCheck (cap35265RBlks.getD 9 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h9_0 h9_1 h9_2 h9_3 h9_4 h9_5 h9_6 h9_7 (by decide +kernel)
private lemma h10_0 : C35265 10 0 (-208882139693) = true := by decide +kernel
private lemma h10_1 : C35265 10 1 373541711344 = true := by decide +kernel
private lemma h10_2 : C35265 10 2 3778868974 = true := by decide +kernel
private lemma h10_3 : C35265 10 3 91258995 = true := by decide +kernel
private lemma h10_4 : C35265 10 4 (-1716971) = true := by decide +kernel
private lemma h10_5 : C35265 10 5 (-71126) = true := by decide +kernel
private lemma h10_6 : C35265 10 6 8713 = true := by decide +kernel
private lemma h10_7 : C35265 10 7 (-60) = true := by decide +kernel
private lemma cap35265RBlk_chk_10 : cap35265BlkCheck (cap35265RBlks.getD 10 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h10_0 h10_1 h10_2 h10_3 h10_4 h10_5 h10_6 h10_7 (by decide +kernel)
private lemma h11_0 : C35265 11 0 (-214290800125) = true := by decide +kernel
private lemma h11_1 : C35265 11 1 358257019467 = true := by decide +kernel
private lemma h11_2 : C35265 11 2 4185169400 = true := by decide +kernel
private lemma h11_3 : C35265 11 3 75632154 = true := by decide +kernel
private lemma h11_4 : C35265 11 4 (-1114989) = true := by decide +kernel
private lemma h11_5 : C35265 11 5 (-95817) = true := by decide +kernel
private lemma h11_6 : C35265 11 6 8226 = true := by decide +kernel
private lemma h11_7 : C35265 11 7 68 = true := by decide +kernel
private lemma cap35265RBlk_chk_11 : cap35265BlkCheck (cap35265RBlks.getD 11 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h11_0 h11_1 h11_2 h11_3 h11_4 h11_5 h11_6 h11_7 (by decide +kernel)
private lemma h12_0 : C35265 12 0 (-215587798239) = true := by decide +kernel
private lemma h12_1 : C35265 12 1 341343992687 = true := by decide +kernel
private lemma h12_2 : C35265 12 2 4466899636 = true := by decide +kernel
private lemma h12_3 : C35265 12 3 60347072 = true := by decide +kernel
private lemma h12_4 : C35265 12 4 (-560442) = true := by decide +kernel
private lemma h12_5 : C35265 12 5 (-113215) = true := by decide +kernel
private lemma h12_6 : C35265 12 6 7375 = true := by decide +kernel
private lemma h12_7 : C35265 12 7 176 = true := by decide +kernel
private lemma cap35265RBlk_chk_12 : cap35265BlkCheck (cap35265RBlks.getD 12 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h12_0 h12_1 h12_2 h12_3 h12_4 h12_5 h12_6 h12_7 (by decide +kernel)
private lemma h13_0 : C35265 13 0 (-215679208381) = true := by decide +kernel
private lemma h13_1 : C35265 13 1 326617749946 = true := by decide +kernel
private lemma h13_2 : C35265 13 2 4680990264 = true := by decide +kernel
private lemma h13_3 : C35265 13 3 46629671 = true := by decide +kernel
private lemma h13_4 : C35265 13 4 (-78144) = true := by decide +kernel
private lemma h13_5 : C35265 13 5 (-125163) = true := by decide +kernel
private lemma h13_6 : C35265 13 6 6394 = true := by decide +kernel
private lemma h13_7 : C35265 13 7 261 = true := by decide +kernel
private lemma cap35265RBlk_chk_13 : cap35265BlkCheck (cap35265RBlks.getD 13 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h13_0 h13_1 h13_2 h13_3 h13_4 h13_5 h13_6 h13_7 (by decide +kernel)
private lemma h14_0 : C35265 14 0 (-210928519280) = true := by decide +kernel
private lemma h14_1 : C35265 14 1 307898466371 = true := by decide +kernel
private lemma h14_2 : C35265 14 2 4749277961 = true := by decide +kernel
private lemma h14_3 : C35265 14 3 33889761 = true := by decide +kernel
private lemma h14_4 : C35265 14 4 326424 = true := by decide +kernel
private lemma h14_5 : C35265 14 5 (-130243) = true := by decide +kernel
private lemma h14_6 : C35265 14 6 5280 = true := by decide +kernel
private lemma h14_7 : C35265 14 7 318 = true := by decide +kernel
private lemma cap35265RBlk_chk_14 : cap35265BlkCheck (cap35265RBlks.getD 14 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h14_0 h14_1 h14_2 h14_3 h14_4 h14_5 h14_6 h14_7 (by decide +kernel)
private lemma h15_0 : C35265 15 0 (-206747852902) = true := by decide +kernel
private lemma h15_1 : C35265 15 1 292704788400 = true := by decide +kernel
private lemma h15_2 : C35265 15 2 4793963494 = true := by decide +kernel
private lemma h15_3 : C35265 15 3 23210488 = true := by decide +kernel
private lemma h15_4 : C35265 15 4 655807 = true := by decide +kernel
private lemma h15_5 : C35265 15 5 (-132471) = true := by decide +kernel
private lemma h15_6 : C35265 15 6 4254 = true := by decide +kernel
private lemma h15_7 : C35265 15 7 357 = true := by decide +kernel
private lemma cap35265RBlk_chk_15 : cap35265BlkCheck (cap35265RBlks.getD 15 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h15_0 h15_1 h15_2 h15_3 h15_4 h15_5 h15_6 h15_7 (by decide +kernel)
private lemma h16_0 : C35265 16 0 (-198787323979) = true := by decide +kernel
private lemma h16_1 : C35265 16 1 274299339888 = true := by decide +kernel
private lemma h16_2 : C35265 16 2 4719899648 = true := by decide +kernel
private lemma h16_3 : C35265 16 3 13917986 = true := by decide +kernel
private lemma h16_4 : C35265 16 4 904830 = true := by decide +kernel
private lemma h16_5 : C35265 16 5 (-129912) = true := by decide +kernel
private lemma h16_6 : C35265 16 6 3258 = true := by decide +kernel
private lemma h16_7 : C35265 16 7 373 = true := by decide +kernel
private lemma cap35265RBlk_chk_16 : cap35265BlkCheck (cap35265RBlks.getD 16 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h16_0 h16_1 h16_2 h16_3 h16_4 h16_5 h16_6 h16_7 (by decide +kernel)
private lemma h17_0 : C35265 17 0 (-77164145456) = true := by decide +kernel
private lemma h17_1 : C35265 17 1 104816365310 = true := by decide +kernel
private lemma h17_2 : C35265 17 2 1857969350 = true := by decide +kernel
private lemma h17_3 : C35265 17 3 3355089 = true := by decide +kernel
private lemma h17_4 : C35265 17 4 416531 = true := by decide +kernel
private lemma h17_5 : C35265 17 5 (-50768) = true := by decide +kernel
private lemma h17_6 : C35265 17 6 1053 = true := by decide +kernel
private lemma h17_7 : C35265 17 7 150 = true := by decide +kernel
private lemma cap35265RBlk_chk_17 : cap35265BlkCheck (cap35265RBlks.getD 17 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h17_0 h17_1 h17_2 h17_3 h17_4 h17_5 h17_6 h17_7 (by decide +kernel)
private lemma h18_0 : C35265 18 0 (-113020977707) = true := by decide +kernel
private lemma h18_1 : C35265 18 1 152001348007 = true := by decide +kernel
private lemma h18_2 : C35265 18 2 2744996536 = true := by decide +kernel
private lemma h18_3 : C35265 18 3 2972200 = true := by decide +kernel
private lemma h18_4 : C35265 18 4 670772 = true := by decide +kernel
private lemma h18_5 : C35265 18 5 (-74471) = true := by decide +kernel
private lemma h18_6 : C35265 18 6 1335 = true := by decide +kernel
private lemma h18_7 : C35265 18 7 225 = true := by decide +kernel
private lemma cap35265RBlk_chk_18 : cap35265BlkCheck (cap35265RBlks.getD 18 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h18_0 h18_1 h18_2 h18_3 h18_4 h18_5 h18_6 h18_7 (by decide +kernel)
private lemma h19_0 : C35265 19 0 (-162139379802) = true := by decide +kernel
private lemma h19_1 : C35265 19 1 215151967570 = true := by decide +kernel
private lemma h19_2 : C35265 19 2 3983027032 = true := by decide +kernel
private lemma h19_3 : C35265 19 3 447201 = true := by decide +kernel
private lemma h19_4 : C35265 19 4 1079282 = true := by decide +kernel
private lemma h19_5 : C35265 19 5 (-106696) = true := by decide +kernel
private lemma h19_6 : C35265 19 6 1501 = true := by decide +kernel
private lemma h19_7 : C35265 19 7 329 = true := by decide +kernel
private lemma cap35265RBlk_chk_19 : cap35265BlkCheck (cap35265RBlks.getD 19 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h19_0 h19_1 h19_2 h19_3 h19_4 h19_5 h19_6 h19_7 (by decide +kernel)
private lemma h20_0 : C35265 20 0 (-19570420175) = true := by decide +kernel
private lemma h20_1 : C35265 20 1 25752358549 = true := by decide +kernel
private lemma h20_2 : C35265 20 2 484098093 = true := by decide +kernel
private lemma h20_3 : C35265 20 3 (-236822) = true := by decide +kernel
private lemma h20_4 : C35265 20 4 139034 = true := by decide +kernel
private lemma h20_5 : C35265 20 5 (-12845) = true := by decide +kernel
private lemma h20_6 : C35265 20 6 149 = true := by decide +kernel
private lemma h20_7 : C35265 20 7 40 = true := by decide +kernel
private lemma cap35265RBlk_chk_20 : cap35265BlkCheck (cap35265RBlks.getD 20 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h20_0 h20_1 h20_2 h20_3 h20_4 h20_5 h20_6 h20_7 (by decide +kernel)
private lemma h21_0 : C35265 21 0 (-1243833672031) = true := by decide +kernel
private lemma h21_1 : C35265 21 1 1563977016350 = true := by decide +kernel
private lemma h21_2 : C35265 21 2 31835220325 = true := by decide +kernel
private lemma h21_3 : C35265 21 3 (-120542207) = true := by decide +kernel
private lemma h21_4 : C35265 21 4 11753817 = true := by decide +kernel
private lemma h21_5 : C35265 21 5 (-768544) = true := by decide +kernel
private lemma h21_6 : C35265 21 6 (-2492) = true := by decide +kernel
private lemma h21_7 : C35265 21 7 2454 = true := by decide +kernel
private lemma cap35265RBlk_chk_21 : cap35265BlkCheck (cap35265RBlks.getD 21 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h21_0 h21_1 h21_2 h21_3 h21_4 h21_5 h21_6 h21_7 (by decide +kernel)

lemma cap35265RBlks_all_chk : ∀ blk ∈ cap35265RBlks, cap35265BlkCheck blk = true := by
  intro blk hblk
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hblk
  have hlen : cap35265RBlks.length = 22 := by decide
  have hk' : k < 22 := by omega
  have hget : cap35265RBlks[k]'hk = cap35265RBlks.getD k cap35265RBlkDef := by
    rw [List.getD_eq_getElem _ _ hk]
  rw [hget]
  match k, hk' with
  | 0, _ => exact cap35265RBlk_chk_0
  | 1, _ => exact cap35265RBlk_chk_1
  | 2, _ => exact cap35265RBlk_chk_2
  | 3, _ => exact cap35265RBlk_chk_3
  | 4, _ => exact cap35265RBlk_chk_4
  | 5, _ => exact cap35265RBlk_chk_5
  | 6, _ => exact cap35265RBlk_chk_6
  | 7, _ => exact cap35265RBlk_chk_7
  | 8, _ => exact cap35265RBlk_chk_8
  | 9, _ => exact cap35265RBlk_chk_9
  | 10, _ => exact cap35265RBlk_chk_10
  | 11, _ => exact cap35265RBlk_chk_11
  | 12, _ => exact cap35265RBlk_chk_12
  | 13, _ => exact cap35265RBlk_chk_13
  | 14, _ => exact cap35265RBlk_chk_14
  | 15, _ => exact cap35265RBlk_chk_15
  | 16, _ => exact cap35265RBlk_chk_16
  | 17, _ => exact cap35265RBlk_chk_17
  | 18, _ => exact cap35265RBlk_chk_18
  | 19, _ => exact cap35265RBlk_chk_19
  | 20, _ => exact cap35265RBlk_chk_20
  | 21, _ => exact cap35265RBlk_chk_21
  | _ + 22, h => omega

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
