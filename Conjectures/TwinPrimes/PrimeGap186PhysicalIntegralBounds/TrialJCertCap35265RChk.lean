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

private def cap35265BlkCheckFast (blk : Cap35265RBlk) : Bool :=
  let rData := k012PolyBoxData blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  decide (blk.lo ≤ (evalBlockMChunk10FastData blk.a blk.b blk.rc blk.W 10 16 35 (cap35265MaskBox blk.mid) rData cap35265PeMain).lo)

private lemma cap35265BlkCheck_of_fast (blk : Cap35265RBlk)
    (h : cap35265BlkCheckFast blk = true) : cap35265BlkCheck blk = true := by
  unfold cap35265BlkCheck cap35265BlkCheckFast at *
  rw [evalBlockMChunk10FastData_eq _ _ _ _ _ _ _ _ _ _ _ _
    (k012PolyBoxData_len blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10)
    (k012PolyBoxData_getD blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10)
    cap35265PeMain] at h
  exact h

private lemma cap35265RBlk_chk_0 : cap35265BlkCheck (cap35265RBlks.getD 0 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_fast _ (by decide +kernel)
private lemma cap35265RBlk_chk_1 : cap35265BlkCheck (cap35265RBlks.getD 1 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_fast _ (by decide +kernel)
private lemma cap35265RBlk_chk_2 : cap35265BlkCheck (cap35265RBlks.getD 2 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_fast _ (by decide +kernel)
private lemma cap35265RBlk_chk_3 : cap35265BlkCheck (cap35265RBlks.getD 3 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_fast _ (by decide +kernel)
private lemma cap35265RBlk_chk_4 : cap35265BlkCheck (cap35265RBlks.getD 4 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_fast _ (by decide +kernel)
private lemma cap35265RBlk_chk_5 : cap35265BlkCheck (cap35265RBlks.getD 5 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_fast _ (by decide +kernel)
private lemma cap35265RBlk_chk_6 : cap35265BlkCheck (cap35265RBlks.getD 6 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_fast _ (by decide +kernel)
private lemma cap35265RBlk_chk_7 : cap35265BlkCheck (cap35265RBlks.getD 7 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_fast _ (by decide +kernel)
private lemma cap35265RBlk_chk_8 : cap35265BlkCheck (cap35265RBlks.getD 8 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_fast _ (by decide +kernel)
private lemma cap35265RBlk_chk_9 : cap35265BlkCheck (cap35265RBlks.getD 9 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_fast _ (by decide +kernel)
private lemma cap35265RBlk_chk_10 : cap35265BlkCheck (cap35265RBlks.getD 10 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_fast _ (by decide +kernel)
private lemma cap35265RBlk_chk_11 : cap35265BlkCheck (cap35265RBlks.getD 11 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_fast _ (by decide +kernel)
private lemma cap35265RBlk_chk_12 : cap35265BlkCheck (cap35265RBlks.getD 12 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_fast _ (by decide +kernel)
private lemma cap35265RBlk_chk_13 : cap35265BlkCheck (cap35265RBlks.getD 13 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_fast _ (by decide +kernel)
private lemma cap35265RBlk_chk_14 : cap35265BlkCheck (cap35265RBlks.getD 14 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_fast _ (by decide +kernel)
private lemma cap35265RBlk_chk_15 : cap35265BlkCheck (cap35265RBlks.getD 15 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_fast _ (by decide +kernel)
private lemma cap35265RBlk_chk_16 : cap35265BlkCheck (cap35265RBlks.getD 16 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_fast _ (by decide +kernel)
private lemma cap35265RBlk_chk_17 : cap35265BlkCheck (cap35265RBlks.getD 17 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_fast _ (by decide +kernel)
private lemma cap35265RBlk_chk_18 : cap35265BlkCheck (cap35265RBlks.getD 18 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_fast _ (by decide +kernel)
private lemma cap35265RBlk_chk_19 : cap35265BlkCheck (cap35265RBlks.getD 19 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_fast _ (by decide +kernel)
private lemma cap35265RBlk_chk_20 : cap35265BlkCheck (cap35265RBlks.getD 20 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_fast _ (by decide +kernel)
private lemma cap35265RBlk_chk_21 : cap35265BlkCheck (cap35265RBlks.getD 21 cap35265RBlkDef) = true :=
  cap35265BlkCheck_of_fast _ (by decide +kernel)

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
