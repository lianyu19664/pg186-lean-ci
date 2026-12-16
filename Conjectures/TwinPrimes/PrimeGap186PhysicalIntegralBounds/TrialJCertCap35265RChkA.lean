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
def cap35265RBlks : List Cap35265RBlk := cap35265RBlks_0

def cap35265BlkL1 (blk : Cap35265RBlk) (s₁ s₂ : Fin 11) : ℤ :=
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
  simp [List.getD_eq_getElem]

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
    (cap35265RBlks.map (fun b => b.lo)).sum = 306045136008147827869980178382884340866 := by
  decide +kernel

private lemma cap35265RBlk_chk_0_a : cap35265BlkCheck (cap35265RBlks.getD 0 cap35265RBlkDef) = true := by decide +kernel
private lemma cap35265RBlk_chk_0_b : cap35265BlkCheck (cap35265RBlks.getD 1 cap35265RBlkDef) = true := by decide +kernel
lemma cap35265RBlk_chk_0 : (List.range 2).all (fun j => cap35265BlkCheck (cap35265RBlks.getD (0 + j) cap35265RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap35265RBlk_chk_0_a, cap35265RBlk_chk_0_b⟩
private lemma cap35265RBlk_chk_1_a : cap35265BlkCheck (cap35265RBlks.getD 2 cap35265RBlkDef) = true := by decide +kernel
private lemma cap35265RBlk_chk_1_b : cap35265BlkCheck (cap35265RBlks.getD 3 cap35265RBlkDef) = true := by decide +kernel
lemma cap35265RBlk_chk_1 : (List.range 2).all (fun j => cap35265BlkCheck (cap35265RBlks.getD (2 + j) cap35265RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap35265RBlk_chk_1_a, cap35265RBlk_chk_1_b⟩
private lemma cap35265RBlk_chk_2_a : cap35265BlkCheck (cap35265RBlks.getD 4 cap35265RBlkDef) = true := by decide +kernel
private lemma cap35265RBlk_chk_2_b : cap35265BlkCheck (cap35265RBlks.getD 5 cap35265RBlkDef) = true := by decide +kernel
lemma cap35265RBlk_chk_2 : (List.range 2).all (fun j => cap35265BlkCheck (cap35265RBlks.getD (4 + j) cap35265RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap35265RBlk_chk_2_a, cap35265RBlk_chk_2_b⟩
private lemma cap35265RBlk_chk_3_a : cap35265BlkCheck (cap35265RBlks.getD 6 cap35265RBlkDef) = true := by decide +kernel
private lemma cap35265RBlk_chk_3_b : cap35265BlkCheck (cap35265RBlks.getD 7 cap35265RBlkDef) = true := by decide +kernel
lemma cap35265RBlk_chk_3 : (List.range 2).all (fun j => cap35265BlkCheck (cap35265RBlks.getD (6 + j) cap35265RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap35265RBlk_chk_3_a, cap35265RBlk_chk_3_b⟩

end PrimeGap186PhysicalIntegralBounds
