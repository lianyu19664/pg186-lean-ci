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
  ⟨87250, 87476, 87363, 113, 3, (0, 0, 1, 14), (1, 14, 1, 27), (1, 27, 1, 29), 3941986889561827463112800459165459401473⟩,
  ⟨87476, 87488, 87482, 6, 3, (0, 0, 1, 14), (1, 14, 1, 26), (1, 26, 1, 29), 205240820060131589930276331091669046887⟩,
  ⟨87488, 87708, 87598, 110, 3, (0, 0, 1, 13), (1, 13, 1, 26), (1, 26, 1, 29), 3690309454521030045989559569120462522785⟩,
  ⟨87708, 87907, 87807, 100, 3, (0, 0, 1, 12), (1, 12, 1, 26), (1, 26, 1, 29), 3220214726509140970573473527232012801868⟩,
  ⟨87907, 88086, 87996, 90, 3, (0, 0, 1, 11), (1, 11, 1, 26), (1, 26, 1, 29), 2801616441002858533890568322771294603735⟩,
  ⟨88086, 88136, 88111, 25, 3, (0, 0, 1, 10), (1, 10, 1, 26), (1, 26, 1, 29), 766598707803139345450681052255731987146⟩,
  ⟨88136, 88247, 88191, 56, 3, (0, 0, 1, 10), (1, 10, 1, 26), (1, 26, 1, 28), 1677043967680607818565399507388681508968⟩,
  ⟨88247, 88332, 88289, 43, 3, (0, 0, 1, 9), (1, 9, 1, 26), (1, 26, 1, 28), 1261193186274432041689104075673033932582⟩,
  ⟨88332, 88392, 88362, 30, 3, (0, 0, 1, 9), (1, 9, 1, 25), (1, 25, 1, 28), 878281972138152294216500565135323451421⟩,
  ⟨88392, 88523, 88457, 66, 3, (0, 0, 1, 8), (1, 8, 1, 25), (1, 25, 1, 28), 1883330375377490374496226778579453423148⟩,
  ⟨88523, 88641, 88582, 59, 3, (0, 0, 1, 7), (1, 7, 1, 25), (1, 25, 1, 28), 1656463916374702145389165273584152528053⟩,
  ⟨88641, 88747, 88694, 53, 3, (0, 0, 1, 6), (1, 6, 1, 25), (1, 25, 1, 28), 1455956099926782502223068109431967325720⟩,
  ⟨88747, 88843, 88795, 48, 3, (0, 0, 1, 5), (1, 5, 1, 25), (1, 25, 1, 28), 1292616628793924507874282438528868198788⟩,
  ⟨88843, 88929, 88886, 43, 3, (0, 0, 1, 4), (1, 4, 1, 25), (1, 25, 1, 28), 1137143673929944921775299485126385461487⟩,
  ⟨88929, 89007, 88968, 39, 3, (0, 0, 1, 3), (1, 3, 1, 25), (1, 25, 1, 28), 1014457043714387968854583843873937549219⟩,
  ⟨89007, 89077, 89042, 35, 3, (0, 0, 1, 2), (1, 2, 1, 25), (1, 25, 1, 28), 896804962501572841841469795406799263210⟩,
  ⟨89077, 89103, 89090, 13, 3, (0, 0, 1, 1), (1, 1, 1, 25), (1, 25, 1, 28), 329837076969825312371265338876160257251⟩,
  ⟨89103, 89140, 89121, 19, 3, (0, 0, 1, 1), (1, 1, 1, 24), (1, 24, 1, 28), 466348896689309694556385767926476237656⟩,
  ⟨89140, 89191, 89165, 26, 3, (0, 0, 1, 0), (1, 0, 1, 24), (1, 24, 1, 28), 636982069938496916369778998111835484355⟩,
  ⟨89191, 89197, 89194, 3, 3, (0, 0, 1, 0), (1, 0, 1, 24), (1, 24, 1, 27), 74496568580332932013588350804868389810⟩,
  ⟨89197, 89798, 89497, 301, 3, (0, 0, 0, 0), (0, 0, 1, 24), (1, 24, 1, 27), 6999996477063490038922456913126351497129⟩,
  ⟨89798, 89915, 89856, 59, 3, (0, 0, 0, 0), (0, 0, 1, 23), (1, 23, 1, 27), 1259011246936021094058920971970056304202⟩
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
    (cap35419RBlks.map (fun b => b.lo)).sum = 37545931202347601354164855475180981176893 := by
  decide +kernel

private lemma cap35419RBlk_chk_0_a : cap35419BlkCheck (cap35419RBlks.getD 0 cap35419RBlkDef) = true := by decide +kernel
private lemma cap35419RBlk_chk_0_b : cap35419BlkCheck (cap35419RBlks.getD 1 cap35419RBlkDef) = true := by decide +kernel
lemma cap35419RBlk_chk_0 : (List.range 2).all (fun j => cap35419BlkCheck (cap35419RBlks.getD (0 + j) cap35419RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap35419RBlk_chk_0_a, cap35419RBlk_chk_0_b⟩
private lemma cap35419RBlk_chk_1_a : cap35419BlkCheck (cap35419RBlks.getD 2 cap35419RBlkDef) = true := by decide +kernel
private lemma cap35419RBlk_chk_1_b : cap35419BlkCheck (cap35419RBlks.getD 3 cap35419RBlkDef) = true := by decide +kernel
lemma cap35419RBlk_chk_1 : (List.range 2).all (fun j => cap35419BlkCheck (cap35419RBlks.getD (2 + j) cap35419RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap35419RBlk_chk_1_a, cap35419RBlk_chk_1_b⟩
private lemma cap35419RBlk_chk_2_a : cap35419BlkCheck (cap35419RBlks.getD 4 cap35419RBlkDef) = true := by decide +kernel
private lemma cap35419RBlk_chk_2_b : cap35419BlkCheck (cap35419RBlks.getD 5 cap35419RBlkDef) = true := by decide +kernel
lemma cap35419RBlk_chk_2 : (List.range 2).all (fun j => cap35419BlkCheck (cap35419RBlks.getD (4 + j) cap35419RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap35419RBlk_chk_2_a, cap35419RBlk_chk_2_b⟩
private lemma cap35419RBlk_chk_3_a : cap35419BlkCheck (cap35419RBlks.getD 6 cap35419RBlkDef) = true := by decide +kernel
private lemma cap35419RBlk_chk_3_b : cap35419BlkCheck (cap35419RBlks.getD 7 cap35419RBlkDef) = true := by decide +kernel
lemma cap35419RBlk_chk_3 : (List.range 2).all (fun j => cap35419BlkCheck (cap35419RBlks.getD (6 + j) cap35419RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap35419RBlk_chk_3_a, cap35419RBlk_chk_3_b⟩

end PrimeGap186PhysicalIntegralBounds
