import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCapFast
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap68225PeA
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap68225PeB

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186 Complex

def cap68225PeMain : List (ℕ × List CBox) := cap68225PeMainA ++ cap68225PeMainB

def cap68225MaskBox : ℕ → IBox
  | 0 => maskOneBox | 1 => maskAlphaPlusBox | 2 => maskNegC2Box | 3 => maskC1Box | _ => maskC0Box

structure Cap68225RBlk where
  a : ℕ; b : ℕ; rc : ℕ; W : ℕ; mid : ℕ
  sh0 : ℕ × ℕ × ℕ × ℕ
  lo : ℤ

def cap68225RBlkDef : Cap68225RBlk := ⟨0, 0, 0, 1, 0, (0, 0, 0, 0), 0⟩

def cap68225RBlks_0 : List Cap68225RBlk := [
  ⟨0, 2800, 1400, 1400, 0, (0, 0, 2, 12), -18300000000000000000000000000⟩,
  ⟨2800, 3472, 3136, 336, 0, (0, 0, 2, 12), -6200000000000000000000000000⟩,
  ⟨3472, 6272, 4872, 1400, 0, (0, 0, 2, 11), -37600000000000000000000000000⟩,
  ⟨6272, 6972, 6622, 350, 0, (0, 0, 2, 11), -6500000000000000000000000000⟩,
  ⟨6972, 9772, 8372, 1400, 0, (0, 0, 2, 10), 22681600000000000000000000000000⟩,
  ⟨9772, 10472, 10122, 350, 0, (0, 0, 2, 10), 83555800000000000000000000000000⟩,
  ⟨10472, 13272, 11872, 1400, 0, (0, 0, 2, 9), 14346694900000000000000000000000000⟩,
  ⟨13272, 13972, 13622, 350, 0, (0, 0, 2, 9), 24430072900000000000000000000000000⟩,
  ⟨13972, 16772, 15372, 1400, 0, (0, 0, 2, 8), 1012106252100000000000000000000000000⟩,
  ⟨16772, 17472, 17122, 350, 0, (0, 0, 2, 8), 1046420649300000000000000000000000000⟩,
  ⟨17472, 20272, 18872, 1400, 0, (0, 0, 2, 7), 20268779625200000000000000000000000000⟩,
  ⟨20272, 20972, 20622, 350, 0, (0, 0, 2, 7), 14830489043500000000000000000000000000⟩,
  ⟨20972, 22545, 21758, 787, 0, (0, 0, 2, 6), 68488111117600000000000000000000000000⟩,
  ⟨22545, 25345, 23945, 1400, 0, (0, 0, 2, 5), 405726062237500000000000000000000000000⟩,
  ⟨25345, 26045, 25695, 350, 0, (0, 0, 2, 5), 212013436779400000000000000000000000000⟩,
  ⟨26045, 28845, 27445, 1400, 0, (0, 0, 2, 4), 1757283100107500000000000000000000000000⟩,
  ⟨28845, 29545, 29195, 350, 0, (0, 0, 2, 4), 781628870420000000000000000000000000000⟩,
  ⟨29545, 32345, 30945, 1400, 0, (0, 0, 2, 3), 5440555857773200000000000000000000000000⟩,
  ⟨32345, 33045, 32695, 350, 0, (0, 0, 2, 3), 2138861719396800000000000000000000000000⟩,
  ⟨33045, 35845, 34445, 1400, 0, (0, 0, 2, 2), 13093879197953700000000000000000000000000⟩,
  ⟨35845, 36545, 36195, 350, 0, (0, 0, 2, 2), 4673092554297100000000000000000000000000⟩,
  ⟨36545, 39345, 37945, 1400, 0, (0, 0, 2, 1), 25945578024900400000000000000000000000000⟩,
  ⟨39345, 40045, 39695, 350, 0, (0, 0, 2, 1), 8570036973592700000000000000000000000000⟩,
  ⟨40045, 42617, 41331, 1286, 0, (0, 0, 2, 0), 39859211040962900000000000000000000000000⟩,
  ⟨42617, 45417, 44017, 1400, 0, (0, 0, 1, 43), 59993909282813500000000000000000000000000⟩,
  ⟨45417, 45668, 45542, 126, 0, (0, 0, 1, 43), 6276792117259800000000000000000000000000⟩,
  ⟨45668, 48468, 47068, 1400, 0, (0, 0, 1, 42), 80241194004482700000000000000000000000000⟩,
  ⟨48468, 49168, 48818, 350, 0, (0, 0, 1, 42), 22963095527149300000000000000000000000000⟩,
  ⟨49168, 51968, 50568, 1400, 0, (0, 0, 1, 41), 102857755880678700000000000000000000000000⟩,
  ⟨51968, 52668, 52318, 350, 0, (0, 0, 1, 41), 28297949811228000000000000000000000000000⟩
]
def cap68225RBlks_1 : List Cap68225RBlk := [
  ⟨52668, 55468, 54068, 1400, 0, (0, 0, 1, 40), 122195368195225500000000000000000000000000⟩,
  ⟨55468, 56168, 55818, 350, 0, (0, 0, 1, 40), 32535412847767100000000000000000000000000⟩,
  ⟨56168, 58968, 57568, 1400, 0, (0, 0, 1, 39), 136324568843559100000000000000000000000000⟩,
  ⟨58968, 59492, 59230, 262, 0, (0, 0, 1, 39), 26396257996656000000000000000000000000000⟩,
  ⟨59492, 62292, 60892, 1400, 0, (0, 0, 1, 38), 143938261536003200000000000000000000000000⟩,
  ⟨62292, 62487, 62389, 98, 0, (0, 0, 1, 38), 10136888687517100000000000000000000000000⟩,
  ⟨62487, 65185, 63836, 1349, 0, (0, 0, 1, 37), 140226128388067600000000000000000000000000⟩,
  ⟨65185, 67616, 66400, 1216, 0, (0, 0, 1, 36), 123959313772150700000000000000000000000000⟩,
  ⟨67616, 69806, 68711, 1095, 0, (0, 0, 1, 35), 107137532390906000000000000000000000000000⟩,
  ⟨69806, 71779, 70792, 987, 0, (0, 0, 1, 34), 91085125216774900000000000000000000000000⟩,
  ⟨71779, 73556, 72667, 889, 0, (0, 0, 1, 33), 76533356890848000000000000000000000000000⟩,
  ⟨73556, 75157, 74356, 801, 0, (0, 0, 1, 32), 63856055204710600000000000000000000000000⟩,
  ⟨75157, 76599, 75878, 721, 0, (0, 0, 1, 31), 53026052208012400000000000000000000000000⟩,
  ⟨76599, 77898, 77248, 650, 0, (0, 0, 1, 30), 43918005987297800000000000000000000000000⟩,
  ⟨77898, 79069, 78483, 586, 0, (0, 0, 1, 29), 36321295865313200000000000000000000000000⟩,
  ⟨79069, 80124, 79596, 528, 0, (0, 0, 1, 28), 29954530955703500000000000000000000000000⟩,
  ⟨80124, 81074, 80599, 475, 0, (0, 0, 1, 27), 24627179370011400000000000000000000000000⟩,
  ⟨81074, 81930, 81502, 428, 0, (0, 0, 1, 26), 20197364352473000000000000000000000000000⟩,
  ⟨81930, 82701, 82315, 386, 0, (0, 0, 1, 25), 16498457384632800000000000000000000000000⟩,
  ⟨82701, 83396, 83048, 348, 0, (0, 0, 1, 24), 13434325728743600000000000000000000000000⟩,
  ⟨83396, 84022, 83709, 313, 0, (0, 0, 1, 23), 10884618948417800000000000000000000000000⟩,
  ⟨84022, 84586, 84304, 282, 0, (0, 0, 1, 22), 8782887001020600000000000000000000000000⟩,
  ⟨84586, 84931, 84758, 173, 0, (0, 0, 1, 21), 4880246610322000000000000000000000000000⟩,
  ⟨84931, 85094, 85012, 82, 1, (0, 0, 1, 21), 2153955179137000000000000000000000000000⟩,
  ⟨85094, 85162, 85128, 34, 1, (0, 0, 1, 20), 873429034964800000000000000000000000000⟩,
  ⟨85162, 85552, 85357, 195, 2, (0, 0, 1, 20), -4015873162700000000000000000000000000⟩,
  ⟨85552, 85964, 85758, 206, 2, (0, 0, 1, 19), -3781641165700000000000000000000000000⟩,
  ⟨85964, 86335, 86149, 186, 2, (0, 0, 1, 18), -2993605252700000000000000000000000000⟩,
  ⟨86335, 86670, 86502, 168, 2, (0, 0, 1, 17), -2363458633900000000000000000000000000⟩,
  ⟨86670, 86971, 86820, 151, 2, (0, 0, 1, 16), -1846006262200000000000000000000000000⟩
]
def cap68225RBlks_2 : List Cap68225RBlk := [
  ⟨86971, 87243, 87107, 136, 2, (0, 0, 1, 15), -1440749997100000000000000000000000000⟩,
  ⟨87243, 87488, 87365, 123, 2, (0, 0, 1, 14), -1112371524800000000000000000000000000⟩,
  ⟨87488, 87708, 87598, 110, 2, (0, 0, 1, 13), -849207932600000000000000000000000000⟩,
  ⟨87708, 87907, 87807, 100, 2, (0, 0, 1, 12), -646649078300000000000000000000000000⟩,
  ⟨87907, 88086, 87996, 90, 2, (0, 0, 1, 11), -483862262300000000000000000000000000⟩,
  ⟨88086, 88247, 88166, 81, 2, (0, 0, 1, 10), -357116467500000000000000000000000000⟩,
  ⟨88247, 88392, 88319, 73, 2, (0, 0, 1, 9), -259540313600000000000000000000000000⟩,
  ⟨88392, 88523, 88457, 66, 2, (0, 0, 1, 8), -185245500400000000000000000000000000⟩,
  ⟨88523, 88641, 88582, 59, 2, (0, 0, 1, 7), -128322010200000000000000000000000000⟩,
  ⟨88641, 88747, 88694, 53, 2, (0, 0, 1, 6), -85677074300000000000000000000000000⟩,
  ⟨88747, 88843, 88795, 48, 2, (0, 0, 1, 5), -55048150500000000000000000000000000⟩,
  ⟨88843, 88929, 88886, 43, 2, (0, 0, 1, 4), -32774141500000000000000000000000000⟩,
  ⟨88929, 89007, 88968, 39, 2, (0, 0, 1, 3), -17908299400000000000000000000000000⟩,
  ⟨89007, 89077, 89042, 35, 2, (0, 0, 1, 2), -8208502000000000000000000000000000⟩,
  ⟨89077, 89140, 89108, 32, 2, (0, 0, 1, 1), -2728959400000000000000000000000000⟩,
  ⟨89140, 89197, 89168, 29, 2, (0, 0, 1, 0), -362339600000000000000000000000000⟩,
  ⟨89197, 91997, 90597, 1400, 2, (0, 0, 0, 0), 0⟩,
  ⟨91997, 94797, 93397, 1400, 2, (0, 0, 0, 0), 0⟩,
  ⟨94797, 97597, 96197, 1400, 2, (0, 0, 0, 0), 0⟩,
  ⟨97597, 98264, 97930, 334, 2, (0, 0, 0, 0), 0⟩
]
def cap68225RBlks : List Cap68225RBlk := cap68225RBlks_0 ++ cap68225RBlks_1 ++ cap68225RBlks_2

def cap68225BlkL1 (blk : Cap68225RBlk) (s₁ s₂ : Fin 11) : ℤ :=
  let mAbs := (cap68225MaskBox blk.mid).absHi
  let r0 := k0PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.a blk.b blk.rc blk.W 11
  (evalKernelL1BlockBox blk.a blk.b mAbs r0.2.2 s₁ s₂).hi

private def cap68225BlkL1Mat (blk : Cap68225RBlk) : List (List ℤ) :=
  let mAbs := (cap68225MaskBox blk.mid).absHi
  let r0 := k0PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.a blk.b blk.rc blk.W 11
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      cdivNat (evalKernelL1BlockBox blk.a blk.b mAbs r0.2.2 s₁ s₂).hi 1000000000000

private def cap68225MatAdd (A B : List (List ℤ)) : List (List ℤ) :=
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      ((A.getD s₁.1 []).getD s₂.1 0) + ((B.getD s₁.1 []).getD s₂.1 0)
private def cap68225MatGet (A : List (List ℤ)) (s₁ s₂ : Fin 11) : ℤ := (A.getD s₁.1 []).getD s₂.1 0
private def cap68225L1Fold (xs : List Cap68225RBlk) : List (List ℤ) :=
  xs.foldl (fun acc b => cap68225MatAdd acc (cap68225BlkL1Mat b)) []

private lemma cap68225MatGet_add (A B : List (List ℤ)) (s₁ s₂ : Fin 11) :
    cap68225MatGet (cap68225MatAdd A B) s₁ s₂ = cap68225MatGet A s₁ s₂ + cap68225MatGet B s₁ s₂ := by
  unfold cap68225MatGet cap68225MatAdd
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rfl

private lemma cap68225MatGet_blkL1Mat (blk : Cap68225RBlk) (s₁ s₂ : Fin 11) :
    cap68225MatGet (cap68225BlkL1Mat blk) s₁ s₂ = cdivNat (cap68225BlkL1 blk s₁ s₂) 1000000000000 := by
  unfold cap68225MatGet cap68225BlkL1Mat cap68225BlkL1
  dsimp only
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rfl

private lemma cap68225MatGet_foldl (xs : List Cap68225RBlk) (init : List (List ℤ)) (s₁ s₂ : Fin 11) :
    cap68225MatGet (xs.foldl (fun acc b => cap68225MatAdd acc (cap68225BlkL1Mat b)) init) s₁ s₂ =
      cap68225MatGet init s₁ s₂ + (xs.map (fun b => cdivNat (cap68225BlkL1 b s₁ s₂) 1000000000000)).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, cap68225MatGet_add, cap68225MatGet_blkL1Mat]
    ring

def cap68225BlkCheck (blk : Cap68225RBlk) : Bool :=
  let r0 := k0PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.a blk.b blk.rc blk.W 11
  let ev := evalBlockMChunk10Tight blk.a blk.b blk.rc blk.W 11 28 49 (cap68225MaskBox blk.mid) r0.1 r0.2.1 cap68225PeMain
  decide (blk.lo ≤ ev.lo)

def cap68225BlkMetaOk (blk : Cap68225RBlk) : Bool :=
  decide (blk.a ≤ blk.b) && (decide (0 < blk.W) && (decide (blk.b ≤ 98264) && (decide (blk.W ≤ 1400) && (decide (blk.rc ≤ blk.a + blk.W) && (decide (blk.b ≤ blk.rc + blk.W + 1) && (((decide (blk.mid = 0) && (decide (blk.b ≤ 84931))) || ((decide (blk.mid = 1) && (decide (84931 ≤ blk.a) && (decide (blk.b ≤ 85162)))) || ((decide (blk.mid = 2) && (decide (85162 ≤ blk.a) && (decide (blk.b ≤ 98264))))))) && (checkMpRadialEval 0 blk.sh0.1 blk.sh0.2.1 0 blk.a blk.b && (checkMpRadialEval 0 blk.sh0.2.2.1 blk.sh0.2.2.2 89197 blk.a blk.b))))))))

lemma cap68225RBlks_meta :
    0 < cap68225RBlks.length ∧
    (cap68225RBlks.getD 0 cap68225RBlkDef).a = 0 ∧
    (cap68225RBlks.getD (cap68225RBlks.length - 1) cap68225RBlkDef).b = 98264 ∧
    (List.range (cap68225RBlks.length - 1)).all (fun i =>
      decide ((cap68225RBlks.getD i cap68225RBlkDef).b = (cap68225RBlks.getD (i + 1) cap68225RBlkDef).a)) = true ∧
    cap68225RBlks.all cap68225BlkMetaOk = true ∧
    (cap68225RBlks.map (fun b => b.lo)).sum = 1743470200490862500000000000000000000000000 := by
  decide +kernel

private def cap68225PeC (j : ℕ) : List (ℕ × List CBox) := (cap68225PeMain.drop (j * 14)).take 14

private lemma cap68225PeMain_split8 :
    cap68225PeMain = cap68225PeC 0 ++ cap68225PeC 1 ++ cap68225PeC 2 ++ cap68225PeC 3 ++
      cap68225PeC 4 ++ cap68225PeC 5 ++ cap68225PeC 6 ++ cap68225PeC 7 := by
  have hlen : cap68225PeMain.length ≤ 8 * 14 := by decide +kernel
  have hdrop : ∀ k, (cap68225PeMain.drop (k * 14)).take 14 ++ cap68225PeMain.drop ((k + 1) * 14) = cap68225PeMain.drop (k * 14) := by
    intro k
    have h1 : (k + 1) * 14 = 14 + k * 14 := by ring
    rw [h1, ← List.drop_drop, List.take_append_drop]
  have h8 : cap68225PeMain.drop (8 * 14) = [] := List.drop_eq_nil_of_le hlen
  have h7 := hdrop 7; rw [h8, List.append_nil] at h7
  have h6 := hdrop 6; rw [← h7] at h6
  have h5 := hdrop 5; rw [← h6] at h5
  have h4 := hdrop 4; rw [← h5] at h4
  have h3 := hdrop 3; rw [← h4] at h3
  have h2 := hdrop 2; rw [← h3] at h2
  have h1 := hdrop 1; rw [← h2] at h1
  have h0 := hdrop 0; rw [← h1] at h0
  unfold cap68225PeC
  simpa [List.append_assoc] using h0.symm

private def cap68225ChunkOk (blk : Cap68225RBlk) (j : ℕ) (q : ℤ) : Bool :=
  let r0 := k0PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.a blk.b blk.rc blk.W 11
  decide (q * 100000000000000000000000000 ≤ (evalBlockMChunk10Fast blk.a blk.b blk.rc blk.W 11 28 49 (cap68225MaskBox blk.mid) r0.1 r0.2.1 (cap68225PeC j)).lo)

private lemma cap68225BlkCheck_of_8 (blk : Cap68225RBlk) (q0 q1 q2 q3 q4 q5 q6 q7 : ℤ)
    (h0 : cap68225ChunkOk blk 0 q0 = true)
    (h1 : cap68225ChunkOk blk 1 q1 = true)
    (h2 : cap68225ChunkOk blk 2 q2 = true)
    (h3 : cap68225ChunkOk blk 3 q3 = true)
    (h4 : cap68225ChunkOk blk 4 q4 = true)
    (h5 : cap68225ChunkOk blk 5 q5 = true)
    (h6 : cap68225ChunkOk blk 6 q6 = true)
    (h7 : cap68225ChunkOk blk 7 q7 = true)
    (hsum : decide (blk.lo ≤ q0 * 100000000000000000000000000 + q1 * 100000000000000000000000000 + q2 * 100000000000000000000000000 + q3 * 100000000000000000000000000 + q4 * 100000000000000000000000000 + q5 * 100000000000000000000000000 + q6 * 100000000000000000000000000 + q7 * 100000000000000000000000000) = true) :
    cap68225BlkCheck blk = true := by
  unfold cap68225BlkCheck
  dsimp only
  rw [← evalBlockMChunk10Fast_eq]
  exact evalBlockMChunk10Fast_lo_ge_8 _ _ _ _ _ _ _ _ _ _ cap68225PeMain
    (cap68225PeC 0) (cap68225PeC 1) (cap68225PeC 2) (cap68225PeC 3)
    (cap68225PeC 4) (cap68225PeC 5) (cap68225PeC 6) (cap68225PeC 7)
    cap68225PeMain_split8 _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 hsum

private lemma cap68225RBlk_chk_0 : cap68225BlkCheck (cap68225RBlks.getD 0 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 359276419 (-358538506) (-745227) 7207 (-75) (-1) 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_1 : cap68225BlkCheck (cap68225RBlks.getD 1 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-3145786) 3058718 85826 1148 35 (-2) (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_2 : cap68225BlkCheck (cap68225RBlks.getD 2 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-664716910) 660704886 4047858 (-36208) (-9) 7 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_3 : cap68225BlkCheck (cap68225RBlks.getD 3 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-388327231) 386253472 2080327 (-6145) (-471) (-15) (-1) (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_4 : cap68225BlkCheck (cap68225RBlks.getD 4 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-3038197786) 3038374754 (-102579) 150061 2323 44 0 (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_5 : cap68225BlkCheck (cap68225RBlks.getD 5 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-1315874414) 1323423020 (-6702211) (-10186) (-595) (-54) (-2) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_6 : cap68225BlkCheck (cap68225RBlks.getD 6 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-9048903132) 9233784018 (-40987677) (-426042) (-361) 146 (-3) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_7 : cap68225BlkCheck (cap68225RBlks.getD 7 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-3231833302) 3471988295 3975594 164904 5376 (-139) 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_8 : cap68225BlkCheck (cap68225RBlks.getD 8 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-4554874365) 14526754345 148500863 701468 (-20133) 351 (-8) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_9 : cap68225BlkCheck (cap68225RBlks.getD 9 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 9062727397 1365786134 36357642 (-672491) 8053 (-255) 14 (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_10 : cap68225BlkCheck (cap68225RBlks.getD 10 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 234940687279 (-32006651188) (-246047907) (-188333) (-4210) 623 (-11) (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_11 : cap68225BlkCheck (cap68225RBlks.getD 11 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 171594445996 (-23145119865) (-146042233) 1630662 (-23879) (-278) 31 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_12 : cap68225BlkCheck (cap68225RBlks.getD 12 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 764941734162 (-79873553270) (-188539707) 1424948 46483 (-1380) (-59) (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_13 : cap68225BlkCheck (cap68225RBlks.getD 13 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 4251668396912 (-195301479817) 901709598 (-7932815) (-71626) 120 5 (-2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_14 : cap68225BlkCheck (cap68225RBlks.getD 14 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 2157449123449 (-37632939153) 316340394 1868130 (-23850) (-1140) (-35) (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_15 : cap68225BlkCheck (cap68225RBlks.getD 15 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 17504262670210 69104867089 (-547408232) 10699558 170634 1852 (-35) (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_16 : cap68225BlkCheck (cap68225RBlks.getD 16 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 7717776016313 99167615035 (-649789308) (-5019518) (-115333) (-3035) 40 6
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_17 : cap68225BlkCheck (cap68225RBlks.getD 17 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 53653512860563 753479422064 (-1423390998) (-10488730) 169916 5009 (-94) 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_18 : cap68225BlkCheck (cap68225RBlks.getD 18 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 21139272221432 248797229271 538298430 9375766 74345 (-5461) 193 (-8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_19 : cap68225BlkCheck (cap68225RBlks.getD 19 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 130058936457455 875855880513 3995287562 4769284 (-423465) 8319 (-128) (-3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_20 : cap68225BlkCheck (cap68225RBlks.getD 20 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 46615936168691 114601571198 400660666 (-13074604) 223587 (-6829) 269 (-7)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_21 : cap68225BlkCheck (cap68225RBlks.getD 21 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 259761084379485 (-301832798439) (-3476008299) 4841175 (-173327) 8533 (-125) 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_22 : cap68225BlkCheck (cap68225RBlks.getD 22 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 85986351848097 (-284655403746) (-1339580854) 13000707 (-123278) (-5163) 151 13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_23 : cap68225BlkCheck (cap68225RBlks.getD 23 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 400253499310856 (-1659733735019) (-1650247548) (-5421286) 500621 2164 (-154) (-5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_24 : cap68225BlkCheck (cap68225RBlks.getD 24 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 602467699750381 (-2531435266013) 2845372207 (-16686409) (-336202) (-5718) (-109) (-2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_25 : cap68225BlkCheck (cap68225RBlks.getD 25 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 63019274088154 (-251636310811) 282668184 717685 8907 450 28 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_26 : cap68225BlkCheck (cap68225RBlks.getD 26 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 805503557947601 (-3095125835824) 3498839598 8971623 118850 2942 40 (-3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_27 : cap68225BlkCheck (cap68225RBlks.getD 27 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 230502121835352 (-872390572906) 1219734684 4224411 49149 816 (-12) (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_28 : cap68225BlkCheck (cap68225RBlks.getD 28 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 1032589401304922 (-4018768671231) 6873295476 52885315 7889 (-16015) 447 (-16)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_29 : cap68225BlkCheck (cap68225RBlks.getD 29 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 284147362161105 (-1169006466670) 1141854652 1275956 (-722756) 10055 (-60) (-2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_30 : cap68225BlkCheck (cap68225RBlks.getD 30 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 1227460834819795 (-5480851072438) (-25990690153) (-314710638) 3673137 (-69653) 2240 (-35)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_31 : cap68225BlkCheck (cap68225RBlks.getD 31 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 326853418951272 (-1479936565823) (-19353599091) (-1635418) 1335244 (-6137) (-2568) 192
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_32 : cap68225BlkCheck (cap68225RBlks.getD 32 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 1366177645847723 (-2877935130178) (-55071710944) 1061623020 (-12137732) (-62382) 5862 222
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_33 : cap68225BlkCheck (cap68225RBlks.getD 33 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 262936112098991 1008514856287 18006389680 (-60033068) 6818312 (-155030) (-8488) (-124)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_34 : cap68225BlkCheck (cap68225RBlks.getD 34 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 1410470460182800 28600785695018 313971125121 (-2591999841) (-10105062) 449754 12123 119
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_35 : cap68225BlkCheck (cap68225RBlks.getD 35 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 97196932204879 4148843181797 23090420956 27715646 (-6446722) (-193775) (-7218) (-392)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_36 : cap68225BlkCheck (cap68225RBlks.getD 36 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 1304721052674029 97692644416608 (-157683769707) 5209539633 59847521 1141778 30784 30
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_37 : cap68225BlkCheck (cap68225RBlks.getD 37 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 1100823430701188 139584367503289 (-808077588230) (-6471583258) (-108815570) (-2500378) 2896 1570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_38 : cap68225BlkCheck (cap68225RBlks.getD 38 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 968551872754421 102602475473022 220371150533 459123878 143105803 2414805 (-115580) 2178
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_39 : cap68225BlkCheck (cap68225RBlks.getD 39 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 915793157488770 (-6240644898131) 1287380975994 11475615883 (-115253892) (-1879688) 123812 (-4999)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_40 : cap68225BlkCheck (cap68225RBlks.getD 40 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 894379944970908 (-129609162136753) 573005866760 (-10190666766) (-31537637) 2460536 (-46140) (-2428)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_41 : cap68225BlkCheck (cap68225RBlks.getD 41 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 853170270763975 (-213728841964452) (-871340775233) (-9762979730) 231679815 (-4682876) (-3610) 9217
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_42 : cap68225BlkCheck (cap68225RBlks.getD 42 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 770112432849298 (-238503782281108) (-1358414556062) 10502162525 (-222966220) 6906595 (-23659) (-11245)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_43 : cap68225BlkCheck (cap68225RBlks.getD 43 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 654096779603989 (-214203849197987) (-723958082957) 11172644360 (-79834422) (-5389572) 118400 11167
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_44 : cap68225BlkCheck (cap68225RBlks.getD 44 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 526902168800828 (-163867180327647) 180466838988 (-2704503069) 208994653 (-934739) (-206106) (-9776)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_45 : cap68225BlkCheck (cap68225RBlks.getD 45 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 407397509259544 (-108537105468925) 694374773272 (-9540726763) 66489611 5062238 162508 5550
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_46 : cap68225BlkCheck (cap68225RBlks.getD 46 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 307132083472751 (-61580293896694) 726003834664 (-5877840477) (-121114288) (-782178) 24854 1482
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_47 : cap68225BlkCheck (cap68225RBlks.getD 47 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 229601679649194 (-28124127356850) 495900045349 294627086 (-99963480) (-3339627) (-130721) (-6221)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_48 : cap68225BlkCheck (cap68225RBlks.getD 48 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 172390585629631 (-7638094603413) 228577801286 3500793638 4561503 (-349372) 9933 3122
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_49 : cap68225BlkCheck (cap68225RBlks.getD 49 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 131444441266702 2857668859058 37607765201 3480898445 56703366 1713468 78283 2913
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_50 : cap68225BlkCheck (cap68225RBlks.getD 50 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 102082719026689 6820672557991 (-59311079156) 2061300447 46469198 1194615 16397 (-2003)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_51 : cap68225BlkCheck (cap68225RBlks.getD 51 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 80790276518948 7125830531623 (-87951707492) 698020538 16661366 19112 (-32024) (-1865)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_52 : cap68225BlkCheck (cap68225RBlks.getD 52 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 44812883217768 4045389906381 (-55794811578) (-10523677) (-1330687) (-334871) (-20158) 42
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_53 : cap68225BlkCheck (cap68225RBlks.getD 53 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 19861087419152 1703216236546 (-24666633540) (-82368283) (-2670613) (-185906) (-6258) 272
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_54 : cap68225BlkCheck (cap68225RBlks.getD 54 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 8078524020359 665677082464 (-9864447577) (-44852351) (-1374631) (-76893) (-1863) 140
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_55 : cap68225BlkCheck (cap68225RBlks.getD 55 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-37454402290) (-2747572155) 42955803 278769 7925 320 2 (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_56 : cap68225BlkCheck (cap68225RBlks.getD 56 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-35980619805) (-1870498309) 34383129 315254 7904 177 (-6) (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_57 : cap68225BlkCheck (cap68225RBlks.getD 57 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-29215448767) (-742054912) 21216476 229829 4827 27 (-7) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_58 : cap68225BlkCheck (cap68225RBlks.getD 58 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-23691473490) 44458874 12284174 141831 2309 (-33) (-4) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_59 : cap68225BlkCheck (cap68225RBlks.getD 59 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-18999215718) 532420768 6653936 77567 864 (-38) (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_60 : cap68225BlkCheck (cap68225RBlks.getD 60 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-15204323451) 793421813 3362344 39109 239 (-25) 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_61 : cap68225BlkCheck (cap68225RBlks.getD 61 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-12015679625) 890465576 1480501 18274 39 (-13) 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_62 : cap68225BlkCheck (cap68225RBlks.getD 62 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-9371046880) 878516879 442849 7826 6 (-5) 0 (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_63 : cap68225BlkCheck (cap68225RBlks.getD 63 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-7276205159) 809821264 (-109627) 2730 12 (-2) 0 (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_64 : cap68225BlkCheck (cap68225RBlks.getD 64 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-5542004192) 703768053 (-386619) 121 16 (-1) 0 (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_65 : cap68225BlkCheck (cap68225RBlks.getD 65 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-4156668717) 586005591 (-500300) (-1261) 13 0 (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_66 : cap68225BlkCheck (cap68225RBlks.getD 66 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-3065321347) 470437723 (-517551) (-1968) 8 0 (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_67 : cap68225BlkCheck (cap68225RBlks.getD 67 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-2216998064) 365024232 (-478939) (-2235) 3 0 (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_68 : cap68225BlkCheck (cap68225RBlks.getD 68 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-1554256520) 271445718 (-407128) (-2172) 1 0 (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_69 : cap68225BlkCheck (cap68225RBlks.getD 69 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-1048990799) 192543007 (-321066) (-1885) 1 0 (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_70 : cap68225BlkCheck (cap68225RBlks.getD 70 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-680549385) 130306193 (-236822) (-1491) 1 0 (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_71 : cap68225BlkCheck (cap68225RBlks.getD 71 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-408707270) 81125155 (-158251) (-1050) 2 0 (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_72 : cap68225BlkCheck (cap68225RBlks.getD 72 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-225047110) 46060021 (-95249) (-657) 2 0 (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_73 : cap68225BlkCheck (cap68225RBlks.getD 73 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-103854327) 21816988 (-47345) (-336) 1 0 (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_74 : cap68225BlkCheck (cap68225RBlks.getD 74 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-34728524) 7455880 (-16827) (-122) 0 0 (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_75 : cap68225BlkCheck (cap68225RBlks.getD 75 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ (-4632496) 1011471 (-2352) (-18) 0 0 (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_76 : cap68225BlkCheck (cap68225RBlks.getD 76 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 0 0 0 0 0 0 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_77 : cap68225BlkCheck (cap68225RBlks.getD 77 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 0 0 0 0 0 0 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_78 : cap68225BlkCheck (cap68225RBlks.getD 78 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 0 0 0 0 0 0 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap68225RBlk_chk_79 : cap68225BlkCheck (cap68225RBlks.getD 79 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ 0 0 0 0 0 0 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma cap68225RBlks_all_chk : ∀ blk ∈ cap68225RBlks, cap68225BlkCheck blk = true := by
  intro blk hblk
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hblk
  have hlen : cap68225RBlks.length = 80 := by decide
  have hk' : k < 80 := by omega
  have hget : cap68225RBlks[k]'hk = cap68225RBlks.getD k cap68225RBlkDef := by
    rw [List.getD_eq_getElem _ _ hk]
  rw [hget]
  match k, hk' with
  | 0, _ => exact cap68225RBlk_chk_0
  | 1, _ => exact cap68225RBlk_chk_1
  | 2, _ => exact cap68225RBlk_chk_2
  | 3, _ => exact cap68225RBlk_chk_3
  | 4, _ => exact cap68225RBlk_chk_4
  | 5, _ => exact cap68225RBlk_chk_5
  | 6, _ => exact cap68225RBlk_chk_6
  | 7, _ => exact cap68225RBlk_chk_7
  | 8, _ => exact cap68225RBlk_chk_8
  | 9, _ => exact cap68225RBlk_chk_9
  | 10, _ => exact cap68225RBlk_chk_10
  | 11, _ => exact cap68225RBlk_chk_11
  | 12, _ => exact cap68225RBlk_chk_12
  | 13, _ => exact cap68225RBlk_chk_13
  | 14, _ => exact cap68225RBlk_chk_14
  | 15, _ => exact cap68225RBlk_chk_15
  | 16, _ => exact cap68225RBlk_chk_16
  | 17, _ => exact cap68225RBlk_chk_17
  | 18, _ => exact cap68225RBlk_chk_18
  | 19, _ => exact cap68225RBlk_chk_19
  | 20, _ => exact cap68225RBlk_chk_20
  | 21, _ => exact cap68225RBlk_chk_21
  | 22, _ => exact cap68225RBlk_chk_22
  | 23, _ => exact cap68225RBlk_chk_23
  | 24, _ => exact cap68225RBlk_chk_24
  | 25, _ => exact cap68225RBlk_chk_25
  | 26, _ => exact cap68225RBlk_chk_26
  | 27, _ => exact cap68225RBlk_chk_27
  | 28, _ => exact cap68225RBlk_chk_28
  | 29, _ => exact cap68225RBlk_chk_29
  | 30, _ => exact cap68225RBlk_chk_30
  | 31, _ => exact cap68225RBlk_chk_31
  | 32, _ => exact cap68225RBlk_chk_32
  | 33, _ => exact cap68225RBlk_chk_33
  | 34, _ => exact cap68225RBlk_chk_34
  | 35, _ => exact cap68225RBlk_chk_35
  | 36, _ => exact cap68225RBlk_chk_36
  | 37, _ => exact cap68225RBlk_chk_37
  | 38, _ => exact cap68225RBlk_chk_38
  | 39, _ => exact cap68225RBlk_chk_39
  | 40, _ => exact cap68225RBlk_chk_40
  | 41, _ => exact cap68225RBlk_chk_41
  | 42, _ => exact cap68225RBlk_chk_42
  | 43, _ => exact cap68225RBlk_chk_43
  | 44, _ => exact cap68225RBlk_chk_44
  | 45, _ => exact cap68225RBlk_chk_45
  | 46, _ => exact cap68225RBlk_chk_46
  | 47, _ => exact cap68225RBlk_chk_47
  | 48, _ => exact cap68225RBlk_chk_48
  | 49, _ => exact cap68225RBlk_chk_49
  | 50, _ => exact cap68225RBlk_chk_50
  | 51, _ => exact cap68225RBlk_chk_51
  | 52, _ => exact cap68225RBlk_chk_52
  | 53, _ => exact cap68225RBlk_chk_53
  | 54, _ => exact cap68225RBlk_chk_54
  | 55, _ => exact cap68225RBlk_chk_55
  | 56, _ => exact cap68225RBlk_chk_56
  | 57, _ => exact cap68225RBlk_chk_57
  | 58, _ => exact cap68225RBlk_chk_58
  | 59, _ => exact cap68225RBlk_chk_59
  | 60, _ => exact cap68225RBlk_chk_60
  | 61, _ => exact cap68225RBlk_chk_61
  | 62, _ => exact cap68225RBlk_chk_62
  | 63, _ => exact cap68225RBlk_chk_63
  | 64, _ => exact cap68225RBlk_chk_64
  | 65, _ => exact cap68225RBlk_chk_65
  | 66, _ => exact cap68225RBlk_chk_66
  | 67, _ => exact cap68225RBlk_chk_67
  | 68, _ => exact cap68225RBlk_chk_68
  | 69, _ => exact cap68225RBlk_chk_69
  | 70, _ => exact cap68225RBlk_chk_70
  | 71, _ => exact cap68225RBlk_chk_71
  | 72, _ => exact cap68225RBlk_chk_72
  | 73, _ => exact cap68225RBlk_chk_73
  | 74, _ => exact cap68225RBlk_chk_74
  | 75, _ => exact cap68225RBlk_chk_75
  | 76, _ => exact cap68225RBlk_chk_76
  | 77, _ => exact cap68225RBlk_chk_77
  | 78, _ => exact cap68225RBlk_chk_78
  | 79, _ => exact cap68225RBlk_chk_79
  | _ + 80, h => omega

end PrimeGap186PhysicalIntegralBounds
