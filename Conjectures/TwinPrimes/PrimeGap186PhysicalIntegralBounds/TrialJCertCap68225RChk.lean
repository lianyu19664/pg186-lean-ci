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

private abbrev C68225 (k j : ℕ) (q : ℤ) : Bool := cap68225ChunkOk (cap68225RBlks.getD k cap68225RBlkDef) j q

private lemma h0_0 : C68225 0 0 359276419 = true := by decide +kernel
private lemma h0_1 : C68225 0 1 (-358538506) = true := by decide +kernel
private lemma h0_2 : C68225 0 2 (-745227) = true := by decide +kernel
private lemma h0_3 : C68225 0 3 7207 = true := by decide +kernel
private lemma h0_4 : C68225 0 4 (-75) = true := by decide +kernel
private lemma h0_5 : C68225 0 5 (-1) = true := by decide +kernel
private lemma h0_6 : C68225 0 6 0 = true := by decide +kernel
private lemma h0_7 : C68225 0 7 0 = true := by decide +kernel
private lemma cap68225RBlk_chk_0 : cap68225BlkCheck (cap68225RBlks.getD 0 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h0_0 h0_1 h0_2 h0_3 h0_4 h0_5 h0_6 h0_7 (by decide +kernel)
private lemma h1_0 : C68225 1 0 (-3145786) = true := by decide +kernel
private lemma h1_1 : C68225 1 1 3058718 = true := by decide +kernel
private lemma h1_2 : C68225 1 2 85826 = true := by decide +kernel
private lemma h1_3 : C68225 1 3 1148 = true := by decide +kernel
private lemma h1_4 : C68225 1 4 35 = true := by decide +kernel
private lemma h1_5 : C68225 1 5 (-2) = true := by decide +kernel
private lemma h1_6 : C68225 1 6 (-1) = true := by decide +kernel
private lemma h1_7 : C68225 1 7 0 = true := by decide +kernel
private lemma cap68225RBlk_chk_1 : cap68225BlkCheck (cap68225RBlks.getD 1 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h1_0 h1_1 h1_2 h1_3 h1_4 h1_5 h1_6 h1_7 (by decide +kernel)
private lemma h2_0 : C68225 2 0 (-664716910) = true := by decide +kernel
private lemma h2_1 : C68225 2 1 660704886 = true := by decide +kernel
private lemma h2_2 : C68225 2 2 4047858 = true := by decide +kernel
private lemma h2_3 : C68225 2 3 (-36208) = true := by decide +kernel
private lemma h2_4 : C68225 2 4 (-9) = true := by decide +kernel
private lemma h2_5 : C68225 2 5 7 = true := by decide +kernel
private lemma h2_6 : C68225 2 6 0 = true := by decide +kernel
private lemma h2_7 : C68225 2 7 0 = true := by decide +kernel
private lemma cap68225RBlk_chk_2 : cap68225BlkCheck (cap68225RBlks.getD 2 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h2_0 h2_1 h2_2 h2_3 h2_4 h2_5 h2_6 h2_7 (by decide +kernel)
private lemma h3_0 : C68225 3 0 (-388327231) = true := by decide +kernel
private lemma h3_1 : C68225 3 1 386253472 = true := by decide +kernel
private lemma h3_2 : C68225 3 2 2080327 = true := by decide +kernel
private lemma h3_3 : C68225 3 3 (-6145) = true := by decide +kernel
private lemma h3_4 : C68225 3 4 (-471) = true := by decide +kernel
private lemma h3_5 : C68225 3 5 (-15) = true := by decide +kernel
private lemma h3_6 : C68225 3 6 (-1) = true := by decide +kernel
private lemma h3_7 : C68225 3 7 (-1) = true := by decide +kernel
private lemma cap68225RBlk_chk_3 : cap68225BlkCheck (cap68225RBlks.getD 3 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h3_0 h3_1 h3_2 h3_3 h3_4 h3_5 h3_6 h3_7 (by decide +kernel)
private lemma h4_0 : C68225 4 0 (-3038197786) = true := by decide +kernel
private lemma h4_1 : C68225 4 1 3038374754 = true := by decide +kernel
private lemma h4_2 : C68225 4 2 (-102579) = true := by decide +kernel
private lemma h4_3 : C68225 4 3 150061 = true := by decide +kernel
private lemma h4_4 : C68225 4 4 2323 = true := by decide +kernel
private lemma h4_5 : C68225 4 5 44 = true := by decide +kernel
private lemma h4_6 : C68225 4 6 0 = true := by decide +kernel
private lemma h4_7 : C68225 4 7 (-1) = true := by decide +kernel
private lemma cap68225RBlk_chk_4 : cap68225BlkCheck (cap68225RBlks.getD 4 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h4_0 h4_1 h4_2 h4_3 h4_4 h4_5 h4_6 h4_7 (by decide +kernel)
private lemma h5_0 : C68225 5 0 (-1315874414) = true := by decide +kernel
private lemma h5_1 : C68225 5 1 1323423020 = true := by decide +kernel
private lemma h5_2 : C68225 5 2 (-6702211) = true := by decide +kernel
private lemma h5_3 : C68225 5 3 (-10186) = true := by decide +kernel
private lemma h5_4 : C68225 5 4 (-595) = true := by decide +kernel
private lemma h5_5 : C68225 5 5 (-54) = true := by decide +kernel
private lemma h5_6 : C68225 5 6 (-2) = true := by decide +kernel
private lemma h5_7 : C68225 5 7 0 = true := by decide +kernel
private lemma cap68225RBlk_chk_5 : cap68225BlkCheck (cap68225RBlks.getD 5 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h5_0 h5_1 h5_2 h5_3 h5_4 h5_5 h5_6 h5_7 (by decide +kernel)
private lemma h6_0 : C68225 6 0 (-9048903132) = true := by decide +kernel
private lemma h6_1 : C68225 6 1 9233784018 = true := by decide +kernel
private lemma h6_2 : C68225 6 2 (-40987677) = true := by decide +kernel
private lemma h6_3 : C68225 6 3 (-426042) = true := by decide +kernel
private lemma h6_4 : C68225 6 4 (-361) = true := by decide +kernel
private lemma h6_5 : C68225 6 5 146 = true := by decide +kernel
private lemma h6_6 : C68225 6 6 (-3) = true := by decide +kernel
private lemma h6_7 : C68225 6 7 0 = true := by decide +kernel
private lemma cap68225RBlk_chk_6 : cap68225BlkCheck (cap68225RBlks.getD 6 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h6_0 h6_1 h6_2 h6_3 h6_4 h6_5 h6_6 h6_7 (by decide +kernel)
private lemma h7_0 : C68225 7 0 (-3231833302) = true := by decide +kernel
private lemma h7_1 : C68225 7 1 3471988295 = true := by decide +kernel
private lemma h7_2 : C68225 7 2 3975594 = true := by decide +kernel
private lemma h7_3 : C68225 7 3 164904 = true := by decide +kernel
private lemma h7_4 : C68225 7 4 5376 = true := by decide +kernel
private lemma h7_5 : C68225 7 5 (-139) = true := by decide +kernel
private lemma h7_6 : C68225 7 6 1 = true := by decide +kernel
private lemma h7_7 : C68225 7 7 0 = true := by decide +kernel
private lemma cap68225RBlk_chk_7 : cap68225BlkCheck (cap68225RBlks.getD 7 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h7_0 h7_1 h7_2 h7_3 h7_4 h7_5 h7_6 h7_7 (by decide +kernel)
private lemma h8_0 : C68225 8 0 (-4554874365) = true := by decide +kernel
private lemma h8_1 : C68225 8 1 14526754345 = true := by decide +kernel
private lemma h8_2 : C68225 8 2 148500863 = true := by decide +kernel
private lemma h8_3 : C68225 8 3 701468 = true := by decide +kernel
private lemma h8_4 : C68225 8 4 (-20133) = true := by decide +kernel
private lemma h8_5 : C68225 8 5 351 = true := by decide +kernel
private lemma h8_6 : C68225 8 6 (-8) = true := by decide +kernel
private lemma h8_7 : C68225 8 7 0 = true := by decide +kernel
private lemma cap68225RBlk_chk_8 : cap68225BlkCheck (cap68225RBlks.getD 8 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h8_0 h8_1 h8_2 h8_3 h8_4 h8_5 h8_6 h8_7 (by decide +kernel)
private lemma h9_0 : C68225 9 0 9062727397 = true := by decide +kernel
private lemma h9_1 : C68225 9 1 1365786134 = true := by decide +kernel
private lemma h9_2 : C68225 9 2 36357642 = true := by decide +kernel
private lemma h9_3 : C68225 9 3 (-672491) = true := by decide +kernel
private lemma h9_4 : C68225 9 4 8053 = true := by decide +kernel
private lemma h9_5 : C68225 9 5 (-255) = true := by decide +kernel
private lemma h9_6 : C68225 9 6 14 = true := by decide +kernel
private lemma h9_7 : C68225 9 7 (-1) = true := by decide +kernel
private lemma cap68225RBlk_chk_9 : cap68225BlkCheck (cap68225RBlks.getD 9 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h9_0 h9_1 h9_2 h9_3 h9_4 h9_5 h9_6 h9_7 (by decide +kernel)
private lemma h10_0 : C68225 10 0 234940687279 = true := by decide +kernel
private lemma h10_1 : C68225 10 1 (-32006651188) = true := by decide +kernel
private lemma h10_2 : C68225 10 2 (-246047907) = true := by decide +kernel
private lemma h10_3 : C68225 10 3 (-188333) = true := by decide +kernel
private lemma h10_4 : C68225 10 4 (-4210) = true := by decide +kernel
private lemma h10_5 : C68225 10 5 623 = true := by decide +kernel
private lemma h10_6 : C68225 10 6 (-11) = true := by decide +kernel
private lemma h10_7 : C68225 10 7 (-1) = true := by decide +kernel
private lemma cap68225RBlk_chk_10 : cap68225BlkCheck (cap68225RBlks.getD 10 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h10_0 h10_1 h10_2 h10_3 h10_4 h10_5 h10_6 h10_7 (by decide +kernel)
private lemma h11_0 : C68225 11 0 171594445996 = true := by decide +kernel
private lemma h11_1 : C68225 11 1 (-23145119865) = true := by decide +kernel
private lemma h11_2 : C68225 11 2 (-146042233) = true := by decide +kernel
private lemma h11_3 : C68225 11 3 1630662 = true := by decide +kernel
private lemma h11_4 : C68225 11 4 (-23879) = true := by decide +kernel
private lemma h11_5 : C68225 11 5 (-278) = true := by decide +kernel
private lemma h11_6 : C68225 11 6 31 = true := by decide +kernel
private lemma h11_7 : C68225 11 7 1 = true := by decide +kernel
private lemma cap68225RBlk_chk_11 : cap68225BlkCheck (cap68225RBlks.getD 11 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h11_0 h11_1 h11_2 h11_3 h11_4 h11_5 h11_6 h11_7 (by decide +kernel)
private lemma h12_0 : C68225 12 0 764941734162 = true := by decide +kernel
private lemma h12_1 : C68225 12 1 (-79873553270) = true := by decide +kernel
private lemma h12_2 : C68225 12 2 (-188539707) = true := by decide +kernel
private lemma h12_3 : C68225 12 3 1424948 = true := by decide +kernel
private lemma h12_4 : C68225 12 4 46483 = true := by decide +kernel
private lemma h12_5 : C68225 12 5 (-1380) = true := by decide +kernel
private lemma h12_6 : C68225 12 6 (-59) = true := by decide +kernel
private lemma h12_7 : C68225 12 7 (-1) = true := by decide +kernel
private lemma cap68225RBlk_chk_12 : cap68225BlkCheck (cap68225RBlks.getD 12 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h12_0 h12_1 h12_2 h12_3 h12_4 h12_5 h12_6 h12_7 (by decide +kernel)
private lemma h13_0 : C68225 13 0 4251668396912 = true := by decide +kernel
private lemma h13_1 : C68225 13 1 (-195301479817) = true := by decide +kernel
private lemma h13_2 : C68225 13 2 901709598 = true := by decide +kernel
private lemma h13_3 : C68225 13 3 (-7932815) = true := by decide +kernel
private lemma h13_4 : C68225 13 4 (-71626) = true := by decide +kernel
private lemma h13_5 : C68225 13 5 120 = true := by decide +kernel
private lemma h13_6 : C68225 13 6 5 = true := by decide +kernel
private lemma h13_7 : C68225 13 7 (-2) = true := by decide +kernel
private lemma cap68225RBlk_chk_13 : cap68225BlkCheck (cap68225RBlks.getD 13 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h13_0 h13_1 h13_2 h13_3 h13_4 h13_5 h13_6 h13_7 (by decide +kernel)
private lemma h14_0 : C68225 14 0 2157449123449 = true := by decide +kernel
private lemma h14_1 : C68225 14 1 (-37632939153) = true := by decide +kernel
private lemma h14_2 : C68225 14 2 316340394 = true := by decide +kernel
private lemma h14_3 : C68225 14 3 1868130 = true := by decide +kernel
private lemma h14_4 : C68225 14 4 (-23850) = true := by decide +kernel
private lemma h14_5 : C68225 14 5 (-1140) = true := by decide +kernel
private lemma h14_6 : C68225 14 6 (-35) = true := by decide +kernel
private lemma h14_7 : C68225 14 7 (-1) = true := by decide +kernel
private lemma cap68225RBlk_chk_14 : cap68225BlkCheck (cap68225RBlks.getD 14 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h14_0 h14_1 h14_2 h14_3 h14_4 h14_5 h14_6 h14_7 (by decide +kernel)
private lemma h15_0 : C68225 15 0 17504262670210 = true := by decide +kernel
private lemma h15_1 : C68225 15 1 69104867089 = true := by decide +kernel
private lemma h15_2 : C68225 15 2 (-547408232) = true := by decide +kernel
private lemma h15_3 : C68225 15 3 10699558 = true := by decide +kernel
private lemma h15_4 : C68225 15 4 170634 = true := by decide +kernel
private lemma h15_5 : C68225 15 5 1852 = true := by decide +kernel
private lemma h15_6 : C68225 15 6 (-35) = true := by decide +kernel
private lemma h15_7 : C68225 15 7 (-1) = true := by decide +kernel
private lemma cap68225RBlk_chk_15 : cap68225BlkCheck (cap68225RBlks.getD 15 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h15_0 h15_1 h15_2 h15_3 h15_4 h15_5 h15_6 h15_7 (by decide +kernel)
private lemma h16_0 : C68225 16 0 7717776016313 = true := by decide +kernel
private lemma h16_1 : C68225 16 1 99167615035 = true := by decide +kernel
private lemma h16_2 : C68225 16 2 (-649789308) = true := by decide +kernel
private lemma h16_3 : C68225 16 3 (-5019518) = true := by decide +kernel
private lemma h16_4 : C68225 16 4 (-115333) = true := by decide +kernel
private lemma h16_5 : C68225 16 5 (-3035) = true := by decide +kernel
private lemma h16_6 : C68225 16 6 40 = true := by decide +kernel
private lemma h16_7 : C68225 16 7 6 = true := by decide +kernel
private lemma cap68225RBlk_chk_16 : cap68225BlkCheck (cap68225RBlks.getD 16 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h16_0 h16_1 h16_2 h16_3 h16_4 h16_5 h16_6 h16_7 (by decide +kernel)
private lemma h17_0 : C68225 17 0 53653512860563 = true := by decide +kernel
private lemma h17_1 : C68225 17 1 753479422064 = true := by decide +kernel
private lemma h17_2 : C68225 17 2 (-1423390998) = true := by decide +kernel
private lemma h17_3 : C68225 17 3 (-10488730) = true := by decide +kernel
private lemma h17_4 : C68225 17 4 169916 = true := by decide +kernel
private lemma h17_5 : C68225 17 5 5009 = true := by decide +kernel
private lemma h17_6 : C68225 17 6 (-94) = true := by decide +kernel
private lemma h17_7 : C68225 17 7 2 = true := by decide +kernel
private lemma cap68225RBlk_chk_17 : cap68225BlkCheck (cap68225RBlks.getD 17 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h17_0 h17_1 h17_2 h17_3 h17_4 h17_5 h17_6 h17_7 (by decide +kernel)
private lemma h18_0 : C68225 18 0 21139272221432 = true := by decide +kernel
private lemma h18_1 : C68225 18 1 248797229271 = true := by decide +kernel
private lemma h18_2 : C68225 18 2 538298430 = true := by decide +kernel
private lemma h18_3 : C68225 18 3 9375766 = true := by decide +kernel
private lemma h18_4 : C68225 18 4 74345 = true := by decide +kernel
private lemma h18_5 : C68225 18 5 (-5461) = true := by decide +kernel
private lemma h18_6 : C68225 18 6 193 = true := by decide +kernel
private lemma h18_7 : C68225 18 7 (-8) = true := by decide +kernel
private lemma cap68225RBlk_chk_18 : cap68225BlkCheck (cap68225RBlks.getD 18 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h18_0 h18_1 h18_2 h18_3 h18_4 h18_5 h18_6 h18_7 (by decide +kernel)
private lemma h19_0 : C68225 19 0 130058936457455 = true := by decide +kernel
private lemma h19_1 : C68225 19 1 875855880513 = true := by decide +kernel
private lemma h19_2 : C68225 19 2 3995287562 = true := by decide +kernel
private lemma h19_3 : C68225 19 3 4769284 = true := by decide +kernel
private lemma h19_4 : C68225 19 4 (-423465) = true := by decide +kernel
private lemma h19_5 : C68225 19 5 8319 = true := by decide +kernel
private lemma h19_6 : C68225 19 6 (-128) = true := by decide +kernel
private lemma h19_7 : C68225 19 7 (-3) = true := by decide +kernel
private lemma cap68225RBlk_chk_19 : cap68225BlkCheck (cap68225RBlks.getD 19 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h19_0 h19_1 h19_2 h19_3 h19_4 h19_5 h19_6 h19_7 (by decide +kernel)
private lemma h20_0 : C68225 20 0 46615936168691 = true := by decide +kernel
private lemma h20_1 : C68225 20 1 114601571198 = true := by decide +kernel
private lemma h20_2 : C68225 20 2 400660666 = true := by decide +kernel
private lemma h20_3 : C68225 20 3 (-13074604) = true := by decide +kernel
private lemma h20_4 : C68225 20 4 223587 = true := by decide +kernel
private lemma h20_5 : C68225 20 5 (-6829) = true := by decide +kernel
private lemma h20_6 : C68225 20 6 269 = true := by decide +kernel
private lemma h20_7 : C68225 20 7 (-7) = true := by decide +kernel
private lemma cap68225RBlk_chk_20 : cap68225BlkCheck (cap68225RBlks.getD 20 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h20_0 h20_1 h20_2 h20_3 h20_4 h20_5 h20_6 h20_7 (by decide +kernel)
private lemma h21_0 : C68225 21 0 259761084379485 = true := by decide +kernel
private lemma h21_1 : C68225 21 1 (-301832798439) = true := by decide +kernel
private lemma h21_2 : C68225 21 2 (-3476008299) = true := by decide +kernel
private lemma h21_3 : C68225 21 3 4841175 = true := by decide +kernel
private lemma h21_4 : C68225 21 4 (-173327) = true := by decide +kernel
private lemma h21_5 : C68225 21 5 8533 = true := by decide +kernel
private lemma h21_6 : C68225 21 6 (-125) = true := by decide +kernel
private lemma h21_7 : C68225 21 7 1 = true := by decide +kernel
private lemma cap68225RBlk_chk_21 : cap68225BlkCheck (cap68225RBlks.getD 21 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h21_0 h21_1 h21_2 h21_3 h21_4 h21_5 h21_6 h21_7 (by decide +kernel)
private lemma h22_0 : C68225 22 0 85986351848097 = true := by decide +kernel
private lemma h22_1 : C68225 22 1 (-284655403746) = true := by decide +kernel
private lemma h22_2 : C68225 22 2 (-1339580854) = true := by decide +kernel
private lemma h22_3 : C68225 22 3 13000707 = true := by decide +kernel
private lemma h22_4 : C68225 22 4 (-123278) = true := by decide +kernel
private lemma h22_5 : C68225 22 5 (-5163) = true := by decide +kernel
private lemma h22_6 : C68225 22 6 151 = true := by decide +kernel
private lemma h22_7 : C68225 22 7 13 = true := by decide +kernel
private lemma cap68225RBlk_chk_22 : cap68225BlkCheck (cap68225RBlks.getD 22 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h22_0 h22_1 h22_2 h22_3 h22_4 h22_5 h22_6 h22_7 (by decide +kernel)
private lemma h23_0 : C68225 23 0 400253499310856 = true := by decide +kernel
private lemma h23_1 : C68225 23 1 (-1659733735019) = true := by decide +kernel
private lemma h23_2 : C68225 23 2 (-1650247548) = true := by decide +kernel
private lemma h23_3 : C68225 23 3 (-5421286) = true := by decide +kernel
private lemma h23_4 : C68225 23 4 500621 = true := by decide +kernel
private lemma h23_5 : C68225 23 5 2164 = true := by decide +kernel
private lemma h23_6 : C68225 23 6 (-154) = true := by decide +kernel
private lemma h23_7 : C68225 23 7 (-5) = true := by decide +kernel
private lemma cap68225RBlk_chk_23 : cap68225BlkCheck (cap68225RBlks.getD 23 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h23_0 h23_1 h23_2 h23_3 h23_4 h23_5 h23_6 h23_7 (by decide +kernel)
private lemma h24_0 : C68225 24 0 602467699750381 = true := by decide +kernel
private lemma h24_1 : C68225 24 1 (-2531435266013) = true := by decide +kernel
private lemma h24_2 : C68225 24 2 2845372207 = true := by decide +kernel
private lemma h24_3 : C68225 24 3 (-16686409) = true := by decide +kernel
private lemma h24_4 : C68225 24 4 (-336202) = true := by decide +kernel
private lemma h24_5 : C68225 24 5 (-5718) = true := by decide +kernel
private lemma h24_6 : C68225 24 6 (-109) = true := by decide +kernel
private lemma h24_7 : C68225 24 7 (-2) = true := by decide +kernel
private lemma cap68225RBlk_chk_24 : cap68225BlkCheck (cap68225RBlks.getD 24 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h24_0 h24_1 h24_2 h24_3 h24_4 h24_5 h24_6 h24_7 (by decide +kernel)
private lemma h25_0 : C68225 25 0 63019274088154 = true := by decide +kernel
private lemma h25_1 : C68225 25 1 (-251636310811) = true := by decide +kernel
private lemma h25_2 : C68225 25 2 282668184 = true := by decide +kernel
private lemma h25_3 : C68225 25 3 717685 = true := by decide +kernel
private lemma h25_4 : C68225 25 4 8907 = true := by decide +kernel
private lemma h25_5 : C68225 25 5 450 = true := by decide +kernel
private lemma h25_6 : C68225 25 6 28 = true := by decide +kernel
private lemma h25_7 : C68225 25 7 1 = true := by decide +kernel
private lemma cap68225RBlk_chk_25 : cap68225BlkCheck (cap68225RBlks.getD 25 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h25_0 h25_1 h25_2 h25_3 h25_4 h25_5 h25_6 h25_7 (by decide +kernel)
private lemma h26_0 : C68225 26 0 805503557947601 = true := by decide +kernel
private lemma h26_1 : C68225 26 1 (-3095125835824) = true := by decide +kernel
private lemma h26_2 : C68225 26 2 3498839598 = true := by decide +kernel
private lemma h26_3 : C68225 26 3 8971623 = true := by decide +kernel
private lemma h26_4 : C68225 26 4 118850 = true := by decide +kernel
private lemma h26_5 : C68225 26 5 2942 = true := by decide +kernel
private lemma h26_6 : C68225 26 6 40 = true := by decide +kernel
private lemma h26_7 : C68225 26 7 (-3) = true := by decide +kernel
private lemma cap68225RBlk_chk_26 : cap68225BlkCheck (cap68225RBlks.getD 26 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h26_0 h26_1 h26_2 h26_3 h26_4 h26_5 h26_6 h26_7 (by decide +kernel)
private lemma h27_0 : C68225 27 0 230502121835352 = true := by decide +kernel
private lemma h27_1 : C68225 27 1 (-872390572906) = true := by decide +kernel
private lemma h27_2 : C68225 27 2 1219734684 = true := by decide +kernel
private lemma h27_3 : C68225 27 3 4224411 = true := by decide +kernel
private lemma h27_4 : C68225 27 4 49149 = true := by decide +kernel
private lemma h27_5 : C68225 27 5 816 = true := by decide +kernel
private lemma h27_6 : C68225 27 6 (-12) = true := by decide +kernel
private lemma h27_7 : C68225 27 7 (-1) = true := by decide +kernel
private lemma cap68225RBlk_chk_27 : cap68225BlkCheck (cap68225RBlks.getD 27 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h27_0 h27_1 h27_2 h27_3 h27_4 h27_5 h27_6 h27_7 (by decide +kernel)
private lemma h28_0 : C68225 28 0 1032589401304922 = true := by decide +kernel
private lemma h28_1 : C68225 28 1 (-4018768671231) = true := by decide +kernel
private lemma h28_2 : C68225 28 2 6873295476 = true := by decide +kernel
private lemma h28_3 : C68225 28 3 52885315 = true := by decide +kernel
private lemma h28_4 : C68225 28 4 7889 = true := by decide +kernel
private lemma h28_5 : C68225 28 5 (-16015) = true := by decide +kernel
private lemma h28_6 : C68225 28 6 447 = true := by decide +kernel
private lemma h28_7 : C68225 28 7 (-16) = true := by decide +kernel
private lemma cap68225RBlk_chk_28 : cap68225BlkCheck (cap68225RBlks.getD 28 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h28_0 h28_1 h28_2 h28_3 h28_4 h28_5 h28_6 h28_7 (by decide +kernel)
private lemma h29_0 : C68225 29 0 284147362161105 = true := by decide +kernel
private lemma h29_1 : C68225 29 1 (-1169006466670) = true := by decide +kernel
private lemma h29_2 : C68225 29 2 1141854652 = true := by decide +kernel
private lemma h29_3 : C68225 29 3 1275956 = true := by decide +kernel
private lemma h29_4 : C68225 29 4 (-722756) = true := by decide +kernel
private lemma h29_5 : C68225 29 5 10055 = true := by decide +kernel
private lemma h29_6 : C68225 29 6 (-60) = true := by decide +kernel
private lemma h29_7 : C68225 29 7 (-2) = true := by decide +kernel
private lemma cap68225RBlk_chk_29 : cap68225BlkCheck (cap68225RBlks.getD 29 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h29_0 h29_1 h29_2 h29_3 h29_4 h29_5 h29_6 h29_7 (by decide +kernel)
private lemma h30_0 : C68225 30 0 1227460834819795 = true := by decide +kernel
private lemma h30_1 : C68225 30 1 (-5480851072438) = true := by decide +kernel
private lemma h30_2 : C68225 30 2 (-25990690153) = true := by decide +kernel
private lemma h30_3 : C68225 30 3 (-314710638) = true := by decide +kernel
private lemma h30_4 : C68225 30 4 3673137 = true := by decide +kernel
private lemma h30_5 : C68225 30 5 (-69653) = true := by decide +kernel
private lemma h30_6 : C68225 30 6 2240 = true := by decide +kernel
private lemma h30_7 : C68225 30 7 (-35) = true := by decide +kernel
private lemma cap68225RBlk_chk_30 : cap68225BlkCheck (cap68225RBlks.getD 30 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h30_0 h30_1 h30_2 h30_3 h30_4 h30_5 h30_6 h30_7 (by decide +kernel)
private lemma h31_0 : C68225 31 0 326853418951272 = true := by decide +kernel
private lemma h31_1 : C68225 31 1 (-1479936565823) = true := by decide +kernel
private lemma h31_2 : C68225 31 2 (-19353599091) = true := by decide +kernel
private lemma h31_3 : C68225 31 3 (-1635418) = true := by decide +kernel
private lemma h31_4 : C68225 31 4 1335244 = true := by decide +kernel
private lemma h31_5 : C68225 31 5 (-6137) = true := by decide +kernel
private lemma h31_6 : C68225 31 6 (-2568) = true := by decide +kernel
private lemma h31_7 : C68225 31 7 192 = true := by decide +kernel
private lemma cap68225RBlk_chk_31 : cap68225BlkCheck (cap68225RBlks.getD 31 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h31_0 h31_1 h31_2 h31_3 h31_4 h31_5 h31_6 h31_7 (by decide +kernel)
private lemma h32_0 : C68225 32 0 1366177645847723 = true := by decide +kernel
private lemma h32_1 : C68225 32 1 (-2877935130178) = true := by decide +kernel
private lemma h32_2 : C68225 32 2 (-55071710944) = true := by decide +kernel
private lemma h32_3 : C68225 32 3 1061623020 = true := by decide +kernel
private lemma h32_4 : C68225 32 4 (-12137732) = true := by decide +kernel
private lemma h32_5 : C68225 32 5 (-62382) = true := by decide +kernel
private lemma h32_6 : C68225 32 6 5862 = true := by decide +kernel
private lemma h32_7 : C68225 32 7 222 = true := by decide +kernel
private lemma cap68225RBlk_chk_32 : cap68225BlkCheck (cap68225RBlks.getD 32 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h32_0 h32_1 h32_2 h32_3 h32_4 h32_5 h32_6 h32_7 (by decide +kernel)
private lemma h33_0 : C68225 33 0 262936112098991 = true := by decide +kernel
private lemma h33_1 : C68225 33 1 1008514856287 = true := by decide +kernel
private lemma h33_2 : C68225 33 2 18006389680 = true := by decide +kernel
private lemma h33_3 : C68225 33 3 (-60033068) = true := by decide +kernel
private lemma h33_4 : C68225 33 4 6818312 = true := by decide +kernel
private lemma h33_5 : C68225 33 5 (-155030) = true := by decide +kernel
private lemma h33_6 : C68225 33 6 (-8488) = true := by decide +kernel
private lemma h33_7 : C68225 33 7 (-124) = true := by decide +kernel
private lemma cap68225RBlk_chk_33 : cap68225BlkCheck (cap68225RBlks.getD 33 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h33_0 h33_1 h33_2 h33_3 h33_4 h33_5 h33_6 h33_7 (by decide +kernel)
private lemma h34_0 : C68225 34 0 1410470460182800 = true := by decide +kernel
private lemma h34_1 : C68225 34 1 28600785695018 = true := by decide +kernel
private lemma h34_2 : C68225 34 2 313971125121 = true := by decide +kernel
private lemma h34_3 : C68225 34 3 (-2591999841) = true := by decide +kernel
private lemma h34_4 : C68225 34 4 (-10105062) = true := by decide +kernel
private lemma h34_5 : C68225 34 5 449754 = true := by decide +kernel
private lemma h34_6 : C68225 34 6 12123 = true := by decide +kernel
private lemma h34_7 : C68225 34 7 119 = true := by decide +kernel
private lemma cap68225RBlk_chk_34 : cap68225BlkCheck (cap68225RBlks.getD 34 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h34_0 h34_1 h34_2 h34_3 h34_4 h34_5 h34_6 h34_7 (by decide +kernel)
private lemma h35_0 : C68225 35 0 97196932204879 = true := by decide +kernel
private lemma h35_1 : C68225 35 1 4148843181797 = true := by decide +kernel
private lemma h35_2 : C68225 35 2 23090420956 = true := by decide +kernel
private lemma h35_3 : C68225 35 3 27715646 = true := by decide +kernel
private lemma h35_4 : C68225 35 4 (-6446722) = true := by decide +kernel
private lemma h35_5 : C68225 35 5 (-193775) = true := by decide +kernel
private lemma h35_6 : C68225 35 6 (-7218) = true := by decide +kernel
private lemma h35_7 : C68225 35 7 (-392) = true := by decide +kernel
private lemma cap68225RBlk_chk_35 : cap68225BlkCheck (cap68225RBlks.getD 35 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h35_0 h35_1 h35_2 h35_3 h35_4 h35_5 h35_6 h35_7 (by decide +kernel)
private lemma h36_0 : C68225 36 0 1304721052674029 = true := by decide +kernel
private lemma h36_1 : C68225 36 1 97692644416608 = true := by decide +kernel
private lemma h36_2 : C68225 36 2 (-157683769707) = true := by decide +kernel
private lemma h36_3 : C68225 36 3 5209539633 = true := by decide +kernel
private lemma h36_4 : C68225 36 4 59847521 = true := by decide +kernel
private lemma h36_5 : C68225 36 5 1141778 = true := by decide +kernel
private lemma h36_6 : C68225 36 6 30784 = true := by decide +kernel
private lemma h36_7 : C68225 36 7 30 = true := by decide +kernel
private lemma cap68225RBlk_chk_36 : cap68225BlkCheck (cap68225RBlks.getD 36 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h36_0 h36_1 h36_2 h36_3 h36_4 h36_5 h36_6 h36_7 (by decide +kernel)
private lemma h37_0 : C68225 37 0 1100823430701188 = true := by decide +kernel
private lemma h37_1 : C68225 37 1 139584367503289 = true := by decide +kernel
private lemma h37_2 : C68225 37 2 (-808077588230) = true := by decide +kernel
private lemma h37_3 : C68225 37 3 (-6471583258) = true := by decide +kernel
private lemma h37_4 : C68225 37 4 (-108815570) = true := by decide +kernel
private lemma h37_5 : C68225 37 5 (-2500378) = true := by decide +kernel
private lemma h37_6 : C68225 37 6 2896 = true := by decide +kernel
private lemma h37_7 : C68225 37 7 1570 = true := by decide +kernel
private lemma cap68225RBlk_chk_37 : cap68225BlkCheck (cap68225RBlks.getD 37 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h37_0 h37_1 h37_2 h37_3 h37_4 h37_5 h37_6 h37_7 (by decide +kernel)
private lemma h38_0 : C68225 38 0 968551872754421 = true := by decide +kernel
private lemma h38_1 : C68225 38 1 102602475473022 = true := by decide +kernel
private lemma h38_2 : C68225 38 2 220371150533 = true := by decide +kernel
private lemma h38_3 : C68225 38 3 459123878 = true := by decide +kernel
private lemma h38_4 : C68225 38 4 143105803 = true := by decide +kernel
private lemma h38_5 : C68225 38 5 2414805 = true := by decide +kernel
private lemma h38_6 : C68225 38 6 (-115580) = true := by decide +kernel
private lemma h38_7 : C68225 38 7 2178 = true := by decide +kernel
private lemma cap68225RBlk_chk_38 : cap68225BlkCheck (cap68225RBlks.getD 38 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h38_0 h38_1 h38_2 h38_3 h38_4 h38_5 h38_6 h38_7 (by decide +kernel)
private lemma h39_0 : C68225 39 0 915793157488770 = true := by decide +kernel
private lemma h39_1 : C68225 39 1 (-6240644898131) = true := by decide +kernel
private lemma h39_2 : C68225 39 2 1287380975994 = true := by decide +kernel
private lemma h39_3 : C68225 39 3 11475615883 = true := by decide +kernel
private lemma h39_4 : C68225 39 4 (-115253892) = true := by decide +kernel
private lemma h39_5 : C68225 39 5 (-1879688) = true := by decide +kernel
private lemma h39_6 : C68225 39 6 123812 = true := by decide +kernel
private lemma h39_7 : C68225 39 7 (-4999) = true := by decide +kernel
private lemma cap68225RBlk_chk_39 : cap68225BlkCheck (cap68225RBlks.getD 39 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h39_0 h39_1 h39_2 h39_3 h39_4 h39_5 h39_6 h39_7 (by decide +kernel)
private lemma h40_0 : C68225 40 0 894379944970908 = true := by decide +kernel
private lemma h40_1 : C68225 40 1 (-129609162136753) = true := by decide +kernel
private lemma h40_2 : C68225 40 2 573005866760 = true := by decide +kernel
private lemma h40_3 : C68225 40 3 (-10190666766) = true := by decide +kernel
private lemma h40_4 : C68225 40 4 (-31537637) = true := by decide +kernel
private lemma h40_5 : C68225 40 5 2460536 = true := by decide +kernel
private lemma h40_6 : C68225 40 6 (-46140) = true := by decide +kernel
private lemma h40_7 : C68225 40 7 (-2428) = true := by decide +kernel
private lemma cap68225RBlk_chk_40 : cap68225BlkCheck (cap68225RBlks.getD 40 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h40_0 h40_1 h40_2 h40_3 h40_4 h40_5 h40_6 h40_7 (by decide +kernel)
private lemma h41_0 : C68225 41 0 853170270763975 = true := by decide +kernel
private lemma h41_1 : C68225 41 1 (-213728841964452) = true := by decide +kernel
private lemma h41_2 : C68225 41 2 (-871340775233) = true := by decide +kernel
private lemma h41_3 : C68225 41 3 (-9762979730) = true := by decide +kernel
private lemma h41_4 : C68225 41 4 231679815 = true := by decide +kernel
private lemma h41_5 : C68225 41 5 (-4682876) = true := by decide +kernel
private lemma h41_6 : C68225 41 6 (-3610) = true := by decide +kernel
private lemma h41_7 : C68225 41 7 9217 = true := by decide +kernel
private lemma cap68225RBlk_chk_41 : cap68225BlkCheck (cap68225RBlks.getD 41 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h41_0 h41_1 h41_2 h41_3 h41_4 h41_5 h41_6 h41_7 (by decide +kernel)
private lemma h42_0 : C68225 42 0 770112432849298 = true := by decide +kernel
private lemma h42_1 : C68225 42 1 (-238503782281108) = true := by decide +kernel
private lemma h42_2 : C68225 42 2 (-1358414556062) = true := by decide +kernel
private lemma h42_3 : C68225 42 3 10502162525 = true := by decide +kernel
private lemma h42_4 : C68225 42 4 (-222966220) = true := by decide +kernel
private lemma h42_5 : C68225 42 5 6906595 = true := by decide +kernel
private lemma h42_6 : C68225 42 6 (-23659) = true := by decide +kernel
private lemma h42_7 : C68225 42 7 (-11245) = true := by decide +kernel
private lemma cap68225RBlk_chk_42 : cap68225BlkCheck (cap68225RBlks.getD 42 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h42_0 h42_1 h42_2 h42_3 h42_4 h42_5 h42_6 h42_7 (by decide +kernel)
private lemma h43_0 : C68225 43 0 654096779603989 = true := by decide +kernel
private lemma h43_1 : C68225 43 1 (-214203849197987) = true := by decide +kernel
private lemma h43_2 : C68225 43 2 (-723958082957) = true := by decide +kernel
private lemma h43_3 : C68225 43 3 11172644360 = true := by decide +kernel
private lemma h43_4 : C68225 43 4 (-79834422) = true := by decide +kernel
private lemma h43_5 : C68225 43 5 (-5389572) = true := by decide +kernel
private lemma h43_6 : C68225 43 6 118400 = true := by decide +kernel
private lemma h43_7 : C68225 43 7 11167 = true := by decide +kernel
private lemma cap68225RBlk_chk_43 : cap68225BlkCheck (cap68225RBlks.getD 43 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h43_0 h43_1 h43_2 h43_3 h43_4 h43_5 h43_6 h43_7 (by decide +kernel)
private lemma h44_0 : C68225 44 0 526902168800828 = true := by decide +kernel
private lemma h44_1 : C68225 44 1 (-163867180327647) = true := by decide +kernel
private lemma h44_2 : C68225 44 2 180466838988 = true := by decide +kernel
private lemma h44_3 : C68225 44 3 (-2704503069) = true := by decide +kernel
private lemma h44_4 : C68225 44 4 208994653 = true := by decide +kernel
private lemma h44_5 : C68225 44 5 (-934739) = true := by decide +kernel
private lemma h44_6 : C68225 44 6 (-206106) = true := by decide +kernel
private lemma h44_7 : C68225 44 7 (-9776) = true := by decide +kernel
private lemma cap68225RBlk_chk_44 : cap68225BlkCheck (cap68225RBlks.getD 44 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h44_0 h44_1 h44_2 h44_3 h44_4 h44_5 h44_6 h44_7 (by decide +kernel)
private lemma h45_0 : C68225 45 0 407397509259544 = true := by decide +kernel
private lemma h45_1 : C68225 45 1 (-108537105468925) = true := by decide +kernel
private lemma h45_2 : C68225 45 2 694374773272 = true := by decide +kernel
private lemma h45_3 : C68225 45 3 (-9540726763) = true := by decide +kernel
private lemma h45_4 : C68225 45 4 66489611 = true := by decide +kernel
private lemma h45_5 : C68225 45 5 5062238 = true := by decide +kernel
private lemma h45_6 : C68225 45 6 162508 = true := by decide +kernel
private lemma h45_7 : C68225 45 7 5550 = true := by decide +kernel
private lemma cap68225RBlk_chk_45 : cap68225BlkCheck (cap68225RBlks.getD 45 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h45_0 h45_1 h45_2 h45_3 h45_4 h45_5 h45_6 h45_7 (by decide +kernel)
private lemma h46_0 : C68225 46 0 307132083472751 = true := by decide +kernel
private lemma h46_1 : C68225 46 1 (-61580293896694) = true := by decide +kernel
private lemma h46_2 : C68225 46 2 726003834664 = true := by decide +kernel
private lemma h46_3 : C68225 46 3 (-5877840477) = true := by decide +kernel
private lemma h46_4 : C68225 46 4 (-121114288) = true := by decide +kernel
private lemma h46_5 : C68225 46 5 (-782178) = true := by decide +kernel
private lemma h46_6 : C68225 46 6 24854 = true := by decide +kernel
private lemma h46_7 : C68225 46 7 1482 = true := by decide +kernel
private lemma cap68225RBlk_chk_46 : cap68225BlkCheck (cap68225RBlks.getD 46 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h46_0 h46_1 h46_2 h46_3 h46_4 h46_5 h46_6 h46_7 (by decide +kernel)
private lemma h47_0 : C68225 47 0 229601679649194 = true := by decide +kernel
private lemma h47_1 : C68225 47 1 (-28124127356850) = true := by decide +kernel
private lemma h47_2 : C68225 47 2 495900045349 = true := by decide +kernel
private lemma h47_3 : C68225 47 3 294627086 = true := by decide +kernel
private lemma h47_4 : C68225 47 4 (-99963480) = true := by decide +kernel
private lemma h47_5 : C68225 47 5 (-3339627) = true := by decide +kernel
private lemma h47_6 : C68225 47 6 (-130721) = true := by decide +kernel
private lemma h47_7 : C68225 47 7 (-6221) = true := by decide +kernel
private lemma cap68225RBlk_chk_47 : cap68225BlkCheck (cap68225RBlks.getD 47 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h47_0 h47_1 h47_2 h47_3 h47_4 h47_5 h47_6 h47_7 (by decide +kernel)
private lemma h48_0 : C68225 48 0 172390585629631 = true := by decide +kernel
private lemma h48_1 : C68225 48 1 (-7638094603413) = true := by decide +kernel
private lemma h48_2 : C68225 48 2 228577801286 = true := by decide +kernel
private lemma h48_3 : C68225 48 3 3500793638 = true := by decide +kernel
private lemma h48_4 : C68225 48 4 4561503 = true := by decide +kernel
private lemma h48_5 : C68225 48 5 (-349372) = true := by decide +kernel
private lemma h48_6 : C68225 48 6 9933 = true := by decide +kernel
private lemma h48_7 : C68225 48 7 3122 = true := by decide +kernel
private lemma cap68225RBlk_chk_48 : cap68225BlkCheck (cap68225RBlks.getD 48 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h48_0 h48_1 h48_2 h48_3 h48_4 h48_5 h48_6 h48_7 (by decide +kernel)
private lemma h49_0 : C68225 49 0 131444441266702 = true := by decide +kernel
private lemma h49_1 : C68225 49 1 2857668859058 = true := by decide +kernel
private lemma h49_2 : C68225 49 2 37607765201 = true := by decide +kernel
private lemma h49_3 : C68225 49 3 3480898445 = true := by decide +kernel
private lemma h49_4 : C68225 49 4 56703366 = true := by decide +kernel
private lemma h49_5 : C68225 49 5 1713468 = true := by decide +kernel
private lemma h49_6 : C68225 49 6 78283 = true := by decide +kernel
private lemma h49_7 : C68225 49 7 2913 = true := by decide +kernel
private lemma cap68225RBlk_chk_49 : cap68225BlkCheck (cap68225RBlks.getD 49 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h49_0 h49_1 h49_2 h49_3 h49_4 h49_5 h49_6 h49_7 (by decide +kernel)
private lemma h50_0 : C68225 50 0 102082719026689 = true := by decide +kernel
private lemma h50_1 : C68225 50 1 6820672557991 = true := by decide +kernel
private lemma h50_2 : C68225 50 2 (-59311079156) = true := by decide +kernel
private lemma h50_3 : C68225 50 3 2061300447 = true := by decide +kernel
private lemma h50_4 : C68225 50 4 46469198 = true := by decide +kernel
private lemma h50_5 : C68225 50 5 1194615 = true := by decide +kernel
private lemma h50_6 : C68225 50 6 16397 = true := by decide +kernel
private lemma h50_7 : C68225 50 7 (-2003) = true := by decide +kernel
private lemma cap68225RBlk_chk_50 : cap68225BlkCheck (cap68225RBlks.getD 50 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h50_0 h50_1 h50_2 h50_3 h50_4 h50_5 h50_6 h50_7 (by decide +kernel)
private lemma h51_0 : C68225 51 0 80790276518948 = true := by decide +kernel
private lemma h51_1 : C68225 51 1 7125830531623 = true := by decide +kernel
private lemma h51_2 : C68225 51 2 (-87951707492) = true := by decide +kernel
private lemma h51_3 : C68225 51 3 698020538 = true := by decide +kernel
private lemma h51_4 : C68225 51 4 16661366 = true := by decide +kernel
private lemma h51_5 : C68225 51 5 19112 = true := by decide +kernel
private lemma h51_6 : C68225 51 6 (-32024) = true := by decide +kernel
private lemma h51_7 : C68225 51 7 (-1865) = true := by decide +kernel
private lemma cap68225RBlk_chk_51 : cap68225BlkCheck (cap68225RBlks.getD 51 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h51_0 h51_1 h51_2 h51_3 h51_4 h51_5 h51_6 h51_7 (by decide +kernel)
private lemma h52_0 : C68225 52 0 44812883217768 = true := by decide +kernel
private lemma h52_1 : C68225 52 1 4045389906381 = true := by decide +kernel
private lemma h52_2 : C68225 52 2 (-55794811578) = true := by decide +kernel
private lemma h52_3 : C68225 52 3 (-10523677) = true := by decide +kernel
private lemma h52_4 : C68225 52 4 (-1330687) = true := by decide +kernel
private lemma h52_5 : C68225 52 5 (-334871) = true := by decide +kernel
private lemma h52_6 : C68225 52 6 (-20158) = true := by decide +kernel
private lemma h52_7 : C68225 52 7 42 = true := by decide +kernel
private lemma cap68225RBlk_chk_52 : cap68225BlkCheck (cap68225RBlks.getD 52 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h52_0 h52_1 h52_2 h52_3 h52_4 h52_5 h52_6 h52_7 (by decide +kernel)
private lemma h53_0 : C68225 53 0 19861087419152 = true := by decide +kernel
private lemma h53_1 : C68225 53 1 1703216236546 = true := by decide +kernel
private lemma h53_2 : C68225 53 2 (-24666633540) = true := by decide +kernel
private lemma h53_3 : C68225 53 3 (-82368283) = true := by decide +kernel
private lemma h53_4 : C68225 53 4 (-2670613) = true := by decide +kernel
private lemma h53_5 : C68225 53 5 (-185906) = true := by decide +kernel
private lemma h53_6 : C68225 53 6 (-6258) = true := by decide +kernel
private lemma h53_7 : C68225 53 7 272 = true := by decide +kernel
private lemma cap68225RBlk_chk_53 : cap68225BlkCheck (cap68225RBlks.getD 53 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h53_0 h53_1 h53_2 h53_3 h53_4 h53_5 h53_6 h53_7 (by decide +kernel)
private lemma h54_0 : C68225 54 0 8078524020359 = true := by decide +kernel
private lemma h54_1 : C68225 54 1 665677082464 = true := by decide +kernel
private lemma h54_2 : C68225 54 2 (-9864447577) = true := by decide +kernel
private lemma h54_3 : C68225 54 3 (-44852351) = true := by decide +kernel
private lemma h54_4 : C68225 54 4 (-1374631) = true := by decide +kernel
private lemma h54_5 : C68225 54 5 (-76893) = true := by decide +kernel
private lemma h54_6 : C68225 54 6 (-1863) = true := by decide +kernel
private lemma h54_7 : C68225 54 7 140 = true := by decide +kernel
private lemma cap68225RBlk_chk_54 : cap68225BlkCheck (cap68225RBlks.getD 54 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h54_0 h54_1 h54_2 h54_3 h54_4 h54_5 h54_6 h54_7 (by decide +kernel)
private lemma h55_0 : C68225 55 0 (-37454402290) = true := by decide +kernel
private lemma h55_1 : C68225 55 1 (-2747572155) = true := by decide +kernel
private lemma h55_2 : C68225 55 2 42955803 = true := by decide +kernel
private lemma h55_3 : C68225 55 3 278769 = true := by decide +kernel
private lemma h55_4 : C68225 55 4 7925 = true := by decide +kernel
private lemma h55_5 : C68225 55 5 320 = true := by decide +kernel
private lemma h55_6 : C68225 55 6 2 = true := by decide +kernel
private lemma h55_7 : C68225 55 7 (-1) = true := by decide +kernel
private lemma cap68225RBlk_chk_55 : cap68225BlkCheck (cap68225RBlks.getD 55 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h55_0 h55_1 h55_2 h55_3 h55_4 h55_5 h55_6 h55_7 (by decide +kernel)
private lemma h56_0 : C68225 56 0 (-35980619805) = true := by decide +kernel
private lemma h56_1 : C68225 56 1 (-1870498309) = true := by decide +kernel
private lemma h56_2 : C68225 56 2 34383129 = true := by decide +kernel
private lemma h56_3 : C68225 56 3 315254 = true := by decide +kernel
private lemma h56_4 : C68225 56 4 7904 = true := by decide +kernel
private lemma h56_5 : C68225 56 5 177 = true := by decide +kernel
private lemma h56_6 : C68225 56 6 (-6) = true := by decide +kernel
private lemma h56_7 : C68225 56 7 (-1) = true := by decide +kernel
private lemma cap68225RBlk_chk_56 : cap68225BlkCheck (cap68225RBlks.getD 56 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h56_0 h56_1 h56_2 h56_3 h56_4 h56_5 h56_6 h56_7 (by decide +kernel)
private lemma h57_0 : C68225 57 0 (-29215448767) = true := by decide +kernel
private lemma h57_1 : C68225 57 1 (-742054912) = true := by decide +kernel
private lemma h57_2 : C68225 57 2 21216476 = true := by decide +kernel
private lemma h57_3 : C68225 57 3 229829 = true := by decide +kernel
private lemma h57_4 : C68225 57 4 4827 = true := by decide +kernel
private lemma h57_5 : C68225 57 5 27 = true := by decide +kernel
private lemma h57_6 : C68225 57 6 (-7) = true := by decide +kernel
private lemma h57_7 : C68225 57 7 0 = true := by decide +kernel
private lemma cap68225RBlk_chk_57 : cap68225BlkCheck (cap68225RBlks.getD 57 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h57_0 h57_1 h57_2 h57_3 h57_4 h57_5 h57_6 h57_7 (by decide +kernel)
private lemma h58_0 : C68225 58 0 (-23691473490) = true := by decide +kernel
private lemma h58_1 : C68225 58 1 44458874 = true := by decide +kernel
private lemma h58_2 : C68225 58 2 12284174 = true := by decide +kernel
private lemma h58_3 : C68225 58 3 141831 = true := by decide +kernel
private lemma h58_4 : C68225 58 4 2309 = true := by decide +kernel
private lemma h58_5 : C68225 58 5 (-33) = true := by decide +kernel
private lemma h58_6 : C68225 58 6 (-4) = true := by decide +kernel
private lemma h58_7 : C68225 58 7 0 = true := by decide +kernel
private lemma cap68225RBlk_chk_58 : cap68225BlkCheck (cap68225RBlks.getD 58 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h58_0 h58_1 h58_2 h58_3 h58_4 h58_5 h58_6 h58_7 (by decide +kernel)
private lemma h59_0 : C68225 59 0 (-18999215718) = true := by decide +kernel
private lemma h59_1 : C68225 59 1 532420768 = true := by decide +kernel
private lemma h59_2 : C68225 59 2 6653936 = true := by decide +kernel
private lemma h59_3 : C68225 59 3 77567 = true := by decide +kernel
private lemma h59_4 : C68225 59 4 864 = true := by decide +kernel
private lemma h59_5 : C68225 59 5 (-38) = true := by decide +kernel
private lemma h59_6 : C68225 59 6 (-1) = true := by decide +kernel
private lemma h59_7 : C68225 59 7 0 = true := by decide +kernel
private lemma cap68225RBlk_chk_59 : cap68225BlkCheck (cap68225RBlks.getD 59 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h59_0 h59_1 h59_2 h59_3 h59_4 h59_5 h59_6 h59_7 (by decide +kernel)
private lemma h60_0 : C68225 60 0 (-15204323451) = true := by decide +kernel
private lemma h60_1 : C68225 60 1 793421813 = true := by decide +kernel
private lemma h60_2 : C68225 60 2 3362344 = true := by decide +kernel
private lemma h60_3 : C68225 60 3 39109 = true := by decide +kernel
private lemma h60_4 : C68225 60 4 239 = true := by decide +kernel
private lemma h60_5 : C68225 60 5 (-25) = true := by decide +kernel
private lemma h60_6 : C68225 60 6 0 = true := by decide +kernel
private lemma h60_7 : C68225 60 7 0 = true := by decide +kernel
private lemma cap68225RBlk_chk_60 : cap68225BlkCheck (cap68225RBlks.getD 60 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h60_0 h60_1 h60_2 h60_3 h60_4 h60_5 h60_6 h60_7 (by decide +kernel)
private lemma h61_0 : C68225 61 0 (-12015679625) = true := by decide +kernel
private lemma h61_1 : C68225 61 1 890465576 = true := by decide +kernel
private lemma h61_2 : C68225 61 2 1480501 = true := by decide +kernel
private lemma h61_3 : C68225 61 3 18274 = true := by decide +kernel
private lemma h61_4 : C68225 61 4 39 = true := by decide +kernel
private lemma h61_5 : C68225 61 5 (-13) = true := by decide +kernel
private lemma h61_6 : C68225 61 6 0 = true := by decide +kernel
private lemma h61_7 : C68225 61 7 0 = true := by decide +kernel
private lemma cap68225RBlk_chk_61 : cap68225BlkCheck (cap68225RBlks.getD 61 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h61_0 h61_1 h61_2 h61_3 h61_4 h61_5 h61_6 h61_7 (by decide +kernel)
private lemma h62_0 : C68225 62 0 (-9371046880) = true := by decide +kernel
private lemma h62_1 : C68225 62 1 878516879 = true := by decide +kernel
private lemma h62_2 : C68225 62 2 442849 = true := by decide +kernel
private lemma h62_3 : C68225 62 3 7826 = true := by decide +kernel
private lemma h62_4 : C68225 62 4 6 = true := by decide +kernel
private lemma h62_5 : C68225 62 5 (-5) = true := by decide +kernel
private lemma h62_6 : C68225 62 6 0 = true := by decide +kernel
private lemma h62_7 : C68225 62 7 (-1) = true := by decide +kernel
private lemma cap68225RBlk_chk_62 : cap68225BlkCheck (cap68225RBlks.getD 62 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h62_0 h62_1 h62_2 h62_3 h62_4 h62_5 h62_6 h62_7 (by decide +kernel)
private lemma h63_0 : C68225 63 0 (-7276205159) = true := by decide +kernel
private lemma h63_1 : C68225 63 1 809821264 = true := by decide +kernel
private lemma h63_2 : C68225 63 2 (-109627) = true := by decide +kernel
private lemma h63_3 : C68225 63 3 2730 = true := by decide +kernel
private lemma h63_4 : C68225 63 4 12 = true := by decide +kernel
private lemma h63_5 : C68225 63 5 (-2) = true := by decide +kernel
private lemma h63_6 : C68225 63 6 0 = true := by decide +kernel
private lemma h63_7 : C68225 63 7 (-1) = true := by decide +kernel
private lemma cap68225RBlk_chk_63 : cap68225BlkCheck (cap68225RBlks.getD 63 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h63_0 h63_1 h63_2 h63_3 h63_4 h63_5 h63_6 h63_7 (by decide +kernel)
private lemma h64_0 : C68225 64 0 (-5542004192) = true := by decide +kernel
private lemma h64_1 : C68225 64 1 703768053 = true := by decide +kernel
private lemma h64_2 : C68225 64 2 (-386619) = true := by decide +kernel
private lemma h64_3 : C68225 64 3 121 = true := by decide +kernel
private lemma h64_4 : C68225 64 4 16 = true := by decide +kernel
private lemma h64_5 : C68225 64 5 (-1) = true := by decide +kernel
private lemma h64_6 : C68225 64 6 0 = true := by decide +kernel
private lemma h64_7 : C68225 64 7 (-1) = true := by decide +kernel
private lemma cap68225RBlk_chk_64 : cap68225BlkCheck (cap68225RBlks.getD 64 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h64_0 h64_1 h64_2 h64_3 h64_4 h64_5 h64_6 h64_7 (by decide +kernel)
private lemma h65_0 : C68225 65 0 (-4156668717) = true := by decide +kernel
private lemma h65_1 : C68225 65 1 586005591 = true := by decide +kernel
private lemma h65_2 : C68225 65 2 (-500300) = true := by decide +kernel
private lemma h65_3 : C68225 65 3 (-1261) = true := by decide +kernel
private lemma h65_4 : C68225 65 4 13 = true := by decide +kernel
private lemma h65_5 : C68225 65 5 0 = true := by decide +kernel
private lemma h65_6 : C68225 65 6 (-1) = true := by decide +kernel
private lemma h65_7 : C68225 65 7 0 = true := by decide +kernel
private lemma cap68225RBlk_chk_65 : cap68225BlkCheck (cap68225RBlks.getD 65 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h65_0 h65_1 h65_2 h65_3 h65_4 h65_5 h65_6 h65_7 (by decide +kernel)
private lemma h66_0 : C68225 66 0 (-3065321347) = true := by decide +kernel
private lemma h66_1 : C68225 66 1 470437723 = true := by decide +kernel
private lemma h66_2 : C68225 66 2 (-517551) = true := by decide +kernel
private lemma h66_3 : C68225 66 3 (-1968) = true := by decide +kernel
private lemma h66_4 : C68225 66 4 8 = true := by decide +kernel
private lemma h66_5 : C68225 66 5 0 = true := by decide +kernel
private lemma h66_6 : C68225 66 6 (-1) = true := by decide +kernel
private lemma h66_7 : C68225 66 7 0 = true := by decide +kernel
private lemma cap68225RBlk_chk_66 : cap68225BlkCheck (cap68225RBlks.getD 66 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h66_0 h66_1 h66_2 h66_3 h66_4 h66_5 h66_6 h66_7 (by decide +kernel)
private lemma h67_0 : C68225 67 0 (-2216998064) = true := by decide +kernel
private lemma h67_1 : C68225 67 1 365024232 = true := by decide +kernel
private lemma h67_2 : C68225 67 2 (-478939) = true := by decide +kernel
private lemma h67_3 : C68225 67 3 (-2235) = true := by decide +kernel
private lemma h67_4 : C68225 67 4 3 = true := by decide +kernel
private lemma h67_5 : C68225 67 5 0 = true := by decide +kernel
private lemma h67_6 : C68225 67 6 (-1) = true := by decide +kernel
private lemma h67_7 : C68225 67 7 0 = true := by decide +kernel
private lemma cap68225RBlk_chk_67 : cap68225BlkCheck (cap68225RBlks.getD 67 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h67_0 h67_1 h67_2 h67_3 h67_4 h67_5 h67_6 h67_7 (by decide +kernel)
private lemma h68_0 : C68225 68 0 (-1554256520) = true := by decide +kernel
private lemma h68_1 : C68225 68 1 271445718 = true := by decide +kernel
private lemma h68_2 : C68225 68 2 (-407128) = true := by decide +kernel
private lemma h68_3 : C68225 68 3 (-2172) = true := by decide +kernel
private lemma h68_4 : C68225 68 4 1 = true := by decide +kernel
private lemma h68_5 : C68225 68 5 0 = true := by decide +kernel
private lemma h68_6 : C68225 68 6 (-1) = true := by decide +kernel
private lemma h68_7 : C68225 68 7 0 = true := by decide +kernel
private lemma cap68225RBlk_chk_68 : cap68225BlkCheck (cap68225RBlks.getD 68 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h68_0 h68_1 h68_2 h68_3 h68_4 h68_5 h68_6 h68_7 (by decide +kernel)
private lemma h69_0 : C68225 69 0 (-1048990799) = true := by decide +kernel
private lemma h69_1 : C68225 69 1 192543007 = true := by decide +kernel
private lemma h69_2 : C68225 69 2 (-321066) = true := by decide +kernel
private lemma h69_3 : C68225 69 3 (-1885) = true := by decide +kernel
private lemma h69_4 : C68225 69 4 1 = true := by decide +kernel
private lemma h69_5 : C68225 69 5 0 = true := by decide +kernel
private lemma h69_6 : C68225 69 6 (-1) = true := by decide +kernel
private lemma h69_7 : C68225 69 7 0 = true := by decide +kernel
private lemma cap68225RBlk_chk_69 : cap68225BlkCheck (cap68225RBlks.getD 69 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h69_0 h69_1 h69_2 h69_3 h69_4 h69_5 h69_6 h69_7 (by decide +kernel)
private lemma h70_0 : C68225 70 0 (-680549385) = true := by decide +kernel
private lemma h70_1 : C68225 70 1 130306193 = true := by decide +kernel
private lemma h70_2 : C68225 70 2 (-236822) = true := by decide +kernel
private lemma h70_3 : C68225 70 3 (-1491) = true := by decide +kernel
private lemma h70_4 : C68225 70 4 1 = true := by decide +kernel
private lemma h70_5 : C68225 70 5 0 = true := by decide +kernel
private lemma h70_6 : C68225 70 6 (-1) = true := by decide +kernel
private lemma h70_7 : C68225 70 7 0 = true := by decide +kernel
private lemma cap68225RBlk_chk_70 : cap68225BlkCheck (cap68225RBlks.getD 70 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h70_0 h70_1 h70_2 h70_3 h70_4 h70_5 h70_6 h70_7 (by decide +kernel)
private lemma h71_0 : C68225 71 0 (-408707270) = true := by decide +kernel
private lemma h71_1 : C68225 71 1 81125155 = true := by decide +kernel
private lemma h71_2 : C68225 71 2 (-158251) = true := by decide +kernel
private lemma h71_3 : C68225 71 3 (-1050) = true := by decide +kernel
private lemma h71_4 : C68225 71 4 2 = true := by decide +kernel
private lemma h71_5 : C68225 71 5 0 = true := by decide +kernel
private lemma h71_6 : C68225 71 6 (-1) = true := by decide +kernel
private lemma h71_7 : C68225 71 7 0 = true := by decide +kernel
private lemma cap68225RBlk_chk_71 : cap68225BlkCheck (cap68225RBlks.getD 71 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h71_0 h71_1 h71_2 h71_3 h71_4 h71_5 h71_6 h71_7 (by decide +kernel)
private lemma h72_0 : C68225 72 0 (-225047110) = true := by decide +kernel
private lemma h72_1 : C68225 72 1 46060021 = true := by decide +kernel
private lemma h72_2 : C68225 72 2 (-95249) = true := by decide +kernel
private lemma h72_3 : C68225 72 3 (-657) = true := by decide +kernel
private lemma h72_4 : C68225 72 4 2 = true := by decide +kernel
private lemma h72_5 : C68225 72 5 0 = true := by decide +kernel
private lemma h72_6 : C68225 72 6 (-1) = true := by decide +kernel
private lemma h72_7 : C68225 72 7 0 = true := by decide +kernel
private lemma cap68225RBlk_chk_72 : cap68225BlkCheck (cap68225RBlks.getD 72 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h72_0 h72_1 h72_2 h72_3 h72_4 h72_5 h72_6 h72_7 (by decide +kernel)
private lemma h73_0 : C68225 73 0 (-103854327) = true := by decide +kernel
private lemma h73_1 : C68225 73 1 21816988 = true := by decide +kernel
private lemma h73_2 : C68225 73 2 (-47345) = true := by decide +kernel
private lemma h73_3 : C68225 73 3 (-336) = true := by decide +kernel
private lemma h73_4 : C68225 73 4 1 = true := by decide +kernel
private lemma h73_5 : C68225 73 5 0 = true := by decide +kernel
private lemma h73_6 : C68225 73 6 (-1) = true := by decide +kernel
private lemma h73_7 : C68225 73 7 0 = true := by decide +kernel
private lemma cap68225RBlk_chk_73 : cap68225BlkCheck (cap68225RBlks.getD 73 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h73_0 h73_1 h73_2 h73_3 h73_4 h73_5 h73_6 h73_7 (by decide +kernel)
private lemma h74_0 : C68225 74 0 (-34728524) = true := by decide +kernel
private lemma h74_1 : C68225 74 1 7455880 = true := by decide +kernel
private lemma h74_2 : C68225 74 2 (-16827) = true := by decide +kernel
private lemma h74_3 : C68225 74 3 (-122) = true := by decide +kernel
private lemma h74_4 : C68225 74 4 0 = true := by decide +kernel
private lemma h74_5 : C68225 74 5 0 = true := by decide +kernel
private lemma h74_6 : C68225 74 6 (-1) = true := by decide +kernel
private lemma h74_7 : C68225 74 7 0 = true := by decide +kernel
private lemma cap68225RBlk_chk_74 : cap68225BlkCheck (cap68225RBlks.getD 74 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h74_0 h74_1 h74_2 h74_3 h74_4 h74_5 h74_6 h74_7 (by decide +kernel)
private lemma h75_0 : C68225 75 0 (-4632496) = true := by decide +kernel
private lemma h75_1 : C68225 75 1 1011471 = true := by decide +kernel
private lemma h75_2 : C68225 75 2 (-2352) = true := by decide +kernel
private lemma h75_3 : C68225 75 3 (-18) = true := by decide +kernel
private lemma h75_4 : C68225 75 4 0 = true := by decide +kernel
private lemma h75_5 : C68225 75 5 0 = true := by decide +kernel
private lemma h75_6 : C68225 75 6 (-1) = true := by decide +kernel
private lemma h75_7 : C68225 75 7 0 = true := by decide +kernel
private lemma cap68225RBlk_chk_75 : cap68225BlkCheck (cap68225RBlks.getD 75 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h75_0 h75_1 h75_2 h75_3 h75_4 h75_5 h75_6 h75_7 (by decide +kernel)
private lemma h76_0 : C68225 76 0 0 = true := by decide +kernel
private lemma h76_1 : C68225 76 1 0 = true := by decide +kernel
private lemma h76_2 : C68225 76 2 0 = true := by decide +kernel
private lemma h76_3 : C68225 76 3 0 = true := by decide +kernel
private lemma h76_4 : C68225 76 4 0 = true := by decide +kernel
private lemma h76_5 : C68225 76 5 0 = true := by decide +kernel
private lemma h76_6 : C68225 76 6 0 = true := by decide +kernel
private lemma h76_7 : C68225 76 7 0 = true := by decide +kernel
private lemma cap68225RBlk_chk_76 : cap68225BlkCheck (cap68225RBlks.getD 76 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h76_0 h76_1 h76_2 h76_3 h76_4 h76_5 h76_6 h76_7 (by decide +kernel)
private lemma h77_0 : C68225 77 0 0 = true := by decide +kernel
private lemma h77_1 : C68225 77 1 0 = true := by decide +kernel
private lemma h77_2 : C68225 77 2 0 = true := by decide +kernel
private lemma h77_3 : C68225 77 3 0 = true := by decide +kernel
private lemma h77_4 : C68225 77 4 0 = true := by decide +kernel
private lemma h77_5 : C68225 77 5 0 = true := by decide +kernel
private lemma h77_6 : C68225 77 6 0 = true := by decide +kernel
private lemma h77_7 : C68225 77 7 0 = true := by decide +kernel
private lemma cap68225RBlk_chk_77 : cap68225BlkCheck (cap68225RBlks.getD 77 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h77_0 h77_1 h77_2 h77_3 h77_4 h77_5 h77_6 h77_7 (by decide +kernel)
private lemma h78_0 : C68225 78 0 0 = true := by decide +kernel
private lemma h78_1 : C68225 78 1 0 = true := by decide +kernel
private lemma h78_2 : C68225 78 2 0 = true := by decide +kernel
private lemma h78_3 : C68225 78 3 0 = true := by decide +kernel
private lemma h78_4 : C68225 78 4 0 = true := by decide +kernel
private lemma h78_5 : C68225 78 5 0 = true := by decide +kernel
private lemma h78_6 : C68225 78 6 0 = true := by decide +kernel
private lemma h78_7 : C68225 78 7 0 = true := by decide +kernel
private lemma cap68225RBlk_chk_78 : cap68225BlkCheck (cap68225RBlks.getD 78 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h78_0 h78_1 h78_2 h78_3 h78_4 h78_5 h78_6 h78_7 (by decide +kernel)
private lemma h79_0 : C68225 79 0 0 = true := by decide +kernel
private lemma h79_1 : C68225 79 1 0 = true := by decide +kernel
private lemma h79_2 : C68225 79 2 0 = true := by decide +kernel
private lemma h79_3 : C68225 79 3 0 = true := by decide +kernel
private lemma h79_4 : C68225 79 4 0 = true := by decide +kernel
private lemma h79_5 : C68225 79 5 0 = true := by decide +kernel
private lemma h79_6 : C68225 79 6 0 = true := by decide +kernel
private lemma h79_7 : C68225 79 7 0 = true := by decide +kernel
private lemma cap68225RBlk_chk_79 : cap68225BlkCheck (cap68225RBlks.getD 79 cap68225RBlkDef) = true :=
  cap68225BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h79_0 h79_1 h79_2 h79_3 h79_4 h79_5 h79_6 h79_7 (by decide +kernel)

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
