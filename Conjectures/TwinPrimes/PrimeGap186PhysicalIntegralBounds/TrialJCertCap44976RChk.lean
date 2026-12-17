import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCapFast
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap44976PeA
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap44976PeB

set_option Elab.async false

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186 Complex

def cap44976PeMain : List (ℕ × List CBox) := cap44976PeMainA ++ cap44976PeMainB

def cap44976MaskBox : ℕ → IBox
  | 0 => maskOneBox | 1 => maskAlphaPlusBox | 2 => maskNegC2Box | 3 => maskC1Box | _ => maskC0Box

structure Cap44976RBlk where
  a : ℕ
  b : ℕ
  rc : ℕ
  W : ℕ
  mid : ℕ
  sh0 : ℕ × ℕ × ℕ × ℕ
  sh1 : ℕ × ℕ × ℕ × ℕ
  sh2 : ℕ × ℕ × ℕ × ℕ
  lo : ℤ

def cap44976RBlkDef : Cap44976RBlk := ⟨0, 0, 0, 1, 0, (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), 0⟩

private def cap44976RBlks_0 : List Cap44976RBlk := [
  ⟨85162, 85471, 85316, 155, 3, (0, 0, 1, 20), (1, 20, 1, 29), (1, 29, 1, 31), 7306039478722700000000000000000000000000⟩,
  ⟨85471, 85552, 85511, 41, 3, (0, 0, 1, 20), (1, 20, 1, 28), (1, 28, 1, 31), 1870789591052000000000000000000000000000⟩,
  ⟨85552, 85666, 85609, 57, 3, (0, 0, 1, 19), (1, 19, 1, 28), (1, 28, 1, 31), 2601557593290800000000000000000000000000⟩,
  ⟨85666, 85964, 85815, 149, 3, (0, 0, 1, 19), (1, 19, 1, 28), (1, 28, 1, 30), 6626293209416000000000000000000000000000⟩,
  ⟨85964, 86335, 86149, 186, 3, (0, 0, 1, 18), (1, 18, 1, 28), (1, 28, 1, 30), 7895006307516100000000000000000000000000⟩,
  ⟨86335, 86526, 86430, 96, 3, (0, 0, 1, 17), (1, 17, 1, 28), (1, 28, 1, 30), 3910419638737600000000000000000000000000⟩,
  ⟨86526, 86670, 86598, 72, 3, (0, 0, 1, 17), (1, 17, 1, 27), (1, 27, 1, 30), 2878707752262600000000000000000000000000⟩,
  ⟨86670, 86965, 86817, 148, 3, (0, 0, 1, 16), (1, 16, 1, 27), (1, 27, 1, 30), 5710663955068600000000000000000000000000⟩,
  ⟨86965, 86971, 86968, 3, 3, (0, 0, 1, 16), (1, 16, 1, 27), (1, 27, 1, 29), 113545304753300000000000000000000000000⟩,
  ⟨86971, 87243, 87107, 136, 3, (0, 0, 1, 15), (1, 15, 1, 27), (1, 27, 1, 29), 5038460338227400000000000000000000000000⟩,
  ⟨87243, 87250, 87246, 4, 3, (0, 0, 1, 14), (1, 14, 1, 27), (1, 27, 1, 29), 126855285866200000000000000000000000000⟩
]
def cap44976RBlks : List Cap44976RBlk := cap44976RBlks_0

def cap44976BlkL1 (blk : Cap44976RBlk) (s₁ s₂ : Fin 11) : ℤ :=
  let mAbs := (cap44976MaskBox blk.mid).absHi
  let r012 := k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  (evalKernelL1BlockBox blk.a blk.b mAbs r012.2.2 s₁ s₂).hi

private def cap44976BlkL1Mat (blk : Cap44976RBlk) : List (List ℤ) :=
  let mAbs := (cap44976MaskBox blk.mid).absHi
  let r012 := k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      cdivNat (evalKernelL1BlockBox blk.a blk.b mAbs r012.2.2 s₁ s₂).hi 1000000000000

private def cap44976MatAdd (A B : List (List ℤ)) : List (List ℤ) :=
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      ((A.getD s₁.1 []).getD s₂.1 0) + ((B.getD s₁.1 []).getD s₂.1 0)
private def cap44976MatGet (A : List (List ℤ)) (s₁ s₂ : Fin 11) : ℤ := (A.getD s₁.1 []).getD s₂.1 0
private def cap44976L1Fold (xs : List Cap44976RBlk) : List (List ℤ) :=
  xs.foldl (fun acc b => cap44976MatAdd acc (cap44976BlkL1Mat b)) []

private lemma cap44976MatGet_add (A B : List (List ℤ)) (s₁ s₂ : Fin 11) :
    cap44976MatGet (cap44976MatAdd A B) s₁ s₂ = cap44976MatGet A s₁ s₂ + cap44976MatGet B s₁ s₂ := by
  unfold cap44976MatGet cap44976MatAdd
  simp [List.getD_eq_getElem]

private lemma cap44976MatGet_blkL1Mat (blk : Cap44976RBlk) (s₁ s₂ : Fin 11) :
    cap44976MatGet (cap44976BlkL1Mat blk) s₁ s₂ = cdivNat (cap44976BlkL1 blk s₁ s₂) 1000000000000 := by
  unfold cap44976MatGet cap44976BlkL1Mat cap44976BlkL1
  dsimp only
  simp [List.getD_eq_getElem]

private lemma cap44976MatGet_foldl (xs : List Cap44976RBlk) (init : List (List ℤ)) (s₁ s₂ : Fin 11) :
    cap44976MatGet (xs.foldl (fun acc b => cap44976MatAdd acc (cap44976BlkL1Mat b)) init) s₁ s₂ =
      cap44976MatGet init s₁ s₂ + (xs.map (fun b => cdivNat (cap44976BlkL1 b s₁ s₂) 1000000000000)).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, cap44976MatGet_add, cap44976MatGet_blkL1Mat]
    ring

def cap44976BlkCheck (blk : Cap44976RBlk) : Bool :=
  let r012 := k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  let ev := evalBlockMChunk10Fast blk.a blk.b blk.rc blk.W 10 16 35 (cap44976MaskBox blk.mid) r012.1 r012.2.1 cap44976PeMain
  decide (blk.lo ≤ ev.lo)

def cap44976BlkMetaOk (blk : Cap44976RBlk) : Bool :=
  decide (blk.a ≤ blk.b) && (decide (0 < blk.W) && (decide (blk.b ≤ 98264) && (decide (blk.W ≤ 1400) && (decide (blk.rc ≤ blk.a + blk.W) && (decide (blk.b ≤ blk.rc + blk.W + 1) && ((decide (blk.mid = 3) && (decide (85162 ≤ blk.a) && (decide (blk.b ≤ 87250)))) && (checkMpRadialEval 0 blk.sh0.1 blk.sh0.2.1 0 blk.a blk.b && (checkMpRadialEval 0 blk.sh0.2.2.1 blk.sh0.2.2.2 89197 blk.a blk.b && (checkMpRadialEval 1 blk.sh1.1 blk.sh1.2.1 89197 blk.a blk.b && (checkMpRadialEval 1 blk.sh1.2.2.1 blk.sh1.2.2.2 95599 blk.a blk.b && (checkMpRadialEval 2 blk.sh2.1 blk.sh2.2.1 95599 blk.a blk.b && (checkMpRadialEval 2 blk.sh2.2.2.1 blk.sh2.2.2.2 98264 blk.a blk.b))))))))))))

lemma cap44976RBlks_meta :
    0 < cap44976RBlks.length ∧
    (cap44976RBlks.getD 0 cap44976RBlkDef).a = 85162 ∧
    (cap44976RBlks.getD (cap44976RBlks.length - 1) cap44976RBlkDef).b = 87250 ∧
    (List.range (cap44976RBlks.length - 1)).all (fun i =>
      decide ((cap44976RBlks.getD i cap44976RBlkDef).b = (cap44976RBlks.getD (i + 1) cap44976RBlkDef).a)) = true ∧
    cap44976RBlks.all cap44976BlkMetaOk = true ∧
    (cap44976RBlks.map (fun b => b.lo)).sum = 44078338454913300000000000000000000000000 := by
  decide +kernel

private def cap44976PeC (j : ℕ) : List (ℕ × List CBox) := (cap44976PeMain.drop (j * 14)).take 14

private lemma cap44976PeMain_split8 :
    cap44976PeMain = cap44976PeC 0 ++ cap44976PeC 1 ++ cap44976PeC 2 ++ cap44976PeC 3 ++
      cap44976PeC 4 ++ cap44976PeC 5 ++ cap44976PeC 6 ++ cap44976PeC 7 := by
  have hlen : cap44976PeMain.length ≤ 8 * 14 := by decide +kernel
  have hdrop : ∀ k, (cap44976PeMain.drop (k * 14)).take 14 ++ cap44976PeMain.drop ((k + 1) * 14) = cap44976PeMain.drop (k * 14) := by
    intro k
    have h1 : (k + 1) * 14 = 14 + k * 14 := by ring
    rw [h1, ← List.drop_drop, List.take_append_drop]
  have h8 : cap44976PeMain.drop (8 * 14) = [] := List.drop_eq_nil_of_le hlen
  have h7 := hdrop 7; rw [h8, List.append_nil] at h7
  have h6 := hdrop 6; rw [← h7] at h6
  have h5 := hdrop 5; rw [← h6] at h5
  have h4 := hdrop 4; rw [← h5] at h4
  have h3 := hdrop 3; rw [← h4] at h3
  have h2 := hdrop 2; rw [← h3] at h2
  have h1 := hdrop 1; rw [← h2] at h1
  have h0 := hdrop 0; rw [← h1] at h0
  unfold cap44976PeC
  simpa [List.append_assoc] using h0.symm

private def cap44976ChunkOk (blk : Cap44976RBlk) (j : ℕ) (q : ℤ) : Bool :=
  let r012 := k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  decide (q * 100000000000000000000000000 ≤ (evalBlockMChunk10Fast blk.a blk.b blk.rc blk.W 10 16 35 (cap44976MaskBox blk.mid) r012.1 r012.2.1 (cap44976PeC j)).lo)

private lemma cap44976BlkCheck_of_8 (blk : Cap44976RBlk) (q0 q1 q2 q3 q4 q5 q6 q7 : ℤ)
    (h0 : cap44976ChunkOk blk 0 q0 = true)
    (h1 : cap44976ChunkOk blk 1 q1 = true)
    (h2 : cap44976ChunkOk blk 2 q2 = true)
    (h3 : cap44976ChunkOk blk 3 q3 = true)
    (h4 : cap44976ChunkOk blk 4 q4 = true)
    (h5 : cap44976ChunkOk blk 5 q5 = true)
    (h6 : cap44976ChunkOk blk 6 q6 = true)
    (h7 : cap44976ChunkOk blk 7 q7 = true)
    (hsum : decide (blk.lo ≤ q0 * 100000000000000000000000000 + q1 * 100000000000000000000000000 + q2 * 100000000000000000000000000 + q3 * 100000000000000000000000000 + q4 * 100000000000000000000000000 + q5 * 100000000000000000000000000 + q6 * 100000000000000000000000000 + q7 * 100000000000000000000000000) = true) :
    cap44976BlkCheck blk = true := by
  unfold cap44976BlkCheck
  dsimp only
  exact evalBlockMChunk10Fast_lo_ge_8 _ _ _ _ _ _ _ _ _ _ cap44976PeMain
    (cap44976PeC 0) (cap44976PeC 1) (cap44976PeC 2) (cap44976PeC 3)
    (cap44976PeC 4) (cap44976PeC 5) (cap44976PeC 6) (cap44976PeC 7)
    cap44976PeMain_split8 _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 hsum

private abbrev C44976 (k j : ℕ) (q : ℤ) : Bool := cap44976ChunkOk (cap44976RBlks.getD k cap44976RBlkDef) j q

private lemma h0_0 : C44976 0 0 92299868971805 = true := by decide +kernel
private lemma h0_1 : C44976 0 1 (-19247817246567) = true := by decide +kernel
private lemma h0_2 : C44976 0 2 8405193225 = true := by decide +kernel
private lemma h0_3 : C44976 0 3 (-61399667) = true := by decide +kernel
private lemma h0_4 : C44976 0 4 (-725064) = true := by decide +kernel
private lemma h0_5 : C44976 0 5 (-6927) = true := by decide +kernel
private lemma h0_6 : C44976 0 6 400 = true := by decide +kernel
private lemma h0_7 : C44976 0 7 22 = true := by decide +kernel
private lemma cap44976RBlk_chk_0 : cap44976BlkCheck (cap44976RBlks.getD 0 cap44976RBlkDef) = true :=
  cap44976BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h0_0 h0_1 h0_2 h0_3 h0_4 h0_5 h0_6 h0_7 (by decide +kernel)
private lemma h1_0 : C44976 1 0 23924652732750 = true := by decide +kernel
private lemma h1_1 : C44976 1 1 (-5218649823589) = true := by decide +kernel
private lemma h1_2 : C44976 1 2 1924202392 = true := by decide +kernel
private lemma h1_3 : C44976 1 3 (-30771348) = true := by decide +kernel
private lemma h1_4 : C44976 1 4 (-425079) = true := by decide +kernel
private lemma h1_5 : C44976 1 5 (-4903) = true := by decide +kernel
private lemma h1_6 : C44976 1 6 283 = true := by decide +kernel
private lemma h1_7 : C44976 1 7 14 = true := by decide +kernel
private lemma cap44976RBlk_chk_1 : cap44976BlkCheck (cap44976RBlks.getD 1 cap44976RBlkDef) = true :=
  cap44976BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h1_0 h1_1 h1_2 h1_3 h1_4 h1_5 h1_6 h1_7 (by decide +kernel)
private lemma h2_0 : C44976 2 0 33469921917243 = true := by decide +kernel
private lemma h2_1 : C44976 2 1 (-7456745088492) = true := by decide +kernel
private lemma h2_2 : C44976 2 2 2456961197 = true := by decide +kernel
private lemma h2_3 : C44976 2 3 (-57023091) = true := by decide +kernel
private lemma h2_4 : C44976 2 4 (-826011) = true := by decide +kernel
private lemma h2_5 : C44976 2 5 (-8627) = true := by decide +kernel
private lemma h2_6 : C44976 2 6 665 = true := by decide +kernel
private lemma h2_7 : C44976 2 7 24 = true := by decide +kernel
private lemma cap44976RBlk_chk_2 : cap44976BlkCheck (cap44976RBlks.getD 2 cap44976RBlkDef) = true :=
  cap44976BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h2_0 h2_1 h2_2 h2_3 h2_4 h2_5 h2_6 h2_7 (by decide +kernel)
private lemma h3_0 : C44976 3 0 86311774857650 = true := by decide +kernel
private lemma h3_1 : C44976 3 1 (-20053692204342) = true := by decide +kernel
private lemma h3_2 : C44976 3 2 5096499406 = true := by decide +kernel
private lemma h3_3 : C44976 3 3 (-243410248) = true := by decide +kernel
private lemma h3_4 : C44976 3 4 (-3636016) = true := by decide +kernel
private lemma h3_5 : C44976 3 5 (-16530) = true := by decide +kernel
private lemma h3_6 : C44976 3 6 4207 = true := by decide +kernel
private lemma h3_7 : C44976 3 7 33 = true := by decide +kernel
private lemma cap44976RBlk_chk_3 : cap44976BlkCheck (cap44976RBlks.getD 3 cap44976RBlkDef) = true :=
  cap44976BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h3_0 h3_1 h3_2 h3_3 h3_4 h3_5 h3_6 h3_7 (by decide +kernel)
private lemma h4_0 : C44976 4 0 104873762259840 = true := by decide +kernel
private lemma h4_1 : C44976 4 1 (-25928993627827) = true := by decide +kernel
private lemma h4_2 : C44976 4 2 5836216990 = true := by decide +kernel
private lemma h4_3 : C44976 4 3 (-534790860) = true := by decide +kernel
private lemma h4_4 : C44976 4 4 (-7090534) = true := by decide +kernel
private lemma h4_5 : C44976 4 5 95768 = true := by decide +kernel
private lemma h4_6 : C44976 4 6 12136 = true := by decide +kernel
private lemma h4_7 : C44976 4 7 (-352) = true := by decide +kernel
private lemma cap44976RBlk_chk_4 : cap44976BlkCheck (cap44976RBlks.getD 4 cap44976RBlkDef) = true :=
  cap44976BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h4_0 h4_1 h4_2 h4_3 h4_4 h4_5 h4_6 h4_7 (by decide +kernel)
private lemma h5_0 : C44976 5 0 52802077380663 = true := by decide +kernel
private lemma h5_1 : C44976 5 1 (-13702733311334) = true := by decide +kernel
private lemma h5_2 : C44976 5 2 5229861504 = true := by decide +kernel
private lemma h5_3 : C44976 5 3 (-374078341) = true := by decide +kernel
private lemma h5_4 : C44976 5 4 (-3644394) = true := by decide +kernel
private lemma h5_5 : C44976 5 5 171568 = true := by decide +kernel
private lemma h5_6 : C44976 5 6 8219 = true := by decide +kernel
private lemma h5_7 : C44976 5 7 (-509) = true := by decide +kernel
private lemma cap44976RBlk_chk_5 : cap44976BlkCheck (cap44976RBlks.getD 5 cap44976RBlkDef) = true :=
  cap44976BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h5_0 h5_1 h5_2 h5_3 h5_4 h5_5 h5_6 h5_7 (by decide +kernel)
private lemma h6_0 : C44976 6 0 39261235286032 = true := by decide +kernel
private lemma h6_1 : C44976 6 1 (-10480359743302) = true := by decide +kernel
private lemma h6_2 : C44976 6 2 6517049071 = true := by decide +kernel
private lemma h6_3 : C44976 6 3 (-313385731) = true := by decide +kernel
private lemma h6_4 : C44976 6 4 (-1900858) = true := by decide +kernel
private lemma h6_5 : C44976 6 5 212359 = true := by decide +kernel
private lemma h6_6 : C44976 6 6 5596 = true := by decide +kernel
private lemma h6_7 : C44976 6 7 (-541) = true := by decide +kernel
private lemma cap44976RBlk_chk_6 : cap44976BlkCheck (cap44976RBlks.getD 6 cap44976RBlkDef) = true :=
  cap44976BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h6_0 h6_1 h6_2 h6_3 h6_4 h6_5 h6_6 h6_7 (by decide +kernel)
private lemma h7_0 : C44976 7 0 78982127286606 = true := by decide +kernel
private lemma h7_1 : C44976 7 1 (-21900786530656) = true := by decide +kernel
private lemma h7_2 : C44976 7 2 25950644281 = true := by decide +kernel
private lemma h7_3 : C44976 7 3 (-653994311) = true := by decide +kernel
private lemma h7_4 : C44976 7 4 1445473 = true := by decide +kernel
private lemma h7_5 : C44976 7 5 697019 = true := by decide +kernel
private lemma h7_6 : C44976 7 6 3585 = true := by decide +kernel
private lemma h7_7 : C44976 7 7 (-1311) = true := by decide +kernel
private lemma cap44976RBlk_chk_7 : cap44976BlkCheck (cap44976RBlks.getD 7 cap44976RBlkDef) = true :=
  cap44976BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h7_0 h7_1 h7_2 h7_3 h7_4 h7_5 h7_6 h7_7 (by decide +kernel)
private lemma h8_0 : C44976 8 0 1586856411400 = true := by decide +kernel
private lemma h8_1 : C44976 8 1 (-452163744496) = true := by decide +kernel
private lemma h8_2 : C44976 8 2 772683860 = true := by decide +kernel
private lemma h8_3 : C44976 8 3 (-12460276) = true := by decide +kernel
private lemma h8_4 : C44976 8 4 139327 = true := by decide +kernel
private lemma h8_5 : C44976 8 5 17854 = true := by decide +kernel
private lemma h8_6 : C44976 8 6 (-110) = true := by decide +kernel
private lemma h8_7 : C44976 8 7 (-26) = true := by decide +kernel
private lemma cap44976RBlk_chk_8 : cap44976BlkCheck (cap44976RBlks.getD 8 cap44976RBlkDef) = true :=
  cap44976BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h8_0 h8_1 h8_2 h8_3 h8_4 h8_5 h8_6 h8_7 (by decide +kernel)
private lemma h9_0 : C44976 9 0 71186022852749 = true := by decide +kernel
private lemma h9_1 : C44976 9 1 (-20850816217463) = true := by decide +kernel
private lemma h9_2 : C44976 9 2 49838993516 = true := by decide +kernel
private lemma h9_3 : C44976 9 3 (-456161187) = true := by decide +kernel
private lemma h9_4 : C44976 9 4 12998563 = true := by decide +kernel
private lemma h9_5 : C44976 9 5 933243 = true := by decide +kernel
private lemma h9_6 : C44976 9 6 (-16345) = true := by decide +kernel
private lemma h9_7 : C44976 9 7 (-802) = true := by decide +kernel
private lemma cap44976RBlk_chk_9 : cap44976BlkCheck (cap44976RBlks.getD 9 cap44976RBlkDef) = true :=
  cap44976BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h9_0 h9_1 h9_2 h9_3 h9_4 h9_5 h9_6 h9_7 (by decide +kernel)
private lemma h10_0 : C44976 10 0 1813845522575 = true := by decide +kernel
private lemma h10_1 : C44976 10 1 (-547017793668) = true := by decide +kernel
private lemma h10_2 : C44976 10 2 1732360227 = true := by decide +kernel
private lemma h10_3 : C44976 10 3 (-7789978) = true := by decide +kernel
private lemma h10_4 : C44976 10 4 533829 = true := by decide +kernel
private lemma h10_5 : C44976 10 5 26440 = true := by decide +kernel
private lemma h10_6 : C44976 10 6 (-755) = true := by decide +kernel
private lemma h10_7 : C44976 10 7 (-8) = true := by decide +kernel
private lemma cap44976RBlk_chk_10 : cap44976BlkCheck (cap44976RBlks.getD 10 cap44976RBlkDef) = true :=
  cap44976BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h10_0 h10_1 h10_2 h10_3 h10_4 h10_5 h10_6 h10_7 (by decide +kernel)

lemma cap44976RBlks_all_chk : ∀ blk ∈ cap44976RBlks, cap44976BlkCheck blk = true := by
  intro blk hblk
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hblk
  have hlen : cap44976RBlks.length = 11 := by decide
  have hk' : k < 11 := by omega
  have hget : cap44976RBlks[k]'hk = cap44976RBlks.getD k cap44976RBlkDef := by
    rw [List.getD_eq_getElem _ _ hk]
  rw [hget]
  match k, hk' with
  | 0, _ => exact cap44976RBlk_chk_0
  | 1, _ => exact cap44976RBlk_chk_1
  | 2, _ => exact cap44976RBlk_chk_2
  | 3, _ => exact cap44976RBlk_chk_3
  | 4, _ => exact cap44976RBlk_chk_4
  | 5, _ => exact cap44976RBlk_chk_5
  | 6, _ => exact cap44976RBlk_chk_6
  | 7, _ => exact cap44976RBlk_chk_7
  | 8, _ => exact cap44976RBlk_chk_8
  | 9, _ => exact cap44976RBlk_chk_9
  | 10, _ => exact cap44976RBlk_chk_10
  | _ + 11, h => omega

private def cap44976RBd32List : List (List ℤ) := [
  [1081632275355893947, 144128155812058705997, 1103219896182718401204, 2894704764862570500491, 2308885885441503001490, 2044008871505736345464, 4902661688519383377823, 11779631982656103526060, 10059481375738036862727, 4394225468084345986115, 1462882619298601296420],
  [144128155812058693199, 21903282540224014145833, 178585761876036743254234, 467489976496605973776581, 397012213308154817176040, 344802436716608874285918, 776756398318099859455993, 1841410939314213478134904, 1616802175228285466126892, 713866823316752538322727, 204186856451373194677975],
  [1103219896182718298739, 178585761876036743154946, 1495375584084333692805477, 3910785980159172119218749, 3403158119848708014939475, 2934343256437974373651988, 6446955695445180505662393, 15197217314816986287194247, 13498912224206383055351638, 5986127478147676945910859, 1600395031143445441914629],
  [2894704764862570227673, 467489976496605973518131, 3910785980159172119100239, 10228044296012648572196207, 8892908447625567381928146, 7669688785927692728933915, 16865665957259548396438340, 39764916212860775626354971, 35306715544806250686932844, 15654437955368037048840307, 4195448330879052708139504],
  [2308885885441502780889, 397012213308154816956718, 3403158119848708014856334, 8892908447625567381975410, 7899100733505684217672860, 6770005016808358684281884, 14560097827467076626714444, 34151999379007569188221260, 30644058058963899788695921, 13639941256465507916026129, 3428972516082737443343867],
  [2044008871505736151895, 344802436716608874086725, 2934343256437974373557897, 7669688785927692728914512, 6770005016808358684223953, 5813248363942448342814235, 12583904688701550132894305, 29561989954650384067398726, 26442594609047089847151552, 11756555685316630294061354, 3012956297283860068574363],
  [4902661688519382916731, 776756398318099859004724, 6446955695445180505360139, 16865665957259548396172316, 14560097827467076626426630, 12583904688701550132745920, 27875587858225821109070374, 65833636741854581770794837, 58252960721541628286617932, 25795572803061230003969837, 7054324347574188772118580],
  [11779631982656102437497, 1841410939314213477031169, 15197217314816986286348774, 39764916212860775625389860, 34151999379007569187271806, 29561989954650384066790959, 65833636741854581770250776, 155666071982491331171620342, 137402610039791900974803277, 60788585076615626667385745, 16864158432431594242943710],
  [10059481375738035925677, 1616802175228285465176187, 13498912224206383054650289, 35306715544806250686194217, 30644058058963899787935685, 26442594609047089846698324, 58252960721541628286314865, 137402610039791900975195377, 121894454457605655400119556, 54028974218021586042479757, 14553040108313090465055165],
  [4394225468084345580032, 713866823316752537903968, 5986127478147676945628470, 15654437955368037048561877, 13639941256465507915737378, 11756555685316630293897278, 25795572803061230003913432, 60788585076615626667752616, 54028974218021586042650101, 23964878169789156965094901, 6383268882508046108664926],
  [1462882619298601163586, 204186856451373194566614, 1600395031143445441894678, 4195448330879052708226242, 3428972516082737443422975, 3012956297283860068653105, 7054324347574188772378086, 16864158432431594243712580, 14553040108313090465705157, 6383268882508046108935963, 2010364872643674470370851]
]
def cap44976RBd32 (s₁ s₂ : Fin 11) : ℤ := (cap44976RBd32List.getD s₁.1 []).getD s₂.1 0

lemma cap44976RBd32_nn : ∀ s₁ s₂ : Fin 11, 0 ≤ cap44976RBd32 s₁ s₂ := by decide +kernel

private def cap44976RowLe : List ℤ → List ℤ → Bool
  | [], _ => true
  | a :: as, b :: bs => decide (a ≤ b) && cap44976RowLe as bs
  | _ :: _, [] => false

private def cap44976MatLe : List (List ℤ) → List (List ℤ) → Bool
  | [], _ => true
  | r :: rs, s :: ss => cap44976RowLe r s && cap44976MatLe rs ss
  | _ :: _, [] => false

private lemma cap44976RowLe_getD : ∀ (r s : List ℤ) (j : ℕ),
    cap44976RowLe r s = true → 0 ≤ s.getD j 0 → r.getD j 0 ≤ s.getD j 0
  | [], _, _, _, h0 => by simpa using h0
  | a :: as, b :: bs, 0, h, _ => by
      simp only [cap44976RowLe, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa using h.1
  | a :: as, b :: bs, j + 1, h, h0 => by
      simp only [cap44976RowLe, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa using cap44976RowLe_getD as bs j h.2 (by simpa using h0)
  | _ :: _, [], _, h, _ => by simp [cap44976RowLe] at h

private lemma cap44976MatLe_get : ∀ (A B : List (List ℤ)) (i j : ℕ),
    cap44976MatLe A B = true → 0 ≤ (B.getD i []).getD j 0 →
    (A.getD i []).getD j 0 ≤ (B.getD i []).getD j 0
  | [], _, _, _, _, h0 => by simpa using h0
  | r :: rs, s :: ss, 0, j, h, h0 => by
      simp only [cap44976MatLe, Bool.and_eq_true] at h
      simpa using cap44976RowLe_getD r s j h.1 (by simpa using h0)
  | r :: rs, s :: ss, i + 1, j, h, h0 => by
      simp only [cap44976MatLe, Bool.and_eq_true] at h
      simpa using cap44976MatLe_get rs ss i j h.2 (by simpa using h0)
  | _ :: _, [], _, _, h, _ => by simp [cap44976MatLe] at h

private lemma cap44976L1Fold_ok : cap44976MatLe (cap44976L1Fold cap44976RBlks_0) cap44976RBd32List = true := by decide +kernel

lemma cap44976RBd32_sum_ok : ∀ s₁ s₂ : Fin 11, (cap44976RBlks.map (fun b => cdivNat (cap44976BlkL1 b s₁ s₂) 1000000000000)).sum ≤ cap44976RBd32 s₁ s₂ := by
  intro s₁ s₂
  have hle : cap44976MatGet (cap44976L1Fold cap44976RBlks_0) s₁ s₂ ≤ cap44976RBd32 s₁ s₂ :=
    cap44976MatLe_get (cap44976L1Fold cap44976RBlks_0) cap44976RBd32List s₁.1 s₂.1 cap44976L1Fold_ok (cap44976RBd32_nn s₁ s₂)
  have hfold := cap44976MatGet_foldl cap44976RBlks_0 [] s₁ s₂
  have h0 : cap44976MatGet [] s₁ s₂ = 0 := by simp [cap44976MatGet]
  change (cap44976RBlks_0.map (fun b => cdivNat (cap44976BlkL1 b s₁ s₂) 1000000000000)).sum ≤ cap44976RBd32 s₁ s₂
  unfold cap44976L1Fold at hle
  linarith

end PrimeGap186PhysicalIntegralBounds
