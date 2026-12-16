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
  ⟨84931, 85094, 85012, 82, 4, (0, 0, 1, 21), (1, 21, 1, 29), (1, 29, 1, 31), 35746303725250848241916033765843987071⟩,
  ⟨85094, 85162, 85128, 34, 4, (0, 0, 1, 20), (1, 20, 1, 29), (1, 29, 1, 31), 14717308966748054203749064908378319868⟩,
  ⟨85162, 85471, 85316, 155, 4, (0, 0, 1, 20), (1, 20, 1, 29), (1, 29, 1, 31), 65419219774229422950920254388704150342⟩,
  ⟨85471, 85552, 85511, 41, 4, (0, 0, 1, 20), (1, 20, 1, 28), (1, 28, 1, 31), 16751238115267767184578555732971969524⟩,
  ⟨85552, 85666, 85609, 57, 4, (0, 0, 1, 19), (1, 19, 1, 28), (1, 28, 1, 31), 23294570811563337787797921468228578055⟩,
  ⟨85666, 85964, 85815, 149, 4, (0, 0, 1, 19), (1, 19, 1, 28), (1, 28, 1, 30), 59332195437960981747663440215879686708⟩,
  ⟨85964, 86335, 86149, 186, 4, (0, 0, 1, 18), (1, 18, 1, 28), (1, 28, 1, 30), 70691913497583567797005383396745317486⟩,
  ⟨86335, 86526, 86430, 96, 4, (0, 0, 1, 17), (1, 17, 1, 28), (1, 28, 1, 30), 35013733856763570795186092482626321960⟩,
  ⟨86526, 86670, 86598, 72, 4, (0, 0, 1, 17), (1, 17, 1, 27), (1, 27, 1, 30), 25775749185538501785616720844361257374⟩,
  ⟨86670, 86965, 86817, 148, 4, (0, 0, 1, 16), (1, 16, 1, 27), (1, 27, 1, 30), 51132677089171866594737159700628385591⟩,
  ⟨86965, 86971, 86968, 3, 4, (0, 0, 1, 16), (1, 16, 1, 27), (1, 27, 1, 29), 1016669607518041736625105945209356759⟩,
  ⟨86971, 87195, 87083, 112, 4, (0, 0, 1, 15), (1, 15, 1, 27), (1, 27, 1, 29), 37290972403582642618404983063748262668⟩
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
    (cap44781RBlks.map (fun b => b.lo)).sum = 436182552471178603444200715913325593406 := by
  decide +kernel

private lemma cap44781RBlk_chk_0_a : cap44781BlkCheck (cap44781RBlks.getD 0 cap44781RBlkDef) = true := by decide +kernel
private lemma cap44781RBlk_chk_0_b : cap44781BlkCheck (cap44781RBlks.getD 1 cap44781RBlkDef) = true := by decide +kernel
private lemma cap44781RBlk_chk_0 : (List.range 2).all (fun j => cap44781BlkCheck (cap44781RBlks.getD (0 + j) cap44781RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap44781RBlk_chk_0_a, cap44781RBlk_chk_0_b⟩
private lemma cap44781RBlk_chk_1_a : cap44781BlkCheck (cap44781RBlks.getD 2 cap44781RBlkDef) = true := by decide +kernel
private lemma cap44781RBlk_chk_1_b : cap44781BlkCheck (cap44781RBlks.getD 3 cap44781RBlkDef) = true := by decide +kernel
private lemma cap44781RBlk_chk_1 : (List.range 2).all (fun j => cap44781BlkCheck (cap44781RBlks.getD (2 + j) cap44781RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap44781RBlk_chk_1_a, cap44781RBlk_chk_1_b⟩
private lemma cap44781RBlk_chk_2_a : cap44781BlkCheck (cap44781RBlks.getD 4 cap44781RBlkDef) = true := by decide +kernel
private lemma cap44781RBlk_chk_2_b : cap44781BlkCheck (cap44781RBlks.getD 5 cap44781RBlkDef) = true := by decide +kernel
private lemma cap44781RBlk_chk_2 : (List.range 2).all (fun j => cap44781BlkCheck (cap44781RBlks.getD (4 + j) cap44781RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap44781RBlk_chk_2_a, cap44781RBlk_chk_2_b⟩
private lemma cap44781RBlk_chk_3_a : cap44781BlkCheck (cap44781RBlks.getD 6 cap44781RBlkDef) = true := by decide +kernel
private lemma cap44781RBlk_chk_3_b : cap44781BlkCheck (cap44781RBlks.getD 7 cap44781RBlkDef) = true := by decide +kernel
private lemma cap44781RBlk_chk_3 : (List.range 2).all (fun j => cap44781BlkCheck (cap44781RBlks.getD (6 + j) cap44781RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap44781RBlk_chk_3_a, cap44781RBlk_chk_3_b⟩
private lemma cap44781RBlk_chk_4_a : cap44781BlkCheck (cap44781RBlks.getD 8 cap44781RBlkDef) = true := by decide +kernel
private lemma cap44781RBlk_chk_4_b : cap44781BlkCheck (cap44781RBlks.getD 9 cap44781RBlkDef) = true := by decide +kernel
private lemma cap44781RBlk_chk_4 : (List.range 2).all (fun j => cap44781BlkCheck (cap44781RBlks.getD (8 + j) cap44781RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap44781RBlk_chk_4_a, cap44781RBlk_chk_4_b⟩
private lemma cap44781RBlk_chk_5_a : cap44781BlkCheck (cap44781RBlks.getD 10 cap44781RBlkDef) = true := by decide +kernel
private lemma cap44781RBlk_chk_5_b : cap44781BlkCheck (cap44781RBlks.getD 11 cap44781RBlkDef) = true := by decide +kernel
private lemma cap44781RBlk_chk_5 : (List.range 2).all (fun j => cap44781BlkCheck (cap44781RBlks.getD (10 + j) cap44781RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap44781RBlk_chk_5_a, cap44781RBlk_chk_5_b⟩

lemma cap44781RBlks_all_chk : ∀ blk ∈ cap44781RBlks, cap44781BlkCheck blk = true := by
  have hlen : cap44781RBlks.length = 12 := by decide
  intro blk hblk
  rcases List.mem_iff_getElem.mp hblk with ⟨k, hk, rfl⟩
  rw [← List.getD_eq_getElem cap44781RBlks cap44781RBlkDef hk]
  by_cases h_0_6 : k < 6
  · by_cases h_0_3 : k < 2
    · have h := List.all_eq_true.mp cap44781RBlk_chk_0 (k - 0) (List.mem_range.mpr (by omega))
      rwa [show 0 + (k - 0) = k by omega] at h
    · by_cases h_1_3 : k < 4
      · have h := List.all_eq_true.mp cap44781RBlk_chk_1 (k - 2) (List.mem_range.mpr (by omega))
        rwa [show 2 + (k - 2) = k by omega] at h
      · have h := List.all_eq_true.mp cap44781RBlk_chk_2 (k - 4) (List.mem_range.mpr (by omega))
        rwa [show 4 + (k - 4) = k by omega] at h
  · by_cases h_3_6 : k < 8
    · have h := List.all_eq_true.mp cap44781RBlk_chk_3 (k - 6) (List.mem_range.mpr (by omega))
      rwa [show 6 + (k - 6) = k by omega] at h
    · by_cases h_4_6 : k < 10
      · have h := List.all_eq_true.mp cap44781RBlk_chk_4 (k - 8) (List.mem_range.mpr (by omega))
        rwa [show 8 + (k - 8) = k by omega] at h
      · have h := List.all_eq_true.mp cap44781RBlk_chk_5 (k - 10) (List.mem_range.mpr (by omega))
        rwa [show 10 + (k - 10) = k by omega] at h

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
