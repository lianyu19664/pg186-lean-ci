import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap44781PeA
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap44781PeB

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186 Complex

def cap44781PeMain : List (ℕ × List CBox) := cap44781PeMainA ++ cap44781PeMainB

private def cap44781MaskBox : ℕ → IBox
  | 0 => maskOneBox | 1 => maskAlphaPlusBox | 2 => maskNegC2Box | 3 => maskC1Box | _ => maskC0Box

private structure Cap44781RBlk where
  a : ℕ
  b : ℕ
  rc : ℕ
  W : ℕ
  mid : ℕ
  sh0 : ℕ × ℕ × ℕ × ℕ
  sh1 : ℕ × ℕ × ℕ × ℕ
  sh2 : ℕ × ℕ × ℕ × ℕ
  lo : ℤ

private def cap44781RBlkDef : Cap44781RBlk := ⟨0, 0, 0, 1, 0, (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), 0⟩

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
private def cap44781RBlks : List Cap44781RBlk := cap44781RBlks_0

private def cap44781BlkL1 (blk : Cap44781RBlk) (s₁ s₂ : Fin 11) : ℤ :=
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
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rfl

private lemma cap44781MatGet_blkL1Mat (blk : Cap44781RBlk) (s₁ s₂ : Fin 11) :
    cap44781MatGet (cap44781BlkL1Mat blk) s₁ s₂ = cdivNat (cap44781BlkL1 blk s₁ s₂) 1000000000000 := by
  unfold cap44781MatGet cap44781BlkL1Mat cap44781BlkL1
  dsimp only
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rfl

private lemma cap44781MatGet_foldl (xs : List Cap44781RBlk) (init : List (List ℤ)) (s₁ s₂ : Fin 11) :
    cap44781MatGet (xs.foldl (fun acc b => cap44781MatAdd acc (cap44781BlkL1Mat b)) init) s₁ s₂ =
      cap44781MatGet init s₁ s₂ + (xs.map (fun b => cdivNat (cap44781BlkL1 b s₁ s₂) 1000000000000)).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, cap44781MatGet_add, cap44781MatGet_blkL1Mat]
    ring

private def cap44781BlkCheck (blk : Cap44781RBlk) : Bool :=
  let r012 := k012PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2 blk.a blk.b blk.rc blk.W 10
  let ev := evalBlockMChunk10Tight blk.a blk.b blk.rc blk.W 10 16 35 (cap44781MaskBox blk.mid) r012.1 r012.2.1 cap44781PeMain
  decide (blk.lo ≤ ev.lo)

private def cap44781BlkMetaOk (blk : Cap44781RBlk) : Bool :=
  decide (blk.a ≤ blk.b) && (decide (0 < blk.W) && (decide (blk.b ≤ 98264) && (decide (blk.W ≤ 1400) && (decide (blk.rc ≤ blk.a + blk.W) && (decide (blk.b ≤ blk.rc + blk.W + 1) && ((decide (blk.mid = 4) && (decide (84931 ≤ blk.a) && (decide (blk.b ≤ 87195)))) && (checkMpRadialEval 0 blk.sh0.1 blk.sh0.2.1 0 blk.a blk.b && (checkMpRadialEval 0 blk.sh0.2.2.1 blk.sh0.2.2.2 89197 blk.a blk.b && (checkMpRadialEval 1 blk.sh1.1 blk.sh1.2.1 89197 blk.a blk.b && (checkMpRadialEval 1 blk.sh1.2.2.1 blk.sh1.2.2.2 95599 blk.a blk.b && (checkMpRadialEval 2 blk.sh2.1 blk.sh2.2.1 95599 blk.a blk.b && (checkMpRadialEval 2 blk.sh2.2.2.1 blk.sh2.2.2.2 98264 blk.a blk.b))))))))))))

private lemma cap44781RBlks_meta :
    0 < cap44781RBlks.length ∧
    (cap44781RBlks.getD 0 cap44781RBlkDef).a = 84931 ∧
    (cap44781RBlks.getD (cap44781RBlks.length - 1) cap44781RBlkDef).b = 87195 ∧
    (List.range (cap44781RBlks.length - 1)).all (fun i =>
      decide ((cap44781RBlks.getD i cap44781RBlkDef).b = (cap44781RBlks.getD (i + 1) cap44781RBlkDef).a)) = true ∧
    cap44781RBlks.all cap44781BlkMetaOk = true ∧
    (cap44781RBlks.map (fun b => b.lo)).sum = 436182552471178603444200715913325593406 := by
  decide +kernel

private lemma cap44781RBlk_chk_0 : (List.range 2).all (fun j => cap44781BlkCheck (cap44781RBlks.getD (0 + j) cap44781RBlkDef)) = true := by decide +kernel
private lemma cap44781RBlk_chk_1 : (List.range 2).all (fun j => cap44781BlkCheck (cap44781RBlks.getD (2 + j) cap44781RBlkDef)) = true := by decide +kernel
private lemma cap44781RBlk_chk_2 : (List.range 2).all (fun j => cap44781BlkCheck (cap44781RBlks.getD (4 + j) cap44781RBlkDef)) = true := by decide +kernel
private lemma cap44781RBlk_chk_3 : (List.range 2).all (fun j => cap44781BlkCheck (cap44781RBlks.getD (6 + j) cap44781RBlkDef)) = true := by decide +kernel
private lemma cap44781RBlk_chk_4 : (List.range 2).all (fun j => cap44781BlkCheck (cap44781RBlks.getD (8 + j) cap44781RBlkDef)) = true := by decide +kernel
private lemma cap44781RBlk_chk_5 : (List.range 2).all (fun j => cap44781BlkCheck (cap44781RBlks.getD (10 + j) cap44781RBlkDef)) = true := by decide +kernel

private lemma cap44781RBlks_all_chk : ∀ blk ∈ cap44781RBlks, cap44781BlkCheck blk = true := by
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
private def cap44781RBd32 (s₁ s₂ : Fin 11) : ℤ := (cap44781RBd32List.getD s₁.1 []).getD s₂.1 0

private lemma cap44781RBd32_nn : ∀ s₁ s₂ : Fin 11, 0 ≤ cap44781RBd32 s₁ s₂ := by decide +kernel

private lemma cap44781L1Fold_ok : (List.finRange 11).all (fun s₁ => (List.finRange 11).all (fun s₂ => decide (cap44781MatGet (cap44781L1Fold cap44781RBlks_0) s₁ s₂ ≤ cap44781RBd32 s₁ s₂))) = true := by decide +kernel

private lemma cap44781RBd32_sum_ok : ∀ s₁ s₂ : Fin 11, (cap44781RBlks.map (fun b => cdivNat (cap44781BlkL1 b s₁ s₂) 1000000000000)).sum ≤ cap44781RBd32 s₁ s₂ := by
  intro s₁ s₂
  have hle := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp cap44781L1Fold_ok s₁ (List.mem_finRange s₁)) s₂ (List.mem_finRange s₂))
  have hfold := cap44781MatGet_foldl cap44781RBlks_0 [] s₁ s₂
  have h0 : cap44781MatGet [] s₁ s₂ = 0 := by simp [cap44781MatGet]
  change (cap44781RBlks_0.map (fun b => cdivNat (cap44781BlkL1 b s₁ s₂) 1000000000000)).sum ≤ cap44781RBd32 s₁ s₂
  unfold cap44781L1Fold at hle
  linarith

private lemma cap44781PeMain_mem :
    ∀ pair ∈ cap44781PeMain, pair.1 < 112 ∧ ∀ e < 13,
      (pair.2.getD e (CBox.ofIBox (IBox.ofInt 0))).mem
        (((10 : ℝ) ^ e : ℂ) * shellGenPolyN 87195 (fun j => 8 * normWeight 44781 j) e
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1)) := by
  intro pair hp
  rcases List.mem_append.mp hp with hA | hB
  · exact cap44781PeMainA_mem pair hA
  · exact cap44781PeMainB_mem pair hB

private lemma cap44781PeMain_idx : cap44781PeMain.map Prod.fst = List.range 94 := by decide +kernel

private noncomputable def cap44781MaskVal : ℕ → ℝ
  | 0 => 1 | 1 => jAlphaPlus | 2 => -jC2 | 3 => jC1 | _ => jC0

private lemma cap44781Mask_mem (id : ℕ) : (cap44781MaskBox id).mem (cap44781MaskVal id) := by
  match id with
  | 0 => exact mem_maskOneBox
  | 1 => exact mem_maskAlphaPlusBox
  | 2 => exact mem_maskNegC2Box
  | 3 => exact mem_maskC1Box
  | _ + 4 => exact mem_maskC0Box

private lemma cap44781Mask_eq (id a b : ℕ) (h : id = 4 ∧ 84931 ≤ a ∧ b ≤ 87195) :
    ∀ r ∈ Finset.Ico a b, (if 84931 ≤ r ∧ r < 87195 then jC0 else 0) = cap44781MaskVal id := by
  intro r hr; rw [Finset.mem_Ico] at hr; rcases h with ⟨rfl, ha, hb⟩
  simp [cap44781MaskVal, show 84931 ≤ r ∧ r < 87195 by omega]

private def cap44781Mid1List : List ℤ := [1357800453186454, 1111801254556981, 911350860651245, 747834196689249, 614299942829909, 505132636089020, 415790585867739, 342596127744723, 282568292229072, 233287969218214, 192789810172236, 159475390189546, 132043254972425, 109432598372187, 90777954474493, 75372450413467, 62638147196629, 52102051236744, 43376647340748, 36144146118081, 30143700628621, 25160986198742, 21019733490716, 17574837033747, 14706725757434, 12316784869780, 10323610835370, 8659944667541, 7270164171971, 6108230564246, 5136001643228, 4321852303543, 3639538685953, 3067263584394, 2586907763534, 2183396963918, 1844179337498, 1558795518548, 1318522791651, 1116080801131, 945388248244, 801361429112, 679747201327, 576984761618, 490090644263, 416563220042]
private def cap44781Mid1Bound (m : ℕ) : ℤ := cap44781Mid1List.getD (m - 94) 0

private lemma cap44781Mid1_chk_0 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44781RBd32 (evalCapPeMidFull140 (94 + (0 + j)) cap44781TailBlocks)).hi ≤ cap44781Mid1Bound (94 + (0 + j)))) = true := by decide +kernel
private lemma cap44781Mid1_chk_1 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44781RBd32 (evalCapPeMidFull140 (94 + (2 + j)) cap44781TailBlocks)).hi ≤ cap44781Mid1Bound (94 + (2 + j)))) = true := by decide +kernel
private lemma cap44781Mid1_chk_2 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44781RBd32 (evalCapPeMidFull140 (94 + (4 + j)) cap44781TailBlocks)).hi ≤ cap44781Mid1Bound (94 + (4 + j)))) = true := by decide +kernel
private lemma cap44781Mid1_chk_3 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44781RBd32 (evalCapPeMidFull140 (94 + (6 + j)) cap44781TailBlocks)).hi ≤ cap44781Mid1Bound (94 + (6 + j)))) = true := by decide +kernel
private lemma cap44781Mid1_chk_4 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44781RBd32 (evalCapPeMidFull140 (94 + (8 + j)) cap44781TailBlocks)).hi ≤ cap44781Mid1Bound (94 + (8 + j)))) = true := by decide +kernel
private lemma cap44781Mid1_chk_5 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44781RBd32 (evalCapPeMidFull140 (94 + (10 + j)) cap44781TailBlocks)).hi ≤ cap44781Mid1Bound (94 + (10 + j)))) = true := by decide +kernel
private lemma cap44781Mid1_chk_6 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44781RBd32 (evalCapPeMidFull140 (94 + (12 + j)) cap44781TailBlocks)).hi ≤ cap44781Mid1Bound (94 + (12 + j)))) = true := by decide +kernel
private lemma cap44781Mid1_chk_7 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44781RBd32 (evalCapPeMidFull140 (94 + (14 + j)) cap44781TailBlocks)).hi ≤ cap44781Mid1Bound (94 + (14 + j)))) = true := by decide +kernel
private lemma cap44781Mid1_chk_8 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44781RBd32 (evalCapPeMidFull140 (94 + (16 + j)) cap44781TailBlocks)).hi ≤ cap44781Mid1Bound (94 + (16 + j)))) = true := by decide +kernel
private lemma cap44781Mid1_chk_9 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44781RBd32 (evalCapPeMidFull140 (94 + (18 + j)) cap44781TailBlocks)).hi ≤ cap44781Mid1Bound (94 + (18 + j)))) = true := by decide +kernel
private lemma cap44781Mid1_chk_10 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44781RBd32 (evalCapPeMidFull140 (94 + (20 + j)) cap44781TailBlocks)).hi ≤ cap44781Mid1Bound (94 + (20 + j)))) = true := by decide +kernel
private lemma cap44781Mid1_chk_11 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44781RBd32 (evalCapPeMidFull140 (94 + (22 + j)) cap44781TailBlocks)).hi ≤ cap44781Mid1Bound (94 + (22 + j)))) = true := by decide +kernel
private lemma cap44781Mid1_chk_12 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44781RBd32 (evalCapPeMidFull140 (94 + (24 + j)) cap44781TailBlocks)).hi ≤ cap44781Mid1Bound (94 + (24 + j)))) = true := by decide +kernel
private lemma cap44781Mid1_chk_13 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44781RBd32 (evalCapPeMidFull140 (94 + (26 + j)) cap44781TailBlocks)).hi ≤ cap44781Mid1Bound (94 + (26 + j)))) = true := by decide +kernel
private lemma cap44781Mid1_chk_14 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44781RBd32 (evalCapPeMidFull140 (94 + (28 + j)) cap44781TailBlocks)).hi ≤ cap44781Mid1Bound (94 + (28 + j)))) = true := by decide +kernel
private lemma cap44781Mid1_chk_15 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44781RBd32 (evalCapPeMidFull140 (94 + (30 + j)) cap44781TailBlocks)).hi ≤ cap44781Mid1Bound (94 + (30 + j)))) = true := by decide +kernel
private lemma cap44781Mid1_chk_16 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44781RBd32 (evalCapPeMidFull140 (94 + (32 + j)) cap44781TailBlocks)).hi ≤ cap44781Mid1Bound (94 + (32 + j)))) = true := by decide +kernel
private lemma cap44781Mid1_chk_17 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44781RBd32 (evalCapPeMidFull140 (94 + (34 + j)) cap44781TailBlocks)).hi ≤ cap44781Mid1Bound (94 + (34 + j)))) = true := by decide +kernel
private lemma cap44781Mid1_chk_18 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44781RBd32 (evalCapPeMidFull140 (94 + (36 + j)) cap44781TailBlocks)).hi ≤ cap44781Mid1Bound (94 + (36 + j)))) = true := by decide +kernel
private lemma cap44781Mid1_chk_19 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44781RBd32 (evalCapPeMidFull140 (94 + (38 + j)) cap44781TailBlocks)).hi ≤ cap44781Mid1Bound (94 + (38 + j)))) = true := by decide +kernel
private lemma cap44781Mid1_chk_20 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44781RBd32 (evalCapPeMidFull140 (94 + (40 + j)) cap44781TailBlocks)).hi ≤ cap44781Mid1Bound (94 + (40 + j)))) = true := by decide +kernel
private lemma cap44781Mid1_chk_21 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44781RBd32 (evalCapPeMidFull140 (94 + (42 + j)) cap44781TailBlocks)).hi ≤ cap44781Mid1Bound (94 + (42 + j)))) = true := by decide +kernel
private lemma cap44781Mid1_chk_22 : (List.range 2).all (fun j => decide ((evalMid1TermBoxMid cap44781RBd32 (evalCapPeMidFull140 (94 + (44 + j)) cap44781TailBlocks)).hi ≤ cap44781Mid1Bound (94 + (44 + j)))) = true := by decide +kernel

private lemma cap44781Mid1_all_ok : ∀ m ∈ Finset.Ico 94 140, (evalMid1TermBoxMid cap44781RBd32 (evalCapPeMidFull140 m cap44781TailBlocks)).hi ≤ cap44781Mid1Bound m := by
  intro m hm; rw [Finset.mem_Ico] at hm
  set i := m - 94
  have hmi : 94 + i = m := by omega
  rw [← hmi]
  by_cases h_0_23 : i < 22
  · by_cases h_0_11 : i < 10
    · by_cases h_0_5 : i < 4
      · by_cases h_0_2 : i < 2
        · have h := of_decide_eq_true (List.all_eq_true.mp cap44781Mid1_chk_0 (i - 0) (List.mem_range.mpr (by omega)))
          rwa [show 0 + (i - 0) = i by omega] at h
        · have h := of_decide_eq_true (List.all_eq_true.mp cap44781Mid1_chk_1 (i - 2) (List.mem_range.mpr (by omega)))
          rwa [show 2 + (i - 2) = i by omega] at h
      · by_cases h_2_5 : i < 6
        · have h := of_decide_eq_true (List.all_eq_true.mp cap44781Mid1_chk_2 (i - 4) (List.mem_range.mpr (by omega)))
          rwa [show 4 + (i - 4) = i by omega] at h
        · by_cases h_3_5 : i < 8
          · have h := of_decide_eq_true (List.all_eq_true.mp cap44781Mid1_chk_3 (i - 6) (List.mem_range.mpr (by omega)))
            rwa [show 6 + (i - 6) = i by omega] at h
          · have h := of_decide_eq_true (List.all_eq_true.mp cap44781Mid1_chk_4 (i - 8) (List.mem_range.mpr (by omega)))
            rwa [show 8 + (i - 8) = i by omega] at h
    · by_cases h_5_11 : i < 16
      · by_cases h_5_8 : i < 12
        · have h := of_decide_eq_true (List.all_eq_true.mp cap44781Mid1_chk_5 (i - 10) (List.mem_range.mpr (by omega)))
          rwa [show 10 + (i - 10) = i by omega] at h
        · by_cases h_6_8 : i < 14
          · have h := of_decide_eq_true (List.all_eq_true.mp cap44781Mid1_chk_6 (i - 12) (List.mem_range.mpr (by omega)))
            rwa [show 12 + (i - 12) = i by omega] at h
          · have h := of_decide_eq_true (List.all_eq_true.mp cap44781Mid1_chk_7 (i - 14) (List.mem_range.mpr (by omega)))
            rwa [show 14 + (i - 14) = i by omega] at h
      · by_cases h_8_11 : i < 18
        · have h := of_decide_eq_true (List.all_eq_true.mp cap44781Mid1_chk_8 (i - 16) (List.mem_range.mpr (by omega)))
          rwa [show 16 + (i - 16) = i by omega] at h
        · by_cases h_9_11 : i < 20
          · have h := of_decide_eq_true (List.all_eq_true.mp cap44781Mid1_chk_9 (i - 18) (List.mem_range.mpr (by omega)))
            rwa [show 18 + (i - 18) = i by omega] at h
          · have h := of_decide_eq_true (List.all_eq_true.mp cap44781Mid1_chk_10 (i - 20) (List.mem_range.mpr (by omega)))
            rwa [show 20 + (i - 20) = i by omega] at h
  · by_cases h_11_23 : i < 34
    · by_cases h_11_17 : i < 28
      · by_cases h_11_14 : i < 24
        · have h := of_decide_eq_true (List.all_eq_true.mp cap44781Mid1_chk_11 (i - 22) (List.mem_range.mpr (by omega)))
          rwa [show 22 + (i - 22) = i by omega] at h
        · by_cases h_12_14 : i < 26
          · have h := of_decide_eq_true (List.all_eq_true.mp cap44781Mid1_chk_12 (i - 24) (List.mem_range.mpr (by omega)))
            rwa [show 24 + (i - 24) = i by omega] at h
          · have h := of_decide_eq_true (List.all_eq_true.mp cap44781Mid1_chk_13 (i - 26) (List.mem_range.mpr (by omega)))
            rwa [show 26 + (i - 26) = i by omega] at h
      · by_cases h_14_17 : i < 30
        · have h := of_decide_eq_true (List.all_eq_true.mp cap44781Mid1_chk_14 (i - 28) (List.mem_range.mpr (by omega)))
          rwa [show 28 + (i - 28) = i by omega] at h
        · by_cases h_15_17 : i < 32
          · have h := of_decide_eq_true (List.all_eq_true.mp cap44781Mid1_chk_15 (i - 30) (List.mem_range.mpr (by omega)))
            rwa [show 30 + (i - 30) = i by omega] at h
          · have h := of_decide_eq_true (List.all_eq_true.mp cap44781Mid1_chk_16 (i - 32) (List.mem_range.mpr (by omega)))
            rwa [show 32 + (i - 32) = i by omega] at h
    · by_cases h_17_23 : i < 40
      · by_cases h_17_20 : i < 36
        · have h := of_decide_eq_true (List.all_eq_true.mp cap44781Mid1_chk_17 (i - 34) (List.mem_range.mpr (by omega)))
          rwa [show 34 + (i - 34) = i by omega] at h
        · by_cases h_18_20 : i < 38
          · have h := of_decide_eq_true (List.all_eq_true.mp cap44781Mid1_chk_18 (i - 36) (List.mem_range.mpr (by omega)))
            rwa [show 36 + (i - 36) = i by omega] at h
          · have h := of_decide_eq_true (List.all_eq_true.mp cap44781Mid1_chk_19 (i - 38) (List.mem_range.mpr (by omega)))
            rwa [show 38 + (i - 38) = i by omega] at h
      · by_cases h_20_23 : i < 42
        · have h := of_decide_eq_true (List.all_eq_true.mp cap44781Mid1_chk_20 (i - 40) (List.mem_range.mpr (by omega)))
          rwa [show 40 + (i - 40) = i by omega] at h
        · by_cases h_21_23 : i < 44
          · have h := of_decide_eq_true (List.all_eq_true.mp cap44781Mid1_chk_21 (i - 42) (List.mem_range.mpr (by omega)))
            rwa [show 42 + (i - 42) = i by omega] at h
          · have h := of_decide_eq_true (List.all_eq_true.mp cap44781Mid1_chk_22 (i - 44) (List.mem_range.mpr (by omega)))
            rwa [show 44 + (i - 44) = i by omega] at h

private lemma cap44781Mid1_sum : ∑ m ∈ Finset.Ico 94 140, cap44781Mid1Bound m = 7660582162665334 := by decide +kernel
private lemma cap44781Mid2_ok : (evalMid2BoundBox140 cap44781RBd32).hi ≤ 355131019 := by decide +kernel
private lemma cap44781Hi_ok : (evalHiBoundBox cap44781RBd32).hi ≤ 1429778659 := by decide +kernel
private lemma cap44781Alias_ok : (evalAliasBoundBox cap44781RBd32).hi ≤ 1510191130 := by decide +kernel

theorem cap44781_lower : (1001425966 : ℝ) / (10 : ℝ) ^ 9 ≤ jCapSum 87195 (normWeight 44781) jWeight44781 := by
  have hmeta := cap44781RBlks_meta
  have hW0 : ∀ s₁ s₂ r, r < 84931 ∨ 87195 ≤ r → jWeight44781 s₁ s₂ r = 0 := by
    intro s₁ s₂ r hr; unfold jWeight44781
    have hnot : ¬ (84931 ≤ r ∧ r < 87195) := by omega
    simp [hnot]
  have hblk_re : ∀ b ∈ cap44781RBlks.map (fun blk => (blk.a, blk.b, blk.lo)),
      (b.2.2 : ℝ) / (iScale : ℝ) ≤
      (cap44781PeMain.map (fun pair =>
        (if pair.1 = 0 then (1 : ℝ) else 2) *
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Ico b.1 b.2.1, (((jWeight44781 s₁ s₂ r / (10 : ℝ) ^ 20 : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) *
          (((pairTuples39 s₁ s₂).map (fun q =>
            (q.1 : ℂ) * blockGenPoly39 87195 (fun j => 8 * normWeight 44781 j) q.2
              (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum))).re)).sum := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨blk, hblk, rfl⟩
    have hm_ok := List.all_eq_true.mp hmeta.2.2.2.2.1 blk hblk
    unfold cap44781BlkMetaOk at hm_ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hm_ok
    rcases hm_ok with ⟨hab, hW, hb98, hWle, hrc1, hrc2, hmask, hsh0A, hsh0B, hsh1A, hsh1B, hsh2A, hsh2B⟩
    have hchk := of_decide_eq_true (cap44781RBlks_all_chk blk hblk)
    unfold cap44781BlkCheck at hchk
    dsimp only at hchk
    have hdist := dist_le_of_bounds hrc1 hrc2
    have hmeq := cap44781Mask_eq blk.mid blk.a blk.b hmask
    rcases mem_k012PolyBox hW hdist hsh0A hsh0B hsh1A hsh1B hsh2A hsh2B (L := 10) with ⟨p012, hlen012, hp012, herr012, _, hk012, _⟩
    have hev := mem_evalBlockMChunk10Tight (N_tr := 87195) hab hW hb98 hWle (by decide) hdist (cap44781Mask_mem blk.mid) hlen012 hp012 herr012 hk012 cap44781PeMain cap44781PeMain_mem
    have hlo_le := (div_le_div_of_nonneg_right (Int.cast_le.mpr hchk) iScale_pos.le).trans hev.1
    refine hlo_le.trans_eq (congrArg List.sum (List.map_congr_left fun pair _ => ?_))
    congr 1
    refine congrArg Complex.re (Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_)
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    congr 1
    exact congrArg Complex.ofReal (by unfold jWeight44781; rw [hmeq r hr]; ring)
  have hmain_sc : (436182552471178603444200715913325593406 : ℝ) / (iScale : ℝ) ≤
      ∑ m ∈ Finset.range 94, (if m = 0 then (1 : ℝ) else 2) *
        (jFreqTerm (2 * jH) (7 / 20000) 87195 (fun j => 8 * normWeight 44781 j)
          (fun s₁ s₂ r => jWeight44781 s₁ s₂ r / (10 : ℝ) ^ 20) m).re := by
    have h1 := sum_block_re_ge_jFreqTerm20 (N_tr := 87195) (K := 94) (A0 := 84931) (B0 := 87195)
      (by decide) (by decide) hW0 cap44781PeMain cap44781PeMain_idx
      (cap44781RBlks.map (fun blk => (blk.a, blk.b, blk.lo)))
      (by simp [hmeta.1])
      (by have h := hmeta.2.1; rw [List.getD_eq_getElem _ _ (by simp [hmeta.1]), List.getElem_map]; rw [List.getD_eq_getElem _ _ hmeta.1] at h; exact h)
      (by have hne := hmeta.1; have h := hmeta.2.2.1; rw [List.length_map, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]; rw [List.getD_eq_getElem _ _ (by omega)] at h; exact h)
      (fun b hb => by rcases List.mem_map.mp hb with ⟨blk, hblk, rfl⟩; have hm := List.all_eq_true.mp hmeta.2.2.2.2.1 blk hblk; unfold cap44781BlkMetaOk at hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.1)
      (fun i hi => by
        have hi' : i + 1 < cap44781RBlks.length := by simpa using hi
        have hl := of_decide_eq_true (List.all_eq_true.mp hmeta.2.2.2.1 i (List.mem_range.mpr (by omega)))
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hl
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_map]; exact hl)
      hblk_re
    have hsum_eq : ((cap44781RBlks.map (fun blk => (blk.a, blk.b, blk.lo))).map (fun b => b.2.2)).sum = 436182552471178603444200715913325593406 := by
      simpa [List.map_map] using hmeta.2.2.2.2.2
    rwa [hsum_eq] at h1
  have hblk_l1 : ∀ b ∈ cap44781RBlks.map (fun blk => (blk.a, blk.b, cap44781BlkL1 blk)), ∀ s₁ s₂ : Fin 11,
      ∑ r ∈ Finset.Ico b.1 b.2.1, |jWeight44781 s₁ s₂ r / (10 : ℝ) ^ 20| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤
        (b.2.2 s₁ s₂ : ℝ) / (iScale : ℝ) := by
    intro b hb s₁ s₂
    rcases List.mem_map.mp hb with ⟨blk, hblk, rfl⟩
    have hm_ok := List.all_eq_true.mp hmeta.2.2.2.2.1 blk hblk
    unfold cap44781BlkMetaOk at hm_ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hm_ok
    rcases hm_ok with ⟨hab, hW, hb98, hWle, hrc1, hrc2, hmask, hsh0A, hsh0B, hsh1A, hsh1B, hsh2A, hsh2B⟩
    have hdist := dist_le_of_bounds hrc1 hrc2
    have hmeq := cap44781Mask_eq blk.mid blk.a blk.b hmask
    have hmask_abs := IBox.abs_le_absHi (cap44781Mask_mem blk.mid)
    have hmask_nn : (0 : ℤ) ≤ (cap44781MaskBox blk.mid).absHi := by
      have h := (abs_nonneg (cap44781MaskVal blk.mid)).trans hmask_abs
      rw [le_div_iff₀ iScale_pos, zero_mul] at h; exact_mod_cast h
    rcases mem_k012PolyBox hW hdist hsh0A hsh0B hsh1A hsh1B hsh2A hsh2B (L := 10) with ⟨_, _, _, _, hk_nn, _, hkmax⟩
    have hl1 := mem_evalKernelL1BlockBox hab hb98 hmask_nn hmask_abs hk_nn hkmax s₁ s₂
    refine (le_of_eq (Finset.sum_congr rfl fun r hr => ?_)).trans hl1
    congr 1; exact congrArg abs (by unfold jWeight44781; rw [hmeq r hr]; ring)
  have hR : ∀ s₁ s₂ : Fin 11, ∑ r ∈ Finset.range 87195, |jWeight44781 s₁ s₂ r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤
      ((cap44781RBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) * (10 : ℝ) ^ 32 := by
    refine sum_rBd32_of_l1_blocks (N_tr := 87195) (A0 := 84931) (B0 := 87195) (by decide) (by decide) hW0
      (cap44781RBlks.map (fun blk => (blk.a, blk.b, cap44781BlkL1 blk)))
      (by simp [hmeta.1])
      (by have h := hmeta.2.1; rw [List.getD_eq_getElem _ _ (by simp [hmeta.1]), List.getElem_map]; rw [List.getD_eq_getElem _ _ hmeta.1] at h; exact h)
      (by have hne := hmeta.1; have h := hmeta.2.2.1; rw [List.length_map, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]; rw [List.getD_eq_getElem _ _ (by omega)] at h; exact h)
      (fun b hb => by rcases List.mem_map.mp hb with ⟨blk, hblk, rfl⟩; have hm := List.all_eq_true.mp hmeta.2.2.2.2.1 blk hblk; unfold cap44781BlkMetaOk at hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.1)
      (fun i hi => by
        have hi' : i + 1 < cap44781RBlks.length := by simpa using hi
        have hl := of_decide_eq_true (List.all_eq_true.mp hmeta.2.2.2.1 i (List.mem_range.mpr (by omega)))
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hl
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_map]; exact hl)
      hblk_l1 cap44781RBd32 (fun s₁ s₂ => by simpa [List.map_map] using cap44781RBd32_sum_ok s₁ s₂)
  have hb : ∀ m ∈ Finset.Ico 94 140,
      ‖jFreqTerm (2 * jH) (7 / 20000) 87195 (normWeight 44781) jWeight44781 m‖ ≤ (cap44781Mid1Bound m : ℝ) / (iScale : ℝ) := by
    intro m hm
    have hm140 : m < 140 := (Finset.mem_Ico.mp hm).2
    have htmeta := cap44781Tail_meta
    have htlink : ∀ i, i + 1 < cap44781TailBlocks.length →
        (cap44781TailBlocks.getD i (0, 0, 0, [])).2.1 = (cap44781TailBlocks.getD (i + 1) (0, 0, 0, [])).1 := fun i hi =>
      of_decide_eq_true (List.all_eq_true.mp htmeta.2.2.2 i (List.mem_range.mpr (by omega)))
    have hpe7 := (mem_evalCapPeMidFull140 (N_tr := 87195) hm140 (by decide) (normWeight_nonneg_cap 44781) (fun j hj => normWeight_eq_of_lt (by decide : 0 < 44781) (lt_of_lt_of_le hj (by decide)))
      htmeta.1 htmeta.2.1 htmeta.2.2.1 htlink (fun blk hblk => by
        have h := cap44781TailBlocks_mem blk hblk
        exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)).2
    have hbd := mem_evalMid1TermBoxMid (C := 44781) (N_tr := 87195) (by decide) (normWeight_nonneg_cap 44781) (fun _ => le_rfl) (fun j hj => normWeight_eq_of_lt (by decide : 0 < 44781) (lt_of_lt_of_le hj (by decide)))
      jWeight44781 cap44781RBd32_nn hR hpe7
    exact hbd.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (cap44781Mid1_all_ok m hm)) iScale_pos.le)
  refine certifyCapLower_scale1 (C := 44781) (N_tr := 87195) (K := 94)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (normWeight_nonneg_cap 44781) (fun _ _ h => normWeight_antitone_cap (by decide : 0 < 44781) h) (jW0_le (by decide : 0 < 44781)) (fun _ => le_rfl) (fun j hj => normWeight_eq_of_lt (by decide : 0 < 44781) (lt_of_lt_of_le hj (by decide)))
    jWeight44781 cap44781RBd32 cap44781RBd32_nn hR hmain_sc hb ?_
  rw [cap44781Mid1_sum]
  have hm2 : ((evalMid2BoundBox140 cap44781RBd32).hi : ℝ) / (iScale : ℝ) ≤ (355131019 : ℝ) / (iScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr cap44781Mid2_ok) iScale_pos.le
  have hhi : ((evalHiBoundBox cap44781RBd32).hi : ℝ) / (iScale : ℝ) ≤ (1429778659 : ℝ) / (iScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr cap44781Hi_ok) iScale_pos.le
  have hal : ((evalAliasBoundBox cap44781RBd32).hi : ℝ) / (iScale : ℝ) ≤ (1510191130 : ℝ) / (iScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr cap44781Alias_ok) iScale_pos.le
  have hnum : (1001425966 : ℝ) / (10 : ℝ) ^ 9 ≤
      (1 / ((2 * jH : ℕ) : ℝ)) * (((10 : ℝ) ^ 20 / (8 : ℝ) ^ 39) * ((436182552471178603444200715913325593406 : ℝ) / (iScale : ℝ))) -
      (1 / ((2 * jH : ℕ) : ℝ)) * (2 * ((7660582162665334 : ℤ) : ℝ) / (iScale : ℝ)) -
      (355131019 : ℝ) / (iScale : ℝ) -
      (1429778659 : ℝ) / (iScale : ℝ) -
      (1510191130 : ℝ) / (iScale : ℝ) := by
    unfold jH iScale; norm_num
  linarith

end PrimeGap186PhysicalIntegralBounds
