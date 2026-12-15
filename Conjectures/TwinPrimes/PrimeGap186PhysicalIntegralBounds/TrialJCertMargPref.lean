import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertMainP

open scoped BigOperators

namespace PrimeGap186

section TrialJCertMargPref

private lemma PolyMem.take : ∀ {bs : List IBox} {xs : List ℝ},
    PolyMem bs xs → ∀ n : ℕ, PolyMem (bs.take n) (xs.take n)
  | _, _, _, 0 => trivial
  | [], [], _, _ + 1 => trivial
  | _ :: _, _ :: _, h, n + 1 => ⟨h.1, PolyMem.take h.2 n⟩

private lemma mem_logA_of_check {C_sh a : ℕ} {logLo logHi : ℤ}
    (hC_pos : 0 < C_sh) (hllo_nn : 0 ≤ logLo) (hllo_le : logLo ≤ logHi)
    (hlhi_sm : logHi * 1000 ≤ iScale * 4096)
    (heLo_le : ((⟨logLo, logLo⟩ : IBox).expHalve 12).hi * (2 * (C_sh : ℤ)) ≤ (2 * (a : ℤ) + 1) * iScale)
    (heHi_ge : (2 * (a : ℤ) + 1) * iScale ≤ ((⟨logHi, logHi⟩ : IBox).expHalve 12).lo * (2 * (C_sh : ℤ))) :
    (⟨logLo, logHi⟩ : IBox).mem (Real.log (((a : ℝ) + 1 / 2) / (C_sh : ℝ))) := by
  have hAr_pos : (0 : ℝ) < ((a : ℝ) + 1 / 2) / (C_sh : ℝ) := by positivity
  refine IBox.mem_log_of_expHalve hAr_pos (k := 12) ?_ ?_ ?_ ?_
  · rw [abs_of_nonneg (div_nonneg (div_nonneg (by exact_mod_cast hllo_nn) iScale_pos.le) (by positivity))]
    have h1 : (logLo : ℝ) * 1000 ≤ (iScale : ℝ) * 4096 := by
      exact_mod_cast (by linarith only [hllo_le, hlhi_sm] : logLo * 1000 ≤ iScale * 4096)
    have h2 : ((2 ^ 12 : ℕ) : ℝ) = 4096 := by norm_num
    rw [h2, div_le_iff₀ (by norm_num : (0 : ℝ) < 4096), div_le_iff₀ iScale_pos]
    linarith only [h1]
  · rw [abs_of_nonneg (div_nonneg (div_nonneg (by exact_mod_cast (hllo_nn.trans hllo_le)) iScale_pos.le) (by positivity))]
    have h1 : (logHi : ℝ) * 1000 ≤ (iScale : ℝ) * 4096 := by exact_mod_cast hlhi_sm
    have h2 : ((2 ^ 12 : ℕ) : ℝ) = 4096 := by norm_num
    rw [h2, div_le_iff₀ (by norm_num : (0 : ℝ) < 4096), div_le_iff₀ iScale_pos]
    linarith only [h1]
  · have h1 : (((⟨logLo, logLo⟩ : IBox).expHalve 12).hi : ℝ) * (2 * (C_sh : ℝ)) ≤
        (2 * (a : ℝ) + 1) * (iScale : ℝ) := by exact_mod_cast heLo_le
    have hC2 : (0 : ℝ) < 2 * (C_sh : ℝ) := by positivity
    rw [div_le_iff₀ iScale_pos]
    have h2 : (2 * (a : ℝ) + 1) / (2 * (C_sh : ℝ)) = ((a : ℝ) + 1 / 2) / (C_sh : ℝ) := by field_simp; try ring
    rw [← h2, div_mul_eq_mul_div, le_div_iff₀ hC2]; linarith only [h1]
  · have h1 : (2 * (a : ℝ) + 1) * (iScale : ℝ) ≤
        (((⟨logHi, logHi⟩ : IBox).expHalve 12).lo : ℝ) * (2 * (C_sh : ℝ)) := by exact_mod_cast heHi_ge
    have hC2 : (0 : ℝ) < 2 * (C_sh : ℝ) := by positivity
    rw [le_div_iff₀ iScale_pos]
    have h2 : (2 * (a : ℝ) + 1) / (2 * (C_sh : ℝ)) = ((a : ℝ) + 1 / 2) / (C_sh : ℝ) := by field_simp; try ring
    rw [← h2, div_mul_eq_mul_div, div_le_iff₀ hC2]; linarith only [h1]

/-- Certified `IBox` upper bound on `profPolyErr jc W D`. -/
def profPolyErrBox (jc W D : ℕ) : IBox :=
  let tc := IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)
  let wh := IBox.ofRat ((W : ℤ) * 2742997) 258046918656
  let A1 := (IBox.ofInt 1).add (tc.mulFast (IBox.ofRat 1 100))
  let B1 := wh.mulFast (IBox.ofRat 1 100)
  let A2 := (IBox.ofInt 1).add (tc.mulFast (IBox.ofRat 907 5))
  let B2 := wh.mulFast (IBox.ofRat 907 5)
  let r1 := B1.mulFast A1.invPos
  let r2 := B2.mulFast A2.invPos
  let t1 := (IBox.ofRat 21 200).mulFast ((r1.pow D).mulFast (A1.mulFast ((IBox.ofInt 1).sub r1)).invPos)
  let t2 := (IBox.ofRat 179 200).mulFast ((r2.pow D).mulFast (A2.mulFast ((IBox.ofInt 1).sub r2)).invPos)
  t1.add t2

lemma mem_profPolyErrBox (jc W D : ℕ)
    (hA1 : 0 < ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 1 100))).lo)
    (hA2 : 0 < ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).lo)
    (hD1 : 0 < (((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 1 100))).mulFast
      ((IBox.ofInt 1).sub (((IBox.ofRat ((W : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 1 100)).mulFast
        ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 1 100))).invPos))).lo)
    (hD2 : 0 < (((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).mulFast
      ((IBox.ofInt 1).sub (((IBox.ofRat ((W : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 907 5)).mulFast
        ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).invPos))).lo) :
    (profPolyErrBox jc W D).mem (profPolyErr jc W D) := by
  have htc : (IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mem (trialCellMidpoint jc : ℝ) := by
    have h1 := IBox.mem_ofRat ((2 * (jc : ℤ) + 1) * 2742997) (by decide : (0 : ℤ) < 2 * 258046918656)
    have heq : (((2 * (jc : ℤ) + 1) * 2742997 : ℤ) : ℝ) / ((2 * 258046918656 : ℤ) : ℝ) = (trialCellMidpoint jc : ℝ) := by
      unfold trialCellMidpoint trialMesh; push_cast; ring
    rwa [heq] at h1
  have hwh : (IBox.ofRat ((W : ℤ) * 2742997) 258046918656).mem ((W : ℝ) * (trialMesh : ℝ)) := by
    have h1 := IBox.mem_ofRat ((W : ℤ) * 2742997) (by decide : (0 : ℤ) < 258046918656)
    have heq : (((W : ℤ) * 2742997 : ℤ) : ℝ) / ((258046918656 : ℤ) : ℝ) = (W : ℝ) * (trialMesh : ℝ) := by
      unfold trialMesh; push_cast; ring
    rwa [heq] at h1
  have h100 : (IBox.ofRat 1 100).mem (1 / 100 : ℝ) := by simpa using IBox.mem_ofRat 1 (by decide : (0 : ℤ) < 100)
  have h907 : (IBox.ofRat 907 5).mem (907 / 5 : ℝ) := by simpa using IBox.mem_ofRat 907 (by decide : (0 : ℤ) < 5)
  have hA1m : ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 1 100))).mem
      (1 + (trialCellMidpoint jc : ℝ) / 100) := by
    have h := IBox.mem_add (by simpa using IBox.mem_ofInt 1) (IBox.mem_mulFast htc h100)
    convert h using 1; ring
  have hB1m : ((IBox.ofRat ((W : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 1 100)).mem
      ((W : ℝ) * (trialMesh : ℝ) / 100) := by
    have h := IBox.mem_mulFast hwh h100; convert h using 1; ring
  have hA2m : ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).mem
      (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ)) := by
    have h := IBox.mem_add (by simpa using IBox.mem_ofInt 1) (IBox.mem_mulFast htc h907)
    convert h using 1; ring
  have hB2m : ((IBox.ofRat ((W : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 907 5)).mem
      ((907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ))) := by
    have h := IBox.mem_mulFast hwh h907; convert h using 1; ring
  have hr1 := IBox.mem_mulFast hB1m (IBox.mem_invPos hA1m hA1)
  have hr2 := IBox.mem_mulFast hB2m (IBox.mem_invPos hA2m hA2)
  have hd1 := IBox.mem_mulFast hA1m (IBox.mem_sub (by simpa using IBox.mem_ofInt 1) hr1)
  have hd2 := IBox.mem_mulFast hA2m (IBox.mem_sub (by simpa using IBox.mem_ofInt 1) hr2)
  have ht1 := IBox.mem_mulFast (by simpa using IBox.mem_ofRat 21 (by decide : (0 : ℤ) < 200))
    (IBox.mem_mulFast (IBox.mem_pow hr1 D) (IBox.mem_invPos hd1 hD1))
  have ht2 := IBox.mem_mulFast (by simpa using IBox.mem_ofRat 179 (by decide : (0 : ℤ) < 200))
    (IBox.mem_mulFast (IBox.mem_pow hr2 D) (IBox.mem_invPos hd2 hD2))
  unfold profPolyErrBox profPolyErr; dsimp only
  convert IBox.mem_add ht1 ht2 using 1
  simp only [div_eq_mul_inv]

/-- Single `margPref` endpoint propagation step on `[N₀, N₀ + W]` when `N₀ + W ≤ C_sh`. -/
def margLtCStepBox (mp0 : IBox) (N₀ W q : ℕ) : IBox :=
  let tm := IBox.ofRat 2742997 258046918656
  let base := polyScaleBox tm (profPolyBox N₀ W 11)
  let full := polyMulBox base (midPowPolyBox N₀ W q)
  let cs := full.take 11
  let truncHi := polyTruncErrHi full 11
  let perr := profPolyErrBox N₀ W 11
  let midEnd := IBox.ofRat ((2 * ((N₀ + W : ℕ) : ℤ) + 1) * 2742997) (2 * 258046918656)
  let eBox := ((tm.mulFast perr).mulFast (midEnd.pow q)).add (IBox.mk 0 truncHi)
  let errHi := ((IBox.ofInt (W : ℤ)).mulFast eBox).hi
  prefixStepEndBox mp0 W cs errHi

/-- 44 blocks covering `[0, 46580]` where `rhoBar C_sh j = 1` for all `C_sh ∈ {68225, 49152, 46580}`. -/
def margPrefCommonBlocks : List (ℕ × ℕ) := [
  (0, 57), (57, 120), (120, 190), (190, 268), (268, 354), (354, 450), (450, 556), (556, 674), (674, 805), (805, 950), (950, 1111), (1111, 1290), (1290, 1489), (1489, 1709), (1709, 1954), (1954, 2226), (2226, 2527), (2527, 2862), (2862, 3233), (3233, 3645), (3645, 4103), (4103, 4611), (4611, 5175), (5175, 5801), (5801, 6496), (6496, 7267), (7267, 8123), (8123, 9073), (9073, 10128), (10128, 11299), (11299, 12598), (12598, 14040), (14040, 15641), (15641, 17418), (17418, 19391), (19391, 21581), (21581, 24012), (24012, 26710), (26710, 29705), (29705, 33029), (33029, 36529), (36529, 40029), (40029, 43529), (43529, 46580)
]

/-- Certified `IBox` table for `margPref C_sh q N_k` (`k = 0..44`, `q = 0..12`) across `margPrefCommonBlocks`. -/
def margPrefCommonEnds : List (List IBox) := [
  [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
  [⟨578117408276499, 578117408310862⟩, ⟨172433244465, 172433245144⟩, ⟨69110361, 69111144⟩, ⟨30727, 31813⟩, ⟨-639, 746⟩, ⟨-844, 931⟩, ⟨-1027, 1121⟩, ⟨-1266, 1361⟩, ⟨-1502, 1601⟩, ⟨-1793, 1893⟩, ⟨-2078, 2184⟩, ⟨-2420, 2526⟩, ⟨-2762, 2868⟩],
  [⟨1160885038911488, 1160885038978696⟩, ⟨717697378454, 717697379885⟩, ⟨601056755, 601058398⟩, ⟨568729, 571011⟩, ⟨-829, 2074⟩, ⟨-1772, 1954⟩, ⟨-2159, 2354⟩, ⟨-2662, 2861⟩, ⟨-3158, 3367⟩, ⟨-3771, 3981⟩, ⟨-4371, 4593⟩, ⟨-5091, 5313⟩, ⟨-5811, 6033⟩],
  [⟨1752193615744055, 1752193615844630⟩, ⟨1688643592879, 1688643595204⟩, ⟨2222654115, 2222656699⟩, ⟨3320582, 3324175⟩, ⟨3059, 7635⟩, ⟨-2796, 3084⟩, ⟨-3408, 3718⟩, ⟨-4205, 4520⟩, ⟨-4990, 5320⟩, ⟨-5960, 6292⟩, ⟨-6910, 7261⟩, ⟨-8050, 8401⟩, ⟨-9190, 9541⟩],
  [⟨2354482024791711, 2354482024927592⟩, ⟨3151037544401, 3151037547641⟩, ⟨5807934115, 5807937745⟩, ⟨12192876, 12197928⟩, ⟨24289, 30725⟩, ⟨-3933, 4339⟩, ⟨-4796, 5233⟩, ⟨-5920, 6364⟩, ⟨-7026, 7493⟩, ⟨-8394, 8863⟩, ⟨-9734, 10229⟩, ⟨-11342, 11837⟩, ⟨-12950, 13445⟩],
  [⟨2962386836550169, 2962386836718646⟩, ⟨5156652572631, 5156652576872⟩, ⟨12467238046, 12467242818⟩, ⟨34442223, 34448873⟩, ⟨98120, 106593⟩, ⟨-4979, 5915⟩, ⟨-6319, 6899⟩, ⟨-7805, 8393⟩, ⟨-9265, 9884⟩, ⟨-11072, 11693⟩, ⟨-12842, 13496⟩, ⟨-14966, 15620⟩, ⟨-17090, 17744⟩],
  [⟨3584496351934213, 3584496352137776⟩, ⟨7810478311990, 7810478317343⟩, ⟨23842038481, 23842044519⟩, ⟨83425536, 83433968⟩, ⟨308953, 319688⟩, ⟨-5483, 8331⟩, ⟨-8016, 8751⟩, ⟨-9904, 10651⟩, ⟨-11759, 12547⟩, ⟨-14056, 14846⟩, ⟨-16306, 17138⟩, ⟨-19006, 19838⟩, ⟨-21706, 22538⟩],
  [⟨4215188160325837, 4215188160562523⟩, ⟨11177671459976, 11177671466546⟩, ⟨41885826429, 41885833865⟩, ⟨180471403, 180481786⟩, ⟨831659, 844882⟩, ⟨-4228, 12795⟩, ⟨-9883, 10792⟩, ⟨-12217, 13140⟩, ⟨-14508, 15482⟩, ⟨-17346, 18322⟩, ⟨-20126, 21153⟩, ⟨-23462, 24489⟩, ⟨-26798, 27825⟩],
  [⟨4860925565638894, 4860925565909967⟩, ⟨15393486373187, 15393486381346⟩, ⟨69494202273, 69494211253⟩, ⟨361822963, 361835515⟩, ⟨2025148, 2041130⟩, ⟨1898, 22486⟩, ⟨-11957, 13059⟩, ⟨-14786, 15905⟩, ⟨-17562, 18744⟩, ⟨-21002, 22186⟩, ⟨-24372, 25618⟩, ⟨-28416, 29662⟩, ⟨-32460, 33706⟩],
  [⟨5521328887876505, 5521328888182080⟩, ⟨20578544520039, 20578544529959⟩, ⟨110310621805, 110310632497⟩, ⟨683962670, 683977625⟩, ⟨4572607, 4591645⟩, ⟨20094, 44630⟩, ⟨-14254, 15572⟩, ⟨-17634, 18971⟩, ⟨-20949, 22361⟩, ⟨-25057, 26472⟩, ⟨-29082, 30571⟩, ⟨-33912, 35401⟩, ⟨-38742, 40231⟩],
  [⟨6196046044789228, 6196046045128346⟩, ⟨26865245267525, 26865245279388⟩, ⟨169020749043, 169020761620⟩, ⟨1233485822, 1233503425⟩, ⟨9726035, 9748447⟩, ⟨66344, 95241⟩, ⟨-16502, 18636⟩, ⟨-20780, 22358⟩, ⟨-24692, 26358⟩, ⟨-29539, 31210⟩, ⟨-34289, 36048⟩, ⟨-39989, 41748⟩, ⟨-45689, 47448⟩],
  [⟨6888965973928570, 6888965974301710⟩, ⟨34447910556951, 34447910570967⟩, ⟨252167444174, 252167458841⟩, ⟨2147067516, 2147088058⟩, ⟨19782461, 19808610⟩, ⟨175042, 208766⟩, ⟨-18243, 22784⟩, ⟨-24269, 26116⟩, ⟨-28843, 30794⟩, ⟨-34511, 36468⟩, ⟨-40066, 42125⟩, ⟨-46732, 48791⟩, ⟨-53398, 55457⟩],
  [⟨7602925127224393, 7602925127632488⟩, ⟨43550333636341, 43550333652743⟩, ⟨368431654358, 368431671336⟩, ⟨3634839673, 3634863467⟩, ⟨38853530, 38883824⟩, ⟨417377, 456455⟩, ⟨-18267, 29297⟩, ⟨-28142, 30289⟩, ⟨-33452, 35720⟩, ⟨-40032, 42308⟩, ⟨-46482, 48876⟩, ⟨-54222, 56616⟩, ⟨-61962, 64356⟩],
  [⟨8340030786284727, 8340030786728493⟩, ⟨54428026370627, 54428026389671⟩, ⟨529231946463, 529231966005⟩, ⟨6015933557, 6015960961⟩, ⟨74169890, 74204784⟩, ⟨939136, 984160⟩, ⟨-14002, 40819⟩, ⟨-32443, 34922⟩, ⟨-38571, 41190⟩, ⟨-46165, 48794⟩, ⟨-53610, 56375⟩, ⟨-62544, 65309⟩, ⟨-71478, 74243⟩],
  [⟨9098582433704274, 9098582434182189⟩, ⟨67310817524638, 67310817546598⟩, ⟨748371348529, 748371370897⟩, ⟨9749413939, 9749445319⟩, ⟨137874342, 137914308⟩, ⟨2024741, 2076328⟩, ⟨625, 63453⟩, ⟨-37191, 40037⟩, ⟨-44223, 47231⟩, ⟨-52938, 55958⟩, ⟨-61483, 64659⟩, ⟨-71737, 74913⟩, ⟨-81991, 85167⟩],
  [⟨9886805460152659, 9886805460666395⟩, ⟨82644718171474, 82644718196800⟩, ⟨1047118888836, 1047118914347⟩, ⟨15578516829, 15578552633⟩, ⟨251776108, 251821714⟩, ⟨4250061, 4308945⟩, ⟨39776, 111512⟩, ⟨-41740, 46464⟩, ⟨-50513, 53955⟩, ⟨-60476, 63933⟩, ⟨-70246, 73881⟩, ⟨-81970, 85605⟩, ⟨-93694, 97329⟩],
  [⟨10705246968540837, 10705246969090256⟩, ⟨100814563120174, 100814563149232⟩, ⟨1451069498810, 1451069527799⟩, ⟨24571765666, 24571806373⟩, ⟨452272516, 452324375⟩, ⟨8722150, 8789125⟩, ⟨134923, 216538⟩, ⟨-45379, 54995⟩, ⟨-57488, 61414⟩, ⟨-68837, 72780⟩, ⟨-79967, 84113⟩, ⟨-93323, 97469⟩, ⟨-106679, 110825⟩],
  [⟨11554546343008271, 11554546343592360⟩, ⟨122255157116554, 122255157149587⟩, ⟨1993062697307, 1993062730142⟩, ⟨38291001759, 38291047887⟩, ⟨799999423, 800058197⟩, ⟨17542717, 17618637⟩, ⟨353691, 446230⟩, ⟨-46123, 67715⟩, ⟨-65205, 69664⟩, ⟨-78087, 82566⟩, ⟨-90722, 95432⟩, ⟨-105884, 110594⟩, ⟨-121046, 125756⟩],
  [⟨12443216240477620, 12443216241097940⟩, ⟨147692583236654, 147692583274102⟩, ⟨2722126737947, 2722126775051⟩, ⟨59213628365, 59213680512⟩, ⟨1401200345, 1401266800⟩, ⟨34835286, 34921150⟩, ⟨845752, 950435⟩, ⟨-39106, 89700⟩, ⟨-73786, 78840⟩, ⟨-88375, 93452⟩, ⟨-102685, 108023⟩, ⟨-119857, 125195⟩, ⟨-137029, 142367⟩],
  [⟨13370924540956092, 13370924541611712⟩, ⟨177727583399598, 177727583441937⟩, ⟨3695726729140, 3695726770977⟩, ⟨90812280319, 90812339127⟩, ⟨2428004417, 2428079374⟩, ⟨68237042, 68333913⟩, ⟨1926963, 2045091⟩, ⟨-11779, 133597⟩, ⟨-82728, 89553⟩, ⟨-99764, 105503⟩, ⟨-115929, 121963⟩, ⟨-135327, 141361⟩, ⟨-154725, 160759⟩],
  [⟨14344698193269855, 14344698193961373⟩, ⟨213305312788875, 213305312836636⟩, ⟨4997148885727, 4997148932910⟩, ⟨138474731632, 138474797826⟩, ⟨4175634192, 4175718577⟩, ⟨132386903, 132495985⟩, ⟨4277788, 4410833⟩, ⟨65378, 229145⟩, ⟨-90525, 103570⟩, ⟨-112405, 118878⟩, ⟨-130630, 137435⟩, ⟨-152500, 159305⟩, ⟨-174370, 181175⟩],
  [⟨15370576900204095, 15370576900931849⟩, ⟨255529184281283, 255529184335146⟩, ⟨6737056631533, 6737056684534⟩, ⟨210254004014, 210254078412⟩, ⟨7140286140, 7140380997⟩, ⟨254968491, 255091135⟩, ⟨9344128, 9493746⟩, ⟨265073, 449274⟩, ⟨-93813, 124523⟩, ⟨-126452, 133741⟩, ⟨-146967, 154629⟩, ⟨-171585, 179247⟩, ⟨-196203, 203865⟩],
  [⟨16451844342545655, 16451844343309534⟩, ⟨305583070745369, 305583070805905⟩, ⟨9056772178409, 9056772237856⟩, ⟨317881320145, 317881403635⟩, ⟨12139464728, 12139571189⟩, ⟨487428131, 487565809⟩, ⟨20156720, 20324709⟩, ⟨757926, 964780⟩, ⟨-83493, 161717⟩, ⟨-141264, 150982⟩, ⟨-165081, 173696⟩, ⟨-192747, 201362⟩, ⟨-220413, 229028⟩],
  [⟨17595690316340849, 17595690317141446⟩, ⟨365049720323982, 365049720391922⟩, ⟨12151770934242, 12151771000837⟩, ⟨479141530999, 479141624578⟩, ⟨20550926195, 20551045534⟩, ⟨926648966, 926803326⟩, ⟨43107007, 43295380⟩, ⟨1946889, 2178884⟩, ⟨-35142, 239896⟩, ⟨-155824, 171998⟩, ⟨-185187, 194860⟩, ⟨-216237, 225910⟩, ⟨-247287, 256960⟩],
  [⟨18808647207769481, 18808647208607068⟩, ⟨435779652735102, 435779652811331⟩, ⟨16280650561884, 16280650636407⟩, ⟨720426907198, 720427011962⟩, ⟨34666466519, 34666600140⟩, ⟨1753305236, 1753478096⟩, ⟨91560031, 91771020⟩, ⟨4777110, 5037002⟩, ⟨115571, 423703⟩, ⟨-165570, 201731⟩, ⟨-207498, 218344⟩, ⟨-242304, 253150⟩, ⟨-277110, 287956⟩],
  [⟨20098639381182140, 20098639382056622⟩, ⟨520057297577535, 520057297662996⟩, ⟨21792537569066, 21792537652387⟩, ⟨1081295890367, 1081296007540⟩, ⟨58317939086, 58318088553⟩, ⟨3305053447, 3305246838⟩, ⟨193464408, 193700496⟩, ⟨11462208, 11753058⟩, ⟨538160, 883021⟩, ⟨-158440, 252678⟩, ⟨-231219, 245455⟩, ⟨-271238, 283390⟩, ⟨-310214, 322366⟩],
  [⟨21473061043142569, 21473061044054893⟩, ⟨620558500652304, 620558500747953⟩, ⟨29149135001077, 29149135094153⟩, ⟨1620354457832, 1620354588768⟩, ⟨97858814306, 97858981349⟩, ⟨6208435967, 6208652132⟩, ⟨406859089, 407123017⟩, ⟨27146790, 27471975⟩, ⟨1674427, 2060028⟩, ⟨-97525, 362193⟩, ⟨-253164, 279891⟩, ⟨-303333, 316931⟩, ⟨-346935, 360533⟩],
  [⟨22942348713984632, 22942348714935538⟩, ⟨740700478461928, 740700478569217⟩, ⟨38983146381761, 38983146485655⟩, ⟨2426128768153, 2426128914357⟩, ⟨163949629472, 163949816012⟩, ⟨11634821993, 11635063426⟩, ⟨852830920, 853125740⟩, ⟨63819526, 64182819⟩, ⟨4673064, 5103884⟩, ⟨124627, 638288⟩, ⟨-263405, 332232⟩, ⟨-337675, 355445⟩, ⟨-387697, 402900⟩],
  [⟨24516306789599517, 24516306790589436⟩, ⟨884507677338483, 884507677458685⟩, ⟨52135698710818, 52135698826948⟩, ⟨3630277717406, 3630277880549⟩, ⟨274303965453, 274304173625⟩, ⟨21758419960, 21758689423⟩, ⟨1782455680, 1782784775⟩, ⟨149250987, 149656562⟩, ⟨12510521, 12991511⟩, ⟨818943, 1392459⟩, ⟨-231454, 433630⟩, ⟨-371826, 402139⟩, ⟨-432929, 449914⟩],
  [⟨26207487666081967, 26207487667110988⟩, ⟨1057045341230078, 1057045341364085⟩, ⟨69756063737159, 69756063866606⟩, ⟨5431560320744, 5431560502681⟩, ⟨458628468053, 458628700237⟩, ⟨40639032001, 40639332588⟩, ⟨3718320067, 3718687214⟩, ⟨347913818, 348366336⟩, ⟨32895053, 33431751⟩, ⟨2884950, 3524925⟩, ⟨-53679, 688516⟩, ⟨-394457, 469279⟩, ⟨-481573, 503702⟩],
  [⟨28027836319044215, 28027836320113122⟩, ⟨1264295806101569, 1264295806252183⟩, ⟨93375465481337, 93375465625557⟩, ⟨8126031637686, 8126031840486⟩, ⟨766314553223, 766314812054⟩, ⟨75808796021, 75809131149⟩, ⟨7742283966, 7742693342⟩, ⟨808743020, 809247637⟩, ⟨85695494, 86294016⟩, ⟨8910044, 9623779⟩, ⟨600127, 1427899⟩, ⟨-363605, 599763⟩, ⟨-529417, 569543⟩],
  [⟨29990398165010425, 29990398166119675⟩, ⟨1513500041633996, 1513500041801603⟩, ⟨125050368798835, 125050368959441⟩, ⟨12156001991159, 12156002217091⟩, ⟨1279546213574, 1279546501954⟩, ⟨141234416407, 141234789838⟩, ⟨16090653488, 16091109700⟩, ⟨1875003076, 1875565478⟩, ⟨221980014, 222647110⟩, ⟨26314582, 27110132⟩, ⟨2786442, 3709135⟩, ⟨-131728, 942151⟩, ⟨-555282, 669778⟩],
  [⟨32112202894786692, 32112202895934952⟩, ⟨1813833776497209, 1813833776684392⟩, ⟨167603064587515, 167603064766508⟩, ⟨18190944994930, 18190945246535⟩, ⟨2136269911756, 2136270232927⟩, ⟨262972863585, 262973279522⟩, ⟨33405995987, 33406504180⟩, ⟨4340156030, 4340782563⟩, ⟨573241426, 573984630⟩, ⟨76376763, 77263115⟩, ⟨9888238, 10916290⟩, ⟨829328, 2025869⟩, ⟨-478743, 886286⟩],
  [⟨34411077499641864, 34411077500831829⟩, ⟨2176409523649789, 2176409523858055⟩, ⟨224843567549983, 224843567749156⟩, ⟨27236354577366, 27236354859061⟩, ⟨3567045546351, 3567045903919⟩, ⟨489505738598, 489506201725⟩, ⟨69306834682, 69307400577⟩, ⟨10035063616, 10035761344⟩, ⟨1477434070, 1478261765⟩, ⟨220032475, 221019634⟩, ⟨32690063, 33835076⟩, ⟨4401719, 5734440⟩, ⟨22960, 1543381⟩],
  [⟨36905710459315614, 36905710460546532⟩, ⟨2614646174564236, 2614646174798113⟩, ⟨301903569319066, 301903569540625⟩, ⟨40799690008655, 40799690322164⟩, ⟨5956614531136, 5956614929095⟩, ⟨910897616069, 910898131559⟩, ⟨143688111356, 143688741290⟩, ⟨23176662703, 23177439445⟩, ⟨3801407766, 3802329229⟩, ⟨631345433, 632444472⟩, ⟨105505880, 106780703⟩, ⟨17250236, 18734092⟩, ⟨2230112, 3922996⟩],
  [⟨39618431014978527, 39618431016250965⟩, ⟨3145259601943325, 3145259602203912⟩, ⟨405792033330681, 405792033578077⟩, ⟨61159382881114, 61159383229713⟩, ⟨9950433287279, 9950433730072⟩, ⟨1695079258019, 1695079831639⟩, ⟨297806209223, 297806910248⟩, ⟨53494342208, 53495206669⟩, ⟨9770909429, 9771934991⟩, ⟨1807767928, 1808991176⟩, ⟨337506960, 338925905⟩, ⟨62986282, 64637934⟩, ⟨11190187, 13074543⟩],
  [⟨42572334876848296, 42572334878164624⟩, ⟨3788404855236778, 3788404855527332⟩, ⟨545955669780731, 545955670055700⟩, ⟨91734921833470, 91734922223200⟩, ⟨16626548134508, 16626548627058⟩, ⟨3154170220258, 3154170858393⟩, ⟨616994781071, 616995560999⟩, ⟨123384437691, 123385399508⟩, ⟨25088241376, 25089382476⟩, ⟨5167781992, 5169143097⟩, ⟨1075174314, 1076753215⟩, ⟨225021349, 226859240⟩, ⟨46743936, 48840811⟩],
  [⟨45794000335739168, 45794000337104211⟩, ⟨4568971640210102, 4568971640538592⟩, ⟨735255935241848, 735255935547645⟩, ⟨137686752141281, 137686752574231⟩, ⟨27791665370439, 27791665918217⟩, ⟨5869550347160, 5869551056898⟩, ⟨1277996208612, 1277997076116⟩, ⟨284439962980, 284441032859⟩, ⟨64365998457, 64367267801⟩, ⟨14755385952, 14756900074⟩, ⟨3417534154, 3419290606⟩, ⟨797732922, 799777538⟩, ⟨186822560, 189155332⟩],
  [⟨49312061051656929, 49312061053067937⟩, ⟨5517251734372054, 5517251734737481⟩, ⟨991102439402589, 991102439742788⟩, ⟨206779235101122, 206779235582704⟩, ⟨46467887397426, 46467888006483⟩, ⟨10922583866073, 10922584655267⟩, ⟨2646411184002, 2646412148691⟩, ⟨655362363414, 655363553212⟩, ⟨164999948761, 165001360423⟩, ⟨42082760413, 42084444346⟩, ⟨10844931783, 10846885277⟩, ⟨2818170931, 2820444964⟩, ⟨736836773, 739431338⟩],
  [⟨53159758801298982, 53159758802755021⟩, ⟨6670804570706052, 6670804571111318⟩, ⟨1337266506001106, 1337266506380501⟩, ⟨310755291451767, 310755291986573⟩, ⟨77727963075559, 77727963752631⟩, ⟨20329560254389, 20329561131775⟩, ⟨5479831547254, 5479832619813⟩, ⟨1509582978072, 1509584300977⟩, ⟨422764905281, 422766474920⟩, ⟨119934555529, 119936427963⟩, ⟨34379137728, 34381309941⟩, ⟨9938646005, 9941174696⟩, ⟨2892997531, 2895882694⟩],
  [⟨57372264604359784, 57372264605865795⟩, ⟨8075202130635033, 8075202131092523⟩, ⟨1805913653445140, 1805913653867019⟩, ⟨467288744032911, 467288744627155⟩, ⟨130060536925767, 130060537678320⟩, ⟨37841683265959, 37841684241220⟩, ⟨11345329344584, 11345330536856⟩, ⟨3475963222533, 3475964693159⟩, ⟨1082581810370, 1082583555329⟩, ⟨341534174793, 341536256418⟩, ⟨108869481051, 108871896000⟩, ⟨35000379644, 35003190957⟩, ⟨11332078488, 11335286163⟩],
  [⟨61753967728372661, 61753967729910287⟩, ⟨9694941402490409, 9694941402992577⟩, ⟨2405171514211353, 2405171514678137⟩, ⟨689183964209530, 689183964865959⟩, ⟨212293603476017, 212293604308040⟩, ⟨68342238628196, 68342239706506⟩, ⟨22667501949757, 22667503268074⟩, ⟨7682360180433, 7682361806596⟩, ⟨2646617128956, 2646619058505⟩, ⟨923551209990, 923553511876⟩, ⟨325627082962, 325629753491⟩, ⟨115790583689, 115793692584⟩, ⟨41467980414, 41471527671⟩],
  [⟨66089995643646968, 66089995645202208⟩, ⟨11459140219845632, 11459140220382278⟩, ⟨3123470910855776, 3123470911370440⟩, ⟨981845326378957, 981845327098074⟩, ⟨331617200401858, 331617201313351⟩, ⟨117026349357448, 117026350538809⟩, ⟨42544315454024, 42544316898386⟩, ⟨15803244444490, 15803246226191⟩, ⟨5966747249724, 5966749363865⟩, ⟨2281864875264, 2281867397410⟩, ⟨881705380358, 881708306470⟩, ⟨343593983139, 343597389617⟩, ⟨134851440312, 134855327151⟩],
  [⟨70387683485252162, 70387683486825015⟩, ⟨13367651317517344, 13367651318093359⟩, ⟨3971495547993717, 3971495548555247⟩, ⟨1358875215487428, 1358875216269432⟩, ⟨499341511869736, 499341512861135⟩, ⟨191682983129063, 191682984413473⟩, ⟨75794341471678, 75794343042084⟩, ⟨30620427830050, 30620429767289⟩, ⟨12573500996783, 12573503295521⟩, ⟨5229392834693, 5229395577102⟩, ⟨2197455714266, 2197458895956⟩, ⟨931263288901, 931266992957⟩, ⟨397475516257, 397479742677⟩],
  [⟨74107205883414842, 74107205885003059⟩, ⟨15148949835130152, 15148949835737786⟩, ⟨4824894649879048, 4824894650480042⟩, ⟨1767884738765560, 1767884739601785⟩, ⟨695442672404707, 695442673465833⟩, ⟨285740190276867, 285740191651119⟩, ⟨120924697319060, 120924698999357⟩, ⟨52282984854403, 52282986927240⟩, ⟨22975442525119, 22975444984785⟩, ⟨10226080454949, 10226083389380⟩, ⟨4598567583693, 4598570988189⟩, ⟨2085524816985, 2085528780464⟩, ⟨952557108675, 952561631125⟩]
]

def checkMargCommonStep (i : ℕ) : Bool :=
  let blk := margPrefCommonBlocks.getD i (0, 0)
  let a := blk.1
  let b := blk.2
  let W := b - a
  let prev := margPrefCommonEnds.getD i []
  let nxt := margPrefCommonEnds.getD (i + 1) []
  let tc := IBox.ofRat ((2 * (a : ℤ) + 1) * 2742997) (2 * 258046918656)
  let wh := IBox.ofRat ((W : ℤ) * 2742997) 258046918656
  let A1 := (IBox.ofInt 1).add (tc.mulFast (IBox.ofRat 1 100))
  let B1 := wh.mulFast (IBox.ofRat 1 100)
  let A2 := (IBox.ofInt 1).add (tc.mulFast (IBox.ofRat 907 5))
  let B2 := wh.mulFast (IBox.ofRat 907 5)
  let D1 := A1.mulFast ((IBox.ofInt 1).sub (B1.mulFast A1.invPos))
  let D2 := A2.mulFast ((IBox.ofInt 1).sub (B2.mulFast A2.invPos))
  decide (a < b ∧ 0 < A1.lo ∧ 0 < A2.lo ∧ 0 < D1.lo ∧ 0 < D2.lo ∧
    0 < ((IBox.ofInt 1).sub (B2.mulFast A2.invPos)).lo) &&
  (List.range 13).all (fun q =>
    let sb := margLtCStepBox (prev.getD q (IBox.ofInt 0)) a W q
    let nb := nxt.getD q (IBox.ofInt 0)
    decide (nb.lo ≤ sb.lo ∧ sb.hi ≤ nb.hi))

def checkMargCommonRange (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all (fun d => checkMargCommonStep (lo + d))

private lemma margPrefCommon_chunk_0 : checkMargCommonRange 0 4 = true := by decide +kernel
private lemma margPrefCommon_chunk_1 : checkMargCommonRange 4 8 = true := by decide +kernel
private lemma margPrefCommon_chunk_2 : checkMargCommonRange 8 12 = true := by decide +kernel
private lemma margPrefCommon_chunk_3 : checkMargCommonRange 12 16 = true := by decide +kernel
private lemma margPrefCommon_chunk_4 : checkMargCommonRange 16 20 = true := by decide +kernel
private lemma margPrefCommon_chunk_5 : checkMargCommonRange 20 24 = true := by decide +kernel
private lemma margPrefCommon_chunk_6 : checkMargCommonRange 24 28 = true := by decide +kernel
private lemma margPrefCommon_chunk_7 : checkMargCommonRange 28 32 = true := by decide +kernel
private lemma margPrefCommon_chunk_8 : checkMargCommonRange 32 36 = true := by decide +kernel
private lemma margPrefCommon_chunk_9 : checkMargCommonRange 36 40 = true := by decide +kernel
private lemma margPrefCommon_chunk_10 : checkMargCommonRange 40 44 = true := by decide +kernel

lemma margPrefCommonBlocks_chain :
    (margPrefCommonBlocks.getD 0 (0, 0)).1 = 0 ∧
    (margPrefCommonBlocks.getD 43 (0, 0)).2 = 46580 ∧
    (List.range 43).all (fun i =>
      (margPrefCommonBlocks.getD i (0, 0)).2 == (margPrefCommonBlocks.getD (i + 1) (0, 0)).1) = true := by
  decide

lemma checkMargCommonStep_all (i : ℕ) (hi : i < 44) : checkMargCommonStep i = true := by
  by_cases h0 : i < 4
  · have := List.all_eq_true.mp margPrefCommon_chunk_0 i (List.mem_range.mpr (by omega)); simpa using this
  by_cases h1 : i < 8
  · have := List.all_eq_true.mp margPrefCommon_chunk_1 (i - 4) (List.mem_range.mpr (by omega)); simpa [Nat.add_sub_of_le (by omega : 4 ≤ i)] using this
  by_cases h2 : i < 12
  · have := List.all_eq_true.mp margPrefCommon_chunk_2 (i - 8) (List.mem_range.mpr (by omega)); simpa [Nat.add_sub_of_le (by omega : 8 ≤ i)] using this
  by_cases h3 : i < 16
  · have := List.all_eq_true.mp margPrefCommon_chunk_3 (i - 12) (List.mem_range.mpr (by omega)); simpa [Nat.add_sub_of_le (by omega : 12 ≤ i)] using this
  by_cases h4 : i < 20
  · have := List.all_eq_true.mp margPrefCommon_chunk_4 (i - 16) (List.mem_range.mpr (by omega)); simpa [Nat.add_sub_of_le (by omega : 16 ≤ i)] using this
  by_cases h5 : i < 24
  · have := List.all_eq_true.mp margPrefCommon_chunk_5 (i - 20) (List.mem_range.mpr (by omega)); simpa [Nat.add_sub_of_le (by omega : 20 ≤ i)] using this
  by_cases h6 : i < 28
  · have := List.all_eq_true.mp margPrefCommon_chunk_6 (i - 24) (List.mem_range.mpr (by omega)); simpa [Nat.add_sub_of_le (by omega : 24 ≤ i)] using this
  by_cases h7 : i < 32
  · have := List.all_eq_true.mp margPrefCommon_chunk_7 (i - 28) (List.mem_range.mpr (by omega)); simpa [Nat.add_sub_of_le (by omega : 28 ≤ i)] using this
  by_cases h8 : i < 36
  · have := List.all_eq_true.mp margPrefCommon_chunk_8 (i - 32) (List.mem_range.mpr (by omega)); simpa [Nat.add_sub_of_le (by omega : 32 ≤ i)] using this
  by_cases h9 : i < 40
  · have := List.all_eq_true.mp margPrefCommon_chunk_9 (i - 36) (List.mem_range.mpr (by omega)); simpa [Nat.add_sub_of_le (by omega : 36 ≤ i)] using this
  · have := List.all_eq_true.mp margPrefCommon_chunk_10 (i - 40) (List.mem_range.mpr (by omega)); simpa [Nat.add_sub_of_le (by omega : 40 ≤ i)] using this

/-- Certified membership of `margPref C_sh q N_k` in `margPrefCommonEnds` for any `C_sh ≥ 46580`,
`k ≤ 44`, `q < 13`. -/
theorem mem_margPrefCommonEnds {C_sh : ℕ} (hC : 46580 ≤ C_sh) (k : ℕ) (hk : k ≤ 44) (q : ℕ) (hq : q < 13) :
    ((margPrefCommonEnds.getD k []).getD q (IBox.ofInt 0)).mem
      (margPref C_sh q (if k = 0 then 0 else (margPrefCommonBlocks.getD (k - 1) (0, 0)).2)) := by
  induction k with
  | zero =>
      simp only [↓reduceIte, margPref, Finset.range_zero, Finset.sum_empty]
      have h0 : (margPrefCommonEnds.getD 0 []).getD q (IBox.ofInt 0) = IBox.ofInt 0 := by
        have hall : (List.range 13).all (fun j => (margPrefCommonEnds.getD 0 []).getD j (IBox.ofInt 0) == IBox.ofInt 0) = true := by decide +kernel
        exact beq_iff_eq.mp (List.all_eq_true.mp hall q (List.mem_range.mpr hq))
      rw [h0]
      simpa using IBox.mem_ofInt 0
  | succ m ih =>
      have hm_lt : m < 44 := by omega
      have hstep := checkMargCommonStep_all m hm_lt
      unfold checkMargCommonStep at hstep
      simp only [Bool.and_eq_true] at hstep
      rcases hstep with ⟨hgeom_b, hall_q⟩
      have hgeom := of_decide_eq_true hgeom_b
      rcases hgeom with ⟨hab, hA1, hA2, hD1, hD2, homr2⟩
      set a := (margPrefCommonBlocks.getD m (0, 0)).1
      set b := (margPrefCommonBlocks.getD m (0, 0)).2
      have ha_eq : (if m = 0 then 0 else (margPrefCommonBlocks.getD (m - 1) (0, 0)).2) = a := by
        by_cases hm0 : m = 0
        · subst hm0; exact margPrefCommonBlocks_chain.1.symm
        · simp only [hm0, ↓reduceIte]
          have hch := List.all_eq_true.mp margPrefCommonBlocks_chain.2.2 (m - 1) (List.mem_range.mpr (by omega))
          have hbe := beq_iff_eq.mp hch
          have hm1 : m - 1 + 1 = m := by omega
          rwa [hm1] at hbe
      have hprev : ((margPrefCommonEnds.getD m []).getD q (IBox.ofInt 0)).mem (margPref C_sh q a) := by
        have h1 := ih (by omega)
        rwa [ha_eq] at h1
      have hW_pos : 0 < b - a := by omega
      have hb_le_C : b ≤ C_sh := by
        have hle46 : (List.range 44).all (fun i => decide ((margPrefCommonBlocks.getD i (0, 0)).2 ≤ 46580)) = true := by decide +kernel
        exact le_trans (of_decide_eq_true (List.all_eq_true.mp hle46 m (List.mem_range.mpr hm_lt))) hC
      have hB2_lt : ((907 / 5 : ℝ) * (((b - a : ℕ) : ℝ) * (trialMesh : ℝ))) <
          1 + (907 / 5 : ℝ) * (trialCellMidpoint a : ℝ) := by
        have hA2_r : (0 : ℝ) < 1 + (907 / 5 : ℝ) * (trialCellMidpoint a : ℝ) := by
          unfold trialCellMidpoint trialMesh; positivity
        have htc : (IBox.ofRat ((2 * (a : ℤ) + 1) * 2742997) (2 * 258046918656)).mem (trialCellMidpoint a : ℝ) := by
          have h1 := IBox.mem_ofRat ((2 * (a : ℤ) + 1) * 2742997) (by decide : (0 : ℤ) < 2 * 258046918656)
          have heq : (((2 * (a : ℤ) + 1) * 2742997 : ℤ) : ℝ) / ((2 * 258046918656 : ℤ) : ℝ) = (trialCellMidpoint a : ℝ) := by
            unfold trialCellMidpoint trialMesh; push_cast; ring
          rwa [heq] at h1
        have hwh : (IBox.ofRat (((b - a : ℕ) : ℤ) * 2742997) 258046918656).mem (((b - a : ℕ) : ℝ) * (trialMesh : ℝ)) := by
          have h1 := IBox.mem_ofRat (((b - a : ℕ) : ℤ) * 2742997) (by decide : (0 : ℤ) < 258046918656)
          have heq : ((((b - a : ℕ) : ℤ) * 2742997 : ℤ) : ℝ) / ((258046918656 : ℤ) : ℝ) = ((b - a : ℕ) : ℝ) * (trialMesh : ℝ) := by
            unfold trialMesh; push_cast; ring
          rwa [heq] at h1
        have h907 : (IBox.ofRat 907 5).mem (907 / 5 : ℝ) := by simpa using IBox.mem_ofRat 907 (by decide : (0 : ℤ) < 5)
        have hA2m : ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (a : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).mem
            (1 + (907 / 5 : ℝ) * (trialCellMidpoint a : ℝ)) := by
          have h := IBox.mem_add (by simpa using IBox.mem_ofInt 1) (IBox.mem_mulFast htc h907); convert h using 1; ring
        have hB2m : ((IBox.ofRat (((b - a : ℕ) : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 907 5)).mem
            ((907 / 5 : ℝ) * (((b - a : ℕ) : ℝ) * (trialMesh : ℝ))) := by
          have h := IBox.mem_mulFast hwh h907; convert h using 1; ring
        have hr2 := IBox.mem_mulFast hB2m (IBox.mem_invPos hA2m hA2)
        have hom := IBox.mem_sub (by simpa using IBox.mem_ofInt 1) hr2
        have hpos : (0 : ℝ) < (((IBox.ofInt 1).sub (((IBox.ofRat (((b - a : ℕ) : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 907 5)).mulFast
            ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (a : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).invPos)).lo : ℝ) / (iScale : ℝ) :=
          div_pos (Int.cast_pos.mpr homr2) iScale_pos
        have hlt := lt_of_lt_of_le hpos hom.1
        have hsub_pos : 0 < 1 - ((907 / 5 : ℝ) * (((b - a : ℕ) : ℝ) * (trialMesh : ℝ))) / (1 + (907 / 5 : ℝ) * (trialCellMidpoint a : ℝ)) := by
          convert hlt using 1; ring
        exact (div_lt_one hA2_r).mp (sub_pos.mp hsub_pos)
      have hfull_pm : PolyMem (polyMulBox (polyScaleBox (IBox.ofRat 2742997 258046918656) (profPolyBox a (b - a) 11))
          (midPowPolyBox a (b - a) q))
          (polyMul (polyScale (trialMesh : ℝ) (profPoly a (b - a) 11)) (midPowPolyReal a (b - a) q)) := by
        refine PolyMem.mul (PolyMem.scale ?_ (mem_profPolyBox a (b - a) 11 hA1 hA2)) (PolyMem_midPowPolyBox a (b - a) q)
        have h1 := IBox.mem_ofRat 2742997 (by decide : (0 : ℤ) < 258046918656); have heq : ((2742997 : ℤ) : ℝ) / ((258046918656 : ℤ) : ℝ) = (trialMesh : ℝ) := by unfold trialMesh; push_cast; norm_num
        rwa [heq] at h1
      have hcs_pm : PolyMem ((polyMulBox (polyScaleBox (IBox.ofRat 2742997 258046918656) (profPolyBox a (b - a) 11))
          (midPowPolyBox a (b - a) q)).take 11)
          ((polyMul (polyScale (trialMesh : ℝ) (profPoly a (b - a) 11)) (midPowPolyReal a (b - a) q)).take 11) :=
        PolyMem.take hfull_pm 11
      have hperr_mem := mem_profPolyErrBox a (b - a) 11 hA1 hA2 hD1 hD2
      have htm_mem : (IBox.ofRat 2742997 258046918656).mem (trialMesh : ℝ) := by
        have h1 := IBox.mem_ofRat 2742997 (by decide : (0 : ℤ) < 258046918656); have heq : ((2742997 : ℤ) : ℝ) / ((258046918656 : ℤ) : ℝ) = (trialMesh : ℝ) := by unfold trialMesh; push_cast; norm_num
        rwa [heq] at h1
      have hmid_mem : (IBox.ofRat ((2 * ((a + (b - a) : ℕ) : ℤ) + 1) * 2742997) (2 * 258046918656)).mem
          (trialCellMidpoint (a + (b - a)) : ℝ) := by
        have h1 := IBox.mem_ofRat ((2 * ((a + (b - a) : ℕ) : ℤ) + 1) * 2742997) (by decide : (0 : ℤ) < 2 * 258046918656)
        have heq : (((2 * ((a + (b - a) : ℕ) : ℤ) + 1) * 2742997 : ℤ) : ℝ) / ((2 * 258046918656 : ℤ) : ℝ) =
            (trialCellMidpoint (a + (b - a)) : ℝ) := by unfold trialCellMidpoint trialMesh; push_cast; ring
        rwa [heq] at h1
      have htrunc_nn : (0 : ℤ) ≤ polyTruncErrHi (polyMulBox (polyScaleBox (IBox.ofRat 2742997 258046918656)
          (profPolyBox a (b - a) 11)) (midPowPolyBox a (b - a) q)) 11 := by
        have h1 := polyTruncErrHi_ge hfull_pm 11
        have hnn : 0 ≤ (((polyMul (polyScale (trialMesh : ℝ) (profPoly a (b - a) 11))
            (midPowPolyReal a (b - a) q)).drop 11).map (fun c => |c|)).sum :=
          List.sum_nonneg (fun x hx => by rcases List.mem_map.mp hx with ⟨c, _, rfl⟩; exact abs_nonneg c)
        have h2 := hnn.trans h1
        rw [le_div_iff₀ iScale_pos, zero_mul] at h2
        exact_mod_cast h2
      let tErr := polyTruncErrHi (polyMulBox (polyScaleBox (IBox.ofRat 2742997 258046918656)
          (profPolyBox a (b - a) 11)) (midPowPolyBox a (b - a) q)) 11
      have htrunc_r : (0 : ℝ) ≤ (tErr : ℝ) := by exact_mod_cast htrunc_nn
      have ht_mem : (IBox.mk 0 tErr).mem ((tErr : ℝ) / (iScale : ℝ)) :=
        ⟨by simp [div_nonneg htrunc_r iScale_pos.le], le_rfl⟩
      have hebox_mem := IBox.mem_add
        (IBox.mem_mulFast (IBox.mem_mulFast htm_mem hperr_mem) (IBox.mem_pow hmid_mem q)) ht_mem
      have herr_mul := IBox.mem_mulFast (by simpa using IBox.mem_ofInt ((b - a : ℕ) : ℤ)) hebox_mem
      have hsb := mem_prefixStepEndBox hab (fun j => margWeight C_sh j * (trialCellMidpoint j : ℝ) ^ q)
        hprev hcs_pm (List.length_take_le 11 _)
        (by
          have hp_nn : 0 ≤ profPolyErr a (b - a) 11 := by
            have h0 := trialProfileValue_poly_approx (D := 11) hW_pos hB2_lt (j := a) (by simp)
            exact (abs_nonneg _).trans h0
          have hm_nn : 0 ≤ (trialCellMidpoint (a + (b - a)) : ℝ) ^ q :=
            pow_nonneg (by unfold trialCellMidpoint trialMesh; positivity) q
          exact add_nonneg (mul_nonneg (mul_nonneg trialMesh_pos.le hp_nn) hm_nn)
            (div_nonneg (by exact_mod_cast htrunc_nn) iScale_pos.le))
        (fun t ht => margIntegrandLtC_approx hW_pos (by omega : a + (b - a) ≤ C_sh) hB2_lt hA1 hA2 ht)
        herr_mul.2
      have hq_ok := of_decide_eq_true (List.all_eq_true.mp hall_q q (List.mem_range.mpr hq))
      have hsub : ((margPrefCommonEnds.getD (m + 1) []).getD q (IBox.ofInt 0)).mem (margPref C_sh q b) := by
        refine ⟨?_, ?_⟩
        · exact (div_le_div_of_nonneg_right (Int.cast_le.mpr hq_ok.1) iScale_pos.le).trans hsb.1
        · exact hsb.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hq_ok.2) iScale_pos.le)
      simpa only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using hsub


/-- Certified `IBox` upper bound on `rhoBar_one_two_poly_approx` error
`1 / (4 * N₀^2) + (W / (N₀ + 1/2))^D / (D * (1 - W / (N₀ + 1/2)))`. -/
def rhoMidErrBox (N₀ W D : ℕ) : IBox :=
  let t1 := IBox.ofRat 1 (4 * (N₀ : ℤ) * (N₀ : ℤ))
  let r := IBox.ofRat (2 * (W : ℤ)) (2 * (N₀ : ℤ) + 1)
  let den := (IBox.ofInt (D : ℤ)).mulFast ((IBox.ofInt 1).sub r)
  let t2 := (r.pow D).mulFast den.invPos
  t1.add t2

lemma mem_rhoMidErrBox {N₀ W D : ℕ} (hN : 0 < N₀) (hD : 0 < D)
    (hden : 0 < ((IBox.ofInt (D : ℤ)).mulFast ((IBox.ofInt 1).sub (IBox.ofRat (2 * (W : ℤ)) (2 * (N₀ : ℤ) + 1)))).lo) :
    (rhoMidErrBox N₀ W D).mem
      (1 / (4 * (N₀ : ℝ) ^ 2) +
        ((W : ℝ) / ((N₀ : ℝ) + 1 / 2)) ^ D / ((D : ℝ) * (1 - (W : ℝ) / ((N₀ : ℝ) + 1 / 2)))) := by
  have h1 : (IBox.ofRat 1 (4 * (N₀ : ℤ) * (N₀ : ℤ))).mem (1 / (4 * (N₀ : ℝ) ^ 2)) := by
    have hm := IBox.mem_ofRat 1 (by positivity : (0 : ℤ) < 4 * (N₀ : ℤ) * (N₀ : ℤ))
    convert hm using 1; push_cast; ring
  have hr : (IBox.ofRat (2 * (W : ℤ)) (2 * (N₀ : ℤ) + 1)).mem ((W : ℝ) / ((N₀ : ℝ) + 1 / 2)) := by
    have hm := IBox.mem_ofRat (2 * (W : ℤ)) (by positivity : (0 : ℤ) < 2 * (N₀ : ℤ) + 1)
    convert hm using 1
    have hpos : (0 : ℝ) < (N₀ : ℝ) + 1 / 2 := by positivity
    push_cast; field_simp [hpos.ne']
  have hden_m : ((IBox.ofInt (D : ℤ)).mulFast ((IBox.ofInt 1).sub (IBox.ofRat (2 * (W : ℤ)) (2 * (N₀ : ℤ) + 1)))).mem
      ((D : ℝ) * (1 - (W : ℝ) / ((N₀ : ℝ) + 1 / 2))) :=
    IBox.mem_mulFast (by simpa using IBox.mem_ofInt (D : ℤ))
      (IBox.mem_sub (by simpa using IBox.mem_ofInt 1) hr)
  have ht2 := IBox.mem_mulFast (IBox.mem_pow hr D) (IBox.mem_invPos hden_m hden)
  unfold rhoMidErrBox; dsimp only
  convert IBox.mem_add h1 ht2 using 1
  simp only [div_eq_mul_inv]

/-- Single `margPref` endpoint propagation step on `[N₀, N₀ + W]` when `C_sh ≤ N₀` and `N₀ + W ≤ 2 * C_sh`. -/
def margMidStepBox (mp0 : IBox) (C_sh N₀ W : ℕ) (logA : IBox) (q : ℕ) : IBox :=
  let tm := IBox.ofRat 2742997 258046918656
  let A := IBox.ofRat (2 * (N₀ : ℤ) + 1) (2 * (C_sh : ℤ))
  let B := IBox.ofRat (W : ℤ) (C_sh : ℤ)
  let pRho := oneSubLogCoeffsBox A B logA 11
  let eRho := (rhoMidErrBox N₀ W 11).hi
  let pProf := polyScaleBox tm (profPolyBox N₀ W 11)
  let eProf := (tm.mulFast (profPolyErrBox N₀ W 11)).hi
  let rp := polyProdTruncBox pRho pProf eRho eProf 11
  let pMid := midPowPolyBox N₀ W q
  let tot := polyProdTruncBox rp.1 pMid rp.2 0 11
  let errHi := ((IBox.ofInt (W : ℤ)).mulFast (IBox.mk 0 tot.2)).hi
  prefixStepEndBox mp0 W tot.1 errHi

/-- Unified checker for a single tail step (LtC when `b ≤ C_sh`, Mid when `C_sh ≤ a ∧ b ≤ 2 * C_sh`). -/
def checkMargTailStep (C_sh : ℕ) (blks : List (ℕ × ℕ × ℤ × ℤ)) (ends : List (List IBox)) (i : ℕ) : Bool :=
  let blk := blks.getD i (0, 0, 0, 0)
  let a := blk.1
  let b := blk.2.1
  let logLo := blk.2.2.1
  let logHi := blk.2.2.2
  let W := b - a
  let prev := ends.getD i []
  let nxt := ends.getD (i + 1) []
  let tc := IBox.ofRat ((2 * (a : ℤ) + 1) * 2742997) (2 * 258046918656)
  let wh := IBox.ofRat ((W : ℤ) * 2742997) 258046918656
  let A1 := (IBox.ofInt 1).add (tc.mulFast (IBox.ofRat 1 100))
  let B1 := wh.mulFast (IBox.ofRat 1 100)
  let A2 := (IBox.ofInt 1).add (tc.mulFast (IBox.ofRat 907 5))
  let B2 := wh.mulFast (IBox.ofRat 907 5)
  let D1 := A1.mulFast ((IBox.ofInt 1).sub (B1.mulFast A1.invPos))
  let D2 := A2.mulFast ((IBox.ofInt 1).sub (B2.mulFast A2.invPos))
  let geomOk := decide (a < b ∧ 0 < A1.lo ∧ 0 < A2.lo ∧ 0 < D1.lo ∧ 0 < D2.lo ∧
    0 < ((IBox.ofInt 1).sub (B2.mulFast A2.invPos)).lo)
  if b ≤ C_sh then
    geomOk &&
    (List.range 13).all (fun q =>
      let sb := margLtCStepBox (prev.getD q (IBox.ofInt 0)) a W q
      let nb := nxt.getD q (IBox.ofInt 0)
      decide (nb.lo ≤ sb.lo ∧ sb.hi ≤ nb.hi))
  else
    let A := IBox.ofRat (2 * (a : ℤ) + 1) (2 * (C_sh : ℤ))
    let r := IBox.ofRat (2 * (W : ℤ)) (2 * (a : ℤ) + 1)
    let rden := (IBox.ofInt 11).mulFast ((IBox.ofInt 1).sub r)
    let logA : IBox := ⟨logLo, logHi⟩
    let eLo := (⟨logLo, logLo⟩ : IBox).expHalve 12
    let eHi := (⟨logHi, logHi⟩ : IBox).expHalve 12
    let midOk := decide (C_sh ≤ a ∧ b ≤ 2 * C_sh ∧ W < a ∧ 0 < A.lo ∧ 0 < rden.lo ∧
      0 ≤ logLo ∧ logLo ≤ logHi ∧ logHi * 1000 ≤ iScale * 4096 ∧
      eLo.hi * (2 * (C_sh : ℤ)) ≤ (2 * (a : ℤ) + 1) * iScale ∧
      (2 * (a : ℤ) + 1) * iScale ≤ eHi.lo * (2 * (C_sh : ℤ)))
    geomOk && midOk &&
    (List.range 13).all (fun q =>
      let sb := margMidStepBox (prev.getD q (IBox.ofInt 0)) C_sh a W logA q
      let nb := nxt.getD q (IBox.ofInt 0)
      decide (nb.lo ≤ sb.lo ∧ sb.hi ≤ nb.hi))

def checkMargTailRange (C_sh : ℕ) (blks : List (ℕ × ℕ × ℤ × ℤ)) (ends : List (List IBox)) (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all (fun d => checkMargTailStep C_sh blks ends (lo + d))

private lemma mem_margPrefTailEnds {C_sh : ℕ} (hC : 46580 ≤ C_sh)
    (blks : List (ℕ × ℕ × ℤ × ℤ)) (ends : List (List IBox)) (n : ℕ)
    (hstart : (blks.getD 0 (0, 0, 0, 0)).1 = 46580)
    (hchain : (List.range (n - 1)).all (fun i =>
      (blks.getD i (0, 0, 0, 0)).2.1 == (blks.getD (i + 1) (0, 0, 0, 0)).1) = true)
    (hinit : (List.range 13).all (fun q =>
      (ends.getD 0 []).getD q (IBox.ofInt 0) ==
      (margPrefCommonEnds.getD 44 []).getD q (IBox.ofInt 0)) = true)
    (hsteps : ∀ i < n, checkMargTailStep C_sh blks ends i = true)
    (k : ℕ) (hk : k ≤ n) (q : ℕ) (hq : q < 13) :
    ((ends.getD k []).getD q (IBox.ofInt 0)).mem
      (margPref C_sh q (if k = 0 then 46580 else (blks.getD (k - 1) (0, 0, 0, 0)).2.1)) := by
  induction k with
  | zero =>
      simp only [↓reduceIte]
      have h0 := beq_iff_eq.mp (List.all_eq_true.mp hinit q (List.mem_range.mpr hq))
      rw [h0]
      have hc := mem_margPrefCommonEnds hC 44 (by omega) q hq
      have h44 : (if (44 : ℕ) = 0 then 0 else (margPrefCommonBlocks.getD (44 - 1) (0, 0)).2) = 46580 := by
        simpa using margPrefCommonBlocks_chain.2.1
      rwa [h44] at hc
  | succ m ih =>
      have hm_lt : m < n := by omega
      have hstep := hsteps m hm_lt
      unfold checkMargTailStep at hstep
      set a := (blks.getD m (0, 0, 0, 0)).1
      set b := (blks.getD m (0, 0, 0, 0)).2.1
      set logLo := (blks.getD m (0, 0, 0, 0)).2.2.1
      set logHi := (blks.getD m (0, 0, 0, 0)).2.2.2
      have ha_eq : (if m = 0 then 46580 else (blks.getD (m - 1) (0, 0, 0, 0)).2.1) = a := by
        by_cases hm0 : m = 0
        · subst hm0; exact hstart.symm
        · simp only [hm0, ↓reduceIte]
          have hch := beq_iff_eq.mp (List.all_eq_true.mp hchain (m - 1) (List.mem_range.mpr (by omega)))
          have hm1 : m - 1 + 1 = m := by omega
          rwa [hm1] at hch
      have hprev : ((ends.getD m []).getD q (IBox.ofInt 0)).mem (margPref C_sh q a) := by
        have h1 := ih (by omega); rwa [ha_eq] at h1
      have htm_mem : (IBox.ofRat 2742997 258046918656).mem (trialMesh : ℝ) := by
        have h1 := IBox.mem_ofRat 2742997 (by decide : (0 : ℤ) < 258046918656); have heq : ((2742997 : ℤ) : ℝ) / ((258046918656 : ℤ) : ℝ) = (trialMesh : ℝ) := by unfold trialMesh; push_cast; norm_num
        rwa [heq] at h1
      have hB2_of : ∀ (hW_pos : 0 < b - a)
          (hA2 : 0 < ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (a : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).lo)
          (homr2 : 0 < ((IBox.ofInt 1).sub (((IBox.ofRat (((b - a : ℕ) : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 907 5)).mulFast
            ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (a : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).invPos)).lo),
          ((907 / 5 : ℝ) * (((b - a : ℕ) : ℝ) * (trialMesh : ℝ))) < 1 + (907 / 5 : ℝ) * (trialCellMidpoint a : ℝ) := by
        intro hW_pos hA2 homr2
        have hA2_r : (0 : ℝ) < 1 + (907 / 5 : ℝ) * (trialCellMidpoint a : ℝ) := by
          unfold trialCellMidpoint trialMesh; positivity
        have htc : (IBox.ofRat ((2 * (a : ℤ) + 1) * 2742997) (2 * 258046918656)).mem (trialCellMidpoint a : ℝ) := by
          have h1 := IBox.mem_ofRat ((2 * (a : ℤ) + 1) * 2742997) (by decide : (0 : ℤ) < 2 * 258046918656)
          have heq : (((2 * (a : ℤ) + 1) * 2742997 : ℤ) : ℝ) / ((2 * 258046918656 : ℤ) : ℝ) = (trialCellMidpoint a : ℝ) := by
            unfold trialCellMidpoint trialMesh; push_cast; ring
          rwa [heq] at h1
        have hwh : (IBox.ofRat (((b - a : ℕ) : ℤ) * 2742997) 258046918656).mem (((b - a : ℕ) : ℝ) * (trialMesh : ℝ)) := by
          have h1 := IBox.mem_ofRat (((b - a : ℕ) : ℤ) * 2742997) (by decide : (0 : ℤ) < 258046918656)
          have heq : ((((b - a : ℕ) : ℤ) * 2742997 : ℤ) : ℝ) / ((258046918656 : ℤ) : ℝ) = ((b - a : ℕ) : ℝ) * (trialMesh : ℝ) := by
            unfold trialMesh; push_cast; ring
          rwa [heq] at h1
        have h907 : (IBox.ofRat 907 5).mem (907 / 5 : ℝ) := by simpa using IBox.mem_ofRat 907 (by decide : (0 : ℤ) < 5)
        have hA2m : ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (a : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).mem
            (1 + (907 / 5 : ℝ) * (trialCellMidpoint a : ℝ)) := by
          have h := IBox.mem_add (by simpa using IBox.mem_ofInt 1) (IBox.mem_mulFast htc h907); convert h using 1; ring
        have hB2m : ((IBox.ofRat (((b - a : ℕ) : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 907 5)).mem
            ((907 / 5 : ℝ) * (((b - a : ℕ) : ℝ) * (trialMesh : ℝ))) := by
          have h := IBox.mem_mulFast hwh h907; convert h using 1; ring
        have hr2 := IBox.mem_mulFast hB2m (IBox.mem_invPos hA2m hA2)
        have hom := IBox.mem_sub (by simpa using IBox.mem_ofInt 1) hr2
        have hpos : (0 : ℝ) < (((IBox.ofInt 1).sub (((IBox.ofRat (((b - a : ℕ) : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 907 5)).mulFast
            ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (a : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).invPos)).lo : ℝ) / (iScale : ℝ) :=
          div_pos (Int.cast_pos.mpr homr2) iScale_pos
        have hlt := lt_of_lt_of_le hpos hom.1
        have hsub_pos : 0 < 1 - ((907 / 5 : ℝ) * (((b - a : ℕ) : ℝ) * (trialMesh : ℝ))) / (1 + (907 / 5 : ℝ) * (trialCellMidpoint a : ℝ)) := by
          convert hlt using 1; ring
        exact (div_lt_one hA2_r).mp (sub_pos.mp hsub_pos)
      by_cases hbC : (blks.getD m (0, 0, 0, 0)).2.1 ≤ C_sh
      · simp only [hbC, ↓reduceIte, Bool.and_eq_true] at hstep
        rcases hstep with ⟨hgeom_b, hall_q⟩
        rcases of_decide_eq_true hgeom_b with ⟨hab, hA1, hA2, hD1, hD2, homr2⟩
        have hW_pos : 0 < b - a := by omega
        have hB2_lt := hB2_of hW_pos hA2 homr2
        have hfull_pm : PolyMem (polyMulBox (polyScaleBox (IBox.ofRat 2742997 258046918656) (profPolyBox a (b - a) 11))
            (midPowPolyBox a (b - a) q))
            (polyMul (polyScale (trialMesh : ℝ) (profPoly a (b - a) 11)) (midPowPolyReal a (b - a) q)) :=
          PolyMem.mul (PolyMem.scale htm_mem (mem_profPolyBox a (b - a) 11 hA1 hA2)) (PolyMem_midPowPolyBox a (b - a) q)
        have hcs_pm : PolyMem ((polyMulBox (polyScaleBox (IBox.ofRat 2742997 258046918656) (profPolyBox a (b - a) 11))
            (midPowPolyBox a (b - a) q)).take 11)
            ((polyMul (polyScale (trialMesh : ℝ) (profPoly a (b - a) 11)) (midPowPolyReal a (b - a) q)).take 11) :=
          PolyMem.take hfull_pm 11
        have hperr_mem := mem_profPolyErrBox a (b - a) 11 hA1 hA2 hD1 hD2
        have hmid_mem : (IBox.ofRat ((2 * ((a + (b - a) : ℕ) : ℤ) + 1) * 2742997) (2 * 258046918656)).mem
            (trialCellMidpoint (a + (b - a)) : ℝ) := by
          have h1 := IBox.mem_ofRat ((2 * ((a + (b - a) : ℕ) : ℤ) + 1) * 2742997) (by decide : (0 : ℤ) < 2 * 258046918656)
          have heq : (((2 * ((a + (b - a) : ℕ) : ℤ) + 1) * 2742997 : ℤ) : ℝ) / ((2 * 258046918656 : ℤ) : ℝ) =
              (trialCellMidpoint (a + (b - a)) : ℝ) := by unfold trialCellMidpoint trialMesh; push_cast; ring
          rwa [heq] at h1
        have htrunc_nn : (0 : ℤ) ≤ polyTruncErrHi (polyMulBox (polyScaleBox (IBox.ofRat 2742997 258046918656)
            (profPolyBox a (b - a) 11)) (midPowPolyBox a (b - a) q)) 11 := by
          have h1 := polyTruncErrHi_ge hfull_pm 11
          have hnn : 0 ≤ (((polyMul (polyScale (trialMesh : ℝ) (profPoly a (b - a) 11))
              (midPowPolyReal a (b - a) q)).drop 11).map (fun c => |c|)).sum :=
            List.sum_nonneg (fun x hx => by rcases List.mem_map.mp hx with ⟨c, _, rfl⟩; exact abs_nonneg c)
          have h2 := hnn.trans h1
          rw [le_div_iff₀ iScale_pos, zero_mul] at h2
          exact_mod_cast h2
        let tErr := polyTruncErrHi (polyMulBox (polyScaleBox (IBox.ofRat 2742997 258046918656)
            (profPolyBox a (b - a) 11)) (midPowPolyBox a (b - a) q)) 11
        have htrunc_r : (0 : ℝ) ≤ (tErr : ℝ) := by exact_mod_cast htrunc_nn
        have ht_mem : (IBox.mk 0 tErr).mem ((tErr : ℝ) / (iScale : ℝ)) :=
          ⟨by simp [div_nonneg htrunc_r iScale_pos.le], le_rfl⟩
        have hebox_mem := IBox.mem_add
          (IBox.mem_mulFast (IBox.mem_mulFast htm_mem hperr_mem) (IBox.mem_pow hmid_mem q)) ht_mem
        have herr_mul := IBox.mem_mulFast (by simpa using IBox.mem_ofInt ((b - a : ℕ) : ℤ)) hebox_mem
        have hsb := mem_prefixStepEndBox hab (fun j => margWeight C_sh j * (trialCellMidpoint j : ℝ) ^ q)
          hprev hcs_pm (List.length_take_le 11 _)
          (by
            have hp_nn : 0 ≤ profPolyErr a (b - a) 11 :=
              (abs_nonneg _).trans (trialProfileValue_poly_approx (D := 11) hW_pos hB2_lt (j := a) (by simp))
            have hm_nn : 0 ≤ (trialCellMidpoint (a + (b - a)) : ℝ) ^ q :=
              pow_nonneg (by unfold trialCellMidpoint trialMesh; positivity) q
            exact add_nonneg (mul_nonneg (mul_nonneg trialMesh_pos.le hp_nn) hm_nn)
              (div_nonneg (by exact_mod_cast htrunc_nn) iScale_pos.le))
          (fun t ht => margIntegrandLtC_approx hW_pos (by omega : a + (b - a) ≤ C_sh) hB2_lt hA1 hA2 ht)
          herr_mul.2
        have hq_ok := of_decide_eq_true (List.all_eq_true.mp hall_q q (List.mem_range.mpr hq))
        have hsub : ((ends.getD (m + 1) []).getD q (IBox.ofInt 0)).mem (margPref C_sh q b) :=
          ⟨(div_le_div_of_nonneg_right (Int.cast_le.mpr hq_ok.1) iScale_pos.le).trans hsb.1,
           hsb.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hq_ok.2) iScale_pos.le)⟩
        simpa only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using hsub
      · simp only [hbC, ↓reduceIte, Bool.and_eq_true] at hstep
        rcases hstep with ⟨⟨hgeom_b, hmid_b⟩, hall_q⟩
        rcases of_decide_eq_true hgeom_b with ⟨hab, hA1, hA2, hD1, hD2, homr2⟩
        rcases of_decide_eq_true hmid_b with ⟨haC, hb2C, hWa, hApos, hrden, hllo_nn, hllo_le, hlhi_sm, heLo_le, heHi_ge⟩
        have hW_pos : 0 < b - a := by omega
        have hC_pos : 0 < C_sh := by omega
        have ha_pos : 0 < a := by omega
        have hB2_lt := hB2_of hW_pos hA2 homr2
        have hAr_pos : (0 : ℝ) < ((a : ℝ) + 1 / 2) / (C_sh : ℝ) := by positivity
        have hA_mem : (IBox.ofRat (2 * (a : ℤ) + 1) (2 * (C_sh : ℤ))).mem (((a : ℝ) + 1 / 2) / (C_sh : ℝ)) := by
          have hm := IBox.mem_ofRat (2 * (a : ℤ) + 1) (by positivity : (0 : ℤ) < 2 * (C_sh : ℤ))
          convert hm using 1; push_cast; field_simp; try ring
        have hB_mem : (IBox.ofRat ((b - a : ℕ) : ℤ) (C_sh : ℤ)).mem (((b - a : ℕ) : ℝ) / (C_sh : ℝ)) := by
          have hm := IBox.mem_ofRat ((b - a : ℕ) : ℤ) (by positivity : (0 : ℤ) < (C_sh : ℤ))
          convert hm using 1
        have hlogA_mem : (⟨logLo, logHi⟩ : IBox).mem (Real.log (((a : ℝ) + 1 / 2) / (C_sh : ℝ))) :=
          mem_logA_of_check hC_pos hllo_nn hllo_le hlhi_sm heLo_le heHi_ge
        have hpRho_pm : PolyMem (oneSubLogCoeffsBox (IBox.ofRat (2 * (a : ℤ) + 1) (2 * (C_sh : ℤ)))
            (IBox.ofRat ((b - a : ℕ) : ℤ) (C_sh : ℤ)) ⟨logLo, logHi⟩ 11)
            (oneSubLogCoeffs (((a : ℝ) + 1 / 2) / (C_sh : ℝ)) (((b - a : ℕ) : ℝ) / (C_sh : ℝ)) 11) :=
          PolyMem_oneSubLogCoeffsBox hA_mem hB_mem hlogA_mem hApos 11
        have hpProf_pm : PolyMem (polyScaleBox (IBox.ofRat 2742997 258046918656) (profPolyBox a (b - a) 11))
            (polyScale (trialMesh : ℝ) (profPoly a (b - a) 11)) :=
          PolyMem.scale htm_mem (mem_profPolyBox a (b - a) 11 hA1 hA2)
        have heRho_mem := mem_rhoMidErrBox ha_pos (by decide : 0 < 11) hrden
        have heProf_mem := IBox.mem_mulFast htm_mem (mem_profPolyErrBox a (b - a) 11 hA1 hA2 hD1 hD2)
        have heRho_nn : (0 : ℤ) ≤ (rhoMidErrBox a (b - a) 11).hi := by
          have hnn : (0 : ℝ) ≤ 1 / (4 * (a : ℝ) ^ 2) +
              (((b - a : ℕ) : ℝ) / ((a : ℝ) + 1 / 2)) ^ 11 / ((11 : ℝ) * (1 - ((b - a : ℕ) : ℝ) / ((a : ℝ) + 1 / 2))) := by
            have hlt : ((b - a : ℕ) : ℝ) / ((a : ℝ) + 1 / 2) < 1 := by
              rw [div_lt_one (by positivity)]; have : ((b - a : ℕ) : ℝ) < (a : ℝ) := Nat.cast_lt.mpr hWa; linarith
            have h1sub : 0 < 1 - ((b - a : ℕ) : ℝ) / ((a : ℝ) + 1 / 2) := sub_pos.mpr hlt
            positivity
          have h2 := hnn.trans heRho_mem.2
          rw [le_div_iff₀ iScale_pos, zero_mul] at h2; exact_mod_cast h2
        have heProf_nn : (0 : ℤ) ≤ ((IBox.ofRat 2742997 258046918656).mulFast (profPolyErrBox a (b - a) 11)).hi := by
          have hnn : (0 : ℝ) ≤ (trialMesh : ℝ) * profPolyErr a (b - a) 11 :=
            mul_nonneg trialMesh_pos.le ((abs_nonneg _).trans (trialProfileValue_poly_approx (D := 11) hW_pos hB2_lt (j := a) (by simp)))
          have h2 := hnn.trans heProf_mem.2
          rw [le_div_iff₀ iScale_pos, zero_mul] at h2; exact_mod_cast h2
        set pRhoB := oneSubLogCoeffsBox (IBox.ofRat (2 * (a : ℤ) + 1) (2 * (C_sh : ℤ)))
            (IBox.ofRat ((b - a : ℕ) : ℤ) (C_sh : ℤ)) ⟨logLo, logHi⟩ 11
        set pRhoR := oneSubLogCoeffs (((a : ℝ) + 1 / 2) / (C_sh : ℝ)) (((b - a : ℕ) : ℝ) / (C_sh : ℝ)) 11
        set pProfB := polyScaleBox (IBox.ofRat 2742997 258046918656) (profPolyBox a (b - a) 11)
        set pProfR := polyScale (trialMesh : ℝ) (profPoly a (b - a) 11)
        set eRhoZ := (rhoMidErrBox a (b - a) 11).hi
        set eProfZ := ((IBox.ofRat 2742997 258046918656).mulFast (profPolyErrBox a (b - a) 11)).hi
        set rpB := polyProdTruncBox pRhoB pProfB eRhoZ eProfZ 11
        set rpR := (polyMul pRhoR pProfR).take 11
        set pMidB := midPowPolyBox a (b - a) q
        set pMidR := midPowPolyReal a (b - a) q
        set totB := polyProdTruncBox rpB.1 pMidB rpB.2 0 11
        set totR := (polyMul rpR pMidR).take 11
        have htot_pt : ∀ t < b - a,
            PolyMem totB.1 totR ∧
            |margWeight C_sh (a + t) * (trialCellMidpoint (a + t) : ℝ) ^ q -
              evalPoly totR ((t : ℝ) / ((b - a : ℕ) : ℝ))| ≤ (totB.2 : ℝ) / (iScale : ℝ) := by
          intro t ht
          have hu : |(t : ℝ) / ((b - a : ℕ) : ℝ)| ≤ 1 := by
            rw [abs_of_nonneg (by positivity), div_le_one (Nat.cast_pos.mpr hW_pos)]
            exact Nat.cast_le.mpr (le_of_lt ht)
          have hdist : |((a + t : ℕ) : ℝ) - (a : ℝ)| ≤ ((b - a : ℕ) : ℝ) := by
            push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg t)]
            exact Nat.cast_le.mpr (le_of_lt ht)
          have hueq : (((a + t : ℕ) : ℝ) - (a : ℝ)) / ((b - a : ℕ) : ℝ) = (t : ℝ) / ((b - a : ℕ) : ℝ) := by
            push_cast; ring
          have hrho_pt : |rhoBar C_sh (a + t) - evalPoly pRhoR ((t : ℝ) / ((b - a : ℕ) : ℝ))| ≤ (eRhoZ : ℝ) / (iScale : ℝ) := by
            have h1 := rhoBar_one_two_poly_approx hC_pos hW_pos (by decide : 1 ≤ 11) haC hb2C
              (by have : ((b - a : ℕ) : ℝ) < (a : ℝ) := Nat.cast_lt.mpr hWa; linarith)
              (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hdist
            rw [hueq] at h1
            exact h1.trans heRho_mem.2
          have hprof_pt : |(trialMesh : ℝ) * (trialProfileValue (a + t) : ℝ) -
              evalPoly pProfR ((t : ℝ) / ((b - a : ℕ) : ℝ))| ≤ (eProfZ : ℝ) / (iScale : ℝ) := by
            have h1 := trialProfileValue_poly_approx (D := 11) hW_pos hB2_lt hdist
            rw [hueq] at h1
            have h2 : (trialMesh : ℝ) * (trialProfileValue (a + t) : ℝ) - evalPoly pProfR ((t : ℝ) / ((b - a : ℕ) : ℝ)) =
                (trialMesh : ℝ) * ((trialProfileValue (a + t) : ℝ) - evalPoly (profPoly a (b - a) 11) ((t : ℝ) / ((b - a : ℕ) : ℝ))) := by
              dsimp [pProfR]; rw [evalPoly_polyScale]; ring
            rw [h2, abs_mul, abs_of_pos trialMesh_pos]
            exact (mul_le_mul_of_nonneg_left h1 trialMesh_pos.le).trans heProf_mem.2
          have hrp := mem_polyProdTruncBox hpRho_pm hpProf_pm heRho_nn heProf_nn hu hrho_pt hprof_pt 11
          have hrp2_nn : (0 : ℤ) ≤ rpB.2 := by
            have h1 := (abs_nonneg _).trans hrp.2
            rw [le_div_iff₀ iScale_pos, zero_mul] at h1; exact_mod_cast h1
          have hmid_pt : |(trialCellMidpoint (a + t) : ℝ) ^ q - evalPoly pMidR ((t : ℝ) / ((b - a : ℕ) : ℝ))| ≤
              ((0 : ℤ) : ℝ) / (iScale : ℝ) := by
            rw [evalPoly_midPowPolyReal hW_pos t, sub_self, abs_zero]; simp
          have htot := mem_polyProdTruncBox hrp.1 (PolyMem_midPowPolyBox a (b - a) q) hrp2_nn le_rfl hu hrp.2 hmid_pt 11
          refine ⟨htot.1, ?_⟩
          have hmw : margWeight C_sh (a + t) = rhoBar C_sh (a + t) * ((trialMesh : ℝ) * (trialProfileValue (a + t) : ℝ)) := by
            unfold margWeight; ring
          rw [hmw]; exact htot.2
        have htot_pm : PolyMem totB.1 totR := (htot_pt 0 hW_pos).1
        have htot2_nn : (0 : ℤ) ≤ totB.2 := by
          have h1 := (abs_nonneg _).trans (htot_pt 0 hW_pos).2
          rw [le_div_iff₀ iScale_pos, zero_mul] at h1; exact_mod_cast h1
        have htot2_r : (0 : ℝ) ≤ (totB.2 : ℝ) := by exact_mod_cast htot2_nn
        have herr_mul := IBox.mem_mulFast (by simpa using IBox.mem_ofInt ((b - a : ℕ) : ℤ))
          (⟨by simp [div_nonneg htot2_r iScale_pos.le], le_rfl⟩ :
            (IBox.mk 0 totB.2).mem ((totB.2 : ℝ) / (iScale : ℝ)))
        have hsb := mem_prefixStepEndBox hab (fun j => margWeight C_sh j * (trialCellMidpoint j : ℝ) ^ q)
          hprev htot_pm (List.length_take_le 11 _)
          (div_nonneg htot2_r iScale_pos.le)
          (fun t ht => (htot_pt t (Finset.mem_range.mp ht)).2)
          herr_mul.2
        have hq_ok := of_decide_eq_true (List.all_eq_true.mp hall_q q (List.mem_range.mpr hq))
        have hsub : ((ends.getD (m + 1) []).getD q (IBox.ofInt 0)).mem (margPref C_sh q b) :=
          ⟨(div_le_div_of_nonneg_right (Int.cast_le.mpr hq_ok.1) iScale_pos.le).trans hsb.1,
           hsb.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hq_ok.2) iScale_pos.le)⟩
        simpa only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using hsub

/-- Certified tail blocks for `margPref 68225` covering `[46580, 89197]`. -/
def margPref68225Blocks : List (ℕ × ℕ × ℤ × ℤ) := [
  (46580, 49152, 0, 0),
  (49152, 52652, 0, 0),
  (52652, 56152, 0, 0),
  (56152, 59652, 0, 0),
  (59652, 63152, 0, 0),
  (63152, 66652, 0, 0),
  (66652, 68225, 0, 0),
  (68225, 71725, 7328664948181, 7328664999381),
  (71725, 75225, 50035266318762168, 50035266318813368),
  (75225, 78725, 97679202626078944, 97679202626130144),
  (78725, 82225, 143156051595076368, 143156051595178768),
  (82225, 85725, 186654406337850496, 186654406337901696),
  (85725, 89197, 228339264341804448, 228339264341855648)
]

/-- Certified endpoint `IBox`es for `margPref 68225` (`k = 0..13`, `q = 0..12`). -/
def margPref68225Ends : List (List IBox) := [
  [⟨74107205883414842, 74107205885003059⟩, ⟨15148949835130152, 15148949835737786⟩, ⟨4824894649879048, 4824894650480042⟩, ⟨1767884738765560, 1767884739601785⟩, ⟨695442672404707, 695442673465833⟩, ⟨285740190276867, 285740191651119⟩, ⟨120924697319060, 120924698999357⟩, ⟨52282984854403, 52282986927240⟩, ⟨22975442525119, 22975444984785⟩, ⟨10226080454949, 10226083389380⟩, ⟨4598567583693, 4598570988189⟩, ⟨2085524816985, 2085528780464⟩, ⟨952557108675, 952561631125⟩],
  [⟨77225699970149245, 77225699971750419⟩, ⟨16735630517450441, 16735630518085734⟩, ⟨5632387398147821, 5632387398784419⟩, ⟨2178932362364257, 2178932363249061⟩, ⟨904733388679748, 904733389799296⟩, ⟨392329086731575, 392329088181575⟩, ⟨175221966019521, 175221967792468⟩, ⟨79949077481524, 79949079668683⟩, ⟨37075512649213, 37075515244559⟩, ⟨17413914987686, 17413918084436⟩, ⟨8263601020338, 8263604612674⟩, ⟨3954745477568, 3954749659751⟩, ⟨1906111829298, 1906116601314⟩],
  [⟨81447099740464377, 81447099742086667⟩, ⟨19019670235586548, 19019670236264163⟩, ⟨6868681821774650, 6868681822456363⟩, ⟨2848371443763222, 2848371444711963⟩, ⟨1267369319617934, 1267369320818821⟩, ⟨588846421882911, 588846423435959⟩, ⟨281759031134846, 281759033035589⟩, ⟨137728062453469, 137728064796168⟩, ⟨68423366687308, 68423369467249⟩, ⟨34428203301180, 34428206619946⟩, ⟨17501795165033, 17501799012952⟩, ⟨8972702010620, 8972706490387⟩, ⟨4632780281618, 4632785393215⟩],
  [⟨85645637244090928, 85645637245730834⟩, ⟨21447552608173055, 21447552608887321⟩, ⟨8273134243510429, 8273134244244577⟩, ⟨3661082288438822, 3661082289450188⟩, ⟨1737820433734613, 1737820435017222⟩, ⟨861268372261935, 861268373918035⟩, ⟨439563214200353, 439563216227532⟩, ⟨229169563860883, 229169566359122⟩, ⟨121428283391013, 121428286355550⟩, ⟨65163430274155, 65163433813186⟩, ⟨35329834541983, 35329838645483⟩, ⟨19317380834385, 19317385611735⟩, ⟨10637268876991, 10637274328167⟩],
  [⟨89823883165185722, 89823883166843243⟩, ⟨24019157180101922, 24019157180857272⟩, ⟨9856373702390072, 9856373703168254⟩, ⟨4636119361463682, 4636119362537627⟩, ⟨2338478889224797, 2338478890590378⟩, ⟨1231408176579228, 1231408178338963⟩, ⟨667721085728551, 667721087881774⟩, ⟨369850835379358, 369850838033136⟩, ⟨208197948716810, 208197951865947⟩, ⟨118697464178384, 118697467937678⟩, ⟨68368460902935, 68368465262019⟩, ⟨39713308911393, 39713313986324⟩, ⟨23232145132149, 23232150922903⟩],
  [⟨93983971941021104, 93983971942696241⟩, ⟨26734366019015086, 26734366019804739⟩, ⟨11629017437781759, 11629017438604911⟩, ⟨5793715768537619, 5793715769675358⟩, ⟨3094632861513137, 3094632862958580⟩, ⟨1725469087948148, 1725469089812102⟩, ⟨990620855778040, 990620858057750⟩, ⟨580942807105422, 580942809914740⟩, ⟨346233882450349, 346233885784973⟩, ⟨208985195768891, 208985199748449⟩, ⟨127440385073685, 127440389688351⟩, ⟨78372155853536, 78372161226635⟩, ⟨48538620150532, 48538626280864⟩],
  [⟨98127695244170595, 98127695245863347⟩, ⟨29593063199779052, 29593063200607978⟩, ⟨13601670909652816, 13601670910524327⟩, ⟨7155281513980794, 7155281515184319⟩, ⟨4034640744063307, 4034640745593812⟩, ⟨2374595532371390, 2374595534338831⟩, ⟨1438986028808815, 1438986031216321⟩, ⟨890712559052821, 890712562017679⟩, ⟨560301259424758, 560301262943979⟩, ⟨356952600254473, 356952604456045⟩, ⟨229742692617058, 229742697487306⟩, ⟨149119199720125, 149119205390806⟩, ⟨97475279587034, 97475286056944⟩],
  [⟨99985084956138319, 99985084957839014⟩, ⟨30924548142928639, 30924548143775626⟩, ⟨14556200010485612, 14556200011379711⟩, ⟨7839605518025229, 7839605519257010⟩, ⟨4525270696728260, 4525270698297024⟩, ⟨2726371382132285, 2726371384146093⟩, ⟨1691216561061098, 1691216563526931⟩, ⟨1071575237348528, 1071575240383342⟩, ⟨689995269075641, 689995272677883⟩, ⟨449958505801607, 449958510102229⟩, ⟨296441915331577, 296441920316747⟩, ⟨196954736072810, 196954741877285⟩, ⟨131783653789163, 131783660411748⟩],
  [⟨104003795855739461, 104003795858336334⟩, ⟨33913076956925025, 33913076958481621⟩, ⟨16779093693796427, 16779093695250968⟩, ⟨9493357835225192, 9493357836910143⟩, ⟨5755858807571582, 5755858809515378⟩, ⟨3642265694723144, 3642265697069577⟩, ⟨2373034318808424, 2373034321565760⟩, ⟨1579245156221866, 1579245159543543⟩, ⟨1068076036794831, 1068076040674433⟩, ⟨731587658217464, 731587662814668⟩, ⟨506268401987008, 506268407286313⟩, ⟨353317190423313, 353317196568539⟩, ⟨248328718388766, 248328725379764⟩],
  [⟨107809184202302531, 107809184205745882⟩, ⟨36884546562231902, 36884546564491309⟩, ⟨19099829689821269, 19099829691853124⟩, ⟨11306209614560395, 11306209616736910⟩, ⟨7172242521653693, 7172242524015652⟩, ⟨4749097315757545, 4749097318480686⟩, ⟨3238129945885562, 3238129948980542⟩, ⟨2255528204259103, 2255528207908284⟩, ⟨1596855517845554, 1596855522048113⟩, ⟨1145113124147351, 1145113129072266⟩, ⟨829721521218389, 829721526860325⟩, ⟨606364471045187, 606364477554338⟩, ⟨446332307664820, 446332315046295⟩],
  [⟨111412756855150807, 111412756859396385⟩, ⟨39832495226269852, 39832495229229225⟩, ⟨21511852370403497, 21511852373033284⟩, ⟨13280075652898810, 13280075655601574⟩, ⟨8787823545816755, 8787823548643601⟩, ⟨6071654754068622, 6071654757222548⟩, ⟨4320996662061650, 4320996665554057⟩, ⟨3142296280277769, 3142296284309567⟩, ⟨2323161431231814, 2323161435805747⟩, ⟨1740094653230193, 1740094658528669⟩, ⟨1317206943483428, 1317206949512258⟩, ⟨1005843409450363, 1005843416365910⟩, ⟨773748451104421, 773748458910887⟩],
  [⟨114824851986275417, 114824851991294311⟩, ⟨42750746376828951, 42750746380487042⟩, ⟨24008128751525637, 24008128754783298⟩, ⟨15415730774343541, 15415730777618846⟩, ⟨10615241965400810, 10615241968752433⟩, ⟨7635570151328233, 7635570154987194⟩, ⟨5659615211327980, 5659615215293245⟩, ⟨4288254226381878, 4288254230866086⟩, ⟨3304341460157249, 3304341465171904⟩, ⟨2580321984555606, 2580321990293862⟩, ⟨2036842955220057, 2036842961698568⟩, ⟨1622291955558981, 1622291962941865⟩, ⟨1301887778075484, 1301887786368919⟩],
  [⟨118054807915469480, 118054807921236465⟩, ⟨45633385281750978, 45633385286121403⟩, ⟨26581170122889494, 26581170126808758⟩, ⟨17712758092812014, 17712758096707042⟩, ⟨12666160420840410, 12666160424781064⟩, ⟨9467013262982070, 9467013267212057⟩, ⟨7295306100598630, 7295306105120250⟩, ⟨5749326641540332, 5749326646571673⟩, ⟨4609625074410620, 4609625079966315⟩, ⟨3746595976976863, 3746595983260258⟩, ⟨3079061430599696, 3079061437630780⟩, ⟨2553784357278648, 2553784365221837⟩, ⟨2134537092041442, 2134537100923487⟩],
  [⟨121087319042403008, 121087319048883082⟩, ⟨48452185988623150, 48452185993701855⟩, ⟨29201665402460406, 29201665407061399⟩, ⟨20149218862381736, 20149218866941505⟩, ⟨14931808627355355, 14931808631951311⟩, ⟨11574100490988105, 11574100495866885⟩, ⟨9255186186608741, 9255186191773380⟩, ⟨7572522758843659, 7572522764524298⟩, ⟨6305891715958355, 6305891722163808⟩, ⟨5324976230405766, 5324976237345657⟩, ⟨4547939908669977, 4547939916370045⟩, ⟨3920936118512642, 3920936127151176⟩, ⟨3407172860299363, 3407172869892658⟩]
]

private lemma margPref68225_chunk_0 : checkMargTailRange 68225 margPref68225Blocks margPref68225Ends 0 4 = true := by decide +kernel
private lemma margPref68225_chunk_1 : checkMargTailRange 68225 margPref68225Blocks margPref68225Ends 4 8 = true := by decide +kernel
private lemma margPref68225_chunk_2 : checkMargTailRange 68225 margPref68225Blocks margPref68225Ends 8 12 = true := by decide +kernel
private lemma margPref68225_chunk_3 : checkMargTailRange 68225 margPref68225Blocks margPref68225Ends 12 13 = true := by decide +kernel

private lemma margPref68225_chain :
    (margPref68225Blocks.getD 0 (0, 0, 0, 0)).1 = 46580 ∧
    (margPref68225Blocks.getD 12 (0, 0, 0, 0)).2.1 = 89197 ∧
    (List.range 12).all (fun i =>
      (margPref68225Blocks.getD i (0, 0, 0, 0)).2.1 ==
      (margPref68225Blocks.getD (i + 1) (0, 0, 0, 0)).1) = true ∧
    (List.range 13).all (fun q =>
      (margPref68225Ends.getD 0 []).getD q (IBox.ofInt 0) ==
      (margPrefCommonEnds.getD 44 []).getD q (IBox.ofInt 0)) = true := by
  decide

private lemma checkMarg68225Step_all (i : ℕ) (hi : i < 13) :
    checkMargTailStep 68225 margPref68225Blocks margPref68225Ends i = true := by
  by_cases h0 : i < 4
  · have := List.all_eq_true.mp margPref68225_chunk_0 i (List.mem_range.mpr (by omega)); simpa using this
  by_cases h1 : i < 8
  · have := List.all_eq_true.mp margPref68225_chunk_1 (i - 4) (List.mem_range.mpr (by omega)); simpa [Nat.add_sub_of_le (by omega : 4 ≤ i)] using this
  by_cases h2 : i < 12
  · have := List.all_eq_true.mp margPref68225_chunk_2 (i - 8) (List.mem_range.mpr (by omega)); simpa [Nat.add_sub_of_le (by omega : 8 ≤ i)] using this
  · have := List.all_eq_true.mp margPref68225_chunk_3 (i - 12) (List.mem_range.mpr (by omega)); simpa [Nat.add_sub_of_le (by omega : 12 ≤ i)] using this

theorem mem_margPref68225Ends (k : ℕ) (hk : k ≤ 13) (q : ℕ) (hq : q < 13) :
    ((margPref68225Ends.getD k []).getD q (IBox.ofInt 0)).mem
      (margPref 68225 q (if k = 0 then 46580 else (margPref68225Blocks.getD (k - 1) (0, 0, 0, 0)).2.1)) :=
  mem_margPrefTailEnds (C_sh := 68225) (by omega) margPref68225Blocks margPref68225Ends 13
    margPref68225_chain.1 margPref68225_chain.2.2.1 margPref68225_chain.2.2.2
    checkMarg68225Step_all k hk q hq

/-- Certified tail blocks for `margPref 49152` covering `[46580, 95599]`. -/
def margPref49152Blocks : List (ℕ × ℕ × ℤ × ℤ) := [
  (46580, 49152, 0, 0),
  (49152, 52652, 10172474250749, 10172474353149),
  (52652, 56152, 68796183308268536, 68796183308319736),
  (56152, 59652, 133153666265554752, 133153666265657152),
  (59652, 63152, 193618521288810432, 193618521288861632),
  (63152, 66652, 250634898769540704, 250634898769591904),
  (66652, 70152, 304575017773370368, 304575017773421568),
  (70152, 73652, 355753906306967424, 355753906307018624),
  (73652, 77152, 404440549138607552, 404440549138658752),
  (77152, 80652, 450866445165899584, 450866445166001984),
  (80652, 84152, 495232264705664512, 495232264705715712),
  (84152, 87652, 537713091523521472, 537713091523572672),
  (87652, 91152, 578462595968026496, 578462595968128896),
  (91152, 94652, 617616390540925824, 617616390540977024),
  (94652, 95599, 655294752882177408, 655294752882228608)
]

/-- Certified endpoint `IBox`es for `margPref 49152` (`k = 0..15`, `q = 0..12`). -/
def margPref49152Ends : List (List IBox) := [
  [⟨74107205883414842, 74107205885003059⟩, ⟨15148949835130152, 15148949835737786⟩, ⟨4824894649879048, 4824894650480042⟩, ⟨1767884738765560, 1767884739601785⟩, ⟨695442672404707, 695442673465833⟩, ⟨285740190276867, 285740191651119⟩, ⟨120924697319060, 120924698999357⟩, ⟨52282984854403, 52282986927240⟩, ⟨22975442525119, 22975444984785⟩, ⟨10226080454949, 10226083389380⟩, ⟨4598567583693, 4598570988189⟩, ⟨2085524816985, 2085528780464⟩, ⟨952557108675, 952561631125⟩],
  [⟨77225699970149245, 77225699971750419⟩, ⟨16735630517450441, 16735630518085734⟩, ⟨5632387398147821, 5632387398784419⟩, ⟨2178932362364257, 2178932363249061⟩, ⟨904733388679748, 904733389799296⟩, ⟨392329086731575, 392329088181575⟩, ⟨175221966019521, 175221967792468⟩, ⟨79949077481524, 79949079668683⟩, ⟨37075512649213, 37075515244559⟩, ⟨17413914987686, 17413918084436⟩, ⟨8263601020338, 8263604612674⟩, ⟨3954745477568, 3954749659751⟩, ⟨1906111829298, 1906116601314⟩],
  [⟨81300386678950203, 81300386681893263⟩, ⟨18939389185494356, 18939389186906433⟩, ⟨6824740872782057, 6824740873872978⟩, ⟨2824314699263413, 2824314700442075⟩, ⟨1254195424139012, 1254195425466466⟩, ⟨581630357647180, 581630359273642⟩, ⟨277805417193736, 277805419131000⟩, ⟨135561382911950, 135561385277020⟩, ⟨67235683774094, 67235686561385⟩, ⟨33777009014283, 33777012331300⟩, ⟨17144667296456, 17144671144376⟩, ⟨8776800038335, 8776804518099⟩, ⟨4525293611307, 4525298722909⟩],
  [⟨85073681955486025, 85073681959639136⟩, ⟨21120529675104648, 21120529677269745⟩, ⟨8085976820733557, 8085976822298971⟩, ⟨3553871000772791, 3553871002271761⟩, ⟨1676349429505294, 1676349431063015⟩, ⟨825991664775016, 825991666592352⟩, ⟨419301078587320, 419301080700565⟩, ⟨217521513109414, 217521515658412⟩, ⟨114726605811690, 114726608798013⟩, ⟨61304495833799, 61304499378079⟩, ⟨33106031994672, 33106036098174⟩, ⟨18034869003194, 18034873780542⟩, ⟨9897059989180, 9897065440365⟩],
  [⟨88568120304937003, 88568120310203643⟩, ⟨23270484802019242, 23270484804918768⟩, ⟨9409140852101166, 9409140854156911⟩, ⟨4368444349186792, 4368444351030210⟩, ⟨2177974019550942, 2177974021360572⟩, ⟨1134992316061419, 1134992318090075⟩, ⟨609703174237270, 609703176541664⟩, ⟨334880284674674, 334880287421211⟩, ⟨187085278124643, 187085281318137⟩, ⟨105931371559402, 105931375338332⟩, ⟨60637720452260, 60637724818348⟩, ⟨35025098414856, 35025103496789⟩, ⟨20385120701288, 20385126492057⟩],
  [⟨91803130951536630, 91803130957837484⟩, ⟨25381177853256109, 25381177856875534⟩, ⟨10786642318107679, 10786642320669028⟩, ⟨5267686464853159, 5267686467066256⟩, ⟨2765164093619118, 2765164095709951⟩, ⟨1518521265275034, 1518521267547976⟩, ⟨860276487770675, 860276490287070⟩, ⟨498632998734201, 498633001693766⟩, ⟨294128455120229, 294128458534774⟩, ⟨175922983731971, 175922987753577⟩, ⟨106414920030853, 106414924666523⟩, ⟨64973132608106, 64973137994620⟩, ⟨39982721944506, 39982728081857⟩],
  [⟨94795633354828374, 94795633362093422⟩, ⟨27444970794212553, 27444970798540271⟩, ⟨12210291597131392, 12210291600214187⟩, ⟨6249988729838648, 6249988732448697⟩, ⟨3443105966567259, 3443105968978210⟩, ⟨1986520194797793, 1986520197339375⟩, ⟨1183425047445388, 1183425050207872⟩, ⟨721817688845315, 721817692042246⟩, ⟨448309577177623, 448309580835465⟩, ⟨282460463161643, 282460467445497⟩, ⟨180048820149428, 180048825073465⟩, ⟨115877739675441, 115877745375303⟩, ⟨75182503893444, 75182510384375⟩],
  [⟨97560490931967638, 97560490940136214⟩, ⟨29454620303937963, 29454620308967016⟩, ⟨13671333432699499, 13671333436321845⟩, ⟨7312417279018375, 7312417282061351⟩, ⟨4215842624596433, 4215842627363137⟩, ⟨2548677589426225, 2548677592274694⟩, ⟨1592477378791236, 1592477381834530⟩, ⟨1019528240009024, 1019528243467968⟩, ⟨665031998935316, 665032002855253⟩, ⟨440260665820201, 440260670383251⟩, ⟨294971347141426, 294971352366097⟩, ⟨199591424351033, 199591430377063⟩, ⟨136175671390939, 136175678245076⟩],
  [⟨100110862490751671, 100110862499779459⟩, ⟨31403240132603303, 31403240138330006⟩, ⟨15160476921064946, 15160476925249140⟩, ⟨8450651733716012, 8450651737229780⟩, ⟨5086029689351336, 5086029692512948⟩, ⟨3214072042609266, 3214072045808853⟩, ⟨2101376040879544, 2101376044238067⟩, ⟨1408814364613744, 1408814368381525⟩, ⟨962878089762674, 962878093983545⟩, ⟨668189942298015, 668189947168818⟩, ⟨469430351503283, 469430357054476⟩, ⟨333149932986070, 333149939359117⟩, ⟨238442415563408, 238442422799124⟩],
  [⟨102458478453209902, 102458478463057153⟩, ⟨33284268621571721, 33284268627998026⟩, ⟨16667922631194759, 16667922635969365⟩, ⟨9658927216617543, 9658927220639852⟩, ⟨6054682614101563, 6054682617715314⟩, ⟨3990763140497362, 3990763144099826⟩, ⟨2724258787702317, 2724258791429838⟩, ⟨1908436921765357, 1908436925885010⟩, ⟨1363703680467431, 1363703685032661⟩, ⟨989812425169687, 989812430391785⟩, ⟨727546268742706, 727546274657482⟩, ⟨540335957523548, 540335964280353⟩, ⟨404777265568632, 404777273220313⟩],
  [⟨104613860832346094, 104613860842978749⟩, ⟨35091440481289237, 35091440488411746⟩, ⟨18183387251367481, 18183387256756445⟩, ⟨10929979338228228, 10929979342802402⟩, ⟨7120915584818628, 7120915588935647⟩, ⟨4885328363046276, 4885328367115204⟩, ⟨3474918343912729, 3474918348081766⟩, ⟨2538443474432727, 2538443478972376⟩, ⟨1892536110132087, 1892536115100189⟩, ⟨1433790951977168, 1433790957609932⟩, ⟨1100346884022669, 1100346890356511⟩, ⟨853420715511416, 853420722705096⟩, ⟨667754254438937, 667754262549692⟩],
  [⟨106586500496393764, 106586500507778911⟩, ⟨36818762112398712, 36818762120226877⟩, ⟨19696126087463207, 19696126093492642⟩, ⟨12254991887356777, 12254991892527078⟩, ⟨8281672555189221, 8281672559868275⟩, ⟨5902344526194658, 5902344530798107⟩, ⟨4366127451849940, 4366127456529876⟩, ⟨3319525299491558, 3319525304532142⟩, ⟨2577201761374575, 2577201766838202⟩, ⟨2034031826091830, 2034031832224645⟩, ⟨1626651916306948, 1626651923145438⟩, ⟨1314965994249305, 1314966001953957⟩, ⟨1072568537831562, 1072568546471838⟩],
  [⟨108385001547884046, 108385001559998115⟩, ⟨38460489899690120, 38460489908220207⟩, ⟨21194953683376924, 21194953690083109⟩, ⟨13623546992776166, 13623546998595267⟩, ⟨9531450806774276, 9531450812078342⟩, ⟨7043812366249079, 7043812371465844⟩, ⟨5408815532834778, 5408815538124040⟩, ⟨4272113304140926, 4272113309783170⟩, ⟨3447595436490659, 3447595442549732⟩, ⟨2829432953171621, 2829432959906490⟩, ⟨2353621874259714, 2353621881716506⟩, ⟨1979483508014404, 1979483516354984⟩, ⟨1680082151078022, 1680082160367031⟩],
  [⟨110017200065153838, 110017200077968017⟩, ⟨40011111018862122, 40011111028100356⟩, ⟨22668262790418852, 22668262797821629⟩, ⟨15023577552379025, 15023577558898570⟩, ⟨10862017392379335, 10862017398377424⟩, ⟨8308522938088106, 8308522944008796⟩, ⟨6611083008449393, 6611083014443138⟩, ⟨5415166462923204, 5415166469285739⟩, ⟨4534489197559669, 4534489204352463⟩, ⟨3863058063302865, 3863058070795367⟩, ⟨3336714040593846, 3336714048823103⟩, ⟨2914632008035178, 2914632017177314⟩, ⟨2569737950531057, 2569737960640378⟩],
  [⟨111490262627407265, 111490262640900809⟩, ⟨41465326382016545, 41465326391962856⟩, ⟨24104041877290366, 24104041885422748⟩, ⟨16441321750404588, 16441321757679150⟩, ⟨12262118791705475, 12262118798483502⟩, ⟨9691364563483570, 9691364570204221⟩, ⟨7977039045185750, 7977039052016569⟩, ⟨6764602476844592, 6764602484077757⟩, ⟨5867762349424187, 5867762357121820⟩, ⟨5180517317593332, 5180517326034285⟩, ⟨4638700368949732, 4638700378164766⟩, ⟨4201478587391703, 4201478597569319⟩, ⟨3841770356195248, 3841770367383014⟩],
  [⟨111862346131433636, 111862346145108130⟩, ⟨41841556251959402, 41841556262097155⟩, ⟨24484467460619855, 24484467468949308⟩, ⟨16825993014614806, 16825993022094978⟩, ⟨12651086332450302, 12651086339440511⟩, ⟨10084679612814609, 10084679619758650⟩, ⟨8374753479911298, 8374753486974246⟩, ⟨7166768826987961, 7166768834463842⟩, ⟨6274433806808924, 6274433814762003⟩, ⟨5591747744540886, 5591747753249756⟩, ⟨5054544307091029, 5054544316587863⟩, ⟨4621991266607121, 4621991277081547⟩, ⟨4267007703667877, 4267007715165499⟩]
]

private lemma margPref49152_chunk_0 : checkMargTailRange 49152 margPref49152Blocks margPref49152Ends 0 4 = true := by decide +kernel
private lemma margPref49152_chunk_1 : checkMargTailRange 49152 margPref49152Blocks margPref49152Ends 4 8 = true := by decide +kernel
private lemma margPref49152_chunk_2 : checkMargTailRange 49152 margPref49152Blocks margPref49152Ends 8 12 = true := by decide +kernel
private lemma margPref49152_chunk_3 : checkMargTailRange 49152 margPref49152Blocks margPref49152Ends 12 15 = true := by decide +kernel

private lemma margPref49152_chain :
    (margPref49152Blocks.getD 0 (0, 0, 0, 0)).1 = 46580 ∧
    (margPref49152Blocks.getD 14 (0, 0, 0, 0)).2.1 = 95599 ∧
    (List.range 14).all (fun i =>
      (margPref49152Blocks.getD i (0, 0, 0, 0)).2.1 ==
      (margPref49152Blocks.getD (i + 1) (0, 0, 0, 0)).1) = true ∧
    (List.range 13).all (fun q =>
      (margPref49152Ends.getD 0 []).getD q (IBox.ofInt 0) ==
      (margPrefCommonEnds.getD 44 []).getD q (IBox.ofInt 0)) = true := by
  decide

private lemma checkMarg49152Step_all (i : ℕ) (hi : i < 15) :
    checkMargTailStep 49152 margPref49152Blocks margPref49152Ends i = true := by
  by_cases h0 : i < 4
  · have := List.all_eq_true.mp margPref49152_chunk_0 i (List.mem_range.mpr (by omega)); simpa using this
  by_cases h1 : i < 8
  · have := List.all_eq_true.mp margPref49152_chunk_1 (i - 4) (List.mem_range.mpr (by omega)); simpa [Nat.add_sub_of_le (by omega : 4 ≤ i)] using this
  by_cases h2 : i < 12
  · have := List.all_eq_true.mp margPref49152_chunk_2 (i - 8) (List.mem_range.mpr (by omega)); simpa [Nat.add_sub_of_le (by omega : 8 ≤ i)] using this
  · have := List.all_eq_true.mp margPref49152_chunk_3 (i - 12) (List.mem_range.mpr (by omega)); simpa [Nat.add_sub_of_le (by omega : 12 ≤ i)] using this

theorem mem_margPref49152Ends (k : ℕ) (hk : k ≤ 15) (q : ℕ) (hq : q < 13) :
    ((margPref49152Ends.getD k []).getD q (IBox.ofInt 0)).mem
      (margPref 49152 q (if k = 0 then 46580 else (margPref49152Blocks.getD (k - 1) (0, 0, 0, 0)).2.1)) :=
  mem_margPrefTailEnds (C_sh := 49152) (by omega) margPref49152Blocks margPref49152Ends 15
    margPref49152_chain.1 margPref49152_chain.2.2.1 margPref49152_chain.2.2.2
    checkMarg49152Step_all k hk q hq

/-- Certified tail blocks for `margPref 46580` covering `[46580, 93160]`. -/
def margPref46580Blocks : List (ℕ × ℕ × ℤ × ℤ) := [
  (46580, 50080, 10734163033106, 10734163135506),
  (50080, 53580, 72460446311341552, 72460446311392752),
  (53580, 57080, 140013931456939728, 140013931456990928),
  (57080, 60580, 203291287749648864, 203291287749700064),
  (60580, 64080, 262801794657836480, 262801794657887680),
  (64080, 67580, 318968841020008704, 318968841020059904),
  (67580, 71080, 372148215441204096, 372148215441255296),
  (71080, 74580, 422641773133007552, 422641773133058752),
  (74580, 78080, 470707814482225152, 470707814482276352),
  (78080, 81580, 516569081316637504, 516569081316688704),
  (81580, 85080, 560418998367584704, 560418998367635904),
  (85080, 88580, 602426602680362240, 602426602680413440),
  (88580, 92080, 642740478637938048, 642740478637989248),
  (92080, 93160, 681491930003480576, 681491930003531776)
]

/-- Certified endpoint `IBox`es for `margPref 46580` (`k = 0..14`, `q = 0..12`). -/
def margPref46580Ends : List (List IBox) := [
  [⟨74107205883414842, 74107205885003059⟩, ⟨15148949835130152, 15148949835737786⟩, ⟨4824894649879048, 4824894650480042⟩, ⟨1767884738765560, 1767884739601785⟩, ⟨695442672404707, 695442673465833⟩, ⟨285740190276867, 285740191651119⟩, ⟨120924697319060, 120924698999357⟩, ⟨52282984854403, 52282986927240⟩, ⟨22975442525119, 22975444984785⟩, ⟨10226080454949, 10226083389380⟩, ⟨4598567583693, 4598570988189⟩, ⟨2085524816985, 2085528780464⟩, ⟨952557108675, 952561631125⟩],
  [⟨78192072626429690, 78192072629459737⟩, ⟨17246477290016903, 17246477291415476⟩, ⟨5902419525090693, 5902419526143233⟩, ⟨2321664027170030, 2321664028283702⟩, ⟨980174247216146, 980174248463806⟩, ⟨432201776664674, 432201778198824⟩, ⟨196295056952936, 196295058787276⟩, ⟨91086016851172, 91086019093547⟩, ⟨42961095033469, 42961097684730⟩, ⟨20524198805631, 20524201960324⟩, ⟨9907210203634, 9907213863712⟩, ⟨4823277790748, 4823282051810⟩, ⟨2365059504375, 2365064366414⟩],
  [⟨81957905339003292, 81957905343326419⟩, ⟨19320294345143877, 19320294347311661⟩, ⟨7044889934863751, 7044889936374295⟩, ⟨2951292678245193, 2951292679653300⟩, ⟨1327301598181226, 1327301599636964⟩, ⟨623652833746046, 623652835456173⟩, ⟨301925953095362, 301925955098181⟩, ⟨149388630722642, 149388633142255⟩, ⟨75153134077577, 75153136920432⟩, ⟨38305838422270, 38305841804227⟩, ⟨19732771536304, 19732775451964⟩, ⟨10254586708575, 10254591267221⟩, ⟨5368454531508, 5368459733131⟩],
  [⟨85429854049321394, 85429854054827350⟩, ⟨21361441364068207, 21361441366982276⟩, ⟨8245273773248350, 8245273775236747⟩, ⟨3657465157195222, 3657465158926148⟩, ⟨1742873431910910, 1742873433599253⟩, ⟨868291952271673, 868291954180176⟩, ⟨445988119353767, 445988121541592⟩, ⟨234251540366479, 234251542970799⟩, ⟨125159981772689, 125159984815599⟩, ⟨67782901500428, 67782905111400⟩, ⟨37114047232115, 37114051410358⟩, ⟨20506885860519, 20506890716748⟩, ⟨11417718023914, 11417723565118⟩],
  [⟨88629430524475986, 88629430531072839⟩, ⟨23361493199842249, 23361493203481031⟩, ⟨9495872965909435, 9495872968388720⟩, ⟨4439674720884338, 4439674722961778⟩, ⟨2232264555662846, 2232264557611953⟩, ⟨1174570728094931, 1174570730221658⟩, ⟨637724876913300, 637724879301672⟩, ⟨354317884239517, 354317887041815⟩, ⟨200368035506905, 200368038763112⟩, ⟨114906044769867, 114906048616429⟩, ⟨66648615673529, 66648620114358⟩, ⟨39023137679074, 39023142839887⟩, ⟨23029560956553, 23029566837340⟩],
  [⟨91575237808155794, 91575237815765019⟩, ⟨25312500452573977, 25312500456934582⟩, ⟨10788364123327040, 10788364126320470⟩, ⟨5296141229866589, 5296141232321066⟩, ⟨2799949302093756, 2799949304336626⟩, ⟨1550943321691553, 1550943324064087⟩, ⟨887323704760816, 887323707368256⟩, ⟨519887520484011, 519887523506981⟩, ⟨310226174189043, 310226177676658⟩, ⟨187817693277562, 187817697373168⟩, ⟨115051857967502, 115051862678935⟩, ⟨71164518237938, 71164523711036⟩, ⟨44378032413512, 44378038641318⟩],
  [⟨94283518716547832, 94283518725108824⟩, ⟨27206939948525402, 27206939953594852⟩, ⟨12113834713021780, 12113834716545797⟩, ⟨6223743389639438, 6223743392501778⟩, ⟨3449264623230173, 3449264625804510⟩, ⟨2005566642690472, 2005566645342790⟩, ⟨1205706665805698, 1205706668669175⟩, ⟨742910611914588, 742910615183827⟩, ⟨466487528047033, 466487531785432⟩, ⟨297327969325698, 297327973684847⟩, ⟨191816190652056, 191816195650569⟩, ⟨124987176739961, 124987182531641⟩, ⟨82124089528906, 82124096111866⟩],
  [⟨96768575723429956, 96768575732884175⟩, ⟨29037672601353175, 29037672607125672⟩, ⟨13462815455176846, 13462815459251500⟩, ⟨7217954939470096, 7217954942780773⟩, ⟨4182163487680019, 4182163490621305⟩, ⟨2545949320260178, 2545949323228995⟩, ⟨1604227312029457, 1604227315181023⟩, ⟨1036873264805837, 1036873268352987⟩, ⟨683370412518011, 683370416530615⟩, ⟨457375889814367, 457375894458628⟩, ⟨309947833267499, 309947838571034⟩, ⟨212198665232030, 212198671361226⟩, ⟨146522059689059, 146522066640767⟩],
  [⟨99043097562192853, 99043097572497713⟩, ⟨30797907254126338, 30797907260602440⟩, ⟨14825309505915812, 14825309510563800⟩, ⟨8272784382160102, 8272784385953198⟩, ⟨4998959147661172, 4998959151011445⟩, ⟨3178547733262775, 3178547736601868⟩, ⟨2094261300365603, 2094261303850284⟩, ⟨1416544459068132, 1416544462930352⟩, ⟨977590503251959, 977590507572071⟩, ⟨685420654567089, 685420659532810⟩, ⟨486735045363167, 486735051000373⟩, ⟨349275599380307, 349275605869389⟩, ⟨252828733495698, 252828740836922⟩],
  [⟨101118416907508110, 101118416918617381⟩, ⟨32481169418954119, 32481169426121724⟩, ⟨16190818885214757, 16190818890461380⟩, ⟨9380717908186970, 9380717912499890⟩, ⟨5898060785305686, 5898060789111889⟩, ⟨3908307475284490, 3908307479031618⟩, ⟨2686677583516044, 2686677587381152⟩, ⟨1897549884021991, 1897549888256660⟩, ⟨1368205377634529, 1368205382313741⟩, ⟨1002686478087301, 1002686483418820⟩, ⟨744470046051854, 744470052058988⟩, ⟨558686347839278, 558686354728768⟩, ⟨423005335991018, 423005343753799⟩],
  [⟨103004716288650858, 103004716300542280⟩, ⟨34081274066125580, 34081274074001400⟩, ⟨17548368523726591, 17548368529597410⟩, ⟨10532665216558016, 10532665221436265⟩, ⟨6875700998793518, 6875701003117268⟩, ⟨4738148720746209, 4738148724977490⟩, ⟨3391176694095823, 3391176698410313⟩, ⟨2495734579743052, 2495734584414999⟩, ⟨1876200441006587, 1876200446110355⟩, ⟨1434158806761844, 1434158812530892⟩, ⟨1111005147471668, 1111005153918226⟩, ⟨870106885926195, 870106893270272⟩, ⟨687640690603635, 687640698839406⟩],
  [⟨104711194536065519, 104711194548701030⟩, ⟨35592301790983944, 35592301799559153⟩, ⟨18886528237817392, 18886528244332508⟩, ⟨11717907974602019, 11717907980082197⟩, ⟨7925655546779082, 7925655551677371⟩, ⟨5668394041249765, 5668394046037906⟩, ⟨4215482314344479, 4215482319194811⟩, ⟨3226272483854682, 3226272489051094⟩, ⟨2523731966940894, 2523731972564412⟩, ⟨2008199503169523, 2008199509461081⟩, ⟨1619970209282125, 1619970216256586⟩, ⟨1321439474139822, 1321439482031658⟩, ⟨1087925166108451, 1087925174906072⟩],
  [⟨106246202732758227, 106246202746114646⟩, ⟨37008577820549354, 37008577829829592⟩, ⟨20193432890740712, 20193432897938352⟩, ⟨12924050692150532, 12924050698293379⟩, ⟨9038955732984031, 9038955738531633⟩, ⟨6696137296190806, 6696137301611972⟩, ⟨5164372015095196, 5164372020574640⟩, ⟨4102477103218705, 4102477109045832⟩, ⟨3332928487070530, 3332928493324148⟩, ⟨2755613250710656, 2755613257644800⟩, ⟨2310411411235573, 2310411418862794⟩, ⟨1959336808143605, 1959336816708338⟩, ⟨1677356555816868, 1677356565306969⟩],
  [⟨107617356313659931, 107617356327718873⟩, ⟨38324653425295316, 38324653435294068⟩, ⟨21456800956744197, 21456800964655109⟩, ⟨14136973813299193, 14136973820169171⟩, ⟨10203593781030703, 10203593787303552⟩, ⟨7814552290855403, 7814552297011086⟩, ⟨6238532755562262, 6238532761784820⟩, ⟨5134263572977664, 5134263579561205⟩, ⟨4324136043523772, 4324136050563559⟩, ⟨3707956610301431, 3707956618040379⟩, ⟨3225528440323233, 3225528448775771⟩, ⟨2838792129392330, 2838792138817153⟩, ⟨2522644979308333, 2522644989682397⟩],
  [⟨108008473030299060, 108008473044567812⟩, ⟨38709707569694648, 38709707579910372⟩, ⟨21835890798028693, 21835890806157267⟩, ⟨14510195964382159, 14510195971473602⟩, ⟨10571043227463975, 10571043233961735⟩, ⟨8176322419158584, 8176322425543516⟩, ⟨6594715381040933, 6594715387498738⟩, ⟨5484948967053843, 5484948973877980⟩, ⟨4669412960563596, 4669412967852972⟩, ⟨4047912313979978, 4047912321976115⟩, ⟨3560248729504752, 3560248738226293⟩, ⟨3168361363559445, 3168361373264175⟩, ⟨2847146103529087, 2847146114194972⟩]
]

private lemma margPref46580_chunk_0 : checkMargTailRange 46580 margPref46580Blocks margPref46580Ends 0 4 = true := by decide +kernel
private lemma margPref46580_chunk_1 : checkMargTailRange 46580 margPref46580Blocks margPref46580Ends 4 8 = true := by decide +kernel
private lemma margPref46580_chunk_2 : checkMargTailRange 46580 margPref46580Blocks margPref46580Ends 8 12 = true := by decide +kernel
private lemma margPref46580_chunk_3 : checkMargTailRange 46580 margPref46580Blocks margPref46580Ends 12 14 = true := by decide +kernel

private lemma margPref46580_chain :
    (margPref46580Blocks.getD 0 (0, 0, 0, 0)).1 = 46580 ∧
    (margPref46580Blocks.getD 13 (0, 0, 0, 0)).2.1 = 93160 ∧
    (List.range 13).all (fun i =>
      (margPref46580Blocks.getD i (0, 0, 0, 0)).2.1 ==
      (margPref46580Blocks.getD (i + 1) (0, 0, 0, 0)).1) = true ∧
    (List.range 13).all (fun q =>
      (margPref46580Ends.getD 0 []).getD q (IBox.ofInt 0) ==
      (margPrefCommonEnds.getD 44 []).getD q (IBox.ofInt 0)) = true := by
  decide

private lemma checkMarg46580Step_all (i : ℕ) (hi : i < 14) :
    checkMargTailStep 46580 margPref46580Blocks margPref46580Ends i = true := by
  by_cases h0 : i < 4
  · have := List.all_eq_true.mp margPref46580_chunk_0 i (List.mem_range.mpr (by omega)); simpa using this
  by_cases h1 : i < 8
  · have := List.all_eq_true.mp margPref46580_chunk_1 (i - 4) (List.mem_range.mpr (by omega)); simpa [Nat.add_sub_of_le (by omega : 4 ≤ i)] using this
  by_cases h2 : i < 12
  · have := List.all_eq_true.mp margPref46580_chunk_2 (i - 8) (List.mem_range.mpr (by omega)); simpa [Nat.add_sub_of_le (by omega : 8 ≤ i)] using this
  · have := List.all_eq_true.mp margPref46580_chunk_3 (i - 12) (List.mem_range.mpr (by omega)); simpa [Nat.add_sub_of_le (by omega : 12 ≤ i)] using this

theorem mem_margPref46580Ends (k : ℕ) (hk : k ≤ 14) (q : ℕ) (hq : q < 13) :
    ((margPref46580Ends.getD k []).getD q (IBox.ofInt 0)).mem
      (margPref 46580 q (if k = 0 then 46580 else (margPref46580Blocks.getD (k - 1) (0, 0, 0, 0)).2.1)) :=
  mem_margPrefTailEnds (C_sh := 46580) (by omega) margPref46580Blocks margPref46580Ends 14
    margPref46580_chain.1 margPref46580_chain.2.2.1 margPref46580_chain.2.2.2
    checkMarg46580Step_all k hk q hq

end TrialJCertMargPref

end PrimeGap186
