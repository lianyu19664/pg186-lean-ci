import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap35265RChkB

set_option Elab.async false

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186 Complex

private lemma cap35265RBlk_chk_8_a : cap35265BlkCheck (cap35265RBlks.getD 16 cap35265RBlkDef) = true := by decide +kernel
private lemma cap35265RBlk_chk_8_b : cap35265BlkCheck (cap35265RBlks.getD 17 cap35265RBlkDef) = true := by decide +kernel
private lemma cap35265RBlk_chk_8 : (List.range 2).all (fun j => cap35265BlkCheck (cap35265RBlks.getD (16 + j) cap35265RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap35265RBlk_chk_8_a, cap35265RBlk_chk_8_b⟩
private lemma cap35265RBlk_chk_9_a : cap35265BlkCheck (cap35265RBlks.getD 18 cap35265RBlkDef) = true := by decide +kernel
private lemma cap35265RBlk_chk_9_b : cap35265BlkCheck (cap35265RBlks.getD 19 cap35265RBlkDef) = true := by decide +kernel
private lemma cap35265RBlk_chk_9 : (List.range 2).all (fun j => cap35265BlkCheck (cap35265RBlks.getD (18 + j) cap35265RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap35265RBlk_chk_9_a, cap35265RBlk_chk_9_b⟩
private lemma cap35265RBlk_chk_10_a : cap35265BlkCheck (cap35265RBlks.getD 20 cap35265RBlkDef) = true := by decide +kernel
private lemma cap35265RBlk_chk_10_b : cap35265BlkCheck (cap35265RBlks.getD 21 cap35265RBlkDef) = true := by decide +kernel
private lemma cap35265RBlk_chk_10 : (List.range 2).all (fun j => cap35265BlkCheck (cap35265RBlks.getD (20 + j) cap35265RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap35265RBlk_chk_10_a, cap35265RBlk_chk_10_b⟩

lemma cap35265RBlks_all_chk : ∀ blk ∈ cap35265RBlks, cap35265BlkCheck blk = true := by
  have hlen : cap35265RBlks.length = 22 := by decide
  intro blk hblk
  rcases List.mem_iff_getElem.mp hblk with ⟨k, hk, rfl⟩
  rw [← List.getD_eq_getElem cap35265RBlks cap35265RBlkDef hk]
  by_cases h_0_11 : k < 10
  · by_cases h_0_5 : k < 4
    · by_cases h_0_2 : k < 2
      · have h := List.all_eq_true.mp cap35265RBlk_chk_0 (k - 0) (List.mem_range.mpr (by omega))
        rwa [show 0 + (k - 0) = k by omega] at h
      · have h := List.all_eq_true.mp cap35265RBlk_chk_1 (k - 2) (List.mem_range.mpr (by omega))
        rwa [show 2 + (k - 2) = k by omega] at h
    · by_cases h_2_5 : k < 6
      · have h := List.all_eq_true.mp cap35265RBlk_chk_2 (k - 4) (List.mem_range.mpr (by omega))
        rwa [show 4 + (k - 4) = k by omega] at h
      · by_cases h_3_5 : k < 8
        · have h := List.all_eq_true.mp cap35265RBlk_chk_3 (k - 6) (List.mem_range.mpr (by omega))
          rwa [show 6 + (k - 6) = k by omega] at h
        · have h := List.all_eq_true.mp cap35265RBlk_chk_4 (k - 8) (List.mem_range.mpr (by omega))
          rwa [show 8 + (k - 8) = k by omega] at h
  · by_cases h_5_11 : k < 16
    · by_cases h_5_8 : k < 12
      · have h := List.all_eq_true.mp cap35265RBlk_chk_5 (k - 10) (List.mem_range.mpr (by omega))
        rwa [show 10 + (k - 10) = k by omega] at h
      · by_cases h_6_8 : k < 14
        · have h := List.all_eq_true.mp cap35265RBlk_chk_6 (k - 12) (List.mem_range.mpr (by omega))
          rwa [show 12 + (k - 12) = k by omega] at h
        · have h := List.all_eq_true.mp cap35265RBlk_chk_7 (k - 14) (List.mem_range.mpr (by omega))
          rwa [show 14 + (k - 14) = k by omega] at h
    · by_cases h_8_11 : k < 18
      · have h := List.all_eq_true.mp cap35265RBlk_chk_8 (k - 16) (List.mem_range.mpr (by omega))
        rwa [show 16 + (k - 16) = k by omega] at h
      · by_cases h_9_11 : k < 20
        · have h := List.all_eq_true.mp cap35265RBlk_chk_9 (k - 18) (List.mem_range.mpr (by omega))
          rwa [show 18 + (k - 18) = k by omega] at h
        · have h := List.all_eq_true.mp cap35265RBlk_chk_10 (k - 20) (List.mem_range.mpr (by omega))
          rwa [show 20 + (k - 20) = k by omega] at h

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
