import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLoFast

set_option Elab.async false

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertLo3

private lemma checkFreqBatch_append {a b : List (ℕ × IBox2)}
    (ha : checkFreqBatch a = true) (hb : checkFreqBatch b = true) :
    checkFreqBatch (a ++ b) = true := by
  unfold checkFreqBatch at ha hb ⊢
  rw [List.all_append, ha, hb]
  rfl

private def loBatch_3_c0 : List (ℕ × IBox2) := [(40, ⟨73433846, 73433852⟩), (41, ⟨88255934, 88255940⟩)]
private lemma loBatch_3_chk_0 : checkFreqBatch loBatch_3_c0 = true := by decide +kernel

private def loBatch_3_c1 : List (ℕ × IBox2) := [(42, ⟨38123228, 38123234⟩), (43, ⟨-18883714, -18883708⟩)]
private lemma loBatch_3_chk_1 : checkFreqBatch loBatch_3_c1 = true := by decide +kernel

private def loBatch_3_c2 : List (ℕ × IBox2) := [(44, ⟨-41426362, -41426356⟩), (45, ⟨-26797598, -26797592⟩)]
private lemma loBatch_3_chk_2 : checkFreqBatch loBatch_3_c2 = true := by decide +kernel

private def loBatch_3_c3 : List (ℕ × IBox2) := [(46, ⟨1134460, 1134466⟩), (47, ⟨17917760, 17917766⟩)]
private lemma loBatch_3_chk_3 : checkFreqBatch loBatch_3_c3 = true := by decide +kernel

private def loBatch_3_c4 : List (ℕ × IBox2) := [(48, ⟨15754206, 15754212⟩), (49, ⟨3061712, 3061718⟩)]
private lemma loBatch_3_chk_4 : checkFreqBatch loBatch_3_c4 = true := by decide +kernel

private def loBatch_3_c5 : List (ℕ × IBox2) := [(50, ⟨-7232420, -7232414⟩), (51, ⟨-8524940, -8524934⟩)]
private lemma loBatch_3_chk_5 : checkFreqBatch loBatch_3_c5 = true := by decide +kernel

private def loBatch_3_c6 : List (ℕ × IBox2) := [(52, ⟨-3081854, -3081848⟩), (53, ⟨2701444, 2701450⟩)]
private lemma loBatch_3_chk_6 : checkFreqBatch loBatch_3_c6 = true := by decide +kernel

private def loBatch_3_c7 : List (ℕ × IBox2) := [(54, ⟨4416668, 4416674⟩), (55, ⟨2208818, 2208824⟩)]
private lemma loBatch_3_chk_7 : checkFreqBatch loBatch_3_c7 = true := by decide +kernel

private def loBatch_3_c8 : List (ℕ × IBox2) := [(56, ⟨-895456, -895450⟩), (57, ⟨-2236776, -2236770⟩)]
private lemma loBatch_3_chk_8 : checkFreqBatch loBatch_3_c8 = true := by decide +kernel

private def loBatch_3_c9 : List (ℕ × IBox2) := [(58, ⟨-1400940, -1400934⟩), (59, ⟨226302, 226308⟩)]
private lemma loBatch_3_chk_9 : checkFreqBatch loBatch_3_c9 = true := by decide +kernel

private def loBatch_3 : List (ℕ × IBox2) := loBatch_3_c0 ++ loBatch_3_c1 ++ loBatch_3_c2 ++ loBatch_3_c3 ++ loBatch_3_c4 ++ loBatch_3_c5 ++ loBatch_3_c6 ++ loBatch_3_c7 ++ loBatch_3_c8 ++ loBatch_3_c9

private lemma loBatch_3_chk : checkFreqBatch loBatch_3 = true :=
  checkFreqBatch_append loBatch_3_chk_0 (checkFreqBatch_append loBatch_3_chk_1 (checkFreqBatch_append loBatch_3_chk_2 (checkFreqBatch_append loBatch_3_chk_3 (checkFreqBatch_append loBatch_3_chk_4 (checkFreqBatch_append loBatch_3_chk_5 (checkFreqBatch_append loBatch_3_chk_6 (checkFreqBatch_append loBatch_3_chk_7 (checkFreqBatch_append loBatch_3_chk_8 (loBatch_3_chk_9)))))))))

theorem loSum_3_bounds :
    (136754318 : ℝ) / (iScale2 : ℝ) ≤ ∑ m ∈ Finset.Ico 40 60, threeShellFreqRe m ∧
    ∑ m ∈ Finset.Ico 40 60, threeShellFreqRe m ≤ (136754438 : ℝ) / (iScale2 : ℝ) :=
  sum_Ico_bounds_of_checkFreqBatch (start := 40) (len := 20) (entries := loBatch_3)
    loBatch_3_chk (by decide) (by decide) (by decide)

end TrialIHCertLo3

end PrimeGap186
