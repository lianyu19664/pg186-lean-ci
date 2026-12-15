import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLoFast

set_option Elab.async false

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertLo7

private lemma checkFreqBatch_append {a b : List (ℕ × IBox2)}
    (ha : checkFreqBatch a = true) (hb : checkFreqBatch b = true) :
    checkFreqBatch (a ++ b) = true := by
  unfold checkFreqBatch at ha hb ⊢
  rw [List.all_append, ha, hb]
  rfl

private def loBatch_7_c0 : List (ℕ × IBox2) := [(120, ⟨34, 40⟩), (121, ⟨22, 28⟩)]
private lemma loBatch_7_chk_0 : checkFreqBatch loBatch_7_c0 = true := by decide +kernel

private def loBatch_7_c1 : List (ℕ × IBox2) := [(122, ⟨-8, -2⟩), (123, ⟨-26, -20⟩)]
private lemma loBatch_7_chk_1 : checkFreqBatch loBatch_7_c1 = true := by decide +kernel

private def loBatch_7_c2 : List (ℕ × IBox2) := [(124, ⟨-18, -12⟩), (125, ⟨2, 8⟩)]
private lemma loBatch_7_chk_2 : checkFreqBatch loBatch_7_c2 = true := by decide +kernel

private def loBatch_7_c3 : List (ℕ × IBox2) := [(126, ⟨14, 20⟩), (127, ⟨6, 12⟩)]
private lemma loBatch_7_chk_3 : checkFreqBatch loBatch_7_c3 = true := by decide +kernel

private def loBatch_7_c4 : List (ℕ × IBox2) := [(128, ⟨-10, -4⟩), (129, ⟨-16, -10⟩)]
private lemma loBatch_7_chk_4 : checkFreqBatch loBatch_7_c4 = true := by decide +kernel

private def loBatch_7_c5 : List (ℕ × IBox2) := [(130, ⟨-6, 0⟩), (131, ⟨2, 8⟩)]
private lemma loBatch_7_chk_5 : checkFreqBatch loBatch_7_c5 = true := by decide +kernel

private def loBatch_7_c6 : List (ℕ × IBox2) := [(132, ⟨4, 10⟩), (133, ⟨0, 6⟩)]
private lemma loBatch_7_chk_6 : checkFreqBatch loBatch_7_c6 = true := by decide +kernel

private def loBatch_7_c7 : List (ℕ × IBox2) := [(134, ⟨-8, -2⟩), (135, ⟨-10, -4⟩)]
private lemma loBatch_7_chk_7 : checkFreqBatch loBatch_7_c7 = true := by decide +kernel

private def loBatch_7_c8 : List (ℕ × IBox2) := [(136, ⟨-4, 2⟩), (137, ⟨0, 6⟩)]
private lemma loBatch_7_chk_8 : checkFreqBatch loBatch_7_c8 = true := by decide +kernel

private def loBatch_7_c9 : List (ℕ × IBox2) := [(138, ⟨2, 8⟩), (139, ⟨-2, 4⟩)]
private lemma loBatch_7_chk_9 : checkFreqBatch loBatch_7_c9 = true := by decide +kernel

private def loBatch_7 : List (ℕ × IBox2) := loBatch_7_c0 ++ loBatch_7_c1 ++ loBatch_7_c2 ++ loBatch_7_c3 ++ loBatch_7_c4 ++ loBatch_7_c5 ++ loBatch_7_c6 ++ loBatch_7_c7 ++ loBatch_7_c8 ++ loBatch_7_c9

private lemma loBatch_7_chk : checkFreqBatch loBatch_7 = true :=
  checkFreqBatch_append loBatch_7_chk_0 (checkFreqBatch_append loBatch_7_chk_1 (checkFreqBatch_append loBatch_7_chk_2 (checkFreqBatch_append loBatch_7_chk_3 (checkFreqBatch_append loBatch_7_chk_4 (checkFreqBatch_append loBatch_7_chk_5 (checkFreqBatch_append loBatch_7_chk_6 (checkFreqBatch_append loBatch_7_chk_7 (checkFreqBatch_append loBatch_7_chk_8 (loBatch_7_chk_9)))))))))

theorem loSum_7_bounds :
    (-22 : ℝ) / (iScale2 : ℝ) ≤ ∑ m ∈ Finset.Ico 120 140, threeShellFreqRe m ∧
    ∑ m ∈ Finset.Ico 120 140, threeShellFreqRe m ≤ (98 : ℝ) / (iScale2 : ℝ) :=
  sum_Ico_bounds_of_checkFreqBatch (start := 120) (len := 20) (entries := loBatch_7)
    loBatch_7_chk (by decide) (by decide) (by decide)

end TrialIHCertLo7

end PrimeGap186
