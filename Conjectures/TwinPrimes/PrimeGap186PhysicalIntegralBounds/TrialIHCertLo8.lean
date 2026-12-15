import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLoFast

set_option Elab.async false

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertLo8

private lemma checkFreqBatch_append {a b : List (ℕ × IBox2)}
    (ha : checkFreqBatch a = true) (hb : checkFreqBatch b = true) :
    checkFreqBatch (a ++ b) = true := by
  unfold checkFreqBatch at ha hb ⊢
  rw [List.all_append, ha, hb]
  rfl

private def loBatch_8_c0 : List (ℕ × IBox2) := [(140, ⟨-6, 0⟩), (141, ⟨-6, 0⟩)]
private lemma loBatch_8_chk_0 : checkFreqBatch loBatch_8_c0 = true := by decide +kernel

private def loBatch_8_c1 : List (ℕ × IBox2) := [(142, ⟨-4, 2⟩), (143, ⟨0, 6⟩)]
private lemma loBatch_8_chk_1 : checkFreqBatch loBatch_8_c1 = true := by decide +kernel

private def loBatch_8_c2 : List (ℕ × IBox2) := [(144, ⟨-2, 4⟩), (145, ⟨-2, 4⟩)]
private lemma loBatch_8_chk_2 : checkFreqBatch loBatch_8_c2 = true := by decide +kernel

private def loBatch_8_c3 : List (ℕ × IBox2) := [(146, ⟨-6, 0⟩), (147, ⟨-4, 2⟩)]
private lemma loBatch_8_chk_3 : checkFreqBatch loBatch_8_c3 = true := by decide +kernel

private def loBatch_8_c4 : List (ℕ × IBox2) := [(148, ⟨-4, 2⟩), (149, ⟨-2, 4⟩)]
private lemma loBatch_8_chk_4 : checkFreqBatch loBatch_8_c4 = true := by decide +kernel

private def loBatch_8_c5 : List (ℕ × IBox2) := [(150, ⟨-2, 4⟩), (151, ⟨-2, 4⟩)]
private lemma loBatch_8_chk_5 : checkFreqBatch loBatch_8_c5 = true := by decide +kernel

private def loBatch_8_c6 : List (ℕ × IBox2) := [(152, ⟨-4, 2⟩), (153, ⟨-4, 2⟩)]
private lemma loBatch_8_chk_6 : checkFreqBatch loBatch_8_c6 = true := by decide +kernel

private def loBatch_8_c7 : List (ℕ × IBox2) := [(154, ⟨-4, 2⟩), (155, ⟨-2, 4⟩)]
private lemma loBatch_8_chk_7 : checkFreqBatch loBatch_8_c7 = true := by decide +kernel

private def loBatch_8_c8 : List (ℕ × IBox2) := [(156, ⟨-2, 4⟩), (157, ⟨-4, 2⟩)]
private lemma loBatch_8_chk_8 : checkFreqBatch loBatch_8_c8 = true := by decide +kernel

private def loBatch_8_c9 : List (ℕ × IBox2) := [(158, ⟨-2, 4⟩), (159, ⟨-4, 2⟩)]
private lemma loBatch_8_chk_9 : checkFreqBatch loBatch_8_c9 = true := by decide +kernel

private def loBatch_8 : List (ℕ × IBox2) := loBatch_8_c0 ++ loBatch_8_c1 ++ loBatch_8_c2 ++ loBatch_8_c3 ++ loBatch_8_c4 ++ loBatch_8_c5 ++ loBatch_8_c6 ++ loBatch_8_c7 ++ loBatch_8_c8 ++ loBatch_8_c9

private lemma loBatch_8_chk : checkFreqBatch loBatch_8 = true :=
  checkFreqBatch_append loBatch_8_chk_0 (checkFreqBatch_append loBatch_8_chk_1 (checkFreqBatch_append loBatch_8_chk_2 (checkFreqBatch_append loBatch_8_chk_3 (checkFreqBatch_append loBatch_8_chk_4 (checkFreqBatch_append loBatch_8_chk_5 (checkFreqBatch_append loBatch_8_chk_6 (checkFreqBatch_append loBatch_8_chk_7 (checkFreqBatch_append loBatch_8_chk_8 (loBatch_8_chk_9)))))))))

theorem loSum_8_bounds :
    (-66 : ℝ) / (iScale2 : ℝ) ≤ ∑ m ∈ Finset.Ico 140 160, threeShellFreqRe m ∧
    ∑ m ∈ Finset.Ico 140 160, threeShellFreqRe m ≤ (54 : ℝ) / (iScale2 : ℝ) :=
  sum_Ico_bounds_of_checkFreqBatch (start := 140) (len := 20) (entries := loBatch_8)
    loBatch_8_chk (by decide) (by decide) (by decide)

end TrialIHCertLo8

end PrimeGap186
