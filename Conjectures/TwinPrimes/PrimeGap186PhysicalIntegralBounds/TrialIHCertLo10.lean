import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLoFast

set_option Elab.async false

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertLo10

private lemma checkFreqBatch_append {a b : List (ℕ × IBox2)}
    (ha : checkFreqBatch a = true) (hb : checkFreqBatch b = true) :
    checkFreqBatch (a ++ b) = true := by
  unfold checkFreqBatch at ha hb ⊢
  rw [List.all_append, ha, hb]
  rfl

private def loBatch_10_c0 : List (ℕ × IBox2) := [(180, ⟨-6, 0⟩), (181, ⟨-6, 2⟩)]
private lemma loBatch_10_chk_0 : checkFreqBatch loBatch_10_c0 = true := by decide +kernel

private def loBatch_10_c1 : List (ℕ × IBox2) := [(182, ⟨-2, 4⟩), (183, ⟨0, 6⟩)]
private lemma loBatch_10_chk_1 : checkFreqBatch loBatch_10_c1 = true := by decide +kernel

private def loBatch_10_c2 : List (ℕ × IBox2) := [(184, ⟨0, 6⟩), (185, ⟨-4, 2⟩)]
private lemma loBatch_10_chk_2 : checkFreqBatch loBatch_10_c2 = true := by decide +kernel

private def loBatch_10_c3 : List (ℕ × IBox2) := [(186, ⟨-6, 0⟩), (187, ⟨-6, 0⟩)]
private lemma loBatch_10_chk_3 : checkFreqBatch loBatch_10_c3 = true := by decide +kernel

private def loBatch_10_c4 : List (ℕ × IBox2) := [(188, ⟨-2, 4⟩), (189, ⟨0, 6⟩)]
private lemma loBatch_10_chk_4 : checkFreqBatch loBatch_10_c4 = true := by decide +kernel

private def loBatch_10_c5 : List (ℕ × IBox2) := [(190, ⟨0, 6⟩), (191, ⟨-6, 0⟩)]
private lemma loBatch_10_chk_5 : checkFreqBatch loBatch_10_c5 = true := by decide +kernel

private def loBatch_10_c6 : List (ℕ × IBox2) := [(192, ⟨-6, 0⟩), (193, ⟨-6, 0⟩)]
private lemma loBatch_10_chk_6 : checkFreqBatch loBatch_10_c6 = true := by decide +kernel

private def loBatch_10_c7 : List (ℕ × IBox2) := [(194, ⟨0, 6⟩), (195, ⟨0, 6⟩)]
private lemma loBatch_10_chk_7 : checkFreqBatch loBatch_10_c7 = true := by decide +kernel

private def loBatch_10_c8 : List (ℕ × IBox2) := [(196, ⟨-2, 4⟩), (197, ⟨-6, 0⟩)]
private lemma loBatch_10_chk_8 : checkFreqBatch loBatch_10_c8 = true := by decide +kernel

private def loBatch_10_c9 : List (ℕ × IBox2) := [(198, ⟨-6, 0⟩), (199, ⟨-4, 2⟩)]
private lemma loBatch_10_chk_9 : checkFreqBatch loBatch_10_c9 = true := by decide +kernel

private def loBatch_10 : List (ℕ × IBox2) := loBatch_10_c0 ++ loBatch_10_c1 ++ loBatch_10_c2 ++ loBatch_10_c3 ++ loBatch_10_c4 ++ loBatch_10_c5 ++ loBatch_10_c6 ++ loBatch_10_c7 ++ loBatch_10_c8 ++ loBatch_10_c9

private lemma loBatch_10_chk : checkFreqBatch loBatch_10 = true :=
  checkFreqBatch_append loBatch_10_chk_0 (checkFreqBatch_append loBatch_10_chk_1 (checkFreqBatch_append loBatch_10_chk_2 (checkFreqBatch_append loBatch_10_chk_3 (checkFreqBatch_append loBatch_10_chk_4 (checkFreqBatch_append loBatch_10_chk_5 (checkFreqBatch_append loBatch_10_chk_6 (checkFreqBatch_append loBatch_10_chk_7 (checkFreqBatch_append loBatch_10_chk_8 (loBatch_10_chk_9)))))))))

theorem loSum_10_bounds :
    (-68 : ℝ) / (iScale2 : ℝ) ≤ ∑ m ∈ Finset.Ico 180 200, threeShellFreqRe m ∧
    ∑ m ∈ Finset.Ico 180 200, threeShellFreqRe m ≤ (54 : ℝ) / (iScale2 : ℝ) :=
  sum_Ico_bounds_of_checkFreqBatch (start := 180) (len := 20) (entries := loBatch_10)
    loBatch_10_chk (by decide) (by decide) (by decide)

end TrialIHCertLo10

end PrimeGap186
