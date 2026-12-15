import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLoFast

set_option Elab.async false

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertLo12

private lemma checkFreqBatch_append {a b : List (ℕ × IBox2)}
    (ha : checkFreqBatch a = true) (hb : checkFreqBatch b = true) :
    checkFreqBatch (a ++ b) = true := by
  unfold checkFreqBatch at ha hb ⊢
  rw [List.all_append, ha, hb]
  rfl

private def loBatch_12_c0 : List (ℕ × IBox2) := [(220, ⟨-6, 2⟩), (221, ⟨-6, 4⟩)]
private lemma loBatch_12_chk_0 : checkFreqBatch loBatch_12_c0 = true := by decide +kernel

private def loBatch_12_c1 : List (ℕ × IBox2) := [(222, ⟨-4, 6⟩), (223, ⟨-2, 6⟩)]
private lemma loBatch_12_chk_1 : checkFreqBatch loBatch_12_c1 = true := by decide +kernel

private def loBatch_12_c2 : List (ℕ × IBox2) := [(224, ⟨-4, 4⟩), (225, ⟨-6, 4⟩)]
private lemma loBatch_12_chk_2 : checkFreqBatch loBatch_12_c2 = true := by decide +kernel

private def loBatch_12_c3 : List (ℕ × IBox2) := [(226, ⟨-6, 2⟩), (227, ⟨-4, 4⟩)]
private lemma loBatch_12_chk_3 : checkFreqBatch loBatch_12_c3 = true := by decide +kernel

private def loBatch_12_c4 : List (ℕ × IBox2) := [(228, ⟨-4, 6⟩), (229, ⟨-4, 6⟩)]
private lemma loBatch_12_chk_4 : checkFreqBatch loBatch_12_c4 = true := by decide +kernel

private def loBatch_12_c5 : List (ℕ × IBox2) := [(230, ⟨-4, 4⟩), (231, ⟨-6, 4⟩)]
private lemma loBatch_12_chk_5 : checkFreqBatch loBatch_12_c5 = true := by decide +kernel

private def loBatch_12_c6 : List (ℕ × IBox2) := [(232, ⟨-6, 4⟩), (233, ⟨-4, 4⟩)]
private lemma loBatch_12_chk_6 : checkFreqBatch loBatch_12_c6 = true := by decide +kernel

private def loBatch_12_c7 : List (ℕ × IBox2) := [(234, ⟨-4, 6⟩), (235, ⟨-4, 6⟩)]
private lemma loBatch_12_chk_7 : checkFreqBatch loBatch_12_c7 = true := by decide +kernel

private def loBatch_12_c8 : List (ℕ × IBox2) := [(236, ⟨-6, 4⟩), (237, ⟨-6, 6⟩)]
private lemma loBatch_12_chk_8 : checkFreqBatch loBatch_12_c8 = true := by decide +kernel

private def loBatch_12_c9 : List (ℕ × IBox2) := [(238, ⟨-6, 4⟩), (239, ⟨-6, 6⟩)]
private lemma loBatch_12_chk_9 : checkFreqBatch loBatch_12_c9 = true := by decide +kernel

private def loBatch_12 : List (ℕ × IBox2) := loBatch_12_c0 ++ loBatch_12_c1 ++ loBatch_12_c2 ++ loBatch_12_c3 ++ loBatch_12_c4 ++ loBatch_12_c5 ++ loBatch_12_c6 ++ loBatch_12_c7 ++ loBatch_12_c8 ++ loBatch_12_c9

private lemma loBatch_12_chk : checkFreqBatch loBatch_12 = true :=
  checkFreqBatch_append loBatch_12_chk_0 (checkFreqBatch_append loBatch_12_chk_1 (checkFreqBatch_append loBatch_12_chk_2 (checkFreqBatch_append loBatch_12_chk_3 (checkFreqBatch_append loBatch_12_chk_4 (checkFreqBatch_append loBatch_12_chk_5 (checkFreqBatch_append loBatch_12_chk_6 (checkFreqBatch_append loBatch_12_chk_7 (checkFreqBatch_append loBatch_12_chk_8 (loBatch_12_chk_9)))))))))

theorem loSum_12_bounds :
    (-98 : ℝ) / (iScale2 : ℝ) ≤ ∑ m ∈ Finset.Ico 220 240, threeShellFreqRe m ∧
    ∑ m ∈ Finset.Ico 220 240, threeShellFreqRe m ≤ (92 : ℝ) / (iScale2 : ℝ) :=
  sum_Ico_bounds_of_checkFreqBatch (start := 220) (len := 20) (entries := loBatch_12)
    loBatch_12_chk (by decide) (by decide) (by decide)

end TrialIHCertLo12

end PrimeGap186
