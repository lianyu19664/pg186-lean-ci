import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLoFast

set_option Elab.async false

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertLo11

private lemma checkFreqBatch_append {a b : List (ℕ × IBox2)}
    (ha : checkFreqBatch a = true) (hb : checkFreqBatch b = true) :
    checkFreqBatch (a ++ b) = true := by
  unfold checkFreqBatch at ha hb ⊢
  rw [List.all_append, ha, hb]
  rfl

private def loBatch_11_c0 : List (ℕ × IBox2) := [(200, ⟨-2, 6⟩)]
private lemma loBatch_11_chk_0 : checkFreqBatch loBatch_11_c0 = true := by decide +kernel

private def loBatch_11_c1 : List (ℕ × IBox2) := [(201, ⟨0, 6⟩)]
private lemma loBatch_11_chk_1 : checkFreqBatch loBatch_11_c1 = true := by decide +kernel

private def loBatch_11_c2 : List (ℕ × IBox2) := [(202, ⟨-4, 2⟩)]
private lemma loBatch_11_chk_2 : checkFreqBatch loBatch_11_c2 = true := by decide +kernel

private def loBatch_11_c3 : List (ℕ × IBox2) := [(203, ⟨-6, 2⟩)]
private lemma loBatch_11_chk_3 : checkFreqBatch loBatch_11_c3 = true := by decide +kernel

private def loBatch_11_c4 : List (ℕ × IBox2) := [(204, ⟨-6, 0⟩)]
private lemma loBatch_11_chk_4 : checkFreqBatch loBatch_11_c4 = true := by decide +kernel

private def loBatch_11_c5 : List (ℕ × IBox2) := [(205, ⟨-2, 4⟩)]
private lemma loBatch_11_chk_5 : checkFreqBatch loBatch_11_c5 = true := by decide +kernel

private def loBatch_11_c6 : List (ℕ × IBox2) := [(206, ⟨-2, 6⟩)]
private lemma loBatch_11_chk_6 : checkFreqBatch loBatch_11_c6 = true := by decide +kernel

private def loBatch_11_c7 : List (ℕ × IBox2) := [(207, ⟨0, 6⟩)]
private lemma loBatch_11_chk_7 : checkFreqBatch loBatch_11_c7 = true := by decide +kernel

private def loBatch_11_c8 : List (ℕ × IBox2) := [(208, ⟨-4, 2⟩)]
private lemma loBatch_11_chk_8 : checkFreqBatch loBatch_11_c8 = true := by decide +kernel

private def loBatch_11_c9 : List (ℕ × IBox2) := [(209, ⟨-6, 2⟩)]
private lemma loBatch_11_chk_9 : checkFreqBatch loBatch_11_c9 = true := by decide +kernel

private def loBatch_11_c10 : List (ℕ × IBox2) := [(210, ⟨-4, 4⟩)]
private lemma loBatch_11_chk_10 : checkFreqBatch loBatch_11_c10 = true := by decide +kernel

private def loBatch_11_c11 : List (ℕ × IBox2) := [(211, ⟨-2, 6⟩)]
private lemma loBatch_11_chk_11 : checkFreqBatch loBatch_11_c11 = true := by decide +kernel

private def loBatch_11_c12 : List (ℕ × IBox2) := [(212, ⟨-2, 6⟩)]
private lemma loBatch_11_chk_12 : checkFreqBatch loBatch_11_c12 = true := by decide +kernel

private def loBatch_11_c13 : List (ℕ × IBox2) := [(213, ⟨-4, 4⟩)]
private lemma loBatch_11_chk_13 : checkFreqBatch loBatch_11_c13 = true := by decide +kernel

private def loBatch_11_c14 : List (ℕ × IBox2) := [(214, ⟨-6, 2⟩)]
private lemma loBatch_11_chk_14 : checkFreqBatch loBatch_11_c14 = true := by decide +kernel

private def loBatch_11_c15 : List (ℕ × IBox2) := [(215, ⟨-6, 2⟩)]
private lemma loBatch_11_chk_15 : checkFreqBatch loBatch_11_c15 = true := by decide +kernel

private def loBatch_11_c16 : List (ℕ × IBox2) := [(216, ⟨-4, 4⟩)]
private lemma loBatch_11_chk_16 : checkFreqBatch loBatch_11_c16 = true := by decide +kernel

private def loBatch_11_c17 : List (ℕ × IBox2) := [(217, ⟨-2, 6⟩)]
private lemma loBatch_11_chk_17 : checkFreqBatch loBatch_11_c17 = true := by decide +kernel

private def loBatch_11_c18 : List (ℕ × IBox2) := [(218, ⟨-2, 6⟩)]
private lemma loBatch_11_chk_18 : checkFreqBatch loBatch_11_c18 = true := by decide +kernel

private def loBatch_11_c19 : List (ℕ × IBox2) := [(219, ⟨-4, 4⟩)]
private lemma loBatch_11_chk_19 : checkFreqBatch loBatch_11_c19 = true := by decide +kernel

private def loBatch_11 : List (ℕ × IBox2) := ((((loBatch_11_c0 ++ loBatch_11_c1) ++ (loBatch_11_c2 ++ (loBatch_11_c3 ++ loBatch_11_c4))) ++ ((loBatch_11_c5 ++ loBatch_11_c6) ++ (loBatch_11_c7 ++ (loBatch_11_c8 ++ loBatch_11_c9)))) ++ (((loBatch_11_c10 ++ loBatch_11_c11) ++ (loBatch_11_c12 ++ (loBatch_11_c13 ++ loBatch_11_c14))) ++ ((loBatch_11_c15 ++ loBatch_11_c16) ++ (loBatch_11_c17 ++ (loBatch_11_c18 ++ loBatch_11_c19)))))

private lemma loBatch_11_chk : checkFreqBatch loBatch_11 = true :=
  checkFreqBatch_append (checkFreqBatch_append (checkFreqBatch_append (checkFreqBatch_append (loBatch_11_chk_0) (loBatch_11_chk_1)) (checkFreqBatch_append (loBatch_11_chk_2) (checkFreqBatch_append (loBatch_11_chk_3) (loBatch_11_chk_4)))) (checkFreqBatch_append (checkFreqBatch_append (loBatch_11_chk_5) (loBatch_11_chk_6)) (checkFreqBatch_append (loBatch_11_chk_7) (checkFreqBatch_append (loBatch_11_chk_8) (loBatch_11_chk_9))))) (checkFreqBatch_append (checkFreqBatch_append (checkFreqBatch_append (loBatch_11_chk_10) (loBatch_11_chk_11)) (checkFreqBatch_append (loBatch_11_chk_12) (checkFreqBatch_append (loBatch_11_chk_13) (loBatch_11_chk_14)))) (checkFreqBatch_append (checkFreqBatch_append (loBatch_11_chk_15) (loBatch_11_chk_16)) (checkFreqBatch_append (loBatch_11_chk_17) (checkFreqBatch_append (loBatch_11_chk_18) (loBatch_11_chk_19)))))

theorem loSum_11_bounds :
    (-68 : ℝ) / (iScale2 : ℝ) ≤ ∑ m ∈ Finset.Ico 200 220, threeShellFreqRe m ∧
    ∑ m ∈ Finset.Ico 200 220, threeShellFreqRe m ≤ (80 : ℝ) / (iScale2 : ℝ) :=
  sum_Ico_bounds_of_checkFreqBatch (start := 200) (len := 20) (entries := loBatch_11)
    loBatch_11_chk (by decide) (by decide) (by decide)

end TrialIHCertLo11

end PrimeGap186
