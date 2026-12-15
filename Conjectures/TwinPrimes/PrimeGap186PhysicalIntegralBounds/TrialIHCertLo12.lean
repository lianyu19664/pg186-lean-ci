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

private def loBatch_12_c0 : List (ℕ × IBox2) := [(220, ⟨-6, 2⟩)]
private lemma loBatch_12_chk_0 : checkFreqBatch loBatch_12_c0 = true := by decide +kernel

private def loBatch_12_c1 : List (ℕ × IBox2) := [(221, ⟨-6, 4⟩)]
private lemma loBatch_12_chk_1 : checkFreqBatch loBatch_12_c1 = true := by decide +kernel

private def loBatch_12_c2 : List (ℕ × IBox2) := [(222, ⟨-4, 6⟩)]
private lemma loBatch_12_chk_2 : checkFreqBatch loBatch_12_c2 = true := by decide +kernel

private def loBatch_12_c3 : List (ℕ × IBox2) := [(223, ⟨-2, 6⟩)]
private lemma loBatch_12_chk_3 : checkFreqBatch loBatch_12_c3 = true := by decide +kernel

private def loBatch_12_c4 : List (ℕ × IBox2) := [(224, ⟨-4, 4⟩)]
private lemma loBatch_12_chk_4 : checkFreqBatch loBatch_12_c4 = true := by decide +kernel

private def loBatch_12_c5 : List (ℕ × IBox2) := [(225, ⟨-6, 4⟩)]
private lemma loBatch_12_chk_5 : checkFreqBatch loBatch_12_c5 = true := by decide +kernel

private def loBatch_12_c6 : List (ℕ × IBox2) := [(226, ⟨-6, 2⟩)]
private lemma loBatch_12_chk_6 : checkFreqBatch loBatch_12_c6 = true := by decide +kernel

private def loBatch_12_c7 : List (ℕ × IBox2) := [(227, ⟨-4, 4⟩)]
private lemma loBatch_12_chk_7 : checkFreqBatch loBatch_12_c7 = true := by decide +kernel

private def loBatch_12_c8 : List (ℕ × IBox2) := [(228, ⟨-4, 6⟩)]
private lemma loBatch_12_chk_8 : checkFreqBatch loBatch_12_c8 = true := by decide +kernel

private def loBatch_12_c9 : List (ℕ × IBox2) := [(229, ⟨-4, 6⟩)]
private lemma loBatch_12_chk_9 : checkFreqBatch loBatch_12_c9 = true := by decide +kernel

private def loBatch_12_c10 : List (ℕ × IBox2) := [(230, ⟨-4, 4⟩)]
private lemma loBatch_12_chk_10 : checkFreqBatch loBatch_12_c10 = true := by decide +kernel

private def loBatch_12_c11 : List (ℕ × IBox2) := [(231, ⟨-6, 4⟩)]
private lemma loBatch_12_chk_11 : checkFreqBatch loBatch_12_c11 = true := by decide +kernel

private def loBatch_12_c12 : List (ℕ × IBox2) := [(232, ⟨-6, 4⟩)]
private lemma loBatch_12_chk_12 : checkFreqBatch loBatch_12_c12 = true := by decide +kernel

private def loBatch_12_c13 : List (ℕ × IBox2) := [(233, ⟨-4, 4⟩)]
private lemma loBatch_12_chk_13 : checkFreqBatch loBatch_12_c13 = true := by decide +kernel

private def loBatch_12_c14 : List (ℕ × IBox2) := [(234, ⟨-4, 6⟩)]
private lemma loBatch_12_chk_14 : checkFreqBatch loBatch_12_c14 = true := by decide +kernel

private def loBatch_12_c15 : List (ℕ × IBox2) := [(235, ⟨-4, 6⟩)]
private lemma loBatch_12_chk_15 : checkFreqBatch loBatch_12_c15 = true := by decide +kernel

private def loBatch_12_c16 : List (ℕ × IBox2) := [(236, ⟨-6, 4⟩)]
private lemma loBatch_12_chk_16 : checkFreqBatch loBatch_12_c16 = true := by decide +kernel

private def loBatch_12_c17 : List (ℕ × IBox2) := [(237, ⟨-6, 6⟩)]
private lemma loBatch_12_chk_17 : checkFreqBatch loBatch_12_c17 = true := by decide +kernel

private def loBatch_12_c18 : List (ℕ × IBox2) := [(238, ⟨-6, 4⟩)]
private lemma loBatch_12_chk_18 : checkFreqBatch loBatch_12_c18 = true := by decide +kernel

private def loBatch_12_c19 : List (ℕ × IBox2) := [(239, ⟨-6, 6⟩)]
private lemma loBatch_12_chk_19 : checkFreqBatch loBatch_12_c19 = true := by decide +kernel

private def loBatch_12 : List (ℕ × IBox2) := ((((loBatch_12_c0 ++ loBatch_12_c1) ++ (loBatch_12_c2 ++ (loBatch_12_c3 ++ loBatch_12_c4))) ++ ((loBatch_12_c5 ++ loBatch_12_c6) ++ (loBatch_12_c7 ++ (loBatch_12_c8 ++ loBatch_12_c9)))) ++ (((loBatch_12_c10 ++ loBatch_12_c11) ++ (loBatch_12_c12 ++ (loBatch_12_c13 ++ loBatch_12_c14))) ++ ((loBatch_12_c15 ++ loBatch_12_c16) ++ (loBatch_12_c17 ++ (loBatch_12_c18 ++ loBatch_12_c19)))))

private lemma loBatch_12_chk : checkFreqBatch loBatch_12 = true :=
  checkFreqBatch_append (checkFreqBatch_append (checkFreqBatch_append (checkFreqBatch_append (loBatch_12_chk_0) (loBatch_12_chk_1)) (checkFreqBatch_append (loBatch_12_chk_2) (checkFreqBatch_append (loBatch_12_chk_3) (loBatch_12_chk_4)))) (checkFreqBatch_append (checkFreqBatch_append (loBatch_12_chk_5) (loBatch_12_chk_6)) (checkFreqBatch_append (loBatch_12_chk_7) (checkFreqBatch_append (loBatch_12_chk_8) (loBatch_12_chk_9))))) (checkFreqBatch_append (checkFreqBatch_append (checkFreqBatch_append (loBatch_12_chk_10) (loBatch_12_chk_11)) (checkFreqBatch_append (loBatch_12_chk_12) (checkFreqBatch_append (loBatch_12_chk_13) (loBatch_12_chk_14)))) (checkFreqBatch_append (checkFreqBatch_append (loBatch_12_chk_15) (loBatch_12_chk_16)) (checkFreqBatch_append (loBatch_12_chk_17) (checkFreqBatch_append (loBatch_12_chk_18) (loBatch_12_chk_19)))))

theorem loSum_12_bounds :
    (-98 : ℝ) / (iScale2 : ℝ) ≤ ∑ m ∈ Finset.Ico 220 240, threeShellFreqRe m ∧
    ∑ m ∈ Finset.Ico 220 240, threeShellFreqRe m ≤ (92 : ℝ) / (iScale2 : ℝ) :=
  sum_Ico_bounds_of_checkFreqBatch (start := 220) (len := 20) (entries := loBatch_12)
    loBatch_12_chk (by decide) (by decide) (by decide)

end TrialIHCertLo12

end PrimeGap186
