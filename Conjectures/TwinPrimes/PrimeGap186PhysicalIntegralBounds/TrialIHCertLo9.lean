import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLoFast

set_option Elab.async false

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertLo9

private lemma checkFreqBatch_append {a b : List (ℕ × IBox2)}
    (ha : checkFreqBatch a = true) (hb : checkFreqBatch b = true) :
    checkFreqBatch (a ++ b) = true := by
  unfold checkFreqBatch at ha hb ⊢
  rw [List.all_append, ha, hb]
  rfl

private def loBatch_9_c0 : List (ℕ × IBox2) := [(160, ⟨-2, 4⟩)]
private lemma loBatch_9_chk_0 : checkFreqBatch loBatch_9_c0 = true := by decide +kernel

private def loBatch_9_c1 : List (ℕ × IBox2) := [(161, ⟨-4, 2⟩)]
private lemma loBatch_9_chk_1 : checkFreqBatch loBatch_9_c1 = true := by decide +kernel

private def loBatch_9_c2 : List (ℕ × IBox2) := [(162, ⟨-2, 4⟩)]
private lemma loBatch_9_chk_2 : checkFreqBatch loBatch_9_c2 = true := by decide +kernel

private def loBatch_9_c3 : List (ℕ × IBox2) := [(163, ⟨-4, 2⟩)]
private lemma loBatch_9_chk_3 : checkFreqBatch loBatch_9_c3 = true := by decide +kernel

private def loBatch_9_c4 : List (ℕ × IBox2) := [(164, ⟨-2, 4⟩)]
private lemma loBatch_9_chk_4 : checkFreqBatch loBatch_9_c4 = true := by decide +kernel

private def loBatch_9_c5 : List (ℕ × IBox2) := [(165, ⟨-2, 4⟩)]
private lemma loBatch_9_chk_5 : checkFreqBatch loBatch_9_c5 = true := by decide +kernel

private def loBatch_9_c6 : List (ℕ × IBox2) := [(166, ⟨-2, 4⟩)]
private lemma loBatch_9_chk_6 : checkFreqBatch loBatch_9_c6 = true := by decide +kernel

private def loBatch_9_c7 : List (ℕ × IBox2) := [(167, ⟨-4, 2⟩)]
private lemma loBatch_9_chk_7 : checkFreqBatch loBatch_9_c7 = true := by decide +kernel

private def loBatch_9_c8 : List (ℕ × IBox2) := [(168, ⟨-4, 2⟩)]
private lemma loBatch_9_chk_8 : checkFreqBatch loBatch_9_c8 = true := by decide +kernel

private def loBatch_9_c9 : List (ℕ × IBox2) := [(169, ⟨-4, 2⟩)]
private lemma loBatch_9_chk_9 : checkFreqBatch loBatch_9_c9 = true := by decide +kernel

private def loBatch_9_c10 : List (ℕ × IBox2) := [(170, ⟨-2, 4⟩)]
private lemma loBatch_9_chk_10 : checkFreqBatch loBatch_9_c10 = true := by decide +kernel

private def loBatch_9_c11 : List (ℕ × IBox2) := [(171, ⟨-2, 4⟩)]
private lemma loBatch_9_chk_11 : checkFreqBatch loBatch_9_c11 = true := by decide +kernel

private def loBatch_9_c12 : List (ℕ × IBox2) := [(172, ⟨-2, 4⟩)]
private lemma loBatch_9_chk_12 : checkFreqBatch loBatch_9_c12 = true := by decide +kernel

private def loBatch_9_c13 : List (ℕ × IBox2) := [(173, ⟨-4, 2⟩)]
private lemma loBatch_9_chk_13 : checkFreqBatch loBatch_9_c13 = true := by decide +kernel

private def loBatch_9_c14 : List (ℕ × IBox2) := [(174, ⟨-4, 2⟩)]
private lemma loBatch_9_chk_14 : checkFreqBatch loBatch_9_c14 = true := by decide +kernel

private def loBatch_9_c15 : List (ℕ × IBox2) := [(175, ⟨-4, 2⟩)]
private lemma loBatch_9_chk_15 : checkFreqBatch loBatch_9_c15 = true := by decide +kernel

private def loBatch_9_c16 : List (ℕ × IBox2) := [(176, ⟨-2, 4⟩)]
private lemma loBatch_9_chk_16 : checkFreqBatch loBatch_9_c16 = true := by decide +kernel

private def loBatch_9_c17 : List (ℕ × IBox2) := [(177, ⟨0, 6⟩)]
private lemma loBatch_9_chk_17 : checkFreqBatch loBatch_9_c17 = true := by decide +kernel

private def loBatch_9_c18 : List (ℕ × IBox2) := [(178, ⟨-2, 4⟩)]
private lemma loBatch_9_chk_18 : checkFreqBatch loBatch_9_c18 = true := by decide +kernel

private def loBatch_9_c19 : List (ℕ × IBox2) := [(179, ⟨-4, 2⟩)]
private lemma loBatch_9_chk_19 : checkFreqBatch loBatch_9_c19 = true := by decide +kernel

private def loBatch_9 : List (ℕ × IBox2) := ((((loBatch_9_c0 ++ loBatch_9_c1) ++ (loBatch_9_c2 ++ (loBatch_9_c3 ++ loBatch_9_c4))) ++ ((loBatch_9_c5 ++ loBatch_9_c6) ++ (loBatch_9_c7 ++ (loBatch_9_c8 ++ loBatch_9_c9)))) ++ (((loBatch_9_c10 ++ loBatch_9_c11) ++ (loBatch_9_c12 ++ (loBatch_9_c13 ++ loBatch_9_c14))) ++ ((loBatch_9_c15 ++ loBatch_9_c16) ++ (loBatch_9_c17 ++ (loBatch_9_c18 ++ loBatch_9_c19)))))

private lemma loBatch_9_chk : checkFreqBatch loBatch_9 = true :=
  checkFreqBatch_append (checkFreqBatch_append (checkFreqBatch_append (checkFreqBatch_append (loBatch_9_chk_0) (loBatch_9_chk_1)) (checkFreqBatch_append (loBatch_9_chk_2) (checkFreqBatch_append (loBatch_9_chk_3) (loBatch_9_chk_4)))) (checkFreqBatch_append (checkFreqBatch_append (loBatch_9_chk_5) (loBatch_9_chk_6)) (checkFreqBatch_append (loBatch_9_chk_7) (checkFreqBatch_append (loBatch_9_chk_8) (loBatch_9_chk_9))))) (checkFreqBatch_append (checkFreqBatch_append (checkFreqBatch_append (loBatch_9_chk_10) (loBatch_9_chk_11)) (checkFreqBatch_append (loBatch_9_chk_12) (checkFreqBatch_append (loBatch_9_chk_13) (loBatch_9_chk_14)))) (checkFreqBatch_append (checkFreqBatch_append (loBatch_9_chk_15) (loBatch_9_chk_16)) (checkFreqBatch_append (loBatch_9_chk_17) (checkFreqBatch_append (loBatch_9_chk_18) (loBatch_9_chk_19)))))

theorem loSum_9_bounds :
    (-56 : ℝ) / (iScale2 : ℝ) ≤ ∑ m ∈ Finset.Ico 160 180, threeShellFreqRe m ∧
    ∑ m ∈ Finset.Ico 160 180, threeShellFreqRe m ≤ (64 : ℝ) / (iScale2 : ℝ) :=
  sum_Ico_bounds_of_checkFreqBatch (start := 160) (len := 20) (entries := loBatch_9)
    loBatch_9_chk (by decide) (by decide) (by decide)

end TrialIHCertLo9

end PrimeGap186
