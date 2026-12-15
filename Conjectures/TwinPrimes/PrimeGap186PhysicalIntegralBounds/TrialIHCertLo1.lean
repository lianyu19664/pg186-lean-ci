import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLoFast

set_option Elab.async false

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertLo1

private lemma checkFreqBatch_append {a b : List (ℕ × IBox2)}
    (ha : checkFreqBatch a = true) (hb : checkFreqBatch b = true) :
    checkFreqBatch (a ++ b) = true := by
  unfold checkFreqBatch at ha hb ⊢
  rw [List.all_append, ha, hb]
  rfl

private def loBatch_1_c0 : List (ℕ × IBox2) := [(0, ⟨327744216845, 327744216900⟩)]
private lemma loBatch_1_chk_0 : checkFreqBatch loBatch_1_c0 = true := by decide +kernel

private def loBatch_1_c1 : List (ℕ × IBox2) := [(1, ⟨491486094292, 491486094442⟩)]
private lemma loBatch_1_chk_1 : checkFreqBatch loBatch_1_c1 = true := by decide +kernel

private def loBatch_1_c2 : List (ℕ × IBox2) := [(2, ⟨155851774438, 155851774580⟩)]
private lemma loBatch_1_chk_2 : checkFreqBatch loBatch_1_c2 = true := by decide +kernel

private def loBatch_1_c3 : List (ℕ × IBox2) := [(3, ⟨-76145679028, -76145678896⟩)]
private lemma loBatch_1_chk_3 : checkFreqBatch loBatch_1_c3 = true := by decide +kernel

private def loBatch_1_c4 : List (ℕ × IBox2) := [(4, ⟨-106547033118, -106547032976⟩)]
private lemma loBatch_1_chk_4 : checkFreqBatch loBatch_1_c4 = true := by decide +kernel

private def loBatch_1_c5 : List (ℕ × IBox2) := [(5, ⟨-32997925362, -32997925250⟩)]
private lemma loBatch_1_chk_5 : checkFreqBatch loBatch_1_c5 = true := by decide +kernel

private def loBatch_1_c6 : List (ℕ × IBox2) := [(6, ⟨32814141820, 32814141930⟩)]
private lemma loBatch_1_chk_6 : checkFreqBatch loBatch_1_c6 = true := by decide +kernel

private def loBatch_1_c7 : List (ℕ × IBox2) := [(7, ⟨63375658614, 63375658704⟩)]
private lemma loBatch_1_chk_7 : checkFreqBatch loBatch_1_c7 = true := by decide +kernel

private def loBatch_1_c8 : List (ℕ × IBox2) := [(8, ⟨76306050568, 76306050642⟩)]
private lemma loBatch_1_chk_8 : checkFreqBatch loBatch_1_c8 = true := by decide +kernel

private def loBatch_1_c9 : List (ℕ × IBox2) := [(9, ⟨80620510774, 80620510844⟩)]
private lemma loBatch_1_chk_9 : checkFreqBatch loBatch_1_c9 = true := by decide +kernel

private def loBatch_1_c10 : List (ℕ × IBox2) := [(10, ⟨72052024942, 72052024990⟩)]
private lemma loBatch_1_chk_10 : checkFreqBatch loBatch_1_c10 = true := by decide +kernel

private def loBatch_1_c11 : List (ℕ × IBox2) := [(11, ⟨50042395498, 50042395534⟩)]
private lemma loBatch_1_chk_11 : checkFreqBatch loBatch_1_c11 = true := by decide +kernel

private def loBatch_1_c12 : List (ℕ × IBox2) := [(12, ⟨23838095732, 23838095764⟩)]
private lemma loBatch_1_chk_12 : checkFreqBatch loBatch_1_c12 = true := by decide +kernel

private def loBatch_1_c13 : List (ℕ × IBox2) := [(13, ⟨5594100420, 5594100444⟩)]
private lemma loBatch_1_chk_13 : checkFreqBatch loBatch_1_c13 = true := by decide +kernel

private def loBatch_1_c14 : List (ℕ × IBox2) := [(14, ⟨1715071690, 1715071710⟩)]
private lemma loBatch_1_chk_14 : checkFreqBatch loBatch_1_c14 = true := by decide +kernel

private def loBatch_1_c15 : List (ℕ × IBox2) := [(15, ⟨9733213878, 9733213896⟩)]
private lemma loBatch_1_chk_15 : checkFreqBatch loBatch_1_c15 = true := by decide +kernel

private def loBatch_1_c16 : List (ℕ × IBox2) := [(16, ⟨21224205076, 21224205090⟩)]
private lemma loBatch_1_chk_16 : checkFreqBatch loBatch_1_c16 = true := by decide +kernel

private def loBatch_1_c17 : List (ℕ × IBox2) := [(17, ⟨27540152476, 27540152492⟩)]
private lemma loBatch_1_chk_17 : checkFreqBatch loBatch_1_c17 = true := by decide +kernel

private def loBatch_1_c18 : List (ℕ × IBox2) := [(18, ⟨24533732238, 24533732248⟩)]
private lemma loBatch_1_chk_18 : checkFreqBatch loBatch_1_c18 = true := by decide +kernel

private def loBatch_1_c19 : List (ℕ × IBox2) := [(19, ⟨13913499532, 13913499544⟩)]
private lemma loBatch_1_chk_19 : checkFreqBatch loBatch_1_c19 = true := by decide +kernel

private def loBatch_1 : List (ℕ × IBox2) := ((((loBatch_1_c0 ++ loBatch_1_c1) ++ (loBatch_1_c2 ++ (loBatch_1_c3 ++ loBatch_1_c4))) ++ ((loBatch_1_c5 ++ loBatch_1_c6) ++ (loBatch_1_c7 ++ (loBatch_1_c8 ++ loBatch_1_c9)))) ++ (((loBatch_1_c10 ++ loBatch_1_c11) ++ (loBatch_1_c12 ++ (loBatch_1_c13 ++ loBatch_1_c14))) ++ ((loBatch_1_c15 ++ loBatch_1_c16) ++ (loBatch_1_c17 ++ (loBatch_1_c18 ++ loBatch_1_c19)))))

private lemma loBatch_1_chk : checkFreqBatch loBatch_1 = true :=
  checkFreqBatch_append (checkFreqBatch_append (checkFreqBatch_append (checkFreqBatch_append (loBatch_1_chk_0) (loBatch_1_chk_1)) (checkFreqBatch_append (loBatch_1_chk_2) (checkFreqBatch_append (loBatch_1_chk_3) (loBatch_1_chk_4)))) (checkFreqBatch_append (checkFreqBatch_append (loBatch_1_chk_5) (loBatch_1_chk_6)) (checkFreqBatch_append (loBatch_1_chk_7) (checkFreqBatch_append (loBatch_1_chk_8) (loBatch_1_chk_9))))) (checkFreqBatch_append (checkFreqBatch_append (checkFreqBatch_append (loBatch_1_chk_10) (loBatch_1_chk_11)) (checkFreqBatch_append (loBatch_1_chk_12) (checkFreqBatch_append (loBatch_1_chk_13) (loBatch_1_chk_14)))) (checkFreqBatch_append (checkFreqBatch_append (loBatch_1_chk_15) (loBatch_1_chk_16)) (checkFreqBatch_append (loBatch_1_chk_17) (checkFreqBatch_append (loBatch_1_chk_18) (loBatch_1_chk_19)))))

theorem loSum_1_bounds :
    (1262694301325 : ℝ) / (iScale2 : ℝ) ≤ ∑ m ∈ Finset.Ico 0 20, threeShellFreqRe m ∧
    ∑ m ∈ Finset.Ico 0 20, threeShellFreqRe m ≤ (1262694302632 : ℝ) / (iScale2 : ℝ) :=
  sum_Ico_bounds_of_checkFreqBatch (start := 0) (len := 20) (entries := loBatch_1)
    loBatch_1_chk (by decide) (by decide) (by decide)

end TrialIHCertLo1

end PrimeGap186
