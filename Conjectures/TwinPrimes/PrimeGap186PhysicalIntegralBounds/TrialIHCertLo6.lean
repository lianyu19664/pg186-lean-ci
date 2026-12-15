import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLoFast

set_option Elab.async false

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertLo6

private lemma checkFreqBatch_append {a b : List (ℕ × IBox2)}
    (ha : checkFreqBatch a = true) (hb : checkFreqBatch b = true) :
    checkFreqBatch (a ++ b) = true := by
  unfold checkFreqBatch at ha hb ⊢
  rw [List.all_append, ha, hb]
  rfl

private def loBatch_6_c0 : List (ℕ × IBox2) := [(100, ⟨-818, -812⟩)]
private lemma loBatch_6_chk_0 : checkFreqBatch loBatch_6_c0 = true := by decide +kernel

private def loBatch_6_c1 : List (ℕ × IBox2) := [(101, ⟨-244, -238⟩)]
private lemma loBatch_6_chk_1 : checkFreqBatch loBatch_6_c1 = true := by decide +kernel

private def loBatch_6_c2 : List (ℕ × IBox2) := [(102, ⟨390, 396⟩)]
private lemma loBatch_6_chk_2 : checkFreqBatch loBatch_6_c2 = true := by decide +kernel

private def loBatch_6_c3 : List (ℕ × IBox2) := [(103, ⟨498, 504⟩)]
private lemma loBatch_6_chk_3 : checkFreqBatch loBatch_6_c3 = true := by decide +kernel

private def loBatch_6_c4 : List (ℕ × IBox2) := [(104, ⟨126, 132⟩)]
private lemma loBatch_6_chk_4 : checkFreqBatch loBatch_6_c4 = true := by decide +kernel

private def loBatch_6_c5 : List (ℕ × IBox2) := [(105, ⟨-262, -256⟩)]
private lemma loBatch_6_chk_5 : checkFreqBatch loBatch_6_c5 = true := by decide +kernel

private def loBatch_6_c6 : List (ℕ × IBox2) := [(106, ⟨-310, -304⟩)]
private lemma loBatch_6_chk_6 : checkFreqBatch loBatch_6_c6 = true := by decide +kernel

private def loBatch_6_c7 : List (ℕ × IBox2) := [(107, ⟨-68, -62⟩)]
private lemma loBatch_6_chk_7 : checkFreqBatch loBatch_6_c7 = true := by decide +kernel

private def loBatch_6_c8 : List (ℕ × IBox2) := [(108, ⟨168, 174⟩)]
private lemma loBatch_6_chk_8 : checkFreqBatch loBatch_6_c8 = true := by decide +kernel

private def loBatch_6_c9 : List (ℕ × IBox2) := [(109, ⟨186, 192⟩)]
private lemma loBatch_6_chk_9 : checkFreqBatch loBatch_6_c9 = true := by decide +kernel

private def loBatch_6_c10 : List (ℕ × IBox2) := [(110, ⟨24, 30⟩)]
private lemma loBatch_6_chk_10 : checkFreqBatch loBatch_6_c10 = true := by decide +kernel

private def loBatch_6_c11 : List (ℕ × IBox2) := [(111, ⟨-118, -112⟩)]
private lemma loBatch_6_chk_11 : checkFreqBatch loBatch_6_c11 = true := by decide +kernel

private def loBatch_6_c12 : List (ℕ × IBox2) := [(112, ⟨-118, -112⟩)]
private lemma loBatch_6_chk_12 : checkFreqBatch loBatch_6_c12 = true := by decide +kernel

private def loBatch_6_c13 : List (ℕ × IBox2) := [(113, ⟨-14, -8⟩)]
private lemma loBatch_6_chk_13 : checkFreqBatch loBatch_6_c13 = true := by decide +kernel

private def loBatch_6_c14 : List (ℕ × IBox2) := [(114, ⟨72, 78⟩)]
private lemma loBatch_6_chk_14 : checkFreqBatch loBatch_6_c14 = true := by decide +kernel

private def loBatch_6_c15 : List (ℕ × IBox2) := [(115, ⟨68, 74⟩)]
private lemma loBatch_6_chk_15 : checkFreqBatch loBatch_6_c15 = true := by decide +kernel

private def loBatch_6_c16 : List (ℕ × IBox2) := [(116, ⟨-2, 4⟩)]
private lemma loBatch_6_chk_16 : checkFreqBatch loBatch_6_c16 = true := by decide +kernel

private def loBatch_6_c17 : List (ℕ × IBox2) := [(117, ⟨-54, -48⟩)]
private lemma loBatch_6_chk_17 : checkFreqBatch loBatch_6_c17 = true := by decide +kernel

private def loBatch_6_c18 : List (ℕ × IBox2) := [(118, ⟨-44, -38⟩)]
private lemma loBatch_6_chk_18 : checkFreqBatch loBatch_6_c18 = true := by decide +kernel

private def loBatch_6_c19 : List (ℕ × IBox2) := [(119, ⟨0, 6⟩)]
private lemma loBatch_6_chk_19 : checkFreqBatch loBatch_6_c19 = true := by decide +kernel

private def loBatch_6 : List (ℕ × IBox2) := ((((loBatch_6_c0 ++ loBatch_6_c1) ++ (loBatch_6_c2 ++ (loBatch_6_c3 ++ loBatch_6_c4))) ++ ((loBatch_6_c5 ++ loBatch_6_c6) ++ (loBatch_6_c7 ++ (loBatch_6_c8 ++ loBatch_6_c9)))) ++ (((loBatch_6_c10 ++ loBatch_6_c11) ++ (loBatch_6_c12 ++ (loBatch_6_c13 ++ loBatch_6_c14))) ++ ((loBatch_6_c15 ++ loBatch_6_c16) ++ (loBatch_6_c17 ++ (loBatch_6_c18 ++ loBatch_6_c19)))))

private lemma loBatch_6_chk : checkFreqBatch loBatch_6 = true :=
  checkFreqBatch_append (checkFreqBatch_append (checkFreqBatch_append (checkFreqBatch_append (loBatch_6_chk_0) (loBatch_6_chk_1)) (checkFreqBatch_append (loBatch_6_chk_2) (checkFreqBatch_append (loBatch_6_chk_3) (loBatch_6_chk_4)))) (checkFreqBatch_append (checkFreqBatch_append (loBatch_6_chk_5) (loBatch_6_chk_6)) (checkFreqBatch_append (loBatch_6_chk_7) (checkFreqBatch_append (loBatch_6_chk_8) (loBatch_6_chk_9))))) (checkFreqBatch_append (checkFreqBatch_append (checkFreqBatch_append (loBatch_6_chk_10) (loBatch_6_chk_11)) (checkFreqBatch_append (loBatch_6_chk_12) (checkFreqBatch_append (loBatch_6_chk_13) (loBatch_6_chk_14)))) (checkFreqBatch_append (checkFreqBatch_append (loBatch_6_chk_15) (loBatch_6_chk_16)) (checkFreqBatch_append (loBatch_6_chk_17) (checkFreqBatch_append (loBatch_6_chk_18) (loBatch_6_chk_19)))))

theorem loSum_6_bounds :
    (-520 : ℝ) / (iScale2 : ℝ) ≤ ∑ m ∈ Finset.Ico 100 120, threeShellFreqRe m ∧
    ∑ m ∈ Finset.Ico 100 120, threeShellFreqRe m ≤ (-400 : ℝ) / (iScale2 : ℝ) :=
  sum_Ico_bounds_of_checkFreqBatch (start := 100) (len := 20) (entries := loBatch_6)
    loBatch_6_chk (by decide) (by decide) (by decide)

end TrialIHCertLo6

end PrimeGap186
