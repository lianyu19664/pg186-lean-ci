import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLoFast

set_option Elab.async false

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertLo4

private lemma checkFreqBatch_append {a b : List (ℕ × IBox2)}
    (ha : checkFreqBatch a = true) (hb : checkFreqBatch b = true) :
    checkFreqBatch (a ++ b) = true := by
  unfold checkFreqBatch at ha hb ⊢
  rw [List.all_append, ha, hb]
  rfl

private def loBatch_4_c0 : List (ℕ × IBox2) := [(60, ⟨1121530, 1121536⟩), (61, ⟨838604, 838610⟩)]
private lemma loBatch_4_chk_0 : checkFreqBatch loBatch_4_c0 = true := by decide +kernel

private def loBatch_4_c1 : List (ℕ × IBox2) := [(62, ⟨-5546, -5540⟩), (63, ⟨-561682, -561676⟩)]
private lemma loBatch_4_chk_1 : checkFreqBatch loBatch_4_c1 = true := by decide +kernel

private def loBatch_4_c2 : List (ℕ × IBox2) := [(64, ⟨-487508, -487502⟩), (65, ⟨-50210, -50204⟩)]
private lemma loBatch_4_chk_2 : checkFreqBatch loBatch_4_c2 = true := by decide +kernel

private def loBatch_4_c3 : List (ℕ × IBox2) := [(66, ⟨282846, 282852⟩), (67, ⟨279454, 279460⟩)]
private lemma loBatch_4_chk_3 : checkFreqBatch loBatch_4_c3 = true := by decide +kernel

private def loBatch_4_c4 : List (ℕ × IBox2) := [(68, ⟨51736, 51742⟩), (69, ⟨-144022, -144016⟩)]
private lemma loBatch_4_chk_4 : checkFreqBatch loBatch_4_c4 = true := by decide +kernel

private def loBatch_4_c5 : List (ℕ × IBox2) := [(70, ⟨-159418, -159412⟩), (71, ⟨-39592, -39586⟩)]
private lemma loBatch_4_chk_5 : checkFreqBatch loBatch_4_c5 = true := by decide +kernel

private def loBatch_4_c6 : List (ℕ × IBox2) := [(72, ⟨74498, 74504⟩), (73, ⟨91012, 91018⟩)]
private lemma loBatch_4_chk_6 : checkFreqBatch loBatch_4_c6 = true := by decide +kernel

private def loBatch_4_c7 : List (ℕ × IBox2) := [(74, ⟨27030, 27036⟩), (75, ⟨-39326, -39320⟩)]
private lemma loBatch_4_chk_7 : checkFreqBatch loBatch_4_c7 = true := by decide +kernel

private def loBatch_4_c8 : List (ℕ × IBox2) := [(76, ⟨-52204, -52198⟩), (77, ⟨-17420, -17414⟩)]
private lemma loBatch_4_chk_8 : checkFreqBatch loBatch_4_c8 = true := by decide +kernel

private def loBatch_4_c9 : List (ℕ × IBox2) := [(78, ⟨21250, 21256⟩), (79, ⟨30140, 30146⟩)]
private lemma loBatch_4_chk_9 : checkFreqBatch loBatch_4_c9 = true := by decide +kernel

private def loBatch_4 : List (ℕ × IBox2) := loBatch_4_c0 ++ loBatch_4_c1 ++ loBatch_4_c2 ++ loBatch_4_c3 ++ loBatch_4_c4 ++ loBatch_4_c5 ++ loBatch_4_c6 ++ loBatch_4_c7 ++ loBatch_4_c8 ++ loBatch_4_c9

private lemma loBatch_4_chk : checkFreqBatch loBatch_4 = true :=
  checkFreqBatch_append loBatch_4_chk_0 (checkFreqBatch_append loBatch_4_chk_1 (checkFreqBatch_append loBatch_4_chk_2 (checkFreqBatch_append loBatch_4_chk_3 (checkFreqBatch_append loBatch_4_chk_4 (checkFreqBatch_append loBatch_4_chk_5 (checkFreqBatch_append loBatch_4_chk_6 (checkFreqBatch_append loBatch_4_chk_7 (checkFreqBatch_append loBatch_4_chk_8 (loBatch_4_chk_9)))))))))

theorem loSum_4_bounds :
    (1261172 : ℝ) / (iScale2 : ℝ) ≤ ∑ m ∈ Finset.Ico 60 80, threeShellFreqRe m ∧
    ∑ m ∈ Finset.Ico 60 80, threeShellFreqRe m ≤ (1261292 : ℝ) / (iScale2 : ℝ) :=
  sum_Ico_bounds_of_checkFreqBatch (start := 60) (len := 20) (entries := loBatch_4)
    loBatch_4_chk (by decide) (by decide) (by decide)

end TrialIHCertLo4

end PrimeGap186
