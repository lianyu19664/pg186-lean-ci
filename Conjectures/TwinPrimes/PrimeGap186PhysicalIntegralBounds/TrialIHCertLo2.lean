import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLoFast

set_option Elab.async false

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertLo2

private lemma checkFreqBatch_append {a b : List (ℕ × IBox2)}
    (ha : checkFreqBatch a = true) (hb : checkFreqBatch b = true) :
    checkFreqBatch (a ++ b) = true := by
  unfold checkFreqBatch at ha hb ⊢
  rw [List.all_append, ha, hb]
  rfl

private def loBatch_2_c0 : List (ℕ × IBox2) := [(20, ⟨1190122944, 1190122952⟩), (21, ⟨-7977372448, -7977372438⟩)]
private lemma loBatch_2_chk_0 : checkFreqBatch loBatch_2_c0 = true := by decide +kernel

private def loBatch_2_c1 : List (ℕ × IBox2) := [(22, ⟨-10736196546, -10736196538⟩), (23, ⟨-7866573716, -7866573708⟩)]
private lemma loBatch_2_chk_1 : checkFreqBatch loBatch_2_c1 = true := by decide +kernel

private def loBatch_2_c2 : List (ℕ × IBox2) := [(24, ⟨-2523097940, -2523097930⟩), (25, ⟨1943811320, 1943811326⟩)]
private lemma loBatch_2_chk_2 : checkFreqBatch loBatch_2_c2 = true := by decide +kernel

private def loBatch_2_c3 : List (ℕ × IBox2) := [(26, ⟨3698592678, 3698592684⟩), (27, ⟨2874368198, 2874368206⟩)]
private lemma loBatch_2_chk_3 : checkFreqBatch loBatch_2_c3 = true := by decide +kernel

private def loBatch_2_c4 : List (ℕ × IBox2) := [(28, ⟨870186184, 870186190⟩), (29, ⟨-801542482, -801542476⟩)]
private lemma loBatch_2_chk_4 : checkFreqBatch loBatch_2_c4 = true := by decide +kernel

private def loBatch_2_c5 : List (ℕ × IBox2) := [(30, ⟨-1359850018, -1359850012⟩), (31, ⟨-924151102, -924151096⟩)]
private lemma loBatch_2_chk_5 : checkFreqBatch loBatch_2_c5 = true := by decide +kernel

private def loBatch_2_c6 : List (ℕ × IBox2) := [(32, ⟨-127585774, -127585768⟩), (33, ⟨426983558, 426983564⟩)]
private lemma loBatch_2_chk_6 : checkFreqBatch loBatch_2_c6 = true := by decide +kernel

private def loBatch_2_c7 : List (ℕ × IBox2) := [(34, ⟨504740542, 504740548⟩), (35, ⟨243163408, 243163414⟩)]
private lemma loBatch_2_chk_7 : checkFreqBatch loBatch_2_c7 = true := by decide +kernel

private def loBatch_2_c8 : List (ℕ × IBox2) := [(36, ⟨-66467590, -66467584⟩), (37, ⟨-212841786, -212841780⟩)]
private lemma loBatch_2_chk_8 : checkFreqBatch loBatch_2_c8 = true := by decide +kernel

private def loBatch_2_c9 : List (ℕ × IBox2) := [(38, ⟨-166024924, -166024918⟩), (39, ⟨-29777616, -29777610⟩)]
private lemma loBatch_2_chk_9 : checkFreqBatch loBatch_2_c9 = true := by decide +kernel

private def loBatch_2 : List (ℕ × IBox2) := loBatch_2_c0 ++ loBatch_2_c1 ++ loBatch_2_c2 ++ loBatch_2_c3 ++ loBatch_2_c4 ++ loBatch_2_c5 ++ loBatch_2_c6 ++ loBatch_2_c7 ++ loBatch_2_c8 ++ loBatch_2_c9

private lemma loBatch_2_chk : checkFreqBatch loBatch_2 = true :=
  checkFreqBatch_append loBatch_2_chk_0 (checkFreqBatch_append loBatch_2_chk_1 (checkFreqBatch_append loBatch_2_chk_2 (checkFreqBatch_append loBatch_2_chk_3 (checkFreqBatch_append loBatch_2_chk_4 (checkFreqBatch_append loBatch_2_chk_5 (checkFreqBatch_append loBatch_2_chk_6 (checkFreqBatch_append loBatch_2_chk_7 (checkFreqBatch_append loBatch_2_chk_8 (loBatch_2_chk_9)))))))))

theorem loSum_2_bounds :
    (-21039513110 : ℝ) / (iScale2 : ℝ) ≤ ∑ m ∈ Finset.Ico 20 40, threeShellFreqRe m ∧
    ∑ m ∈ Finset.Ico 20 40, threeShellFreqRe m ≤ (-21039512974 : ℝ) / (iScale2 : ℝ) :=
  sum_Ico_bounds_of_checkFreqBatch (start := 20) (len := 20) (entries := loBatch_2)
    loBatch_2_chk (by decide) (by decide) (by decide)

end TrialIHCertLo2

end PrimeGap186
