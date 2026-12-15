import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLoFast

set_option Elab.async false

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertLo5

private lemma checkFreqBatch_append {a b : List (ℕ × IBox2)}
    (ha : checkFreqBatch a = true) (hb : checkFreqBatch b = true) :
    checkFreqBatch (a ++ b) = true := by
  unfold checkFreqBatch at ha hb ⊢
  rw [List.all_append, ha, hb]
  rfl

private def loBatch_5_c0 : List (ℕ × IBox2) := [(80, ⟨10838, 10844⟩)]
private lemma loBatch_5_chk_0 : checkFreqBatch loBatch_5_c0 = true := by decide +kernel

private def loBatch_5_c1 : List (ℕ × IBox2) := [(81, ⟨-11796, -11790⟩)]
private lemma loBatch_5_chk_1 : checkFreqBatch loBatch_5_c1 = true := by decide +kernel

private def loBatch_5_c2 : List (ℕ × IBox2) := [(82, ⟨-17554, -17548⟩)]
private lemma loBatch_5_chk_2 : checkFreqBatch loBatch_5_c2 = true := by decide +kernel

private def loBatch_5_c3 : List (ℕ × IBox2) := [(83, ⟨-6600, -6594⟩)]
private lemma loBatch_5_chk_3 : checkFreqBatch loBatch_5_c3 = true := by decide +kernel

private def loBatch_5_c4 : List (ℕ × IBox2) := [(84, ⟨6728, 6734⟩)]
private lemma loBatch_5_chk_4 : checkFreqBatch loBatch_5_c4 = true := by decide +kernel

private def loBatch_5_c5 : List (ℕ × IBox2) := [(85, ⟨10308, 10314⟩)]
private lemma loBatch_5_chk_5 : checkFreqBatch loBatch_5_c5 = true := by decide +kernel

private def loBatch_5_c6 : List (ℕ × IBox2) := [(86, ⟨3946, 3952⟩)]
private lemma loBatch_5_chk_6 : checkFreqBatch loBatch_5_c6 = true := by decide +kernel

private def loBatch_5_c7 : List (ℕ × IBox2) := [(87, ⟨-3956, -3950⟩)]
private lemma loBatch_5_chk_7 : checkFreqBatch loBatch_5_c7 = true := by decide +kernel

private def loBatch_5_c8 : List (ℕ × IBox2) := [(88, ⟨-6116, -6110⟩)]
private lemma loBatch_5_chk_8 : checkFreqBatch loBatch_5_c8 = true := by decide +kernel

private def loBatch_5_c9 : List (ℕ × IBox2) := [(89, ⟨-2334, -2328⟩)]
private lemma loBatch_5_chk_9 : checkFreqBatch loBatch_5_c9 = true := by decide +kernel

private def loBatch_5_c10 : List (ℕ × IBox2) := [(90, ⟨2380, 2386⟩)]
private lemma loBatch_5_chk_10 : checkFreqBatch loBatch_5_c10 = true := by decide +kernel

private def loBatch_5_c11 : List (ℕ × IBox2) := [(91, ⟨3652, 3658⟩)]
private lemma loBatch_5_chk_11 : checkFreqBatch loBatch_5_c11 = true := by decide +kernel

private def loBatch_5_c12 : List (ℕ × IBox2) := [(92, ⟨1356, 1362⟩)]
private lemma loBatch_5_chk_12 : checkFreqBatch loBatch_5_c12 = true := by decide +kernel

private def loBatch_5_c13 : List (ℕ × IBox2) := [(93, ⟨-1478, -1472⟩)]
private lemma loBatch_5_chk_13 : checkFreqBatch loBatch_5_c13 = true := by decide +kernel

private def loBatch_5_c14 : List (ℕ × IBox2) := [(94, ⟨-2204, -2198⟩)]
private lemma loBatch_5_chk_14 : checkFreqBatch loBatch_5_c14 = true := by decide +kernel

private def loBatch_5_c15 : List (ℕ × IBox2) := [(95, ⟨-784, -778⟩)]
private lemma loBatch_5_chk_15 : checkFreqBatch loBatch_5_c15 = true := by decide +kernel

private def loBatch_5_c16 : List (ℕ × IBox2) := [(96, ⟨928, 934⟩)]
private lemma loBatch_5_chk_16 : checkFreqBatch loBatch_5_c16 = true := by decide +kernel

private def loBatch_5_c17 : List (ℕ × IBox2) := [(97, ⟨1332, 1338⟩)]
private lemma loBatch_5_chk_17 : checkFreqBatch loBatch_5_c17 = true := by decide +kernel

private def loBatch_5_c18 : List (ℕ × IBox2) := [(98, ⟨436, 442⟩)]
private lemma loBatch_5_chk_18 : checkFreqBatch loBatch_5_c18 = true := by decide +kernel

private def loBatch_5_c19 : List (ℕ × IBox2) := [(99, ⟨-602, -596⟩)]
private lemma loBatch_5_chk_19 : checkFreqBatch loBatch_5_c19 = true := by decide +kernel

private def loBatch_5 : List (ℕ × IBox2) := ((((loBatch_5_c0 ++ loBatch_5_c1) ++ (loBatch_5_c2 ++ (loBatch_5_c3 ++ loBatch_5_c4))) ++ ((loBatch_5_c5 ++ loBatch_5_c6) ++ (loBatch_5_c7 ++ (loBatch_5_c8 ++ loBatch_5_c9)))) ++ (((loBatch_5_c10 ++ loBatch_5_c11) ++ (loBatch_5_c12 ++ (loBatch_5_c13 ++ loBatch_5_c14))) ++ ((loBatch_5_c15 ++ loBatch_5_c16) ++ (loBatch_5_c17 ++ (loBatch_5_c18 ++ loBatch_5_c19)))))

private lemma loBatch_5_chk : checkFreqBatch loBatch_5 = true :=
  checkFreqBatch_append (checkFreqBatch_append (checkFreqBatch_append (checkFreqBatch_append (loBatch_5_chk_0) (loBatch_5_chk_1)) (checkFreqBatch_append (loBatch_5_chk_2) (checkFreqBatch_append (loBatch_5_chk_3) (loBatch_5_chk_4)))) (checkFreqBatch_append (checkFreqBatch_append (loBatch_5_chk_5) (loBatch_5_chk_6)) (checkFreqBatch_append (loBatch_5_chk_7) (checkFreqBatch_append (loBatch_5_chk_8) (loBatch_5_chk_9))))) (checkFreqBatch_append (checkFreqBatch_append (checkFreqBatch_append (loBatch_5_chk_10) (loBatch_5_chk_11)) (checkFreqBatch_append (loBatch_5_chk_12) (checkFreqBatch_append (loBatch_5_chk_13) (loBatch_5_chk_14)))) (checkFreqBatch_append (checkFreqBatch_append (loBatch_5_chk_15) (loBatch_5_chk_16)) (checkFreqBatch_append (loBatch_5_chk_17) (checkFreqBatch_append (loBatch_5_chk_18) (loBatch_5_chk_19)))))

theorem loSum_5_bounds :
    (-11520 : ℝ) / (iScale2 : ℝ) ≤ ∑ m ∈ Finset.Ico 80 100, threeShellFreqRe m ∧
    ∑ m ∈ Finset.Ico 80 100, threeShellFreqRe m ≤ (-11400 : ℝ) / (iScale2 : ℝ) :=
  sum_Ico_bounds_of_checkFreqBatch (start := 80) (len := 20) (entries := loBatch_5)
    loBatch_5_chk (by decide) (by decide) (by decide)

end TrialIHCertLo5

end PrimeGap186
