import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLoEngine

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertLo1

private lemma freq_0_mem : (⟨327744216845, 327744216900⟩ : IBox2).mem (threeShellFreqRe 0) :=
  certify_freq_box (by decide +kernel)

private lemma freq_1_mem : (⟨491486094292, 491486094442⟩ : IBox2).mem (threeShellFreqRe 1) :=
  certify_freq_box (by decide +kernel)

private lemma freq_2_mem : (⟨155851774438, 155851774580⟩ : IBox2).mem (threeShellFreqRe 2) :=
  certify_freq_box (by decide +kernel)

private lemma freq_3_mem : (⟨-76145679028, -76145678896⟩ : IBox2).mem (threeShellFreqRe 3) :=
  certify_freq_box (by decide +kernel)

private lemma freq_4_mem : (⟨-106547033118, -106547032976⟩ : IBox2).mem (threeShellFreqRe 4) :=
  certify_freq_box (by decide +kernel)

private lemma freq_5_mem : (⟨-32997925362, -32997925250⟩ : IBox2).mem (threeShellFreqRe 5) :=
  certify_freq_box (by decide +kernel)

private lemma freq_6_mem : (⟨32814141820, 32814141930⟩ : IBox2).mem (threeShellFreqRe 6) :=
  certify_freq_box (by decide +kernel)

private lemma freq_7_mem : (⟨63375658614, 63375658704⟩ : IBox2).mem (threeShellFreqRe 7) :=
  certify_freq_box (by decide +kernel)

private lemma freq_8_mem : (⟨76306050568, 76306050642⟩ : IBox2).mem (threeShellFreqRe 8) :=
  certify_freq_box (by decide +kernel)

private lemma freq_9_mem : (⟨80620510774, 80620510844⟩ : IBox2).mem (threeShellFreqRe 9) :=
  certify_freq_box (by decide +kernel)

private lemma freq_10_mem : (⟨72052024942, 72052024990⟩ : IBox2).mem (threeShellFreqRe 10) :=
  certify_freq_box (by decide +kernel)

private lemma freq_11_mem : (⟨50042395498, 50042395534⟩ : IBox2).mem (threeShellFreqRe 11) :=
  certify_freq_box (by decide +kernel)

private lemma freq_12_mem : (⟨23838095732, 23838095764⟩ : IBox2).mem (threeShellFreqRe 12) :=
  certify_freq_box (by decide +kernel)

private lemma freq_13_mem : (⟨5594100420, 5594100444⟩ : IBox2).mem (threeShellFreqRe 13) :=
  certify_freq_box (by decide +kernel)

private lemma freq_14_mem : (⟨1715071690, 1715071710⟩ : IBox2).mem (threeShellFreqRe 14) :=
  certify_freq_box (by decide +kernel)

private lemma freq_15_mem : (⟨9733213878, 9733213896⟩ : IBox2).mem (threeShellFreqRe 15) :=
  certify_freq_box (by decide +kernel)

private lemma freq_16_mem : (⟨21224205076, 21224205090⟩ : IBox2).mem (threeShellFreqRe 16) :=
  certify_freq_box (by decide +kernel)

private lemma freq_17_mem : (⟨27540152476, 27540152492⟩ : IBox2).mem (threeShellFreqRe 17) :=
  certify_freq_box (by decide +kernel)

private lemma freq_18_mem : (⟨24533732238, 24533732248⟩ : IBox2).mem (threeShellFreqRe 18) :=
  certify_freq_box (by decide +kernel)

private lemma freq_19_mem : (⟨13913499532, 13913499544⟩ : IBox2).mem (threeShellFreqRe 19) :=
  certify_freq_box (by decide +kernel)

private lemma freq_20_mem : (⟨1190122944, 1190122952⟩ : IBox2).mem (threeShellFreqRe 20) :=
  certify_freq_box (by decide +kernel)

private lemma freq_21_mem : (⟨-7977372448, -7977372438⟩ : IBox2).mem (threeShellFreqRe 21) :=
  certify_freq_box (by decide +kernel)

private lemma freq_22_mem : (⟨-10736196546, -10736196538⟩ : IBox2).mem (threeShellFreqRe 22) :=
  certify_freq_box (by decide +kernel)

private lemma freq_23_mem : (⟨-7866573716, -7866573708⟩ : IBox2).mem (threeShellFreqRe 23) :=
  certify_freq_box (by decide +kernel)

private lemma freq_24_mem : (⟨-2523097940, -2523097930⟩ : IBox2).mem (threeShellFreqRe 24) :=
  certify_freq_box (by decide +kernel)

private lemma freq_25_mem : (⟨1943811320, 1943811326⟩ : IBox2).mem (threeShellFreqRe 25) :=
  certify_freq_box (by decide +kernel)

private lemma freq_26_mem : (⟨3698592678, 3698592684⟩ : IBox2).mem (threeShellFreqRe 26) :=
  certify_freq_box (by decide +kernel)

private lemma freq_27_mem : (⟨2874368198, 2874368206⟩ : IBox2).mem (threeShellFreqRe 27) :=
  certify_freq_box (by decide +kernel)

private lemma freq_28_mem : (⟨870186184, 870186190⟩ : IBox2).mem (threeShellFreqRe 28) :=
  certify_freq_box (by decide +kernel)

private lemma freq_29_mem : (⟨-801542482, -801542476⟩ : IBox2).mem (threeShellFreqRe 29) :=
  certify_freq_box (by decide +kernel)

private lemma freq_30_mem : (⟨-1359850018, -1359850012⟩ : IBox2).mem (threeShellFreqRe 30) :=
  certify_freq_box (by decide +kernel)

private lemma freq_31_mem : (⟨-924151102, -924151096⟩ : IBox2).mem (threeShellFreqRe 31) :=
  certify_freq_box (by decide +kernel)

private lemma freq_32_mem : (⟨-127585774, -127585768⟩ : IBox2).mem (threeShellFreqRe 32) :=
  certify_freq_box (by decide +kernel)

private lemma freq_33_mem : (⟨426983558, 426983564⟩ : IBox2).mem (threeShellFreqRe 33) :=
  certify_freq_box (by decide +kernel)

private lemma freq_34_mem : (⟨504740542, 504740548⟩ : IBox2).mem (threeShellFreqRe 34) :=
  certify_freq_box (by decide +kernel)

private lemma freq_35_mem : (⟨243163408, 243163414⟩ : IBox2).mem (threeShellFreqRe 35) :=
  certify_freq_box (by decide +kernel)

private lemma freq_36_mem : (⟨-66467590, -66467584⟩ : IBox2).mem (threeShellFreqRe 36) :=
  certify_freq_box (by decide +kernel)

private lemma freq_37_mem : (⟨-212841786, -212841780⟩ : IBox2).mem (threeShellFreqRe 37) :=
  certify_freq_box (by decide +kernel)

private lemma freq_38_mem : (⟨-166024924, -166024918⟩ : IBox2).mem (threeShellFreqRe 38) :=
  certify_freq_box (by decide +kernel)

private lemma freq_39_mem : (⟨-29777616, -29777610⟩ : IBox2).mem (threeShellFreqRe 39) :=
  certify_freq_box (by decide +kernel)

theorem loSum_1_bounds :
    (1241654788215 : ℝ) / (iScale2 : ℝ) ≤ ∑ m ∈ Finset.Ico 0 40, threeShellFreqRe m ∧
    ∑ m ∈ Finset.Ico 0 40, threeShellFreqRe m ≤ (1241654789658 : ℝ) / (iScale2 : ℝ) := by
  have hsum : ∑ m ∈ Finset.Ico 0 40, threeShellFreqRe m =
      threeShellFreqRe 0 +
      threeShellFreqRe 1 +
      threeShellFreqRe 2 +
      threeShellFreqRe 3 +
      threeShellFreqRe 4 +
      threeShellFreqRe 5 +
      threeShellFreqRe 6 +
      threeShellFreqRe 7 +
      threeShellFreqRe 8 +
      threeShellFreqRe 9 +
      threeShellFreqRe 10 +
      threeShellFreqRe 11 +
      threeShellFreqRe 12 +
      threeShellFreqRe 13 +
      threeShellFreqRe 14 +
      threeShellFreqRe 15 +
      threeShellFreqRe 16 +
      threeShellFreqRe 17 +
      threeShellFreqRe 18 +
      threeShellFreqRe 19 +
      threeShellFreqRe 20 +
      threeShellFreqRe 21 +
      threeShellFreqRe 22 +
      threeShellFreqRe 23 +
      threeShellFreqRe 24 +
      threeShellFreqRe 25 +
      threeShellFreqRe 26 +
      threeShellFreqRe 27 +
      threeShellFreqRe 28 +
      threeShellFreqRe 29 +
      threeShellFreqRe 30 +
      threeShellFreqRe 31 +
      threeShellFreqRe 32 +
      threeShellFreqRe 33 +
      threeShellFreqRe 34 +
      threeShellFreqRe 35 +
      threeShellFreqRe 36 +
      threeShellFreqRe 37 +
      threeShellFreqRe 38 +
      threeShellFreqRe 39 := by
    simp only [Finset.sum_Ico_succ_top (by omega : 0 ≤ _), Finset.Ico_self, Finset.sum_empty, zero_add]
    ring
  rw [hsum]
  have h0 := freq_0_mem; unfold IBox2.mem at h0
  have h1 := freq_1_mem; unfold IBox2.mem at h1
  have h2 := freq_2_mem; unfold IBox2.mem at h2
  have h3 := freq_3_mem; unfold IBox2.mem at h3
  have h4 := freq_4_mem; unfold IBox2.mem at h4
  have h5 := freq_5_mem; unfold IBox2.mem at h5
  have h6 := freq_6_mem; unfold IBox2.mem at h6
  have h7 := freq_7_mem; unfold IBox2.mem at h7
  have h8 := freq_8_mem; unfold IBox2.mem at h8
  have h9 := freq_9_mem; unfold IBox2.mem at h9
  have h10 := freq_10_mem; unfold IBox2.mem at h10
  have h11 := freq_11_mem; unfold IBox2.mem at h11
  have h12 := freq_12_mem; unfold IBox2.mem at h12
  have h13 := freq_13_mem; unfold IBox2.mem at h13
  have h14 := freq_14_mem; unfold IBox2.mem at h14
  have h15 := freq_15_mem; unfold IBox2.mem at h15
  have h16 := freq_16_mem; unfold IBox2.mem at h16
  have h17 := freq_17_mem; unfold IBox2.mem at h17
  have h18 := freq_18_mem; unfold IBox2.mem at h18
  have h19 := freq_19_mem; unfold IBox2.mem at h19
  have h20 := freq_20_mem; unfold IBox2.mem at h20
  have h21 := freq_21_mem; unfold IBox2.mem at h21
  have h22 := freq_22_mem; unfold IBox2.mem at h22
  have h23 := freq_23_mem; unfold IBox2.mem at h23
  have h24 := freq_24_mem; unfold IBox2.mem at h24
  have h25 := freq_25_mem; unfold IBox2.mem at h25
  have h26 := freq_26_mem; unfold IBox2.mem at h26
  have h27 := freq_27_mem; unfold IBox2.mem at h27
  have h28 := freq_28_mem; unfold IBox2.mem at h28
  have h29 := freq_29_mem; unfold IBox2.mem at h29
  have h30 := freq_30_mem; unfold IBox2.mem at h30
  have h31 := freq_31_mem; unfold IBox2.mem at h31
  have h32 := freq_32_mem; unfold IBox2.mem at h32
  have h33 := freq_33_mem; unfold IBox2.mem at h33
  have h34 := freq_34_mem; unfold IBox2.mem at h34
  have h35 := freq_35_mem; unfold IBox2.mem at h35
  have h36 := freq_36_mem; unfold IBox2.mem at h36
  have h37 := freq_37_mem; unfold IBox2.mem at h37
  have h38 := freq_38_mem; unfold IBox2.mem at h38
  have h39 := freq_39_mem; unfold IBox2.mem at h39
  constructor <;> linarith

end TrialIHCertLo1

end PrimeGap186
