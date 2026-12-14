import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLoFast

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertLo2

private def loBatch_2 : List (ℕ × IBox2) := [
  (20, ⟨1190122944, 1190122952⟩),
  (21, ⟨-7977372448, -7977372438⟩),
  (22, ⟨-10736196546, -10736196538⟩),
  (23, ⟨-7866573716, -7866573708⟩),
  (24, ⟨-2523097940, -2523097930⟩),
  (25, ⟨1943811320, 1943811326⟩),
  (26, ⟨3698592678, 3698592684⟩),
  (27, ⟨2874368198, 2874368206⟩),
  (28, ⟨870186184, 870186190⟩),
  (29, ⟨-801542482, -801542476⟩),
  (30, ⟨-1359850018, -1359850012⟩),
  (31, ⟨-924151102, -924151096⟩),
  (32, ⟨-127585774, -127585768⟩),
  (33, ⟨426983558, 426983564⟩),
  (34, ⟨504740542, 504740548⟩),
  (35, ⟨243163408, 243163414⟩),
  (36, ⟨-66467590, -66467584⟩),
  (37, ⟨-212841786, -212841780⟩),
  (38, ⟨-166024924, -166024918⟩),
  (39, ⟨-29777616, -29777610⟩)
]

theorem loSum_2_bounds :
    (-21039513110 : ℝ) / (iScale2 : ℝ) ≤ ∑ m ∈ Finset.Ico 20 40, threeShellFreqRe m ∧
    ∑ m ∈ Finset.Ico 20 40, threeShellFreqRe m ≤ (-21039512974 : ℝ) / (iScale2 : ℝ) :=
  sum_Ico_bounds_of_checkFreqBatch (start := 20) (len := 20) (entries := loBatch_2)
    (by decide +kernel) (by decide) (by decide) (by decide)

end TrialIHCertLo2

end PrimeGap186
