import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLoFast

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertLo7

private def loBatch_7 : List (ℕ × IBox2) := [
  (120, ⟨34, 40⟩),
  (121, ⟨22, 28⟩),
  (122, ⟨-8, -2⟩),
  (123, ⟨-26, -20⟩),
  (124, ⟨-18, -12⟩),
  (125, ⟨2, 8⟩),
  (126, ⟨14, 20⟩),
  (127, ⟨6, 12⟩),
  (128, ⟨-10, -4⟩),
  (129, ⟨-16, -10⟩),
  (130, ⟨-6, 0⟩),
  (131, ⟨2, 8⟩),
  (132, ⟨4, 10⟩),
  (133, ⟨0, 6⟩),
  (134, ⟨-8, -2⟩),
  (135, ⟨-10, -4⟩),
  (136, ⟨-4, 2⟩),
  (137, ⟨0, 6⟩),
  (138, ⟨2, 8⟩),
  (139, ⟨-2, 4⟩)
]

theorem loSum_7_bounds :
    (-22 : ℝ) / (iScale2 : ℝ) ≤ ∑ m ∈ Finset.Ico 120 140, threeShellFreqRe m ∧
    ∑ m ∈ Finset.Ico 120 140, threeShellFreqRe m ≤ (98 : ℝ) / (iScale2 : ℝ) :=
  sum_Ico_bounds_of_checkFreqBatch (start := 120) (len := 20) (entries := loBatch_7)
    (by decide +kernel) (by decide) (by decide) (by decide)

end TrialIHCertLo7

end PrimeGap186
