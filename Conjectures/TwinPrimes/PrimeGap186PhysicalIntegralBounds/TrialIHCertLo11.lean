import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLoFast

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertLo11

private def loBatch_11 : List (ℕ × IBox2) := [
  (200, ⟨-2, 6⟩),
  (201, ⟨0, 6⟩),
  (202, ⟨-4, 2⟩),
  (203, ⟨-6, 2⟩),
  (204, ⟨-6, 0⟩),
  (205, ⟨-2, 4⟩),
  (206, ⟨-2, 6⟩),
  (207, ⟨0, 6⟩),
  (208, ⟨-4, 2⟩),
  (209, ⟨-6, 2⟩),
  (210, ⟨-4, 4⟩),
  (211, ⟨-2, 6⟩),
  (212, ⟨-2, 6⟩),
  (213, ⟨-4, 4⟩),
  (214, ⟨-6, 2⟩),
  (215, ⟨-6, 2⟩),
  (216, ⟨-4, 4⟩),
  (217, ⟨-2, 6⟩),
  (218, ⟨-2, 6⟩),
  (219, ⟨-4, 4⟩)
]

theorem loSum_11_bounds :
    (-68 : ℝ) / (iScale2 : ℝ) ≤ ∑ m ∈ Finset.Ico 200 220, threeShellFreqRe m ∧
    ∑ m ∈ Finset.Ico 200 220, threeShellFreqRe m ≤ (80 : ℝ) / (iScale2 : ℝ) :=
  sum_Ico_bounds_of_checkFreqBatch (start := 200) (len := 20) (entries := loBatch_11)
    (by decide +kernel) (by decide) (by decide) (by decide)

end TrialIHCertLo11

end PrimeGap186
