import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLoFast

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertLo8

private def loBatch_8 : List (ℕ × IBox2) := [
  (140, ⟨-6, 0⟩),
  (141, ⟨-6, 0⟩),
  (142, ⟨-4, 2⟩),
  (143, ⟨0, 6⟩),
  (144, ⟨-2, 4⟩),
  (145, ⟨-2, 4⟩),
  (146, ⟨-6, 0⟩),
  (147, ⟨-4, 2⟩),
  (148, ⟨-4, 2⟩),
  (149, ⟨-2, 4⟩),
  (150, ⟨-2, 4⟩),
  (151, ⟨-2, 4⟩),
  (152, ⟨-4, 2⟩),
  (153, ⟨-4, 2⟩),
  (154, ⟨-4, 2⟩),
  (155, ⟨-2, 4⟩),
  (156, ⟨-2, 4⟩),
  (157, ⟨-4, 2⟩),
  (158, ⟨-2, 4⟩),
  (159, ⟨-4, 2⟩)
]

theorem loSum_8_bounds :
    (-66 : ℝ) / (iScale2 : ℝ) ≤ ∑ m ∈ Finset.Ico 140 160, threeShellFreqRe m ∧
    ∑ m ∈ Finset.Ico 140 160, threeShellFreqRe m ≤ (54 : ℝ) / (iScale2 : ℝ) :=
  sum_Ico_bounds_of_checkFreqBatch (start := 140) (len := 20) (entries := loBatch_8)
    (by decide +kernel) (by decide) (by decide) (by decide)

end TrialIHCertLo8

end PrimeGap186
