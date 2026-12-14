import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLoFast

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertLo12

private def loBatch_12 : List (ℕ × IBox2) := [
  (220, ⟨-6, 2⟩),
  (221, ⟨-6, 4⟩),
  (222, ⟨-4, 6⟩),
  (223, ⟨-2, 6⟩),
  (224, ⟨-4, 4⟩),
  (225, ⟨-6, 4⟩),
  (226, ⟨-6, 2⟩),
  (227, ⟨-4, 4⟩),
  (228, ⟨-4, 6⟩),
  (229, ⟨-4, 6⟩),
  (230, ⟨-4, 4⟩),
  (231, ⟨-6, 4⟩),
  (232, ⟨-6, 4⟩),
  (233, ⟨-4, 4⟩),
  (234, ⟨-4, 6⟩),
  (235, ⟨-4, 6⟩),
  (236, ⟨-6, 4⟩),
  (237, ⟨-6, 6⟩),
  (238, ⟨-6, 4⟩),
  (239, ⟨-6, 6⟩)
]

theorem loSum_12_bounds :
    (-98 : ℝ) / (iScale2 : ℝ) ≤ ∑ m ∈ Finset.Ico 220 240, threeShellFreqRe m ∧
    ∑ m ∈ Finset.Ico 220 240, threeShellFreqRe m ≤ (92 : ℝ) / (iScale2 : ℝ) :=
  sum_Ico_bounds_of_checkFreqBatch (start := 220) (len := 20) (entries := loBatch_12)
    (by decide +kernel) (by decide) (by decide) (by decide)

end TrialIHCertLo12

end PrimeGap186
