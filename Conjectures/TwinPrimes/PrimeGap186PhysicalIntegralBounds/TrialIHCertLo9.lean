import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLoFast

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertLo9

private def loBatch_9 : List (ℕ × IBox2) := [
  (160, ⟨-2, 4⟩),
  (161, ⟨-4, 2⟩),
  (162, ⟨-2, 4⟩),
  (163, ⟨-4, 2⟩),
  (164, ⟨-2, 4⟩),
  (165, ⟨-2, 4⟩),
  (166, ⟨-2, 4⟩),
  (167, ⟨-4, 2⟩),
  (168, ⟨-4, 2⟩),
  (169, ⟨-4, 2⟩),
  (170, ⟨-2, 4⟩),
  (171, ⟨-2, 4⟩),
  (172, ⟨-2, 4⟩),
  (173, ⟨-4, 2⟩),
  (174, ⟨-4, 2⟩),
  (175, ⟨-4, 2⟩),
  (176, ⟨-2, 4⟩),
  (177, ⟨0, 6⟩),
  (178, ⟨-2, 4⟩),
  (179, ⟨-4, 2⟩)
]

theorem loSum_9_bounds :
    (-56 : ℝ) / (iScale2 : ℝ) ≤ ∑ m ∈ Finset.Ico 160 180, threeShellFreqRe m ∧
    ∑ m ∈ Finset.Ico 160 180, threeShellFreqRe m ≤ (64 : ℝ) / (iScale2 : ℝ) :=
  sum_Ico_bounds_of_checkFreqBatch (start := 160) (len := 20) (entries := loBatch_9)
    (by decide +kernel) (by decide) (by decide) (by decide)

end TrialIHCertLo9

end PrimeGap186
