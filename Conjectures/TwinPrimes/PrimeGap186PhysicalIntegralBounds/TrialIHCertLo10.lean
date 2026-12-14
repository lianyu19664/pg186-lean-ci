import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLoFast

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertLo10

private def loBatch_10 : List (ℕ × IBox2) := [
  (180, ⟨-6, 0⟩),
  (181, ⟨-6, 2⟩),
  (182, ⟨-2, 4⟩),
  (183, ⟨0, 6⟩),
  (184, ⟨0, 6⟩),
  (185, ⟨-4, 2⟩),
  (186, ⟨-6, 0⟩),
  (187, ⟨-6, 0⟩),
  (188, ⟨-2, 4⟩),
  (189, ⟨0, 6⟩),
  (190, ⟨0, 6⟩),
  (191, ⟨-6, 0⟩),
  (192, ⟨-6, 0⟩),
  (193, ⟨-6, 0⟩),
  (194, ⟨0, 6⟩),
  (195, ⟨0, 6⟩),
  (196, ⟨-2, 4⟩),
  (197, ⟨-6, 0⟩),
  (198, ⟨-6, 0⟩),
  (199, ⟨-4, 2⟩)
]

theorem loSum_10_bounds :
    (-68 : ℝ) / (iScale2 : ℝ) ≤ ∑ m ∈ Finset.Ico 180 200, threeShellFreqRe m ∧
    ∑ m ∈ Finset.Ico 180 200, threeShellFreqRe m ≤ (54 : ℝ) / (iScale2 : ℝ) :=
  sum_Ico_bounds_of_checkFreqBatch (start := 180) (len := 20) (entries := loBatch_10)
    (by decide +kernel) (by decide) (by decide) (by decide)

end TrialIHCertLo10

end PrimeGap186
