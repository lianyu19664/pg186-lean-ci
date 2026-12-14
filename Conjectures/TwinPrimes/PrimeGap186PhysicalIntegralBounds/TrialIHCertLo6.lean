import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLoFast

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertLo6

private def loBatch_6 : List (ℕ × IBox2) := [
  (100, ⟨-818, -812⟩),
  (101, ⟨-244, -238⟩),
  (102, ⟨390, 396⟩),
  (103, ⟨498, 504⟩),
  (104, ⟨126, 132⟩),
  (105, ⟨-262, -256⟩),
  (106, ⟨-310, -304⟩),
  (107, ⟨-68, -62⟩),
  (108, ⟨168, 174⟩),
  (109, ⟨186, 192⟩),
  (110, ⟨24, 30⟩),
  (111, ⟨-118, -112⟩),
  (112, ⟨-118, -112⟩),
  (113, ⟨-14, -8⟩),
  (114, ⟨72, 78⟩),
  (115, ⟨68, 74⟩),
  (116, ⟨-2, 4⟩),
  (117, ⟨-54, -48⟩),
  (118, ⟨-44, -38⟩),
  (119, ⟨0, 6⟩)
]

theorem loSum_6_bounds :
    (-520 : ℝ) / (iScale2 : ℝ) ≤ ∑ m ∈ Finset.Ico 100 120, threeShellFreqRe m ∧
    ∑ m ∈ Finset.Ico 100 120, threeShellFreqRe m ≤ (-400 : ℝ) / (iScale2 : ℝ) :=
  sum_Ico_bounds_of_checkFreqBatch (start := 100) (len := 20) (entries := loBatch_6)
    (by decide +kernel) (by decide) (by decide) (by decide)

end TrialIHCertLo6

end PrimeGap186
