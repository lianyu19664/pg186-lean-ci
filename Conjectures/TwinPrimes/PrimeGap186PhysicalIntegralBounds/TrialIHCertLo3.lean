import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLoFast

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertLo3

private def loBatch_3 : List (ℕ × IBox2) := [
  (40, ⟨73433846, 73433852⟩),
  (41, ⟨88255934, 88255940⟩),
  (42, ⟨38123228, 38123234⟩),
  (43, ⟨-18883714, -18883708⟩),
  (44, ⟨-41426362, -41426356⟩),
  (45, ⟨-26797598, -26797592⟩),
  (46, ⟨1134460, 1134466⟩),
  (47, ⟨17917760, 17917766⟩),
  (48, ⟨15754206, 15754212⟩),
  (49, ⟨3061712, 3061718⟩),
  (50, ⟨-7232420, -7232414⟩),
  (51, ⟨-8524940, -8524934⟩),
  (52, ⟨-3081854, -3081848⟩),
  (53, ⟨2701444, 2701450⟩),
  (54, ⟨4416668, 4416674⟩),
  (55, ⟨2208818, 2208824⟩),
  (56, ⟨-895456, -895450⟩),
  (57, ⟨-2236776, -2236770⟩),
  (58, ⟨-1400940, -1400934⟩),
  (59, ⟨226302, 226308⟩)
]

theorem loSum_3_bounds :
    (136754318 : ℝ) / (iScale2 : ℝ) ≤ ∑ m ∈ Finset.Ico 40 60, threeShellFreqRe m ∧
    ∑ m ∈ Finset.Ico 40 60, threeShellFreqRe m ≤ (136754438 : ℝ) / (iScale2 : ℝ) :=
  sum_Ico_bounds_of_checkFreqBatch (start := 40) (len := 20) (entries := loBatch_3)
    (by decide +kernel) (by decide) (by decide) (by decide)

end TrialIHCertLo3

end PrimeGap186
