import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLoFast

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertLo4

private def loBatch_4 : List (ℕ × IBox2) := [
  (60, ⟨1121530, 1121536⟩),
  (61, ⟨838604, 838610⟩),
  (62, ⟨-5546, -5540⟩),
  (63, ⟨-561682, -561676⟩),
  (64, ⟨-487508, -487502⟩),
  (65, ⟨-50210, -50204⟩),
  (66, ⟨282846, 282852⟩),
  (67, ⟨279454, 279460⟩),
  (68, ⟨51736, 51742⟩),
  (69, ⟨-144022, -144016⟩),
  (70, ⟨-159418, -159412⟩),
  (71, ⟨-39592, -39586⟩),
  (72, ⟨74498, 74504⟩),
  (73, ⟨91012, 91018⟩),
  (74, ⟨27030, 27036⟩),
  (75, ⟨-39326, -39320⟩),
  (76, ⟨-52204, -52198⟩),
  (77, ⟨-17420, -17414⟩),
  (78, ⟨21250, 21256⟩),
  (79, ⟨30140, 30146⟩)
]

theorem loSum_4_bounds :
    (1261172 : ℝ) / (iScale2 : ℝ) ≤ ∑ m ∈ Finset.Ico 60 80, threeShellFreqRe m ∧
    ∑ m ∈ Finset.Ico 60 80, threeShellFreqRe m ≤ (1261292 : ℝ) / (iScale2 : ℝ) :=
  sum_Ico_bounds_of_checkFreqBatch (start := 60) (len := 20) (entries := loBatch_4)
    (by decide +kernel) (by decide) (by decide) (by decide)

end TrialIHCertLo4

end PrimeGap186
