import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLoFast

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertLo5

private def loBatch_5 : List (ℕ × IBox2) := [
  (80, ⟨10838, 10844⟩),
  (81, ⟨-11796, -11790⟩),
  (82, ⟨-17554, -17548⟩),
  (83, ⟨-6600, -6594⟩),
  (84, ⟨6728, 6734⟩),
  (85, ⟨10308, 10314⟩),
  (86, ⟨3946, 3952⟩),
  (87, ⟨-3956, -3950⟩),
  (88, ⟨-6116, -6110⟩),
  (89, ⟨-2334, -2328⟩),
  (90, ⟨2380, 2386⟩),
  (91, ⟨3652, 3658⟩),
  (92, ⟨1356, 1362⟩),
  (93, ⟨-1478, -1472⟩),
  (94, ⟨-2204, -2198⟩),
  (95, ⟨-784, -778⟩),
  (96, ⟨928, 934⟩),
  (97, ⟨1332, 1338⟩),
  (98, ⟨436, 442⟩),
  (99, ⟨-602, -596⟩)
]

theorem loSum_5_bounds :
    (-11520 : ℝ) / (iScale2 : ℝ) ≤ ∑ m ∈ Finset.Ico 80 100, threeShellFreqRe m ∧
    ∑ m ∈ Finset.Ico 80 100, threeShellFreqRe m ≤ (-11400 : ℝ) / (iScale2 : ℝ) :=
  sum_Ico_bounds_of_checkFreqBatch (start := 80) (len := 20) (entries := loBatch_5)
    (by decide +kernel) (by decide) (by decide) (by decide)

end TrialIHCertLo5

end PrimeGap186
