import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLoFast

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertLo1

private def loBatch_1 : List (ℕ × IBox2) := [
  (0, ⟨327744216845, 327744216900⟩),
  (1, ⟨491486094292, 491486094442⟩),
  (2, ⟨155851774438, 155851774580⟩),
  (3, ⟨-76145679028, -76145678896⟩),
  (4, ⟨-106547033118, -106547032976⟩),
  (5, ⟨-32997925362, -32997925250⟩),
  (6, ⟨32814141820, 32814141930⟩),
  (7, ⟨63375658614, 63375658704⟩),
  (8, ⟨76306050568, 76306050642⟩),
  (9, ⟨80620510774, 80620510844⟩),
  (10, ⟨72052024942, 72052024990⟩),
  (11, ⟨50042395498, 50042395534⟩),
  (12, ⟨23838095732, 23838095764⟩),
  (13, ⟨5594100420, 5594100444⟩),
  (14, ⟨1715071690, 1715071710⟩),
  (15, ⟨9733213878, 9733213896⟩),
  (16, ⟨21224205076, 21224205090⟩),
  (17, ⟨27540152476, 27540152492⟩),
  (18, ⟨24533732238, 24533732248⟩),
  (19, ⟨13913499532, 13913499544⟩)
]

theorem loSum_1_bounds :
    (1262694301325 : ℝ) / (iScale2 : ℝ) ≤ ∑ m ∈ Finset.Ico 0 20, threeShellFreqRe m ∧
    ∑ m ∈ Finset.Ico 0 20, threeShellFreqRe m ≤ (1262694302632 : ℝ) / (iScale2 : ℝ) :=
  sum_Ico_bounds_of_checkFreqBatch (start := 0) (len := 20) (entries := loBatch_1)
    (by decide +kernel) (by decide) (by decide) (by decide)

end TrialIHCertLo1

end PrimeGap186
