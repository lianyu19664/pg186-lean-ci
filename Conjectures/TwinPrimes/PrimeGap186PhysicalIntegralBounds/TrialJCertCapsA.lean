import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap68225
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap49152
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap46580

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186

theorem capsA_sum_lower : (4598170924289 : ℝ) / (10 : ℝ) ^ 9 ≤
    jCapSum 98264 (normWeight 68225) jWeight68225 +
    jCapSum 98264 (normWeight 49152) jWeight49152 +
    jCapSum 98264 (normWeight 46580) jWeight46580 := by
  have h1 := cap68225_lower
  have h2 := cap49152_lower
  have h3 := cap46580_lower
  linarith

end PrimeGap186PhysicalIntegralBounds
