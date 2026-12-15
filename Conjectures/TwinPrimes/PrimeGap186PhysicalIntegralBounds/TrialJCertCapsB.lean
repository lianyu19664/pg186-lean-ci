import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap44976
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap35419
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap44781
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap35265

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186

theorem capsB_sum_lower : (189104202113 : ℝ) / (10 : ℝ) ^ 9 ≤
    jCapSum 87250 (normWeight 44976) jWeight44976 +
    jCapSum 89915 (normWeightLo 35419) jWeight35419 +
    jCapSum 87195 (normWeight 44781) jWeight44781 +
    jCapSum 89525 (normWeightLo 35265) jWeight35265 := by
  have h1 := cap44976_lower
  have h2 := cap35419_lower
  have h3 := cap44781_lower
  have h4 := cap35265_lower
  linarith

end PrimeGap186PhysicalIntegralBounds
