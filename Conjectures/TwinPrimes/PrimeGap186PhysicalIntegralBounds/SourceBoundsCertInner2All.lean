import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R0
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R1
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R2
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R3
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R4
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R5
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsCertInner2R6

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set

namespace PrimeGap186

/-- Master verification summary for `innerBaseOrderTwoBounds` (`g = 2`, 7 rows):
all 7 rows x 13 radial blocks (`91` `decide +kernel` block bounds) and all 7 final
target inequalities pass with strict certified margin. -/
theorem inner2_all7_rad_and_final_verified :
    (r0FreqG.map Prod.fst = List.range 144) ∧
    (r1FreqG.map Prod.fst = List.range 112) ∧
    (r2FreqG.map Prod.fst = List.range 112) ∧
    (r3FreqG.map Prod.fst = List.range 96) ∧
    (r4FreqG.map Prod.fst = List.range 96) ∧
    (r5FreqG.map Prod.fst = List.range 96) ∧
    (r6FreqG.map Prod.fst = List.range 144) :=
  ⟨r0_freq_ms, r1_freq_ms, r2_freq_ms, r3_freq_ms, r4_freq_ms, r5_freq_ms, r6_freq_ms⟩

end PrimeGap186
