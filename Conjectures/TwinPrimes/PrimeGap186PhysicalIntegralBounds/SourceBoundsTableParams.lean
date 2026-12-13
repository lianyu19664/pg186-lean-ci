import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsDiscrete

namespace PrimeGap186

section SourceTableMetadata

/-- Metadata for one row of the 6 physical-source bound tables. -/
structure SourceRowMeta where
  kind : ℕ
  rLo : ℕ
  rHi : ℕ
  theta : ℕ
  targetA : ℕ
  targetB : ℕ
  deriving DecidableEq

def outer0Meta : List SourceRowMeta := [
  ⟨0, 94919, 95638, 189, 11, 10⟩,
  ⟨0, 93607, 95638, 140, 2285, 577⟩,
  ⟨0, 89197, 95638, 120, 11432060, 2670744⟩,
  ⟨0, 89197, 95638, 57, 3056104728, 915663654⟩,
  ⟨0, 89197, 95638, 47, 37877639997, 12045112668⟩,
  ⟨0, 89197, 95638, 40, 300901046806, 102336788484⟩,
  ⟨0, 89197, 95638, 33, 2682803914309, 980771899210⟩,
  ⟨0, 89197, 95638, 30, 3338737765461, 1286194297547⟩,
  ⟨0, 89197, 95638, 28, 7260461043003, 2875471614189⟩,
  ⟨0, 89197, 95638, 27, 1211995036896, 489032601185⟩,
  ⟨1, 89197, 95638, 0, 8286469691008, 3147682021553⟩,
  ⟨1, 89197, 95638, 0, 4616001082128, 1627937050440⟩,
  ⟨1, 89197, 95638, 0, 2353287968619, 775291485464⟩,
  ⟨1, 89197, 95638, 0, 1146587714775, 350863740368⟩,
  ⟨1, 89197, 95638, 0, 529511465762, 149562603056⟩,
  ⟨1, 89197, 95638, 0, 229315416929, 59379253693⟩,
  ⟨2, 89197, 95638, 0, 631278927, 133008010⟩
]

def outer1Meta : List SourceRowMeta := [
  ⟨0, 98259, 98263, 104124, 27, 1426⟩,
  ⟨0, 98256, 98263, 52062, 1, 821⟩,
  ⟨0, 98241, 98263, 26031, 1, 1392⟩,
  ⟨0, 98226, 98263, 13016, 1, 1765⟩,
  ⟨0, 98166, 98263, 6508, 1, 3334⟩,
  ⟨0, 98106, 98263, 3254, 1, 5753⟩,
  ⟨0, 98011, 98263, 1627, 1, 10303⟩,
  ⟨0, 97614, 98263, 814, 1, 18815⟩,
  ⟨0, 97614, 98263, 700, 1, 2089⟩,
  ⟨0, 96994, 98263, 467, 1, 11427⟩,
  ⟨0, 96599, 98263, 312, 16, 16011⟩,
  ⟨0, 95599, 98263, 208, 14362, 24579⟩,
  ⟨0, 95599, 98263, 140, 7065761, 1054524⟩,
  ⟨0, 95599, 98263, 117, 17914115, 2503735⟩,
  ⟨0, 95599, 98263, 98, 260216687, 37159538⟩,
  ⟨0, 95599, 98263, 82, 3305952377, 490372043⟩,
  ⟨0, 95599, 98263, 68, 38054077523, 5937779759⟩,
  ⟨0, 95599, 98263, 57, 352112119115, 57993623042⟩,
  ⟨0, 95599, 98263, 47, 3006707964277, 529135146833⟩,
  ⟨0, 95599, 98263, 40, 19352692647427, 3611707956032⟩,
  ⟨0, 95599, 98263, 37, 14498518468563, 2872865686933⟩,
  ⟨0, 95599, 98263, 34, 28197429960534, 5897287451435⟩,
  ⟨1, 95599, 98263, 0, 57148020076132, 15810035599715⟩,
  ⟨1, 95599, 98263, 0, 69886316496332, 18805329967080⟩,
  ⟨1, 95599, 98263, 0, 69366993102523, 18409874222209⟩,
  ⟨1, 95599, 98263, 0, 62684551010344, 16455348517458⟩,
  ⟨1, 95599, 98263, 0, 53862830801099, 13997130877252⟩,
  ⟨1, 95599, 98263, 0, 44981355032435, 11577030541299⟩,
  ⟨1, 95599, 98263, 0, 36911787941323, 9411611503675⟩,
  ⟨1, 95599, 98263, 0, 29975466544992, 7572139370727⟩,
  ⟨1, 95599, 98263, 0, 50573740961589, 12808689167903⟩,
  ⟨1, 95599, 98263, 0, 32438336646873, 8046407139897⟩,
  ⟨1, 95599, 98263, 0, 20308616081603, 4920425453752⟩,
  ⟨1, 95599, 98263, 0, 12358345921158, 2916712121993⟩,
  ⟨2, 95599, 98263, 0, 15056954296612, 2833062492447⟩
]

def inner2Meta : List SourceRowMeta := [
  ⟨0, 84931, 87233, 140, 25777, 0⟩,
  ⟨0, 84931, 87233, 68, 1511410893, 0⟩,
  ⟨0, 84931, 87233, 47, 18120016651, 0⟩,
  ⟨0, 84931, 87233, 33, 903601038105, 0⟩,
  ⟨0, 84931, 87233, 30, 425243194887, 0⟩,
  ⟨1, 84931, 87233, 0, 4871216699917, 0⟩,
  ⟨2, 84931, 87233, 0, 23946432, 0⟩
]

def inner3Meta : List SourceRowMeta := [
  ⟨0, 89431, 89524, 3520, 1, 0⟩,
  ⟨0, 88961, 89524, 700, 3229104, 0⟩,
  ⟨0, 87195, 89524, 208, 29825526, 0⟩,
  ⟨0, 87195, 89524, 82, 77797373079, 0⟩,
  ⟨0, 87195, 89524, 57, 131978724894, 0⟩,
  ⟨0, 87195, 89524, 47, 292684783730, 0⟩,
  ⟨0, 87195, 89524, 37, 5548294545493, 0⟩,
  ⟨1, 87195, 89524, 0, 30283518217418, 0⟩,
  ⟨1, 87195, 89524, 0, 12009121688668, 0⟩,
  ⟨2, 87195, 89524, 0, 686922192553, 0⟩
]

def inner4Meta : List SourceRowMeta := [
  ⟨0, 85162, 87288, 117, 467789, 0⟩,
  ⟨0, 85162, 87288, 68, 381747797, 0⟩,
  ⟨0, 85162, 87288, 57, 386210860, 0⟩,
  ⟨0, 85162, 87288, 40, 99885644276, 0⟩,
  ⟨0, 85162, 87288, 33, 247732013063, 0⟩,
  ⟨0, 85162, 87288, 30, 381057139991, 0⟩,
  ⟨1, 85162, 87288, 0, 266162792752, 0⟩,
  ⟨1, 85162, 87288, 0, 337097314828, 0⟩,
  ⟨1, 85162, 87288, 0, 34427294106, 0⟩,
  ⟨1, 85162, 87288, 0, 36820947233, 0⟩,
  ⟨2, 85162, 87288, 0, 18106118, 0⟩
]

def inner5Meta : List SourceRowMeta := [
  ⟨0, 89910, 89914, 133874, 2, 0⟩,
  ⟨0, 89877, 89914, 16735, 107126908277, 0⟩,
  ⟨0, 89757, 89914, 4184, 1, 0⟩,
  ⟨0, 89265, 89914, 1046, 61, 0⟩,
  ⟨0, 88250, 89914, 400, 137, 0⟩,
  ⟨0, 87250, 89914, 150, 177471603, 0⟩,
  ⟨0, 87250, 89914, 105, 327802576, 0⟩,
  ⟨0, 87250, 89914, 73, 50667881720, 0⟩,
  ⟨0, 87250, 89914, 61, 143104919759, 0⟩,
  ⟨0, 87250, 89914, 51, 1323952422879, 0⟩,
  ⟨0, 87250, 89914, 48, 697854132745, 0⟩,
  ⟨1, 87250, 89914, 0, 4234127556194, 0⟩,
  ⟨1, 87250, 89914, 0, 11632061739670, 0⟩,
  ⟨1, 87250, 89914, 0, 3641610451935, 0⟩,
  ⟨1, 87250, 89914, 0, 6136054632765, 0⟩,
  ⟨1, 87250, 89914, 0, 3690866567521, 0⟩,
  ⟨2, 87250, 89914, 0, 737132501820, 0⟩
]

lemma outerOrderTwoBounds_length_eq : outerOrderTwoBounds.length = 17 := rfl
lemma outer0Meta_length_eq : outer0Meta.length = 17 := rfl
lemma outerOrderFiveHalvesBounds_length_eq : outerOrderFiveHalvesBounds.length = 35 := rfl
lemma outer1Meta_length_eq : outer1Meta.length = 35 := rfl
lemma innerBaseOrderTwoBounds_length_eq : innerBaseOrderTwoBounds.length = 7 := rfl
lemma inner2Meta_length_eq : inner2Meta.length = 7 := rfl
lemma innerBaseOrderFiveHalvesBounds_length_eq : innerBaseOrderFiveHalvesBounds.length = 10 := rfl
lemma inner3Meta_length_eq : inner3Meta.length = 10 := rfl
lemma innerEnlargedOrderTwoBounds_length_eq : innerEnlargedOrderTwoBounds.length = 11 := rfl
lemma inner4Meta_length_eq : inner4Meta.length = 11 := rfl
lemma innerEnlargedOrderFiveHalvesBounds_length_eq : innerEnlargedOrderFiveHalvesBounds.length = 17 := rfl
lemma inner5Meta_length_eq : inner5Meta.length = 17 := rfl

lemma outer0Meta_targets_match :
    ∀ j : Fin outerOrderTwoBounds.length,
      (outer0Meta.get ⟨j.val, by rw [outer0Meta_length_eq, ← outerOrderTwoBounds_length_eq]; exact j.isLt⟩).targetA =
        (outerOrderTwoBounds.get j).2.1 ∧
      (outer0Meta.get ⟨j.val, by rw [outer0Meta_length_eq, ← outerOrderTwoBounds_length_eq]; exact j.isLt⟩).targetB =
        (outerOrderTwoBounds.get j).2.2.1 := by
  decide

lemma outer1Meta_targets_match :
    ∀ j : Fin outerOrderFiveHalvesBounds.length,
      (outer1Meta.get ⟨j.val, by rw [outer1Meta_length_eq, ← outerOrderFiveHalvesBounds_length_eq]; exact j.isLt⟩).targetA =
        (outerOrderFiveHalvesBounds.get j).2.1 ∧
      (outer1Meta.get ⟨j.val, by rw [outer1Meta_length_eq, ← outerOrderFiveHalvesBounds_length_eq]; exact j.isLt⟩).targetB =
        (outerOrderFiveHalvesBounds.get j).2.2.1 := by
  decide

lemma inner2Meta_targets_match :
    ∀ j : Fin innerBaseOrderTwoBounds.length,
      (inner2Meta.get ⟨j.val, by rw [inner2Meta_length_eq, ← innerBaseOrderTwoBounds_length_eq]; exact j.isLt⟩).targetA =
        (innerBaseOrderTwoBounds.get j).1 := by
  decide

lemma inner3Meta_targets_match :
    ∀ j : Fin innerBaseOrderFiveHalvesBounds.length,
      (inner3Meta.get ⟨j.val, by rw [inner3Meta_length_eq, ← innerBaseOrderFiveHalvesBounds_length_eq]; exact j.isLt⟩).targetA =
        (innerBaseOrderFiveHalvesBounds.get j).1 := by
  decide

lemma inner4Meta_targets_match :
    ∀ j : Fin innerEnlargedOrderTwoBounds.length,
      (inner4Meta.get ⟨j.val, by rw [inner4Meta_length_eq, ← innerEnlargedOrderTwoBounds_length_eq]; exact j.isLt⟩).targetA =
        (innerEnlargedOrderTwoBounds.get j).1 := by
  decide

lemma inner5Meta_targets_match :
    ∀ j : Fin innerEnlargedOrderFiveHalvesBounds.length,
      (inner5Meta.get ⟨j.val, by rw [inner5Meta_length_eq, ← innerEnlargedOrderFiveHalvesBounds_length_eq]; exact j.isLt⟩).targetA =
        (innerEnlargedOrderFiveHalvesBounds.get j).1 := by
  decide

lemma outer0Meta_rLo_ge : ∀ m ∈ outer0Meta, 89197 ≤ m.rLo := by
  decide

lemma outer1Meta_rLo_ge : ∀ m ∈ outer1Meta, 95599 ≤ m.rLo := by
  decide

lemma inner2Meta_rLo_ge : ∀ m ∈ inner2Meta, 84931 ≤ m.rLo := by
  decide

lemma inner3Meta_rLo_ge : ∀ m ∈ inner3Meta, 87195 ≤ m.rLo := by
  decide

lemma inner4Meta_rLo_ge : ∀ m ∈ inner4Meta, 85162 ≤ m.rLo := by
  decide

lemma inner5Meta_rLo_ge : ∀ m ∈ inner5Meta, 87250 ≤ m.rLo := by
  decide

end SourceTableMetadata

end PrimeGap186
