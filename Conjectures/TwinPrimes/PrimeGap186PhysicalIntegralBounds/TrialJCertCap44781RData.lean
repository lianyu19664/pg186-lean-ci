import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap44781RDataA
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap44781RDataB

set_option Elab.async false

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186

structure Cap44781RBlk where
  a : ℕ
  b : ℕ
  rc : ℕ
  W : ℕ
  mid : ℕ
  sh0 : ℕ × ℕ × ℕ × ℕ
  sh1 : ℕ × ℕ × ℕ × ℕ
  sh2 : ℕ × ℕ × ℕ × ℕ
  lo : ℤ

def cap44781RBlkDef : Cap44781RBlk := ⟨0, 0, 0, 1, 0, (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), 0⟩

def cap44781RBlks_0 : List Cap44781RBlk := [
  ⟨84931, 85094, 85012, 82, 4, (0, 0, 1, 21), (1, 21, 1, 29), (1, 29, 1, 31), 35746303724800000000000000000000000000⟩,
  ⟨85094, 85162, 85128, 34, 4, (0, 0, 1, 20), (1, 20, 1, 29), (1, 29, 1, 31), 14717308966500000000000000000000000000⟩,
  ⟨85162, 85471, 85316, 155, 4, (0, 0, 1, 20), (1, 20, 1, 29), (1, 29, 1, 31), 65419219773800000000000000000000000000⟩,
  ⟨85471, 85552, 85511, 41, 4, (0, 0, 1, 20), (1, 20, 1, 28), (1, 28, 1, 31), 16751238114900000000000000000000000000⟩,
  ⟨85552, 85666, 85609, 57, 4, (0, 0, 1, 19), (1, 19, 1, 28), (1, 28, 1, 31), 23294570811200000000000000000000000000⟩,
  ⟨85666, 85964, 85815, 149, 4, (0, 0, 1, 19), (1, 19, 1, 28), (1, 28, 1, 30), 59332195437500000000000000000000000000⟩,
  ⟨85964, 86335, 86149, 186, 4, (0, 0, 1, 18), (1, 18, 1, 28), (1, 28, 1, 30), 70691913497200000000000000000000000000⟩,
  ⟨86335, 86526, 86430, 96, 4, (0, 0, 1, 17), (1, 17, 1, 28), (1, 28, 1, 30), 35013733856300000000000000000000000000⟩,
  ⟨86526, 86670, 86598, 72, 4, (0, 0, 1, 17), (1, 17, 1, 27), (1, 27, 1, 30), 25775749185100000000000000000000000000⟩,
  ⟨86670, 86965, 86817, 148, 4, (0, 0, 1, 16), (1, 16, 1, 27), (1, 27, 1, 30), 51132677088800000000000000000000000000⟩,
  ⟨86965, 86971, 86968, 3, 4, (0, 0, 1, 16), (1, 16, 1, 27), (1, 27, 1, 29), 1016669607100000000000000000000000000⟩,
  ⟨86971, 87195, 87083, 112, 4, (0, 0, 1, 15), (1, 15, 1, 27), (1, 27, 1, 29), 37290972403100000000000000000000000000⟩
]
def cap44781RBlks : List Cap44781RBlk := cap44781RBlks_0

def cap44781RDataList : List (List (List IBox × ℤ × ℤ)) := [
  cap44781RData_0, cap44781RData_1, cap44781RData_2, cap44781RData_3, cap44781RData_4, cap44781RData_5, cap44781RData_6, cap44781RData_7, cap44781RData_8, cap44781RData_9, cap44781RData_10, cap44781RData_11
]

lemma cap44781RDataList_eq (k : ℕ) (hk : k < 12) :
    let blk := cap44781RBlks.getD k cap44781RBlkDef
    cap44781RDataList.getD k [] = k012PolyBoxDataMR blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2
      blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2
      blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2
      blk.a blk.b blk.rc blk.W 10 := by
  interval_cases k
  · exact cap44781RData_eq_raw_0
  · exact cap44781RData_eq_raw_1
  · exact cap44781RData_eq_raw_2
  · exact cap44781RData_eq_raw_3
  · exact cap44781RData_eq_raw_4
  · exact cap44781RData_eq_raw_5
  · exact cap44781RData_eq_raw_6
  · exact cap44781RData_eq_raw_7
  · exact cap44781RData_eq_raw_8
  · exact cap44781RData_eq_raw_9
  · exact cap44781RData_eq_raw_10
  · exact cap44781RData_eq_raw_11

end PrimeGap186PhysicalIntegralBounds
