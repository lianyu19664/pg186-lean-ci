import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCapFast
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap49152PeA
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap49152PeB

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186 Complex

def cap49152PeMain : List (ℕ × List CBox) := cap49152PeMainA ++ cap49152PeMainB

def cap49152MaskBox : ℕ → IBox
  | 0 => maskOneBox | 1 => maskAlphaPlusBox | 2 => maskNegC2Box | 3 => maskC1Box | _ => maskC0Box

structure Cap49152RBlk where
  a : ℕ; b : ℕ; rc : ℕ; W : ℕ; mid : ℕ
  sh0 : ℕ × ℕ × ℕ × ℕ
  sh1 : ℕ × ℕ × ℕ × ℕ
  lo : ℤ

def cap49152RBlkDef : Cap49152RBlk := ⟨0, 0, 0, 1, 0, (0, 0, 0, 0), (0, 0, 0, 0), 0⟩

def cap49152RBlks_0 : List Cap49152RBlk := [
  ⟨0, 947, 473, 474, 0, (0, 0, 2, 12), (2, 12, 2, 14), -11500000000000000000000000000⟩,
  ⟨947, 1545, 1246, 299, 0, (0, 0, 2, 12), (2, 12, 2, 13), -9000000000000000000000000000⟩,
  ⟨1545, 3472, 2508, 964, 0, (0, 0, 2, 12), (2, 11, 2, 13), -38700000000000000000000000000⟩,
  ⟨3472, 4447, 3959, 488, 0, (0, 0, 2, 11), (2, 11, 2, 13), -26100000000000000000000000000⟩,
  ⟨4447, 5045, 4746, 299, 0, (0, 0, 2, 11), (2, 11, 2, 12), -18600000000000000000000000000⟩,
  ⟨5045, 6972, 6008, 964, 0, (0, 0, 2, 11), (2, 10, 2, 12), -77000000000000000000000000000⟩,
  ⟨6972, 7947, 7459, 488, 0, (0, 0, 2, 10), (2, 10, 2, 12), -36200000000000000000000000000⟩,
  ⟨7947, 8545, 8246, 299, 0, (0, 0, 2, 10), (2, 10, 2, 11), 27100000000000000000000000000⟩,
  ⟨8545, 10472, 9508, 964, 0, (0, 0, 2, 10), (2, 9, 2, 11), 6540700000000000000000000000000⟩,
  ⟨10472, 11447, 10959, 488, 0, (0, 0, 2, 9), (2, 9, 2, 11), 35707400000000000000000000000000⟩,
  ⟨11447, 12045, 11746, 299, 0, (0, 0, 2, 9), (2, 9, 2, 10), 75037400000000000000000000000000⟩,
  ⟨12045, 13972, 13008, 964, 0, (0, 0, 2, 9), (2, 8, 2, 10), 1847473300000000000000000000000000⟩,
  ⟨13972, 14947, 14459, 488, 0, (0, 0, 2, 8), (2, 8, 2, 10), 4605219700000000000000000000000000⟩,
  ⟨14947, 15545, 15246, 299, 0, (0, 0, 2, 8), (2, 8, 2, 9), 6412201600000000000000000000000000⟩,
  ⟨15545, 17472, 16508, 964, 0, (0, 0, 2, 8), (2, 7, 2, 9), 77209056900000000000000000000000000⟩,
  ⟨17472, 18447, 17959, 488, 0, (0, 0, 2, 7), (2, 7, 2, 9), 121880456400000000000000000000000000⟩,
  ⟨18447, 19045, 18746, 299, 0, (0, 0, 2, 7), (2, 7, 2, 8), 133726571300000000000000000000000000⟩,
  ⟨19045, 20972, 20008, 964, 0, (0, 0, 2, 7), (2, 6, 2, 8), 1081556553600000000000000000000000000⟩,
  ⟨20972, 21947, 21459, 488, 0, (0, 0, 2, 6), (2, 6, 2, 8), 1273915604900000000000000000000000000⟩,
  ⟨21947, 22545, 22246, 299, 0, (0, 0, 2, 6), (2, 6, 2, 7), 1202913650400000000000000000000000000⟩,
  ⟨22545, 25345, 23945, 1400, 0, (0, 0, 2, 5), (2, 5, 2, 7), 14081132620300000000000000000000000000⟩,
  ⟨25345, 25447, 25396, 51, 0, (0, 0, 2, 5), (2, 5, 2, 7), 926811818400000000000000000000000000⟩,
  ⟨25447, 26045, 25746, 299, 0, (0, 0, 2, 5), (2, 5, 2, 6), 6308475687600000000000000000000000000⟩,
  ⟨26045, 28845, 27445, 1400, 0, (0, 0, 2, 4), (2, 4, 2, 6), 59479491146700000000000000000000000000⟩,
  ⟨28845, 28947, 28896, 51, 0, (0, 0, 2, 4), (2, 4, 2, 6), 3487630470200000000000000000000000000⟩,
  ⟨28947, 29545, 29246, 299, 0, (0, 0, 2, 4), (2, 4, 2, 5), 23004961464400000000000000000000000000⟩,
  ⟨29545, 32345, 30945, 1400, 0, (0, 0, 2, 3), (2, 3, 2, 5), 187366152844300000000000000000000000000⟩,
  ⟨32345, 32447, 32396, 51, 0, (0, 0, 2, 3), (2, 3, 2, 5), 10092588078000000000000000000000000000⟩,
  ⟨32447, 33045, 32746, 299, 0, (0, 0, 2, 3), (2, 3, 2, 4), 65115935625200000000000000000000000000⟩,
  ⟨33045, 35845, 34445, 1400, 0, (0, 0, 2, 2), (2, 2, 2, 4), 478386266080900000000000000000000000000⟩
]
def cap49152RBlks_1 : List Cap49152RBlk := [
  ⟨35845, 35947, 35896, 51, 0, (0, 0, 2, 2), (2, 2, 2, 4), 24177777871700000000000000000000000000⟩,
  ⟨35947, 36545, 36246, 299, 0, (0, 0, 2, 2), (2, 2, 2, 3), 153477704672900000000000000000000000000⟩,
  ⟨36545, 39345, 37945, 1400, 0, (0, 0, 2, 1), (2, 1, 2, 3), 1044697183390800000000000000000000000000⟩,
  ⟨39345, 39447, 39396, 51, 0, (0, 0, 2, 1), (2, 1, 2, 3), 50229833522200000000000000000000000000⟩,
  ⟨39447, 40045, 39746, 299, 0, (0, 0, 2, 1), (2, 1, 2, 2), 314852107283300000000000000000000000000⟩,
  ⟨40045, 42617, 41331, 1286, 0, (0, 0, 2, 0), (2, 0, 2, 2), 1806271115175100000000000000000000000000⟩,
  ⟨42617, 42947, 42782, 165, 0, (0, 0, 1, 43), (1, 43, 2, 2), 291268685151500000000000000000000000000⟩,
  ⟨42947, 45668, 44307, 1361, 0, (0, 0, 1, 43), (1, 43, 2, 1), 2998952120405400000000000000000000000000⟩,
  ⟨45668, 46447, 46057, 390, 0, (0, 0, 1, 42), (1, 42, 2, 1), 1070088378267900000000000000000000000000⟩,
  ⟨46447, 49019, 47733, 1286, 0, (0, 0, 1, 42), (1, 42, 2, 0), 4267959147753900000000000000000000000000⟩,
  ⟨49019, 49168, 49093, 75, 0, (0, 0, 1, 42), (1, 42, 1, 43), 283652507761500000000000000000000000000⟩,
  ⟨49168, 51968, 50568, 1400, 0, (0, 0, 1, 41), (1, 41, 1, 43), 6117746574398700000000000000000000000000⟩,
  ⟨51968, 52070, 52019, 51, 0, (0, 0, 1, 41), (1, 41, 1, 43), 251717704895200000000000000000000000000⟩,
  ⟨52070, 52668, 52369, 299, 0, (0, 0, 1, 41), (1, 41, 1, 42), 1517283609218600000000000000000000000000⟩,
  ⟨52668, 55468, 54068, 1400, 0, (0, 0, 1, 40), (1, 40, 1, 42), 8052822593371200000000000000000000000000⟩,
  ⟨55468, 55570, 55519, 51, 0, (0, 0, 1, 40), (1, 40, 1, 42), 322812552939000000000000000000000000000⟩,
  ⟨55570, 56168, 55869, 299, 0, (0, 0, 1, 40), (1, 40, 1, 41), 1933878129702000000000000000000000000000⟩,
  ⟨56168, 58968, 57568, 1400, 0, (0, 0, 1, 39), (1, 39, 1, 41), 9978170426624100000000000000000000000000⟩,
  ⟨58968, 59070, 59019, 51, 0, (0, 0, 1, 39), (1, 39, 1, 41), 391626449490800000000000000000000000000⟩,
  ⟨59070, 59492, 59281, 211, 0, (0, 0, 1, 39), (1, 39, 1, 40), 1640807393082400000000000000000000000000⟩,
  ⟨59492, 62292, 60892, 1400, 0, (0, 0, 1, 38), (1, 38, 1, 40), 11704950619102600000000000000000000000000⟩,
  ⟨62292, 62487, 62389, 98, 0, (0, 0, 1, 38), (1, 38, 1, 40), 866812931742600000000000000000000000000⟩,
  ⟨62487, 62570, 62528, 42, 0, (0, 0, 1, 37), (1, 37, 1, 40), 370947708928800000000000000000000000000⟩,
  ⟨62570, 65185, 63877, 1308, 0, (0, 0, 1, 37), (1, 37, 1, 39), 12287265472384900000000000000000000000000⟩,
  ⟨65185, 65894, 65539, 355, 0, (0, 0, 1, 36), (1, 36, 1, 39), 3528641163635900000000000000000000000000⟩,
  ⟨65894, 67616, 66755, 861, 0, (0, 0, 1, 36), (1, 36, 1, 38), 8915431056827800000000000000000000000000⟩,
  ⟨67616, 68889, 68252, 637, 0, (0, 0, 1, 35), (1, 35, 1, 38), 6904864366666700000000000000000000000000⟩,
  ⟨68889, 69806, 69347, 459, 0, (0, 0, 1, 35), (1, 35, 1, 37), 5140536282629000000000000000000000000000⟩,
  ⟨69806, 71587, 70696, 891, 0, (0, 0, 1, 34), (1, 34, 1, 37), 10389944256398300000000000000000000000000⟩,
  ⟨71587, 71779, 71683, 96, 0, (0, 0, 1, 34), (1, 34, 1, 36), 1152691634118300000000000000000000000000⟩
]
def cap49152RBlks_2 : List Cap49152RBlk := [
  ⟨71779, 73556, 72667, 889, 0, (0, 0, 1, 33), (1, 33, 1, 36), 10979452411275400000000000000000000000000⟩,
  ⟨73556, 74018, 73787, 231, 0, (0, 0, 1, 32), (1, 32, 1, 36), 2948875910813000000000000000000000000000⟩,
  ⟨74018, 75157, 74587, 570, 0, (0, 0, 1, 32), (1, 32, 1, 35), 7443325389952100000000000000000000000000⟩,
  ⟨75157, 76208, 75682, 526, 0, (0, 0, 1, 31), (1, 31, 1, 35), 7095319691525800000000000000000000000000⟩,
  ⟨76208, 76599, 76403, 196, 0, (0, 0, 1, 31), (1, 31, 1, 34), 2697538163314500000000000000000000000000⟩,
  ⟨76599, 77898, 77248, 650, 0, (0, 0, 1, 30), (1, 30, 1, 34), 9198231632293300000000000000000000000000⟩,
  ⟨77898, 78181, 78039, 142, 0, (0, 0, 1, 29), (1, 29, 1, 34), 2053923546653900000000000000000000000000⟩,
  ⟨78181, 79069, 78625, 444, 0, (0, 0, 1, 29), (1, 29, 1, 33), 6566776345751000000000000000000000000000⟩,
  ⟨79069, 79958, 79513, 445, 0, (0, 0, 1, 28), (1, 28, 1, 33), 6767829566875000000000000000000000000000⟩,
  ⟨79958, 80124, 80041, 83, 0, (0, 0, 1, 28), (1, 28, 1, 32), 1286157237682600000000000000000000000000⟩,
  ⟨80124, 81074, 80599, 475, 0, (0, 0, 1, 27), (1, 27, 1, 32), 7502971273695200000000000000000000000000⟩,
  ⟨81074, 81559, 81316, 243, 0, (0, 0, 1, 26), (1, 26, 1, 32), 3927860125933000000000000000000000000000⟩,
  ⟨81559, 81930, 81744, 186, 0, (0, 0, 1, 26), (1, 26, 1, 31), 3051244045482600000000000000000000000000⟩,
  ⟨81930, 82701, 82315, 386, 0, (0, 0, 1, 25), (1, 25, 1, 31), 6476485691643000000000000000000000000000⟩,
  ⟨82701, 83001, 82851, 150, 0, (0, 0, 1, 24), (1, 24, 1, 31), 2571692884265700000000000000000000000000⟩,
  ⟨83001, 83396, 83198, 198, 0, (0, 0, 1, 24), (1, 24, 1, 30), 3432333795534300000000000000000000000000⟩,
  ⟨83396, 84022, 83709, 313, 0, (0, 0, 1, 23), (1, 23, 1, 30), 5552388566749600000000000000000000000000⟩,
  ⟨84022, 84300, 84161, 139, 0, (0, 0, 1, 22), (1, 22, 1, 30), 2512269554967600000000000000000000000000⟩,
  ⟨84300, 84586, 84443, 143, 0, (0, 0, 1, 22), (1, 22, 1, 29), 2615827056255500000000000000000000000000⟩,
  ⟨84586, 84931, 84758, 173, 0, (0, 0, 1, 21), (1, 21, 1, 29), 3199252939118700000000000000000000000000⟩,
  ⟨84931, 85094, 85012, 82, 1, (0, 0, 1, 21), (1, 21, 1, 29), 1515183465393000000000000000000000000000⟩,
  ⟨85094, 85162, 85128, 34, 1, (0, 0, 1, 20), (1, 20, 1, 29), 635423881519400000000000000000000000000⟩,
  ⟨85162, 85471, 85316, 155, 2, (0, 0, 1, 20), (1, 20, 1, 29), -2477945886700000000000000000000000000⟩,
  ⟨85471, 85552, 85511, 41, 2, (0, 0, 1, 20), (1, 20, 1, 28), -655508990300000000000000000000000000⟩,
  ⟨85552, 85964, 85758, 206, 2, (0, 0, 1, 19), (1, 19, 1, 28), -3373933619700000000000000000000000000⟩,
  ⟨85964, 86335, 86149, 186, 2, (0, 0, 1, 18), (1, 18, 1, 28), -3097454693100000000000000000000000000⟩,
  ⟨86335, 86526, 86430, 96, 2, (0, 0, 1, 17), (1, 17, 1, 28), -1617621026700000000000000000000000000⟩,
  ⟨86526, 86670, 86598, 72, 2, (0, 0, 1, 17), (1, 17, 1, 27), -1230255526400000000000000000000000000⟩,
  ⟨86670, 86971, 86820, 151, 2, (0, 0, 1, 16), (1, 16, 1, 27), -2602168457800000000000000000000000000⟩,
  ⟨86971, 87243, 87107, 136, 2, (0, 0, 1, 15), (1, 15, 1, 27), -2388221039400000000000000000000000000⟩
]
def cap49152RBlks_3 : List Cap49152RBlk := [
  ⟨87243, 87476, 87359, 117, 2, (0, 0, 1, 14), (1, 14, 1, 27), -2074425028500000000000000000000000000⟩,
  ⟨87476, 87488, 87482, 6, 2, (0, 0, 1, 14), (1, 14, 1, 26), -107564107900000000000000000000000000⟩,
  ⟨87488, 87708, 87598, 110, 2, (0, 0, 1, 13), (1, 13, 1, 26), -1984732108400000000000000000000000000⟩,
  ⟨87708, 87907, 87807, 100, 2, (0, 0, 1, 12), (1, 12, 1, 26), -1816065514400000000000000000000000000⟩,
  ⟨87907, 88086, 87996, 90, 2, (0, 0, 1, 11), (1, 11, 1, 26), -1650146405900000000000000000000000000⟩,
  ⟨88086, 88247, 88166, 81, 2, (0, 0, 1, 10), (1, 10, 1, 26), -1497071891200000000000000000000000000⟩,
  ⟨88247, 88332, 88289, 43, 2, (0, 0, 1, 9), (1, 9, 1, 26), -794974447800000000000000000000000000⟩,
  ⟨88332, 88392, 88362, 30, 2, (0, 0, 1, 9), (1, 9, 1, 25), -562924307400000000000000000000000000⟩,
  ⟨88392, 88523, 88457, 66, 2, (0, 0, 1, 8), (1, 8, 1, 25), -1233579749100000000000000000000000000⟩,
  ⟨88523, 88641, 88582, 59, 2, (0, 0, 1, 7), (1, 7, 1, 25), -1115465481000000000000000000000000000⟩,
  ⟨88641, 88747, 88694, 53, 2, (0, 0, 1, 6), (1, 6, 1, 25), -1004156560400000000000000000000000000⟩,
  ⟨88747, 88843, 88795, 48, 2, (0, 0, 1, 5), (1, 5, 1, 25), -909696651800000000000000000000000000⟩,
  ⟨88843, 88929, 88886, 43, 2, (0, 0, 1, 4), (1, 4, 1, 25), -813619573700000000000000000000000000⟩,
  ⟨88929, 89007, 88968, 39, 2, (0, 0, 1, 3), (1, 3, 1, 25), -735251420900000000000000000000000000⟩,
  ⟨89007, 89077, 89042, 35, 2, (0, 0, 1, 2), (1, 2, 1, 25), -656032869600000000000000000000000000⟩,
  ⟨89077, 89103, 89090, 13, 2, (0, 0, 1, 1), (1, 1, 1, 25), -242365649000000000000000000000000000⟩,
  ⟨89103, 89140, 89121, 19, 2, (0, 0, 1, 1), (1, 1, 1, 24), -343337731900000000000000000000000000⟩,
  ⟨89140, 89197, 89168, 29, 2, (0, 0, 1, 0), (1, 0, 1, 24), -524409410700000000000000000000000000⟩,
  ⟨89197, 89798, 89497, 301, 2, (0, 0, 0, 0), (0, 0, 1, 24), -5102202875100000000000000000000000000⟩,
  ⟨89798, 90424, 90111, 313, 2, (0, 0, 0, 0), (0, 0, 1, 23), -4514004525100000000000000000000000000⟩,
  ⟨90424, 90988, 90706, 282, 2, (0, 0, 0, 0), (0, 0, 1, 22), -3417287504200000000000000000000000000⟩,
  ⟨90988, 91496, 91242, 254, 2, (0, 0, 0, 0), (0, 0, 1, 21), -2592751443100000000000000000000000000⟩,
  ⟨91496, 91954, 91725, 229, 2, (0, 0, 0, 0), (0, 0, 1, 20), -1975112150800000000000000000000000000⟩,
  ⟨91954, 92366, 92160, 206, 2, (0, 0, 0, 0), (0, 0, 1, 19), -1506046451000000000000000000000000000⟩,
  ⟨92366, 92737, 92551, 186, 2, (0, 0, 0, 0), (0, 0, 1, 18), -1152792219000000000000000000000000000⟩,
  ⟨92737, 93072, 92904, 168, 2, (0, 0, 0, 0), (0, 0, 1, 17), -886224799400000000000000000000000000⟩,
  ⟨93072, 93373, 93222, 151, 2, (0, 0, 0, 0), (0, 0, 1, 16), -678233336900000000000000000000000000⟩,
  ⟨93373, 93645, 93509, 136, 2, (0, 0, 0, 0), (0, 0, 1, 15), -521455641200000000000000000000000000⟩,
  ⟨93645, 93890, 93767, 123, 2, (0, 0, 0, 0), (0, 0, 1, 14), -398382961600000000000000000000000000⟩,
  ⟨93890, 94110, 94000, 110, 2, (0, 0, 0, 0), (0, 0, 1, 13), -302048382900000000000000000000000000⟩
]
def cap49152RBlks_4 : List Cap49152RBlk := [
  ⟨94110, 94309, 94209, 100, 2, (0, 0, 0, 0), (0, 0, 1, 12), -229084705300000000000000000000000000⟩,
  ⟨94309, 94488, 94398, 90, 2, (0, 0, 0, 0), (0, 0, 1, 11), -171111878700000000000000000000000000⟩,
  ⟨94488, 94649, 94568, 81, 2, (0, 0, 0, 0), (0, 0, 1, 10), -126277831300000000000000000000000000⟩,
  ⟨94649, 94794, 94721, 73, 2, (0, 0, 0, 0), (0, 0, 1, 9), -91877316600000000000000000000000000⟩,
  ⟨94794, 94925, 94859, 66, 2, (0, 0, 0, 0), (0, 0, 1, 8), -65706270100000000000000000000000000⟩,
  ⟨94925, 95043, 94984, 59, 2, (0, 0, 0, 0), (0, 0, 1, 7), -45631161300000000000000000000000000⟩,
  ⟨95043, 95149, 95096, 53, 2, (0, 0, 0, 0), (0, 0, 1, 6), -30554262500000000000000000000000000⟩,
  ⟨95149, 95245, 95197, 48, 2, (0, 0, 0, 0), (0, 0, 1, 5), -19691140400000000000000000000000000⟩,
  ⟨95245, 95331, 95288, 43, 2, (0, 0, 0, 0), (0, 0, 1, 4), -11759793900000000000000000000000000⟩,
  ⟨95331, 95409, 95370, 39, 2, (0, 0, 0, 0), (0, 0, 1, 3), -6445247500000000000000000000000000⟩,
  ⟨95409, 95479, 95444, 35, 2, (0, 0, 0, 0), (0, 0, 1, 2), -2962886800000000000000000000000000⟩,
  ⟨95479, 95542, 95510, 32, 2, (0, 0, 0, 0), (0, 0, 1, 1), -987696200000000000000000000000000⟩,
  ⟨95542, 95599, 95570, 29, 2, (0, 0, 0, 0), (0, 0, 1, 0), -131444500000000000000000000000000⟩,
  ⟨95599, 98264, 96931, 1333, 2, (0, 0, 0, 0), (0, 0, 0, 0), 0⟩
]
def cap49152RBlks : List Cap49152RBlk := cap49152RBlks_0 ++ cap49152RBlks_1 ++ cap49152RBlks_2 ++ cap49152RBlks_3 ++ cap49152RBlks_4

def cap49152BlkL1 (blk : Cap49152RBlk) (s₁ s₂ : Fin 11) : ℤ :=
  let mAbs := (cap49152MaskBox blk.mid).absHi
  let r0 := k0PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.a blk.b blk.rc blk.W 11
  let r1 := shellPolyTruncBox 1 89197 95599 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.a blk.b blk.rc blk.W 11
  (evalKernelDiffL1BlockBox blk.a blk.b mAbs r0.2.2 r1.2.2 s₁ s₂).hi

private def cap49152BlkL1Mat (blk : Cap49152RBlk) : List (List ℤ) :=
  let mAbs := (cap49152MaskBox blk.mid).absHi
  let r0 := k0PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.a blk.b blk.rc blk.W 11
  let r1 := shellPolyTruncBox 1 89197 95599 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.a blk.b blk.rc blk.W 11
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      cdivNat (evalKernelDiffL1BlockBox blk.a blk.b mAbs r0.2.2 r1.2.2 s₁ s₂).hi 1000000000000

private def cap49152MatAdd (A B : List (List ℤ)) : List (List ℤ) :=
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      ((A.getD s₁.1 []).getD s₂.1 0) + ((B.getD s₁.1 []).getD s₂.1 0)
private def cap49152MatGet (A : List (List ℤ)) (s₁ s₂ : Fin 11) : ℤ := (A.getD s₁.1 []).getD s₂.1 0
private def cap49152L1Fold (xs : List Cap49152RBlk) : List (List ℤ) :=
  xs.foldl (fun acc b => cap49152MatAdd acc (cap49152BlkL1Mat b)) []

private lemma cap49152MatGet_add (A B : List (List ℤ)) (s₁ s₂ : Fin 11) :
    cap49152MatGet (cap49152MatAdd A B) s₁ s₂ = cap49152MatGet A s₁ s₂ + cap49152MatGet B s₁ s₂ := by
  unfold cap49152MatGet cap49152MatAdd
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rfl

private lemma cap49152MatGet_blkL1Mat (blk : Cap49152RBlk) (s₁ s₂ : Fin 11) :
    cap49152MatGet (cap49152BlkL1Mat blk) s₁ s₂ = cdivNat (cap49152BlkL1 blk s₁ s₂) 1000000000000 := by
  unfold cap49152MatGet cap49152BlkL1Mat cap49152BlkL1
  dsimp only
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rfl

private lemma cap49152MatGet_foldl (xs : List Cap49152RBlk) (init : List (List ℤ)) (s₁ s₂ : Fin 11) :
    cap49152MatGet (xs.foldl (fun acc b => cap49152MatAdd acc (cap49152BlkL1Mat b)) init) s₁ s₂ =
      cap49152MatGet init s₁ s₂ + (xs.map (fun b => cdivNat (cap49152BlkL1 b s₁ s₂) 1000000000000)).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, cap49152MatGet_add, cap49152MatGet_blkL1Mat]
    ring

def cap49152BlkCheck (blk : Cap49152RBlk) : Bool :=
  let r0 := k0PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.a blk.b blk.rc blk.W 11
  let r01 := k01PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.a blk.b blk.rc blk.W 11
  let ev := evalDiffBlockMChunk10Tight blk.a blk.b blk.rc blk.W 11 20 41 (cap49152MaskBox blk.mid) r01.1 r0.1 r01.2.1 r0.2.1 cap49152PeMain
  decide (blk.lo ≤ ev.lo)

def cap49152BlkMetaOk (blk : Cap49152RBlk) : Bool :=
  decide (blk.a ≤ blk.b) && (decide (0 < blk.W) && (decide (blk.b ≤ 98264) && (decide (blk.W ≤ 1400) && (decide (blk.rc ≤ blk.a + blk.W) && (decide (blk.b ≤ blk.rc + blk.W + 1) && (((decide (blk.mid = 0) && (decide (blk.b ≤ 84931))) || ((decide (blk.mid = 1) && (decide (84931 ≤ blk.a) && (decide (blk.b ≤ 85162)))) || ((decide (blk.mid = 2) && (decide (85162 ≤ blk.a) && (decide (blk.b ≤ 98264))))))) && (checkMpRadialEval 0 blk.sh0.1 blk.sh0.2.1 0 blk.a blk.b && (checkMpRadialEval 0 blk.sh0.2.2.1 blk.sh0.2.2.2 89197 blk.a blk.b && (checkMpRadialEval 1 blk.sh1.1 blk.sh1.2.1 89197 blk.a blk.b && (checkMpRadialEval 1 blk.sh1.2.2.1 blk.sh1.2.2.2 95599 blk.a blk.b))))))))))

lemma cap49152RBlks_meta :
    0 < cap49152RBlks.length ∧
    (cap49152RBlks.getD 0 cap49152RBlkDef).a = 0 ∧
    (cap49152RBlks.getD (cap49152RBlks.length - 1) cap49152RBlkDef).b = 98264 ∧
    (List.range (cap49152RBlks.length - 1)).all (fun i =>
      decide ((cap49152RBlks.getD i cap49152RBlkDef).b = (cap49152RBlks.getD (i + 1) cap49152RBlkDef).a)) = true ∧
    cap49152RBlks.all cap49152BlkMetaOk = true ∧
    (cap49152RBlks.map (fun b => b.lo)).sum = 204597736601751800000000000000000000000000 := by
  decide +kernel

private def cap49152PeC (j : ℕ) : List (ℕ × List CBox) := (cap49152PeMain.drop (j * 14)).take 14

private lemma cap49152PeMain_split8 :
    cap49152PeMain = cap49152PeC 0 ++ cap49152PeC 1 ++ cap49152PeC 2 ++ cap49152PeC 3 ++
      cap49152PeC 4 ++ cap49152PeC 5 ++ cap49152PeC 6 ++ cap49152PeC 7 := by
  have hlen : cap49152PeMain.length ≤ 8 * 14 := by decide +kernel
  have hdrop : ∀ k, (cap49152PeMain.drop (k * 14)).take 14 ++ cap49152PeMain.drop ((k + 1) * 14) = cap49152PeMain.drop (k * 14) := by
    intro k
    have h1 : (k + 1) * 14 = 14 + k * 14 := by ring
    rw [h1, ← List.drop_drop, List.take_append_drop]
  have h8 : cap49152PeMain.drop (8 * 14) = [] := List.drop_eq_nil_of_le hlen
  have h7 := hdrop 7; rw [h8, List.append_nil] at h7
  have h6 := hdrop 6; rw [← h7] at h6
  have h5 := hdrop 5; rw [← h6] at h5
  have h4 := hdrop 4; rw [← h5] at h4
  have h3 := hdrop 3; rw [← h4] at h3
  have h2 := hdrop 2; rw [← h3] at h2
  have h1 := hdrop 1; rw [← h2] at h1
  have h0 := hdrop 0; rw [← h1] at h0
  unfold cap49152PeC
  simpa [List.append_assoc] using h0.symm

private def cap49152ChunkOk (blk : Cap49152RBlk) (j : ℕ) (q : ℤ) : Bool :=
  let r0 := k0PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.a blk.b blk.rc blk.W 11
  let r01 := k01PolyBox blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2 blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2 blk.a blk.b blk.rc blk.W 11
  decide (q * 100000000000000000000000000 ≤ (evalDiffBlockMChunk10Fast blk.a blk.b blk.rc blk.W 11 20 41 (cap49152MaskBox blk.mid) r01.1 r0.1 r01.2.1 r0.2.1 (cap49152PeC j)).lo)

private lemma cap49152BlkCheck_of_8 (blk : Cap49152RBlk) (q0 q1 q2 q3 q4 q5 q6 q7 : ℤ)
    (h0 : cap49152ChunkOk blk 0 q0 = true)
    (h1 : cap49152ChunkOk blk 1 q1 = true)
    (h2 : cap49152ChunkOk blk 2 q2 = true)
    (h3 : cap49152ChunkOk blk 3 q3 = true)
    (h4 : cap49152ChunkOk blk 4 q4 = true)
    (h5 : cap49152ChunkOk blk 5 q5 = true)
    (h6 : cap49152ChunkOk blk 6 q6 = true)
    (h7 : cap49152ChunkOk blk 7 q7 = true)
    (hsum : decide (blk.lo ≤ q0 * 100000000000000000000000000 + q1 * 100000000000000000000000000 + q2 * 100000000000000000000000000 + q3 * 100000000000000000000000000 + q4 * 100000000000000000000000000 + q5 * 100000000000000000000000000 + q6 * 100000000000000000000000000 + q7 * 100000000000000000000000000) = true) :
    cap49152BlkCheck blk = true := by
  unfold cap49152BlkCheck
  dsimp only
  rw [← evalDiffBlockMChunk10Fast_eq]
  exact evalDiffBlockMChunk10Fast_lo_ge_8 _ _ _ _ _ _ _ _ _ _ _ _ cap49152PeMain
    (cap49152PeC 0) (cap49152PeC 1) (cap49152PeC 2) (cap49152PeC 3)
    (cap49152PeC 4) (cap49152PeC 5) (cap49152PeC 6) (cap49152PeC 7)
    cap49152PeMain_split8 _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 hsum

private lemma cap49152RBlk_chk_0 : cap49152BlkCheck (cap49152RBlks.getD 0 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 6763654 (-6741928) (-21837) (-2) 0 0 (-1) (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_1 : cap49152BlkCheck (cap49152RBlks.getD 1 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 5386815 (-5367028) (-19979) 107 (-3) 0 (-1) (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_2 : cap49152BlkCheck (cap49152RBlks.getD 2 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 23365427 (-23288715) (-77980) 891 (-9) (-1) 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_3 : cap49152BlkCheck (cap49152RBlks.getD 3 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 15031506 (-15016975) (-14850) 45 16 (-1) (-1) (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_4 : cap49152BlkCheck (cap49152RBlks.getD 4 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 10011690 (-10028371) 16967 (-484) 12 0 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_5 : cap49152BlkCheck (cap49152RBlks.getD 5 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 32502970 (-32768037) 267292 (-2941) (-51) (-1) (-1) (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_6 : cap49152BlkCheck (cap49152RBlks.getD 6 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 12099425 (-12324275) 223534 979 (-23) (-1) (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_7 : cap49152BlkCheck (cap49152RBlks.getD 7 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 3427255 (-3541578) 112327 2232 34 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_8 : cap49152BlkCheck (cap49152RBlks.getD 8 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-33203131) 33527275 (-264633) 5803 96 (-1) (-1) (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_9 : cap49152BlkCheck (cap49152RBlks.getD 9 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-61703759) 62738248 (-670822) (-6413) (-176) (-4) 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_10 : cap49152BlkCheck (cap49152RBlks.getD 10 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-60087344) 61373830 (-529311) (-6713) (-89) 2 0 (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_11 : cap49152BlkCheck (cap49152RBlks.getD 11 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-330299338) 349692611 (-916734) (-2237) 431 1 (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_12 : cap49152BlkCheck (cap49152RBlks.getD 12 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-223662748) 268750719 943864 20366 6 (-9) 0 (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_13 : cap49152BlkCheck (cap49152RBlks.getD 13 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-124384429) 187315143 1178906 12668 (-275) 4 (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_14 : cap49152BlkCheck (cap49152RBlks.getD 14 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 187272918 580155696 4686481 (-24302) (-230) 8 (-1) (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_15 : cap49152BlkCheck (cap49152RBlks.getD 15 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 1076604046 141849885 390616 (-40784) 822 (-21) 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_16 : cap49152BlkCheck (cap49152RBlks.getD 16 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 1363200097 (-24710705) (-1211098) (-12804) 220 4 (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_17 : cap49152BlkCheck (cap49152RBlks.getD 17 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 11837579722 (-1011480355) (-10621521) 89504 (-1841) 27 1 (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_18 : cap49152BlkCheck (cap49152RBlks.getD 18 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 13958262410 (-1213824343) (-5336173) 53875 322 (-41) (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_19 : cap49152BlkCheck (cap49152RBlks.getD 19 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 13027277247 (-996845415) (-1292347) (-4008) 1034 (-4) (-2) (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_20 : cap49152BlkCheck (cap49152RBlks.getD 20 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 147071396502 (-6284142230) 24308029 (-234172) (-1932) 7 0 (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_21 : cap49152BlkCheck (cap49152RBlks.getD 21 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 9496797941 (-230114027) 1432299 2190 (-209) (-8) (-1) (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_22 : cap49152BlkCheck (cap49152RBlks.getD 22 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 64326066712 (-1249110679) 7755216 46175 (-521) (-26) (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_23 : cap49152BlkCheck (cap49152RBlks.getD 23 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 595445318498 (-639384133) (-11334202) 306426 4825 54 (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_24 : cap49152BlkCheck (cap49152RBlks.getD 24 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 34651669348 226913969 (-2265533) (-12724) (-342) (-15) (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_25 : cap49152BlkCheck (cap49152RBlks.getD 25 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 228280413102 1784213022 (-14889516) (-119114) (-2781) (-70) 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_26 : cap49152BlkCheck (cap49152RBlks.getD 26 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 1854705079328 18999047672 (-42299021) (-304133) 4462 138 (-3) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_27 : cap49152BlkCheck (cap49152RBlks.getD 27 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 99939490663 985194565 1164902 30108 563 (-21) 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_28 : cap49152BlkCheck (cap49152RBlks.getD 28 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 645094762483 6052523976 11845979 222354 1587 (-130) 4 (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_29 : cap49152BlkCheck (cap49152RBlks.getD 29 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 4754926575176 28825048801 110893348 155166 (-11911) 234 (-4) (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_30 : cap49152BlkCheck (cap49152RBlks.getD 30 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 240922726109 852251081 2851936 (-51075) 688 (-22) 1 (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_31 : cap49152BlkCheck (cap49152RBlks.getD 31 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 1530377762735 4388878301 10723677 (-323513) 5700 (-176) 6 (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_32 : cap49152BlkCheck (cap49152RBlks.getD 32 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 10447019567393 49809529 (-97669636) 131783 (-5419) 263 (-4) (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_33 : cap49152BlkCheck (cap49152RBlks.getD 33 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 503108287232 (-803656024) (-6357994) 62978 (-959) (-12) 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_34 : cap49152BlkCheck (cap49152RBlks.getD 34 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 3154559891908 (-6002960101) (-36208256) 352530 (-3098) (-153) 3 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_35 : cap49152BlkCheck (cap49152RBlks.getD 35 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 18113724468191 (-50952955017) (-60196224) (-182280) 16999 88 (-5) (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_36 : cap49152BlkCheck (cap49152RBlks.getD 36 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 2921990742168 (-9310331123) 6609802 (-168483) (-889) 38 2 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_37 : cap49152BlkCheck (cap49152RBlks.getD 37 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 30086439803606 (-97026032907) 107844406 (-399429) (-11375) (-240) (-6) (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_38 : cap49152BlkCheck (cap49152RBlks.getD 38 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 10734783077027 (-33933612562) 34191439 124582 2118 74 2 (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_39 : cap49152BlkCheck (cap49152RBlks.getD 39 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 42811610104947 (-132157814069) 138732605 448972 5032 56 (-3) (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_40 : cap49152BlkCheck (cap49152RBlks.getD 40 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 2845195766157 (-8681285290) 10552395 43913 439 2 (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_41 : cap49152BlkCheck (cap49152RBlks.getD 41 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 61364039307419 (-186816543785) 241245672 1739041 (-3845) (-530) 16 (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_42 : cap49152BlkCheck (cap49152RBlks.getD 42 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 2524898467852 (-7728415356) 6958066 41296 (-2911) 5 1 (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_43 : cap49152BlkCheck (cap49152RBlks.getD 43 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 15219599988133 (-46787103258) 23335657 (-105310) (-23412) 381 (-5) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_44 : cap49152BlkCheck (cap49152RBlks.getD 44 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 80784763183095 (-255330259154) (-1193958000) (-13192647) 163530 (-3211) 101 (-2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_45 : cap49152BlkCheck (cap49152RBlks.getD 45 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 3238485100378 (-10244812475) (-114430288) (-343160) 15276 (-338) (-3) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_46 : cap49152BlkCheck (cap49152RBlks.getD 46 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 19399636635962 (-60071275783) (-784458809) 351756 43906 97 (-115) 6
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_47 : cap49152BlkCheck (cap49152RBlks.getD 47 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 99929423307994 (-145009750742) (-2762578358) 53889877 (-598368) (-4486) 313 11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_48 : cap49152BlkCheck (cap49152RBlks.getD 48 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 3909353521452 6787796987 122728508 397919 52246 (-2139) (-66) 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_49 : cap49152BlkCheck (cap49152RBlks.getD 49 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 16360820083958 46409743835 847288955 (-3501491) 322408 (-6432) (-403) (-6)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_50 : cap49152BlkCheck (cap49152RBlks.getD 50 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 115279877714835 1750387932692 19399487212 (-158228079) (-741942) 25541 754 13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_51 : cap49152BlkCheck (cap49152RBlks.getD 51 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 8393480219683 273072048149 1576046776 1443182 (-427099) (-12763) (-476) (-26)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_52 : cap49152BlkCheck (cap49152RBlks.getD 52 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 3584295025801 124550496949 629649125 2096267 (-172771) (-5840) (-230) (-13)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_53 : cap49152BlkCheck (cap49152RBlks.getD 53 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 115824353066351 7059645536701 (-11723030545) 374395115 4659096 94495 2621 15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_54 : cap49152BlkCheck (cap49152RBlks.getD 54 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 32223786016365 3080152268618 (-17526387763) (-913132) 682871 (-26640) (-3786) (-174)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_55 : cap49152BlkCheck (cap49152RBlks.getD 55 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 80131555759299 9072998198311 (-49697072713) (-536325065) (-9818107) (-178242) 4479 316
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_56 : cap49152BlkCheck (cap49152RBlks.getD 56 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 62165400015433 6891877064976 (-8368208879) (-268507971) 3001434 305694 (-3639) (-381)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_57 : cap49152BlkCheck (cap49152RBlks.getD 57 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 47433772280795 3945190470300 26082156065 307704314 10312372 (-90972) (-7199) 615
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_58 : cap49152BlkCheck (cap49152RBlks.getD 58 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 101993757501183 1789765826464 114817480331 1110195793 (-8185606) (-268758) 15291 (-715)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_59 : cap49152BlkCheck (cap49152RBlks.getD 59 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 11972080909298 (-458708870451) 13505435661 42088787 (-3305314) 86151 (-3147) 198
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_60 : cap49152BlkCheck (cap49152RBlks.getD 60 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 121426807344052 (-11698000126442) 66752158170 (-1031844940) (-3674300) 261356 (-4850) (-292)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_61 : cap49152BlkCheck (cap49152RBlks.getD 61 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 34771969778312 (-5273183296952) (-9563473449) (-472896934) 9266128 (-279215) 10410 (-170)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_62 : cap49152BlkCheck (cap49152RBlks.getD 62 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 90865299246840 (-16359214353742) (-72251292359) (-594795405) 15327078 (-223895) (-10197) 1201
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_63 : cap49152BlkCheck (cap49152RBlks.getD 63 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 89066827466541 (-18015503724754) (-98681754948) 567522567 (-13159258) 576995 (-10912) (-973)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_64 : cap49152BlkCheck (cap49152RBlks.getD 64 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 34031738608369 (-7021912455381) (-34820207391) 383416820 (-7845164) 108728 7365 (-201)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_65 : cap49152BlkCheck (cap49152RBlks.getD 65 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 114972008603096 (-22914276707987) (-76404684099) 998060240 (-8539399) (-421448) 11545 985
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_66 : cap49152BlkCheck (cap49152RBlks.getD 66 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 25266017570259 (-4719622764918) (-7233509756) 71874802 2397715 (-97408) (-4090) (-65)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_67 : cap49152BlkCheck (cap49152RBlks.getD 67 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 79623525897244 (-13947944405814) (-7768092666) (-59000182) 9088510 (-20034) (-9023) (-525)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_68 : cap49152BlkCheck (cap49152RBlks.getD 68 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 80722553944232 (-13039706458322) (-4427131329) (-128523052) 3724783 110359 2039 40
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_69 : cap49152BlkCheck (cap49152RBlks.getD 69 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 15291411461639 (-2427414759833) (-2422573921) (-2126486) 369053 6241 128 5
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_70 : cap49152BlkCheck (cap49152RBlks.getD 70 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 89932799212255 (-14874597411501) (-28549615570) 54544641 5901323 103508 2172 124
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_71 : cap49152BlkCheck (cap49152RBlks.getD 71 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 48232890007941 (-8932971655849) (-21244622393) (-78136568) 5476385 182407 7071 336
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_72 : cap49152BlkCheck (cap49152RBlks.getD 72 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 38364819789008 (-7836785494876) (-15400632882) (-196552166) 3188055 151599 5931 157
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_73 : cap49152BlkCheck (cap49152RBlks.getD 73 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 84818482912213 (-20037873325781) (-14870912976) (-877369979) (-4366691) (-14714) (-4926) (-716)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_74 : cap49152BlkCheck (cap49152RBlks.getD 74 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 35151332950641 (-9439151274451) 5230679521 (-476274984) (-7029709) (-197925) (-9999) (-437)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_75 : cap49152BlkCheck (cap49152RBlks.getD 75 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 48313676849677 (-14009041294194) 19370287068 (-654810201) (-12687982) (-374593) (-14230) (-202)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_76 : cap49152BlkCheck (cap49152RBlks.getD 76 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 81516435400683 (-26052873401753) 61188717627 (-844040762) (-20501114) (-503143) (-4957) 915
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_77 : cap49152BlkCheck (cap49152RBlks.getD 77 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 38163919208358 (-13078805464934) 37795455952 (-207764505) (-5844419) (-49556) 8217 563
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_78 : cap49152BlkCheck (cap49152RBlks.getD 78 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 40492028321464 (-14377462181965) 43781647325 (-74907428) (-2426063) 96162 12711 349
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_79 : cap49152BlkCheck (cap49152RBlks.getD 79 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 50436324320997 (-18500462257977) 56570717412 94108316 2210123 277233 15165 (-82)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_80 : cap49152BlkCheck (cap49152RBlks.getD 80 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 24187857531283 (-9062992809269) 26863811416 103241416 2711081 163108 5106 (-211)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_81 : cap49152BlkCheck (cap49152RBlks.getD 81 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 10194165731085 (-3851113659521) 11133423288 51873371 1375939 69581 1561 (-110)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_82 : cap49152BlkCheck (cap49152RBlks.getD 82 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-40033250452) 15295831194 (-41796227) (-236860) (-6268) (-251) (-3) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_83 : cap49152BlkCheck (cap49152RBlks.getD 83 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-10656667483) 4112110057 (-10463685) (-66986) (-1750) (-56) 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_84 : cap49152BlkCheck (cap49152RBlks.getD 84 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-55179942985) 21489840799 (-48911786) (-314075) (-7971) (-184) 5 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_85 : cap49152BlkCheck (cap49152RBlks.getD 85 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-51008126326) 20071705126 (-37952400) (-168966) (-4313) (-56) 4 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_86 : cap49152BlkCheck (cap49152RBlks.getD 86 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-26736359417) 10578417872 (-18240463) (-27058) (-1172) (-29) 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_87 : cap49152BlkCheck (cap49152RBlks.getD 87 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-20377535027) 8088837547 (-13862077) 5031 (-697) (-40) (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_88 : cap49152BlkCheck (cap49152RBlks.getD 88 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-43253915161) 17264197950 (-32019806) 54912 (-2301) (-172) 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_89 : cap49152BlkCheck (cap49152RBlks.getD 89 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-39964441460) 16119544963 (-37344599) 36388 (-5418) (-273) 5 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_90 : cap49152BlkCheck (cap49152RBlks.getD 90 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-35043029722) 14342462405 (-43611936) (-61412) (-9343) (-289) 12 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_91 : cap49152BlkCheck (cap49152RBlks.getD 91 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-1828163620) 755166562 (-2636218) (-7155) (-632) (-15) 0 (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_92 : cap49152BlkCheck (cap49152RBlks.getD 92 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-33984604512) 14194383113 (-56854168) (-230744) (-14547) (-244) 19 (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_93 : cap49152BlkCheck (cap49152RBlks.getD 93 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-31619756443) 13527766035 (-68225437) (-420911) (-18294) (-114) 21 (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_94 : cap49152BlkCheck (cap49152RBlks.getD 94 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-29304973916) 12882549019 (-78410771) (-607956) (-20508) 56 19 (-2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_95 : cap49152BlkCheck (cap49152RBlks.getD 95 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-27184831260) 12301806550 (-86900391) (-772871) (-21180) 228 14 (-2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_96 : cap49152BlkCheck (cap49152RBlks.getD 96 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-14711280831) 6814972348 (-52918735) (-505532) (-11933) 201 5 (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_97 : cap49152BlkCheck (cap49152RBlks.getD 97 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-10547699421) 4959380613 (-40515485) (-400344) (-8616) 178 2 (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_98 : cap49152BlkCheck (cap49152RBlks.getD 98 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-23536305914) 11299667046 (-98134668) (-1005476) (-18977) 499 0 (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_99 : cap49152BlkCheck (cap49152RBlks.getD 99 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-21846508410) 10793429779 (-100493753) (-1066301) (-16696) 579 (-7) (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_100 : cap49152BlkCheck (cap49152RBlks.getD 100 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-20192794095) 10253021106 (-100687949) (-1091224) (-14048) 619 (-12) (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_101 : cap49152BlkCheck (cap49152RBlks.getD 101 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-18783057430) 9787315559 (-100116143) (-1097691) (-11430) 634 (-17) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_102 : cap49152BlkCheck (cap49152RBlks.getD 102 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-17245204090) 9207246155 (-97159193) (-1070416) (-8791) 617 (-19) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_103 : cap49152BlkCheck (cap49152RBlks.getD 103 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-15992515840) 8735438775 (-94391344) (-1039892) (-6478) 591 (-21) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_104 : cap49152BlkCheck (cap49152RBlks.getD 104 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-14638546511) 8169089936 (-89881511) (-986765) (-4371) 548 (-22) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_105 : cap49152BlkCheck (cap49152RBlks.getD 105 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-5505329063) 3116695320 (-34642859) (-378851) (-1234) 206 (-9) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_106 : cap49152BlkCheck (cap49152RBlks.getD 106 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-7896658432) 4514312919 (-50480545) (-550179) (-1363) 294 (-13) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_107 : cap49152BlkCheck (cap49152RBlks.getD 107 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-12302494847) 7139761671 (-80488414) (-871812) (-1136) 452 (-21) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_108 : cap49152BlkCheck (cap49152RBlks.getD 108 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-141474426636) 91508243581 (-1045664526) (-10265615) 81344 3310 (-220) 11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_109 : cap49152BlkCheck (cap49152RBlks.getD 109 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-182043770045) 138309001870 (-1396792568) (-8774803) 294375 (-4144) 66 (-2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_110 : cap49152BlkCheck (cap49152RBlks.getD 110 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-210304040103) 177442757283 (-1312130983) 197967 351480 (-11103) 440 (-23)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_111 : cap49152BlkCheck (cap49152RBlks.getD 111 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-238765430743) 213773225762 (-946636636) 11143599 192356 (-9086) 329 (-12)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_112 : cap49152BlkCheck (cap49152RBlks.getD 112 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-261422555494) 242065602793 (-413784030) 19693443 (-78046) (-52) (-139) 17
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_113 : cap49152BlkCheck (cap49152RBlks.getD 113 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-273508577681) 258272651310 152341903 23425357 (-313883) 8952 (-496) 28
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_114 : cap49152BlkCheck (cap49152RBlks.getD 114 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-274520288060) 262328446076 641923734 22413142 (-429577) 12985 (-504) 14
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_115 : cap49152BlkCheck (cap49152RBlks.getD 115 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-265681758232) 255803565109 998195863 18157943 (-420002) 11586 (-252) (-9)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_116 : cap49152BlkCheck (cap49152RBlks.getD 116 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-246914538734) 238923236896 1196920078 12365132 (-323699) 6928 53 (-23)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_117 : cap49152BlkCheck (cap49152RBlks.getD 117 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-223472470642) 216986813462 1264589266 6706368 (-196856) 1751 263 (-24)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_118 : cap49152BlkCheck (cap49152RBlks.getD 118 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-195752170647) 190544611437 1221812834 1995517 (-76789) (-2288) 335 (-15)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_119 : cap49152BlkCheck (cap49152RBlks.getD 119 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-166346282571) 162222711229 1104422042 (-1344140) 13870 (-4556) 302 (-5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_120 : cap49152BlkCheck (cap49152RBlks.getD 120 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-138746334785) 135502599140 956185310 (-3361863) 70215 (-5292) 219 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_121 : cap49152BlkCheck (cap49152RBlks.getD 121 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-112180620392) 109684915939 788764038 (-4269746) 96178 (-4938) 127 7
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_122 : cap49152BlkCheck (cap49152RBlks.getD 122 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-88412257537) 86527437889 626327609 (-4382359) 100067 (-4042) 52 8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_123 : cap49152BlkCheck (cap49152RBlks.getD 123 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-67929011044) 66533739091 480414648 (-4003498) 90631 (-3003) 2 7
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_124 : cap49152BlkCheck (cap49152RBlks.getD 124 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-50824639850) 49814462143 356418464 (-3376282) 74897 (-2054) (-24) 5
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_125 : cap49152BlkCheck (cap49152RBlks.getD 125 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-36641553850) 35934319504 253516386 (-2649508) 57173 (-1288) (-33) 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_126 : cap49152BlkCheck (cap49152RBlks.getD 126 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-25302598113) 24826861300 172097934 (-1943576) 40596 (-736) (-32) 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_127 : cap49152BlkCheck (cap49152RBlks.getD 127 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-16725311307) 16418170515 111543973 (-1341198) 27018 (-380) (-26) 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_128 : cap49152BlkCheck (cap49152RBlks.getD 128 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-10198365555) 10015018772 66575571 (-842877) 16334 (-166) (-18) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_129 : cap49152BlkCheck (cap49152RBlks.getD 129 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-5684880917) 5584609537 36289657 (-479607) 8924 (-58) (-11) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_130 : cap49152BlkCheck (cap49152RBlks.getD 130 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-2649436762) 2603499547 16530849 (-226526) 4042 (-12) (-6) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_131 : cap49152BlkCheck (cap49152RBlks.getD 131 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-892848399) 877599842 5447220 (-76939) 1317 0 (-2) (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_132 : cap49152BlkCheck (cap49152RBlks.getD 132 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ (-119775257) 117754784 716220 (-10360) 170 0 (-1) (-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma cap49152RBlk_chk_133 : cap49152BlkCheck (cap49152RBlks.getD 133 cap49152RBlkDef) = true :=
  cap49152BlkCheck_of_8 _ 0 0 0 0 0 0 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma cap49152RBlks_all_chk : ∀ blk ∈ cap49152RBlks, cap49152BlkCheck blk = true := by
  intro blk hblk
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hblk
  have hlen : cap49152RBlks.length = 134 := by decide
  have hk' : k < 134 := by omega
  have hget : cap49152RBlks[k]'hk = cap49152RBlks.getD k cap49152RBlkDef := by
    rw [List.getD_eq_getElem _ _ hk]
  rw [hget]
  match k, hk' with
  | 0, _ => exact cap49152RBlk_chk_0
  | 1, _ => exact cap49152RBlk_chk_1
  | 2, _ => exact cap49152RBlk_chk_2
  | 3, _ => exact cap49152RBlk_chk_3
  | 4, _ => exact cap49152RBlk_chk_4
  | 5, _ => exact cap49152RBlk_chk_5
  | 6, _ => exact cap49152RBlk_chk_6
  | 7, _ => exact cap49152RBlk_chk_7
  | 8, _ => exact cap49152RBlk_chk_8
  | 9, _ => exact cap49152RBlk_chk_9
  | 10, _ => exact cap49152RBlk_chk_10
  | 11, _ => exact cap49152RBlk_chk_11
  | 12, _ => exact cap49152RBlk_chk_12
  | 13, _ => exact cap49152RBlk_chk_13
  | 14, _ => exact cap49152RBlk_chk_14
  | 15, _ => exact cap49152RBlk_chk_15
  | 16, _ => exact cap49152RBlk_chk_16
  | 17, _ => exact cap49152RBlk_chk_17
  | 18, _ => exact cap49152RBlk_chk_18
  | 19, _ => exact cap49152RBlk_chk_19
  | 20, _ => exact cap49152RBlk_chk_20
  | 21, _ => exact cap49152RBlk_chk_21
  | 22, _ => exact cap49152RBlk_chk_22
  | 23, _ => exact cap49152RBlk_chk_23
  | 24, _ => exact cap49152RBlk_chk_24
  | 25, _ => exact cap49152RBlk_chk_25
  | 26, _ => exact cap49152RBlk_chk_26
  | 27, _ => exact cap49152RBlk_chk_27
  | 28, _ => exact cap49152RBlk_chk_28
  | 29, _ => exact cap49152RBlk_chk_29
  | 30, _ => exact cap49152RBlk_chk_30
  | 31, _ => exact cap49152RBlk_chk_31
  | 32, _ => exact cap49152RBlk_chk_32
  | 33, _ => exact cap49152RBlk_chk_33
  | 34, _ => exact cap49152RBlk_chk_34
  | 35, _ => exact cap49152RBlk_chk_35
  | 36, _ => exact cap49152RBlk_chk_36
  | 37, _ => exact cap49152RBlk_chk_37
  | 38, _ => exact cap49152RBlk_chk_38
  | 39, _ => exact cap49152RBlk_chk_39
  | 40, _ => exact cap49152RBlk_chk_40
  | 41, _ => exact cap49152RBlk_chk_41
  | 42, _ => exact cap49152RBlk_chk_42
  | 43, _ => exact cap49152RBlk_chk_43
  | 44, _ => exact cap49152RBlk_chk_44
  | 45, _ => exact cap49152RBlk_chk_45
  | 46, _ => exact cap49152RBlk_chk_46
  | 47, _ => exact cap49152RBlk_chk_47
  | 48, _ => exact cap49152RBlk_chk_48
  | 49, _ => exact cap49152RBlk_chk_49
  | 50, _ => exact cap49152RBlk_chk_50
  | 51, _ => exact cap49152RBlk_chk_51
  | 52, _ => exact cap49152RBlk_chk_52
  | 53, _ => exact cap49152RBlk_chk_53
  | 54, _ => exact cap49152RBlk_chk_54
  | 55, _ => exact cap49152RBlk_chk_55
  | 56, _ => exact cap49152RBlk_chk_56
  | 57, _ => exact cap49152RBlk_chk_57
  | 58, _ => exact cap49152RBlk_chk_58
  | 59, _ => exact cap49152RBlk_chk_59
  | 60, _ => exact cap49152RBlk_chk_60
  | 61, _ => exact cap49152RBlk_chk_61
  | 62, _ => exact cap49152RBlk_chk_62
  | 63, _ => exact cap49152RBlk_chk_63
  | 64, _ => exact cap49152RBlk_chk_64
  | 65, _ => exact cap49152RBlk_chk_65
  | 66, _ => exact cap49152RBlk_chk_66
  | 67, _ => exact cap49152RBlk_chk_67
  | 68, _ => exact cap49152RBlk_chk_68
  | 69, _ => exact cap49152RBlk_chk_69
  | 70, _ => exact cap49152RBlk_chk_70
  | 71, _ => exact cap49152RBlk_chk_71
  | 72, _ => exact cap49152RBlk_chk_72
  | 73, _ => exact cap49152RBlk_chk_73
  | 74, _ => exact cap49152RBlk_chk_74
  | 75, _ => exact cap49152RBlk_chk_75
  | 76, _ => exact cap49152RBlk_chk_76
  | 77, _ => exact cap49152RBlk_chk_77
  | 78, _ => exact cap49152RBlk_chk_78
  | 79, _ => exact cap49152RBlk_chk_79
  | 80, _ => exact cap49152RBlk_chk_80
  | 81, _ => exact cap49152RBlk_chk_81
  | 82, _ => exact cap49152RBlk_chk_82
  | 83, _ => exact cap49152RBlk_chk_83
  | 84, _ => exact cap49152RBlk_chk_84
  | 85, _ => exact cap49152RBlk_chk_85
  | 86, _ => exact cap49152RBlk_chk_86
  | 87, _ => exact cap49152RBlk_chk_87
  | 88, _ => exact cap49152RBlk_chk_88
  | 89, _ => exact cap49152RBlk_chk_89
  | 90, _ => exact cap49152RBlk_chk_90
  | 91, _ => exact cap49152RBlk_chk_91
  | 92, _ => exact cap49152RBlk_chk_92
  | 93, _ => exact cap49152RBlk_chk_93
  | 94, _ => exact cap49152RBlk_chk_94
  | 95, _ => exact cap49152RBlk_chk_95
  | 96, _ => exact cap49152RBlk_chk_96
  | 97, _ => exact cap49152RBlk_chk_97
  | 98, _ => exact cap49152RBlk_chk_98
  | 99, _ => exact cap49152RBlk_chk_99
  | 100, _ => exact cap49152RBlk_chk_100
  | 101, _ => exact cap49152RBlk_chk_101
  | 102, _ => exact cap49152RBlk_chk_102
  | 103, _ => exact cap49152RBlk_chk_103
  | 104, _ => exact cap49152RBlk_chk_104
  | 105, _ => exact cap49152RBlk_chk_105
  | 106, _ => exact cap49152RBlk_chk_106
  | 107, _ => exact cap49152RBlk_chk_107
  | 108, _ => exact cap49152RBlk_chk_108
  | 109, _ => exact cap49152RBlk_chk_109
  | 110, _ => exact cap49152RBlk_chk_110
  | 111, _ => exact cap49152RBlk_chk_111
  | 112, _ => exact cap49152RBlk_chk_112
  | 113, _ => exact cap49152RBlk_chk_113
  | 114, _ => exact cap49152RBlk_chk_114
  | 115, _ => exact cap49152RBlk_chk_115
  | 116, _ => exact cap49152RBlk_chk_116
  | 117, _ => exact cap49152RBlk_chk_117
  | 118, _ => exact cap49152RBlk_chk_118
  | 119, _ => exact cap49152RBlk_chk_119
  | 120, _ => exact cap49152RBlk_chk_120
  | 121, _ => exact cap49152RBlk_chk_121
  | 122, _ => exact cap49152RBlk_chk_122
  | 123, _ => exact cap49152RBlk_chk_123
  | 124, _ => exact cap49152RBlk_chk_124
  | 125, _ => exact cap49152RBlk_chk_125
  | 126, _ => exact cap49152RBlk_chk_126
  | 127, _ => exact cap49152RBlk_chk_127
  | 128, _ => exact cap49152RBlk_chk_128
  | 129, _ => exact cap49152RBlk_chk_129
  | 130, _ => exact cap49152RBlk_chk_130
  | 131, _ => exact cap49152RBlk_chk_131
  | 132, _ => exact cap49152RBlk_chk_132
  | 133, _ => exact cap49152RBlk_chk_133
  | _ + 134, h => omega

end PrimeGap186PhysicalIntegralBounds
