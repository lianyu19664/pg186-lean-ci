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

private abbrev C (k j : ℕ) (q : ℤ) : Bool := cap49152ChunkOk (cap49152RBlks.getD k cap49152RBlkDef) j q
private abbrev B (k : ℕ) : Bool := cap49152BlkCheck (cap49152RBlks.getD k cap49152RBlkDef)

private lemma h0_0 : C 0 0 6763654 = true := by decide +kernel
private lemma h0_1 : C 0 1 (-6741928) = true := by decide +kernel
private lemma h0_2 : C 0 2 (-21837) = true := by decide +kernel
private lemma h0_3 : C 0 3 (-2) = true := by decide +kernel
private lemma h0_4 : C 0 4 0 = true := by decide +kernel
private lemma h0_5 : C 0 5 0 = true := by decide +kernel
private lemma h0_6 : C 0 6 (-1) = true := by decide +kernel
private lemma h0_7 : C 0 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_0 : B 0 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h0_0 h0_1 h0_2 h0_3 h0_4 h0_5 h0_6 h0_7 (by decide +kernel)
private lemma h1_0 : C 1 0 5386815 = true := by decide +kernel
private lemma h1_1 : C 1 1 (-5367028) = true := by decide +kernel
private lemma h1_2 : C 1 2 (-19979) = true := by decide +kernel
private lemma h1_3 : C 1 3 107 = true := by decide +kernel
private lemma h1_4 : C 1 4 (-3) = true := by decide +kernel
private lemma h1_5 : C 1 5 0 = true := by decide +kernel
private lemma h1_6 : C 1 6 (-1) = true := by decide +kernel
private lemma h1_7 : C 1 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_1 : B 1 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h1_0 h1_1 h1_2 h1_3 h1_4 h1_5 h1_6 h1_7 (by decide +kernel)
private lemma h2_0 : C 2 0 23365427 = true := by decide +kernel
private lemma h2_1 : C 2 1 (-23288715) = true := by decide +kernel
private lemma h2_2 : C 2 2 (-77980) = true := by decide +kernel
private lemma h2_3 : C 2 3 891 = true := by decide +kernel
private lemma h2_4 : C 2 4 (-9) = true := by decide +kernel
private lemma h2_5 : C 2 5 (-1) = true := by decide +kernel
private lemma h2_6 : C 2 6 0 = true := by decide +kernel
private lemma h2_7 : C 2 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_2 : B 2 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h2_0 h2_1 h2_2 h2_3 h2_4 h2_5 h2_6 h2_7 (by decide +kernel)
private lemma h3_0 : C 3 0 15031506 = true := by decide +kernel
private lemma h3_1 : C 3 1 (-15016975) = true := by decide +kernel
private lemma h3_2 : C 3 2 (-14850) = true := by decide +kernel
private lemma h3_3 : C 3 3 45 = true := by decide +kernel
private lemma h3_4 : C 3 4 16 = true := by decide +kernel
private lemma h3_5 : C 3 5 (-1) = true := by decide +kernel
private lemma h3_6 : C 3 6 (-1) = true := by decide +kernel
private lemma h3_7 : C 3 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_3 : B 3 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h3_0 h3_1 h3_2 h3_3 h3_4 h3_5 h3_6 h3_7 (by decide +kernel)
private lemma h4_0 : C 4 0 10011690 = true := by decide +kernel
private lemma h4_1 : C 4 1 (-10028371) = true := by decide +kernel
private lemma h4_2 : C 4 2 16967 = true := by decide +kernel
private lemma h4_3 : C 4 3 (-484) = true := by decide +kernel
private lemma h4_4 : C 4 4 12 = true := by decide +kernel
private lemma h4_5 : C 4 5 0 = true := by decide +kernel
private lemma h4_6 : C 4 6 0 = true := by decide +kernel
private lemma h4_7 : C 4 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_4 : B 4 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h4_0 h4_1 h4_2 h4_3 h4_4 h4_5 h4_6 h4_7 (by decide +kernel)
private lemma h5_0 : C 5 0 32502970 = true := by decide +kernel
private lemma h5_1 : C 5 1 (-32768037) = true := by decide +kernel
private lemma h5_2 : C 5 2 267292 = true := by decide +kernel
private lemma h5_3 : C 5 3 (-2941) = true := by decide +kernel
private lemma h5_4 : C 5 4 (-51) = true := by decide +kernel
private lemma h5_5 : C 5 5 (-1) = true := by decide +kernel
private lemma h5_6 : C 5 6 (-1) = true := by decide +kernel
private lemma h5_7 : C 5 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_5 : B 5 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h5_0 h5_1 h5_2 h5_3 h5_4 h5_5 h5_6 h5_7 (by decide +kernel)
private lemma h6_0 : C 6 0 12099425 = true := by decide +kernel
private lemma h6_1 : C 6 1 (-12324275) = true := by decide +kernel
private lemma h6_2 : C 6 2 223534 = true := by decide +kernel
private lemma h6_3 : C 6 3 979 = true := by decide +kernel
private lemma h6_4 : C 6 4 (-23) = true := by decide +kernel
private lemma h6_5 : C 6 5 (-1) = true := by decide +kernel
private lemma h6_6 : C 6 6 (-1) = true := by decide +kernel
private lemma h6_7 : C 6 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_6 : B 6 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h6_0 h6_1 h6_2 h6_3 h6_4 h6_5 h6_6 h6_7 (by decide +kernel)
private lemma h7_0 : C 7 0 3427255 = true := by decide +kernel
private lemma h7_1 : C 7 1 (-3541578) = true := by decide +kernel
private lemma h7_2 : C 7 2 112327 = true := by decide +kernel
private lemma h7_3 : C 7 3 2232 = true := by decide +kernel
private lemma h7_4 : C 7 4 34 = true := by decide +kernel
private lemma h7_5 : C 7 5 1 = true := by decide +kernel
private lemma h7_6 : C 7 6 0 = true := by decide +kernel
private lemma h7_7 : C 7 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_7 : B 7 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h7_0 h7_1 h7_2 h7_3 h7_4 h7_5 h7_6 h7_7 (by decide +kernel)
private lemma h8_0 : C 8 0 (-33203131) = true := by decide +kernel
private lemma h8_1 : C 8 1 33527275 = true := by decide +kernel
private lemma h8_2 : C 8 2 (-264633) = true := by decide +kernel
private lemma h8_3 : C 8 3 5803 = true := by decide +kernel
private lemma h8_4 : C 8 4 96 = true := by decide +kernel
private lemma h8_5 : C 8 5 (-1) = true := by decide +kernel
private lemma h8_6 : C 8 6 (-1) = true := by decide +kernel
private lemma h8_7 : C 8 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_8 : B 8 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h8_0 h8_1 h8_2 h8_3 h8_4 h8_5 h8_6 h8_7 (by decide +kernel)
private lemma h9_0 : C 9 0 (-61703759) = true := by decide +kernel
private lemma h9_1 : C 9 1 62738248 = true := by decide +kernel
private lemma h9_2 : C 9 2 (-670822) = true := by decide +kernel
private lemma h9_3 : C 9 3 (-6413) = true := by decide +kernel
private lemma h9_4 : C 9 4 (-176) = true := by decide +kernel
private lemma h9_5 : C 9 5 (-4) = true := by decide +kernel
private lemma h9_6 : C 9 6 0 = true := by decide +kernel
private lemma h9_7 : C 9 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_9 : B 9 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h9_0 h9_1 h9_2 h9_3 h9_4 h9_5 h9_6 h9_7 (by decide +kernel)
private lemma h10_0 : C 10 0 (-60087344) = true := by decide +kernel
private lemma h10_1 : C 10 1 61373830 = true := by decide +kernel
private lemma h10_2 : C 10 2 (-529311) = true := by decide +kernel
private lemma h10_3 : C 10 3 (-6713) = true := by decide +kernel
private lemma h10_4 : C 10 4 (-89) = true := by decide +kernel
private lemma h10_5 : C 10 5 2 = true := by decide +kernel
private lemma h10_6 : C 10 6 0 = true := by decide +kernel
private lemma h10_7 : C 10 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_10 : B 10 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h10_0 h10_1 h10_2 h10_3 h10_4 h10_5 h10_6 h10_7 (by decide +kernel)
private lemma h11_0 : C 11 0 (-330299338) = true := by decide +kernel
private lemma h11_1 : C 11 1 349692611 = true := by decide +kernel
private lemma h11_2 : C 11 2 (-916734) = true := by decide +kernel
private lemma h11_3 : C 11 3 (-2237) = true := by decide +kernel
private lemma h11_4 : C 11 4 431 = true := by decide +kernel
private lemma h11_5 : C 11 5 1 = true := by decide +kernel
private lemma h11_6 : C 11 6 (-1) = true := by decide +kernel
private lemma h11_7 : C 11 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_11 : B 11 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h11_0 h11_1 h11_2 h11_3 h11_4 h11_5 h11_6 h11_7 (by decide +kernel)
private lemma h12_0 : C 12 0 (-223662748) = true := by decide +kernel
private lemma h12_1 : C 12 1 268750719 = true := by decide +kernel
private lemma h12_2 : C 12 2 943864 = true := by decide +kernel
private lemma h12_3 : C 12 3 20366 = true := by decide +kernel
private lemma h12_4 : C 12 4 6 = true := by decide +kernel
private lemma h12_5 : C 12 5 (-9) = true := by decide +kernel
private lemma h12_6 : C 12 6 0 = true := by decide +kernel
private lemma h12_7 : C 12 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_12 : B 12 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h12_0 h12_1 h12_2 h12_3 h12_4 h12_5 h12_6 h12_7 (by decide +kernel)
private lemma h13_0 : C 13 0 (-124384429) = true := by decide +kernel
private lemma h13_1 : C 13 1 187315143 = true := by decide +kernel
private lemma h13_2 : C 13 2 1178906 = true := by decide +kernel
private lemma h13_3 : C 13 3 12668 = true := by decide +kernel
private lemma h13_4 : C 13 4 (-275) = true := by decide +kernel
private lemma h13_5 : C 13 5 4 = true := by decide +kernel
private lemma h13_6 : C 13 6 (-1) = true := by decide +kernel
private lemma h13_7 : C 13 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_13 : B 13 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h13_0 h13_1 h13_2 h13_3 h13_4 h13_5 h13_6 h13_7 (by decide +kernel)
private lemma h14_0 : C 14 0 187272918 = true := by decide +kernel
private lemma h14_1 : C 14 1 580155696 = true := by decide +kernel
private lemma h14_2 : C 14 2 4686481 = true := by decide +kernel
private lemma h14_3 : C 14 3 (-24302) = true := by decide +kernel
private lemma h14_4 : C 14 4 (-230) = true := by decide +kernel
private lemma h14_5 : C 14 5 8 = true := by decide +kernel
private lemma h14_6 : C 14 6 (-1) = true := by decide +kernel
private lemma h14_7 : C 14 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_14 : B 14 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h14_0 h14_1 h14_2 h14_3 h14_4 h14_5 h14_6 h14_7 (by decide +kernel)
private lemma h15_0 : C 15 0 1076604046 = true := by decide +kernel
private lemma h15_1 : C 15 1 141849885 = true := by decide +kernel
private lemma h15_2 : C 15 2 390616 = true := by decide +kernel
private lemma h15_3 : C 15 3 (-40784) = true := by decide +kernel
private lemma h15_4 : C 15 4 822 = true := by decide +kernel
private lemma h15_5 : C 15 5 (-21) = true := by decide +kernel
private lemma h15_6 : C 15 6 0 = true := by decide +kernel
private lemma h15_7 : C 15 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_15 : B 15 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h15_0 h15_1 h15_2 h15_3 h15_4 h15_5 h15_6 h15_7 (by decide +kernel)
private lemma h16_0 : C 16 0 1363200097 = true := by decide +kernel
private lemma h16_1 : C 16 1 (-24710705) = true := by decide +kernel
private lemma h16_2 : C 16 2 (-1211098) = true := by decide +kernel
private lemma h16_3 : C 16 3 (-12804) = true := by decide +kernel
private lemma h16_4 : C 16 4 220 = true := by decide +kernel
private lemma h16_5 : C 16 5 4 = true := by decide +kernel
private lemma h16_6 : C 16 6 (-1) = true := by decide +kernel
private lemma h16_7 : C 16 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_16 : B 16 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h16_0 h16_1 h16_2 h16_3 h16_4 h16_5 h16_6 h16_7 (by decide +kernel)
private lemma h17_0 : C 17 0 11837579722 = true := by decide +kernel
private lemma h17_1 : C 17 1 (-1011480355) = true := by decide +kernel
private lemma h17_2 : C 17 2 (-10621521) = true := by decide +kernel
private lemma h17_3 : C 17 3 89504 = true := by decide +kernel
private lemma h17_4 : C 17 4 (-1841) = true := by decide +kernel
private lemma h17_5 : C 17 5 27 = true := by decide +kernel
private lemma h17_6 : C 17 6 1 = true := by decide +kernel
private lemma h17_7 : C 17 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_17 : B 17 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h17_0 h17_1 h17_2 h17_3 h17_4 h17_5 h17_6 h17_7 (by decide +kernel)
private lemma h18_0 : C 18 0 13958262410 = true := by decide +kernel
private lemma h18_1 : C 18 1 (-1213824343) = true := by decide +kernel
private lemma h18_2 : C 18 2 (-5336173) = true := by decide +kernel
private lemma h18_3 : C 18 3 53875 = true := by decide +kernel
private lemma h18_4 : C 18 4 322 = true := by decide +kernel
private lemma h18_5 : C 18 5 (-41) = true := by decide +kernel
private lemma h18_6 : C 18 6 (-1) = true := by decide +kernel
private lemma h18_7 : C 18 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_18 : B 18 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h18_0 h18_1 h18_2 h18_3 h18_4 h18_5 h18_6 h18_7 (by decide +kernel)
private lemma h19_0 : C 19 0 13027277247 = true := by decide +kernel
private lemma h19_1 : C 19 1 (-996845415) = true := by decide +kernel
private lemma h19_2 : C 19 2 (-1292347) = true := by decide +kernel
private lemma h19_3 : C 19 3 (-4008) = true := by decide +kernel
private lemma h19_4 : C 19 4 1034 = true := by decide +kernel
private lemma h19_5 : C 19 5 (-4) = true := by decide +kernel
private lemma h19_6 : C 19 6 (-2) = true := by decide +kernel
private lemma h19_7 : C 19 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_19 : B 19 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h19_0 h19_1 h19_2 h19_3 h19_4 h19_5 h19_6 h19_7 (by decide +kernel)
private lemma h20_0 : C 20 0 147071396502 = true := by decide +kernel
private lemma h20_1 : C 20 1 (-6284142230) = true := by decide +kernel
private lemma h20_2 : C 20 2 24308029 = true := by decide +kernel
private lemma h20_3 : C 20 3 (-234172) = true := by decide +kernel
private lemma h20_4 : C 20 4 (-1932) = true := by decide +kernel
private lemma h20_5 : C 20 5 7 = true := by decide +kernel
private lemma h20_6 : C 20 6 0 = true := by decide +kernel
private lemma h20_7 : C 20 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_20 : B 20 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h20_0 h20_1 h20_2 h20_3 h20_4 h20_5 h20_6 h20_7 (by decide +kernel)
private lemma h21_0 : C 21 0 9496797941 = true := by decide +kernel
private lemma h21_1 : C 21 1 (-230114027) = true := by decide +kernel
private lemma h21_2 : C 21 2 1432299 = true := by decide +kernel
private lemma h21_3 : C 21 3 2190 = true := by decide +kernel
private lemma h21_4 : C 21 4 (-209) = true := by decide +kernel
private lemma h21_5 : C 21 5 (-8) = true := by decide +kernel
private lemma h21_6 : C 21 6 (-1) = true := by decide +kernel
private lemma h21_7 : C 21 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_21 : B 21 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h21_0 h21_1 h21_2 h21_3 h21_4 h21_5 h21_6 h21_7 (by decide +kernel)
private lemma h22_0 : C 22 0 64326066712 = true := by decide +kernel
private lemma h22_1 : C 22 1 (-1249110679) = true := by decide +kernel
private lemma h22_2 : C 22 2 7755216 = true := by decide +kernel
private lemma h22_3 : C 22 3 46175 = true := by decide +kernel
private lemma h22_4 : C 22 4 (-521) = true := by decide +kernel
private lemma h22_5 : C 22 5 (-26) = true := by decide +kernel
private lemma h22_6 : C 22 6 (-1) = true := by decide +kernel
private lemma h22_7 : C 22 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_22 : B 22 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h22_0 h22_1 h22_2 h22_3 h22_4 h22_5 h22_6 h22_7 (by decide +kernel)
private lemma h23_0 : C 23 0 595445318498 = true := by decide +kernel
private lemma h23_1 : C 23 1 (-639384133) = true := by decide +kernel
private lemma h23_2 : C 23 2 (-11334202) = true := by decide +kernel
private lemma h23_3 : C 23 3 306426 = true := by decide +kernel
private lemma h23_4 : C 23 4 4825 = true := by decide +kernel
private lemma h23_5 : C 23 5 54 = true := by decide +kernel
private lemma h23_6 : C 23 6 (-1) = true := by decide +kernel
private lemma h23_7 : C 23 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_23 : B 23 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h23_0 h23_1 h23_2 h23_3 h23_4 h23_5 h23_6 h23_7 (by decide +kernel)
private lemma h24_0 : C 24 0 34651669348 = true := by decide +kernel
private lemma h24_1 : C 24 1 226913969 = true := by decide +kernel
private lemma h24_2 : C 24 2 (-2265533) = true := by decide +kernel
private lemma h24_3 : C 24 3 (-12724) = true := by decide +kernel
private lemma h24_4 : C 24 4 (-342) = true := by decide +kernel
private lemma h24_5 : C 24 5 (-15) = true := by decide +kernel
private lemma h24_6 : C 24 6 (-1) = true := by decide +kernel
private lemma h24_7 : C 24 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_24 : B 24 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h24_0 h24_1 h24_2 h24_3 h24_4 h24_5 h24_6 h24_7 (by decide +kernel)
private lemma h25_0 : C 25 0 228280413102 = true := by decide +kernel
private lemma h25_1 : C 25 1 1784213022 = true := by decide +kernel
private lemma h25_2 : C 25 2 (-14889516) = true := by decide +kernel
private lemma h25_3 : C 25 3 (-119114) = true := by decide +kernel
private lemma h25_4 : C 25 4 (-2781) = true := by decide +kernel
private lemma h25_5 : C 25 5 (-70) = true := by decide +kernel
private lemma h25_6 : C 25 6 1 = true := by decide +kernel
private lemma h25_7 : C 25 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_25 : B 25 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h25_0 h25_1 h25_2 h25_3 h25_4 h25_5 h25_6 h25_7 (by decide +kernel)
private lemma h26_0 : C 26 0 1854705079328 = true := by decide +kernel
private lemma h26_1 : C 26 1 18999047672 = true := by decide +kernel
private lemma h26_2 : C 26 2 (-42299021) = true := by decide +kernel
private lemma h26_3 : C 26 3 (-304133) = true := by decide +kernel
private lemma h26_4 : C 26 4 4462 = true := by decide +kernel
private lemma h26_5 : C 26 5 138 = true := by decide +kernel
private lemma h26_6 : C 26 6 (-3) = true := by decide +kernel
private lemma h26_7 : C 26 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_26 : B 26 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h26_0 h26_1 h26_2 h26_3 h26_4 h26_5 h26_6 h26_7 (by decide +kernel)
private lemma h27_0 : C 27 0 99939490663 = true := by decide +kernel
private lemma h27_1 : C 27 1 985194565 = true := by decide +kernel
private lemma h27_2 : C 27 2 1164902 = true := by decide +kernel
private lemma h27_3 : C 27 3 30108 = true := by decide +kernel
private lemma h27_4 : C 27 4 563 = true := by decide +kernel
private lemma h27_5 : C 27 5 (-21) = true := by decide +kernel
private lemma h27_6 : C 27 6 0 = true := by decide +kernel
private lemma h27_7 : C 27 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_27 : B 27 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h27_0 h27_1 h27_2 h27_3 h27_4 h27_5 h27_6 h27_7 (by decide +kernel)
private lemma h28_0 : C 28 0 645094762483 = true := by decide +kernel
private lemma h28_1 : C 28 1 6052523976 = true := by decide +kernel
private lemma h28_2 : C 28 2 11845979 = true := by decide +kernel
private lemma h28_3 : C 28 3 222354 = true := by decide +kernel
private lemma h28_4 : C 28 4 1587 = true := by decide +kernel
private lemma h28_5 : C 28 5 (-130) = true := by decide +kernel
private lemma h28_6 : C 28 6 4 = true := by decide +kernel
private lemma h28_7 : C 28 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_28 : B 28 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h28_0 h28_1 h28_2 h28_3 h28_4 h28_5 h28_6 h28_7 (by decide +kernel)
private lemma h29_0 : C 29 0 4754926575176 = true := by decide +kernel
private lemma h29_1 : C 29 1 28825048801 = true := by decide +kernel
private lemma h29_2 : C 29 2 110893348 = true := by decide +kernel
private lemma h29_3 : C 29 3 155166 = true := by decide +kernel
private lemma h29_4 : C 29 4 (-11911) = true := by decide +kernel
private lemma h29_5 : C 29 5 234 = true := by decide +kernel
private lemma h29_6 : C 29 6 (-4) = true := by decide +kernel
private lemma h29_7 : C 29 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_29 : B 29 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h29_0 h29_1 h29_2 h29_3 h29_4 h29_5 h29_6 h29_7 (by decide +kernel)
private lemma h30_0 : C 30 0 240922726109 = true := by decide +kernel
private lemma h30_1 : C 30 1 852251081 = true := by decide +kernel
private lemma h30_2 : C 30 2 2851936 = true := by decide +kernel
private lemma h30_3 : C 30 3 (-51075) = true := by decide +kernel
private lemma h30_4 : C 30 4 688 = true := by decide +kernel
private lemma h30_5 : C 30 5 (-22) = true := by decide +kernel
private lemma h30_6 : C 30 6 1 = true := by decide +kernel
private lemma h30_7 : C 30 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_30 : B 30 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h30_0 h30_1 h30_2 h30_3 h30_4 h30_5 h30_6 h30_7 (by decide +kernel)
private lemma h31_0 : C 31 0 1530377762735 = true := by decide +kernel
private lemma h31_1 : C 31 1 4388878301 = true := by decide +kernel
private lemma h31_2 : C 31 2 10723677 = true := by decide +kernel
private lemma h31_3 : C 31 3 (-323513) = true := by decide +kernel
private lemma h31_4 : C 31 4 5700 = true := by decide +kernel
private lemma h31_5 : C 31 5 (-176) = true := by decide +kernel
private lemma h31_6 : C 31 6 6 = true := by decide +kernel
private lemma h31_7 : C 31 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_31 : B 31 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h31_0 h31_1 h31_2 h31_3 h31_4 h31_5 h31_6 h31_7 (by decide +kernel)
private lemma h32_0 : C 32 0 10447019567393 = true := by decide +kernel
private lemma h32_1 : C 32 1 49809529 = true := by decide +kernel
private lemma h32_2 : C 32 2 (-97669636) = true := by decide +kernel
private lemma h32_3 : C 32 3 131783 = true := by decide +kernel
private lemma h32_4 : C 32 4 (-5419) = true := by decide +kernel
private lemma h32_5 : C 32 5 263 = true := by decide +kernel
private lemma h32_6 : C 32 6 (-4) = true := by decide +kernel
private lemma h32_7 : C 32 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_32 : B 32 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h32_0 h32_1 h32_2 h32_3 h32_4 h32_5 h32_6 h32_7 (by decide +kernel)
private lemma h33_0 : C 33 0 503108287232 = true := by decide +kernel
private lemma h33_1 : C 33 1 (-803656024) = true := by decide +kernel
private lemma h33_2 : C 33 2 (-6357994) = true := by decide +kernel
private lemma h33_3 : C 33 3 62978 = true := by decide +kernel
private lemma h33_4 : C 33 4 (-959) = true := by decide +kernel
private lemma h33_5 : C 33 5 (-12) = true := by decide +kernel
private lemma h33_6 : C 33 6 1 = true := by decide +kernel
private lemma h33_7 : C 33 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_33 : B 33 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h33_0 h33_1 h33_2 h33_3 h33_4 h33_5 h33_6 h33_7 (by decide +kernel)
private lemma h34_0 : C 34 0 3154559891908 = true := by decide +kernel
private lemma h34_1 : C 34 1 (-6002960101) = true := by decide +kernel
private lemma h34_2 : C 34 2 (-36208256) = true := by decide +kernel
private lemma h34_3 : C 34 3 352530 = true := by decide +kernel
private lemma h34_4 : C 34 4 (-3098) = true := by decide +kernel
private lemma h34_5 : C 34 5 (-153) = true := by decide +kernel
private lemma h34_6 : C 34 6 3 = true := by decide +kernel
private lemma h34_7 : C 34 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_34 : B 34 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h34_0 h34_1 h34_2 h34_3 h34_4 h34_5 h34_6 h34_7 (by decide +kernel)
private lemma h35_0 : C 35 0 18113724468191 = true := by decide +kernel
private lemma h35_1 : C 35 1 (-50952955017) = true := by decide +kernel
private lemma h35_2 : C 35 2 (-60196224) = true := by decide +kernel
private lemma h35_3 : C 35 3 (-182280) = true := by decide +kernel
private lemma h35_4 : C 35 4 16999 = true := by decide +kernel
private lemma h35_5 : C 35 5 88 = true := by decide +kernel
private lemma h35_6 : C 35 6 (-5) = true := by decide +kernel
private lemma h35_7 : C 35 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_35 : B 35 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h35_0 h35_1 h35_2 h35_3 h35_4 h35_5 h35_6 h35_7 (by decide +kernel)
private lemma h36_0 : C 36 0 2921990742168 = true := by decide +kernel
private lemma h36_1 : C 36 1 (-9310331123) = true := by decide +kernel
private lemma h36_2 : C 36 2 6609802 = true := by decide +kernel
private lemma h36_3 : C 36 3 (-168483) = true := by decide +kernel
private lemma h36_4 : C 36 4 (-889) = true := by decide +kernel
private lemma h36_5 : C 36 5 38 = true := by decide +kernel
private lemma h36_6 : C 36 6 2 = true := by decide +kernel
private lemma h36_7 : C 36 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_36 : B 36 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h36_0 h36_1 h36_2 h36_3 h36_4 h36_5 h36_6 h36_7 (by decide +kernel)
private lemma h37_0 : C 37 0 30086439803606 = true := by decide +kernel
private lemma h37_1 : C 37 1 (-97026032907) = true := by decide +kernel
private lemma h37_2 : C 37 2 107844406 = true := by decide +kernel
private lemma h37_3 : C 37 3 (-399429) = true := by decide +kernel
private lemma h37_4 : C 37 4 (-11375) = true := by decide +kernel
private lemma h37_5 : C 37 5 (-240) = true := by decide +kernel
private lemma h37_6 : C 37 6 (-6) = true := by decide +kernel
private lemma h37_7 : C 37 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_37 : B 37 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h37_0 h37_1 h37_2 h37_3 h37_4 h37_5 h37_6 h37_7 (by decide +kernel)
private lemma h38_0 : C 38 0 10734783077027 = true := by decide +kernel
private lemma h38_1 : C 38 1 (-33933612562) = true := by decide +kernel
private lemma h38_2 : C 38 2 34191439 = true := by decide +kernel
private lemma h38_3 : C 38 3 124582 = true := by decide +kernel
private lemma h38_4 : C 38 4 2118 = true := by decide +kernel
private lemma h38_5 : C 38 5 74 = true := by decide +kernel
private lemma h38_6 : C 38 6 2 = true := by decide +kernel
private lemma h38_7 : C 38 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_38 : B 38 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h38_0 h38_1 h38_2 h38_3 h38_4 h38_5 h38_6 h38_7 (by decide +kernel)
private lemma h39_0 : C 39 0 42811610104947 = true := by decide +kernel
private lemma h39_1 : C 39 1 (-132157814069) = true := by decide +kernel
private lemma h39_2 : C 39 2 138732605 = true := by decide +kernel
private lemma h39_3 : C 39 3 448972 = true := by decide +kernel
private lemma h39_4 : C 39 4 5032 = true := by decide +kernel
private lemma h39_5 : C 39 5 56 = true := by decide +kernel
private lemma h39_6 : C 39 6 (-3) = true := by decide +kernel
private lemma h39_7 : C 39 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_39 : B 39 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h39_0 h39_1 h39_2 h39_3 h39_4 h39_5 h39_6 h39_7 (by decide +kernel)
private lemma h40_0 : C 40 0 2845195766157 = true := by decide +kernel
private lemma h40_1 : C 40 1 (-8681285290) = true := by decide +kernel
private lemma h40_2 : C 40 2 10552395 = true := by decide +kernel
private lemma h40_3 : C 40 3 43913 = true := by decide +kernel
private lemma h40_4 : C 40 4 439 = true := by decide +kernel
private lemma h40_5 : C 40 5 2 = true := by decide +kernel
private lemma h40_6 : C 40 6 (-1) = true := by decide +kernel
private lemma h40_7 : C 40 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_40 : B 40 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h40_0 h40_1 h40_2 h40_3 h40_4 h40_5 h40_6 h40_7 (by decide +kernel)
private lemma h41_0 : C 41 0 61364039307419 = true := by decide +kernel
private lemma h41_1 : C 41 1 (-186816543785) = true := by decide +kernel
private lemma h41_2 : C 41 2 241245672 = true := by decide +kernel
private lemma h41_3 : C 41 3 1739041 = true := by decide +kernel
private lemma h41_4 : C 41 4 (-3845) = true := by decide +kernel
private lemma h41_5 : C 41 5 (-530) = true := by decide +kernel
private lemma h41_6 : C 41 6 16 = true := by decide +kernel
private lemma h41_7 : C 41 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_41 : B 41 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h41_0 h41_1 h41_2 h41_3 h41_4 h41_5 h41_6 h41_7 (by decide +kernel)
private lemma h42_0 : C 42 0 2524898467852 = true := by decide +kernel
private lemma h42_1 : C 42 1 (-7728415356) = true := by decide +kernel
private lemma h42_2 : C 42 2 6958066 = true := by decide +kernel
private lemma h42_3 : C 42 3 41296 = true := by decide +kernel
private lemma h42_4 : C 42 4 (-2911) = true := by decide +kernel
private lemma h42_5 : C 42 5 5 = true := by decide +kernel
private lemma h42_6 : C 42 6 1 = true := by decide +kernel
private lemma h42_7 : C 42 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_42 : B 42 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h42_0 h42_1 h42_2 h42_3 h42_4 h42_5 h42_6 h42_7 (by decide +kernel)
private lemma h43_0 : C 43 0 15219599988133 = true := by decide +kernel
private lemma h43_1 : C 43 1 (-46787103258) = true := by decide +kernel
private lemma h43_2 : C 43 2 23335657 = true := by decide +kernel
private lemma h43_3 : C 43 3 (-105310) = true := by decide +kernel
private lemma h43_4 : C 43 4 (-23412) = true := by decide +kernel
private lemma h43_5 : C 43 5 381 = true := by decide +kernel
private lemma h43_6 : C 43 6 (-5) = true := by decide +kernel
private lemma h43_7 : C 43 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_43 : B 43 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h43_0 h43_1 h43_2 h43_3 h43_4 h43_5 h43_6 h43_7 (by decide +kernel)
private lemma h44_0 : C 44 0 80784763183095 = true := by decide +kernel
private lemma h44_1 : C 44 1 (-255330259154) = true := by decide +kernel
private lemma h44_2 : C 44 2 (-1193958000) = true := by decide +kernel
private lemma h44_3 : C 44 3 (-13192647) = true := by decide +kernel
private lemma h44_4 : C 44 4 163530 = true := by decide +kernel
private lemma h44_5 : C 44 5 (-3211) = true := by decide +kernel
private lemma h44_6 : C 44 6 101 = true := by decide +kernel
private lemma h44_7 : C 44 7 (-2) = true := by decide +kernel
private lemma cap49152RBlk_chk_44 : B 44 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h44_0 h44_1 h44_2 h44_3 h44_4 h44_5 h44_6 h44_7 (by decide +kernel)
private lemma h45_0 : C 45 0 3238485100378 = true := by decide +kernel
private lemma h45_1 : C 45 1 (-10244812475) = true := by decide +kernel
private lemma h45_2 : C 45 2 (-114430288) = true := by decide +kernel
private lemma h45_3 : C 45 3 (-343160) = true := by decide +kernel
private lemma h45_4 : C 45 4 15276 = true := by decide +kernel
private lemma h45_5 : C 45 5 (-338) = true := by decide +kernel
private lemma h45_6 : C 45 6 (-3) = true := by decide +kernel
private lemma h45_7 : C 45 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_45 : B 45 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h45_0 h45_1 h45_2 h45_3 h45_4 h45_5 h45_6 h45_7 (by decide +kernel)
private lemma h46_0 : C 46 0 19399636635962 = true := by decide +kernel
private lemma h46_1 : C 46 1 (-60071275783) = true := by decide +kernel
private lemma h46_2 : C 46 2 (-784458809) = true := by decide +kernel
private lemma h46_3 : C 46 3 351756 = true := by decide +kernel
private lemma h46_4 : C 46 4 43906 = true := by decide +kernel
private lemma h46_5 : C 46 5 97 = true := by decide +kernel
private lemma h46_6 : C 46 6 (-115) = true := by decide +kernel
private lemma h46_7 : C 46 7 6 = true := by decide +kernel
private lemma cap49152RBlk_chk_46 : B 46 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h46_0 h46_1 h46_2 h46_3 h46_4 h46_5 h46_6 h46_7 (by decide +kernel)
private lemma h47_0 : C 47 0 99929423307994 = true := by decide +kernel
private lemma h47_1 : C 47 1 (-145009750742) = true := by decide +kernel
private lemma h47_2 : C 47 2 (-2762578358) = true := by decide +kernel
private lemma h47_3 : C 47 3 53889877 = true := by decide +kernel
private lemma h47_4 : C 47 4 (-598368) = true := by decide +kernel
private lemma h47_5 : C 47 5 (-4486) = true := by decide +kernel
private lemma h47_6 : C 47 6 313 = true := by decide +kernel
private lemma h47_7 : C 47 7 11 = true := by decide +kernel
private lemma cap49152RBlk_chk_47 : B 47 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h47_0 h47_1 h47_2 h47_3 h47_4 h47_5 h47_6 h47_7 (by decide +kernel)
private lemma h48_0 : C 48 0 3909353521452 = true := by decide +kernel
private lemma h48_1 : C 48 1 6787796987 = true := by decide +kernel
private lemma h48_2 : C 48 2 122728508 = true := by decide +kernel
private lemma h48_3 : C 48 3 397919 = true := by decide +kernel
private lemma h48_4 : C 48 4 52246 = true := by decide +kernel
private lemma h48_5 : C 48 5 (-2139) = true := by decide +kernel
private lemma h48_6 : C 48 6 (-66) = true := by decide +kernel
private lemma h48_7 : C 48 7 1 = true := by decide +kernel
private lemma cap49152RBlk_chk_48 : B 48 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h48_0 h48_1 h48_2 h48_3 h48_4 h48_5 h48_6 h48_7 (by decide +kernel)
private lemma h49_0 : C 49 0 16360820083958 = true := by decide +kernel
private lemma h49_1 : C 49 1 46409743835 = true := by decide +kernel
private lemma h49_2 : C 49 2 847288955 = true := by decide +kernel
private lemma h49_3 : C 49 3 (-3501491) = true := by decide +kernel
private lemma h49_4 : C 49 4 322408 = true := by decide +kernel
private lemma h49_5 : C 49 5 (-6432) = true := by decide +kernel
private lemma h49_6 : C 49 6 (-403) = true := by decide +kernel
private lemma h49_7 : C 49 7 (-6) = true := by decide +kernel
private lemma cap49152RBlk_chk_49 : B 49 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h49_0 h49_1 h49_2 h49_3 h49_4 h49_5 h49_6 h49_7 (by decide +kernel)
private lemma h50_0 : C 50 0 115279877714835 = true := by decide +kernel
private lemma h50_1 : C 50 1 1750387932692 = true := by decide +kernel
private lemma h50_2 : C 50 2 19399487212 = true := by decide +kernel
private lemma h50_3 : C 50 3 (-158228079) = true := by decide +kernel
private lemma h50_4 : C 50 4 (-741942) = true := by decide +kernel
private lemma h50_5 : C 50 5 25541 = true := by decide +kernel
private lemma h50_6 : C 50 6 754 = true := by decide +kernel
private lemma h50_7 : C 50 7 13 = true := by decide +kernel
private lemma cap49152RBlk_chk_50 : B 50 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h50_0 h50_1 h50_2 h50_3 h50_4 h50_5 h50_6 h50_7 (by decide +kernel)
private lemma h51_0 : C 51 0 8393480219683 = true := by decide +kernel
private lemma h51_1 : C 51 1 273072048149 = true := by decide +kernel
private lemma h51_2 : C 51 2 1576046776 = true := by decide +kernel
private lemma h51_3 : C 51 3 1443182 = true := by decide +kernel
private lemma h51_4 : C 51 4 (-427099) = true := by decide +kernel
private lemma h51_5 : C 51 5 (-12763) = true := by decide +kernel
private lemma h51_6 : C 51 6 (-476) = true := by decide +kernel
private lemma h51_7 : C 51 7 (-26) = true := by decide +kernel
private lemma cap49152RBlk_chk_51 : B 51 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h51_0 h51_1 h51_2 h51_3 h51_4 h51_5 h51_6 h51_7 (by decide +kernel)
private lemma h52_0 : C 52 0 3584295025801 = true := by decide +kernel
private lemma h52_1 : C 52 1 124550496949 = true := by decide +kernel
private lemma h52_2 : C 52 2 629649125 = true := by decide +kernel
private lemma h52_3 : C 52 3 2096267 = true := by decide +kernel
private lemma h52_4 : C 52 4 (-172771) = true := by decide +kernel
private lemma h52_5 : C 52 5 (-5840) = true := by decide +kernel
private lemma h52_6 : C 52 6 (-230) = true := by decide +kernel
private lemma h52_7 : C 52 7 (-13) = true := by decide +kernel
private lemma cap49152RBlk_chk_52 : B 52 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h52_0 h52_1 h52_2 h52_3 h52_4 h52_5 h52_6 h52_7 (by decide +kernel)
private lemma h53_0 : C 53 0 115824353066351 = true := by decide +kernel
private lemma h53_1 : C 53 1 7059645536701 = true := by decide +kernel
private lemma h53_2 : C 53 2 (-11723030545) = true := by decide +kernel
private lemma h53_3 : C 53 3 374395115 = true := by decide +kernel
private lemma h53_4 : C 53 4 4659096 = true := by decide +kernel
private lemma h53_5 : C 53 5 94495 = true := by decide +kernel
private lemma h53_6 : C 53 6 2621 = true := by decide +kernel
private lemma h53_7 : C 53 7 15 = true := by decide +kernel
private lemma cap49152RBlk_chk_53 : B 53 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h53_0 h53_1 h53_2 h53_3 h53_4 h53_5 h53_6 h53_7 (by decide +kernel)
private lemma h54_0 : C 54 0 32223786016365 = true := by decide +kernel
private lemma h54_1 : C 54 1 3080152268618 = true := by decide +kernel
private lemma h54_2 : C 54 2 (-17526387763) = true := by decide +kernel
private lemma h54_3 : C 54 3 (-913132) = true := by decide +kernel
private lemma h54_4 : C 54 4 682871 = true := by decide +kernel
private lemma h54_5 : C 54 5 (-26640) = true := by decide +kernel
private lemma h54_6 : C 54 6 (-3786) = true := by decide +kernel
private lemma h54_7 : C 54 7 (-174) = true := by decide +kernel
private lemma cap49152RBlk_chk_54 : B 54 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h54_0 h54_1 h54_2 h54_3 h54_4 h54_5 h54_6 h54_7 (by decide +kernel)
private lemma h55_0 : C 55 0 80131555759299 = true := by decide +kernel
private lemma h55_1 : C 55 1 9072998198311 = true := by decide +kernel
private lemma h55_2 : C 55 2 (-49697072713) = true := by decide +kernel
private lemma h55_3 : C 55 3 (-536325065) = true := by decide +kernel
private lemma h55_4 : C 55 4 (-9818107) = true := by decide +kernel
private lemma h55_5 : C 55 5 (-178242) = true := by decide +kernel
private lemma h55_6 : C 55 6 4479 = true := by decide +kernel
private lemma h55_7 : C 55 7 316 = true := by decide +kernel
private lemma cap49152RBlk_chk_55 : B 55 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h55_0 h55_1 h55_2 h55_3 h55_4 h55_5 h55_6 h55_7 (by decide +kernel)
private lemma h56_0 : C 56 0 62165400015433 = true := by decide +kernel
private lemma h56_1 : C 56 1 6891877064976 = true := by decide +kernel
private lemma h56_2 : C 56 2 (-8368208879) = true := by decide +kernel
private lemma h56_3 : C 56 3 (-268507971) = true := by decide +kernel
private lemma h56_4 : C 56 4 3001434 = true := by decide +kernel
private lemma h56_5 : C 56 5 305694 = true := by decide +kernel
private lemma h56_6 : C 56 6 (-3639) = true := by decide +kernel
private lemma h56_7 : C 56 7 (-381) = true := by decide +kernel
private lemma cap49152RBlk_chk_56 : B 56 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h56_0 h56_1 h56_2 h56_3 h56_4 h56_5 h56_6 h56_7 (by decide +kernel)
private lemma h57_0 : C 57 0 47433772280795 = true := by decide +kernel
private lemma h57_1 : C 57 1 3945190470300 = true := by decide +kernel
private lemma h57_2 : C 57 2 26082156065 = true := by decide +kernel
private lemma h57_3 : C 57 3 307704314 = true := by decide +kernel
private lemma h57_4 : C 57 4 10312372 = true := by decide +kernel
private lemma h57_5 : C 57 5 (-90972) = true := by decide +kernel
private lemma h57_6 : C 57 6 (-7199) = true := by decide +kernel
private lemma h57_7 : C 57 7 615 = true := by decide +kernel
private lemma cap49152RBlk_chk_57 : B 57 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h57_0 h57_1 h57_2 h57_3 h57_4 h57_5 h57_6 h57_7 (by decide +kernel)
private lemma h58_0 : C 58 0 101993757501183 = true := by decide +kernel
private lemma h58_1 : C 58 1 1789765826464 = true := by decide +kernel
private lemma h58_2 : C 58 2 114817480331 = true := by decide +kernel
private lemma h58_3 : C 58 3 1110195793 = true := by decide +kernel
private lemma h58_4 : C 58 4 (-8185606) = true := by decide +kernel
private lemma h58_5 : C 58 5 (-268758) = true := by decide +kernel
private lemma h58_6 : C 58 6 15291 = true := by decide +kernel
private lemma h58_7 : C 58 7 (-715) = true := by decide +kernel
private lemma cap49152RBlk_chk_58 : B 58 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h58_0 h58_1 h58_2 h58_3 h58_4 h58_5 h58_6 h58_7 (by decide +kernel)
private lemma h59_0 : C 59 0 11972080909298 = true := by decide +kernel
private lemma h59_1 : C 59 1 (-458708870451) = true := by decide +kernel
private lemma h59_2 : C 59 2 13505435661 = true := by decide +kernel
private lemma h59_3 : C 59 3 42088787 = true := by decide +kernel
private lemma h59_4 : C 59 4 (-3305314) = true := by decide +kernel
private lemma h59_5 : C 59 5 86151 = true := by decide +kernel
private lemma h59_6 : C 59 6 (-3147) = true := by decide +kernel
private lemma h59_7 : C 59 7 198 = true := by decide +kernel
private lemma cap49152RBlk_chk_59 : B 59 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h59_0 h59_1 h59_2 h59_3 h59_4 h59_5 h59_6 h59_7 (by decide +kernel)
private lemma h60_0 : C 60 0 121426807344052 = true := by decide +kernel
private lemma h60_1 : C 60 1 (-11698000126442) = true := by decide +kernel
private lemma h60_2 : C 60 2 66752158170 = true := by decide +kernel
private lemma h60_3 : C 60 3 (-1031844940) = true := by decide +kernel
private lemma h60_4 : C 60 4 (-3674300) = true := by decide +kernel
private lemma h60_5 : C 60 5 261356 = true := by decide +kernel
private lemma h60_6 : C 60 6 (-4850) = true := by decide +kernel
private lemma h60_7 : C 60 7 (-292) = true := by decide +kernel
private lemma cap49152RBlk_chk_60 : B 60 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h60_0 h60_1 h60_2 h60_3 h60_4 h60_5 h60_6 h60_7 (by decide +kernel)
private lemma h61_0 : C 61 0 34771969778312 = true := by decide +kernel
private lemma h61_1 : C 61 1 (-5273183296952) = true := by decide +kernel
private lemma h61_2 : C 61 2 (-9563473449) = true := by decide +kernel
private lemma h61_3 : C 61 3 (-472896934) = true := by decide +kernel
private lemma h61_4 : C 61 4 9266128 = true := by decide +kernel
private lemma h61_5 : C 61 5 (-279215) = true := by decide +kernel
private lemma h61_6 : C 61 6 10410 = true := by decide +kernel
private lemma h61_7 : C 61 7 (-170) = true := by decide +kernel
private lemma cap49152RBlk_chk_61 : B 61 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h61_0 h61_1 h61_2 h61_3 h61_4 h61_5 h61_6 h61_7 (by decide +kernel)
private lemma h62_0 : C 62 0 90865299246840 = true := by decide +kernel
private lemma h62_1 : C 62 1 (-16359214353742) = true := by decide +kernel
private lemma h62_2 : C 62 2 (-72251292359) = true := by decide +kernel
private lemma h62_3 : C 62 3 (-594795405) = true := by decide +kernel
private lemma h62_4 : C 62 4 15327078 = true := by decide +kernel
private lemma h62_5 : C 62 5 (-223895) = true := by decide +kernel
private lemma h62_6 : C 62 6 (-10197) = true := by decide +kernel
private lemma h62_7 : C 62 7 1201 = true := by decide +kernel
private lemma cap49152RBlk_chk_62 : B 62 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h62_0 h62_1 h62_2 h62_3 h62_4 h62_5 h62_6 h62_7 (by decide +kernel)
private lemma h63_0 : C 63 0 89066827466541 = true := by decide +kernel
private lemma h63_1 : C 63 1 (-18015503724754) = true := by decide +kernel
private lemma h63_2 : C 63 2 (-98681754948) = true := by decide +kernel
private lemma h63_3 : C 63 3 567522567 = true := by decide +kernel
private lemma h63_4 : C 63 4 (-13159258) = true := by decide +kernel
private lemma h63_5 : C 63 5 576995 = true := by decide +kernel
private lemma h63_6 : C 63 6 (-10912) = true := by decide +kernel
private lemma h63_7 : C 63 7 (-973) = true := by decide +kernel
private lemma cap49152RBlk_chk_63 : B 63 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h63_0 h63_1 h63_2 h63_3 h63_4 h63_5 h63_6 h63_7 (by decide +kernel)
private lemma h64_0 : C 64 0 34031738608369 = true := by decide +kernel
private lemma h64_1 : C 64 1 (-7021912455381) = true := by decide +kernel
private lemma h64_2 : C 64 2 (-34820207391) = true := by decide +kernel
private lemma h64_3 : C 64 3 383416820 = true := by decide +kernel
private lemma h64_4 : C 64 4 (-7845164) = true := by decide +kernel
private lemma h64_5 : C 64 5 108728 = true := by decide +kernel
private lemma h64_6 : C 64 6 7365 = true := by decide +kernel
private lemma h64_7 : C 64 7 (-201) = true := by decide +kernel
private lemma cap49152RBlk_chk_64 : B 64 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h64_0 h64_1 h64_2 h64_3 h64_4 h64_5 h64_6 h64_7 (by decide +kernel)
private lemma h65_0 : C 65 0 114972008603096 = true := by decide +kernel
private lemma h65_1 : C 65 1 (-22914276707987) = true := by decide +kernel
private lemma h65_2 : C 65 2 (-76404684099) = true := by decide +kernel
private lemma h65_3 : C 65 3 998060240 = true := by decide +kernel
private lemma h65_4 : C 65 4 (-8539399) = true := by decide +kernel
private lemma h65_5 : C 65 5 (-421448) = true := by decide +kernel
private lemma h65_6 : C 65 6 11545 = true := by decide +kernel
private lemma h65_7 : C 65 7 985 = true := by decide +kernel
private lemma cap49152RBlk_chk_65 : B 65 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h65_0 h65_1 h65_2 h65_3 h65_4 h65_5 h65_6 h65_7 (by decide +kernel)
private lemma h66_0 : C 66 0 25266017570259 = true := by decide +kernel
private lemma h66_1 : C 66 1 (-4719622764918) = true := by decide +kernel
private lemma h66_2 : C 66 2 (-7233509756) = true := by decide +kernel
private lemma h66_3 : C 66 3 71874802 = true := by decide +kernel
private lemma h66_4 : C 66 4 2397715 = true := by decide +kernel
private lemma h66_5 : C 66 5 (-97408) = true := by decide +kernel
private lemma h66_6 : C 66 6 (-4090) = true := by decide +kernel
private lemma h66_7 : C 66 7 (-65) = true := by decide +kernel
private lemma cap49152RBlk_chk_66 : B 66 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h66_0 h66_1 h66_2 h66_3 h66_4 h66_5 h66_6 h66_7 (by decide +kernel)
private lemma h67_0 : C 67 0 79623525897244 = true := by decide +kernel
private lemma h67_1 : C 67 1 (-13947944405814) = true := by decide +kernel
private lemma h67_2 : C 67 2 (-7768092666) = true := by decide +kernel
private lemma h67_3 : C 67 3 (-59000182) = true := by decide +kernel
private lemma h67_4 : C 67 4 9088510 = true := by decide +kernel
private lemma h67_5 : C 67 5 (-20034) = true := by decide +kernel
private lemma h67_6 : C 67 6 (-9023) = true := by decide +kernel
private lemma h67_7 : C 67 7 (-525) = true := by decide +kernel
private lemma cap49152RBlk_chk_67 : B 67 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h67_0 h67_1 h67_2 h67_3 h67_4 h67_5 h67_6 h67_7 (by decide +kernel)
private lemma h68_0 : C 68 0 80722553944232 = true := by decide +kernel
private lemma h68_1 : C 68 1 (-13039706458322) = true := by decide +kernel
private lemma h68_2 : C 68 2 (-4427131329) = true := by decide +kernel
private lemma h68_3 : C 68 3 (-128523052) = true := by decide +kernel
private lemma h68_4 : C 68 4 3724783 = true := by decide +kernel
private lemma h68_5 : C 68 5 110359 = true := by decide +kernel
private lemma h68_6 : C 68 6 2039 = true := by decide +kernel
private lemma h68_7 : C 68 7 40 = true := by decide +kernel
private lemma cap49152RBlk_chk_68 : B 68 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h68_0 h68_1 h68_2 h68_3 h68_4 h68_5 h68_6 h68_7 (by decide +kernel)
private lemma h69_0 : C 69 0 15291411461639 = true := by decide +kernel
private lemma h69_1 : C 69 1 (-2427414759833) = true := by decide +kernel
private lemma h69_2 : C 69 2 (-2422573921) = true := by decide +kernel
private lemma h69_3 : C 69 3 (-2126486) = true := by decide +kernel
private lemma h69_4 : C 69 4 369053 = true := by decide +kernel
private lemma h69_5 : C 69 5 6241 = true := by decide +kernel
private lemma h69_6 : C 69 6 128 = true := by decide +kernel
private lemma h69_7 : C 69 7 5 = true := by decide +kernel
private lemma cap49152RBlk_chk_69 : B 69 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h69_0 h69_1 h69_2 h69_3 h69_4 h69_5 h69_6 h69_7 (by decide +kernel)
private lemma h70_0 : C 70 0 89932799212255 = true := by decide +kernel
private lemma h70_1 : C 70 1 (-14874597411501) = true := by decide +kernel
private lemma h70_2 : C 70 2 (-28549615570) = true := by decide +kernel
private lemma h70_3 : C 70 3 54544641 = true := by decide +kernel
private lemma h70_4 : C 70 4 5901323 = true := by decide +kernel
private lemma h70_5 : C 70 5 103508 = true := by decide +kernel
private lemma h70_6 : C 70 6 2172 = true := by decide +kernel
private lemma h70_7 : C 70 7 124 = true := by decide +kernel
private lemma cap49152RBlk_chk_70 : B 70 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h70_0 h70_1 h70_2 h70_3 h70_4 h70_5 h70_6 h70_7 (by decide +kernel)
private lemma h71_0 : C 71 0 48232890007941 = true := by decide +kernel
private lemma h71_1 : C 71 1 (-8932971655849) = true := by decide +kernel
private lemma h71_2 : C 71 2 (-21244622393) = true := by decide +kernel
private lemma h71_3 : C 71 3 (-78136568) = true := by decide +kernel
private lemma h71_4 : C 71 4 5476385 = true := by decide +kernel
private lemma h71_5 : C 71 5 182407 = true := by decide +kernel
private lemma h71_6 : C 71 6 7071 = true := by decide +kernel
private lemma h71_7 : C 71 7 336 = true := by decide +kernel
private lemma cap49152RBlk_chk_71 : B 71 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h71_0 h71_1 h71_2 h71_3 h71_4 h71_5 h71_6 h71_7 (by decide +kernel)
private lemma h72_0 : C 72 0 38364819789008 = true := by decide +kernel
private lemma h72_1 : C 72 1 (-7836785494876) = true := by decide +kernel
private lemma h72_2 : C 72 2 (-15400632882) = true := by decide +kernel
private lemma h72_3 : C 72 3 (-196552166) = true := by decide +kernel
private lemma h72_4 : C 72 4 3188055 = true := by decide +kernel
private lemma h72_5 : C 72 5 151599 = true := by decide +kernel
private lemma h72_6 : C 72 6 5931 = true := by decide +kernel
private lemma h72_7 : C 72 7 157 = true := by decide +kernel
private lemma cap49152RBlk_chk_72 : B 72 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h72_0 h72_1 h72_2 h72_3 h72_4 h72_5 h72_6 h72_7 (by decide +kernel)
private lemma h73_0 : C 73 0 84818482912213 = true := by decide +kernel
private lemma h73_1 : C 73 1 (-20037873325781) = true := by decide +kernel
private lemma h73_2 : C 73 2 (-14870912976) = true := by decide +kernel
private lemma h73_3 : C 73 3 (-877369979) = true := by decide +kernel
private lemma h73_4 : C 73 4 (-4366691) = true := by decide +kernel
private lemma h73_5 : C 73 5 (-14714) = true := by decide +kernel
private lemma h73_6 : C 73 6 (-4926) = true := by decide +kernel
private lemma h73_7 : C 73 7 (-716) = true := by decide +kernel
private lemma cap49152RBlk_chk_73 : B 73 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h73_0 h73_1 h73_2 h73_3 h73_4 h73_5 h73_6 h73_7 (by decide +kernel)
private lemma h74_0 : C 74 0 35151332950641 = true := by decide +kernel
private lemma h74_1 : C 74 1 (-9439151274451) = true := by decide +kernel
private lemma h74_2 : C 74 2 5230679521 = true := by decide +kernel
private lemma h74_3 : C 74 3 (-476274984) = true := by decide +kernel
private lemma h74_4 : C 74 4 (-7029709) = true := by decide +kernel
private lemma h74_5 : C 74 5 (-197925) = true := by decide +kernel
private lemma h74_6 : C 74 6 (-9999) = true := by decide +kernel
private lemma h74_7 : C 74 7 (-437) = true := by decide +kernel
private lemma cap49152RBlk_chk_74 : B 74 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h74_0 h74_1 h74_2 h74_3 h74_4 h74_5 h74_6 h74_7 (by decide +kernel)
private lemma h75_0 : C 75 0 48313676849677 = true := by decide +kernel
private lemma h75_1 : C 75 1 (-14009041294194) = true := by decide +kernel
private lemma h75_2 : C 75 2 19370287068 = true := by decide +kernel
private lemma h75_3 : C 75 3 (-654810201) = true := by decide +kernel
private lemma h75_4 : C 75 4 (-12687982) = true := by decide +kernel
private lemma h75_5 : C 75 5 (-374593) = true := by decide +kernel
private lemma h75_6 : C 75 6 (-14230) = true := by decide +kernel
private lemma h75_7 : C 75 7 (-202) = true := by decide +kernel
private lemma cap49152RBlk_chk_75 : B 75 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h75_0 h75_1 h75_2 h75_3 h75_4 h75_5 h75_6 h75_7 (by decide +kernel)
private lemma h76_0 : C 76 0 81516435400683 = true := by decide +kernel
private lemma h76_1 : C 76 1 (-26052873401753) = true := by decide +kernel
private lemma h76_2 : C 76 2 61188717627 = true := by decide +kernel
private lemma h76_3 : C 76 3 (-844040762) = true := by decide +kernel
private lemma h76_4 : C 76 4 (-20501114) = true := by decide +kernel
private lemma h76_5 : C 76 5 (-503143) = true := by decide +kernel
private lemma h76_6 : C 76 6 (-4957) = true := by decide +kernel
private lemma h76_7 : C 76 7 915 = true := by decide +kernel
private lemma cap49152RBlk_chk_76 : B 76 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h76_0 h76_1 h76_2 h76_3 h76_4 h76_5 h76_6 h76_7 (by decide +kernel)
private lemma h77_0 : C 77 0 38163919208358 = true := by decide +kernel
private lemma h77_1 : C 77 1 (-13078805464934) = true := by decide +kernel
private lemma h77_2 : C 77 2 37795455952 = true := by decide +kernel
private lemma h77_3 : C 77 3 (-207764505) = true := by decide +kernel
private lemma h77_4 : C 77 4 (-5844419) = true := by decide +kernel
private lemma h77_5 : C 77 5 (-49556) = true := by decide +kernel
private lemma h77_6 : C 77 6 8217 = true := by decide +kernel
private lemma h77_7 : C 77 7 563 = true := by decide +kernel
private lemma cap49152RBlk_chk_77 : B 77 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h77_0 h77_1 h77_2 h77_3 h77_4 h77_5 h77_6 h77_7 (by decide +kernel)
private lemma h78_0 : C 78 0 40492028321464 = true := by decide +kernel
private lemma h78_1 : C 78 1 (-14377462181965) = true := by decide +kernel
private lemma h78_2 : C 78 2 43781647325 = true := by decide +kernel
private lemma h78_3 : C 78 3 (-74907428) = true := by decide +kernel
private lemma h78_4 : C 78 4 (-2426063) = true := by decide +kernel
private lemma h78_5 : C 78 5 96162 = true := by decide +kernel
private lemma h78_6 : C 78 6 12711 = true := by decide +kernel
private lemma h78_7 : C 78 7 349 = true := by decide +kernel
private lemma cap49152RBlk_chk_78 : B 78 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h78_0 h78_1 h78_2 h78_3 h78_4 h78_5 h78_6 h78_7 (by decide +kernel)
private lemma h79_0 : C 79 0 50436324320997 = true := by decide +kernel
private lemma h79_1 : C 79 1 (-18500462257977) = true := by decide +kernel
private lemma h79_2 : C 79 2 56570717412 = true := by decide +kernel
private lemma h79_3 : C 79 3 94108316 = true := by decide +kernel
private lemma h79_4 : C 79 4 2210123 = true := by decide +kernel
private lemma h79_5 : C 79 5 277233 = true := by decide +kernel
private lemma h79_6 : C 79 6 15165 = true := by decide +kernel
private lemma h79_7 : C 79 7 (-82) = true := by decide +kernel
private lemma cap49152RBlk_chk_79 : B 79 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h79_0 h79_1 h79_2 h79_3 h79_4 h79_5 h79_6 h79_7 (by decide +kernel)
private lemma h80_0 : C 80 0 24187857531283 = true := by decide +kernel
private lemma h80_1 : C 80 1 (-9062992809269) = true := by decide +kernel
private lemma h80_2 : C 80 2 26863811416 = true := by decide +kernel
private lemma h80_3 : C 80 3 103241416 = true := by decide +kernel
private lemma h80_4 : C 80 4 2711081 = true := by decide +kernel
private lemma h80_5 : C 80 5 163108 = true := by decide +kernel
private lemma h80_6 : C 80 6 5106 = true := by decide +kernel
private lemma h80_7 : C 80 7 (-211) = true := by decide +kernel
private lemma cap49152RBlk_chk_80 : B 80 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h80_0 h80_1 h80_2 h80_3 h80_4 h80_5 h80_6 h80_7 (by decide +kernel)
private lemma h81_0 : C 81 0 10194165731085 = true := by decide +kernel
private lemma h81_1 : C 81 1 (-3851113659521) = true := by decide +kernel
private lemma h81_2 : C 81 2 11133423288 = true := by decide +kernel
private lemma h81_3 : C 81 3 51873371 = true := by decide +kernel
private lemma h81_4 : C 81 4 1375939 = true := by decide +kernel
private lemma h81_5 : C 81 5 69581 = true := by decide +kernel
private lemma h81_6 : C 81 6 1561 = true := by decide +kernel
private lemma h81_7 : C 81 7 (-110) = true := by decide +kernel
private lemma cap49152RBlk_chk_81 : B 81 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h81_0 h81_1 h81_2 h81_3 h81_4 h81_5 h81_6 h81_7 (by decide +kernel)
private lemma h82_0 : C 82 0 (-40033250452) = true := by decide +kernel
private lemma h82_1 : C 82 1 15295831194 = true := by decide +kernel
private lemma h82_2 : C 82 2 (-41796227) = true := by decide +kernel
private lemma h82_3 : C 82 3 (-236860) = true := by decide +kernel
private lemma h82_4 : C 82 4 (-6268) = true := by decide +kernel
private lemma h82_5 : C 82 5 (-251) = true := by decide +kernel
private lemma h82_6 : C 82 6 (-3) = true := by decide +kernel
private lemma h82_7 : C 82 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_82 : B 82 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h82_0 h82_1 h82_2 h82_3 h82_4 h82_5 h82_6 h82_7 (by decide +kernel)
private lemma h83_0 : C 83 0 (-10656667483) = true := by decide +kernel
private lemma h83_1 : C 83 1 4112110057 = true := by decide +kernel
private lemma h83_2 : C 83 2 (-10463685) = true := by decide +kernel
private lemma h83_3 : C 83 3 (-66986) = true := by decide +kernel
private lemma h83_4 : C 83 4 (-1750) = true := by decide +kernel
private lemma h83_5 : C 83 5 (-56) = true := by decide +kernel
private lemma h83_6 : C 83 6 0 = true := by decide +kernel
private lemma h83_7 : C 83 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_83 : B 83 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h83_0 h83_1 h83_2 h83_3 h83_4 h83_5 h83_6 h83_7 (by decide +kernel)
private lemma h84_0 : C 84 0 (-55179942985) = true := by decide +kernel
private lemma h84_1 : C 84 1 21489840799 = true := by decide +kernel
private lemma h84_2 : C 84 2 (-48911786) = true := by decide +kernel
private lemma h84_3 : C 84 3 (-314075) = true := by decide +kernel
private lemma h84_4 : C 84 4 (-7971) = true := by decide +kernel
private lemma h84_5 : C 84 5 (-184) = true := by decide +kernel
private lemma h84_6 : C 84 6 5 = true := by decide +kernel
private lemma h84_7 : C 84 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_84 : B 84 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h84_0 h84_1 h84_2 h84_3 h84_4 h84_5 h84_6 h84_7 (by decide +kernel)
private lemma h85_0 : C 85 0 (-51008126326) = true := by decide +kernel
private lemma h85_1 : C 85 1 20071705126 = true := by decide +kernel
private lemma h85_2 : C 85 2 (-37952400) = true := by decide +kernel
private lemma h85_3 : C 85 3 (-168966) = true := by decide +kernel
private lemma h85_4 : C 85 4 (-4313) = true := by decide +kernel
private lemma h85_5 : C 85 5 (-56) = true := by decide +kernel
private lemma h85_6 : C 85 6 4 = true := by decide +kernel
private lemma h85_7 : C 85 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_85 : B 85 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h85_0 h85_1 h85_2 h85_3 h85_4 h85_5 h85_6 h85_7 (by decide +kernel)
private lemma h86_0 : C 86 0 (-26736359417) = true := by decide +kernel
private lemma h86_1 : C 86 1 10578417872 = true := by decide +kernel
private lemma h86_2 : C 86 2 (-18240463) = true := by decide +kernel
private lemma h86_3 : C 86 3 (-27058) = true := by decide +kernel
private lemma h86_4 : C 86 4 (-1172) = true := by decide +kernel
private lemma h86_5 : C 86 5 (-29) = true := by decide +kernel
private lemma h86_6 : C 86 6 0 = true := by decide +kernel
private lemma h86_7 : C 86 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_86 : B 86 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h86_0 h86_1 h86_2 h86_3 h86_4 h86_5 h86_6 h86_7 (by decide +kernel)
private lemma h87_0 : C 87 0 (-20377535027) = true := by decide +kernel
private lemma h87_1 : C 87 1 8088837547 = true := by decide +kernel
private lemma h87_2 : C 87 2 (-13862077) = true := by decide +kernel
private lemma h87_3 : C 87 3 5031 = true := by decide +kernel
private lemma h87_4 : C 87 4 (-697) = true := by decide +kernel
private lemma h87_5 : C 87 5 (-40) = true := by decide +kernel
private lemma h87_6 : C 87 6 (-1) = true := by decide +kernel
private lemma h87_7 : C 87 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_87 : B 87 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h87_0 h87_1 h87_2 h87_3 h87_4 h87_5 h87_6 h87_7 (by decide +kernel)
private lemma h88_0 : C 88 0 (-43253915161) = true := by decide +kernel
private lemma h88_1 : C 88 1 17264197950 = true := by decide +kernel
private lemma h88_2 : C 88 2 (-32019806) = true := by decide +kernel
private lemma h88_3 : C 88 3 54912 = true := by decide +kernel
private lemma h88_4 : C 88 4 (-2301) = true := by decide +kernel
private lemma h88_5 : C 88 5 (-172) = true := by decide +kernel
private lemma h88_6 : C 88 6 0 = true := by decide +kernel
private lemma h88_7 : C 88 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_88 : B 88 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h88_0 h88_1 h88_2 h88_3 h88_4 h88_5 h88_6 h88_7 (by decide +kernel)
private lemma h89_0 : C 89 0 (-39964441460) = true := by decide +kernel
private lemma h89_1 : C 89 1 16119544963 = true := by decide +kernel
private lemma h89_2 : C 89 2 (-37344599) = true := by decide +kernel
private lemma h89_3 : C 89 3 36388 = true := by decide +kernel
private lemma h89_4 : C 89 4 (-5418) = true := by decide +kernel
private lemma h89_5 : C 89 5 (-273) = true := by decide +kernel
private lemma h89_6 : C 89 6 5 = true := by decide +kernel
private lemma h89_7 : C 89 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_89 : B 89 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h89_0 h89_1 h89_2 h89_3 h89_4 h89_5 h89_6 h89_7 (by decide +kernel)
private lemma h90_0 : C 90 0 (-35043029722) = true := by decide +kernel
private lemma h90_1 : C 90 1 14342462405 = true := by decide +kernel
private lemma h90_2 : C 90 2 (-43611936) = true := by decide +kernel
private lemma h90_3 : C 90 3 (-61412) = true := by decide +kernel
private lemma h90_4 : C 90 4 (-9343) = true := by decide +kernel
private lemma h90_5 : C 90 5 (-289) = true := by decide +kernel
private lemma h90_6 : C 90 6 12 = true := by decide +kernel
private lemma h90_7 : C 90 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_90 : B 90 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h90_0 h90_1 h90_2 h90_3 h90_4 h90_5 h90_6 h90_7 (by decide +kernel)
private lemma h91_0 : C 91 0 (-1828163620) = true := by decide +kernel
private lemma h91_1 : C 91 1 755166562 = true := by decide +kernel
private lemma h91_2 : C 91 2 (-2636218) = true := by decide +kernel
private lemma h91_3 : C 91 3 (-7155) = true := by decide +kernel
private lemma h91_4 : C 91 4 (-632) = true := by decide +kernel
private lemma h91_5 : C 91 5 (-15) = true := by decide +kernel
private lemma h91_6 : C 91 6 0 = true := by decide +kernel
private lemma h91_7 : C 91 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_91 : B 91 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h91_0 h91_1 h91_2 h91_3 h91_4 h91_5 h91_6 h91_7 (by decide +kernel)
private lemma h92_0 : C 92 0 (-33984604512) = true := by decide +kernel
private lemma h92_1 : C 92 1 14194383113 = true := by decide +kernel
private lemma h92_2 : C 92 2 (-56854168) = true := by decide +kernel
private lemma h92_3 : C 92 3 (-230744) = true := by decide +kernel
private lemma h92_4 : C 92 4 (-14547) = true := by decide +kernel
private lemma h92_5 : C 92 5 (-244) = true := by decide +kernel
private lemma h92_6 : C 92 6 19 = true := by decide +kernel
private lemma h92_7 : C 92 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_92 : B 92 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h92_0 h92_1 h92_2 h92_3 h92_4 h92_5 h92_6 h92_7 (by decide +kernel)
private lemma h93_0 : C 93 0 (-31619756443) = true := by decide +kernel
private lemma h93_1 : C 93 1 13527766035 = true := by decide +kernel
private lemma h93_2 : C 93 2 (-68225437) = true := by decide +kernel
private lemma h93_3 : C 93 3 (-420911) = true := by decide +kernel
private lemma h93_4 : C 93 4 (-18294) = true := by decide +kernel
private lemma h93_5 : C 93 5 (-114) = true := by decide +kernel
private lemma h93_6 : C 93 6 21 = true := by decide +kernel
private lemma h93_7 : C 93 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_93 : B 93 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h93_0 h93_1 h93_2 h93_3 h93_4 h93_5 h93_6 h93_7 (by decide +kernel)
private lemma h94_0 : C 94 0 (-29304973916) = true := by decide +kernel
private lemma h94_1 : C 94 1 12882549019 = true := by decide +kernel
private lemma h94_2 : C 94 2 (-78410771) = true := by decide +kernel
private lemma h94_3 : C 94 3 (-607956) = true := by decide +kernel
private lemma h94_4 : C 94 4 (-20508) = true := by decide +kernel
private lemma h94_5 : C 94 5 56 = true := by decide +kernel
private lemma h94_6 : C 94 6 19 = true := by decide +kernel
private lemma h94_7 : C 94 7 (-2) = true := by decide +kernel
private lemma cap49152RBlk_chk_94 : B 94 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h94_0 h94_1 h94_2 h94_3 h94_4 h94_5 h94_6 h94_7 (by decide +kernel)
private lemma h95_0 : C 95 0 (-27184831260) = true := by decide +kernel
private lemma h95_1 : C 95 1 12301806550 = true := by decide +kernel
private lemma h95_2 : C 95 2 (-86900391) = true := by decide +kernel
private lemma h95_3 : C 95 3 (-772871) = true := by decide +kernel
private lemma h95_4 : C 95 4 (-21180) = true := by decide +kernel
private lemma h95_5 : C 95 5 228 = true := by decide +kernel
private lemma h95_6 : C 95 6 14 = true := by decide +kernel
private lemma h95_7 : C 95 7 (-2) = true := by decide +kernel
private lemma cap49152RBlk_chk_95 : B 95 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h95_0 h95_1 h95_2 h95_3 h95_4 h95_5 h95_6 h95_7 (by decide +kernel)
private lemma h96_0 : C 96 0 (-14711280831) = true := by decide +kernel
private lemma h96_1 : C 96 1 6814972348 = true := by decide +kernel
private lemma h96_2 : C 96 2 (-52918735) = true := by decide +kernel
private lemma h96_3 : C 96 3 (-505532) = true := by decide +kernel
private lemma h96_4 : C 96 4 (-11933) = true := by decide +kernel
private lemma h96_5 : C 96 5 201 = true := by decide +kernel
private lemma h96_6 : C 96 6 5 = true := by decide +kernel
private lemma h96_7 : C 96 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_96 : B 96 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h96_0 h96_1 h96_2 h96_3 h96_4 h96_5 h96_6 h96_7 (by decide +kernel)
private lemma h97_0 : C 97 0 (-10547699421) = true := by decide +kernel
private lemma h97_1 : C 97 1 4959380613 = true := by decide +kernel
private lemma h97_2 : C 97 2 (-40515485) = true := by decide +kernel
private lemma h97_3 : C 97 3 (-400344) = true := by decide +kernel
private lemma h97_4 : C 97 4 (-8616) = true := by decide +kernel
private lemma h97_5 : C 97 5 178 = true := by decide +kernel
private lemma h97_6 : C 97 6 2 = true := by decide +kernel
private lemma h97_7 : C 97 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_97 : B 97 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h97_0 h97_1 h97_2 h97_3 h97_4 h97_5 h97_6 h97_7 (by decide +kernel)
private lemma h98_0 : C 98 0 (-23536305914) = true := by decide +kernel
private lemma h98_1 : C 98 1 11299667046 = true := by decide +kernel
private lemma h98_2 : C 98 2 (-98134668) = true := by decide +kernel
private lemma h98_3 : C 98 3 (-1005476) = true := by decide +kernel
private lemma h98_4 : C 98 4 (-18977) = true := by decide +kernel
private lemma h98_5 : C 98 5 499 = true := by decide +kernel
private lemma h98_6 : C 98 6 0 = true := by decide +kernel
private lemma h98_7 : C 98 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_98 : B 98 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h98_0 h98_1 h98_2 h98_3 h98_4 h98_5 h98_6 h98_7 (by decide +kernel)
private lemma h99_0 : C 99 0 (-21846508410) = true := by decide +kernel
private lemma h99_1 : C 99 1 10793429779 = true := by decide +kernel
private lemma h99_2 : C 99 2 (-100493753) = true := by decide +kernel
private lemma h99_3 : C 99 3 (-1066301) = true := by decide +kernel
private lemma h99_4 : C 99 4 (-16696) = true := by decide +kernel
private lemma h99_5 : C 99 5 579 = true := by decide +kernel
private lemma h99_6 : C 99 6 (-7) = true := by decide +kernel
private lemma h99_7 : C 99 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_99 : B 99 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h99_0 h99_1 h99_2 h99_3 h99_4 h99_5 h99_6 h99_7 (by decide +kernel)
private lemma h100_0 : C 100 0 (-20192794095) = true := by decide +kernel
private lemma h100_1 : C 100 1 10253021106 = true := by decide +kernel
private lemma h100_2 : C 100 2 (-100687949) = true := by decide +kernel
private lemma h100_3 : C 100 3 (-1091224) = true := by decide +kernel
private lemma h100_4 : C 100 4 (-14048) = true := by decide +kernel
private lemma h100_5 : C 100 5 619 = true := by decide +kernel
private lemma h100_6 : C 100 6 (-12) = true := by decide +kernel
private lemma h100_7 : C 100 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_100 : B 100 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h100_0 h100_1 h100_2 h100_3 h100_4 h100_5 h100_6 h100_7 (by decide +kernel)
private lemma h101_0 : C 101 0 (-18783057430) = true := by decide +kernel
private lemma h101_1 : C 101 1 9787315559 = true := by decide +kernel
private lemma h101_2 : C 101 2 (-100116143) = true := by decide +kernel
private lemma h101_3 : C 101 3 (-1097691) = true := by decide +kernel
private lemma h101_4 : C 101 4 (-11430) = true := by decide +kernel
private lemma h101_5 : C 101 5 634 = true := by decide +kernel
private lemma h101_6 : C 101 6 (-17) = true := by decide +kernel
private lemma h101_7 : C 101 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_101 : B 101 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h101_0 h101_1 h101_2 h101_3 h101_4 h101_5 h101_6 h101_7 (by decide +kernel)
private lemma h102_0 : C 102 0 (-17245204090) = true := by decide +kernel
private lemma h102_1 : C 102 1 9207246155 = true := by decide +kernel
private lemma h102_2 : C 102 2 (-97159193) = true := by decide +kernel
private lemma h102_3 : C 102 3 (-1070416) = true := by decide +kernel
private lemma h102_4 : C 102 4 (-8791) = true := by decide +kernel
private lemma h102_5 : C 102 5 617 = true := by decide +kernel
private lemma h102_6 : C 102 6 (-19) = true := by decide +kernel
private lemma h102_7 : C 102 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_102 : B 102 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h102_0 h102_1 h102_2 h102_3 h102_4 h102_5 h102_6 h102_7 (by decide +kernel)
private lemma h103_0 : C 103 0 (-15992515840) = true := by decide +kernel
private lemma h103_1 : C 103 1 8735438775 = true := by decide +kernel
private lemma h103_2 : C 103 2 (-94391344) = true := by decide +kernel
private lemma h103_3 : C 103 3 (-1039892) = true := by decide +kernel
private lemma h103_4 : C 103 4 (-6478) = true := by decide +kernel
private lemma h103_5 : C 103 5 591 = true := by decide +kernel
private lemma h103_6 : C 103 6 (-21) = true := by decide +kernel
private lemma h103_7 : C 103 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_103 : B 103 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h103_0 h103_1 h103_2 h103_3 h103_4 h103_5 h103_6 h103_7 (by decide +kernel)
private lemma h104_0 : C 104 0 (-14638546511) = true := by decide +kernel
private lemma h104_1 : C 104 1 8169089936 = true := by decide +kernel
private lemma h104_2 : C 104 2 (-89881511) = true := by decide +kernel
private lemma h104_3 : C 104 3 (-986765) = true := by decide +kernel
private lemma h104_4 : C 104 4 (-4371) = true := by decide +kernel
private lemma h104_5 : C 104 5 548 = true := by decide +kernel
private lemma h104_6 : C 104 6 (-22) = true := by decide +kernel
private lemma h104_7 : C 104 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_104 : B 104 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h104_0 h104_1 h104_2 h104_3 h104_4 h104_5 h104_6 h104_7 (by decide +kernel)
private lemma h105_0 : C 105 0 (-5505329063) = true := by decide +kernel
private lemma h105_1 : C 105 1 3116695320 = true := by decide +kernel
private lemma h105_2 : C 105 2 (-34642859) = true := by decide +kernel
private lemma h105_3 : C 105 3 (-378851) = true := by decide +kernel
private lemma h105_4 : C 105 4 (-1234) = true := by decide +kernel
private lemma h105_5 : C 105 5 206 = true := by decide +kernel
private lemma h105_6 : C 105 6 (-9) = true := by decide +kernel
private lemma h105_7 : C 105 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_105 : B 105 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h105_0 h105_1 h105_2 h105_3 h105_4 h105_5 h105_6 h105_7 (by decide +kernel)
private lemma h106_0 : C 106 0 (-7896658432) = true := by decide +kernel
private lemma h106_1 : C 106 1 4514312919 = true := by decide +kernel
private lemma h106_2 : C 106 2 (-50480545) = true := by decide +kernel
private lemma h106_3 : C 106 3 (-550179) = true := by decide +kernel
private lemma h106_4 : C 106 4 (-1363) = true := by decide +kernel
private lemma h106_5 : C 106 5 294 = true := by decide +kernel
private lemma h106_6 : C 106 6 (-13) = true := by decide +kernel
private lemma h106_7 : C 106 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_106 : B 106 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h106_0 h106_1 h106_2 h106_3 h106_4 h106_5 h106_6 h106_7 (by decide +kernel)
private lemma h107_0 : C 107 0 (-12302494847) = true := by decide +kernel
private lemma h107_1 : C 107 1 7139761671 = true := by decide +kernel
private lemma h107_2 : C 107 2 (-80488414) = true := by decide +kernel
private lemma h107_3 : C 107 3 (-871812) = true := by decide +kernel
private lemma h107_4 : C 107 4 (-1136) = true := by decide +kernel
private lemma h107_5 : C 107 5 452 = true := by decide +kernel
private lemma h107_6 : C 107 6 (-21) = true := by decide +kernel
private lemma h107_7 : C 107 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_107 : B 107 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h107_0 h107_1 h107_2 h107_3 h107_4 h107_5 h107_6 h107_7 (by decide +kernel)
private lemma h108_0 : C 108 0 (-141474426636) = true := by decide +kernel
private lemma h108_1 : C 108 1 91508243581 = true := by decide +kernel
private lemma h108_2 : C 108 2 (-1045664526) = true := by decide +kernel
private lemma h108_3 : C 108 3 (-10265615) = true := by decide +kernel
private lemma h108_4 : C 108 4 81344 = true := by decide +kernel
private lemma h108_5 : C 108 5 3310 = true := by decide +kernel
private lemma h108_6 : C 108 6 (-220) = true := by decide +kernel
private lemma h108_7 : C 108 7 11 = true := by decide +kernel
private lemma cap49152RBlk_chk_108 : B 108 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h108_0 h108_1 h108_2 h108_3 h108_4 h108_5 h108_6 h108_7 (by decide +kernel)
private lemma h109_0 : C 109 0 (-182043770045) = true := by decide +kernel
private lemma h109_1 : C 109 1 138309001870 = true := by decide +kernel
private lemma h109_2 : C 109 2 (-1396792568) = true := by decide +kernel
private lemma h109_3 : C 109 3 (-8774803) = true := by decide +kernel
private lemma h109_4 : C 109 4 294375 = true := by decide +kernel
private lemma h109_5 : C 109 5 (-4144) = true := by decide +kernel
private lemma h109_6 : C 109 6 66 = true := by decide +kernel
private lemma h109_7 : C 109 7 (-2) = true := by decide +kernel
private lemma cap49152RBlk_chk_109 : B 109 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h109_0 h109_1 h109_2 h109_3 h109_4 h109_5 h109_6 h109_7 (by decide +kernel)
private lemma h110_0 : C 110 0 (-210304040103) = true := by decide +kernel
private lemma h110_1 : C 110 1 177442757283 = true := by decide +kernel
private lemma h110_2 : C 110 2 (-1312130983) = true := by decide +kernel
private lemma h110_3 : C 110 3 197967 = true := by decide +kernel
private lemma h110_4 : C 110 4 351480 = true := by decide +kernel
private lemma h110_5 : C 110 5 (-11103) = true := by decide +kernel
private lemma h110_6 : C 110 6 440 = true := by decide +kernel
private lemma h110_7 : C 110 7 (-23) = true := by decide +kernel
private lemma cap49152RBlk_chk_110 : B 110 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h110_0 h110_1 h110_2 h110_3 h110_4 h110_5 h110_6 h110_7 (by decide +kernel)
private lemma h111_0 : C 111 0 (-238765430743) = true := by decide +kernel
private lemma h111_1 : C 111 1 213773225762 = true := by decide +kernel
private lemma h111_2 : C 111 2 (-946636636) = true := by decide +kernel
private lemma h111_3 : C 111 3 11143599 = true := by decide +kernel
private lemma h111_4 : C 111 4 192356 = true := by decide +kernel
private lemma h111_5 : C 111 5 (-9086) = true := by decide +kernel
private lemma h111_6 : C 111 6 329 = true := by decide +kernel
private lemma h111_7 : C 111 7 (-12) = true := by decide +kernel
private lemma cap49152RBlk_chk_111 : B 111 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h111_0 h111_1 h111_2 h111_3 h111_4 h111_5 h111_6 h111_7 (by decide +kernel)
private lemma h112_0 : C 112 0 (-261422555494) = true := by decide +kernel
private lemma h112_1 : C 112 1 242065602793 = true := by decide +kernel
private lemma h112_2 : C 112 2 (-413784030) = true := by decide +kernel
private lemma h112_3 : C 112 3 19693443 = true := by decide +kernel
private lemma h112_4 : C 112 4 (-78046) = true := by decide +kernel
private lemma h112_5 : C 112 5 (-52) = true := by decide +kernel
private lemma h112_6 : C 112 6 (-139) = true := by decide +kernel
private lemma h112_7 : C 112 7 17 = true := by decide +kernel
private lemma cap49152RBlk_chk_112 : B 112 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h112_0 h112_1 h112_2 h112_3 h112_4 h112_5 h112_6 h112_7 (by decide +kernel)
private lemma h113_0 : C 113 0 (-273508577681) = true := by decide +kernel
private lemma h113_1 : C 113 1 258272651310 = true := by decide +kernel
private lemma h113_2 : C 113 2 152341903 = true := by decide +kernel
private lemma h113_3 : C 113 3 23425357 = true := by decide +kernel
private lemma h113_4 : C 113 4 (-313883) = true := by decide +kernel
private lemma h113_5 : C 113 5 8952 = true := by decide +kernel
private lemma h113_6 : C 113 6 (-496) = true := by decide +kernel
private lemma h113_7 : C 113 7 28 = true := by decide +kernel
private lemma cap49152RBlk_chk_113 : B 113 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h113_0 h113_1 h113_2 h113_3 h113_4 h113_5 h113_6 h113_7 (by decide +kernel)
private lemma h114_0 : C 114 0 (-274520288060) = true := by decide +kernel
private lemma h114_1 : C 114 1 262328446076 = true := by decide +kernel
private lemma h114_2 : C 114 2 641923734 = true := by decide +kernel
private lemma h114_3 : C 114 3 22413142 = true := by decide +kernel
private lemma h114_4 : C 114 4 (-429577) = true := by decide +kernel
private lemma h114_5 : C 114 5 12985 = true := by decide +kernel
private lemma h114_6 : C 114 6 (-504) = true := by decide +kernel
private lemma h114_7 : C 114 7 14 = true := by decide +kernel
private lemma cap49152RBlk_chk_114 : B 114 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h114_0 h114_1 h114_2 h114_3 h114_4 h114_5 h114_6 h114_7 (by decide +kernel)
private lemma h115_0 : C 115 0 (-265681758232) = true := by decide +kernel
private lemma h115_1 : C 115 1 255803565109 = true := by decide +kernel
private lemma h115_2 : C 115 2 998195863 = true := by decide +kernel
private lemma h115_3 : C 115 3 18157943 = true := by decide +kernel
private lemma h115_4 : C 115 4 (-420002) = true := by decide +kernel
private lemma h115_5 : C 115 5 11586 = true := by decide +kernel
private lemma h115_6 : C 115 6 (-252) = true := by decide +kernel
private lemma h115_7 : C 115 7 (-9) = true := by decide +kernel
private lemma cap49152RBlk_chk_115 : B 115 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h115_0 h115_1 h115_2 h115_3 h115_4 h115_5 h115_6 h115_7 (by decide +kernel)
private lemma h116_0 : C 116 0 (-246914538734) = true := by decide +kernel
private lemma h116_1 : C 116 1 238923236896 = true := by decide +kernel
private lemma h116_2 : C 116 2 1196920078 = true := by decide +kernel
private lemma h116_3 : C 116 3 12365132 = true := by decide +kernel
private lemma h116_4 : C 116 4 (-323699) = true := by decide +kernel
private lemma h116_5 : C 116 5 6928 = true := by decide +kernel
private lemma h116_6 : C 116 6 53 = true := by decide +kernel
private lemma h116_7 : C 116 7 (-23) = true := by decide +kernel
private lemma cap49152RBlk_chk_116 : B 116 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h116_0 h116_1 h116_2 h116_3 h116_4 h116_5 h116_6 h116_7 (by decide +kernel)
private lemma h117_0 : C 117 0 (-223472470642) = true := by decide +kernel
private lemma h117_1 : C 117 1 216986813462 = true := by decide +kernel
private lemma h117_2 : C 117 2 1264589266 = true := by decide +kernel
private lemma h117_3 : C 117 3 6706368 = true := by decide +kernel
private lemma h117_4 : C 117 4 (-196856) = true := by decide +kernel
private lemma h117_5 : C 117 5 1751 = true := by decide +kernel
private lemma h117_6 : C 117 6 263 = true := by decide +kernel
private lemma h117_7 : C 117 7 (-24) = true := by decide +kernel
private lemma cap49152RBlk_chk_117 : B 117 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h117_0 h117_1 h117_2 h117_3 h117_4 h117_5 h117_6 h117_7 (by decide +kernel)
private lemma h118_0 : C 118 0 (-195752170647) = true := by decide +kernel
private lemma h118_1 : C 118 1 190544611437 = true := by decide +kernel
private lemma h118_2 : C 118 2 1221812834 = true := by decide +kernel
private lemma h118_3 : C 118 3 1995517 = true := by decide +kernel
private lemma h118_4 : C 118 4 (-76789) = true := by decide +kernel
private lemma h118_5 : C 118 5 (-2288) = true := by decide +kernel
private lemma h118_6 : C 118 6 335 = true := by decide +kernel
private lemma h118_7 : C 118 7 (-15) = true := by decide +kernel
private lemma cap49152RBlk_chk_118 : B 118 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h118_0 h118_1 h118_2 h118_3 h118_4 h118_5 h118_6 h118_7 (by decide +kernel)
private lemma h119_0 : C 119 0 (-166346282571) = true := by decide +kernel
private lemma h119_1 : C 119 1 162222711229 = true := by decide +kernel
private lemma h119_2 : C 119 2 1104422042 = true := by decide +kernel
private lemma h119_3 : C 119 3 (-1344140) = true := by decide +kernel
private lemma h119_4 : C 119 4 13870 = true := by decide +kernel
private lemma h119_5 : C 119 5 (-4556) = true := by decide +kernel
private lemma h119_6 : C 119 6 302 = true := by decide +kernel
private lemma h119_7 : C 119 7 (-5) = true := by decide +kernel
private lemma cap49152RBlk_chk_119 : B 119 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h119_0 h119_1 h119_2 h119_3 h119_4 h119_5 h119_6 h119_7 (by decide +kernel)
private lemma h120_0 : C 120 0 (-138746334785) = true := by decide +kernel
private lemma h120_1 : C 120 1 135502599140 = true := by decide +kernel
private lemma h120_2 : C 120 2 956185310 = true := by decide +kernel
private lemma h120_3 : C 120 3 (-3361863) = true := by decide +kernel
private lemma h120_4 : C 120 4 70215 = true := by decide +kernel
private lemma h120_5 : C 120 5 (-5292) = true := by decide +kernel
private lemma h120_6 : C 120 6 219 = true := by decide +kernel
private lemma h120_7 : C 120 7 3 = true := by decide +kernel
private lemma cap49152RBlk_chk_120 : B 120 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h120_0 h120_1 h120_2 h120_3 h120_4 h120_5 h120_6 h120_7 (by decide +kernel)
private lemma h121_0 : C 121 0 (-112180620392) = true := by decide +kernel
private lemma h121_1 : C 121 1 109684915939 = true := by decide +kernel
private lemma h121_2 : C 121 2 788764038 = true := by decide +kernel
private lemma h121_3 : C 121 3 (-4269746) = true := by decide +kernel
private lemma h121_4 : C 121 4 96178 = true := by decide +kernel
private lemma h121_5 : C 121 5 (-4938) = true := by decide +kernel
private lemma h121_6 : C 121 6 127 = true := by decide +kernel
private lemma h121_7 : C 121 7 7 = true := by decide +kernel
private lemma cap49152RBlk_chk_121 : B 121 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h121_0 h121_1 h121_2 h121_3 h121_4 h121_5 h121_6 h121_7 (by decide +kernel)
private lemma h122_0 : C 122 0 (-88412257537) = true := by decide +kernel
private lemma h122_1 : C 122 1 86527437889 = true := by decide +kernel
private lemma h122_2 : C 122 2 626327609 = true := by decide +kernel
private lemma h122_3 : C 122 3 (-4382359) = true := by decide +kernel
private lemma h122_4 : C 122 4 100067 = true := by decide +kernel
private lemma h122_5 : C 122 5 (-4042) = true := by decide +kernel
private lemma h122_6 : C 122 6 52 = true := by decide +kernel
private lemma h122_7 : C 122 7 8 = true := by decide +kernel
private lemma cap49152RBlk_chk_122 : B 122 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h122_0 h122_1 h122_2 h122_3 h122_4 h122_5 h122_6 h122_7 (by decide +kernel)
private lemma h123_0 : C 123 0 (-67929011044) = true := by decide +kernel
private lemma h123_1 : C 123 1 66533739091 = true := by decide +kernel
private lemma h123_2 : C 123 2 480414648 = true := by decide +kernel
private lemma h123_3 : C 123 3 (-4003498) = true := by decide +kernel
private lemma h123_4 : C 123 4 90631 = true := by decide +kernel
private lemma h123_5 : C 123 5 (-3003) = true := by decide +kernel
private lemma h123_6 : C 123 6 2 = true := by decide +kernel
private lemma h123_7 : C 123 7 7 = true := by decide +kernel
private lemma cap49152RBlk_chk_123 : B 123 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h123_0 h123_1 h123_2 h123_3 h123_4 h123_5 h123_6 h123_7 (by decide +kernel)
private lemma h124_0 : C 124 0 (-50824639850) = true := by decide +kernel
private lemma h124_1 : C 124 1 49814462143 = true := by decide +kernel
private lemma h124_2 : C 124 2 356418464 = true := by decide +kernel
private lemma h124_3 : C 124 3 (-3376282) = true := by decide +kernel
private lemma h124_4 : C 124 4 74897 = true := by decide +kernel
private lemma h124_5 : C 124 5 (-2054) = true := by decide +kernel
private lemma h124_6 : C 124 6 (-24) = true := by decide +kernel
private lemma h124_7 : C 124 7 5 = true := by decide +kernel
private lemma cap49152RBlk_chk_124 : B 124 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h124_0 h124_1 h124_2 h124_3 h124_4 h124_5 h124_6 h124_7 (by decide +kernel)
private lemma h125_0 : C 125 0 (-36641553850) = true := by decide +kernel
private lemma h125_1 : C 125 1 35934319504 = true := by decide +kernel
private lemma h125_2 : C 125 2 253516386 = true := by decide +kernel
private lemma h125_3 : C 125 3 (-2649508) = true := by decide +kernel
private lemma h125_4 : C 125 4 57173 = true := by decide +kernel
private lemma h125_5 : C 125 5 (-1288) = true := by decide +kernel
private lemma h125_6 : C 125 6 (-33) = true := by decide +kernel
private lemma h125_7 : C 125 7 3 = true := by decide +kernel
private lemma cap49152RBlk_chk_125 : B 125 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h125_0 h125_1 h125_2 h125_3 h125_4 h125_5 h125_6 h125_7 (by decide +kernel)
private lemma h126_0 : C 126 0 (-25302598113) = true := by decide +kernel
private lemma h126_1 : C 126 1 24826861300 = true := by decide +kernel
private lemma h126_2 : C 126 2 172097934 = true := by decide +kernel
private lemma h126_3 : C 126 3 (-1943576) = true := by decide +kernel
private lemma h126_4 : C 126 4 40596 = true := by decide +kernel
private lemma h126_5 : C 126 5 (-736) = true := by decide +kernel
private lemma h126_6 : C 126 6 (-32) = true := by decide +kernel
private lemma h126_7 : C 126 7 2 = true := by decide +kernel
private lemma cap49152RBlk_chk_126 : B 126 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h126_0 h126_1 h126_2 h126_3 h126_4 h126_5 h126_6 h126_7 (by decide +kernel)
private lemma h127_0 : C 127 0 (-16725311307) = true := by decide +kernel
private lemma h127_1 : C 127 1 16418170515 = true := by decide +kernel
private lemma h127_2 : C 127 2 111543973 = true := by decide +kernel
private lemma h127_3 : C 127 3 (-1341198) = true := by decide +kernel
private lemma h127_4 : C 127 4 27018 = true := by decide +kernel
private lemma h127_5 : C 127 5 (-380) = true := by decide +kernel
private lemma h127_6 : C 127 6 (-26) = true := by decide +kernel
private lemma h127_7 : C 127 7 1 = true := by decide +kernel
private lemma cap49152RBlk_chk_127 : B 127 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h127_0 h127_1 h127_2 h127_3 h127_4 h127_5 h127_6 h127_7 (by decide +kernel)
private lemma h128_0 : C 128 0 (-10198365555) = true := by decide +kernel
private lemma h128_1 : C 128 1 10015018772 = true := by decide +kernel
private lemma h128_2 : C 128 2 66575571 = true := by decide +kernel
private lemma h128_3 : C 128 3 (-842877) = true := by decide +kernel
private lemma h128_4 : C 128 4 16334 = true := by decide +kernel
private lemma h128_5 : C 128 5 (-166) = true := by decide +kernel
private lemma h128_6 : C 128 6 (-18) = true := by decide +kernel
private lemma h128_7 : C 128 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_128 : B 128 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h128_0 h128_1 h128_2 h128_3 h128_4 h128_5 h128_6 h128_7 (by decide +kernel)
private lemma h129_0 : C 129 0 (-5684880917) = true := by decide +kernel
private lemma h129_1 : C 129 1 5584609537 = true := by decide +kernel
private lemma h129_2 : C 129 2 36289657 = true := by decide +kernel
private lemma h129_3 : C 129 3 (-479607) = true := by decide +kernel
private lemma h129_4 : C 129 4 8924 = true := by decide +kernel
private lemma h129_5 : C 129 5 (-58) = true := by decide +kernel
private lemma h129_6 : C 129 6 (-11) = true := by decide +kernel
private lemma h129_7 : C 129 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_129 : B 129 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h129_0 h129_1 h129_2 h129_3 h129_4 h129_5 h129_6 h129_7 (by decide +kernel)
private lemma h130_0 : C 130 0 (-2649436762) = true := by decide +kernel
private lemma h130_1 : C 130 1 2603499547 = true := by decide +kernel
private lemma h130_2 : C 130 2 16530849 = true := by decide +kernel
private lemma h130_3 : C 130 3 (-226526) = true := by decide +kernel
private lemma h130_4 : C 130 4 4042 = true := by decide +kernel
private lemma h130_5 : C 130 5 (-12) = true := by decide +kernel
private lemma h130_6 : C 130 6 (-6) = true := by decide +kernel
private lemma h130_7 : C 130 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_130 : B 130 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h130_0 h130_1 h130_2 h130_3 h130_4 h130_5 h130_6 h130_7 (by decide +kernel)
private lemma h131_0 : C 131 0 (-892848399) = true := by decide +kernel
private lemma h131_1 : C 131 1 877599842 = true := by decide +kernel
private lemma h131_2 : C 131 2 5447220 = true := by decide +kernel
private lemma h131_3 : C 131 3 (-76939) = true := by decide +kernel
private lemma h131_4 : C 131 4 1317 = true := by decide +kernel
private lemma h131_5 : C 131 5 0 = true := by decide +kernel
private lemma h131_6 : C 131 6 (-2) = true := by decide +kernel
private lemma h131_7 : C 131 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_131 : B 131 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h131_0 h131_1 h131_2 h131_3 h131_4 h131_5 h131_6 h131_7 (by decide +kernel)
private lemma h132_0 : C 132 0 (-119775257) = true := by decide +kernel
private lemma h132_1 : C 132 1 117754784 = true := by decide +kernel
private lemma h132_2 : C 132 2 716220 = true := by decide +kernel
private lemma h132_3 : C 132 3 (-10360) = true := by decide +kernel
private lemma h132_4 : C 132 4 170 = true := by decide +kernel
private lemma h132_5 : C 132 5 0 = true := by decide +kernel
private lemma h132_6 : C 132 6 (-1) = true := by decide +kernel
private lemma h132_7 : C 132 7 (-1) = true := by decide +kernel
private lemma cap49152RBlk_chk_132 : B 132 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h132_0 h132_1 h132_2 h132_3 h132_4 h132_5 h132_6 h132_7 (by decide +kernel)
private lemma h133_0 : C 133 0 0 = true := by decide +kernel
private lemma h133_1 : C 133 1 0 = true := by decide +kernel
private lemma h133_2 : C 133 2 0 = true := by decide +kernel
private lemma h133_3 : C 133 3 0 = true := by decide +kernel
private lemma h133_4 : C 133 4 0 = true := by decide +kernel
private lemma h133_5 : C 133 5 0 = true := by decide +kernel
private lemma h133_6 : C 133 6 0 = true := by decide +kernel
private lemma h133_7 : C 133 7 0 = true := by decide +kernel
private lemma cap49152RBlk_chk_133 : B 133 = true :=
  cap49152BlkCheck_of_8 _ _ _ _ _ _ _ _ _ h133_0 h133_1 h133_2 h133_3 h133_4 h133_5 h133_6 h133_7 (by decide +kernel)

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
