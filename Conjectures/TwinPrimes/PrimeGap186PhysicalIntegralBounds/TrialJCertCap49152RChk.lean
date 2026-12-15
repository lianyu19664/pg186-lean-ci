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
  ⟨0, 947, 473, 474, 0, (0, 0, 2, 12), (2, 12, 2, 14), -11166107425010501395706601838⟩,
  ⟨947, 1545, 1246, 299, 0, (0, 0, 2, 12), (2, 12, 2, 13), -8513965731219304570491563241⟩,
  ⟨1545, 3472, 2508, 964, 0, (0, 0, 2, 12), (2, 11, 2, 13), -38448927150949292361082988530⟩,
  ⟨3472, 4447, 3959, 488, 0, (0, 0, 2, 11), (2, 11, 2, 13), -25582402448507347469266234217⟩,
  ⟨4447, 5045, 4746, 299, 0, (0, 0, 2, 11), (2, 11, 2, 12), -18191095160856338005131241991⟩,
  ⟨5045, 6972, 6008, 964, 0, (0, 0, 2, 11), (2, 10, 2, 12), -76531264831712238393978287369⟩,
  ⟨6972, 7947, 7459, 488, 0, (0, 0, 2, 10), (2, 10, 2, 12), -35788768862637405988039588600⟩,
  ⟨7947, 8545, 8246, 299, 0, (0, 0, 2, 10), (2, 10, 2, 11), 27436920073945994112237931154⟩,
  ⟨8545, 10472, 9508, 964, 0, (0, 0, 2, 10), (2, 9, 2, 11), 6541084038209166250744153796204⟩,
  ⟨10472, 11447, 10959, 488, 0, (0, 0, 2, 9), (2, 9, 2, 11), 35707810833140878168271150242261⟩,
  ⟨11447, 12045, 11746, 299, 0, (0, 0, 2, 9), (2, 9, 2, 10), 75037856354015785323096628192026⟩,
  ⟨12045, 13972, 13008, 964, 0, (0, 0, 2, 9), (2, 8, 2, 10), 1847473592607655635937755798820874⟩,
  ⟨13972, 14947, 14459, 488, 0, (0, 0, 2, 8), (2, 8, 2, 10), 4605220184281833082961167867911828⟩,
  ⟨14947, 15545, 15246, 299, 0, (0, 0, 2, 8), (2, 8, 2, 9), 6412201953166156488050355907168426⟩,
  ⟨15545, 17472, 16508, 964, 0, (0, 0, 2, 8), (2, 7, 2, 9), 77209057383601291866336951977878451⟩,
  ⟨17472, 18447, 17959, 488, 0, (0, 0, 2, 7), (2, 7, 2, 9), 121880456644104446166941079262300199⟩,
  ⟨18447, 19045, 18746, 299, 0, (0, 0, 2, 7), (2, 7, 2, 8), 133726571682907908728660270475337028⟩,
  ⟨19045, 20972, 20008, 964, 0, (0, 0, 2, 7), (2, 6, 2, 8), 1081556553972528679993400651469875088⟩,
  ⟨20972, 21947, 21459, 488, 0, (0, 0, 2, 6), (2, 6, 2, 8), 1273915605203448238628942256598827351⟩,
  ⟨21947, 22545, 22246, 299, 0, (0, 0, 2, 6), (2, 6, 2, 7), 1202913650903407318065444547867301029⟩,
  ⟨22545, 25345, 23945, 1400, 0, (0, 0, 2, 5), (2, 5, 2, 7), 14081132620723001043650519221192648822⟩,
  ⟨25345, 25447, 25396, 51, 0, (0, 0, 2, 5), (2, 5, 2, 7), 926811818805813029179532803474371389⟩,
  ⟨25447, 26045, 25746, 299, 0, (0, 0, 2, 5), (2, 5, 2, 6), 6308475687876750084378095585178343744⟩,
  ⟨26045, 28845, 27445, 1400, 0, (0, 0, 2, 4), (2, 4, 2, 6), 59479491147218741110438746695011209915⟩,
  ⟨28845, 28947, 28896, 51, 0, (0, 0, 2, 4), (2, 4, 2, 6), 3487630470687059110712259164929928266⟩,
  ⟨28947, 29545, 29246, 299, 0, (0, 0, 2, 4), (2, 4, 2, 5), 23004961464765200890828715997550822629⟩,
  ⟨29545, 32345, 30945, 1400, 0, (0, 0, 2, 3), (2, 3, 2, 5), 187366152844814780250544708828356546815⟩,
  ⟨32345, 32447, 32396, 51, 0, (0, 0, 2, 3), (2, 3, 2, 5), 10092588078228737951272801758920824245⟩,
  ⟨32447, 33045, 32746, 299, 0, (0, 0, 2, 3), (2, 3, 2, 4), 65115935625638687042164069598869075317⟩,
  ⟨33045, 35845, 34445, 1400, 0, (0, 0, 2, 2), (2, 2, 2, 4), 478386266081426426020540898915844290010⟩
]
def cap49152RBlks_1 : List Cap49152RBlk := [
  ⟨35845, 35947, 35896, 51, 0, (0, 0, 2, 2), (2, 2, 2, 4), 24177777872108801231542768694446351972⟩,
  ⟨35947, 36545, 36246, 299, 0, (0, 0, 2, 2), (2, 2, 2, 3), 153477704673369262110625267078095605354⟩,
  ⟨36545, 39345, 37945, 1400, 0, (0, 0, 2, 1), (2, 1, 2, 3), 1044697183391527626348458918896576055122⟩,
  ⟨39345, 39447, 39396, 51, 0, (0, 0, 2, 1), (2, 1, 2, 3), 50229833522655886002169720018438219684⟩,
  ⟨39447, 40045, 39746, 299, 0, (0, 0, 2, 1), (2, 1, 2, 2), 314852107283784397489097655478741635334⟩,
  ⟨40045, 42617, 41331, 1286, 0, (0, 0, 2, 0), (2, 0, 2, 2), 1806271115175822947888273600698343948960⟩,
  ⟨42617, 42947, 42782, 165, 0, (0, 0, 1, 43), (1, 43, 2, 2), 291268685151887630407893785713479553974⟩,
  ⟨42947, 45668, 44307, 1361, 0, (0, 0, 1, 43), (1, 43, 2, 1), 2998952120406158785432831584437543538852⟩,
  ⟨45668, 46447, 46057, 390, 0, (0, 0, 1, 42), (1, 42, 2, 1), 1070088378268420457747212911912484582320⟩,
  ⟨46447, 49019, 47733, 1286, 0, (0, 0, 1, 42), (1, 42, 2, 0), 4267959147754771871338842364880900320527⟩,
  ⟨49019, 49168, 49093, 75, 0, (0, 0, 1, 42), (1, 42, 1, 43), 283652507762030511129183884934457777609⟩,
  ⟨49168, 51968, 50568, 1400, 0, (0, 0, 1, 41), (1, 41, 1, 43), 6117746574399512874076299835366423293039⟩,
  ⟨51968, 52070, 52019, 51, 0, (0, 0, 1, 41), (1, 41, 1, 43), 251717704895751802396473807645387555835⟩,
  ⟨52070, 52668, 52369, 299, 0, (0, 0, 1, 41), (1, 41, 1, 42), 1517283609219103190725508703404807727358⟩,
  ⟨52668, 55468, 54068, 1400, 0, (0, 0, 1, 40), (1, 40, 1, 42), 8052822593371892923629140829545293079187⟩,
  ⟨55468, 55570, 55519, 51, 0, (0, 0, 1, 40), (1, 40, 1, 42), 322812552939503296812182028274153397040⟩,
  ⟨55570, 56168, 55869, 299, 0, (0, 0, 1, 40), (1, 40, 1, 41), 1933878129702543644891481545365389219570⟩,
  ⟨56168, 58968, 57568, 1400, 0, (0, 0, 1, 39), (1, 39, 1, 41), 9978170426624954380870131731525409533283⟩,
  ⟨58968, 59070, 59019, 51, 0, (0, 0, 1, 39), (1, 39, 1, 41), 391626449491320253405805201683751255230⟩,
  ⟨59070, 59492, 59281, 211, 0, (0, 0, 1, 39), (1, 39, 1, 40), 1640807393082952560038912671127713130984⟩,
  ⟨59492, 62292, 60892, 1400, 0, (0, 0, 1, 38), (1, 38, 1, 40), 11704950619103341531182421436222959165585⟩,
  ⟨62292, 62487, 62389, 98, 0, (0, 0, 1, 38), (1, 38, 1, 40), 866812931743162749406339001951345046990⟩,
  ⟨62487, 62570, 62528, 42, 0, (0, 0, 1, 37), (1, 37, 1, 40), 370947708929315621926157667088645073869⟩,
  ⟨62570, 65185, 63877, 1308, 0, (0, 0, 1, 37), (1, 37, 1, 39), 12287265472385535160382251630335868854961⟩,
  ⟨65185, 65894, 65539, 355, 0, (0, 0, 1, 36), (1, 36, 1, 39), 3528641163636331995496015935970025950181⟩,
  ⟨65894, 67616, 66755, 861, 0, (0, 0, 1, 36), (1, 36, 1, 38), 8915431056828641019890774522608724738038⟩,
  ⟨67616, 68889, 68252, 637, 0, (0, 0, 1, 35), (1, 35, 1, 38), 6904864366667459100483468208788155191781⟩,
  ⟨68889, 69806, 69347, 459, 0, (0, 0, 1, 35), (1, 35, 1, 37), 5140536282629648631764332203223700606550⟩,
  ⟨69806, 71587, 70696, 891, 0, (0, 0, 1, 34), (1, 34, 1, 37), 10389944256399268283428495306388784227207⟩,
  ⟨71587, 71779, 71683, 96, 0, (0, 0, 1, 34), (1, 34, 1, 36), 1152691634118884544307015572208067274599⟩
]
def cap49152RBlks_2 : List Cap49152RBlk := [
  ⟨71779, 73556, 72667, 889, 0, (0, 0, 1, 33), (1, 33, 1, 36), 10979452411276615654963829015600732759345⟩,
  ⟨73556, 74018, 73787, 231, 0, (0, 0, 1, 32), (1, 32, 1, 36), 2948875910813548268764438490646747588973⟩,
  ⟨74018, 75157, 74587, 570, 0, (0, 0, 1, 32), (1, 32, 1, 35), 7443325389952971943089313850590704256963⟩,
  ⟨75157, 76208, 75682, 526, 0, (0, 0, 1, 31), (1, 31, 1, 35), 7095319691526773826261310087317527725307⟩,
  ⟨76208, 76599, 76403, 196, 0, (0, 0, 1, 31), (1, 31, 1, 34), 2697538163314970097007380495227168216736⟩,
  ⟨76599, 77898, 77248, 650, 0, (0, 0, 1, 30), (1, 30, 1, 34), 9198231632294457899107784276177494337204⟩,
  ⟨77898, 78181, 78039, 142, 0, (0, 0, 1, 29), (1, 29, 1, 34), 2053923546654411442842324489268196514920⟩,
  ⟨78181, 79069, 78625, 444, 0, (0, 0, 1, 29), (1, 29, 1, 33), 6566776345752210684686682289808102850864⟩,
  ⟨79069, 79958, 79513, 445, 0, (0, 0, 1, 28), (1, 28, 1, 33), 6767829566876069627712033046596795081671⟩,
  ⟨79958, 80124, 80041, 83, 0, (0, 0, 1, 28), (1, 28, 1, 32), 1286157237683280371520392864917768432195⟩,
  ⟨80124, 81074, 80599, 475, 0, (0, 0, 1, 27), (1, 27, 1, 32), 7502971273696401164167401886710953687253⟩,
  ⟨81074, 81559, 81316, 243, 0, (0, 0, 1, 26), (1, 26, 1, 32), 3927860125933875204776053337371961457585⟩,
  ⟨81559, 81930, 81744, 186, 0, (0, 0, 1, 26), (1, 26, 1, 31), 3051244045483429693368123661872824538716⟩,
  ⟨81930, 82701, 82315, 386, 0, (0, 0, 1, 25), (1, 25, 1, 31), 6476485691644123286586650728361934046620⟩,
  ⟨82701, 83001, 82851, 150, 0, (0, 0, 1, 24), (1, 24, 1, 31), 2571692884266460733065036868124804906437⟩,
  ⟨83001, 83396, 83198, 198, 0, (0, 0, 1, 24), (1, 24, 1, 30), 3432333795535191975738611693127421295152⟩,
  ⟨83396, 84022, 83709, 313, 0, (0, 0, 1, 23), (1, 23, 1, 30), 5552388566750635467869611804006364698024⟩,
  ⟨84022, 84300, 84161, 139, 0, (0, 0, 1, 22), (1, 22, 1, 30), 2512269554968245792971592548722438273602⟩,
  ⟨84300, 84586, 84443, 143, 0, (0, 0, 1, 22), (1, 22, 1, 29), 2615827056256275844110225885293643363234⟩,
  ⟨84586, 84931, 84758, 173, 0, (0, 0, 1, 21), (1, 21, 1, 29), 3199252939119565042545792359798533901974⟩,
  ⟨84931, 85094, 85012, 82, 1, (0, 0, 1, 21), (1, 21, 1, 29), 1515183465393486851617890724535178773057⟩,
  ⟨85094, 85162, 85128, 34, 1, (0, 0, 1, 20), (1, 20, 1, 29), 635423881519796688110808855549428367319⟩,
  ⟨85162, 85471, 85316, 155, 2, (0, 0, 1, 20), (1, 20, 1, 29), -2477945886361269748816891168263039356⟩,
  ⟨85471, 85552, 85511, 41, 2, (0, 0, 1, 20), (1, 20, 1, 28), -655508989891632849314824338060718415⟩,
  ⟨85552, 85964, 85758, 206, 2, (0, 0, 1, 19), (1, 19, 1, 28), -3373933619219877833551952285361336752⟩,
  ⟨85964, 86335, 86149, 186, 2, (0, 0, 1, 18), (1, 18, 1, 28), -3097454692815390396300387894792330922⟩,
  ⟨86335, 86526, 86430, 96, 2, (0, 0, 1, 17), (1, 17, 1, 28), -1617621026280791736432116429214315984⟩,
  ⟨86526, 86670, 86598, 72, 2, (0, 0, 1, 17), (1, 17, 1, 27), -1230255526159809621034307251806939402⟩,
  ⟨86670, 86971, 86820, 151, 2, (0, 0, 1, 16), (1, 16, 1, 27), -2602168457352803061781880224081577734⟩,
  ⟨86971, 87243, 87107, 136, 2, (0, 0, 1, 15), (1, 15, 1, 27), -2388221038872471964945472353005395357⟩
]
def cap49152RBlks_3 : List Cap49152RBlk := [
  ⟨87243, 87476, 87359, 117, 2, (0, 0, 1, 14), (1, 14, 1, 27), -2074425028102156377726465530374895222⟩,
  ⟨87476, 87488, 87482, 6, 2, (0, 0, 1, 14), (1, 14, 1, 26), -107564107409594395470285598528599100⟩,
  ⟨87488, 87708, 87598, 110, 2, (0, 0, 1, 13), (1, 13, 1, 26), -1984732107962125790251559199352652434⟩,
  ⟨87708, 87907, 87807, 100, 2, (0, 0, 1, 12), (1, 12, 1, 26), -1816065514065251894715907779910500911⟩,
  ⟨87907, 88086, 87996, 90, 2, (0, 0, 1, 11), (1, 11, 1, 26), -1650146405538109516953351620519505376⟩,
  ⟨88086, 88247, 88166, 81, 2, (0, 0, 1, 10), (1, 10, 1, 26), -1497071890665672125876772783228010398⟩,
  ⟨88247, 88332, 88289, 43, 2, (0, 0, 1, 9), (1, 9, 1, 26), -794974447371383269811516234125054032⟩,
  ⟨88332, 88392, 88362, 30, 2, (0, 0, 1, 9), (1, 9, 1, 25), -562924306924341930419008882395366366⟩,
  ⟨88392, 88523, 88457, 66, 2, (0, 0, 1, 8), (1, 8, 1, 25), -1233579748722149199051807208496024762⟩,
  ⟨88523, 88641, 88582, 59, 2, (0, 0, 1, 7), (1, 7, 1, 25), -1115465480726217613215208246512849286⟩,
  ⟨88641, 88747, 88694, 53, 2, (0, 0, 1, 6), (1, 6, 1, 25), -1004156559959008478404756848066232786⟩,
  ⟨88747, 88843, 88795, 48, 2, (0, 0, 1, 5), (1, 5, 1, 25), -909696651452249221522839883029346508⟩,
  ⟨88843, 88929, 88886, 43, 2, (0, 0, 1, 4), (1, 4, 1, 25), -813619573278506972437419671369932654⟩,
  ⟨88929, 89007, 88968, 39, 2, (0, 0, 1, 3), (1, 3, 1, 25), -735251420567972464538571102310129700⟩,
  ⟨89007, 89077, 89042, 35, 2, (0, 0, 1, 2), (1, 2, 1, 25), -656032869087514007919588814650219741⟩,
  ⟨89077, 89103, 89090, 13, 2, (0, 0, 1, 1), (1, 1, 1, 25), -242365648769458278461698444525172852⟩,
  ⟨89103, 89140, 89121, 19, 2, (0, 0, 1, 1), (1, 1, 1, 24), -343337731501778196367065410920482352⟩,
  ⟨89140, 89197, 89168, 29, 2, (0, 0, 1, 0), (1, 0, 1, 24), -524409410217386952863073448170579894⟩,
  ⟨89197, 89798, 89497, 301, 2, (0, 0, 0, 0), (0, 0, 1, 24), -5102202874602498036075413761674426744⟩,
  ⟨89798, 90424, 90111, 313, 2, (0, 0, 0, 0), (0, 0, 1, 23), -4514004524658414387757420314237969100⟩,
  ⟨90424, 90988, 90706, 282, 2, (0, 0, 0, 0), (0, 0, 1, 22), -3417287503825684903401102766611254211⟩,
  ⟨90988, 91496, 91242, 254, 2, (0, 0, 0, 0), (0, 0, 1, 21), -2592751442633477881772376369075930594⟩,
  ⟨91496, 91954, 91725, 229, 2, (0, 0, 0, 0), (0, 0, 1, 20), -1975112150403906050947686154889003316⟩,
  ⟨91954, 92366, 92160, 206, 2, (0, 0, 0, 0), (0, 0, 1, 19), -1506046450582202567312884648171673532⟩,
  ⟨92366, 92737, 92551, 186, 2, (0, 0, 0, 0), (0, 0, 1, 18), -1152792218552469771809678055695297229⟩,
  ⟨92737, 93072, 92904, 168, 2, (0, 0, 0, 0), (0, 0, 1, 17), -886224799034773975728910088991467037⟩,
  ⟨93072, 93373, 93222, 151, 2, (0, 0, 0, 0), (0, 0, 1, 16), -678233336556775534364717094076264219⟩,
  ⟨93373, 93645, 93509, 136, 2, (0, 0, 0, 0), (0, 0, 1, 15), -521455640752761401602054627205882645⟩,
  ⟨93645, 93890, 93767, 123, 2, (0, 0, 0, 0), (0, 0, 1, 14), -398382961319145331271669850667274385⟩,
  ⟨93890, 94110, 94000, 110, 2, (0, 0, 0, 0), (0, 0, 1, 13), -302048382603666635706529708578087915⟩
]
def cap49152RBlks_4 : List Cap49152RBlk := [
  ⟨94110, 94309, 94209, 100, 2, (0, 0, 0, 0), (0, 0, 1, 12), -229084704903174240360244447871458274⟩,
  ⟨94309, 94488, 94398, 90, 2, (0, 0, 0, 0), (0, 0, 1, 11), -171111878234695660827482845120933132⟩,
  ⟨94488, 94649, 94568, 81, 2, (0, 0, 0, 0), (0, 0, 1, 10), -126277830916394926784496675528079643⟩,
  ⟨94649, 94794, 94721, 73, 2, (0, 0, 0, 0), (0, 0, 1, 9), -91877316159312514099498819444331042⟩,
  ⟨94794, 94925, 94859, 66, 2, (0, 0, 0, 0), (0, 0, 1, 8), -65706269732316444704738714691905493⟩,
  ⟨94925, 95043, 94984, 59, 2, (0, 0, 0, 0), (0, 0, 1, 7), -45631160989551014855481581595983824⟩,
  ⟨95043, 95149, 95096, 53, 2, (0, 0, 0, 0), (0, 0, 1, 6), -30554262213607293626327632892083606⟩,
  ⟨95149, 95245, 95197, 48, 2, (0, 0, 0, 0), (0, 0, 1, 5), -19691139958771097802590128544778986⟩,
  ⟨95245, 95331, 95288, 43, 2, (0, 0, 0, 0), (0, 0, 1, 4), -11759793663034628632755764666957533⟩,
  ⟨95331, 95409, 95370, 39, 2, (0, 0, 0, 0), (0, 0, 1, 3), -6445247153191965884721170210632867⟩,
  ⟨95409, 95479, 95444, 35, 2, (0, 0, 0, 0), (0, 0, 1, 2), -2962886411683849255842156948068338⟩,
  ⟨95479, 95542, 95510, 32, 2, (0, 0, 0, 0), (0, 0, 1, 1), -987695892823541403663330822381989⟩,
  ⟨95542, 95599, 95570, 29, 2, (0, 0, 0, 0), (0, 0, 1, 0), -131444032847220795078285646711740⟩,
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
    (cap49152RBlks.map (fun b => b.lo)).sum = 204597736601821068062238911799096934075741 := by
  decide +kernel

private lemma cap49152RBlk_chk_0 : cap49152BlkCheck (cap49152RBlks.getD 0 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_1 : cap49152BlkCheck (cap49152RBlks.getD 1 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_2 : cap49152BlkCheck (cap49152RBlks.getD 2 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_3 : cap49152BlkCheck (cap49152RBlks.getD 3 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_4 : cap49152BlkCheck (cap49152RBlks.getD 4 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_5 : cap49152BlkCheck (cap49152RBlks.getD 5 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_6 : cap49152BlkCheck (cap49152RBlks.getD 6 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_7 : cap49152BlkCheck (cap49152RBlks.getD 7 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_8 : cap49152BlkCheck (cap49152RBlks.getD 8 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_9 : cap49152BlkCheck (cap49152RBlks.getD 9 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_10 : cap49152BlkCheck (cap49152RBlks.getD 10 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_11 : cap49152BlkCheck (cap49152RBlks.getD 11 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_12 : cap49152BlkCheck (cap49152RBlks.getD 12 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_13 : cap49152BlkCheck (cap49152RBlks.getD 13 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_14 : cap49152BlkCheck (cap49152RBlks.getD 14 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_15 : cap49152BlkCheck (cap49152RBlks.getD 15 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_16 : cap49152BlkCheck (cap49152RBlks.getD 16 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_17 : cap49152BlkCheck (cap49152RBlks.getD 17 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_18 : cap49152BlkCheck (cap49152RBlks.getD 18 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_19 : cap49152BlkCheck (cap49152RBlks.getD 19 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_20 : cap49152BlkCheck (cap49152RBlks.getD 20 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_21 : cap49152BlkCheck (cap49152RBlks.getD 21 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_22 : cap49152BlkCheck (cap49152RBlks.getD 22 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_23 : cap49152BlkCheck (cap49152RBlks.getD 23 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_24 : cap49152BlkCheck (cap49152RBlks.getD 24 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_25 : cap49152BlkCheck (cap49152RBlks.getD 25 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_26 : cap49152BlkCheck (cap49152RBlks.getD 26 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_27 : cap49152BlkCheck (cap49152RBlks.getD 27 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_28 : cap49152BlkCheck (cap49152RBlks.getD 28 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_29 : cap49152BlkCheck (cap49152RBlks.getD 29 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_30 : cap49152BlkCheck (cap49152RBlks.getD 30 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_31 : cap49152BlkCheck (cap49152RBlks.getD 31 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_32 : cap49152BlkCheck (cap49152RBlks.getD 32 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_33 : cap49152BlkCheck (cap49152RBlks.getD 33 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_34 : cap49152BlkCheck (cap49152RBlks.getD 34 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_35 : cap49152BlkCheck (cap49152RBlks.getD 35 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_36 : cap49152BlkCheck (cap49152RBlks.getD 36 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_37 : cap49152BlkCheck (cap49152RBlks.getD 37 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_38 : cap49152BlkCheck (cap49152RBlks.getD 38 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_39 : cap49152BlkCheck (cap49152RBlks.getD 39 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_40 : cap49152BlkCheck (cap49152RBlks.getD 40 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_41 : cap49152BlkCheck (cap49152RBlks.getD 41 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_42 : cap49152BlkCheck (cap49152RBlks.getD 42 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_43 : cap49152BlkCheck (cap49152RBlks.getD 43 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_44 : cap49152BlkCheck (cap49152RBlks.getD 44 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_45 : cap49152BlkCheck (cap49152RBlks.getD 45 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_46 : cap49152BlkCheck (cap49152RBlks.getD 46 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_47 : cap49152BlkCheck (cap49152RBlks.getD 47 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_48 : cap49152BlkCheck (cap49152RBlks.getD 48 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_49 : cap49152BlkCheck (cap49152RBlks.getD 49 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_50 : cap49152BlkCheck (cap49152RBlks.getD 50 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_51 : cap49152BlkCheck (cap49152RBlks.getD 51 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_52 : cap49152BlkCheck (cap49152RBlks.getD 52 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_53 : cap49152BlkCheck (cap49152RBlks.getD 53 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_54 : cap49152BlkCheck (cap49152RBlks.getD 54 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_55 : cap49152BlkCheck (cap49152RBlks.getD 55 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_56 : cap49152BlkCheck (cap49152RBlks.getD 56 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_57 : cap49152BlkCheck (cap49152RBlks.getD 57 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_58 : cap49152BlkCheck (cap49152RBlks.getD 58 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_59 : cap49152BlkCheck (cap49152RBlks.getD 59 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_60 : cap49152BlkCheck (cap49152RBlks.getD 60 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_61 : cap49152BlkCheck (cap49152RBlks.getD 61 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_62 : cap49152BlkCheck (cap49152RBlks.getD 62 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_63 : cap49152BlkCheck (cap49152RBlks.getD 63 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_64 : cap49152BlkCheck (cap49152RBlks.getD 64 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_65 : cap49152BlkCheck (cap49152RBlks.getD 65 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_66 : cap49152BlkCheck (cap49152RBlks.getD 66 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_67 : cap49152BlkCheck (cap49152RBlks.getD 67 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_68 : cap49152BlkCheck (cap49152RBlks.getD 68 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_69 : cap49152BlkCheck (cap49152RBlks.getD 69 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_70 : cap49152BlkCheck (cap49152RBlks.getD 70 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_71 : cap49152BlkCheck (cap49152RBlks.getD 71 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_72 : cap49152BlkCheck (cap49152RBlks.getD 72 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_73 : cap49152BlkCheck (cap49152RBlks.getD 73 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_74 : cap49152BlkCheck (cap49152RBlks.getD 74 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_75 : cap49152BlkCheck (cap49152RBlks.getD 75 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_76 : cap49152BlkCheck (cap49152RBlks.getD 76 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_77 : cap49152BlkCheck (cap49152RBlks.getD 77 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_78 : cap49152BlkCheck (cap49152RBlks.getD 78 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_79 : cap49152BlkCheck (cap49152RBlks.getD 79 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_80 : cap49152BlkCheck (cap49152RBlks.getD 80 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_81 : cap49152BlkCheck (cap49152RBlks.getD 81 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_82 : cap49152BlkCheck (cap49152RBlks.getD 82 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_83 : cap49152BlkCheck (cap49152RBlks.getD 83 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_84 : cap49152BlkCheck (cap49152RBlks.getD 84 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_85 : cap49152BlkCheck (cap49152RBlks.getD 85 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_86 : cap49152BlkCheck (cap49152RBlks.getD 86 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_87 : cap49152BlkCheck (cap49152RBlks.getD 87 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_88 : cap49152BlkCheck (cap49152RBlks.getD 88 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_89 : cap49152BlkCheck (cap49152RBlks.getD 89 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_90 : cap49152BlkCheck (cap49152RBlks.getD 90 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_91 : cap49152BlkCheck (cap49152RBlks.getD 91 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_92 : cap49152BlkCheck (cap49152RBlks.getD 92 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_93 : cap49152BlkCheck (cap49152RBlks.getD 93 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_94 : cap49152BlkCheck (cap49152RBlks.getD 94 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_95 : cap49152BlkCheck (cap49152RBlks.getD 95 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_96 : cap49152BlkCheck (cap49152RBlks.getD 96 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_97 : cap49152BlkCheck (cap49152RBlks.getD 97 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_98 : cap49152BlkCheck (cap49152RBlks.getD 98 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_99 : cap49152BlkCheck (cap49152RBlks.getD 99 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_100 : cap49152BlkCheck (cap49152RBlks.getD 100 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_101 : cap49152BlkCheck (cap49152RBlks.getD 101 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_102 : cap49152BlkCheck (cap49152RBlks.getD 102 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_103 : cap49152BlkCheck (cap49152RBlks.getD 103 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_104 : cap49152BlkCheck (cap49152RBlks.getD 104 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_105 : cap49152BlkCheck (cap49152RBlks.getD 105 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_106 : cap49152BlkCheck (cap49152RBlks.getD 106 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_107 : cap49152BlkCheck (cap49152RBlks.getD 107 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_108 : cap49152BlkCheck (cap49152RBlks.getD 108 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_109 : cap49152BlkCheck (cap49152RBlks.getD 109 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_110 : cap49152BlkCheck (cap49152RBlks.getD 110 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_111 : cap49152BlkCheck (cap49152RBlks.getD 111 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_112 : cap49152BlkCheck (cap49152RBlks.getD 112 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_113 : cap49152BlkCheck (cap49152RBlks.getD 113 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_114 : cap49152BlkCheck (cap49152RBlks.getD 114 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_115 : cap49152BlkCheck (cap49152RBlks.getD 115 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_116 : cap49152BlkCheck (cap49152RBlks.getD 116 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_117 : cap49152BlkCheck (cap49152RBlks.getD 117 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_118 : cap49152BlkCheck (cap49152RBlks.getD 118 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_119 : cap49152BlkCheck (cap49152RBlks.getD 119 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_120 : cap49152BlkCheck (cap49152RBlks.getD 120 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_121 : cap49152BlkCheck (cap49152RBlks.getD 121 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_122 : cap49152BlkCheck (cap49152RBlks.getD 122 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_123 : cap49152BlkCheck (cap49152RBlks.getD 123 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_124 : cap49152BlkCheck (cap49152RBlks.getD 124 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_125 : cap49152BlkCheck (cap49152RBlks.getD 125 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_126 : cap49152BlkCheck (cap49152RBlks.getD 126 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_127 : cap49152BlkCheck (cap49152RBlks.getD 127 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_128 : cap49152BlkCheck (cap49152RBlks.getD 128 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_129 : cap49152BlkCheck (cap49152RBlks.getD 129 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_130 : cap49152BlkCheck (cap49152RBlks.getD 130 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_131 : cap49152BlkCheck (cap49152RBlks.getD 131 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_132 : cap49152BlkCheck (cap49152RBlks.getD 132 cap49152RBlkDef) = true := by decide +kernel
private lemma cap49152RBlk_chk_133 : cap49152BlkCheck (cap49152RBlks.getD 133 cap49152RBlkDef) = true := by decide +kernel

lemma cap49152RBlks_all_chk : ∀ blk ∈ cap49152RBlks, cap49152BlkCheck blk = true := by
  have hlen : cap49152RBlks.length = 134 := by decide
  intro blk hblk
  rcases List.mem_iff_getElem.mp hblk with ⟨k, hk, rfl⟩
  rw [← List.getD_eq_getElem cap49152RBlks cap49152RBlkDef hk]
  by_cases h_0_134 : k < 67
  · by_cases h_0_67 : k < 33
    · by_cases h_0_33 : k < 16
      · by_cases h_0_16 : k < 8
        · by_cases h_0_8 : k < 4
          · by_cases h_0_4 : k < 2
            · by_cases h_0_2 : k < 1
              · rw [show k = 0 by omega]; exact cap49152RBlk_chk_0
              · rw [show k = 1 by omega]; exact cap49152RBlk_chk_1
            · by_cases h_2_4 : k < 3
              · rw [show k = 2 by omega]; exact cap49152RBlk_chk_2
              · rw [show k = 3 by omega]; exact cap49152RBlk_chk_3
          · by_cases h_4_8 : k < 6
            · by_cases h_4_6 : k < 5
              · rw [show k = 4 by omega]; exact cap49152RBlk_chk_4
              · rw [show k = 5 by omega]; exact cap49152RBlk_chk_5
            · by_cases h_6_8 : k < 7
              · rw [show k = 6 by omega]; exact cap49152RBlk_chk_6
              · rw [show k = 7 by omega]; exact cap49152RBlk_chk_7
        · by_cases h_8_16 : k < 12
          · by_cases h_8_12 : k < 10
            · by_cases h_8_10 : k < 9
              · rw [show k = 8 by omega]; exact cap49152RBlk_chk_8
              · rw [show k = 9 by omega]; exact cap49152RBlk_chk_9
            · by_cases h_10_12 : k < 11
              · rw [show k = 10 by omega]; exact cap49152RBlk_chk_10
              · rw [show k = 11 by omega]; exact cap49152RBlk_chk_11
          · by_cases h_12_16 : k < 14
            · by_cases h_12_14 : k < 13
              · rw [show k = 12 by omega]; exact cap49152RBlk_chk_12
              · rw [show k = 13 by omega]; exact cap49152RBlk_chk_13
            · by_cases h_14_16 : k < 15
              · rw [show k = 14 by omega]; exact cap49152RBlk_chk_14
              · rw [show k = 15 by omega]; exact cap49152RBlk_chk_15
      · by_cases h_16_33 : k < 24
        · by_cases h_16_24 : k < 20
          · by_cases h_16_20 : k < 18
            · by_cases h_16_18 : k < 17
              · rw [show k = 16 by omega]; exact cap49152RBlk_chk_16
              · rw [show k = 17 by omega]; exact cap49152RBlk_chk_17
            · by_cases h_18_20 : k < 19
              · rw [show k = 18 by omega]; exact cap49152RBlk_chk_18
              · rw [show k = 19 by omega]; exact cap49152RBlk_chk_19
          · by_cases h_20_24 : k < 22
            · by_cases h_20_22 : k < 21
              · rw [show k = 20 by omega]; exact cap49152RBlk_chk_20
              · rw [show k = 21 by omega]; exact cap49152RBlk_chk_21
            · by_cases h_22_24 : k < 23
              · rw [show k = 22 by omega]; exact cap49152RBlk_chk_22
              · rw [show k = 23 by omega]; exact cap49152RBlk_chk_23
        · by_cases h_24_33 : k < 28
          · by_cases h_24_28 : k < 26
            · by_cases h_24_26 : k < 25
              · rw [show k = 24 by omega]; exact cap49152RBlk_chk_24
              · rw [show k = 25 by omega]; exact cap49152RBlk_chk_25
            · by_cases h_26_28 : k < 27
              · rw [show k = 26 by omega]; exact cap49152RBlk_chk_26
              · rw [show k = 27 by omega]; exact cap49152RBlk_chk_27
          · by_cases h_28_33 : k < 30
            · by_cases h_28_30 : k < 29
              · rw [show k = 28 by omega]; exact cap49152RBlk_chk_28
              · rw [show k = 29 by omega]; exact cap49152RBlk_chk_29
            · by_cases h_30_33 : k < 31
              · rw [show k = 30 by omega]; exact cap49152RBlk_chk_30
              · by_cases h_31_33 : k < 32
                · rw [show k = 31 by omega]; exact cap49152RBlk_chk_31
                · rw [show k = 32 by omega]; exact cap49152RBlk_chk_32
    · by_cases h_33_67 : k < 50
      · by_cases h_33_50 : k < 41
        · by_cases h_33_41 : k < 37
          · by_cases h_33_37 : k < 35
            · by_cases h_33_35 : k < 34
              · rw [show k = 33 by omega]; exact cap49152RBlk_chk_33
              · rw [show k = 34 by omega]; exact cap49152RBlk_chk_34
            · by_cases h_35_37 : k < 36
              · rw [show k = 35 by omega]; exact cap49152RBlk_chk_35
              · rw [show k = 36 by omega]; exact cap49152RBlk_chk_36
          · by_cases h_37_41 : k < 39
            · by_cases h_37_39 : k < 38
              · rw [show k = 37 by omega]; exact cap49152RBlk_chk_37
              · rw [show k = 38 by omega]; exact cap49152RBlk_chk_38
            · by_cases h_39_41 : k < 40
              · rw [show k = 39 by omega]; exact cap49152RBlk_chk_39
              · rw [show k = 40 by omega]; exact cap49152RBlk_chk_40
        · by_cases h_41_50 : k < 45
          · by_cases h_41_45 : k < 43
            · by_cases h_41_43 : k < 42
              · rw [show k = 41 by omega]; exact cap49152RBlk_chk_41
              · rw [show k = 42 by omega]; exact cap49152RBlk_chk_42
            · by_cases h_43_45 : k < 44
              · rw [show k = 43 by omega]; exact cap49152RBlk_chk_43
              · rw [show k = 44 by omega]; exact cap49152RBlk_chk_44
          · by_cases h_45_50 : k < 47
            · by_cases h_45_47 : k < 46
              · rw [show k = 45 by omega]; exact cap49152RBlk_chk_45
              · rw [show k = 46 by omega]; exact cap49152RBlk_chk_46
            · by_cases h_47_50 : k < 48
              · rw [show k = 47 by omega]; exact cap49152RBlk_chk_47
              · by_cases h_48_50 : k < 49
                · rw [show k = 48 by omega]; exact cap49152RBlk_chk_48
                · rw [show k = 49 by omega]; exact cap49152RBlk_chk_49
      · by_cases h_50_67 : k < 58
        · by_cases h_50_58 : k < 54
          · by_cases h_50_54 : k < 52
            · by_cases h_50_52 : k < 51
              · rw [show k = 50 by omega]; exact cap49152RBlk_chk_50
              · rw [show k = 51 by omega]; exact cap49152RBlk_chk_51
            · by_cases h_52_54 : k < 53
              · rw [show k = 52 by omega]; exact cap49152RBlk_chk_52
              · rw [show k = 53 by omega]; exact cap49152RBlk_chk_53
          · by_cases h_54_58 : k < 56
            · by_cases h_54_56 : k < 55
              · rw [show k = 54 by omega]; exact cap49152RBlk_chk_54
              · rw [show k = 55 by omega]; exact cap49152RBlk_chk_55
            · by_cases h_56_58 : k < 57
              · rw [show k = 56 by omega]; exact cap49152RBlk_chk_56
              · rw [show k = 57 by omega]; exact cap49152RBlk_chk_57
        · by_cases h_58_67 : k < 62
          · by_cases h_58_62 : k < 60
            · by_cases h_58_60 : k < 59
              · rw [show k = 58 by omega]; exact cap49152RBlk_chk_58
              · rw [show k = 59 by omega]; exact cap49152RBlk_chk_59
            · by_cases h_60_62 : k < 61
              · rw [show k = 60 by omega]; exact cap49152RBlk_chk_60
              · rw [show k = 61 by omega]; exact cap49152RBlk_chk_61
          · by_cases h_62_67 : k < 64
            · by_cases h_62_64 : k < 63
              · rw [show k = 62 by omega]; exact cap49152RBlk_chk_62
              · rw [show k = 63 by omega]; exact cap49152RBlk_chk_63
            · by_cases h_64_67 : k < 65
              · rw [show k = 64 by omega]; exact cap49152RBlk_chk_64
              · by_cases h_65_67 : k < 66
                · rw [show k = 65 by omega]; exact cap49152RBlk_chk_65
                · rw [show k = 66 by omega]; exact cap49152RBlk_chk_66
  · by_cases h_67_134 : k < 100
    · by_cases h_67_100 : k < 83
      · by_cases h_67_83 : k < 75
        · by_cases h_67_75 : k < 71
          · by_cases h_67_71 : k < 69
            · by_cases h_67_69 : k < 68
              · rw [show k = 67 by omega]; exact cap49152RBlk_chk_67
              · rw [show k = 68 by omega]; exact cap49152RBlk_chk_68
            · by_cases h_69_71 : k < 70
              · rw [show k = 69 by omega]; exact cap49152RBlk_chk_69
              · rw [show k = 70 by omega]; exact cap49152RBlk_chk_70
          · by_cases h_71_75 : k < 73
            · by_cases h_71_73 : k < 72
              · rw [show k = 71 by omega]; exact cap49152RBlk_chk_71
              · rw [show k = 72 by omega]; exact cap49152RBlk_chk_72
            · by_cases h_73_75 : k < 74
              · rw [show k = 73 by omega]; exact cap49152RBlk_chk_73
              · rw [show k = 74 by omega]; exact cap49152RBlk_chk_74
        · by_cases h_75_83 : k < 79
          · by_cases h_75_79 : k < 77
            · by_cases h_75_77 : k < 76
              · rw [show k = 75 by omega]; exact cap49152RBlk_chk_75
              · rw [show k = 76 by omega]; exact cap49152RBlk_chk_76
            · by_cases h_77_79 : k < 78
              · rw [show k = 77 by omega]; exact cap49152RBlk_chk_77
              · rw [show k = 78 by omega]; exact cap49152RBlk_chk_78
          · by_cases h_79_83 : k < 81
            · by_cases h_79_81 : k < 80
              · rw [show k = 79 by omega]; exact cap49152RBlk_chk_79
              · rw [show k = 80 by omega]; exact cap49152RBlk_chk_80
            · by_cases h_81_83 : k < 82
              · rw [show k = 81 by omega]; exact cap49152RBlk_chk_81
              · rw [show k = 82 by omega]; exact cap49152RBlk_chk_82
      · by_cases h_83_100 : k < 91
        · by_cases h_83_91 : k < 87
          · by_cases h_83_87 : k < 85
            · by_cases h_83_85 : k < 84
              · rw [show k = 83 by omega]; exact cap49152RBlk_chk_83
              · rw [show k = 84 by omega]; exact cap49152RBlk_chk_84
            · by_cases h_85_87 : k < 86
              · rw [show k = 85 by omega]; exact cap49152RBlk_chk_85
              · rw [show k = 86 by omega]; exact cap49152RBlk_chk_86
          · by_cases h_87_91 : k < 89
            · by_cases h_87_89 : k < 88
              · rw [show k = 87 by omega]; exact cap49152RBlk_chk_87
              · rw [show k = 88 by omega]; exact cap49152RBlk_chk_88
            · by_cases h_89_91 : k < 90
              · rw [show k = 89 by omega]; exact cap49152RBlk_chk_89
              · rw [show k = 90 by omega]; exact cap49152RBlk_chk_90
        · by_cases h_91_100 : k < 95
          · by_cases h_91_95 : k < 93
            · by_cases h_91_93 : k < 92
              · rw [show k = 91 by omega]; exact cap49152RBlk_chk_91
              · rw [show k = 92 by omega]; exact cap49152RBlk_chk_92
            · by_cases h_93_95 : k < 94
              · rw [show k = 93 by omega]; exact cap49152RBlk_chk_93
              · rw [show k = 94 by omega]; exact cap49152RBlk_chk_94
          · by_cases h_95_100 : k < 97
            · by_cases h_95_97 : k < 96
              · rw [show k = 95 by omega]; exact cap49152RBlk_chk_95
              · rw [show k = 96 by omega]; exact cap49152RBlk_chk_96
            · by_cases h_97_100 : k < 98
              · rw [show k = 97 by omega]; exact cap49152RBlk_chk_97
              · by_cases h_98_100 : k < 99
                · rw [show k = 98 by omega]; exact cap49152RBlk_chk_98
                · rw [show k = 99 by omega]; exact cap49152RBlk_chk_99
    · by_cases h_100_134 : k < 117
      · by_cases h_100_117 : k < 108
        · by_cases h_100_108 : k < 104
          · by_cases h_100_104 : k < 102
            · by_cases h_100_102 : k < 101
              · rw [show k = 100 by omega]; exact cap49152RBlk_chk_100
              · rw [show k = 101 by omega]; exact cap49152RBlk_chk_101
            · by_cases h_102_104 : k < 103
              · rw [show k = 102 by omega]; exact cap49152RBlk_chk_102
              · rw [show k = 103 by omega]; exact cap49152RBlk_chk_103
          · by_cases h_104_108 : k < 106
            · by_cases h_104_106 : k < 105
              · rw [show k = 104 by omega]; exact cap49152RBlk_chk_104
              · rw [show k = 105 by omega]; exact cap49152RBlk_chk_105
            · by_cases h_106_108 : k < 107
              · rw [show k = 106 by omega]; exact cap49152RBlk_chk_106
              · rw [show k = 107 by omega]; exact cap49152RBlk_chk_107
        · by_cases h_108_117 : k < 112
          · by_cases h_108_112 : k < 110
            · by_cases h_108_110 : k < 109
              · rw [show k = 108 by omega]; exact cap49152RBlk_chk_108
              · rw [show k = 109 by omega]; exact cap49152RBlk_chk_109
            · by_cases h_110_112 : k < 111
              · rw [show k = 110 by omega]; exact cap49152RBlk_chk_110
              · rw [show k = 111 by omega]; exact cap49152RBlk_chk_111
          · by_cases h_112_117 : k < 114
            · by_cases h_112_114 : k < 113
              · rw [show k = 112 by omega]; exact cap49152RBlk_chk_112
              · rw [show k = 113 by omega]; exact cap49152RBlk_chk_113
            · by_cases h_114_117 : k < 115
              · rw [show k = 114 by omega]; exact cap49152RBlk_chk_114
              · by_cases h_115_117 : k < 116
                · rw [show k = 115 by omega]; exact cap49152RBlk_chk_115
                · rw [show k = 116 by omega]; exact cap49152RBlk_chk_116
      · by_cases h_117_134 : k < 125
        · by_cases h_117_125 : k < 121
          · by_cases h_117_121 : k < 119
            · by_cases h_117_119 : k < 118
              · rw [show k = 117 by omega]; exact cap49152RBlk_chk_117
              · rw [show k = 118 by omega]; exact cap49152RBlk_chk_118
            · by_cases h_119_121 : k < 120
              · rw [show k = 119 by omega]; exact cap49152RBlk_chk_119
              · rw [show k = 120 by omega]; exact cap49152RBlk_chk_120
          · by_cases h_121_125 : k < 123
            · by_cases h_121_123 : k < 122
              · rw [show k = 121 by omega]; exact cap49152RBlk_chk_121
              · rw [show k = 122 by omega]; exact cap49152RBlk_chk_122
            · by_cases h_123_125 : k < 124
              · rw [show k = 123 by omega]; exact cap49152RBlk_chk_123
              · rw [show k = 124 by omega]; exact cap49152RBlk_chk_124
        · by_cases h_125_134 : k < 129
          · by_cases h_125_129 : k < 127
            · by_cases h_125_127 : k < 126
              · rw [show k = 125 by omega]; exact cap49152RBlk_chk_125
              · rw [show k = 126 by omega]; exact cap49152RBlk_chk_126
            · by_cases h_127_129 : k < 128
              · rw [show k = 127 by omega]; exact cap49152RBlk_chk_127
              · rw [show k = 128 by omega]; exact cap49152RBlk_chk_128
          · by_cases h_129_134 : k < 131
            · by_cases h_129_131 : k < 130
              · rw [show k = 129 by omega]; exact cap49152RBlk_chk_129
              · rw [show k = 130 by omega]; exact cap49152RBlk_chk_130
            · by_cases h_131_134 : k < 132
              · rw [show k = 131 by omega]; exact cap49152RBlk_chk_131
              · by_cases h_132_134 : k < 133
                · rw [show k = 132 by omega]; exact cap49152RBlk_chk_132
                · rw [show k = 133 by omega]; exact cap49152RBlk_chk_133

def cap49152RBd32List : List (List ℤ) := [
  [5024771021751853483, 253374175948000013863, 2563376537605565608308, 5908625008461180299432, 7417537456037529212699, 3963705319617904894644, 10348814429262899257500, 25670013921627886412827, 20609245559586158799125, 7380430174225637920611, 9324110366283615601996],
  [253374175948000013863, 9342381135119068332705, 135603509142516496227138, 329373164344040013086858, 487800870965935503816932, 313343999771493991178557, 469379516574613439317319, 1023027367184560814057385, 1118758111198469638006515, 469869030280401823473295, 405667257564453591566629],
  [2563376537605565608308, 135603509142516496227138, 1331144013545355883238445, 3114723921002207845856830, 3807953951943322950580155, 2192239138303515759013425, 5562486682279254345012904, 13896177335974206027212085, 10903298883047374311903648, 4087871382222393862610012, 4822186772144882306975259],
  [5908625008461180299432, 329373164344040013086858, 3114723921002207845856830, 7243842941605605653623538, 8421668128875554425310304, 4800607602368762672427823, 13501015425332552447747798, 34302911446509985489118562, 25494631594494726191818825, 9619932641848475464881843, 11165173233465669267827144],
  [7417537456037529212699, 487800870965935503816932, 3807953951943322950580155, 8421668128875554425310304, 8307223332884183554577298, 3958268932259608602616062, 18034189880012071724564156, 48658165422994367529116629, 30627590584047164978828231, 10824572088251494793255321, 14854794333327023757232875],
  [3963705319617904894644, 313343999771493991178557, 2192239138303515759013425, 4800607602368762672427823, 3958268932259608602616062, 1412193021081022702719054, 11459074454128819065727012, 32361284869895851961240873, 18121901500170693728294151, 6051083932106652347475122, 9414774806211617346892021],
  [10348814429262899257500, 469379516574613439317319, 5562486682279254345012904, 13501015425332552447747798, 18034189880012071724564156, 11459074454128819065727012, 21682555800895742353564801, 50766375148358829662555705, 45892848634048452089260839, 18388674633881848456283254, 18151177868268669250078971],
  [25670013921627886412827, 1023027367184560814057385, 13896177335974206027212085, 34302911446509985489118562, 48658165422994367529116629, 32361284869895851961240873, 50766375148358829662555705, 112225369897678600362547947, 114280948835510543423530632, 47462549934403436507584471, 42202344053484058766718347],
  [20609245559586158799125, 1118758111198469638006515, 10903298883047374311903648, 25494631594494726191818825, 30627590584047164978828231, 18121901500170693728294151, 45892848634048452089260839, 114280948835510543423530632, 88746942415036455926716605, 34166394068325469880093012, 37614769470661725657644804],
  [7380430174225637920611, 469869030280401823473295, 4087871382222393862610012, 9619932641848475464881843, 10824572088251494793255321, 6051083932106652347475122, 18388674633881848456283254, 47462549934403436507584471, 34166394068325469880093012, 12793815069389329058901423, 15090816461955664658764647],
  [9324110366283615601996, 405667257564453591566629, 4822186772144882306975259, 11165173233465669267827144, 14854794333327023757232875, 9414774806211617346892021, 18151177868268669250078971, 42202344053484058766718347, 37614769470661725657644804, 15090816461955664658764647, 15020770534680400486152477]
]
def cap49152RBd32 (s₁ s₂ : Fin 11) : ℤ := (cap49152RBd32List.getD s₁.1 []).getD s₂.1 0

lemma cap49152RBd32_nn : ∀ s₁ s₂ : Fin 11, 0 ≤ cap49152RBd32 s₁ s₂ := by decide +kernel

private def cap49152L1Sum_0 : List (List ℤ) := [[456464460556425, 21331938513263902, 77021354264225474, 468382180775533104, 6933214426189086500, 11804982102082349686, 546486712158061105, 7799339026556986596, 9752238362096286275, 11467790578013728144, 11597962563471666358], [21331938513263902, 1020305392854332121, 4029705589240955594, 25638127171161758401, 371392389756340799633, 624122846988049353546, 28386233930146390621, 415245280869069147376, 530368729927015935888, 613677715109562985355, 619793048117946666066], [77021354264225474, 4029705589240955594, 13342387158162829734, 62012409384968785609, 859106690104758439865, 1438491355119144109592, 70473982537435958192, 966226149451546015207, 1233667007627665545529, 1419171039087578900380, 1433901416597904770326], [468382180775533104, 25638127171161758401, 62012409384968785609, 70024429385190720652, 527308826271178074957, 867045717662324196592, 111908278901174538484, 683225836044867646210, 796442274928952346226, 870998549722793124777, 892036002980712550160], [6933214426189086500, 371392389756340799633, 859106690104758439865, 527308826271178074957, 320307436517516373955, 306233849135457334969, 1112986127977010482888, 1784381894699653629003, 1058621456982222778575, 530203815109112135189, 725717111952575658547], [11804982102082349686, 624122846988049353546, 1438491355119144109592, 867045717662324196592, 306233849135457334969, 129979804719942373328, 1845643973426898697579, 2724894127692027292004, 1438639253605306303637, 507902941551449854884, 830808125152921212672], [546486712158061105, 28386233930146390621, 70473982537435958192, 111908278901174538484, 1112986127977010482888, 1845643973426898697579, 158285428851389210905, 1338337393121428509797, 1638649704476653749188, 1838215195639123567450, 1868737569732812152653], [7799339026556986596, 415245280869069147376, 966226149451546015207, 683225836044867646210, 1784381894699653629003, 2724894127692027292004, 1338337393121428509797, 3565264086812187374919, 3228722358877179873538, 2947671952577804499812, 3185898594259656642578], [9752238362096286275, 530368729927015935888, 1233667007627665545529, 796442274928952346226, 1058621456982222778575, 1438639253605306303637, 1638649704476653749188, 3228722358877179873538, 2381566832482124457329, 1749785703939444775735, 2039775484662967522059], [11467790578013728144, 613677715109562985355, 1419171039087578900380, 870998549722793124777, 530203815109112135189, 507902941551449854884, 1838215195639123567450, 2947671952577804499812, 1749785703939444775735, 877643980297131723322, 1200474581261351903182], [11597962563471666358, 619793048117946666066, 1433901416597904770326, 892036002980712550160, 725717111952575658547, 830808125152921212672, 1868737569732812152653, 3185898594259656642578, 2039775484662967522059, 1200474581261351903182, 1529061223353950500975]]
private lemma cap49152L1Chk_0 : decide (cap49152L1Fold cap49152RBlks_0 = cap49152L1Sum_0) = true := by decide +kernel
private def cap49152L1Sum_1 : List (List ℤ) := [[900876931658187705, 43001948904214019095, 303431737229359633633, 616991729435850794208, 1044751622867987425179, 261366701892726497543, 720559975250453134728, 1534176082409189260543, 2224908792258595497736, 386173638000604468259, 1423220358507917826762], [43001948904214019095, 2393171691678688074752, 15301808954360078836445, 30573958456478344754768, 58950530350766578535651, 18992469656987391992783, 34651389878318333902333, 83008114089591458603267, 126932973920911049587578, 32038033329604324463493, 84295589007145949243588], [303431737229359633633, 15301808954360078836445, 103339811967956289909147, 201377130807641965151436, 345510132985173740142712, 98158834328352700979235, 248671532487354452483017, 561188203756151784211039, 757113146045227103729539, 160463639248316455262435, 488949527841997993880273], [616991729435850794208, 30573958456478344754768, 201377130807641965151436, 337876531994768440904823, 471403471518184839134130, 125746640089629109017315, 539479888062852851343825, 1254648215285580250745062, 1183827445521812787940436, 264943282600948490397870, 739508149423249453332456], [1044751622867987425179, 58950530350766578535651, 345510132985173740142712, 471403471518184839134130, 482292800264258118960992, 124107309093227275933617, 973965876553122537200843, 2330108371022445355982283, 1547388148414327579212167, 412032154524942425679471, 932331380381346493791131], [261366701892726497543, 18992469656987391992783, 98158834328352700979235, 125746640089629109017315, 124107309093227275933617, 31912257897844647823823, 260506468332254239173909, 609829492100726226483705, 401810984377842534253857, 107604294459466920237169, 241740796796025660057262], [720559975250453134728, 34651389878318333902333, 248671532487354452483017, 539479888062852851343825, 973965876553122537200843, 260506468332254239173909, 556852081557707896695893, 1146151987334241191593708, 1975753228720253865203873, 336583324989412392650904, 1277572417998405610378530], [1534176082409189260543, 83008114089591458603267, 561188203756151784211039, 1254648215285580250745062, 2330108371022445355982283, 609829492100726226483705, 1146151987334241191593708, 2141855280727768380972205, 4512832353244067995874998, 668781141532908240546012, 2928025197620667394638158], [2224908792258595497736, 126932973920911049587578, 757113146045227103729539, 1183827445521812787940436, 1547388148414327579212167, 401810984377842534253857, 1975753228720253865203873, 4512832353244067995874998, 3999455605320009777663009, 890941055987102817595007, 2477869255355935895080152], [386173638000604468259, 32038033329604324463493, 160463639248316455262435, 264943282600948490397870, 412032154524942425679471, 107604294459466920237169, 336583324989412392650904, 668781141532908240546012, 890941055987102817595007, 159872172372822152578474, 567589773193277774452546], [1423220358507917826762, 84295589007145949243588, 488949527841997993880273, 739508149423249453332456, 932331380381346493791131, 241740796796025660057262, 1277572417998405610378530, 2928025197620667394638158, 2477869255355935895080152, 567589773193277774452546, 1529481125132035216937733]]
private lemma cap49152L1Chk_1 : decide (cap49152L1Fold cap49152RBlks_1 = cap49152L1Sum_1) = true := by decide +kernel
private def cap49152L1Sum_2 : List (List ℤ) := [[4055633805165267389, 206757038686253718478, 2253194870499603114812, 5272157864229454102907, 6300192114031654780046, 3668326600111201926726, 9565611635711933014646, 23915999632398513995636, 18301662114276135572095, 6960694281698186375231, 7800832544221972958018], [206757038686253718478, 6750819628316695414402, 119872690887749736863138, 297574797222295377115335, 425169406536818596271553, 292586103564772650810750, 431103441786627624381894, 927716547865956170438705, 986659764141305969509774, 435778505972960980868788, 316120577167628750056887], [2253194870499603114812, 119872690887749736863138, 1226330372578108452369397, 2909227815608413565926118, 3456978677928156763552233, 2090914143727969523115585, 5304452745818089467980825, 13306396895023111039110538, 10129429730019265022775147, 3920961472159142234080537, 4323637431606329157986921], [5272157864229454102907, 297574797222295377115335, 2909227815608413565926118, 6894603635202960721304005, 7936341114357084124947028, 4669028111159863702569638, 12935471883325944943343128, 32969989912594627452411756, 24267031422290776000505164, 9340233620820243376008359, 10401399414942944992332943], [6300192114031654780046, 425169406536818596271553, 3456978677928156763552233, 7936341114357084124947028, 7758016199708511169194447, 3812292670223522978166205, 17006818179232368362775275, 46137007646839956862089499, 29028918734469338736956397, 10397796143441418840636762, 13834409454517667698575005], [3668326600111201926726, 292586103564772650810750, 2090914143727969523115585, 4669028111159863702569638, 3812292670223522978166205, 1373144859132113498429133, 11178120647704783728776451, 31682688034593942661544688, 17699637546402266798603262, 5937463782929001877996268, 9142941988222517740004022], [9565611635711933014646, 431103441786627624381894, 5304452745818089467980825, 12935471883325944943343128, 17006818179232368362775275, 11178120647704783728776451, 21055149306135759316909910, 49395909201012432648738154, 43814443537814561643170579, 18018145639491085124485876, 16793278984762465536184186], [23915999632398513995636, 927716547865956170438705, 13306396895023111039110538, 32969989912594627452411756, 46137007646839956862089499, 31682688034593942661544688, 49395909201012432648738154, 109355619043869803313111382, 109464116402132139922106930, 46696421091041840770974210, 38999817309706812643587473], [18301662114276135572095, 986659764141305969509774, 10129429730019265022775147, 24267031422290776000505164, 29028918734469338736956397, 17699637546402266798603262, 43814443537814561643170579, 109464116402132139922106930, 84577886591455277528591370, 33219579080621919460393485, 35046076245641597221080989], [6960694281698186375231, 435778505972960980868788, 3920961472159142234080537, 9340233620820243376008359, 10397796143441418840636762, 5937463782929001877996268, 18018145639491085124485876, 46696421091041840770974210, 33219579080621919460393485, 12615403185536424676080411, 14495395291268039788713782], [7800832544221972958018, 316120577167628750056887, 4323637431606329157986921, 10401399414942944992332943, 13834409454517667698575005, 9142941988222517740004022, 16793278984762465536184186, 38999817309706812643587473, 35046076245641597221080989, 14495395291268039788713782, 13373605725978969912044251]]
private lemma cap49152L1Chk_2 : decide (cap49152L1Fold cap49152RBlks_2 = cap49152L1Sum_2) = true := by decide +kernel
private def cap49152L1Sum_3 : List (List ℤ) := [[56391263883333426, 3101959810574211252, 6124072261860968820, 17124091341296686546, 51100013731189044447, 17968722923350885496, 56456507273070291514, 186762774240559819779, 69259594608278081634, 21904736694000356474, 71934657851381528181], [3101959810574211252, 176159796788925478238, 401400992372790987603, 1117859107870842435073, 2682238070454817914892, 958537771978645670465, 3352901778582237189158, 10797223642366188191450, 4478010627890010192881, 1430716879874487995098, 3919226023239809316263], [6124072261860968820, 401400992372790987603, 1433376776516138986970, 3964124142629253384983, 3903288552009455330231, 1524682538236878983080, 9023606624739460552510, 26417915755495697502553, 15338022160723017644073, 5017223786743674118646, 7369642867573864178459], [17124091341296686546, 1117859107870842435073, 3964124142629253384983, 10974784225831976035721, 10985856335775707397966, 4269200161614894487352, 25030498877553773116228, 73443607814426690380455, 42345875518250695379912, 13851034453462105604224, 20642177121083169455866], [51100013731189044447, 2682238070454817914892, 3903288552009455330231, 10985856335775707397966, 48008258745238721312105, 16158202159040405190359, 45107675866426264705928, 157043365076544615534155, 45523201532177114978053, 13968854973362493085635, 66239238208107257495491], [17968722923350885496, 958537771978645670465, 1524682538236878983080, 4269200161614894487352, 16158202159040405190359, 5430881622982279022526, 16503875453620352724702, 56646946076193680559530, 17663692470871189024477, 5438357224811079975030, 23126136025646932360052], [56456507273070291514, 3352901778582237189158, 9023606624739460552510, 25030498877553773116228, 45107675866426264705928, 16503875453620352724702, 67597269152763331443242, 210454527846029541648863, 99236218998044727621649, 32016751547215926134348, 70297963642027698020646], [186762774240559819779, 10797223642366188191450, 26417915755495697502553, 73443607814426690380455, 157043365076544615534155, 56646946076193680559530, 210454527846029541648863, 668272197973489058987242, 292744131647939199913390, 93987665983742856801720, 234733540959223908421288], [69259594608278081634, 4478010627890010192881, 15338022160723017644073, 42345875518250695379912, 45523201532177114978053, 17663692470871189024477, 99236218998044727621649, 292744131647939199913390, 165949529614788339439747, 54054682380194242127535, 83462604397754199514955], [21904736694000356474, 1430716879874487995098, 5017223786743674118646, 13851034453462105604224, 13968854973362493085635, 5438357224811079975030, 32016751547215926134348, 93987665983742856801720, 54054682380194242127535, 17658119676000742079676, 26354537661657475764086], [71934657851381528181, 3919226023239809316263, 7369642867573864178459, 20642177121083169455866, 66239238208107257495491, 23126136025646932360052, 70297963642027698020646, 234733540959223908421288, 83462604397754199514955, 26354537661657475764086, 92223910097532276800047]]
private lemma cap49152L1Chk_3 : decide (cap49152L1Fold cap49152RBlks_3 = cap49152L1Sum_3) = true := by decide +kernel
private def cap49152L1Sum_4 : List (List ℤ) := [[11412556584508538, 491896608444801136, 548836260477665569, 1882941273803182667, 14560490980508876527, 4238312588543235193, 5639824315284755507, 25276093553066350273, 3662820081053361385, 189727254832992503, 16524843138871622677], [491896608444801136, 21209712941905033192, 23578602444648584358, 80911430224287023281, 627303618139170295203, 182765930767253351013, 243396897155097453313, 1090236305777927676587, 156993778435592780394, 8096382852467160561, 712072318321136283825], [548836260477665569, 23578602444648584358, 27109835616839143197, 92838034138092608684, 702745787878233115114, 202986353837511825933, 268323366533528038360, 1208095289995960372748, 184317814531502209360, 9875989103920248014, 796268412383386159280], [1882941273803182667, 80911430224287023281, 92838034138092608684, 317965752659324658337, 2410377838238575756223, 696605239992642156926, 921246787299705406133, 4146484979306227935079, 630408888957755647087, 33705424098699746613, 2731455975410940155719], [14560490980508876527, 627303618139170295203, 702745787878233115114, 2410377838238575756223, 18585766729658028735799, 5404516934682485990912, 7185162232177549399222, 32221658160721041881689, 4701878174339324903039, 244731496661921718264, 21088543107949731712701], [4238312588543235193, 182765930767253351013, 202986353837511825933, 696605239992642156926, 5404516934682485990912, 1575042623362335070244, 2097818664733846354371, 9395502997297365360946, 1350637666107900108918, 69594551821019411771, 6135077042274093258013], [5639824315284755507, 243396897155097453313, 268323366533528038360, 921246787299705406133, 7185162232177549399222, 2097818664733846354371, 2798858620660419304851, 12521094773004852065183, 1776998811115199515550, 90702658495889444676, 8159764296037593342956], [25276093553066350273, 1090236305777927676587, 1208095289995960372748, 4146484979306227935079, 32221658160721041881689, 9395502997297365360946, 12521094773004852065183, 56058111020727422102199, 8027226127519125761776, 412363892366834762717, 36582106603095163428850], [3662820081053361385, 156993778435592780394, 184317814531502209360, 630408888957755647087, 4701878174339324903039, 1350637666107900108918, 1776998811115199515550, 8027226127519125761776, 1269121813898156565150, 69463632313915201250, 5321589781775374446649], [189727254832992503, 8096382852467160561, 9875989103920248014, 33705424098699746613, 244731496661921718264, 69594551821019411771, 90702658495889444676, 412363892366834762717, 69463632313915201250, 3947823784356439540, 276385251428267931051], [16524843138871622677, 712072318321136283825, 796268412383386159280, 2731455975410940155719, 21088543107949731712701, 6135077042274093258013, 8159764296037593342956, 36582106603095163428850, 5321589781775374446649, 276385251428267931051, 23930712248509129869471]]
private lemma cap49152L1Chk_4 : decide (cap49152L1Fold cap49152RBlks_4 = cap49152L1Sum_4) = true := by decide +kernel
private lemma cap49152L1Total_ok : (List.finRange 11).all (fun s₁ => (List.finRange 11).all (fun s₂ => decide (cap49152MatGet cap49152L1Sum_0 s₁ s₂ + cap49152MatGet cap49152L1Sum_1 s₁ s₂ + cap49152MatGet cap49152L1Sum_2 s₁ s₂ + cap49152MatGet cap49152L1Sum_3 s₁ s₂ + cap49152MatGet cap49152L1Sum_4 s₁ s₂ ≤ cap49152RBd32 s₁ s₂))) = true := by decide +kernel

lemma cap49152RBd32_sum_ok : ∀ s₁ s₂ : Fin 11, (cap49152RBlks.map (fun b => cdivNat (cap49152BlkL1 b s₁ s₂) 1000000000000)).sum ≤ cap49152RBd32 s₁ s₂ := by
  intro s₁ s₂
  have htot := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp cap49152L1Total_ok s₁ (List.mem_finRange s₁)) s₂ (List.mem_finRange s₂))
  have h0 : cap49152MatGet [] s₁ s₂ = 0 := by simp [cap49152MatGet]
  have hc0 : (cap49152RBlks_0.map (fun b => cdivNat (cap49152BlkL1 b s₁ s₂) 1000000000000)).sum = cap49152MatGet cap49152L1Sum_0 s₁ s₂ := by
    have heq := of_decide_eq_true cap49152L1Chk_0
    have hf := cap49152MatGet_foldl cap49152RBlks_0 [] s₁ s₂
    unfold cap49152L1Fold at heq; rw [heq, h0, zero_add] at hf; exact hf.symm
  have hc1 : (cap49152RBlks_1.map (fun b => cdivNat (cap49152BlkL1 b s₁ s₂) 1000000000000)).sum = cap49152MatGet cap49152L1Sum_1 s₁ s₂ := by
    have heq := of_decide_eq_true cap49152L1Chk_1
    have hf := cap49152MatGet_foldl cap49152RBlks_1 [] s₁ s₂
    unfold cap49152L1Fold at heq; rw [heq, h0, zero_add] at hf; exact hf.symm
  have hc2 : (cap49152RBlks_2.map (fun b => cdivNat (cap49152BlkL1 b s₁ s₂) 1000000000000)).sum = cap49152MatGet cap49152L1Sum_2 s₁ s₂ := by
    have heq := of_decide_eq_true cap49152L1Chk_2
    have hf := cap49152MatGet_foldl cap49152RBlks_2 [] s₁ s₂
    unfold cap49152L1Fold at heq; rw [heq, h0, zero_add] at hf; exact hf.symm
  have hc3 : (cap49152RBlks_3.map (fun b => cdivNat (cap49152BlkL1 b s₁ s₂) 1000000000000)).sum = cap49152MatGet cap49152L1Sum_3 s₁ s₂ := by
    have heq := of_decide_eq_true cap49152L1Chk_3
    have hf := cap49152MatGet_foldl cap49152RBlks_3 [] s₁ s₂
    unfold cap49152L1Fold at heq; rw [heq, h0, zero_add] at hf; exact hf.symm
  have hc4 : (cap49152RBlks_4.map (fun b => cdivNat (cap49152BlkL1 b s₁ s₂) 1000000000000)).sum = cap49152MatGet cap49152L1Sum_4 s₁ s₂ := by
    have heq := of_decide_eq_true cap49152L1Chk_4
    have hf := cap49152MatGet_foldl cap49152RBlks_4 [] s₁ s₂
    unfold cap49152L1Fold at heq; rw [heq, h0, zero_add] at hf; exact hf.symm
  unfold cap49152RBlks
  simp only [List.map_append, List.sum_append]
  rw [hc0, hc1, hc2, hc3, hc4]
  exact htot

end PrimeGap186PhysicalIntegralBounds
