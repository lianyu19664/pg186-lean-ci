import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHBounds

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertAliasData

def aliasPieces0 : List (ℕ × ℕ × ℕ × ℕ) :=
[
  (0, 8000, 900, 7),
  (8000, 16000, 815, 48),
  (16000, 24000, 730, 349),
  (24000, 32000, 645, 2578),
  (32000, 40000, 560, 19046),
  (40000, 48000, 475, 140729),
  (48000, 56000, 390, 1039850),
  (56000, 64000, 305, 7683507),
  (64000, 72000, 220, 56773859),
  (72000, 80000, 135, 419505227),
  (80000, 89197, 50, 4350344504)
]

def aliasPieces1 : List (ℕ × ℕ × ℕ × ℕ) :=
[
  (89197, 95599, 117, 19126903941)
]

def aliasPieces2 : List (ℕ × ℕ × ℕ × ℕ) :=
[
  (95599, 98264, 145, 22690585669)
]

def aliasAllPieces : List (ℕ × ℕ × ℕ × ℕ) :=
  aliasPieces0 ++ aliasPieces1 ++ aliasPieces2

def trialCoeffAbs : ℕ → ℕ → ℕ
  | 0, 0 => 10000000000
  | 0, 1 => 264598476112
  | 0, 2 => 834262268474
  | 0, 3 => 3540575351215
  | 0, 4 => 5377491111325
  | 0, 5 => 116705356572254
  | 0, 6 => 121730820431102
  | 1, 0 => 71070047507
  | 1, 1 => 7222861788586
  | 1, 2 => 48747932657986
  | 1, 3 => 290976672545723
  | 1, 4 => 1136422724027134
  | 1, 5 => 2058910631434711
  | 1, 6 => 1375878942948547
  | 2, 0 => 6457252424873
  | 2, 1 => 61201446212885
  | 2, 2 => 28811649792090
  | 2, 3 => 2058803084231281
  | 2, 4 => 9970156747759406
  | 2, 5 => 38278849934023144
  | 2, 6 => 34806920812932737
  | 3, 0 => 16779263512274
  | 3, 1 => 128033707910825
  | 3, 2 => 169290603857215
  | 3, 3 => 7359669931312727
  | 3, 4 => 35090795379920588
  | 3, 5 => 120997133235510923
  | 3, 6 => 141527585901304670
  | 4, 0 => 28114161526671
  | 4, 1 => 276375633435566
  | 4, 2 => 690482702304933
  | 4, 3 => 15120456749385986
  | 4, 4 => 47650276584638031
  | 4, 5 => 372137534144492224
  | 4, 6 => 2191913505882230103
  | 5, 0 => 21150553032771
  | 5, 1 => 379875924448266
  | 5, 2 => 929062247569514
  | 5, 3 => 13967219843969236
  | 5, 4 => 168416050564605519
  | 5, 5 => 248058724714138769
  | 5, 6 => 4161797957833172083
  | 6, 0 => 19004216224617
  | 6, 1 => 136674974139652
  | 6, 2 => 183344485344333
  | 6, 3 => 1114879023072977
  | 6, 4 => 1119583327002910
  | 6, 5 => 47568062965320963
  | 6, 6 => 2537631525616777
  | 7, 0 => 31171802814567
  | 7, 1 => 97428388152051
  | 7, 2 => 526635309233054
  | 7, 3 => 1222047580792220
  | 7, 4 => 15846796161434448
  | 7, 5 => 165623953461271580
  | 7, 6 => 2358019996221938729
  | 8, 0 => 53602626608739
  | 8, 1 => 329397902441121
  | 8, 2 => 1613505134333316
  | 8, 3 => 13893066541430270
  | 8, 4 => 126262434123562668
  | 8, 5 => 239934302929501943
  | 8, 6 => 1506861482386002243
  | 9, 0 => 27653330903418
  | 9, 1 => 290549334488305
  | 9, 2 => 1847330641348475
  | 9, 3 => 28351866831729468
  | 9, 4 => 61505472221886320
  | 9, 5 => 424266003419714347
  | 9, 6 => 2585236507449911535
  | 10, 0 => 12374547113901
  | 10, 1 => 244168600145684
  | 10, 2 => 1603694896120437
  | 10, 3 => 21603130476787649
  | 10, 4 => 30285492734943698
  | 10, 5 => 381987976419637874
  | 10, 6 => 3605516061450295448
  | _, _ => 0

lemma trialCoeffAbs_eq (s : Fin 11) (d : Fin 7) :
    (trialCoefficientInteger s d).natAbs = trialCoeffAbs s.val d.val := by
  revert s d; decide +kernel

def angLen : ℕ → ℕ
  | 0 => 0
  | 1 | 2 | 3 | 4 | 5 => 1
  | 6 | 7 | 8 | 9 => 2
  | 10 => 3
  | _ => 0

lemma angLen_eq (s : Fin 11) :
    (trialAngularList s).length = angLen s.val := by
  fin_cases s <;> decide

/-- Pure-`Nat` radial upper bound (no `Matrix.vecCons`, `match`, or `List.finRange`). -/
def radUbNat (s um : ℕ) : ℕ :=
  ([0, 1, 2, 3, 4, 5, 6].map (fun d => trialCoeffAbs s d * um ^ d * 1000 ^ (6 - d))).sum

def radUbInt (s : Fin 11) (um : ℕ) : ℕ := radUbNat s.val um

/-- Factored per-piece aliasing total (pure `Nat`, 22x fewer `radUbNat` calls). -/
def aliasPieceTot (pc : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  let um := pc.2.2.1
  let ed := pc.2.2.2
  let sAll := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (fun s => radUbNat s um * 40 ^ angLen s)).sum
  let r0 := radUbNat 0 um
  4001 * ed * (191 * sAll * sAll + 136 * r0 * r0)

def aliasTotInt : ℕ :=
  (aliasAllPieces.map aliasPieceTot).sum

lemma aliasPieceTot_0_eq :
    aliasPieceTot (0, 8000, 900, 7) = 114338966717114189242568169992518465310800355717201146872078864996000000000000000000000000 := by
  decide +kernel

lemma aliasPieceTot_1_eq :
    aliasPieceTot (8000, 16000, 815, 48) = 246110649903762142221258156407970375714339747924055813342223337747403539869197828125000000 := by
  decide +kernel

lemma aliasPieceTot_2_eq :
    aliasPieceTot (16000, 24000, 730, 349) = 497103303938118608230424039696638504967534373427081445541923956621462338741132000000000000 := by
  decide +kernel

lemma aliasPieceTot_3_eq :
    aliasPieceTot (24000, 32000, 645, 2578) = 877833160483070007055110407416834572313725666556607903190663517746375573585182466796875000 := by
  decide +kernel

lemma aliasPieceTot_4_eq :
    aliasPieceTot (32000, 40000, 560, 19046) = 1284105960492310432715761456357036071029408430582221830420744298161210285621248000000000000 := by
  decide +kernel

lemma aliasPieceTot_5_eq :
    aliasPieceTot (40000, 48000, 475, 140729) = 1475030521619259454797478086548295977666782181198911146878907166605301280736923217773437500 := by
  decide +kernel

lemma aliasPieceTot_6_eq :
    aliasPieceTot (48000, 56000, 390, 1039850) = 1233722003175508805642229423032464302511350062374703401069986329677242415939800000000000000 := by
  decide +kernel

lemma aliasPieceTot_7_eq :
    aliasPieceTot (56000, 64000, 305, 7683507) = 678606137822360921877167842699478970500960808739759755118664618269650394857157098632812500 := by
  decide +kernel

lemma aliasPieceTot_8_eq :
    aliasPieceTot (64000, 72000, 220, 56773859) = 222281976742482629786605386920679551213454599553670417366657273074088366129152000000000000 := by
  decide +kernel

lemma aliasPieceTot_9_eq :
    aliasPieceTot (72000, 80000, 135, 419505227) = 48154612363530482556225880289604922419909092517379961790075471109897378705177450195312500 := by
  decide +kernel

lemma aliasPieceTot_10_eq :
    aliasPieceTot (80000, 89197, 50, 4350344504) = 18172757416404675416965272558577990958265704744500559805716693564695312500000000000000000 := by
  decide +kernel

lemma aliasPieceTot_11_eq :
    aliasPieceTot (89197, 95599, 117, 19126903941) = 1040932612465059130681618590190905972659528799990599875514526589411448108232472916530749708 := by
  decide +kernel

lemma aliasPieceTot_12_eq :
    aliasPieceTot (95599, 98264, 145, 22690585669) = 3963865292664798647593688092592825730876247972495119213786963679437536208772519221679687500 := by
  decide +kernel

lemma aliasTotInt_ok : aliasTotInt * 122 ≤ 15 * 10 ^ 92 := by
  unfold aliasTotInt aliasAllPieces aliasPieces0 aliasPieces1 aliasPieces2
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rw [aliasPieceTot_0_eq, aliasPieceTot_1_eq, aliasPieceTot_2_eq, aliasPieceTot_3_eq,
    aliasPieceTot_4_eq, aliasPieceTot_5_eq, aliasPieceTot_6_eq, aliasPieceTot_7_eq,
    aliasPieceTot_8_eq, aliasPieceTot_9_eq, aliasPieceTot_10_eq, aliasPieceTot_11_eq,
    aliasPieceTot_12_eq]
  decide +kernel


end TrialIHCertAliasData

end PrimeGap186
