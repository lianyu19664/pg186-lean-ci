import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertMidChecksA

open scoped BigOperators
open Real Complex

namespace PrimeGap186

section TrialJCertMidChecksB

private lemma p0Mid_chunk_41 : checkP0MidRange 276 4 = true := by decide +kernel
private lemma p0Mid_chunk_42 : checkP0MidRange 280 4 = true := by decide +kernel
private lemma p0Mid_chunk_43 : checkP0MidRange 284 4 = true := by decide +kernel
private lemma p0Mid_chunk_44 : checkP0MidRange 288 4 = true := by decide +kernel
private lemma p0Mid_chunk_45 : checkP0MidRange 292 4 = true := by decide +kernel
private lemma p0Mid_chunk_46 : checkP0MidRange 296 4 = true := by decide +kernel
private lemma p0Mid_chunk_47 : checkP0MidRange 300 4 = true := by decide +kernel
private lemma p0Mid_chunk_48 : checkP0MidRange 304 4 = true := by decide +kernel
private lemma p0Mid_chunk_49 : checkP0MidRange 308 4 = true := by decide +kernel
private lemma p0Mid_chunk_50 : checkP0MidRange 312 4 = true := by decide +kernel
private lemma p0Mid_chunk_51 : checkP0MidRange 316 4 = true := by decide +kernel
private lemma p0Mid_chunk_52 : checkP0MidRange 320 4 = true := by decide +kernel
private lemma p0Mid_chunk_53 : checkP0MidRange 324 4 = true := by decide +kernel
private lemma p0Mid_chunk_54 : checkP0MidRange 328 4 = true := by decide +kernel
private lemma p0Mid_chunk_55 : checkP0MidRange 332 4 = true := by decide +kernel
private lemma p0Mid_chunk_56 : checkP0MidRange 336 4 = true := by decide +kernel
private lemma p0Mid_chunk_57 : checkP0MidRange 340 4 = true := by decide +kernel
private lemma p0Mid_chunk_58 : checkP0MidRange 344 4 = true := by decide +kernel
private lemma p0Mid_chunk_59 : checkP0MidRange 348 4 = true := by decide +kernel
private lemma p0Mid_chunk_60 : checkP0MidRange 352 4 = true := by decide +kernel
private lemma p0Mid_chunk_61 : checkP0MidRange 356 4 = true := by decide +kernel
private lemma p0Mid_chunk_62 : checkP0MidRange 360 4 = true := by decide +kernel
private lemma p0Mid_chunk_63 : checkP0MidRange 364 4 = true := by decide +kernel
private lemma p0Mid_chunk_64 : checkP0MidRange 368 4 = true := by decide +kernel
private lemma p0Mid_chunk_65 : checkP0MidRange 372 4 = true := by decide +kernel
private lemma p0Mid_chunk_66 : checkP0MidRange 376 4 = true := by decide +kernel
private lemma p0Mid_chunk_67 : checkP0MidRange 380 4 = true := by decide +kernel
private lemma p0Mid_chunk_68 : checkP0MidRange 384 4 = true := by decide +kernel
private lemma p0Mid_chunk_69 : checkP0MidRange 388 4 = true := by decide +kernel
private lemma p0Mid_chunk_70 : checkP0MidRange 392 4 = true := by decide +kernel
private lemma p0Mid_chunk_71 : checkP0MidRange 396 4 = true := by decide +kernel
private lemma p0Mid_chunk_72 : checkP0MidRange 400 4 = true := by decide +kernel
private lemma p0Mid_chunk_73 : checkP0MidRange 404 4 = true := by decide +kernel
private lemma p0Mid_chunk_74 : checkP0MidRange 408 4 = true := by decide +kernel
private lemma p0Mid_chunk_75 : checkP0MidRange 412 4 = true := by decide +kernel
private lemma p0Mid_chunk_76 : checkP0MidRange 416 4 = true := by decide +kernel
private lemma p0Mid_chunk_77 : checkP0MidRange 420 4 = true := by decide +kernel
private lemma p0Mid_chunk_78 : checkP0MidRange 424 4 = true := by decide +kernel
private lemma p0Mid_chunk_79 : checkP0MidRange 428 4 = true := by decide +kernel
private lemma p0Mid_chunk_80 : checkP0MidRange 432 4 = true := by decide +kernel
private lemma p0Mid_chunk_81 : checkP0MidRange 436 4 = true := by decide +kernel

lemma checkP0MidAt_all {m : ℕ} (hm1 : 112 ≤ m) (hm2 : m < 440) : checkP0MidAt m = true := by
  have h : ∀ c < 82, ∀ k < 4, checkP0MidAt (112 + 4 * c + k) = true := by
    intro c hc k hk
    have hchk : checkP0MidRange (112 + 4 * c) 4 = true := by
      match c with
      | 0 => exact p0Mid_chunk_0
      | 1 => exact p0Mid_chunk_1
      | 2 => exact p0Mid_chunk_2
      | 3 => exact p0Mid_chunk_3
      | 4 => exact p0Mid_chunk_4
      | 5 => exact p0Mid_chunk_5
      | 6 => exact p0Mid_chunk_6
      | 7 => exact p0Mid_chunk_7
      | 8 => exact p0Mid_chunk_8
      | 9 => exact p0Mid_chunk_9
      | 10 => exact p0Mid_chunk_10
      | 11 => exact p0Mid_chunk_11
      | 12 => exact p0Mid_chunk_12
      | 13 => exact p0Mid_chunk_13
      | 14 => exact p0Mid_chunk_14
      | 15 => exact p0Mid_chunk_15
      | 16 => exact p0Mid_chunk_16
      | 17 => exact p0Mid_chunk_17
      | 18 => exact p0Mid_chunk_18
      | 19 => exact p0Mid_chunk_19
      | 20 => exact p0Mid_chunk_20
      | 21 => exact p0Mid_chunk_21
      | 22 => exact p0Mid_chunk_22
      | 23 => exact p0Mid_chunk_23
      | 24 => exact p0Mid_chunk_24
      | 25 => exact p0Mid_chunk_25
      | 26 => exact p0Mid_chunk_26
      | 27 => exact p0Mid_chunk_27
      | 28 => exact p0Mid_chunk_28
      | 29 => exact p0Mid_chunk_29
      | 30 => exact p0Mid_chunk_30
      | 31 => exact p0Mid_chunk_31
      | 32 => exact p0Mid_chunk_32
      | 33 => exact p0Mid_chunk_33
      | 34 => exact p0Mid_chunk_34
      | 35 => exact p0Mid_chunk_35
      | 36 => exact p0Mid_chunk_36
      | 37 => exact p0Mid_chunk_37
      | 38 => exact p0Mid_chunk_38
      | 39 => exact p0Mid_chunk_39
      | 40 => exact p0Mid_chunk_40
      | 41 => exact p0Mid_chunk_41
      | 42 => exact p0Mid_chunk_42
      | 43 => exact p0Mid_chunk_43
      | 44 => exact p0Mid_chunk_44
      | 45 => exact p0Mid_chunk_45
      | 46 => exact p0Mid_chunk_46
      | 47 => exact p0Mid_chunk_47
      | 48 => exact p0Mid_chunk_48
      | 49 => exact p0Mid_chunk_49
      | 50 => exact p0Mid_chunk_50
      | 51 => exact p0Mid_chunk_51
      | 52 => exact p0Mid_chunk_52
      | 53 => exact p0Mid_chunk_53
      | 54 => exact p0Mid_chunk_54
      | 55 => exact p0Mid_chunk_55
      | 56 => exact p0Mid_chunk_56
      | 57 => exact p0Mid_chunk_57
      | 58 => exact p0Mid_chunk_58
      | 59 => exact p0Mid_chunk_59
      | 60 => exact p0Mid_chunk_60
      | 61 => exact p0Mid_chunk_61
      | 62 => exact p0Mid_chunk_62
      | 63 => exact p0Mid_chunk_63
      | 64 => exact p0Mid_chunk_64
      | 65 => exact p0Mid_chunk_65
      | 66 => exact p0Mid_chunk_66
      | 67 => exact p0Mid_chunk_67
      | 68 => exact p0Mid_chunk_68
      | 69 => exact p0Mid_chunk_69
      | 70 => exact p0Mid_chunk_70
      | 71 => exact p0Mid_chunk_71
      | 72 => exact p0Mid_chunk_72
      | 73 => exact p0Mid_chunk_73
      | 74 => exact p0Mid_chunk_74
      | 75 => exact p0Mid_chunk_75
      | 76 => exact p0Mid_chunk_76
      | 77 => exact p0Mid_chunk_77
      | 78 => exact p0Mid_chunk_78
      | 79 => exact p0Mid_chunk_79
      | 80 => exact p0Mid_chunk_80
      | 81 => exact p0Mid_chunk_81
      | _ + 82 => omega
    exact List.all_eq_true.mp hchk k (List.mem_range.mpr hk)
  have hdiv : (m - 112) / 4 < 82 := by omega
  have hmod : (m - 112) % 4 < 4 := Nat.mod_lt _ (by decide)
  have heq : 112 + 4 * ((m - 112) / 4) + (m - 112) % 4 = m := by omega
  simpa only [heq] using h ((m - 112) / 4) hdiv ((m - 112) % 4) hmod

/-- Certified upper bounds on `∑_{m=112}^{439} (16 * P0_mid_hi(m))^d` for `d = 33..39` (at scale `iScale`). -/

end TrialJCertMidChecksB

end PrimeGap186
