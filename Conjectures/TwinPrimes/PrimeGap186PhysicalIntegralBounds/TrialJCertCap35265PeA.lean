import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap35265Tail

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186 Complex

private lemma diag_1_jExpShift : decide (jExpNegShift35265Box.lo ≤ jExpNegShift35265Box.hi) = true := by decide +kernel
private lemma diag_2_allCommon :
    let r := (evalPBlocksFoldTight10_2 0 24 0 pCommonBlocks15 (List.replicate 13 (CBox.ofIBox (IBox.ofInt 0)))).getD 0 (CBox.ofIBox (IBox.ofInt 0))
    decide (r.re.lo ≤ r.re.hi) = true := by decide +kernel
private lemma diag_3_allTail :
    let r := (evalPBlocksFoldTight10_2 0 24 35265 cap35265TailBlocks (List.replicate 13 (CBox.ofIBox (IBox.ofInt 0)))).getD 0 (CBox.ofIBox (IBox.ofInt 0))
    decide (r.re.lo ≤ r.re.hi) = true := by decide +kernel
private lemma diag_4_fullLe :
    let r := (evalCapPeMain10Tight 0 cap35265TailBlocks).getD 0 (CBox.ofIBox (IBox.ofInt 0))
    decide (r.re.lo ≤ r.re.hi) = true := by decide +kernel
private lemma diag_5_fullEq0 :
    let r := (evalCapPeMain10Tight 0 cap35265TailBlocks).getD 0 (CBox.ofIBox (IBox.ofInt 0))
    decide (r.re.lo = 1929503038121440409) = true := by decide +kernel
private lemma diag_6_fullEqAll :
    decide (evalCapPeMain10Tight 0 cap35265TailBlocks = [⟨⟨1929503038121440409, 1929503038121524072⟩, ⟨-37, 37⟩⟩, ⟨⟨200918498499517007, 200918498499549806⟩, ⟨-31, 31⟩⟩, ⟨⟨70278628420797030, 70278628420815946⟩, ⟨-41, 41⟩⟩, ⟨⟨47813128640744609, 47813128640761197⟩, ⟨-75, 75⟩⟩, ⟨⟨48876423681287876, 48876423681309527⟩, ⟨-183, 183⟩⟩, ⟨⟨66267069861602009, 66267069861643244⟩, ⟨-525, 525⟩⟩, ⟨⟨111327444584483671, 111327444584592349⟩, ⟨-1625, 1625⟩⟩, ⟨⟨222154669385279791, 222154669385639031⟩, ⟨-5246, 5246⟩⟩, ⟨⟨511472932093995515, 511472932095352745⟩, ⟨-17351, 17351⟩⟩, ⟨⟨1329781632257346167, 1329781632262878123⟩, ⟨-58408, 58408⟩⟩, ⟨⟨3840272553342682719, 3840272553366302682⟩, ⟨-199993, 199993⟩⟩, ⟨⟨12160712265857109733, 12160712265961330536⟩, ⟨-700653, 700653⟩⟩, ⟨⟨41799020197082931591, 41799020197555532850⟩, ⟨-2553710, 2553710⟩⟩]) = true := by decide +kernel

end PrimeGap186PhysicalIntegralBounds
