import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCapCommonPe0
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCapCommonPe1
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCapCommonPe2
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCapCommonPe3

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186 Complex

def pCommonPeTable : List (List CBox) :=
  pCommonPePart0 ++ (pCommonPePart1 ++ (pCommonPePart2 ++ pCommonPePart3))

private lemma getD_append_left {α : Type} {l1 l2 : List α} {i : ℕ} {d : α} (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi, List.getElem_append_left hi]

private lemma getD_append_right {α : Type} {l1 l2 : List α} {i : ℕ} {d : α}
    (hi : l1.length ≤ i) (hi2 : i < l1.length + l2.length) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega), List.getElem_append_right hi]

theorem pCommonPeTable_eq {m : ℕ} (hm : m < 112) :
    evalPBlocksFoldTight10_2 m 24 0 pCommonBlocks15 (List.replicate 13 (CBox.ofIBox (IBox.ofInt 0))) =
      pCommonPeTable.getD m [] := by
  unfold pCommonPeTable
  have h0 : pCommonPePart0.length = 28 := pCommonPePart0_len
  have h1 : pCommonPePart1.length = 28 := pCommonPePart1_len
  have h2 : pCommonPePart2.length = 28 := pCommonPePart2_len
  have h3 : pCommonPePart3.length = 28 := pCommonPePart3_len
  by_cases hm28 : m < 28
  · rw [getD_append_left (by omega)]
    simpa using pCommonPePart0_eq m hm28
  · rw [getD_append_right (by omega) (by simp [h0, h1, h2, h3]; omega), h0]
    by_cases hm56 : m < 56
    · rw [getD_append_left (by omega)]
      have h := pCommonPePart1_eq (m - 28) (by omega)
      rwa [show 28 + (m - 28) = m by omega] at h
    · rw [getD_append_right (by omega) (by simp [h1, h2, h3]; omega), h1]
      by_cases hm84 : m < 84
      · rw [getD_append_left (by omega)]
        have h := pCommonPePart2_eq (m - 28 - 28) (by omega)
        rwa [show 56 + (m - 28 - 28) = m by omega] at h
      · rw [getD_append_right (by omega) (by omega), h2]
        have h := pCommonPePart3_eq (m - 28 - 28 - 28) (by omega)
        rwa [show 84 + (m - 28 - 28 - 28) = m by omega] at h

def evalCapPeMain10Cached (m : ℕ) (tailBlocks : List (ℕ × ℕ × ℕ × List IBox)) : List CBox :=
  let z13 := List.replicate 13 (CBox.ofIBox (IBox.ofInt 0))
  let cRes := pCommonPeTable.getD m []
  let tSh := evalPBlocksFoldTight10_2 m 24 35265 tailBlocks z13
  let tRes := tSh.map (fun z => ⟨z.re.mulFast jExpNegShift35265Box, z.im.mulFast jExpNegShift35265Box⟩)
  List.zipWith CBox.add cRes tRes

theorem evalCapPeMain10Cached_eq {m : ℕ} (hm : m < 112) (tailBlocks : List (ℕ × ℕ × ℕ × List IBox)) :
    evalCapPeMain10Cached m tailBlocks = evalCapPeMain10Tight m tailBlocks := by
  unfold evalCapPeMain10Cached evalCapPeMain10Tight evalCapPeMain10TightCore
  dsimp only
  rw [← pCommonPeTable_eq hm]

end PrimeGap186PhysicalIntegralBounds
