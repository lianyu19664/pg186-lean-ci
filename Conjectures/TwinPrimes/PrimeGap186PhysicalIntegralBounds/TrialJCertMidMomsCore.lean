import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertMidMomsHelper

open scoped BigOperators
open Real Complex

namespace PrimeGap186

section TrialJCertMidMomsCore

private lemma list_all_getElem {α : Type*} (p : α → Bool) (L : List α)
    (hall : L.all p = true) (i : ℕ) (hi : i < L.length) : p (L[i]'hi) = true :=
  List.all_eq_true.mp hall _ (List.getElem_mem hi)

private lemma zipWith_all_getElem {α β : Type*} (p : α → β → Bool)
    (L1 : List α) (L2 : List β)
    (hall : (List.zipWith p L1 L2).all id = true)
    (i : ℕ) (h1 : i < L1.length) (h2 : i < L2.length) :
    p (L1[i]'h1) (L2[i]'h2) = true := by
  have hlt : i < (List.zipWith p L1 L2).length := by rw [List.length_zipWith]; omega
  have h := List.all_eq_true.mp hall _ (List.getElem_mem hlt)
  rwa [List.getElem_zipWith, id_eq] at h

theorem mem_commonBlockMoms {idx Nt : ℕ} (hidx : idx < 57)
    {f : ℕ → ℝ} (hf : ∀ j < 35265, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2) :
    let blk := commonJBlocks.getD idx (0, 0, 0, 1)
    (commonBlockMomsCompute idx Nt).length = Nt ∧
    ∀ n (hn : n < Nt),
      ((commonBlockMomsCompute idx Nt)[n]'(by unfold commonBlockMomsCompute; dsimp only; rw [List.length_map, List.length_range]; exact hn)).mem
        (∑ j ∈ Finset.Ico blk.1 blk.2.1, f j * (((j : ℝ) - (blk.2.2.1 : ℝ)) / (blk.2.2.2 : ℝ)) ^ n) := by
  have hlen := commonJBlocks_len_eq
  have hidx1 : idx < commonJBlocks.length := by omega
  have hidx2 : idx < commonJBlockErrs.length := by omega
  have hbd := of_decide_eq_true (list_all_getElem _ commonJBlocks commonJBlocks_bounds idx hidx1)
  have hchk := zipWith_all_getElem checkCommonJBlock commonJBlocks commonJBlockErrs
    commonJBlocks_err_ok idx hidx1 hidx2
  have hget_blk : commonJBlocks.getD idx (0, 0, 0, 1) = commonJBlocks[idx]'hidx1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx1, Option.getD_some]
  have hget_err : commonJBlockErrs.getD idx 0 = commonJBlockErrs[idx]'hidx2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx2, Option.getD_some]
  dsimp only
  refine ⟨by unfold commonBlockMomsCompute; dsimp only; rw [List.length_map, List.length_range], fun n hn => ?_⟩
  rw [commonBlockMomsCompute_getElem idx Nt n hn]
  dsimp only
  rw [hget_blk, hget_err]
  exact mem_polyMomentBox_of_checkCommonJBlock (commonJBlocks[idx]'hidx1) (commonJBlockErrs[idx]'hidx2)
    Nt n hn hbd hchk hf

end TrialJCertMidMomsCore

end PrimeGap186
