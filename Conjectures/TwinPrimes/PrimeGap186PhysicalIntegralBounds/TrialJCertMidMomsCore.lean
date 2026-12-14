import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertMidMomsHelper

open scoped BigOperators
open Real Complex

namespace PrimeGap186

section TrialJCertMidMomsCore

set_option maxHeartbeats 15000 in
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
  have hbd_all := List.all_eq_true.mp commonJBlocks_bounds
  have hbd := of_decide_eq_true (hbd_all (commonJBlocks[idx]'hidx1) (List.getElem_mem hidx1))
  have herr_all := List.all_eq_true.mp commonJBlocks_err_ok
  have hmem_zip : checkCommonJBlock (commonJBlocks[idx]'hidx1) (commonJBlockErrs[idx]'hidx2) ∈
      List.zipWith checkCommonJBlock commonJBlocks commonJBlockErrs := by
    have hlt : idx < (List.zipWith checkCommonJBlock commonJBlocks commonJBlockErrs).length := by
      rw [List.length_zipWith]; omega
    have hget := List.getElem_zipWith (f := checkCommonJBlock) (i := idx) (h := hlt)
    rw [← hget]
    exact List.getElem_mem hlt
  have hchk : checkCommonJBlock (commonJBlocks[idx]'hidx1) (commonJBlockErrs[idx]'hidx2) = true :=
    herr_all _ hmem_zip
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
