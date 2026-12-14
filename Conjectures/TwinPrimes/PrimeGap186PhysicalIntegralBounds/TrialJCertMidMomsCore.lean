import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertMidMomsTail
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertMidMomsData

open scoped BigOperators
open Real Complex

namespace PrimeGap186

section TrialJCertMidMomsCore

private lemma commonBlockMomsCompute_getElem (idx Nt n : ℕ) (hn : n < Nt) :
    (commonBlockMomsCompute idx Nt)[n]'(by simp [commonBlockMomsCompute, hn]) =
      let blk := commonJBlocks.getD idx (0, 0, 0, 1)
      polyMomentBox blk.1 blk.2.1 blk.2.2.1 blk.2.2.2 n
        (normWeightLtCPolyBox blk.2.2.1 blk.2.2.2 10)
        (shiftedPowSums blk.1 blk.2.1 blk.2.2.1 (10 + Nt))
        (commonJBlockErrs.getD idx 0) := by
  unfold commonBlockMomsCompute
  dsimp only
  rw [List.getElem_map, List.getElem_range]

private lemma bool_and10_true {b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool}
    (h : (((((((((b1 && b2) && b3) && b4) && b5) && b6) && b7) && b8) && b9) && b10) = true) :
    b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧
    b6 = true ∧ b7 = true ∧ b8 = true ∧ b9 = true ∧ b10 = true := by
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private lemma mem_polyMomentBox_of_checkCommonJBlock
    (blk : ℕ × ℕ × ℕ × ℕ) (errInt : ℤ) (Nt n : ℕ) (hn : n < Nt)
    (hbd : blk.1 ≤ blk.2.1 ∧ blk.2.1 ≤ 35265 ∧ 0 < blk.2.2.2 ∧
      blk.2.2.1 - blk.1 ≤ blk.2.2.2 ∧ blk.2.1 - 1 - blk.2.2.1 ≤ blk.2.2.2)
    (hchk : checkCommonJBlock blk errInt = true)
    {f : ℕ → ℝ} (hf : ∀ j < 35265, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2) :
    (polyMomentBox blk.1 blk.2.1 blk.2.2.1 blk.2.2.2 n
      (normWeightLtCPolyBox blk.2.2.1 blk.2.2.2 10)
      (shiftedPowSums blk.1 blk.2.1 blk.2.2.1 (10 + Nt))
      errInt).mem
      (∑ j ∈ Finset.Ico blk.1 blk.2.1, f j * (((j : ℝ) - (blk.2.2.1 : ℝ)) / (blk.2.2.2 : ℝ)) ^ n) := by
  let jc := blk.2.2.1
  let W := blk.2.2.2
  let tc := IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)
  let wh := IBox.ofRat ((W : ℤ) * 2742997) 258046918656
  let A1 := (IBox.ofInt 1).add (tc.mulFast (IBox.ofRat 1 100))
  let B1 := wh.mulFast (IBox.ofRat 1 100)
  let A2 := (IBox.ofInt 1).add (tc.mulFast (IBox.ofRat 907 5))
  let B2 := wh.mulFast (IBox.ofRat 907 5)
  let omr1 := (IBox.ofInt 1).sub (B1.mulFast A1.invPos)
  let omr2 := (IBox.ofInt 1).sub (B2.mulFast A2.invPos)
  have h10 := bool_and10_true
    (b1 := decide (0 < A1.lo))
    (b2 := decide (0 < A2.lo))
    (b3 := decide (0 < omr1.lo))
    (b4 := decide (0 < omr2.lo))
    (b5 := decide (0 < ((A1.mulFast A1).mulFast (omr1.mulFast omr1)).lo))
    (b6 := decide (0 < ((A2.mulFast A2).mulFast (omr2.mulFast omr2)).lo))
    (b7 := decide (0 < (A1.mulFast omr1).lo))
    (b8 := decide (0 < (A2.mulFast omr2).lo))
    (b9 := decide (0 ≤ errInt))
    (b10 := decide ((normWeightLtCErrBox jc W 10).hi ≤ errInt))
    hchk
  have hA1 : 0 < A1.lo := of_decide_eq_true h10.1
  have hA2 : 0 < A2.lo := of_decide_eq_true h10.2.1
  have homr2 : 0 < omr2.lo := of_decide_eq_true h10.2.2.2.1
  have hD1 : 0 < ((A1.mulFast A1).mulFast (omr1.mulFast omr1)).lo := of_decide_eq_true h10.2.2.2.2.1
  have hD2 : 0 < ((A2.mulFast A2).mulFast (omr2.mulFast omr2)).lo := of_decide_eq_true h10.2.2.2.2.2.1
  have hD3 : 0 < (A1.mulFast omr1).lo := of_decide_eq_true h10.2.2.2.2.2.2.1
  have hD4 : 0 < (A2.mulFast omr2).lo := of_decide_eq_true h10.2.2.2.2.2.2.2.1
  have herr_nn : 0 ≤ errInt := of_decide_eq_true h10.2.2.2.2.2.2.2.2.1
  have herr_le : (normWeightLtCErrBox jc W 10).hi ≤ errInt := of_decide_eq_true h10.2.2.2.2.2.2.2.2.2
  have hpoly_mem := mem_normWeightLtCPolyBox jc W 10 hA1 hA2
  have herr_mem := mem_normWeightLtCErrBox jc W 10 hA1 hA2 hD1 hD2 hD3 hD4
  have hdist : ∀ j ∈ Finset.Ico blk.1 blk.2.1, |(j : ℝ) - (jc : ℝ)| ≤ (W : ℝ) := by
    intro j hj; rw [Finset.mem_Ico] at hj
    rw [abs_le]; constructor
    · have : jc ≤ j + W := by omega
      have hr : (jc : ℝ) ≤ (j : ℝ) + (W : ℝ) := by exact_mod_cast this
      linarith only [hr]
    · have : j ≤ jc + W := by omega
      have hr : (j : ℝ) ≤ (jc : ℝ) + (W : ℝ) := by exact_mod_cast this
      linarith only [hr]
  have hB2_lt : ((907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ))) <
      1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ) := by
    have hA2_r : (0 : ℝ) < (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ)) := by
      unfold trialCellMidpoint; have := trialMesh_pos; push_cast; positivity
    have homr2_pos : (0 : ℝ) < 1 - ((907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ))) /
        (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ)) := by
      have htc : tc.mem (trialCellMidpoint jc : ℝ) := by
        have h1 := IBox.mem_ofRat ((2 * (jc : ℤ) + 1) * 2742997) (by omega : (0 : ℤ) < 2 * 258046918656)
        have heq : (((2 * (jc : ℤ) + 1) * 2742997 : ℤ) : ℝ) / ((2 * 258046918656 : ℤ) : ℝ) = (trialCellMidpoint jc : ℝ) := by
          unfold trialCellMidpoint trialMesh; push_cast; ring
        rwa [heq] at h1
      have hwh : wh.mem ((W : ℝ) * (trialMesh : ℝ)) := by
        have h1 := IBox.mem_ofRat ((W : ℤ) * 2742997) (by omega : (0 : ℤ) < 258046918656)
        have heq : (((W : ℤ) * 2742997 : ℤ) : ℝ) / ((258046918656 : ℤ) : ℝ) = (W : ℝ) * (trialMesh : ℝ) := by
          unfold trialMesh; push_cast; ring
        rwa [heq] at h1
      have h907 : (IBox.ofRat 907 5).mem (907 / 5 : ℝ) := by simpa using IBox.mem_ofRat 907 (by decide : (0 : ℤ) < 5)
      have hA2m : A2.mem (1 + (trialCellMidpoint jc : ℝ) * (907 / 5)) :=
        IBox.mem_add (by simpa using IBox.mem_ofInt 1) (IBox.mem_mulFast htc h907)
      have hB2m : B2.mem ((W : ℝ) * (trialMesh : ℝ) * (907 / 5)) := IBox.mem_mulFast hwh h907
      have hr2 := IBox.mem_mulFast hB2m (IBox.mem_invPos hA2m hA2)
      have hom : omr2.mem (1 - (W : ℝ) * (trialMesh : ℝ) * (907 / 5) * (1 + (trialCellMidpoint jc : ℝ) * (907 / 5))⁻¹) :=
        IBox.mem_sub (by simpa using IBox.mem_ofInt 1) hr2
      have hpos : (0 : ℝ) < (omr2.lo : ℝ) / (iScale : ℝ) := div_pos (Int.cast_pos.mpr homr2) iScale_pos
      have hlt := lt_of_lt_of_le hpos hom.1
      convert hlt using 1; ring
    have := (sub_pos.mp homr2_pos)
    exact (div_lt_one hA2_r).mp this
  have happrox : ∀ j ∈ Finset.Ico blk.1 blk.2.1,
      |f j - evalPoly (polyScale ((trialMesh : ℝ) / (cNorm : ℝ)) (profSqPoly jc W 10))
        (((j : ℝ) - (jc : ℝ)) / (W : ℝ))| ≤ (errInt : ℝ) / (iScale : ℝ) := by
    intro j hj
    have hj_lt : j < 35265 := by rw [Finset.mem_Ico] at hj; omega
    rw [hf j hj_lt, evalPoly_polyScale]
    have hsc_nn : 0 ≤ (trialMesh : ℝ) / (cNorm : ℝ) := div_nonneg trialMesh_pos.le cNorm_pos.le
    have hfac : ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2 -
        ((trialMesh : ℝ) / (cNorm : ℝ)) * evalPoly (profSqPoly jc W 10) (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) =
        ((trialMesh : ℝ) / (cNorm : ℝ)) * ((trialProfileValue j : ℝ) ^ 2 -
          evalPoly (profSqPoly jc W 10) (((j : ℝ) - (jc : ℝ)) / (W : ℝ))) := by ring
    rw [hfac, abs_mul, abs_of_nonneg hsc_nn]
    have hsq := trialProfileValue_sq_poly_approx (D := 10) hbd.2.2.1 hB2_lt (hdist j hj)
    have h1 := mul_le_mul_of_nonneg_left hsq hsc_nn
    exact h1.trans (herr_mem.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr herr_le) iScale_pos.le))
  have hlen_cs : (normWeightLtCPolyBox jc W 10).length =
      (polyScale ((trialMesh : ℝ) / (cNorm : ℝ)) (profSqPoly jc W 10)).length :=
    PolyMem.length_eq hpoly_mem
  have hcs_mem : ∀ k (hk : k < (normWeightLtCPolyBox jc W 10).length),
      ((normWeightLtCPolyBox jc W 10)[k]'hk).mem
        ((polyScale ((trialMesh : ℝ) / (cNorm : ℝ)) (profSqPoly jc W 10))[k]'(by omega)) :=
    fun k hk => PolyMem.getElem hpoly_mem k hk
  have hP : (polyScale ((trialMesh : ℝ) / (cNorm : ℝ)) (profSqPoly jc W 10)).length + n ≤ (10 + Nt) + 1 := by
    have hlen_add : ∀ p q : List ℝ, (polyAdd p q).length = max p.length q.length := by
      intro p
      induction p with
      | nil => intro q; simp [polyAdd]
      | cons a ps ih =>
          intro q
          cases q with
          | nil => simp [polyAdd]
          | cons b qs => simp [polyAdd, ih qs]
    have hlen10 : (profSqPoly jc W 10).length = 10 := by
      simp only [profSqPoly, hlen_add, polyScale, List.length_map, invLinCoeffs, invLinSqCoeffs,
        List.length_range, max_self]
    have : (polyScale ((trialMesh : ℝ) / (cNorm : ℝ)) (profSqPoly jc W 10)).length = 10 := by
      simp only [polyScale, List.length_map, hlen10]
    omega
  exact mem_polyMomentBox hbd.1 hbd.2.2.1 hdist f
    (polyScale ((trialMesh : ℝ) / (cNorm : ℝ)) (profSqPoly jc W 10))
    (normWeightLtCPolyBox jc W 10) hlen_cs hP hcs_mem herr_nn happrox

theorem mem_commonBlockMoms {idx Nt : ℕ} (hidx : idx < 57)
    {f : ℕ → ℝ} (hf : ∀ j < 35265, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2) :
    let blk := commonJBlocks.getD idx (0, 0, 0, 1)
    (commonBlockMomsCompute idx Nt).length = Nt ∧
    ∀ n (hn : n < Nt),
      ((commonBlockMomsCompute idx Nt)[n]'(by simp [commonBlockMomsCompute, hn])).mem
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
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx1]
  have hget_err : commonJBlockErrs.getD idx 0 = commonJBlockErrs[idx]'hidx2 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx2]
  dsimp only
  refine ⟨by simp [commonBlockMomsCompute], fun n hn => ?_⟩
  rw [commonBlockMomsCompute_getElem idx Nt n hn]
  dsimp only
  rw [hget_blk, hget_err]
  exact mem_polyMomentBox_of_checkCommonJBlock (commonJBlocks[idx]'hidx1) (commonJBlockErrs[idx]'hidx2)
    Nt n hn hbd hchk hf

end TrialJCertMidMomsCore

end PrimeGap186
