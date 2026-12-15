import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsDFTBridges

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set

namespace PrimeGap186

section InnerBase2Parameters

lemma inner2_cap_bounds {r : ℕ} (hr : r ∈ Finset.Icc 84931 87233) :
    35265 ≤ physicalSourceAlignedCapIndex 2 r ∧ physicalSourceAlignedCapIndex 2 r ≤ 44781 := by
  rw [Finset.mem_Icc] at hr
  unfold physicalSourceAlignedCapIndex
  split_ifs <;> omega

lemma inner2_cap_eq_44781 {r : ℕ} (hr : r ∈ Finset.Icc 84931 87194) :
    physicalSourceAlignedCapIndex 2 r = 44781 := by
  rw [Finset.mem_Icc] at hr
  unfold physicalSourceAlignedCapIndex
  split_ifs <;> omega

lemma inner2_cap_eq_35265 {r : ℕ} (hr : r ∈ Finset.Icc 87195 87233) :
    physicalSourceAlignedCapIndex 2 r = 35265 := by
  rw [Finset.mem_Icc] at hr
  unfold physicalSourceAlignedCapIndex
  split_ifs <;> omega

lemma inner2_mask_eq_zero_outside (j r : ℕ) (hr : r ∉ Finset.Icc 84931 87233) :
    physicalSourceRadialMask 2 j 39 r = 0 := by
  by_contra hne
  exact hr (inner2_radialMask_support j r hne)

end InnerBase2Parameters

section InnerBase2Reductions

/-- Reduction of any `kind = 0` row `j ∈ {0, 1, 2, 3, 4}` of `innerBaseOrderTwoBounds` (`g = 2`)
from the 39D Poisson/Palm `lintegral` to the exact `11 × 11` `trialKernel012` × `oneMarkedBlockConv 39`
radial sum over `r ∈ [84931, 87233]`. -/
theorem inner2_kind0_lintegral_le_blockConv_sum (j : ℕ)
    (hk0 : physicalSourceComponentKind 2 j = 0)
    (ha : 0 < ((physicalSourceComponentEndpoints 2 j).1 : ℝ))
    (hab : ((physicalSourceComponentEndpoints 2 j).1 : ℝ) ≤
      ((physicalSourceComponentEndpoints 2 j).2 : ℝ))
    (hb_cap : ((physicalSourceComponentEndpoints 2 j).2 : ℝ) ≤ (35265 : ℝ) * (trialMesh : ℝ)) :
    ∫⁻ Y : Fin 39 → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover 2 j Y *
        outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2)
      ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure) ≤
    ENNReal.ofReal (
      Real.exp ((physicalSourceTheta 2 j : ℝ) *
        ((((physicalSourceGroup 2).order : ℝ) - 1) * ((physicalSourceComponentEndpoints 2 j).2 : ℝ) -
          ((physicalSourceGroup 2).threshold : ℝ))) *
      ((1 / (10000000000 : ℝ)) ^ 2 *
      ∑ r ∈ Finset.Icc 84931 87233,
        ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          trialKernel012 s₁ r * trialKernel012 s₂ r *
            ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
              p.1 * oneMarkedBlockConv 39
                (fun n => kind0Weight0 ((physicalSourceComponentEndpoints 2 j).1 : ℝ)
                  ((physicalSourceAlignedCapIndex 2 r : ℝ) * (trialMesh : ℝ))
                  (physicalSourceTheta 2 j : ℝ) n * (trialProfileValue n : ℝ) ^ 2)
                (fun n => kind0Weight1 ((physicalSourceComponentEndpoints 2 j).1 : ℝ)
                  ((physicalSourceComponentEndpoints 2 j).2 : ℝ)
                  ((physicalSourceAlignedCapIndex 2 r : ℝ) * (trialMesh : ℝ))
                  (physicalSourceTheta 2 j : ℝ) n * (trialProfileValue n : ℝ) ^ 2)
                p.2 r)).sum)) := by
  have hbc : ∀ r ∈ Finset.Icc 84931 87233,
      ((physicalSourceComponentEndpoints 2 j).2 : ℝ) ≤
        (physicalSourceAlignedCapIndex 2 r : ℝ) * (trialMesh : ℝ) := by
    intro r hr
    have hlo : (35265 : ℝ) ≤ (physicalSourceAlignedCapIndex 2 r : ℝ) := by
      exact_mod_cast (inner2_cap_bounds hr).1
    exact hb_cap.trans (mul_le_mul_of_nonneg_right hlo trialMesh_pos.le)
  have hstep := kind0_lintegral_le_radial_sum (d := 39) 2 j 84931 87233 hk0
    (inner2_mask_eq_zero_outside j)
    (fun idx => outerShellPrefix 2 idx ^ 2)
    (fun idx => sq_nonneg _) ha hab hbc
  refine hstep.trans (le_of_eq (congrArg ENNReal.ofReal (congrArg _ ?_)))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  exact innerMass_oneMarked_eq_sum
    (kind0Weight0 ((physicalSourceComponentEndpoints 2 j).1 : ℝ)
      ((physicalSourceAlignedCapIndex 2 r : ℝ) * (trialMesh : ℝ))
      (physicalSourceTheta 2 j : ℝ))
    (kind0Weight1 ((physicalSourceComponentEndpoints 2 j).1 : ℝ)
      ((physicalSourceComponentEndpoints 2 j).2 : ℝ)
      ((physicalSourceAlignedCapIndex 2 r : ℝ) * (trialMesh : ℝ))
      (physicalSourceTheta 2 j : ℝ)) r

/-- Reduction of row `j = 5` (`kind = 1`) of `innerBaseOrderTwoBounds` (`g = 2`)
via `kind1_lintegral_le_radial_sum`. -/
theorem inner2_kind1_lintegral_le_radial_sum
    (hk1 : physicalSourceComponentKind 2 5 = 1)
    (hq_lo : 0 < ((physicalSourceComponentEndpoints 2 5).1 : ℝ))
    (hq_le : ((physicalSourceComponentEndpoints 2 5).1 : ℝ) ≤
      ((physicalSourceComponentEndpoints 2 5).2 : ℝ))
    (hq_cap : ((physicalSourceComponentEndpoints 2 5).2 : ℝ) ≤ (trialLargestCap : ℝ))
    (hmu_pos : 0 < ((physicalSourceGroup 2).order : ℝ))
    (hr_lo_pos : 0 < (((physicalSourceGroup 2).threshold : ℝ) -
        ((physicalSourceComponentEndpoints 2 5).2 : ℝ)) /
      ((physicalSourceGroup 2).order : ℝ))
    (hr_lt_q : (((physicalSourceGroup 2).threshold : ℝ) -
        ((physicalSourceComponentEndpoints 2 5).1 : ℝ)) /
      ((physicalSourceGroup 2).order : ℝ) <
      ((physicalSourceComponentEndpoints 2 5).1 : ℝ)) :
    ∫⁻ Y : Fin 39 → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover 2 5 Y *
        outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2)
      ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure) ≤
    ENNReal.ofReal (Real.log (((physicalSourceComponentEndpoints 2 5).2 : ℝ) /
        ((physicalSourceComponentEndpoints 2 5).1 : ℝ)) *
      ∑ dq ∈ Finset.Icc ⌊((physicalSourceComponentEndpoints 2 5).1 : ℝ) / (trialMesh : ℝ)⌋₊
          (⌊((physicalSourceComponentEndpoints 2 5).2 : ℝ) / (trialMesh : ℝ)⌋₊ + 1),
        ∑ r ∈ Finset.Icc 84931 87233,
          if dq ≤ r then
            ∑ idx : Fin 39 → Fin (r - dq + 1),
              if (∑ l : Fin 39, (idx l).val) = r - dq then
                ∑ k : Fin 39,
                  outerShellPrefix 2 (fun l => if l = k then (idx l).val + dq else (idx l).val) ^ 2 *
                  ∑ i : Fin 39,
                    ∏ l : Fin 39,
                      if l = i then
                        (trialCellWeight ((physicalSourceComponentEndpoints 2 5).2 : ℝ) (idx l).val -
                          trialCellWeight ((((physicalSourceGroup 2).threshold : ℝ) -
                            ((physicalSourceComponentEndpoints 2 5).2 : ℝ)) /
                            ((physicalSourceGroup 2).order : ℝ)) (idx l).val)
                      else trialCellWeight ((physicalSourceComponentEndpoints 2 5).2 : ℝ) (idx l).val
              else 0
          else 0) :=
  kind1_lintegral_le_radial_sum (d := 38) 2 5 84931 87233 hk1
    (inner2_mask_eq_zero_outside 5)
    (fun idx => outerShellPrefix 2 idx ^ 2)
    (fun idx => sq_nonneg _) hq_lo hq_le hq_cap hmu_pos hr_lo_pos hr_lt_q

/-- Reduction of row `j = 6` (`kind = 2`) of `innerBaseOrderTwoBounds` (`g = 2`)
via `kind2_lintegral_le_radial_sum`. -/
theorem inner2_kind2_lintegral_le_radial_sum
    (hk2 : physicalSourceComponentKind 2 6 = 2)
    (ha : 0 < ((physicalSourceGroup 2).split : ℝ))
    (ha_cap : ((physicalSourceGroup 2).split : ℝ) ≤ (trialLargestCap : ℝ))
    (hac : ((physicalSourceGroup 2).split : ℝ) ≤ (35265 : ℝ) * (trialMesh : ℝ)) :
    ∫⁻ Y : Fin 39 → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover 2 6 Y *
        outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2)
      ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure) ≤
    ENNReal.ofReal (∑ r ∈ Finset.Icc 84931 87233,
      ∑ idx : Fin 39 → Fin (r + 1),
        if (∑ l : Fin 39, (idx l).val) = r then
          outerShellPrefix 2 (fun l => (idx l).val) ^ 2 *
            ∑ v ∈ (Finset.univ : Finset (Fin 39 → Fin 4)).filter (fun v => ∑ l : Fin 39, (v l).val = 3),
              ∏ l : Fin 39,
                kind2Weight (v l).val ((physicalSourceGroup 2).split : ℝ)
                  ((physicalSourceAlignedCapIndex 2 r : ℝ) * (trialMesh : ℝ)) (idx l).val
        else 0) := by
  have hac_all : ∀ r ∈ Finset.Icc 84931 87233,
      ((physicalSourceGroup 2).split : ℝ) ≤
        (physicalSourceAlignedCapIndex 2 r : ℝ) * (trialMesh : ℝ) := by
    intro r hr
    have hlo : (35265 : ℝ) ≤ (physicalSourceAlignedCapIndex 2 r : ℝ) := by
      exact_mod_cast (inner2_cap_bounds hr).1
    exact hac.trans (mul_le_mul_of_nonneg_right hlo trialMesh_pos.le)
  exact kind2_lintegral_le_radial_sum (d := 39) 2 6 84931 87233 hk2
    (inner2_mask_eq_zero_outside 6)
    (fun idx => outerShellPrefix 2 idx ^ 2)
    (fun idx => sq_nonneg _) ha ha_cap hac_all

end InnerBase2Reductions

section InnerBase2VerifiedTargets

/-- Verified `K = 64` normalized rational upper-bound checks (`checkNormUpperNat`) for all 7 rows
of `innerBaseOrderTwoBounds` (`target = 25777, 1511410893, 18120016651, 903601038105,
425243194887, 4871216699917, 23946432`). -/
lemma inner2_row0_target_ok : checkNormUpperNat 1425 100000000000000000000000000000000 25777 = true := by decide
lemma inner2_row1_target_ok : checkNormUpperNat 852 1000000000000000000000000000 1511410893 = true := by decide
lemma inner2_row2_target_ok : checkNormUpperNat 1036 100000000000000000000000000 18120016651 = true := by decide
lemma inner2_row3_target_ok : checkNormUpperNat 5212 10000000000000000000000000 903601038105 = true := by decide
lemma inner2_row4_target_ok : checkNormUpperNat 2459 10000000000000000000000000 425243194887 = true := by decide
lemma inner2_row5_target_ok : checkNormUpperNat 2800 1000000000000000000000000 4871216699917 = true := by decide
lemma inner2_row6_target_ok : checkNormUpperNat 1400 100000000000000000000000000000 23946432 = true := by decide

/-- Table-level assembly of `innerBaseOrderTwoBounds` (all 7 rows of Group 2) from per-row
`sourceTargetBound` `lintegral` bounds. -/
theorem innerBaseOrderTwoBounds_of_dft_bounds
    (h0 : ∫⁻ Y : Fin 39 → FiniteMeasure ℝ,
        ENNReal.ofReal (physicalSourceCover 2 0 Y *
          outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2)
        ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure) ≤ ENNReal.ofReal (sourceTargetBound 25777))
    (h1 : ∫⁻ Y : Fin 39 → FiniteMeasure ℝ,
        ENNReal.ofReal (physicalSourceCover 2 1 Y *
          outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2)
        ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure) ≤ ENNReal.ofReal (sourceTargetBound 1511410893))
    (h2 : ∫⁻ Y : Fin 39 → FiniteMeasure ℝ,
        ENNReal.ofReal (physicalSourceCover 2 2 Y *
          outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2)
        ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure) ≤ ENNReal.ofReal (sourceTargetBound 18120016651))
    (h3 : ∫⁻ Y : Fin 39 → FiniteMeasure ℝ,
        ENNReal.ofReal (physicalSourceCover 2 3 Y *
          outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2)
        ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure) ≤ ENNReal.ofReal (sourceTargetBound 903601038105))
    (h4 : ∫⁻ Y : Fin 39 → FiniteMeasure ℝ,
        ENNReal.ofReal (physicalSourceCover 2 4 Y *
          outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2)
        ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure) ≤ ENNReal.ofReal (sourceTargetBound 425243194887))
    (h5 : ∫⁻ Y : Fin 39 → FiniteMeasure ℝ,
        ENNReal.ofReal (physicalSourceCover 2 5 Y *
          outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2)
        ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure) ≤ ENNReal.ofReal (sourceTargetBound 4871216699917))
    (h6 : ∫⁻ Y : Fin 39 → FiniteMeasure ℝ,
        ENNReal.ofReal (physicalSourceCover 2 6 Y *
          outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2)
        ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure) ≤ ENNReal.ofReal (sourceTargetBound 23946432)) :
    ∀ j : Fin PrimeGap186.innerBaseOrderTwoBounds.length,
      PrimeGap186.physicalSourceInnerMass 2 j.val /
          ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
        ((PrimeGap186.innerBaseOrderTwoBounds.get j).1 : ℝ) / (10 : ℝ) ^ 18 := by
  refine innerBaseOrderTwoBounds_of_witnesses (fun j => ?_)
  match j with
  | ⟨0, _⟩ => exact mkInnerMassWitness_dft 2 (by decide) 0 25777 h0
  | ⟨1, _⟩ => exact mkInnerMassWitness_dft 2 (by decide) 1 1511410893 h1
  | ⟨2, _⟩ => exact mkInnerMassWitness_dft 2 (by decide) 2 18120016651 h2
  | ⟨3, _⟩ => exact mkInnerMassWitness_dft 2 (by decide) 3 903601038105 h3
  | ⟨4, _⟩ => exact mkInnerMassWitness_dft 2 (by decide) 4 425243194887 h4
  | ⟨5, _⟩ => exact mkInnerMassWitness_dft 2 (by decide) 5 4871216699917 h5
  | ⟨6, _⟩ => exact mkInnerMassWitness_dft 2 (by decide) 6 23946432 h6

end InnerBase2VerifiedTargets

end PrimeGap186
