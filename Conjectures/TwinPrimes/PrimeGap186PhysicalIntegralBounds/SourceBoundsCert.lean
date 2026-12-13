import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsTableParams

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

namespace PrimeGap186

section SourceCertVerification

/-- Computable `IBox`-based check that an upper bound `bBox` on `40 * B` is at most
`((target : ℝ) / 10^18) * sourceIHLo * sourceNormLo40`, given a certified `IBox` lower bound
`rhsBox` on `sourceIHLo * sourceNormLo40`. -/
def checkSourceUpperIBox (bBox rhsBox : IBox) (target : ℕ) : Bool :=
  let targetBox : IBox := IBox.ofRat (target : ℤ) (10 ^ 18 : ℤ)
  let prodBox : IBox := targetBox.mulFast rhsBox
  intLeB bBox.hi prodBox.lo

lemma checkSourceUpperIBox_sound {bBox rhsBox : IBox} {val40B : ℝ} {target : ℕ}
    (hb : bBox.mem val40B)
    (hrhs : rhsBox.mem (sourceIHLo * sourceNormLo40))
    (hchk : checkSourceUpperIBox bBox rhsBox target = true) :
    val40B ≤ ((target : ℝ) / (10 : ℝ) ^ 18) * sourceIHLo * sourceNormLo40 := by
  unfold checkSourceUpperIBox at hchk
  dsimp only at hchk
  rw [intLeB_eq_true_iff] at hchk
  have hden : (0 : ℤ) < (10 ^ 18 : ℤ) := by norm_num
  have ht : (IBox.ofRat (target : ℤ) (10 ^ 18 : ℤ)).mem ((target : ℝ) / (10 : ℝ) ^ 18) := by
    have h1 := IBox.mem_ofRat (target : ℤ) hden
    have heq : ((target : ℤ) : ℝ) / ((10 ^ 18 : ℤ) : ℝ) = (target : ℝ) / (10 : ℝ) ^ 18 := by
      push_cast; ring
    rwa [heq] at h1
  have hprod := IBox.mem_mulFast ht hrhs
  have hs : (0 : ℝ) < (iScale : ℝ) := iScale_pos
  have hle_box : (bBox.hi : ℝ) / (iScale : ℝ) ≤
      (((IBox.ofRat (target : ℤ) (10 ^ 18 : ℤ)).mulFast rhsBox).lo : ℝ) / (iScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr hchk) hs.le
  calc val40B ≤ (bBox.hi : ℝ) / (iScale : ℝ) := hb.2
    _ ≤ (((IBox.ofRat (target : ℤ) (10 ^ 18 : ℤ)).mulFast rhsBox).lo : ℝ) / (iScale : ℝ) := hle_box
    _ ≤ ((target : ℝ) / (10 : ℝ) ^ 18) * (sourceIHLo * sourceNormLo40) := hprod.1
    _ = ((target : ℝ) / (10 : ℝ) ^ 18) * sourceIHLo * sourceNormLo40 := by ring

/-- Certified unnormalized witness for `physicalSourceOuterRoot g j` against `target`. -/
structure OuterRootWitness (g : Fin 6) (j target : ℕ) : Prop where
  B : ℝ
  hB_nonneg : 0 ≤ B
  hlintegral : ∀ i : Fin 40,
    ∫⁻ X : Fin 40 → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover g j X *
        faceWeightCell (∑ k : Fin 39, trialCellIndex (i.removeNth X k)) *
        ((∏ k : Fin 40, (trialProfileValue (trialCellIndex (X k)) : ℝ) ^ 2) *
          trialPolyCell (fun k => trialCellIndex (X k)) ^ 2))
      ∂Measure.pi (fun _ : Fin 40 => trialPhysicalMeasure) ≤ ENNReal.ofReal B
  hnum : 40 * B ≤ ((target : ℝ) / (10 : ℝ) ^ 18) * sourceIHLo * sourceNormLo40

/-- Certified unnormalized witness for `physicalSourceOuterFace 0 j` (cap `≤ 49152`) against `target`. -/
structure OuterFace0Witness (j target : ℕ) : Prop where
  B : ℝ
  hB_nonneg : 0 ≤ B
  hcap : ∀ r : ℕ, physicalSourceRadialMask 0 j 40 r ≠ 0 →
    physicalSourceAlignedCapIndex 0 r ≤ 49152
  hlintegral : ∀ i : Fin 40,
    ∫⁻ X : Fin 40 → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover 0 j X *
        faceWeightCell (∑ k : Fin 39, trialCellIndex (i.removeNth X k)) *
        (outerShellPrefix 1 (fun k => trialCellIndex (i.removeNth X k)) ^ 2 +
          outerShellPrefix 2 (fun k => trialCellIndex (i.removeNth X k)) ^ 2))
      ∂Measure.pi (fun _ : Fin 40 => trialPhysicalMeasure) ≤ ENNReal.ofReal B
  hnum : 40 * B ≤ ((target : ℝ) / (10 : ℝ) ^ 18) * sourceIHLo * sourceNormLo40

/-- Certified unnormalized witness for `physicalSourceOuterFace 1 j` (cap `≤ 46580`) against `target`. -/
structure OuterFace1Witness (j target : ℕ) : Prop where
  B : ℝ
  hB_nonneg : 0 ≤ B
  hcap : ∀ r : ℕ, physicalSourceRadialMask 1 j 40 r ≠ 0 →
    physicalSourceAlignedCapIndex 1 r ≤ 46580
  hlintegral : ∀ i : Fin 40,
    ∫⁻ X : Fin 40 → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover 1 j X *
        faceWeightCell (∑ k : Fin 39, trialCellIndex (i.removeNth X k)) *
        outerShellPrefix 2 (fun k => trialCellIndex (i.removeNth X k)) ^ 2)
      ∂Measure.pi (fun _ : Fin 40 => trialPhysicalMeasure) ≤ ENNReal.ofReal B
  hnum : 40 * B ≤ ((target : ℝ) / (10 : ℝ) ^ 18) * sourceIHLo * sourceNormLo40

/-- Certified unnormalized witness for `physicalSourceInnerMass g j` (cap `≤ 46580`) against `target`. -/
structure InnerMassWitness (g : Fin 6) (j target : ℕ) : Prop where
  B : ℝ
  hB_nonneg : 0 ≤ B
  hcap : ∀ r : ℕ, physicalSourceRadialMask g j 39 r ≠ 0 →
    physicalSourceAlignedCapIndex g r ≤ 46580
  hlintegral : ∫⁻ Y : Fin 39 → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover g j Y *
        outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2)
      ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure) ≤ ENNReal.ofReal B
  hnum : 40 * B ≤ ((target : ℝ) / (10 : ℝ) ^ 18) * sourceIHLo * sourceNormLo40

/-- Table 1 (`outerOrderTwoBounds`, 17×2 = 34 bounds): assembly from per-row witnesses. -/
theorem outerOrderTwoBounds_of_witnesses
    (hRoot : ∀ j : Fin outerOrderTwoBounds.length,
      OuterRootWitness 0 j.val (outerOrderTwoBounds.get j).2.1)
    (hFace : ∀ j : Fin outerOrderTwoBounds.length,
      OuterFace0Witness j.val (outerOrderTwoBounds.get j).2.2.1) :
    ∀ j : Fin PrimeGap186.outerOrderTwoBounds.length,
      PrimeGap186.physicalSourceOuterRoot 0 j.val /
          ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
        ((PrimeGap186.outerOrderTwoBounds.get j).2.1 : ℝ) / (10 : ℝ) ^ 18 ∧
      PrimeGap186.physicalSourceOuterFace 0 j.val /
          ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
        ((PrimeGap186.outerOrderTwoBounds.get j).2.2.1 : ℝ) / (10 : ℝ) ^ 18 := by
  intro j
  rcases hRoot j with ⟨BR, hBR, hlR, hnR⟩
  rcases hFace j with ⟨BF, hBF, hcF, hlF, hnF⟩
  exact ⟨physicalSourceOuterRoot_ratio_le 0 j.val hBR hlR hnR,
    physicalSourceOuterFace_ratio_le_cap49152 0 j.val hBF hcF hlF hnF⟩

/-- Table 2 (`outerOrderFiveHalvesBounds`, 35×2 = 70 bounds): assembly from per-row witnesses. -/
theorem outerOrderFiveHalvesBounds_of_witnesses
    (hRoot : ∀ j : Fin outerOrderFiveHalvesBounds.length,
      OuterRootWitness 1 j.val (outerOrderFiveHalvesBounds.get j).2.1)
    (hFace : ∀ j : Fin outerOrderFiveHalvesBounds.length,
      OuterFace1Witness j.val (outerOrderFiveHalvesBounds.get j).2.2.1) :
    ∀ j : Fin PrimeGap186.outerOrderFiveHalvesBounds.length,
      PrimeGap186.physicalSourceOuterRoot 1 j.val /
          ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
        ((PrimeGap186.outerOrderFiveHalvesBounds.get j).2.1 : ℝ) / (10 : ℝ) ^ 18 ∧
      PrimeGap186.physicalSourceOuterFace 1 j.val /
          ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
        ((PrimeGap186.outerOrderFiveHalvesBounds.get j).2.2.1 : ℝ) / (10 : ℝ) ^ 18 := by
  intro j
  rcases hRoot j with ⟨BR, hBR, hlR, hnR⟩
  rcases hFace j with ⟨BF, hBF, hcF, hlF, hnF⟩
  exact ⟨physicalSourceOuterRoot_ratio_le 1 j.val hBR hlR hnR,
    physicalSourceOuterFace_ratio_le_cap46580 1 j.val hBF hcF hlF hnF⟩

/-- Table 3 (`innerBaseOrderTwoBounds`, 7 bounds): assembly from per-row witnesses. -/
theorem innerBaseOrderTwoBounds_of_witnesses
    (hInner : ∀ j : Fin innerBaseOrderTwoBounds.length,
      InnerMassWitness 2 j.val (innerBaseOrderTwoBounds.get j).1) :
    ∀ j : Fin PrimeGap186.innerBaseOrderTwoBounds.length,
      PrimeGap186.physicalSourceInnerMass 2 j.val /
          ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
        ((PrimeGap186.innerBaseOrderTwoBounds.get j).1 : ℝ) / (10 : ℝ) ^ 18 := by
  intro j
  rcases hInner j with ⟨B, hB, hc, hl, hn⟩
  exact physicalSourceInnerMass_ratio_le_cap46580 2 j.val hB hc hl hn

/-- Table 4 (`innerBaseOrderFiveHalvesBounds`, 10 bounds): assembly from per-row witnesses. -/
theorem innerBaseOrderFiveHalvesBounds_of_witnesses
    (hInner : ∀ j : Fin innerBaseOrderFiveHalvesBounds.length,
      InnerMassWitness 3 j.val (innerBaseOrderFiveHalvesBounds.get j).1) :
    ∀ j : Fin PrimeGap186.innerBaseOrderFiveHalvesBounds.length,
      PrimeGap186.physicalSourceInnerMass 3 j.val /
          ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
        ((PrimeGap186.innerBaseOrderFiveHalvesBounds.get j).1 : ℝ) / (10 : ℝ) ^ 18 := by
  intro j
  rcases hInner j with ⟨B, hB, hc, hl, hn⟩
  exact physicalSourceInnerMass_ratio_le_cap46580 3 j.val hB hc hl hn

/-- Table 5 (`innerEnlargedOrderTwoBounds`, 11 bounds): assembly from per-row witnesses. -/
theorem innerEnlargedOrderTwoBounds_of_witnesses
    (hInner : ∀ j : Fin innerEnlargedOrderTwoBounds.length,
      InnerMassWitness 4 j.val (innerEnlargedOrderTwoBounds.get j).1) :
    ∀ j : Fin PrimeGap186.innerEnlargedOrderTwoBounds.length,
      PrimeGap186.physicalSourceInnerMass 4 j.val /
          ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
        ((PrimeGap186.innerEnlargedOrderTwoBounds.get j).1 : ℝ) / (10 : ℝ) ^ 18 := by
  intro j
  rcases hInner j with ⟨B, hB, hc, hl, hn⟩
  exact physicalSourceInnerMass_ratio_le_cap46580 4 j.val hB hc hl hn

/-- Table 6 (`innerEnlargedOrderFiveHalvesBounds`, 17 bounds): assembly from per-row witnesses. -/
theorem innerEnlargedOrderFiveHalvesBounds_of_witnesses
    (hInner : ∀ j : Fin innerEnlargedOrderFiveHalvesBounds.length,
      InnerMassWitness 5 j.val (innerEnlargedOrderFiveHalvesBounds.get j).1) :
    ∀ j : Fin PrimeGap186.innerEnlargedOrderFiveHalvesBounds.length,
      PrimeGap186.physicalSourceInnerMass 5 j.val /
          ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
        ((PrimeGap186.innerEnlargedOrderFiveHalvesBounds.get j).1 : ℝ) / (10 : ℝ) ^ 18 := by
  intro j
  rcases hInner j with ⟨B, hB, hc, hl, hn⟩
  exact physicalSourceInnerMass_ratio_le_cap46580 5 j.val hB hc hl hn

/-- Master assembly of all 149 physical-integral source upper bounds matching the
exact 6 source-bound conjuncts of `PrimeGap186.PhysicalIntegralBounds`. -/
theorem physicalSourceBounds_all_of_witnesses
    (h0R : ∀ j : Fin outerOrderTwoBounds.length,
      OuterRootWitness 0 j.val (outerOrderTwoBounds.get j).2.1)
    (h0F : ∀ j : Fin outerOrderTwoBounds.length,
      OuterFace0Witness j.val (outerOrderTwoBounds.get j).2.2.1)
    (h1R : ∀ j : Fin outerOrderFiveHalvesBounds.length,
      OuterRootWitness 1 j.val (outerOrderFiveHalvesBounds.get j).2.1)
    (h1F : ∀ j : Fin outerOrderFiveHalvesBounds.length,
      OuterFace1Witness j.val (outerOrderFiveHalvesBounds.get j).2.2.1)
    (h2 : ∀ j : Fin innerBaseOrderTwoBounds.length,
      InnerMassWitness 2 j.val (innerBaseOrderTwoBounds.get j).1)
    (h3 : ∀ j : Fin innerBaseOrderFiveHalvesBounds.length,
      InnerMassWitness 3 j.val (innerBaseOrderFiveHalvesBounds.get j).1)
    (h4 : ∀ j : Fin innerEnlargedOrderTwoBounds.length,
      InnerMassWitness 4 j.val (innerEnlargedOrderTwoBounds.get j).1)
    (h5 : ∀ j : Fin innerEnlargedOrderFiveHalvesBounds.length,
      InnerMassWitness 5 j.val (innerEnlargedOrderFiveHalvesBounds.get j).1) :
    (∀ j : Fin PrimeGap186.outerOrderTwoBounds.length,
      PrimeGap186.physicalSourceOuterRoot 0 j.val /
          ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
        ((PrimeGap186.outerOrderTwoBounds.get j).2.1 : ℝ) / (10 : ℝ) ^ 18 ∧
      PrimeGap186.physicalSourceOuterFace 0 j.val /
          ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
        ((PrimeGap186.outerOrderTwoBounds.get j).2.2.1 : ℝ) / (10 : ℝ) ^ 18) ∧
    (∀ j : Fin PrimeGap186.outerOrderFiveHalvesBounds.length,
      PrimeGap186.physicalSourceOuterRoot 1 j.val /
          ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
        ((PrimeGap186.outerOrderFiveHalvesBounds.get j).2.1 : ℝ) / (10 : ℝ) ^ 18 ∧
      PrimeGap186.physicalSourceOuterFace 1 j.val /
          ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
        ((PrimeGap186.outerOrderFiveHalvesBounds.get j).2.2.1 : ℝ) / (10 : ℝ) ^ 18) ∧
    (∀ j : Fin PrimeGap186.innerBaseOrderTwoBounds.length,
      PrimeGap186.physicalSourceInnerMass 2 j.val /
          ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
        ((PrimeGap186.innerBaseOrderTwoBounds.get j).1 : ℝ) / (10 : ℝ) ^ 18) ∧
    (∀ j : Fin PrimeGap186.innerBaseOrderFiveHalvesBounds.length,
      PrimeGap186.physicalSourceInnerMass 3 j.val /
          ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
        ((PrimeGap186.innerBaseOrderFiveHalvesBounds.get j).1 : ℝ) / (10 : ℝ) ^ 18) ∧
    (∀ j : Fin PrimeGap186.innerEnlargedOrderTwoBounds.length,
      PrimeGap186.physicalSourceInnerMass 4 j.val /
          ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
        ((PrimeGap186.innerEnlargedOrderTwoBounds.get j).1 : ℝ) / (10 : ℝ) ^ 18) ∧
    (∀ j : Fin PrimeGap186.innerEnlargedOrderFiveHalvesBounds.length,
      PrimeGap186.physicalSourceInnerMass 5 j.val /
          ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
        ((PrimeGap186.innerEnlargedOrderFiveHalvesBounds.get j).1 : ℝ) / (10 : ℝ) ^ 18) :=
  ⟨outerOrderTwoBounds_of_witnesses h0R h0F,
    outerOrderFiveHalvesBounds_of_witnesses h1R h1F,
    innerBaseOrderTwoBounds_of_witnesses h2,
    innerBaseOrderFiveHalvesBounds_of_witnesses h3,
    innerEnlargedOrderTwoBounds_of_witnesses h4,
    innerEnlargedOrderFiveHalvesBounds_of_witnesses h5⟩

end SourceCertVerification

end PrimeGap186
