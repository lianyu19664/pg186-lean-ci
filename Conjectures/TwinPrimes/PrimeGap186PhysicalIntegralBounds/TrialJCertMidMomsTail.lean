import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCommonBlocks

open scoped BigOperators
open Real Complex

namespace PrimeGap186

section TrialJCertMidMomsTail

lemma normWeight_finite_geom_le {C N₀ N₁ e : ℕ} (hN : N₀ < N₁)
    {σ : ℝ} (hσ : 0 < σ) :
    ∑ j ∈ Finset.Ico N₀ N₁,
        normWeight C j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-σ * (j : ℝ)) ≤
      ((trialMesh : ℝ) * (trialProfileValue N₀ : ℝ) ^ 2 / (cNorm : ℝ)) *
        (trialCellMidpoint (N₁ - 1) : ℝ) ^ e *
        (Real.exp (-σ * (N₀ : ℝ)) * (1 - Real.exp (-σ * ((N₁ - N₀ : ℕ) : ℝ))) / (1 - Real.exp (-σ))) := by
  have hmid_nn : ∀ j, 0 ≤ (trialCellMidpoint j : ℝ) := fun j => by
    unfold trialCellMidpoint; have := trialMesh_pos; push_cast; positivity
  have hprof_nn : ∀ j, 0 ≤ (trialProfileValue j : ℝ) := fun j => by
    rw [← trialProfile_midpoint j]
    exact (trialProfile_pos _ (hmid_nn j)).le
  have hterm : ∀ j ∈ Finset.Ico N₀ N₁,
      normWeight C j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-σ * (j : ℝ)) ≤
      (((trialMesh : ℝ) * (trialProfileValue N₀ : ℝ) ^ 2 / (cNorm : ℝ)) *
        (trialCellMidpoint (N₁ - 1) : ℝ) ^ e) * Real.exp (-σ * (j : ℝ)) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hmid_le : (trialCellMidpoint N₀ : ℝ) ≤ (trialCellMidpoint j : ℝ) := by
      unfold trialCellMidpoint; push_cast
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_le (α := ℝ).mpr hj.1]) trialMesh_pos.le
    have hmid_le2 : (trialCellMidpoint j : ℝ) ≤ (trialCellMidpoint (N₁ - 1) : ℝ) := by
      unfold trialCellMidpoint; push_cast
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_le (α := ℝ).mpr (show j ≤ N₁ - 1 by omega)]) trialMesh_pos.le
    have hprof_le : (trialProfileValue j : ℝ) ≤ (trialProfileValue N₀ : ℝ) := by
      rw [← trialProfile_midpoint j, ← trialProfile_midpoint N₀]
      exact trialProfile_antitone (hmid_nn N₀) hmid_le
    have hw_le : normWeight C j ≤ (trialMesh : ℝ) * (trialProfileValue N₀ : ℝ) ^ 2 / (cNorm : ℝ) := by
      unfold normWeight
      refine div_le_div_of_nonneg_right ?_ cNorm_pos.le
      have h1 : (trialMesh : ℝ) * rhoBar C j ≤ (trialMesh : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (rhoBar_le_one C j) trialMesh_pos.le
      have h2 : (trialProfileValue j : ℝ) ^ 2 ≤ (trialProfileValue N₀ : ℝ) ^ 2 :=
        pow_le_pow_left₀ (hprof_nn j) hprof_le 2
      calc (trialMesh : ℝ) * rhoBar C j * (trialProfileValue j : ℝ) ^ 2
          ≤ ((trialMesh : ℝ) * 1) * (trialProfileValue N₀ : ℝ) ^ 2 :=
            mul_le_mul h1 h2 (sq_nonneg _) (by linarith only [trialMesh_pos])
        _ = (trialMesh : ℝ) * (trialProfileValue N₀ : ℝ) ^ 2 := by ring
    have ht_pow : (trialCellMidpoint j : ℝ) ^ e ≤ (trialCellMidpoint (N₁ - 1) : ℝ) ^ e :=
      pow_le_pow_left₀ (hmid_nn j) hmid_le2 e
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    exact mul_le_mul hw_le ht_pow (pow_nonneg (hmid_nn j) e)
      (div_nonneg (mul_nonneg trialMesh_pos.le (sq_nonneg _)) cNorm_pos.le)
  have hsum_le : ∑ j ∈ Finset.Ico N₀ N₁,
      normWeight C j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-σ * (j : ℝ)) ≤
      (((trialMesh : ℝ) * (trialProfileValue N₀ : ℝ) ^ 2 / (cNorm : ℝ)) *
        (trialCellMidpoint (N₁ - 1) : ℝ) ^ e) *
      ∑ j ∈ Finset.Ico N₀ N₁, Real.exp (-σ * (j : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hgeom : ∑ j ∈ Finset.Ico N₀ N₁, Real.exp (-σ * (j : ℝ)) =
      Real.exp (-σ * (N₀ : ℝ)) * (1 - Real.exp (-σ * ((N₁ - N₀ : ℕ) : ℝ))) / (1 - Real.exp (-σ)) := by
    set q : ℝ := Real.exp (-σ)
    have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hσ])
    have h1mq : 0 < 1 - q := by linarith only [hq_lt1]
    have hshift : ∑ j ∈ Finset.Ico N₀ N₁, Real.exp (-σ * (j : ℝ)) =
        Real.exp (-σ * (N₀ : ℝ)) * ∑ t ∈ Finset.range (N₁ - N₀), q ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => j - N₀) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Ico] at hj₁ hj₂; omega
      · intro t ht; rw [Finset.mem_range] at ht
        exact ⟨N₀ + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Ico] at hj
        dsimp [q]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        have hsub : ((j - N₀ : ℕ) : ℝ) = (j : ℝ) - (N₀ : ℝ) := Nat.cast_sub hj.1
        rw [hsub]; ring
    rw [hshift, geom_sum_eq hq_lt1.ne]
    have hpow : q ^ (N₁ - N₀) = Real.exp (-σ * ((N₁ - N₀ : ℕ) : ℝ)) := by
      dsimp [q]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hpow]
    field_simp [h1mq.ne', (sub_ne_zero.mpr hq_lt1.ne)]
    ring
  rw [hgeom] at hsum_le
  exact hsum_le

/-- Tail bound on `[20444, N_tr)` for `e = 0` at `σ = 7/20000`: `≤ 19 / 10^6`. -/
theorem commonTail20444_le {C N_tr : ℕ} (hN1 : 20444 ≤ N_tr) (hN2 : N_tr ≤ 98264) :
    ∑ j ∈ Finset.Ico 20444 N_tr,
        normWeight C j * (trialCellMidpoint j : ℝ) ^ 0 * Real.exp (-(7 / 20000 : ℝ) * (j : ℝ)) ≤
      (19 : ℝ) / 1000000 := by
  have h1 := normWeight_geom_tail_le (C := C) (e := 0) hN1 hN2 (by norm_num : (0 : ℝ) < 7 / 20000)
  simp only [pow_zero, mul_one] at h1 ⊢
  have htail_mem : (IBox.ofRat (-7 * 20444) 20000).mem (-(7 / 20000 : ℝ) * (20444 : ℝ)) := by
    have h := IBox.mem_ofRat (-7 * 20444) (by decide : (0 : ℤ) < 20000)
    push_cast at h ⊢; convert h using 1; ring
  have htail_exp := IBox.mem_expHalve 14 htail_mem (by norm_num)
  have htail_hi_int : ((IBox.ofRat (-7 * 20444) 20000).expHalve 14).hi ≤ 780637238020158 := by decide +kernel
  have htail_r : Real.exp (-(7 / 20000 : ℝ) * (20444 : ℝ)) ≤ (780637238020158 : ℝ) / (iScale : ℝ) :=
    htail_exp.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr htail_hi_int) iScale_pos.le)
  have hstep_mem : (IBox.ofRat (-7) 20000).mem (-(7 / 20000 : ℝ)) := by
    have h := IBox.mem_ofRat (-7) (by decide : (0 : ℤ) < 20000)
    push_cast at h ⊢; convert h using 1; ring
  have hstep_exp := IBox.mem_expHalve 0 hstep_mem (by norm_num)
  have hstep_hi_int : ((IBox.ofRat (-7) 20000).expHalve 0).hi ≤ 999650061242854795 := by decide
  have hstep_r : Real.exp (-(7 / 20000 : ℝ)) ≤ (999650061242854795 : ℝ) / (iScale : ℝ) :=
    hstep_exp.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hstep_hi_int) iScale_pos.le)
  have hden_pos : (0 : ℝ) < 1 - (999650061242854795 : ℝ) / (iScale : ℝ) := by unfold iScale; norm_num
  have hdiv : Real.exp (-(7 / 20000 : ℝ) * (20444 : ℝ)) / (1 - Real.exp (-(7 / 20000 : ℝ))) ≤
      ((780637238020158 : ℝ) / (iScale : ℝ)) / (1 - (999650061242854795 : ℝ) / (iScale : ℝ)) :=
    div_le_div₀ (by unfold iScale; norm_num) htail_r hden_pos (by linarith only [hstep_r])
  refine h1.trans ((mul_le_mul_of_nonneg_left hdiv
    (div_nonneg (mul_nonneg trialMesh_pos.le (sq_nonneg _)) cNorm_pos.le)).trans ?_)
  unfold trialProfileValue trialProfile trialCellMidpoint trialMesh cNorm iScale
  norm_num

/-- Soundness of `commonBlockMomsCompute idx Nt` for any `f` matching `(trialMesh / cNorm) * prof^2` on `[0, 35265)`. -/

end TrialJCertMidMomsTail

end PrimeGap186
