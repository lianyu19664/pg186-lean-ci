import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertEngine

open scoped BigOperators
open Real Complex

namespace PrimeGap186

section TrialJCertCommon

/-- Uniform DFT half-size `H = 131072` (`M = 2 * H = 262144`). -/
def jH : ℕ := 131072
def jM : ℕ := 262144
def jSigmaNum : ℤ := 7
def jSigmaDen : ℤ := 20000
def jSigmapNum : ℤ := 1
def jSigmapDen : ℤ := 12500
def jK : ℕ := 96
def jKMid : ℕ := 140
def jMHi : ℕ := 440
def jMCut : ℕ := 20861

/-- Rational upper bound on `normWeight C 0` (exact for any `C > 0`). -/
def jW0Hi : ℚ := 5001155889 / 10000000000000

/-- Rational Abel-33 amplitude constant `A_const ≥ jW0Hi * 262144 / ((95/96) * π)`. -/
def jAConst : ℚ := 21085217 / 500000

/-- Rational upper bound on the closed-form Abel-33 high-frequency factor at `m_hi = 440`. -/
def jAbel33Hi : ℚ := 73 / 10000000000000000000000000000000000

/-- Rational upper bound on `exp(-(σ - σ') * 262144)`. -/
def jAliasExpHi : ℚ := 183 / 1000000000000000000000000000000000

lemma jMCut_pi_le :
    Real.pi * ((jMCut - 1 : ℕ) : ℝ) / ((2 * jH : ℕ) : ℝ) ≤ 1 / 4 := by
  have hpi := IBox.mem_pi.2
  have hpi' : Real.pi ≤ (3141592653589793239 : ℝ) / (1000000000000000000 : ℝ) := by
    simpa only [IBox.pi, iScale, Int.cast_ofNat] using hpi
  unfold jMCut jH
  norm_num at hpi' ⊢
  linarith only [hpi']

lemma jMCut_pi_ge :
    (1 / 4 : ℝ) ≤ Real.pi * (jMCut : ℝ) / ((2 * jH : ℕ) : ℝ) := by
  have hpi := IBox.mem_pi.1
  have hpi' : (3141592653589793238 : ℝ) / (1000000000000000000 : ℝ) ≤ Real.pi := by
    simpa only [IBox.pi, iScale, Int.cast_ofNat] using hpi
  unfold jMCut jH
  norm_num at hpi' ⊢
  linarith only [hpi']

lemma jW0_le {C : ℕ} (hC : 0 < C) : normWeight C 0 ≤ (jW0Hi : ℝ) := by
  unfold normWeight
  rw [rhoBar_eq_one_of_lt hC hC]
  unfold trialMesh trialProfileValue trialProfile trialCellMidpoint cNorm jW0Hi
  norm_num

lemma jW0Lo_le {C : ℕ} (hC : 0 < C) : normWeightLo C 0 ≤ (jW0Hi : ℝ) := by
  exact (normWeightLo_le hC 0).trans (jW0_le hC)

lemma jAConst_ge :
    (jW0Hi : ℝ) * ((2 * jH : ℕ) : ℝ) / ((95 / 96 : ℝ) * Real.pi) ≤ (jAConst : ℝ) := by
  have hpi := IBox.mem_pi.1
  have hpi' : (3141592653589793238 : ℝ) / (1000000000000000000 : ℝ) ≤ Real.pi := by
    simpa only [IBox.pi, iScale, Int.cast_ofNat] using hpi
  have hden_pos : (0 : ℝ) < (95 / 96 : ℝ) * ((3141592653589793238 : ℝ) / (1000000000000000000 : ℝ)) := by
    norm_num
  have hnum_nn : (0 : ℝ) ≤ (jW0Hi : ℝ) * ((2 * jH : ℕ) : ℝ) := by
    unfold jW0Hi jH; norm_num
  have h1 : (jW0Hi : ℝ) * ((2 * jH : ℕ) : ℝ) / ((95 / 96 : ℝ) * Real.pi) ≤
      (jW0Hi : ℝ) * ((2 * jH : ℕ) : ℝ) /
        ((95 / 96 : ℝ) * ((3141592653589793238 : ℝ) / (1000000000000000000 : ℝ))) :=
    div_le_div_of_nonneg_left hnum_nn hden_pos (mul_le_mul_of_nonneg_left hpi' (by norm_num))
  refine h1.trans ?_
  unfold jW0Hi jH jAConst
  norm_num

lemma jAbel33_closed_le :
    2 * ((jAConst : ℝ) ^ 33 * ((1 / (jMHi : ℝ)) ^ 33 + (1 / (32 : ℝ)) * (1 / (jMHi : ℝ)) ^ 32) +
      ((jH - jMCut : ℕ) : ℝ) * ((jW0Hi : ℝ) / (23 / 100 : ℝ)) ^ 33) +
      ((jW0Hi : ℝ) / (23 / 100 : ℝ)) ^ 33 ≤ (jAbel33Hi : ℝ) := by
  unfold jAConst jMHi jH jMCut jW0Hi jAbel33Hi
  norm_num

lemma jAliasExp_le :
    Real.exp (-(((7 / 20000 : ℝ) - (1 / 12500 : ℝ)) * ((2 * jH : ℕ) : ℝ))) ≤ (jAliasExpHi : ℝ) := by
  set x : ℝ := -(1769472 : ℝ) / 100000
  have harg : -(((7 / 20000 : ℝ) - (1 / 12500 : ℝ)) * ((2 * jH : ℕ) : ℝ)) = 4 * x := by
    unfold jH; dsimp [x]; norm_num
  rw [harg, show (4 : ℝ) * x = ((4 : ℕ) : ℝ) * x by norm_num, Real.exp_nat_mul]
  have hx_mem : (IBox.ofRat (-1769472) 100000).mem x := by
    have h1 := IBox.mem_ofRat (-1769472) (by decide : (0 : ℤ) < 100000)
    dsimp [x]; push_cast at h1 ⊢; exact h1
  have hsmall : |x / ((2 ^ 15 : ℕ) : ℝ)| ≤ 1 / 1000 := by
    dsimp [x]; norm_num
  have hexp := IBox.mem_expHalve 15 hx_mem hsmall
  have hhi_int : ((IBox.ofRat (-1769472) 100000).expHalve 15).hi ≤ 20667157315 := by decide
  have hhi_r : Real.exp x ≤ (20667157315 : ℝ) / (iScale : ℝ) :=
    hexp.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hhi_int) iScale_pos.le)
  have hpow : Real.exp x ^ 4 ≤ ((20667157315 : ℝ) / (iScale : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (Real.exp_nonneg _) hhi_r 4
  refine hpow.trans ?_
  unfold iScale jAliasExpHi
  norm_num

/-- `trialProfile` is antitone on `[0, ∞)`. -/
lemma trialProfile_antitone {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    trialProfile t₂ ≤ trialProfile t₁ := by
  unfold trialProfile
  have ht₂ : 0 ≤ t₂ := ht₁.trans hle
  refine add_le_add ?_ ?_
  · exact div_le_div_of_nonneg_left (by norm_num) (by linarith only [ht₁]) (by linarith only [hle])
  · exact div_le_div_of_nonneg_left (by norm_num) (by linarith only [ht₁]) (by linarith only [hle])

/-- Geometric tail bound for `∑_{j ∈ [N₀, N₁)} normWeight C j * t(j)^e * exp(-σ * j)`
valid for any `C` and any `N₀ ≤ N₁ ≤ 98264`. -/
lemma normWeight_geom_tail_le {C N₀ N₁ e : ℕ} (hN : N₀ ≤ N₁) (hN1 : N₁ ≤ 98264)
    {σ : ℝ} (hσ : 0 < σ) :
    ∑ j ∈ Finset.Ico N₀ N₁,
        normWeight C j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-σ * (j : ℝ)) ≤
      ((trialMesh : ℝ) * (trialProfileValue N₀ : ℝ) ^ 2 / (cNorm : ℝ)) *
        (trialCellMidpoint 98263 : ℝ) ^ e *
        (Real.exp (-σ * (N₀ : ℝ)) / (1 - Real.exp (-σ))) := by
  have hprof_nn : ∀ j, 0 ≤ (trialProfileValue j : ℝ) := fun j => by
    rw [← trialProfile_midpoint j]
    exact (trialProfile_pos _ (by unfold trialCellMidpoint; push_cast; positivity)).le
  have hterm : ∀ j ∈ Finset.Ico N₀ N₁,
      normWeight C j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-σ * (j : ℝ)) ≤
      (((trialMesh : ℝ) * (trialProfileValue N₀ : ℝ) ^ 2 / (cNorm : ℝ)) *
        (trialCellMidpoint 98263 : ℝ) ^ e) * Real.exp (-σ * (j : ℝ)) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hmid_le : (trialCellMidpoint N₀ : ℝ) ≤ (trialCellMidpoint j : ℝ) := by
      unfold trialCellMidpoint; push_cast
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_le (α := ℝ).mpr hj.1]) trialMesh_pos.le
    have hmid_le2 : (trialCellMidpoint j : ℝ) ≤ (trialCellMidpoint 98263 : ℝ) := by
      unfold trialCellMidpoint; push_cast
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_le (α := ℝ).mpr (show j ≤ 98263 by omega)]) trialMesh_pos.le
    have hprof_le : (trialProfileValue j : ℝ) ≤ (trialProfileValue N₀ : ℝ) := by
      rw [← trialProfile_midpoint j, ← trialProfile_midpoint N₀]
      exact trialProfile_antitone (by unfold trialCellMidpoint; push_cast; positivity) hmid_le
    have hw_le : normWeight C j ≤ (trialMesh : ℝ) * (trialProfileValue N₀ : ℝ) ^ 2 / (cNorm : ℝ) := by
      unfold normWeight
      refine div_le_div_of_nonneg_right ?_ cNorm_pos.le
      have h1 : (trialMesh : ℝ) * rhoBar C j ≤ (trialMesh : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (rhoBar_le_one C j) trialMesh_pos.le
      have h2 : (trialProfileValue j : ℝ) ^ 2 ≤ (trialProfileValue N₀ : ℝ) ^ 2 :=
        pow_le_pow_left₀ (hprof_nn j) hprof_le 2
      have h1' : 0 ≤ (trialMesh : ℝ) * rhoBar C j := mul_nonneg trialMesh_pos.le (rhoBar_nonneg C j)
      calc (trialMesh : ℝ) * rhoBar C j * (trialProfileValue j : ℝ) ^ 2
          ≤ ((trialMesh : ℝ) * 1) * (trialProfileValue N₀ : ℝ) ^ 2 :=
            mul_le_mul h1 h2 (sq_nonneg _) (by linarith only [trialMesh_pos])
        _ = (trialMesh : ℝ) * (trialProfileValue N₀ : ℝ) ^ 2 := by ring
    have ht_pow : (trialCellMidpoint j : ℝ) ^ e ≤ (trialCellMidpoint 98263 : ℝ) ^ e :=
      pow_le_pow_left₀ (by unfold trialCellMidpoint; push_cast; positivity) hmid_le2 e
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    exact mul_le_mul hw_le ht_pow (pow_nonneg (by unfold trialCellMidpoint; push_cast; positivity) e)
      (div_nonneg (mul_nonneg trialMesh_pos.le (sq_nonneg _)) cNorm_pos.le)
  have hsum_le : ∑ j ∈ Finset.Ico N₀ N₁,
      normWeight C j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-σ * (j : ℝ)) ≤
      (((trialMesh : ℝ) * (trialProfileValue N₀ : ℝ) ^ 2 / (cNorm : ℝ)) *
        (trialCellMidpoint 98263 : ℝ) ^ e) *
      ∑ j ∈ Finset.Ico N₀ N₁, Real.exp (-σ * (j : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hgeom : ∑ j ∈ Finset.Ico N₀ N₁, Real.exp (-σ * (j : ℝ)) ≤
      Real.exp (-σ * (N₀ : ℝ)) / (1 - Real.exp (-σ)) := by
    set q : ℝ := Real.exp (-σ)
    have hq_pos : 0 < q := Real.exp_pos _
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
    have hnum : (q ^ (N₁ - N₀) - 1) / (q - 1) ≤ 1 / (1 - q) := by
      have heq : (q ^ (N₁ - N₀) - 1) / (q - 1) = (1 - q ^ (N₁ - N₀)) / (1 - q) := by
        field_simp [h1mq.ne', (sub_ne_zero.mpr hq_lt1.ne)]
        ring
      rw [heq]
      refine div_le_div_of_nonneg_right ?_ h1mq.le
      linarith [pow_nonneg hq_pos.le (N₁ - N₀)]
    calc Real.exp (-σ * (N₀ : ℝ)) * ((q ^ (N₁ - N₀) - 1) / (q - 1))
        ≤ Real.exp (-σ * (N₀ : ℝ)) * (1 / (1 - q)) :=
          mul_le_mul_of_nonneg_left hnum (Real.exp_nonneg _)
      _ = Real.exp (-σ * (N₀ : ℝ)) / (1 - q) := by ring
  exact hsum_le.trans (mul_le_mul_of_nonneg_left hgeom
    (mul_nonneg (div_nonneg (mul_nonneg trialMesh_pos.le (sq_nonneg _)) cNorm_pos.le)
      (pow_nonneg (by unfold trialCellMidpoint; push_cast; positivity) e)))

/-- Explicit numerical upper bound `87 / 10^9` on the `[35265, N_tr)` tail for `e = 0` at `σ = 7/20000`. -/
theorem commonTail0_le {C N_tr : ℕ} (hN1 : 35265 ≤ N_tr) (hN2 : N_tr ≤ 98264) :
    ∑ j ∈ Finset.Ico 35265 N_tr,
        normWeight C j * (trialCellMidpoint j : ℝ) ^ 0 * Real.exp (-(7 / 20000 : ℝ) * (j : ℝ)) ≤
      (87 : ℝ) / 1000000000 := by
  have h1 := normWeight_geom_tail_le (C := C) (e := 0) hN1 hN2 (by norm_num : (0 : ℝ) < 7 / 20000)
  simp only [pow_zero, mul_one] at h1
  have htail_mem : (IBox.ofRat (-7 * 35265) 20000).mem (-(7 / 20000 : ℝ) * (35265 : ℝ)) := by
    have h := IBox.mem_ofRat (-7 * 35265) (by decide : (0 : ℤ) < 20000)
    push_cast at h ⊢; convert h using 1; ring
  have htail_exp := IBox.mem_expHalve 14 htail_mem (by norm_num)
  have htail_hi_int : ((IBox.ofRat (-7 * 35265) 20000).expHalve 14).hi ≤ 4361258045000 := by decide
  have htail_r : Real.exp (-(7 / 20000 : ℝ) * (35265 : ℝ)) ≤ (4361258045000 : ℝ) / (iScale : ℝ) :=
    htail_exp.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr htail_hi_int) iScale_pos.le)
  have hstep_mem : (IBox.ofRat (-7) 20000).mem (-(7 / 20000 : ℝ)) := by
    have h := IBox.mem_ofRat (-7) (by decide : (0 : ℤ) < 20000)
    push_cast at h ⊢; convert h using 1; ring
  have hstep_exp := IBox.mem_expHalve 0 hstep_mem (by norm_num)
  have hstep_hi_int : ((IBox.ofRat (-7) 20000).expHalve 0).hi ≤ 999650061243000000 := by decide
  have hstep_r : Real.exp (-(7 / 20000 : ℝ)) ≤ (999650061243000000 : ℝ) / (iScale : ℝ) :=
    hstep_exp.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hstep_hi_int) iScale_pos.le)
  have hden_pos : (0 : ℝ) < 1 - (999650061243000000 : ℝ) / (iScale : ℝ) := by
    unfold iScale; norm_num
  have hdiv : Real.exp (-(7 / 20000 : ℝ) * (35265 : ℝ)) / (1 - Real.exp (-(7 / 20000 : ℝ))) ≤
      ((4361258045000 : ℝ) / (iScale : ℝ)) / (1 - (999650061243000000 : ℝ) / (iScale : ℝ)) :=
    div_le_div₀ (by unfold iScale; norm_num) htail_r hden_pos (by linarith only [hstep_r])
  refine h1.trans ((mul_le_mul_of_nonneg_left hdiv
    (div_nonneg (mul_nonneg trialMesh_pos.le (sq_nonneg _)) cNorm_pos.le)).trans ?_)
  unfold trialMesh trialProfileValue trialProfile trialCellMidpoint cNorm iScale
  norm_num

end TrialJCertCommon

end PrimeGap186
