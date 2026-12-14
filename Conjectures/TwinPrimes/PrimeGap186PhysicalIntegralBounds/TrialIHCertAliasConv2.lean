import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertAliasConv1

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertAliasConv2

lemma blockConv_sum_le (C : ℕ) (hC : 46580 ≤ C) (B : List ℕ)
    (hBlen : B.length ≤ 40) (hBe : ∀ e ∈ B, 2 ≤ e ∧ e ≤ 12) :
    ∑ n ∈ Finset.range (40 * 98264 + 1), blockConv 40 (truncSeq 98264 (normWeight C)) B n ≤
      if B = [] then 327 / 100 else 191 / 100 := by
  have hgen := blockGenPoly_eq_genPoly_blockConv C B hBlen 1
  have hre : (∑ n ∈ Finset.range (40 * 98264 + 1),
      blockConv 40 (truncSeq 98264 (normWeight C)) B n : ℝ) =
      (blockGenPoly C B 1).re := by
    rw [hgen]; unfold genPoly
    simp only [one_pow, mul_one, Complex.re_sum, Complex.ofReal_re]
  rw [hre]
  have hnorm : (blockGenPoly C B 1).re ≤ ‖blockGenPoly C B 1‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
  refine hnorm.trans ?_
  unfold blockGenPoly
  rw [norm_mul, norm_pow]
  have hP0_1 : ‖shellGenPoly C 0 1‖ ≤ 103 / 100 := by
    unfold shellGenPoly genPoly
    have h1 : ‖∑ j ∈ Finset.range 98264, ((normWeight C j * (trialCellMidpoint j : ℝ) ^ 0 : ℝ) : ℂ) * 1 ^ j‖ ≤
        ∑ j ∈ Finset.range 98264, normWeight C j := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
      simp only [pow_zero, mul_one, one_pow, Complex.norm_real, Real.norm_of_nonneg (normWeight_nonneg C j)]
      exact le_refl _
    exact h1.trans (p0_at_one_le C hC)
  have hPe_1 : ∀ e, 2 ≤ e → e ≤ 12 → ‖shellGenPoly C e 1‖ ≤ 6 / 10 := by
    intro e he2 he12
    unfold shellGenPoly genPoly
    have h1 : ‖∑ j ∈ Finset.range 98264, ((normWeight C j * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) * 1 ^ j‖ ≤
        ∑ j ∈ Finset.range 98264, normWeight C j * (trialCellMidpoint j : ℝ) ^ e := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
      have hnn : 0 ≤ normWeight C j * (trialCellMidpoint j : ℝ) ^ e :=
        mul_nonneg (normWeight_nonneg C j) (pow_nonneg (by unfold trialCellMidpoint trialMesh; positivity) e)
      simp only [one_pow, mul_one, Complex.norm_real, Real.norm_of_nonneg hnn]
      exact le_refl _
    exact h1.trans (pe_at_one_le C e hC he2 he12)
  have hprod_le : ∀ L : List ℕ, (∀ e ∈ L, 2 ≤ e ∧ e ≤ 12) →
      ‖(L.map (fun e => shellGenPoly C e 1)).prod‖ ≤ (6 / 10 : ℝ) ^ L.length := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons e es ih =>
        intro hL
        simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
        have he := hL e (by simp)
        exact mul_le_mul (hPe_1 e he.1 he.2) (ih (fun x hx => hL x (by simp [hx])))
          (norm_nonneg _) (by norm_num)
  have hmain : ‖(B.map (fun e => shellGenPoly C e 1)).prod‖ * ‖shellGenPoly C 0 1‖ ^ (40 - B.length) ≤
      (6 / 10 : ℝ) ^ B.length * (103 / 100 : ℝ) ^ (40 - B.length) :=
    mul_le_mul (hprod_le B hBe) (pow_le_pow_left₀ (norm_nonneg _) hP0_1 _) (pow_nonneg (norm_nonneg _) _) (by positivity)
  refine hmain.trans ?_
  have hpnn : ∀ k : ℕ, (0 : ℝ) ≤ (103 / 100 : ℝ) ^ k := fun k => pow_nonneg (by norm_num) k
  have hp2 : (103 / 100 : ℝ) ^ 2 ≤ 10609 / 10000 := by norm_num
  have hp4 : (103 / 100 : ℝ) ^ 4 ≤ 11256 / 10000 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    exact (pow_le_pow_left₀ (hpnn 2) hp2 2).trans (by norm_num)
  have hp8 : (103 / 100 : ℝ) ^ 8 ≤ 12670 / 10000 := by
    rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul]
    exact (pow_le_pow_left₀ (hpnn 4) hp4 2).trans (by norm_num)
  have hp16 : (103 / 100 : ℝ) ^ 16 ≤ 16053 / 10000 := by
    rw [show (16 : ℕ) = 8 * 2 by decide, pow_mul]
    exact (pow_le_pow_left₀ (hpnn 8) hp8 2).trans (by norm_num)
  have hp32 : (103 / 100 : ℝ) ^ 32 ≤ 25770 / 10000 := by
    rw [show (32 : ℕ) = 16 * 2 by decide, pow_mul]
    exact (pow_le_pow_left₀ (hpnn 16) hp16 2).trans (by norm_num)
  have hp40 : (103 / 100 : ℝ) ^ 40 ≤ 327 / 100 := by
    rw [show (40 : ℕ) = 32 + 8 by decide, pow_add]
    exact (mul_le_mul hp32 hp8 (hpnn 8) (by norm_num)).trans (by norm_num)
  have hp39 : (103 / 100 : ℝ) ^ 39 ≤ 317 / 100 := by
    have h6 : (103 / 100 : ℝ) ^ 6 ≤ 11942 / 10000 := by
      rw [show (6 : ℕ) = 4 + 2 by decide, pow_add]
      exact (mul_le_mul hp4 hp2 (hpnn 2) (by norm_num)).trans (by norm_num)
    have h7 : (103 / 100 : ℝ) ^ 7 ≤ 12301 / 10000 := by
      rw [show (7 : ℕ) = 6 + 1 by decide, pow_add, pow_one]
      exact (mul_le_mul_of_nonneg_right h6 (by norm_num)).trans (by norm_num)
    rw [show (39 : ℕ) = 32 + 7 by decide, pow_add]
    exact (mul_le_mul hp32 h7 (hpnn 7) (by norm_num)).trans (by norm_num)
  cases B with
  | nil =>
      simp only [List.length_nil, pow_zero, one_mul, Nat.sub_zero, ↓reduceIte]
      exact hp40
  | cons e es =>
      simp only [List.cons_ne_nil, ↓reduceIte, List.length_cons]
      have h1 : (6 / 10 : ℝ) ^ (es.length + 1) ≤ (6 / 10 : ℝ) := by
        rw [pow_succ']
        have hle1 : (6 / 10 : ℝ) ^ es.length ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        exact (mul_le_mul_of_nonneg_left hle1 (by norm_num)).trans_eq (mul_one _)
      have h2 : (103 / 100 : ℝ) ^ (40 - (es.length + 1)) ≤ (103 / 100 : ℝ) ^ 39 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (6 / 10 : ℝ) ^ (es.length + 1) * (103 / 100 : ℝ) ^ (40 - (es.length + 1)) ≤
          (6 / 10 : ℝ) * (103 / 100 : ℝ) ^ 39 :=
        mul_le_mul h1 h2 (hpnn _) (by norm_num)
      exact h3.trans ((mul_le_mul_of_nonneg_left hp39 (by norm_num)).trans (by norm_num))



end TrialIHCertAliasConv2

end PrimeGap186
