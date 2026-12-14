import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertMidP0
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHEngine

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertAlias

/-!
### Section 1: Bounds on `P_0(1)` and `P_e(1)` (`2 ≤ e ≤ 12`)
-/

private lemma normWeight_le_at_cut (C j : ℕ) (U : ℝ)
    (h : ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2 ≤ U) :
    normWeight C j ≤ U := by
  unfold normWeight
  have hrho : rhoBar C j ≤ 1 := rhoBar_le_one C j
  have hmesh : 0 ≤ (trialMesh : ℝ) / (cNorm : ℝ) := by unfold trialMesh cNorm; positivity
  have htp : (0 : ℝ) ≤ (trialProfileValue j : ℝ) ^ 2 := sq_nonneg _
  have hrew : (trialMesh : ℝ) * rhoBar C j * (trialProfileValue j : ℝ) ^ 2 / (cNorm : ℝ) =
      rhoBar C j * (((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2) := by ring
  rw [hrew]
  have h1 : rhoBar C j * (((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2) ≤
      1 * (((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right hrho (mul_nonneg hmesh htp)
  rw [one_mul] at h1
  exact h1.trans h

private lemma normWeight_cuts_ub (C : ℕ) :
    normWeight C 16384 ≤ 88 / 10000000 ∧
    normWeight C 25000 ≤ 76 / 10000000 ∧
    normWeight C 40000 ≤ 68 / 10000000 ∧
    normWeight C 60000 ≤ 63 / 10000000 := by
  refine ⟨
    normWeight_le_at_cut C 16384 _ (by rw [← trialProfile_midpoint]; unfold trialProfile trialCellMidpoint trialMesh cNorm; norm_num),
    normWeight_le_at_cut C 25000 _ (by rw [← trialProfile_midpoint]; unfold trialProfile trialCellMidpoint trialMesh cNorm; norm_num),
    normWeight_le_at_cut C 40000 _ (by rw [← trialProfile_midpoint]; unfold trialProfile trialCellMidpoint trialMesh cNorm; norm_num),
    normWeight_le_at_cut C 60000 _ (by rw [← trialProfile_midpoint]; unfold trialProfile trialCellMidpoint trialMesh cNorm; norm_num)⟩

private lemma midpoint_mono {j1 j2 : ℕ} (h : j1 ≤ j2) :
    (trialCellMidpoint j1 : ℝ) ≤ (trialCellMidpoint j2 : ℝ) := by
  unfold trialCellMidpoint
  have hj : (j1 : ℝ) + (1 : ℝ) / 2 ≤ (j2 : ℝ) + (1 : ℝ) / 2 := by
    have : (j1 : ℝ) ≤ (j2 : ℝ) := by exact_mod_cast h
    linarith
  have hm : (0 : ℝ) ≤ (trialMesh : ℝ) := by unfold trialMesh; positivity
  push_cast
  exact mul_le_mul_of_nonneg_right hj hm

private lemma midpoint_cuts_ub :
    (trialCellMidpoint 16383 : ℝ) ≤ 18 / 100 ∧
    (trialCellMidpoint 24999 : ℝ) ≤ 27 / 100 ∧
    (trialCellMidpoint 39999 : ℝ) ≤ 43 / 100 ∧
    (trialCellMidpoint 59999 : ℝ) ≤ 64 / 100 ∧
    (trialCellMidpoint 98263 : ℝ) ≤ 105 / 100 := by
  unfold trialCellMidpoint trialMesh; norm_num

private lemma p0_at_one_le (C : ℕ) (hC : 46580 ≤ C) :
    ∑ j ∈ Finset.range 98264, normWeight C j ≤ 103 / 100 := by
  have hC0 : 0 < C := by omega
  have hsplit : ∑ j ∈ Finset.range 98264, normWeight C j =
      (∑ j ∈ Finset.range 16384, normWeight C j) +
      (∑ j ∈ Finset.Ico 16384 25000, normWeight C j) +
      (∑ j ∈ Finset.Ico 25000 40000, normWeight C j) +
      (∑ j ∈ Finset.Ico 40000 60000, normWeight C j) +
      (∑ j ∈ Finset.Ico 60000 98264, normWeight C j) := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive _ (by decide : 0 ≤ 60000) (by decide : 60000 ≤ 98264),
      ← Finset.sum_Ico_consecutive _ (by decide : 0 ≤ 40000) (by decide : 40000 ≤ 60000),
      ← Finset.sum_Ico_consecutive _ (by decide : 0 ≤ 25000) (by decide : 25000 ≤ 40000),
      ← Finset.sum_Ico_consecutive _ (by decide : 0 ≤ 16384) (by decide : 16384 ≤ 25000)]
  rw [hsplit]
  have h0 := sum_normWeight_16384_le C hC
  have hc := normWeight_cuts_ub C
  have hpiece : ∀ a b (U : ℝ), normWeight C a ≤ U →
      ∑ j ∈ Finset.Ico a b, normWeight C j ≤ ((b - a : ℕ) : ℝ) * U := by
    intro a b U hU
    have h : ∑ j ∈ Finset.Ico a b, normWeight C j ≤ ∑ _j ∈ Finset.Ico a b, U :=
      Finset.sum_le_sum (fun j hj => (normWeight_antitone hC0 (Finset.mem_Ico.mp hj).1).trans hU)
    simpa only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] using h
  have h1 := hpiece 16384 25000 _ hc.1
  have h2 := hpiece 25000 40000 _ hc.2.1
  have h3 := hpiece 40000 60000 _ hc.2.2.1
  have h4 := hpiece 60000 98264 _ hc.2.2.2
  norm_num at h1 h2 h3 h4
  linarith

private lemma pe_at_one_le (C e : ℕ) (hC : 46580 ≤ C) (he2 : 2 ≤ e) (he12 : e ≤ 12) :
    ∑ j ∈ Finset.range 98264, normWeight C j * (trialCellMidpoint j : ℝ) ^ e ≤ 6 / 10 := by
  have hC0 : 0 < C := by omega
  have hmc := midpoint_cuts_ub
  have hpow : ∀ j ∈ Finset.range 98264,
      (trialCellMidpoint j : ℝ) ^ e ≤ (trialCellMidpoint j : ℝ) ^ 2 * (105 / 100 : ℝ) ^ 10 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have ht0 : 0 ≤ (trialCellMidpoint j : ℝ) := by unfold trialCellMidpoint trialMesh; positivity
    have ht1 : (trialCellMidpoint j : ℝ) ≤ 105 / 100 := (midpoint_mono (by omega : j ≤ 98263)).trans hmc.2.2.2.2
    have heq : e = 2 + (e - 2) := by omega
    rw [heq, pow_add]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    calc (trialCellMidpoint j : ℝ) ^ (e - 2)
        ≤ (105 / 100 : ℝ) ^ (e - 2) := pow_le_pow_left₀ ht0 ht1 (e - 2)
      _ ≤ (105 / 100 : ℝ) ^ 10 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hred : ∑ j ∈ Finset.range 98264, normWeight C j * (trialCellMidpoint j : ℝ) ^ e ≤
      (105 / 100 : ℝ) ^ 10 * ∑ j ∈ Finset.range 98264, normWeight C j * (trialCellMidpoint j : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hmul := mul_le_mul_of_nonneg_left (hpow j hj) (normWeight_nonneg C j)
    refine hmul.trans_eq ?_
    ring
  have h2_le : ∑ j ∈ Finset.range 98264, normWeight C j * (trialCellMidpoint j : ℝ) ^ 2 ≤ 365 / 1000 := by
    have hsplit : ∑ j ∈ Finset.range 98264, normWeight C j * (trialCellMidpoint j : ℝ) ^ 2 =
        (∑ j ∈ Finset.range 16384, normWeight C j * (trialCellMidpoint j : ℝ) ^ 2) +
        (∑ j ∈ Finset.Ico 16384 25000, normWeight C j * (trialCellMidpoint j : ℝ) ^ 2) +
        (∑ j ∈ Finset.Ico 25000 40000, normWeight C j * (trialCellMidpoint j : ℝ) ^ 2) +
        (∑ j ∈ Finset.Ico 40000 60000, normWeight C j * (trialCellMidpoint j : ℝ) ^ 2) +
        (∑ j ∈ Finset.Ico 60000 98264, normWeight C j * (trialCellMidpoint j : ℝ) ^ 2) := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
        ← Finset.sum_Ico_consecutive _ (by decide : 0 ≤ 60000) (by decide : 60000 ≤ 98264),
        ← Finset.sum_Ico_consecutive _ (by decide : 0 ≤ 40000) (by decide : 40000 ≤ 60000),
        ← Finset.sum_Ico_consecutive _ (by decide : 0 ≤ 25000) (by decide : 25000 ≤ 40000),
        ← Finset.sum_Ico_consecutive _ (by decide : 0 ≤ 16384) (by decide : 16384 ≤ 25000)]
    rw [hsplit]
    have h0 : ∑ j ∈ Finset.range 16384, normWeight C j * (trialCellMidpoint j : ℝ) ^ 2 ≤
        (4625 / 10000 : ℝ) * (18 / 100 : ℝ) ^ 2 := by
      have ha : ∑ j ∈ Finset.range 16384, normWeight C j * (trialCellMidpoint j : ℝ) ^ 2 ≤
          ∑ j ∈ Finset.range 16384, normWeight C j * (18 / 100 : ℝ) ^ 2 := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        rw [Finset.mem_range] at hj
        have ht0 : 0 ≤ (trialCellMidpoint j : ℝ) := by unfold trialCellMidpoint trialMesh; positivity
        have ht1 : (trialCellMidpoint j : ℝ) ≤ 18 / 100 := (midpoint_mono (by omega : j ≤ 16383)).trans hmc.1
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht1 2) (normWeight_nonneg C j)
      rw [← Finset.sum_mul] at ha
      exact ha.trans (mul_le_mul_of_nonneg_right (sum_normWeight_16384_le C hC) (by positivity))
    have hc := normWeight_cuts_ub C
    have hpiece : ∀ a b (U T : ℝ), a < b → normWeight C a ≤ U → (trialCellMidpoint (b - 1) : ℝ) ≤ T →
        ∑ j ∈ Finset.Ico a b, normWeight C j * (trialCellMidpoint j : ℝ) ^ 2 ≤
          ((b - a : ℕ) : ℝ) * (U * T ^ 2) := by
      intro a b U T hab hU hT
      have h : ∑ j ∈ Finset.Ico a b, normWeight C j * (trialCellMidpoint j : ℝ) ^ 2 ≤
          ∑ _j ∈ Finset.Ico a b, U * T ^ 2 :=
        Finset.sum_le_sum (fun j hj => by
          rw [Finset.mem_Ico] at hj
          have ht0 : 0 ≤ (trialCellMidpoint j : ℝ) := by unfold trialCellMidpoint trialMesh; positivity
          have ht1 : (trialCellMidpoint j : ℝ) ≤ T := (midpoint_mono (by omega : j ≤ b - 1)).trans hT
          exact mul_le_mul ((normWeight_antitone hC0 hj.1).trans hU) (pow_le_pow_left₀ ht0 ht1 2)
            (sq_nonneg _) ((normWeight_nonneg C a).trans hU))
      simpa only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] using h
    have h1 := hpiece 16384 25000 _ _ (by decide) hc.1 hmc.2.1
    have h2 := hpiece 25000 40000 _ _ (by decide) hc.2.1 hmc.2.2.1
    have h3 := hpiece 40000 60000 _ _ (by decide) hc.2.2.1 hmc.2.2.2.1
    have h4 := hpiece 60000 98264 _ _ (by decide) hc.2.2.2 hmc.2.2.2.2
    norm_num at h0 h1 h2 h3 h4
    linarith
  have h10 : (105 / 100 : ℝ) ^ 10 * (365 / 1000 : ℝ) ≤ 6 / 10 := by
    have p2 : (105 / 100 : ℝ) ^ 2 ≤ 11025 / 10000 := by norm_num
    have p4 : (105 / 100 : ℝ) ^ 4 ≤ 12156 / 10000 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
      exact (pow_le_pow_left₀ (by positivity) p2 2).trans (by norm_num)
    have p8 : (105 / 100 : ℝ) ^ 8 ≤ 14777 / 10000 := by
      rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul]
      exact (pow_le_pow_left₀ (by positivity) p4 2).trans (by norm_num)
    have p10 : (105 / 100 : ℝ) ^ 10 ≤ 1630 / 1000 := by
      rw [show (10 : ℕ) = 8 + 2 by decide, pow_add]
      exact (mul_le_mul p8 p2 (by positivity) (by positivity)).trans (by norm_num)
    exact (mul_le_mul_of_nonneg_right p10 (by norm_num)).trans (by norm_num)
  exact hred.trans ((mul_le_mul_of_nonneg_left h2_le (by positivity)).trans h10)

private lemma blockConv_sum_le (C : ℕ) (hC : 46580 ≤ C) (B : List ℕ)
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
  have hp2 : (103 / 100 : ℝ) ^ 2 ≤ 10609 / 10000 := by norm_num
  have hp4 : (103 / 100 : ℝ) ^ 4 ≤ 11256 / 10000 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hp2 2).trans (by norm_num)
  have hp8 : (103 / 100 : ℝ) ^ 8 ≤ 12670 / 10000 := by
    rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hp4 2).trans (by norm_num)
  have hp16 : (103 / 100 : ℝ) ^ 16 ≤ 16053 / 10000 := by
    rw [show (16 : ℕ) = 8 * 2 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hp8 2).trans (by norm_num)
  have hp32 : (103 / 100 : ℝ) ^ 32 ≤ 25770 / 10000 := by
    rw [show (32 : ℕ) = 16 * 2 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hp16 2).trans (by norm_num)
  have hp40 : (103 / 100 : ℝ) ^ 40 ≤ 327 / 100 := by
    rw [show (40 : ℕ) = 32 + 8 by decide, pow_add]
    exact (mul_le_mul hp32 hp8 (by positivity) (by positivity)).trans (by norm_num)
  have hp39 : (103 / 100 : ℝ) ^ 39 ≤ 317 / 100 := by
    have h6 : (103 / 100 : ℝ) ^ 6 ≤ 11942 / 10000 := by
      rw [show (6 : ℕ) = 4 + 2 by decide, pow_add]
      exact (mul_le_mul hp4 hp2 (by positivity) (by positivity)).trans (by norm_num)
    have h7 : (103 / 100 : ℝ) ^ 7 ≤ 12301 / 10000 := by
      rw [show (7 : ℕ) = 6 + 1 by decide, pow_add, pow_one]
      exact (mul_le_mul_of_nonneg_right h6 (by norm_num)).trans (by norm_num)
    rw [show (39 : ℕ) = 32 + 7 by decide, pow_add]
    exact (mul_le_mul hp32 h7 (by positivity) (by positivity)).trans (by norm_num)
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
        mul_le_mul h1 h2 (by positivity) (by norm_num)
      exact h3.trans ((mul_le_mul_of_nonneg_left hp39 (by norm_num)).trans (by norm_num))

/-!
### Section 2: `expandFromNat` Weight Sum and Support Properties
-/

private lemma expandFromNat_sum_fst (d : ℕ) :
    ∀ (L blocks : List ℕ), blocks.length ≤ d →
      ((expandFromNat d blocks L).map Prod.fst).sum = d ^ L.length
  | [], blocks, _ => by simp [expandFromNat]
  | e :: rest, blocks, hbd => by
      simp only [expandFromNat, List.map_append, List.sum_append, List.length_cons, pow_succ']
      have hflat : ∀ (idxs : List (Fin blocks.length)),
          ((idxs.flatMap (fun idx =>
            expandFromNat d (blocks.set idx.val (blocks.get idx + e)) rest)).map Prod.fst).sum =
          idxs.length * d ^ rest.length := by
        intro idxs
        induction idxs with
        | nil => simp
        | cons idx tl iht =>
            simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons, iht]
            have hset : (blocks.set idx.val (blocks.get idx + e)).length ≤ d := by
              rw [List.length_set]; exact hbd
            rw [expandFromNat_sum_fst d rest _ hset]
            ring
      have h2 := hflat (List.finRange blocks.length)
      rw [List.length_finRange] at h2
      rw [h2]
      by_cases hlt : blocks.length < d
      · simp only [hlt, ↓reduceIte, List.map_map]
        have hmul : ((expandFromNat d (e :: blocks) rest).map (Prod.fst ∘ fun p => ((d - blocks.length) * p.1, p.2))).sum =
            (d - blocks.length) * ((expandFromNat d (e :: blocks) rest).map Prod.fst).sum := by
          have hgen : ∀ (P : List (ℕ × List ℕ)) (c : ℕ),
              (P.map (fun p => c * p.1)).sum = c * (P.map Prod.fst).sum := by
            intro P c; induction P with | nil => simp | cons x xs ih => simp [ih, mul_add]
          exact hgen _ (d - blocks.length)
        rw [hmul, expandFromNat_sum_fst d rest (e :: blocks) (by simp; omega)]
        have : (d - blocks.length) * d ^ rest.length + blocks.length * d ^ rest.length =
            (d - blocks.length + blocks.length) * d ^ rest.length := by ring
        rw [this, Nat.sub_add_cancel hbd]
      · simp only [hlt, ↓reduceIte, List.map_nil, List.sum_nil, zero_add]
        have heq : blocks.length = d := by omega
        rw [heq]

private lemma expandFromNat_mem_props (d : ℕ) :
    ∀ (L blocks : List ℕ),
      (∀ x ∈ blocks, 2 ≤ x) → (∀ x ∈ L, 2 ≤ x) →
      ∀ p ∈ expandFromNat d blocks L,
        (∀ x ∈ p.2, 2 ≤ x) ∧ p.2.sum = blocks.sum + L.sum ∧
        (blocks ≠ [] ∨ L ≠ [] → p.2 ≠ [])
  | [], blocks, hb, _, p, hp => by
      simp only [expandFromNat, List.mem_singleton] at hp
      subst hp
      exact ⟨hb, by simp, fun h => by rcases h with h | h; exact h; exact absurd rfl h⟩
  | e :: rest, blocks, hb, hL, p, hp => by
      simp only [expandFromNat, List.mem_append] at hp
      have he2 : 2 ≤ e := hL e (by simp)
      have hrest2 : ∀ x ∈ rest, 2 ≤ x := fun x hx => hL x (by simp [hx])
      rcases hp with hp1 | hp2
      · split_ifs at hp1 with hlt
        · rw [List.mem_map] at hp1
          rcases hp1 with ⟨q, hq, rfl⟩
          have hb' : ∀ x ∈ e :: blocks, 2 ≤ x := by
            intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact he2; exact hb x hx
          have ih := expandFromNat_mem_props d rest (e :: blocks) hb' hrest2 q hq
          refine ⟨ih.1, ?_, fun _ => ih.2.2 (Or.inl (List.cons_ne_nil _ _))⟩
          simp only [List.sum_cons] at ih ⊢; omega
        · simp at hp1
      · rw [List.mem_flatMap] at hp2
        rcases hp2 with ⟨idx, _, hq⟩
        have hb' : ∀ x ∈ blocks.set idx.val (blocks.get idx + e), 2 ≤ x := by
          intro x hx
          rw [List.mem_iff_getElem] at hx
          rcases hx with ⟨i, hi, rfl⟩
          rw [List.length_set] at hi
          by_cases heq : i = idx.val
          · subst heq; rw [List.getElem_set_self]; omega
          · rw [List.getElem_set_ne (Ne.symm heq)]
            exact hb _ (List.getElem_mem _)
        have hsum_set : (blocks.set idx.val (blocks.get idx + e)).sum = blocks.sum + e := by
          have hgen : ∀ (xs : List ℕ) (i : ℕ) (hi : i < xs.length),
              (xs.set i (xs[i] + e)).sum = xs.sum + e := by
            intro xs
            induction xs with
            | nil => intro i hi; simp at hi
            | cons a tl ihx =>
                intro i hi
                cases i with
                | zero => simp [List.set, List.sum_cons]; omega
                | succ k =>
                    simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
                    have := ihx k (by simp at hi; omega)
                    omega
          simpa using hgen blocks idx.val idx.isLt
        have hne_set : blocks.set idx.val (blocks.get idx + e) ≠ [] := by
          intro hnil
          have hlen := congrArg List.length hnil
          simp only [List.length_set, List.length_nil] at hlen
          have hlt := idx.isLt
          omega
        have ih := expandFromNat_mem_props d rest _ hb' hrest2 p hq
        refine ⟨ih.1, ?_, fun _ => ih.2.2 (Or.inl hne_set)⟩
        rw [ih.2.1, hsum_set]; simp only [List.sum_cons]; omega

/-!
### Section 3: Piecewise Radial Bound and 3-Shell Aliasing
-/

private def aliasPieces0 : List (ℕ × ℕ × ℕ × ℕ) :=
[
  (0, 8000, 900, 7),
  (8000, 16000, 815, 48),
  (16000, 24000, 730, 349),
  (24000, 32000, 645, 2578),
  (32000, 40000, 560, 19046),
  (40000, 48000, 475, 140729),
  (48000, 56000, 390, 1039850),
  (56000, 64000, 305, 7683507),
  (64000, 72000, 220, 56773859),
  (72000, 80000, 135, 419505227),
  (80000, 89197, 50, 4350344504)
]

private def aliasPieces1 : List (ℕ × ℕ × ℕ × ℕ) :=
[
  (89197, 95599, 117, 19126903941)
]

private def aliasPieces2 : List (ℕ × ℕ × ℕ × ℕ) :=
[
  (95599, 98264, 145, 22690585669)
]

private def aliasAllPieces : List (ℕ × ℕ × ℕ × ℕ) :=
  aliasPieces0 ++ aliasPieces1 ++ aliasPieces2

private def trialCoeffAbs : ℕ → ℕ → ℕ
  | 0, 0 => 10000000000
  | 0, 1 => 264598476112
  | 0, 2 => 834262268474
  | 0, 3 => 3540575351215
  | 0, 4 => 5377491111325
  | 0, 5 => 116705356572254
  | 0, 6 => 121730820431102
  | 1, 0 => 71070047507
  | 1, 1 => 7222861788586
  | 1, 2 => 48747932657986
  | 1, 3 => 290976672545723
  | 1, 4 => 1136422724027134
  | 1, 5 => 2058910631434711
  | 1, 6 => 1375878942948547
  | 2, 0 => 6457252424873
  | 2, 1 => 61201446212885
  | 2, 2 => 28811649792090
  | 2, 3 => 2058803084231281
  | 2, 4 => 9970156747759406
  | 2, 5 => 38278849934023144
  | 2, 6 => 34806920812932737
  | 3, 0 => 16779263512274
  | 3, 1 => 128033707910825
  | 3, 2 => 169290603857215
  | 3, 3 => 7359669931312727
  | 3, 4 => 35090795379920588
  | 3, 5 => 120997133235510923
  | 3, 6 => 141527585901304670
  | 4, 0 => 28114161526671
  | 4, 1 => 276375633435566
  | 4, 2 => 690482702304933
  | 4, 3 => 15120456749385986
  | 4, 4 => 47650276584638031
  | 4, 5 => 372137534144492224
  | 4, 6 => 2191913505882230103
  | 5, 0 => 21150553032771
  | 5, 1 => 379875924448266
  | 5, 2 => 929062247569514
  | 5, 3 => 13967219843969236
  | 5, 4 => 168416050564605519
  | 5, 5 => 248058724714138769
  | 5, 6 => 4161797957833172083
  | 6, 0 => 19004216224617
  | 6, 1 => 136674974139652
  | 6, 2 => 183344485344333
  | 6, 3 => 1114879023072977
  | 6, 4 => 1119583327002910
  | 6, 5 => 47568062965320963
  | 6, 6 => 2537631525616777
  | 7, 0 => 31171802814567
  | 7, 1 => 97428388152051
  | 7, 2 => 526635309233054
  | 7, 3 => 1222047580792220
  | 7, 4 => 15846796161434448
  | 7, 5 => 165623953461271580
  | 7, 6 => 2358019996221938729
  | 8, 0 => 53602626608739
  | 8, 1 => 329397902441121
  | 8, 2 => 1613505134333316
  | 8, 3 => 13893066541430270
  | 8, 4 => 126262434123562668
  | 8, 5 => 239934302929501943
  | 8, 6 => 1506861482386002243
  | 9, 0 => 27653330903418
  | 9, 1 => 290549334488305
  | 9, 2 => 1847330641348475
  | 9, 3 => 28351866831729468
  | 9, 4 => 61505472221886320
  | 9, 5 => 424266003419714347
  | 9, 6 => 2585236507449911535
  | 10, 0 => 12374547113901
  | 10, 1 => 244168600145684
  | 10, 2 => 1603694896120437
  | 10, 3 => 21603130476787649
  | 10, 4 => 30285492734943698
  | 10, 5 => 381987976419637874
  | 10, 6 => 3605516061450295448
  | _, _ => 0

private lemma trialCoeffAbs_eq (s : Fin 11) (d : Fin 7) :
    (trialCoefficientInteger s d).natAbs = trialCoeffAbs s.val d.val := by
  revert s d; decide +kernel

private def angLen : ℕ → ℕ
  | 0 => 0
  | 1 | 2 | 3 | 4 | 5 => 1
  | 6 | 7 | 8 | 9 => 2
  | 10 => 3
  | _ => 0

private lemma angLen_eq (s : Fin 11) :
    (trialAngularList s).length = angLen s.val := by
  fin_cases s <;> decide

/-- Pure-`Nat` radial upper bound (no `Matrix.vecCons`, `match`, or `List.finRange`). -/
private def radUbNat (s um : ℕ) : ℕ :=
  ([0, 1, 2, 3, 4, 5, 6].map (fun d => trialCoeffAbs s d * um ^ d * 1000 ^ (6 - d))).sum

private def radUbInt (s : Fin 11) (um : ℕ) : ℕ := radUbNat s.val um

/-- Factored per-piece aliasing total (pure `Nat`, 22x fewer `radUbNat` calls). -/
private def aliasPieceTot (pc : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  let um := pc.2.2.1
  let ed := pc.2.2.2
  let sAll := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (fun s => radUbNat s um * 40 ^ angLen s)).sum
  let r0 := radUbNat 0 um
  4001 * ed * (191 * sAll * sAll + 136 * r0 * r0)

private def aliasTotInt : ℕ :=
  (aliasAllPieces.map aliasPieceTot).sum

private lemma aliasPieceTot_0_eq :
    aliasPieceTot (0, 8000, 900, 7) = 114338966717114189242568169992518465310800355717201146872078864996000000000000000000000000 := by
  decide +kernel

private lemma aliasPieceTot_1_eq :
    aliasPieceTot (8000, 16000, 815, 48) = 246110649903762142221258156407970375714339747924055813342223337747403539869197828125000000 := by
  decide +kernel

private lemma aliasPieceTot_2_eq :
    aliasPieceTot (16000, 24000, 730, 349) = 497103303938118608230424039696638504967534373427081445541923956621462338741132000000000000 := by
  decide +kernel

private lemma aliasPieceTot_3_eq :
    aliasPieceTot (24000, 32000, 645, 2578) = 877833160483070007055110407416834572313725666556607903190663517746375573585182466796875000 := by
  decide +kernel

private lemma aliasPieceTot_4_eq :
    aliasPieceTot (32000, 40000, 560, 19046) = 1284105960492310432715761456357036071029408430582221830420744298161210285621248000000000000 := by
  decide +kernel

private lemma aliasPieceTot_5_eq :
    aliasPieceTot (40000, 48000, 475, 140729) = 1475030521619259454797478086548295977666782181198911146878907166605301280736923217773437500 := by
  decide +kernel

private lemma aliasPieceTot_6_eq :
    aliasPieceTot (48000, 56000, 390, 1039850) = 1233722003175508805642229423032464302511350062374703401069986329677242415939800000000000000 := by
  decide +kernel

private lemma aliasPieceTot_7_eq :
    aliasPieceTot (56000, 64000, 305, 7683507) = 678606137822360921877167842699478970500960808739759755118664618269650394857157098632812500 := by
  decide +kernel

private lemma aliasPieceTot_8_eq :
    aliasPieceTot (64000, 72000, 220, 56773859) = 222281976742482629786605386920679551213454599553670417366657273074088366129152000000000000 := by
  decide +kernel

private lemma aliasPieceTot_9_eq :
    aliasPieceTot (72000, 80000, 135, 419505227) = 48154612363530482556225880289604922419909092517379961790075471109897378705177450195312500 := by
  decide +kernel

private lemma aliasPieceTot_10_eq :
    aliasPieceTot (80000, 89197, 50, 4350344504) = 18172757416404675416965272558577990958265704744500559805716693564695312500000000000000000 := by
  decide +kernel

private lemma aliasPieceTot_11_eq :
    aliasPieceTot (89197, 95599, 117, 19126903941) = 1040932612465059130681618590190905972659528799990599875514526589411448108232472916530749708 := by
  decide +kernel

private lemma aliasPieceTot_12_eq :
    aliasPieceTot (95599, 98264, 145, 22690585669) = 3963865292664798647593688092592825730876247972495119213786963679437536208772519221679687500 := by
  decide +kernel

private lemma aliasTotInt_ok : aliasTotInt * 122 ≤ 15 * 10 ^ 92 := by
  unfold aliasTotInt aliasAllPieces aliasPieces0 aliasPieces1 aliasPieces2
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rw [aliasPieceTot_0_eq, aliasPieceTot_1_eq, aliasPieceTot_2_eq, aliasPieceTot_3_eq,
    aliasPieceTot_4_eq, aliasPieceTot_5_eq, aliasPieceTot_6_eq, aliasPieceTot_7_eq,
    aliasPieceTot_8_eq, aliasPieceTot_9_eq, aliasPieceTot_10_eq, aliasPieceTot_11_eq,
    aliasPieceTot_12_eq]
  decide +kernel

private lemma exp_one_bounds :
    (27182818283 / 10 ^ 10 : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ (27182818286 / 10 ^ 10 : ℝ) := by
  exact ⟨by linarith [Real.exp_one_gt_d9, show (27182818283 / 10 ^ 10 : ℝ) = 2.7182818283 by norm_num],
    by linarith [Real.exp_one_lt_d9, show (27182818286 / 10 ^ 10 : ℝ) = 2.7182818286 by norm_num]⟩

private lemma exp_add_bounds {x y a1 b1 a2 b2 lo hi : ℝ}
    (hx : a1 ≤ Real.exp x ∧ Real.exp x ≤ b1) (hy : a2 ≤ Real.exp y ∧ Real.exp y ≤ b2)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hlo : lo ≤ a1 * a2) (hhi : b1 * b2 ≤ hi) :
    lo ≤ Real.exp (x + y) ∧ Real.exp (x + y) ≤ hi := by
  rw [Real.exp_add]
  exact ⟨hlo.trans (mul_le_mul hx.1 hy.1 ha2 (Real.exp_pos _).le),
    (mul_le_mul hx.2 hy.2 (Real.exp_pos _).le (ha1.trans (hx.1.trans hx.2))).trans hhi⟩

private lemma exp_2_bounds :
    (3694528049 / 500000000 : ℝ) ≤ Real.exp 2 ∧ Real.exp 2 ≤ (73890560997 / 10000000000 : ℝ) := by
  have h := exp_add_bounds exp_one_bounds exp_one_bounds (by norm_num) (by norm_num)
    (lo := 3694528049 / 500000000) (hi := 73890560997 / 10000000000) (by norm_num) (by norm_num)
  simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using h

private lemma exp_4_bounds :
    (54598150019 / 1000000000 : ℝ) ≤ Real.exp 4 ∧ Real.exp 4 ≤ (10919630009 / 200000000 : ℝ) := by
  have h := exp_add_bounds exp_2_bounds exp_2_bounds (by norm_num) (by norm_num)
    (lo := 54598150019 / 1000000000) (hi := 10919630009 / 200000000) (by norm_num) (by norm_num)
  simpa only [show (2 : ℝ) + 2 = 4 by norm_num] using h

private lemma exp_6_bounds :
    (40342879333 / 100000000 : ℝ) ≤ Real.exp 6 ∧ Real.exp 6 ≤ (40342879363 / 100000000 : ℝ) := by
  have h := exp_add_bounds exp_4_bounds exp_2_bounds (by norm_num) (by norm_num)
    (lo := 40342879333 / 100000000) (hi := 40342879363 / 100000000) (by norm_num) (by norm_num)
  simpa only [show (4 : ℝ) + 2 = 6 by norm_num] using h

private lemma exp_8_bounds :
    (14904789927 / 5000000 : ℝ) ≤ Real.exp 8 ∧ Real.exp 8 ≤ (7452394971 / 2500000 : ℝ) := by
  have h := exp_add_bounds exp_4_bounds exp_4_bounds (by norm_num) (by norm_num)
    (lo := 14904789927 / 5000000) (hi := 7452394971 / 2500000) (by norm_num) (by norm_num)
  simpa only [show (4 : ℝ) + 4 = 8 by norm_num] using h

private lemma exp_10_bounds :
    (22026465779 / 1000000 : ℝ) ≤ Real.exp 10 ∧ Real.exp 10 ≤ (1376654113 / 62500 : ℝ) := by
  have h := exp_add_bounds exp_8_bounds exp_2_bounds (by norm_num) (by norm_num)
    (lo := 22026465779 / 1000000) (hi := 1376654113 / 62500) (by norm_num) (by norm_num)
  simpa only [show (8 : ℝ) + 2 = 10 by norm_num] using h

private lemma exp_12_bounds :
    (2034434891 / 12500 : ℝ) ≤ Real.exp 12 ∧ Real.exp 12 ≤ (16275479153 / 100000 : ℝ) := by
  have h := exp_add_bounds exp_8_bounds exp_4_bounds (by norm_num) (by norm_num)
    (lo := 2034434891 / 12500) (hi := 16275479153 / 100000) (by norm_num) (by norm_num)
  simpa only [show (8 : ℝ) + 4 = 12 by norm_num] using h

private lemma exp_14_bounds :
    (1202604283 / 1000 : ℝ) ≤ Real.exp 14 ∧ Real.exp 14 ≤ (3006510713 / 2500 : ℝ) := by
  have h := exp_add_bounds exp_8_bounds exp_6_bounds (by norm_num) (by norm_num)
    (lo := 1202604283 / 1000) (hi := 3006510713 / 2500) (by norm_num) (by norm_num)
  simpa only [show (8 : ℝ) + 6 = 14 by norm_num] using h

private lemma exp_16_bounds :
    (888611051 / 100 : ℝ) ≤ Real.exp 16 ∧ Real.exp 16 ≤ (8886110529 / 1000 : ℝ) := by
  have h := exp_add_bounds exp_8_bounds exp_8_bounds (by norm_num) (by norm_num)
    (lo := 888611051 / 100) (hi := 8886110529 / 1000) (by norm_num) (by norm_num)
  simpa only [show (8 : ℝ) + 8 = 16 by norm_num] using h

private lemma exp_18_bounds :
    (1313199381 / 20 : ℝ) ≤ Real.exp 18 ∧ Real.exp 18 ≤ (6565996921 / 100 : ℝ) := by
  have h := exp_add_bounds exp_16_bounds exp_2_bounds (by norm_num) (by norm_num)
    (lo := 1313199381 / 20) (hi := 6565996921 / 100) (by norm_num) (by norm_num)
  simpa only [show (16 : ℝ) + 2 = 18 by norm_num] using h

private lemma exp_20_bounds :
    (48516519471 / 100 : ℝ) ≤ Real.exp 20 ∧ Real.exp 20 ≤ (24258259799 / 50 : ℝ) := by
  have h := exp_add_bounds exp_16_bounds exp_4_bounds (by norm_num) (by norm_num)
    (lo := 48516519471 / 100) (hi := 24258259799 / 50) (by norm_num) (by norm_num)
  simpa only [show (16 : ℝ) + 4 = 20 by norm_num] using h

private lemma exp_22_bounds :
    (89622821011 / 25 : ℝ) ≤ Real.exp 22 ∧ Real.exp 22 ≤ (179245642539 / 50 : ℝ) := by
  have h := exp_add_bounds exp_16_bounds exp_6_bounds (by norm_num) (by norm_num)
    (lo := 89622821011 / 25) (hi := 179245642539 / 50) (by norm_num) (by norm_num)
  simpa only [show (16 : ℝ) + 6 = 22 by norm_num] using h

private lemma exp_24_bounds :
    (2648912208393 / 100 : ℝ) ≤ Real.exp 24 ∧ Real.exp 24 ≤ (2648912216723 / 100 : ℝ) := by
  have h := exp_add_bounds exp_16_bounds exp_8_bounds (by norm_num) (by norm_num)
    (lo := 2648912208393 / 100) (hi := 2648912216723 / 100) (by norm_num) (by norm_num)
  simpa only [show (16 : ℝ) + 8 = 24 by norm_num] using h

private lemma exp_25_bounds :
    (1800122480209 / 25 : ℝ) ≤ Real.exp 25 ∧ Real.exp 25 ≤ (288019597771 / 4 : ℝ) := by
  have h := exp_add_bounds exp_24_bounds exp_one_bounds (by norm_num) (by norm_num)
    (lo := 1800122480209 / 25) (hi := 288019597771 / 4) (by norm_num) (by norm_num)
  simpa only [show (24 : ℝ) + 1 = 25 by norm_num] using h

private lemma exp_taylor8_bounds {x : ℝ} (hx : |x| ≤ 1) :
    (∑ m ∈ Finset.range 8, x ^ m / (Nat.factorial m : ℝ)) -
        |x| ^ 8 * ((9 : ℝ) / ((Nat.factorial 8 : ℝ) * 8)) ≤ Real.exp x ∧
      Real.exp x ≤ (∑ m ∈ Finset.range 8, x ^ m / (Nat.factorial m : ℝ)) +
        |x| ^ 8 * ((9 : ℝ) / ((Nat.factorial 8 : ℝ) * 8)) := by
  have hbd := Real.exp_bound hx (n := 8) (by decide)
  have h1 := (abs_le.mp hbd).1
  have h2 := (abs_le.mp hbd).2
  simp only [Nat.succ_eq_add_one] at h1 h2
  exact ⟨by linarith, by linarith⟩

private lemma exp_89197_bounds :
    (4835497854 : ℝ) ≤ Real.exp ((89197 : ℝ) / 4000) ∧
    Real.exp ((89197 : ℝ) / 4000) ≤ (4835498228 : ℝ) := by
  have hbd := exp_taylor8_bounds (x := (1197 / 4000 : ℝ)) (by norm_num)
  have hsum_lo : (13488467 / 10000000 : ℝ) ≤
      (∑ m ∈ Finset.range 8, (1197 / 4000 : ℝ) ^ m / (Nat.factorial m : ℝ)) -
        |(1197 / 4000 : ℝ)| ^ 8 * ((9 : ℝ) / ((Nat.factorial 8 : ℝ) * 8)) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  have hsum_hi :
      (∑ m ∈ Finset.range 8, (1197 / 4000 : ℝ) ^ m / (Nat.factorial m : ℝ)) +
        |(1197 / 4000 : ℝ)| ^ 8 * ((9 : ℝ) / ((Nat.factorial 8 : ℝ) * 8)) ≤
      (3372117 / 2500000 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  have h := exp_add_bounds exp_22_bounds ⟨hsum_lo.trans hbd.1, hbd.2.trans hsum_hi⟩
    (by norm_num) (by norm_num) (lo := 4835497854) (hi := 4835498228) (by norm_num) (by norm_num)
  simpa only [show (22 : ℝ) + 1197 / 4000 = (89197 : ℝ) / 4000 by norm_num] using h

private lemma exp_95599_bounds :
    (23962356515 : ℝ) ≤ Real.exp ((95599 : ℝ) / 4000) ∧
    Real.exp ((95599 : ℝ) / 4000) ≤ (23962359240 : ℝ) := by
  have hbd := exp_taylor8_bounds (x := (-401 / 4000 : ℝ)) (by norm_num)
  have hsum_lo : (282691 / 312500 : ℝ) ≤
      (∑ m ∈ Finset.range 8, (-401 / 4000 : ℝ) ^ m / (Nat.factorial m : ℝ)) -
        |(-401 / 4000 : ℝ)| ^ 8 * ((9 : ℝ) / ((Nat.factorial 8 : ℝ) * 8)) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  have hsum_hi :
      (∑ m ∈ Finset.range 8, (-401 / 4000 : ℝ) ^ m / (Nat.factorial m : ℝ)) +
        |(-401 / 4000 : ℝ)| ^ 8 * ((9 : ℝ) / ((Nat.factorial 8 : ℝ) * 8)) ≤
      (9046113 / 10000000 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  have h := exp_add_bounds exp_24_bounds ⟨hsum_lo.trans hbd.1, hbd.2.trans hsum_hi⟩
    (by norm_num) (by norm_num) (lo := 23962356515) (hi := 23962359240) (by norm_num) (by norm_num)
  simpa only [show (24 : ℝ) + (-401 / 4000) = (95599 : ℝ) / 4000 by norm_num] using h

private lemma exp_98264_hi :
    Real.exp ((98264 : ℝ) / 4000) ≤ (46652910413 : ℝ) := by
  have hbd := exp_taylor8_bounds (x := (-1736 / 4000 : ℝ)) (by norm_num)
  have hsum_hi :
      (∑ m ∈ Finset.range 8, (-1736 / 4000 : ℝ) ^ m / (Nat.factorial m : ℝ)) +
        |(-1736 / 4000 : ℝ)| ^ 8 * ((9 : ℝ) / ((Nat.factorial 8 : ℝ) * 8)) ≤
      (647913 / 1000000 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  have hsplit : (98264 : ℝ) / 4000 = 25 + (-1736 / 4000 : ℝ) := by norm_num
  rw [hsplit, Real.exp_add]
  exact (mul_le_mul exp_25_bounds.2 (hbd.2.trans hsum_hi) (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

private lemma aliasPiece_exp_diff_le (pc : ℕ × ℕ × ℕ × ℕ) (hpc : pc ∈ aliasAllPieces) :
    Real.exp ((pc.2.1 : ℝ) / 4000) - Real.exp ((pc.1 : ℝ) / 4000) ≤ (pc.2.2.2 : ℝ) := by
  simp only [aliasAllPieces, aliasPieces0, aliasPieces1, aliasPieces2,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hb : Real.exp ((8000 : ℝ) / 4000) ≤ 73890560997 / 10000000000 := by
      simpa only [show (8000 : ℝ) / 4000 = 2 by norm_num] using exp_2_bounds.2
    have ha : (1 : ℝ) ≤ Real.exp ((0 : ℝ) / 4000) := by
      simpa only [zero_div, Real.exp_zero] using le_refl (1 : ℝ)
    dsimp only; linarith
  · have hb : Real.exp ((16000 : ℝ) / 4000) ≤ 10919630009 / 200000000 := by
      simpa only [show (16000 : ℝ) / 4000 = 4 by norm_num] using exp_4_bounds.2
    have ha : 3694528049 / 500000000 ≤ Real.exp ((8000 : ℝ) / 4000) := by
      simpa only [show (8000 : ℝ) / 4000 = 2 by norm_num] using exp_2_bounds.1
    dsimp only; linarith
  · have hb : Real.exp ((24000 : ℝ) / 4000) ≤ 40342879363 / 100000000 := by
      simpa only [show (24000 : ℝ) / 4000 = 6 by norm_num] using exp_6_bounds.2
    have ha : 54598150019 / 1000000000 ≤ Real.exp ((16000 : ℝ) / 4000) := by
      simpa only [show (16000 : ℝ) / 4000 = 4 by norm_num] using exp_4_bounds.1
    dsimp only; linarith
  · have hb : Real.exp ((32000 : ℝ) / 4000) ≤ 7452394971 / 2500000 := by
      simpa only [show (32000 : ℝ) / 4000 = 8 by norm_num] using exp_8_bounds.2
    have ha : 40342879333 / 100000000 ≤ Real.exp ((24000 : ℝ) / 4000) := by
      simpa only [show (24000 : ℝ) / 4000 = 6 by norm_num] using exp_6_bounds.1
    dsimp only; linarith
  · have hb : Real.exp ((40000 : ℝ) / 4000) ≤ 1376654113 / 62500 := by
      simpa only [show (40000 : ℝ) / 4000 = 10 by norm_num] using exp_10_bounds.2
    have ha : 14904789927 / 5000000 ≤ Real.exp ((32000 : ℝ) / 4000) := by
      simpa only [show (32000 : ℝ) / 4000 = 8 by norm_num] using exp_8_bounds.1
    dsimp only; linarith
  · have hb : Real.exp ((48000 : ℝ) / 4000) ≤ 16275479153 / 100000 := by
      simpa only [show (48000 : ℝ) / 4000 = 12 by norm_num] using exp_12_bounds.2
    have ha : 22026465779 / 1000000 ≤ Real.exp ((40000 : ℝ) / 4000) := by
      simpa only [show (40000 : ℝ) / 4000 = 10 by norm_num] using exp_10_bounds.1
    dsimp only; linarith
  · have hb : Real.exp ((56000 : ℝ) / 4000) ≤ 3006510713 / 2500 := by
      simpa only [show (56000 : ℝ) / 4000 = 14 by norm_num] using exp_14_bounds.2
    have ha : 2034434891 / 12500 ≤ Real.exp ((48000 : ℝ) / 4000) := by
      simpa only [show (48000 : ℝ) / 4000 = 12 by norm_num] using exp_12_bounds.1
    dsimp only; linarith
  · have hb : Real.exp ((64000 : ℝ) / 4000) ≤ 8886110529 / 1000 := by
      simpa only [show (64000 : ℝ) / 4000 = 16 by norm_num] using exp_16_bounds.2
    have ha : 1202604283 / 1000 ≤ Real.exp ((56000 : ℝ) / 4000) := by
      simpa only [show (56000 : ℝ) / 4000 = 14 by norm_num] using exp_14_bounds.1
    dsimp only; linarith
  · have hb : Real.exp ((72000 : ℝ) / 4000) ≤ 6565996921 / 100 := by
      simpa only [show (72000 : ℝ) / 4000 = 18 by norm_num] using exp_18_bounds.2
    have ha : 888611051 / 100 ≤ Real.exp ((64000 : ℝ) / 4000) := by
      simpa only [show (64000 : ℝ) / 4000 = 16 by norm_num] using exp_16_bounds.1
    dsimp only; linarith
  · have hb : Real.exp ((80000 : ℝ) / 4000) ≤ 24258259799 / 50 := by
      simpa only [show (80000 : ℝ) / 4000 = 20 by norm_num] using exp_20_bounds.2
    have ha : 1313199381 / 20 ≤ Real.exp ((72000 : ℝ) / 4000) := by
      simpa only [show (72000 : ℝ) / 4000 = 18 by norm_num] using exp_18_bounds.1
    dsimp only; linarith
  · have hb := exp_89197_bounds.2
    have ha : 48516519471 / 100 ≤ Real.exp ((80000 : ℝ) / 4000) := by
      simpa only [show (80000 : ℝ) / 4000 = 20 by norm_num] using exp_20_bounds.1
    dsimp only; linarith
  · have hb := exp_95599_bounds.2
    have ha := exp_89197_bounds.1
    dsimp only; linarith
  · have hb := exp_98264_hi
    have ha := exp_95599_bounds.1
    dsimp only; linarith

private lemma aliasPieces_u_ok :
    ∀ pc ∈ aliasAllPieces,
      pc.1 < pc.2.1 ∧
      -((pc.2.2.1 : ℝ) / 1000) ≤ radialU pc.1 ∧
      radialU (pc.2.1 - 1) ≤ (pc.2.2.1 : ℝ) / 1000 := by
  intro pc hpc
  simp only [aliasAllPieces, aliasPieces0, aliasPieces1, aliasPieces2,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by unfold radialU trialMesh; norm_num, by unfold radialU trialMesh; norm_num⟩

private lemma fin7_sum_eq_list {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ d : Fin 7, f d.val = ([0, 1, 2, 3, 4, 5, 6].map f).sum := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

private lemma fin11_sum_eq_list {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ s : Fin 11, f s.val = ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map f).sum := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

private lemma piece_sum_eq_aliasPieceTot (pc : ℕ × ℕ × ℕ × ℕ) :
    ∑ s1 : Fin 11, ∑ s2 : Fin 11,
      4001 * pc.2.2.2 * radUbInt s1 pc.2.2.1 * radUbInt s2 pc.2.2.1 *
        (40 ^ ((trialAngularList s1).length + (trialAngularList s2).length) *
          (if (trialAngularList s1).length + (trialAngularList s2).length = 0 then 327 else 191)) =
    aliasPieceTot pc := by
  rcases pc with ⟨a, b, um, ed⟩
  have hlen0 : ∀ s : Fin 11, (trialAngularList s).length = 0 ↔ s = 0 := by
    intro s; fin_cases s <;> decide
  have hlen_zero : (trialAngularList 0).length = 0 := (hlen0 0).mpr rfl
  have hterm : ∀ s1 s2 : Fin 11,
      4001 * ed * radUbInt s1 um * radUbInt s2 um *
        (40 ^ ((trialAngularList s1).length + (trialAngularList s2).length) *
          (if (trialAngularList s1).length + (trialAngularList s2).length = 0 then 327 else 191)) =
      4001 * ed * (191 * ((radUbNat s1.val um * 40 ^ angLen s1.val) *
          (radUbNat s2.val um * 40 ^ angLen s2.val)) +
        if s1 = 0 ∧ s2 = 0 then 136 * radUbNat 0 um * radUbNat 0 um else 0) := by
    intro s1 s2
    unfold radUbInt
    rw [← angLen_eq s1, ← angLen_eq s2]
    by_cases h1 : s1 = 0
    · by_cases h2 : s2 = 0
      · subst h1; subst h2
        simp only [hlen_zero, Nat.add_zero, pow_zero, mul_one, ↓reduceIte, and_self, Fin.val_zero]
        ring
      · have hne : (trialAngularList s1).length + (trialAngularList s2).length ≠ 0 := by
          intro h; exact h2 ((hlen0 s2).mp (by omega))
        simp only [hne, h2, and_false, ↓reduceIte, Nat.add_zero, pow_add]
        ring
    · have hne : (trialAngularList s1).length + (trialAngularList s2).length ≠ 0 := by
        intro h; exact h1 ((hlen0 s1).mp (by omega))
      simp only [hne, h1, false_and, ↓reduceIte, Nat.add_zero, pow_add]
      ring
  have hdiag : ∑ s1 : Fin 11, ∑ s2 : Fin 11,
      (if s1 = 0 ∧ s2 = 0 then 136 * radUbNat 0 um * radUbNat 0 um else 0) =
      136 * radUbNat 0 um * radUbNat 0 um := by
    have hinner : ∀ s1 : Fin 11,
        ∑ s2 : Fin 11, (if s1 = 0 ∧ s2 = 0 then 136 * radUbNat 0 um * radUbNat 0 um else 0) =
        if s1 = 0 then 136 * radUbNat 0 um * radUbNat 0 um else 0 := by
      intro s1
      by_cases h1 : s1 = 0
      · subst h1; simp [Finset.sum_ite_eq']
      · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hdiag, ← mul_assoc,
    fin11_sum_eq_list (fun s => radUbNat s um * 40 ^ angLen s)]
  rfl

private lemma exp_sub_one_ge_inv_4001 : (1 : ℝ) / 4001 ≤ Real.exp ((1 : ℝ) / 4000) - 1 := by
  have h := Real.add_one_le_exp ((1 : ℝ) / 4000)
  linarith

private lemma geom_sum_exp_pos_le {a b : ℕ} (hab : a ≤ b) :
    ∑ r ∈ Finset.Ico a b, Real.exp ((r : ℝ) / 4000) ≤
      4001 * (Real.exp ((b : ℝ) / 4000) - Real.exp ((a : ℝ) / 4000)) := by
  set q : ℝ := Real.exp ((1 : ℝ) / 4000)
  have hq_gt : 1 < q := Real.one_lt_exp_iff.mpr (by norm_num)
  have hshift : ∑ r ∈ Finset.Ico a b, Real.exp ((r : ℝ) / 4000) =
      Real.exp ((a : ℝ) / 4000) * ∑ k ∈ Finset.range (b - a), q ^ k := by
    rw [Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    dsimp only [q]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [hshift, geom_sum_eq hq_gt.ne']
  have hqpow : Real.exp ((a : ℝ) / 4000) * (q ^ (b - a) - 1) =
      Real.exp ((b : ℝ) / 4000) - Real.exp ((a : ℝ) / 4000) := by
    dsimp only [q]
    rw [mul_sub, mul_one, ← Real.exp_nat_mul, ← Real.exp_add]
    have hab_r : (a : ℝ) + ((b - a : ℕ) : ℝ) = (b : ℝ) := by exact_mod_cast Nat.add_sub_of_le hab
    congr 1; congr 1; linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq_gt
  have hnum_nn : 0 ≤ Real.exp ((b : ℝ) / 4000) - Real.exp ((a : ℝ) / 4000) := by
    apply sub_nonneg.mpr; apply Real.exp_le_exp.mpr
    have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    linarith
  rw [mul_div_assoc', hqpow, div_le_iff₀ hq1]
  have := exp_sub_one_ge_inv_4001
  nlinarith

private lemma abs_trialRadialVal_le_of_u {s : Fin 11} {r um : ℕ}
    (hu : |radialU r| ≤ (um : ℝ) / 1000) :
    |trialRadialVal s r| ≤ (radUbInt s um : ℝ) / (10 : ℝ) ^ 28 := by
  rw [trialRadialVal_eq_sum]
  have htri : |∑ d : Fin 7, ((trialCoefficientInteger s d : ℝ) / 10000000000) * radialU r ^ d.val| ≤
      ∑ d : Fin 7, ((trialCoefficientInteger s d).natAbs : ℝ) / 10000000000 * ((um : ℝ) / 1000) ^ d.val := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun d _ => ?_))
    rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10000000000), abs_pow]
    have habs : |(trialCoefficientInteger s d : ℝ)| = ((trialCoefficientInteger s d).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu d.val) (by positivity)
  refine htri.trans (le_of_eq ?_)
  unfold radUbInt radUbNat
  have hcoeff : ∑ d : Fin 7, ((trialCoefficientInteger s d).natAbs : ℝ) / 10000000000 * ((um : ℝ) / 1000) ^ d.val =
      ∑ d : Fin 7, ((trialCoeffAbs s.val d.val : ℝ) / 10000000000 * ((um : ℝ) / 1000) ^ d.val) := by
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [trialCoeffAbs_eq]
  rw [hcoeff, fin7_sum_eq_list (fun d => (trialCoeffAbs s.val d : ℝ) / 10000000000 * ((um : ℝ) / 1000) ^ d)]
  have hcast : ∀ L : List ℕ, (∀ d ∈ L, d ≤ 6) →
      (L.map (fun d : ℕ =>
        (trialCoeffAbs s.val d : ℝ) / 10000000000 * ((um : ℝ) / 1000) ^ d)).sum =
      ((L.map (fun d : ℕ =>
        trialCoeffAbs s.val d * um ^ d * 1000 ^ (6 - d))).sum : ℝ) / (10 : ℝ) ^ 28 := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons d rest ih =>
        intro hL
        have hd : d ≤ 6 := hL d (by simp)
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div,
          ih (fun x hx => hL x (by simp [hx]))]
        congr 1
        have h1000 : (1000 : ℝ) ^ d * (1000 : ℝ) ^ (6 - d) = (10 : ℝ) ^ 18 := by
          rw [← pow_add, Nat.add_sub_of_le hd]; norm_num
        push_cast
        rw [div_pow, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
        have h28 : (10 : ℝ) ^ 28 = 10000000000 * (10 : ℝ) ^ 18 := by norm_num
        rw [h28, ← h1000]; ring
  exact hcast [0, 1, 2, 3, 4, 5, 6] (by decide)

private lemma piece_radial_sum_le (s1 s2 : Fin 11) (pc : ℕ × ℕ × ℕ × ℕ) (hpc : pc ∈ aliasAllPieces) :
    ∑ r ∈ Finset.Ico pc.1 pc.2.1, |trialRadialVal s1 r * trialRadialVal s2 r| * Real.exp ((1 / 4000 : ℝ) * (r : ℝ)) ≤
      ((4001 * pc.2.2.2 * radUbInt s1 pc.2.2.1 * radUbInt s2 pc.2.2.1 : ℕ) : ℝ) / (10 : ℝ) ^ 56 := by
  rcases pc with ⟨a, b, um, ed⟩
  have hu := aliasPieces_u_ok (a, b, um, ed) hpc
  dsimp only at hu
  have hterm : ∀ r ∈ Finset.Ico a b,
      |trialRadialVal s1 r * trialRadialVal s2 r| * Real.exp ((1 / 4000 : ℝ) * (r : ℝ)) ≤
        ((radUbInt s1 um : ℝ) / (10 : ℝ) ^ 28 * ((radUbInt s2 um : ℝ) / (10 : ℝ) ^ 28)) *
          Real.exp ((r : ℝ) / 4000) := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    have hr_u : |radialU r| ≤ (um : ℝ) / 1000 := by
      rw [abs_le]
      have h1 : radialU a ≤ radialU r := by
        unfold radialU
        have har : (a : ℝ) + 20 ≤ (r : ℝ) + 20 := by
          have : (a : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.1
          linarith
        have hm : (0 : ℝ) ≤ (trialMesh : ℝ) := by unfold trialMesh; positivity
        exact sub_le_sub_right (mul_le_mul_of_nonneg_right har hm) _
      have h2 : radialU r ≤ radialU (b - 1) := by
        unfold radialU
        have hrb : (r : ℝ) + 20 ≤ ((b - 1 : ℕ) : ℝ) + 20 := by
          have : (r : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ b - 1)
          linarith
        have hm : (0 : ℝ) ≤ (trialMesh : ℝ) := by unfold trialMesh; positivity
        exact sub_le_sub_right (mul_le_mul_of_nonneg_right hrb hm) _
      exact ⟨hu.2.1.trans h1, h2.trans hu.2.2⟩
    have hr1 := abs_trialRadialVal_le_of_u (s := s1) hr_u
    have hr2 := abs_trialRadialVal_le_of_u (s := s2) hr_u
    rw [abs_mul, show (1 / 4000 : ℝ) * (r : ℝ) = (r : ℝ) / 4000 by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hr1 hr2 (abs_nonneg _) (by positivity)) (Real.exp_pos _).le
  have h1 := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at h1
  have hgeom := geom_sum_exp_pos_le hu.1.le
  have hexp_diff : Real.exp ((b : ℝ) / 4000) - Real.exp ((a : ℝ) / 4000) ≤ (ed : ℝ) :=
    aliasPiece_exp_diff_le (a, b, um, ed) hpc
  have h2 : ∑ r ∈ Finset.Ico a b, Real.exp ((r : ℝ) / 4000) ≤ 4001 * (ed : ℝ) :=
    hgeom.trans (mul_le_mul_of_nonneg_left hexp_diff (by norm_num))
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
  push_cast; ring

private lemma expand_conv_sum_le (C : ℕ) (hC : 46580 ≤ C) (s1 s2 : Fin 11) :
    ((expandSignature 40 (trialAngularList s1 ++ trialAngularList s2)).map (fun p =>
      |p.1| * ∑ n ∈ Finset.range (40 * 98264 + 1),
        blockConv 40 (truncSeq 98264 (normWeight C)) p.2 n)).sum ≤
      ((40 ^ ((trialAngularList s1).length + (trialAngularList s2).length) *
        (if (trialAngularList s1).length + (trialAngularList s2).length = 0 then 327 else 191) : ℕ) : ℝ) / 100 := by
  set L := trialAngularList s1 ++ trialAngularList s2
  have hL_props : (∀ x ∈ L, 2 ≤ x) ∧ L.sum ≤ 12 := by
    have hs : ∀ s : Fin 11, (∀ x ∈ trialAngularList s, 2 ≤ x) ∧ (trialAngularList s).sum ≤ 6 := by
      intro s; fin_cases s <;> decide
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [List.mem_append] at hx; rcases hx with h | h; exact (hs s1).1 x h; exact (hs s2).1 x h
    · rw [List.sum_append]; have := (hs s1).2; have := (hs s2).2; omega
  have heq : expandSignature 40 L = (expandSignatureNat 40 L).map (fun p => ((p.1 : ℝ), p.2)) :=
    expandFrom_eq_map_nat 40 L []
  rw [heq, List.map_map]
  have hbfac : ∀ p ∈ expandSignatureNat 40 L,
      ∑ n ∈ Finset.range (40 * 98264 + 1), blockConv 40 (truncSeq 98264 (normWeight C)) p.2 n ≤
        (if L.length = 0 then (327 : ℝ) else 191) / 100 := by
    intro p hp
    have hprops := expandFromNat_mem_props 40 L [] (by simp) hL_props.1 p hp
    have hlen : p.2.length ≤ 40 := by
      have hmem : ((p.1 : ℝ), p.2) ∈ expandSignature 40 L := by
        rw [heq, List.mem_map]; exact ⟨p, hp, rfl⟩
      exact expandSignature_length_le 40 L ((p.1 : ℝ), p.2) hmem
    have he12 : ∀ e ∈ p.2, 2 ≤ e ∧ e ≤ 12 := fun e he =>
      ⟨hprops.1 e he, le_trans (List.le_sum_of_mem he) (by rw [hprops.2.1]; simp; omega)⟩
    have hbc := blockConv_sum_le C hC p.2 hlen he12
    refine hbc.trans ?_
    by_cases hL0 : L.length = 0
    · simp only [hL0, ↓reduceIte]
      split_ifs <;> norm_num
    · have hLne : L ≠ [] := by intro h; simp [h] at hL0
      have hpne : p.2 ≠ [] := hprops.2.2 (Or.inr hLne)
      simp only [hL0, hpne, ↓reduceIte]; exact le_refl _
  have hsum : ((expandSignatureNat 40 L).map (fun p =>
      |(p.1 : ℝ)| * ∑ n ∈ Finset.range (40 * 98264 + 1),
        blockConv 40 (truncSeq 98264 (normWeight C)) p.2 n)).sum ≤
      (((expandSignatureNat 40 L).map Prod.fst).sum : ℝ) *
        ((if L.length = 0 then (327 : ℝ) else 191) / 100) := by
    have hgen : ∀ (P : List (ℕ × List ℕ)),
        (∀ p ∈ P, ∑ n ∈ Finset.range (40 * 98264 + 1),
          blockConv 40 (truncSeq 98264 (normWeight C)) p.2 n ≤
          (if L.length = 0 then (327 : ℝ) else 191) / 100) →
        (P.map (fun p => |(p.1 : ℝ)| * ∑ n ∈ Finset.range (40 * 98264 + 1),
          blockConv 40 (truncSeq 98264 (normWeight C)) p.2 n)).sum ≤
        ((P.map Prod.fst).sum : ℝ) * ((if L.length = 0 then (327 : ℝ) else 191) / 100) := by
      intro P
      induction P with
      | nil => intro _; simp
      | cons x xs ih =>
          intro hP
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
          rw [abs_of_nonneg (Nat.cast_nonneg x.1)]
          exact add_le_add (mul_le_mul_of_nonneg_left (hP x (by simp)) (Nat.cast_nonneg x.1))
            (ih (fun y hy => hP y (by simp [hy])))
    exact hgen (expandSignatureNat 40 L) hbfac
  refine hsum.trans (le_of_eq ?_)
  have hfst : ((expandSignatureNat 40 L).map Prod.fst).sum = 40 ^ L.length :=
    expandFromNat_sum_fst 40 L [] (by simp)
  rw [hfst]
  have hlen : L.length = (trialAngularList s1).length + (trialAngularList s2).length := List.length_append
  rw [hlen]
  split_ifs <;> push_cast <;> ring

private lemma exp_neg_524288_le : Real.exp (-(1 / 4000 : ℝ) * (524288 : ℝ)) ≤ 122 / (10 : ℝ) ^ 59 := by
  have heq : -(1 / 4000 : ℝ) * (524288 : ℝ) = (32 : ℕ) * (-(16384 : ℝ) / 4000) := by push_cast; ring
  rw [heq, Real.exp_nat_mul]
  have h1 : (Real.exp (-(16384 : ℝ) / 4000)) ^ 2 ≤ 27723 / (10 : ℝ) ^ 8 :=
    (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_16384_le 2).trans (by norm_num)
  have h2 : (Real.exp (-(16384 : ℝ) / 4000)) ^ 4 ≤ 76857 / (10 : ℝ) ^ 12 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) h1 2).trans (by norm_num)
  have h3 : (Real.exp (-(16384 : ℝ) / 4000)) ^ 8 ≤ 59070 / (10 : ℝ) ^ 19 := by
    rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) h2 2).trans (by norm_num)
  have h4 : (Real.exp (-(16384 : ℝ) / 4000)) ^ 16 ≤ 34893 / (10 : ℝ) ^ 33 := by
    rw [show (16 : ℕ) = 8 * 2 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) h3 2).trans (by norm_num)
  rw [show (32 : ℕ) = 16 * 2 by decide, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) h4 2).trans (by norm_num)

theorem aliasing_abs_le :
    |(1 / (524288 : ℝ)) * (∑ m ∈ Finset.range 524288,
        (shellFreqTerm 524288 (1 / 4000) 0 89197 68225 m +
         shellFreqTerm 524288 (1 / 4000) 89197 95599 49152 m +
         shellFreqTerm 524288 (1 / 4000) 95599 98264 46580 m).re) -
      (shellRaw 0 89197 68225 + shellRaw 89197 95599 49152 + shellRaw 95599 98264 46580)| ≤
      (15 : ℝ) / (10 : ℝ) ^ 25 := by
  have hsplit : (1 / (524288 : ℝ)) * (∑ m ∈ Finset.range 524288,
        (shellFreqTerm 524288 (1 / 4000) 0 89197 68225 m +
         shellFreqTerm 524288 (1 / 4000) 89197 95599 49152 m +
         shellFreqTerm 524288 (1 / 4000) 95599 98264 46580 m).re) -
      (shellRaw 0 89197 68225 + shellRaw 89197 95599 49152 + shellRaw 95599 98264 46580) =
      ((1 / (524288 : ℝ)) * (∑ m ∈ Finset.range 524288, shellFreqTerm 524288 (1 / 4000) 0 89197 68225 m).re -
        shellRaw 0 89197 68225) +
      ((1 / (524288 : ℝ)) * (∑ m ∈ Finset.range 524288, shellFreqTerm 524288 (1 / 4000) 89197 95599 49152 m).re -
        shellRaw 89197 95599 49152) +
      ((1 / (524288 : ℝ)) * (∑ m ∈ Finset.range 524288, shellFreqTerm 524288 (1 / 4000) 95599 98264 46580 m).re -
        shellRaw 95599 98264 46580) := by
    simp only [Complex.add_re, Complex.re_sum, Finset.sum_add_distrib]
    ring
  rw [hsplit]
  have ha0 := shellRaw_sub_dft_abs_le (M := 524288) (by decide) (σ := 1 / 4000) (by norm_num)
    (A := 0) (B_end := 89197) (C := 68225) (by decide) (by decide)
  have ha1 := shellRaw_sub_dft_abs_le (M := 524288) (by decide) (σ := 1 / 4000) (by norm_num)
    (A := 89197) (B_end := 95599) (C := 49152) (by decide) (by decide)
  have ha2 := shellRaw_sub_dft_abs_le (M := 524288) (by decide) (σ := 1 / 4000) (by norm_num)
    (A := 95599) (B_end := 98264) (C := 46580) (by decide) (by decide)
  have htri : |((1 / (524288 : ℝ)) * (∑ m ∈ Finset.range 524288, shellFreqTerm 524288 (1 / 4000) 0 89197 68225 m).re -
        shellRaw 0 89197 68225) +
      ((1 / (524288 : ℝ)) * (∑ m ∈ Finset.range 524288, shellFreqTerm 524288 (1 / 4000) 89197 95599 49152 m).re -
        shellRaw 89197 95599 49152) +
      ((1 / (524288 : ℝ)) * (∑ m ∈ Finset.range 524288, shellFreqTerm 524288 (1 / 4000) 95599 98264 46580 m).re -
        shellRaw 95599 98264 46580)| ≤
      Real.exp (-(1 / 4000 : ℝ) * (524288 : ℝ)) *
        ∑ s1 : Fin 11, ∑ s2 : Fin 11,
          ((∑ r ∈ Finset.Ico 0 98264, |trialRadialVal s1 r * trialRadialVal s2 r| *
              Real.exp ((1 / 4000 : ℝ) * (r : ℝ))) *
            (((40 ^ ((trialAngularList s1).length + (trialAngularList s2).length) *
              (if (trialAngularList s1).length + (trialAngularList s2).length = 0 then 327 else 191) : ℕ) : ℝ) / 100)) := by
    have h1 : |((1 / (524288 : ℝ)) * (∑ m ∈ Finset.range 524288, shellFreqTerm 524288 (1 / 4000) 0 89197 68225 m).re -
          shellRaw 0 89197 68225) +
        ((1 / (524288 : ℝ)) * (∑ m ∈ Finset.range 524288, shellFreqTerm 524288 (1 / 4000) 89197 95599 49152 m).re -
          shellRaw 89197 95599 49152) +
        ((1 / (524288 : ℝ)) * (∑ m ∈ Finset.range 524288, shellFreqTerm 524288 (1 / 4000) 95599 98264 46580 m).re -
          shellRaw 95599 98264 46580)| ≤
        |(1 / (524288 : ℝ)) * (∑ m ∈ Finset.range 524288, shellFreqTerm 524288 (1 / 4000) 0 89197 68225 m).re -
          shellRaw 0 89197 68225| +
        |(1 / (524288 : ℝ)) * (∑ m ∈ Finset.range 524288, shellFreqTerm 524288 (1 / 4000) 89197 95599 49152 m).re -
          shellRaw 89197 95599 49152| +
        |(1 / (524288 : ℝ)) * (∑ m ∈ Finset.range 524288, shellFreqTerm 524288 (1 / 4000) 95599 98264 46580 m).re -
          shellRaw 95599 98264 46580| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    refine h1.trans ?_
    have hsum3 := add_le_add (add_le_add ha0 ha1) ha2
    refine hsum3.trans ?_
    have hfac : ∀ (x y z : ℝ), Real.exp (-(1 / 4000 : ℝ) * 524288) * x +
        Real.exp (-(1 / 4000 : ℝ) * 524288) * y + Real.exp (-(1 / 4000 : ℝ) * 524288) * z =
        Real.exp (-(1 / 4000 : ℝ) * 524288) * (x + y + z) := fun _ _ _ => by ring
    rw [hfac]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun s1 _ => ?_)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun s2 _ => ?_)
    have hrad_nn : ∀ A B, 0 ≤ ∑ r ∈ Finset.Ico A B, |trialRadialVal s1 r * trialRadialVal s2 r| *
        Real.exp ((1 / 4000 : ℝ) * (r : ℝ)) := fun A B =>
      Finset.sum_nonneg (fun r _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    have hc0 := mul_le_mul_of_nonneg_left (expand_conv_sum_le 68225 (by decide) s1 s2) (hrad_nn 0 89197)
    have hc1 := mul_le_mul_of_nonneg_left (expand_conv_sum_le 49152 (by decide) s1 s2) (hrad_nn 89197 95599)
    have hc2 := mul_le_mul_of_nonneg_left (expand_conv_sum_le 46580 (by decide) s1 s2) (hrad_nn 95599 98264)
    have hcons : (∑ r ∈ Finset.Ico 0 89197, |trialRadialVal s1 r * trialRadialVal s2 r| * Real.exp ((1 / 4000 : ℝ) * (r : ℝ))) +
        (∑ r ∈ Finset.Ico 89197 95599, |trialRadialVal s1 r * trialRadialVal s2 r| * Real.exp ((1 / 4000 : ℝ) * (r : ℝ))) +
        (∑ r ∈ Finset.Ico 95599 98264, |trialRadialVal s1 r * trialRadialVal s2 r| * Real.exp ((1 / 4000 : ℝ) * (r : ℝ))) =
        ∑ r ∈ Finset.Ico 0 98264, |trialRadialVal s1 r * trialRadialVal s2 r| * Real.exp ((1 / 4000 : ℝ) * (r : ℝ)) := by
      rw [Finset.sum_Ico_consecutive _ (by decide : 0 ≤ 89197) (by decide : 89197 ≤ 95599),
        Finset.sum_Ico_consecutive _ (by decide : 0 ≤ 95599) (by decide : 95599 ≤ 98264)]
    have hsum_c := add_le_add (add_le_add hc0 hc1) hc2
    rw [← add_mul, ← add_mul, hcons] at hsum_c
    exact hsum_c
  refine htri.trans ?_
  have hrad_tot : ∀ s1 s2 : Fin 11,
      (∑ r ∈ Finset.Ico 0 98264, |trialRadialVal s1 r * trialRadialVal s2 r| * Real.exp ((1 / 4000 : ℝ) * (r : ℝ))) *
        (((40 ^ ((trialAngularList s1).length + (trialAngularList s2).length) *
          (if (trialAngularList s1).length + (trialAngularList s2).length = 0 then 327 else 191) : ℕ) : ℝ) / 100) ≤
        ((aliasAllPieces.map (fun pc =>
          4001 * pc.2.2.2 * radUbInt s1 pc.2.2.1 * radUbInt s2 pc.2.2.1 *
            (40 ^ ((trialAngularList s1).length + (trialAngularList s2).length) *
              (if (trialAngularList s1).length + (trialAngularList s2).length = 0 then 327 else 191)))).sum : ℝ) /
          (10 : ℝ) ^ 58 := by
    intro s1 s2
    set g : ℕ → ℝ := fun r => |trialRadialVal s1 r * trialRadialVal s2 r| * Real.exp ((1 / 4000 : ℝ) * (r : ℝ))
    have hsp : ∑ r ∈ Finset.Ico 0 98264, g r = (aliasAllPieces.map (fun pc => ∑ r ∈ Finset.Ico pc.1 pc.2.1, g r)).sum := by
      simp only [aliasAllPieces, aliasPieces0, aliasPieces1, aliasPieces2,
        List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      rw [← Finset.sum_Ico_consecutive g (by decide : 0 ≤ 95599) (by decide : 95599 ≤ 98264),
        ← Finset.sum_Ico_consecutive g (by decide : 0 ≤ 89197) (by decide : 89197 ≤ 95599),
        ← Finset.sum_Ico_consecutive g (by decide : 0 ≤ 80000) (by decide : 80000 ≤ 89197),
        ← Finset.sum_Ico_consecutive g (by decide : 0 ≤ 72000) (by decide : 72000 ≤ 80000),
        ← Finset.sum_Ico_consecutive g (by decide : 0 ≤ 64000) (by decide : 64000 ≤ 72000),
        ← Finset.sum_Ico_consecutive g (by decide : 0 ≤ 56000) (by decide : 56000 ≤ 64000),
        ← Finset.sum_Ico_consecutive g (by decide : 0 ≤ 48000) (by decide : 48000 ≤ 56000),
        ← Finset.sum_Ico_consecutive g (by decide : 0 ≤ 40000) (by decide : 40000 ≤ 48000),
        ← Finset.sum_Ico_consecutive g (by decide : 0 ≤ 32000) (by decide : 32000 ≤ 40000),
        ← Finset.sum_Ico_consecutive g (by decide : 0 ≤ 24000) (by decide : 24000 ≤ 32000),
        ← Finset.sum_Ico_consecutive g (by decide : 0 ≤ 16000) (by decide : 16000 ≤ 24000),
        ← Finset.sum_Ico_consecutive g (by decide : 0 ≤ 8000) (by decide : 8000 ≤ 16000)]
      ring
    have hps_le : ∑ r ∈ Finset.Ico 0 98264, g r ≤
        ((aliasAllPieces.map (fun pc => 4001 * pc.2.2.2 * radUbInt s1 pc.2.2.1 * radUbInt s2 pc.2.2.1)).sum : ℝ) /
          (10 : ℝ) ^ 56 := by
      rw [hsp]
      have hgen : ∀ (L : List (ℕ × ℕ × ℕ × ℕ)), (∀ pc ∈ L, pc ∈ aliasAllPieces) →
          (L.map (fun pc => ∑ r ∈ Finset.Ico pc.1 pc.2.1, g r)).sum ≤
          ((L.map (fun pc => 4001 * pc.2.2.2 * radUbInt s1 pc.2.2.1 * radUbInt s2 pc.2.2.1)).sum : ℝ) /
            (10 : ℝ) ^ 56 := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons pc rest ih =>
            intro hL
            simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
            exact add_le_add (piece_radial_sum_le s1 s2 pc (hL pc (by simp)))
              (ih (fun x hx => hL x (by simp [hx])))
      exact hgen aliasAllPieces (fun pc hpc => hpc)
    refine (mul_le_mul_of_nonneg_right hps_le (by positivity)).trans (le_of_eq ?_)
    have hmul_list : ∀ (L : List (ℕ × ℕ × ℕ × ℕ)) (c : ℕ),
        (L.map (fun pc => 4001 * pc.2.2.2 * radUbInt s1 pc.2.2.1 * radUbInt s2 pc.2.2.1 * c)).sum =
        (L.map (fun pc => 4001 * pc.2.2.2 * radUbInt s1 pc.2.2.1 * radUbInt s2 pc.2.2.1)).sum * c := by
      intro L c
      induction L with
      | nil => simp
      | cons pc rest ih => simp [ih, add_mul]
    rw [hmul_list]
    push_cast
    have h58 : (10 : ℝ) ^ 58 = (10 : ℝ) ^ 56 * 100 := by norm_num
    rw [h58]; ring
  have hsum_all : ∑ s1 : Fin 11, ∑ s2 : Fin 11,
      ((∑ r ∈ Finset.Ico 0 98264, |trialRadialVal s1 r * trialRadialVal s2 r| *
          Real.exp ((1 / 4000 : ℝ) * (r : ℝ))) *
        (((40 ^ ((trialAngularList s1).length + (trialAngularList s2).length) *
          (if (trialAngularList s1).length + (trialAngularList s2).length = 0 then 327 else 191) : ℕ) : ℝ) / 100)) ≤
      (aliasTotInt : ℝ) / (10 : ℝ) ^ 58 := by
    have h1 := Finset.sum_le_sum (fun s1 (_ : s1 ∈ Finset.univ) =>
      Finset.sum_le_sum (fun s2 (_ : s2 ∈ Finset.univ) => hrad_tot s1 s2))
    refine h1.trans (le_of_eq ?_)
    have hswap : ∀ (L : List (ℕ × ℕ × ℕ × ℕ)),
        ∑ s1 : Fin 11, ∑ s2 : Fin 11,
          ((L.map (fun pc =>
            4001 * pc.2.2.2 * radUbInt s1 pc.2.2.1 * radUbInt s2 pc.2.2.1 *
              (40 ^ ((trialAngularList s1).length + (trialAngularList s2).length) *
                (if (trialAngularList s1).length + (trialAngularList s2).length = 0 then 327 else 191)))).sum : ℝ) /
            (10 : ℝ) ^ 58 =
        ((L.map aliasPieceTot).sum : ℝ) / (10 : ℝ) ^ 58 := by
      intro L
      induction L with
      | nil => simp
      | cons pc rest ih =>
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div, Finset.sum_add_distrib, ih]
          congr 1
          simp_rw [← Finset.sum_div]
          congr 1
          norm_cast
          exact piece_sum_eq_aliasPieceTot pc
    exact hswap aliasAllPieces
  have hprod : Real.exp (-(1 / 4000 : ℝ) * (524288 : ℝ)) *
      (∑ s1 : Fin 11, ∑ s2 : Fin 11,
        ((∑ r ∈ Finset.Ico 0 98264, |trialRadialVal s1 r * trialRadialVal s2 r| *
            Real.exp ((1 / 4000 : ℝ) * (r : ℝ))) *
          (((40 ^ ((trialAngularList s1).length + (trialAngularList s2).length) *
            (if (trialAngularList s1).length + (trialAngularList s2).length = 0 then 327 else 191) : ℕ) : ℝ) / 100))) ≤
      (122 / (10 : ℝ) ^ 59) * ((aliasTotInt : ℝ) / (10 : ℝ) ^ 58) :=
    mul_le_mul exp_neg_524288_le hsum_all
      (Finset.sum_nonneg (fun s1 _ => Finset.sum_nonneg (fun s2 _ =>
        mul_nonneg (Finset.sum_nonneg (fun r _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)) (by positivity))))
      (by positivity)
  refine hprod.trans ?_
  have hok_r : (aliasTotInt : ℝ) * 122 ≤ 15 * (10 : ℝ) ^ 92 := by exact_mod_cast aliasTotInt_ok
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpow : (10 : ℝ) ^ 59 * (10 : ℝ) ^ 58 = (10 : ℝ) ^ 92 * (10 : ℝ) ^ 25 := by
    rw [← pow_add, ← pow_add]
  rw [hpow]
  calc (122 : ℝ) * (aliasTotInt : ℝ) * (10 : ℝ) ^ 25
      = ((aliasTotInt : ℝ) * 122) * (10 : ℝ) ^ 25 := by ring
    _ ≤ (15 * (10 : ℝ) ^ 92) * (10 : ℝ) ^ 25 := mul_le_mul_of_nonneg_right hok_r (by positivity)
    _ = 15 * ((10 : ℝ) ^ 92 * (10 : ℝ) ^ 25) := by ring

end TrialIHCertAlias

end PrimeGap186
