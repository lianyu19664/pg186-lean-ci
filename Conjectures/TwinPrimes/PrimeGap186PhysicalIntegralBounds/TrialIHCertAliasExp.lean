import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertMidP0
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertAliasData

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertAliasExp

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

lemma aliasPiece_exp_diff_le (pc : ℕ × ℕ × ℕ × ℕ) (hpc : pc ∈ aliasAllPieces) :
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

lemma aliasPieces_u_ok :
    ∀ pc ∈ aliasAllPieces,
      pc.1 < pc.2.1 ∧
      -((pc.2.2.1 : ℝ) / 1000) ≤ radialU pc.1 ∧
      radialU (pc.2.1 - 1) ≤ (pc.2.2.1 : ℝ) / 1000 := by
  intro pc hpc
  simp only [aliasAllPieces, aliasPieces0, aliasPieces1, aliasPieces2,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by omega, by unfold radialU trialMesh; norm_num, by unfold radialU trialMesh; norm_num⟩


private lemma exp_sub_one_ge_inv_4001 : (1 : ℝ) / 4001 ≤ Real.exp ((1 : ℝ) / 4000) - 1 := by
  have h := Real.add_one_le_exp ((1 : ℝ) / 4000)
  linarith

lemma geom_sum_exp_pos_le {a b : ℕ} (hab : a ≤ b) :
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


lemma exp_neg_524288_le : Real.exp (-(1 / 4000 : ℝ) * (524288 : ℝ)) ≤ 122 / (10 : ℝ) ^ 59 := by
  have heq : -(1 / 4000 : ℝ) * (524288 : ℝ) = (32 : ℕ) * (-(16384 : ℝ) / 4000) := by push_cast; ring
  rw [heq, Real.exp_nat_mul]
  have h1 : (Real.exp (-(16384 : ℝ) / 4000)) ^ 2 ≤ 27723 / (10 : ℝ) ^ 8 :=
    (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_16384_le 2).trans (by norm_num)
  have h2 : (Real.exp (-(16384 : ℝ) / 4000)) ^ 4 ≤ 76857 / (10 : ℝ) ^ 12 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (Real.exp_pos _).le 2) h1 2).trans (by norm_num)
  have h3 : (Real.exp (-(16384 : ℝ) / 4000)) ^ 8 ≤ 59070 / (10 : ℝ) ^ 19 := by
    rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (Real.exp_pos _).le 4) h2 2).trans (by norm_num)
  have h4 : (Real.exp (-(16384 : ℝ) / 4000)) ^ 16 ≤ 34893 / (10 : ℝ) ^ 33 := by
    rw [show (16 : ℕ) = 8 * 2 by decide, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (Real.exp_pos _).le 8) h3 2).trans (by norm_num)
  rw [show (32 : ℕ) = 16 * 2 by decide, pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg (Real.exp_pos _).le 16) h4 2).trans (by norm_num)


end TrialIHCertAliasExp

end PrimeGap186
