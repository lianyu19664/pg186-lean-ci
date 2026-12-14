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
  unfold trialCellMidpoint trialMesh
  have hj : (j1 : ℝ) ≤ (j2 : ℝ) := by exact_mod_cast h
  have hm : (0 : ℝ) ≤ (2742997 : ℝ) / ((2624989 : ℝ) * 98304) := by positivity
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith) hm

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
  have h10 : (105 / 100 : ℝ) ^ 10 * (365 / 1000 : ℝ) ≤ 6 / 10 := by norm_num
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
  cases B with
  | nil =>
      simp only [List.length_nil, pow_zero, one_mul, Nat.sub_zero, ↓reduceIte]
      norm_num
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
      exact h3.trans (by norm_num)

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
  (80000, 89197, 50, 4350333001)
]

private def aliasPieces1 : List (ℕ × ℕ × ℕ × ℕ) :=
[
  (89197, 95599, 117, 19126859340)
]

private def aliasPieces2 : List (ℕ × ℕ × ℕ × ℕ) :=
[
  (95599, 98264, 145, 22690499200)
]

private def aliasAllPieces : List (ℕ × ℕ × ℕ × ℕ) :=
  aliasPieces0 ++ aliasPieces1 ++ aliasPieces2

private def radUbInt (s : Fin 11) (um : ℕ) : ℕ :=
  ((List.finRange 7).map (fun d => (trialCoefficientInteger s d).natAbs * um ^ d.val * 1000 ^ (6 - d.val))).sum

/-- Factored per-piece aliasing total (exact algebraic identity, 22x fewer `radUbInt` calls). -/
private def aliasPieceTot (pc : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  let um := pc.2.2.1
  let ed := pc.2.2.2
  let sAll := ((List.finRange 11).map (fun s => radUbInt s um * 40 ^ (trialAngularList s).length)).sum
  let r0 := radUbInt 0 um
  4001 * ed * (191 * sAll * sAll + 136 * r0 * r0)

private def aliasTotInt : ℕ :=
  (aliasAllPieces.map aliasPieceTot).sum

private lemma aliasTotInt_ok : aliasTotInt * 122 ≤ 15 * 10 ^ 92 := by decide +kernel

private lemma aliasPieces_exp_ok :
    aliasAllPieces.all (fun pc =>
      let a := pc.1; let b := pc.2.1; let ed := pc.2.2.2
      decide (((IBox2.expSplit2 (b : ℤ) 4000).sub (IBox2.expSplit2 (a : ℤ) 4000)).hi ≤
        (ed : ℤ) * iScale2)) = true := by
  decide +kernel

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

private lemma fin11_sum_eq_finRange {α : Type*} [AddCommMonoid α] (f : Fin 11 → α) :
    ∑ s : Fin 11, f s = ((List.finRange 11).map f).sum := by
  rw [← Finset.sum_toList]
  have hp : (Finset.univ : Finset (Fin 11)).toList.Perm (List.finRange 11) := by
    simpa using (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange 11)).mpr
      (fun x => by simp)
  exact (hp.map f).sum_eq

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
      4001 * ed * (191 * ((radUbInt s1 um * 40 ^ (trialAngularList s1).length) *
          (radUbInt s2 um * 40 ^ (trialAngularList s2).length)) +
        if s1 = 0 ∧ s2 = 0 then 136 * radUbInt 0 um * radUbInt 0 um else 0) := by
    intro s1 s2
    by_cases h1 : s1 = 0
    · by_cases h2 : s2 = 0
      · subst h1; subst h2
        simp only [hlen_zero, Nat.add_zero, pow_zero, mul_one, ↓reduceIte, and_self]
        ring
      · have hne : (trialAngularList s1).length + (trialAngularList s2).length ≠ 0 := by
          intro h; exact h2 ((hlen0 s2).mp (by omega))
        simp only [hne, h2, and_false, ↓reduceIte, Nat.add_zero, pow_add]
        ring
    · have hne : (trialAngularList s1).length + (trialAngularList s2).length ≠ 0 := by
        intro h; exact h1 ((hlen0 s1).mp (by omega))
      simp only [hne, h1, false_and, ↓reduceIte, Nat.add_zero, pow_add]
      ring
  simp only [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hprod : ∑ s1 : Fin 11, ∑ s2 : Fin 11,
      191 * ((radUbInt s1 um * 40 ^ (trialAngularList s1).length) *
        (radUbInt s2 um * 40 ^ (trialAngularList s2).length)) =
      191 * (∑ s : Fin 11, radUbInt s um * 40 ^ (trialAngularList s).length) *
        (∑ s : Fin 11, radUbInt s um * 40 ^ (trialAngularList s).length) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hdiag : ∑ s1 : Fin 11, ∑ s2 : Fin 11,
      (if s1 = 0 ∧ s2 = 0 then 136 * radUbInt 0 um * radUbInt 0 um else 0) =
      136 * radUbInt 0 um * radUbInt 0 um := by
    have hinner : ∀ s1 : Fin 11,
        ∑ s2 : Fin 11, (if s1 = 0 ∧ s2 = 0 then 136 * radUbInt 0 um * radUbInt 0 um else 0) =
        if s1 = 0 then 136 * radUbInt 0 um * radUbInt 0 um else 0 := by
      intro s1
      by_cases h1 : s1 = 0
      · subst h1; simp [Finset.sum_ite_eq']
      · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hprod, hdiag, fin11_sum_eq_finRange]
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
  unfold radUbInt
  have hsum : ∑ d : Fin 7, ((trialCoefficientInteger s d).natAbs : ℝ) / 10000000000 * ((um : ℝ) / 1000) ^ d.val =
      ((List.finRange 7).map (fun d : Fin 7 =>
        ((trialCoefficientInteger s d).natAbs : ℝ) / 10000000000 * ((um : ℝ) / 1000) ^ d.val)).sum := by
    rw [← Finset.sum_toList]
    have hfin : (Finset.univ : Finset (Fin 7)).toList.Perm (List.finRange 7) := by
      simpa using (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange 7)).mpr
        (fun x => by simp)
    exact (hfin.map _).sum_eq
  rw [hsum]
  have hcast : ∀ L : List (Fin 7),
      (L.map (fun d : Fin 7 =>
        ((trialCoefficientInteger s d).natAbs : ℝ) / 10000000000 * ((um : ℝ) / 1000) ^ d.val)).sum =
      ((L.map (fun d : Fin 7 =>
        (trialCoefficientInteger s d).natAbs * um ^ d.val * 1000 ^ (6 - d.val))).sum : ℝ) / (10 : ℝ) ^ 28 := by
    intro L
    induction L with
    | nil => simp
    | cons d rest ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div, ih]
        congr 1
        have hd : d.val ≤ 6 := by omega
        have h1000 : (1000 : ℝ) ^ d.val * (1000 : ℝ) ^ (6 - d.val) = (10 : ℝ) ^ 18 := by
          rw [← pow_add, Nat.add_sub_of_le hd]; norm_num
        push_cast
        rw [div_pow, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
        have h28 : (10 : ℝ) ^ 28 = 10000000000 * (10 : ℝ) ^ 18 := by norm_num
        rw [h28, ← h1000]; ring
  exact hcast (List.finRange 7)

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
        unfold radialU trialMesh
        have har : (a : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.1
        have hm : (0 : ℝ) ≤ (2742997 : ℝ) / ((2624989 : ℝ) * 98304) := by positivity
        push_cast
        exact sub_le_sub_right (mul_le_mul_of_nonneg_right (by linarith) hm) _
      have h2 : radialU r ≤ radialU (b - 1) := by
        unfold radialU trialMesh
        have hrb : (r : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ b - 1)
        have hm : (0 : ℝ) ≤ (2742997 : ℝ) / ((2624989 : ℝ) * 98304) := by positivity
        push_cast
        exact sub_le_sub_right (mul_le_mul_of_nonneg_right (by linarith) hm) _
      exact ⟨hu.2.1.trans h1, h2.trans hu.2.2⟩
    have hr1 := abs_trialRadialVal_le_of_u (s := s1) hr_u
    have hr2 := abs_trialRadialVal_le_of_u (s := s2) hr_u
    rw [abs_mul, show (1 / 4000 : ℝ) * (r : ℝ) = (r : ℝ) / 4000 by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hr1 hr2 (abs_nonneg _) (by positivity)) (Real.exp_pos _).le
  have h1 := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at h1
  have hgeom := geom_sum_exp_pos_le hu.1.le
  have hexp_diff : Real.exp ((b : ℝ) / 4000) - Real.exp ((a : ℝ) / 4000) ≤ (ed : ℝ) := by
    have hchk := List.all_eq_true.mp aliasPieces_exp_ok (a, b, um, ed) hpc
    simp only [decide_eq_true_eq] at hchk
    have hb := IBox2.mem_expSplit2 (b : ℤ) (den := 4000) (by norm_num)
    have ha := IBox2.mem_expSplit2 (a : ℤ) (den := 4000) (by norm_num)
    have hsub := IBox2.mem_sub hb ha
    have hsc : (0 : ℝ) < (iScale2 : ℝ) := by unfold iScale2; positivity
    have h_le : Real.exp ((b : ℝ) / 4000) - Real.exp ((a : ℝ) / 4000) ≤
        (((IBox2.expSplit2 (b : ℤ) 4000).sub (IBox2.expSplit2 (a : ℤ) 4000)).hi : ℝ) / (iScale2 : ℝ) := by
      convert hsub.2 using 1; push_cast; rfl
    have h_hi : (((IBox2.expSplit2 (b : ℤ) 4000).sub (IBox2.expSplit2 (a : ℤ) 4000)).hi : ℝ) / (iScale2 : ℝ) ≤ (ed : ℝ) := by
      rw [div_le_iff₀ hsc]; exact_mod_cast hchk
    exact h_le.trans h_hi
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
  exact (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_16384_le 32).trans (by norm_num)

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
