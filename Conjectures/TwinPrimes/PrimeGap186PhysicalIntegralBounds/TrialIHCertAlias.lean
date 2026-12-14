import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertAliasConv
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertAliasHelper

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertAlias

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
  have ha0 := shellRaw_sub_dft_abs_le (M := 524288) (by omega) (σ := 1 / 4000) (by norm_num)
    (A := 0) (B_end := 89197) (C := 68225) (by omega) (by omega)
  have ha1 := shellRaw_sub_dft_abs_le (M := 524288) (by omega) (σ := 1 / 4000) (by norm_num)
    (A := 89197) (B_end := 95599) (C := 49152) (by omega) (by omega)
  have ha2 := shellRaw_sub_dft_abs_le (M := 524288) (by omega) (σ := 1 / 4000) (by norm_num)
    (A := 95599) (B_end := 98264) (C := 46580) (by omega) (by omega)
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
    have hfac : ∀ (c x y z : ℝ), c * x + c * y + c * z = c * (x + y + z) := fun _ _ _ _ => by ring
    rw [hfac]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun s1 _ => ?_)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun s2 _ => ?_)
    have hrad_nn : ∀ A B, 0 ≤ ∑ r ∈ Finset.Ico A B, |trialRadialVal s1 r * trialRadialVal s2 r| *
        Real.exp ((1 / 4000 : ℝ) * (r : ℝ)) := fun A B =>
      Finset.sum_nonneg (fun r _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    have hc0 := mul_le_mul_of_nonneg_left (expand_conv_sum_le 68225 (by omega) s1 s2) (hrad_nn 0 89197)
    have hc1 := mul_le_mul_of_nonneg_left (expand_conv_sum_le 49152 (by omega) s1 s2) (hrad_nn 89197 95599)
    have hc2 := mul_le_mul_of_nonneg_left (expand_conv_sum_le 46580 (by omega) s1 s2) (hrad_nn 95599 98264)
    have hcons : (∑ r ∈ Finset.Ico 0 89197, |trialRadialVal s1 r * trialRadialVal s2 r| * Real.exp ((1 / 4000 : ℝ) * (r : ℝ))) +
        (∑ r ∈ Finset.Ico 89197 95599, |trialRadialVal s1 r * trialRadialVal s2 r| * Real.exp ((1 / 4000 : ℝ) * (r : ℝ))) +
        (∑ r ∈ Finset.Ico 95599 98264, |trialRadialVal s1 r * trialRadialVal s2 r| * Real.exp ((1 / 4000 : ℝ) * (r : ℝ))) =
        ∑ r ∈ Finset.Ico 0 98264, |trialRadialVal s1 r * trialRadialVal s2 r| * Real.exp ((1 / 4000 : ℝ) * (r : ℝ)) := by
      rw [Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 89197) (by omega : 89197 ≤ 95599),
        Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 95599) (by omega : 95599 ≤ 98264)]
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
      rw [← Finset.sum_Ico_consecutive g (by omega : 0 ≤ 95599) (by omega : 95599 ≤ 98264),
        ← Finset.sum_Ico_consecutive g (by omega : 0 ≤ 89197) (by omega : 89197 ≤ 95599),
        ← Finset.sum_Ico_consecutive g (by omega : 0 ≤ 80000) (by omega : 80000 ≤ 89197),
        ← Finset.sum_Ico_consecutive g (by omega : 0 ≤ 72000) (by omega : 72000 ≤ 80000),
        ← Finset.sum_Ico_consecutive g (by omega : 0 ≤ 64000) (by omega : 64000 ≤ 72000),
        ← Finset.sum_Ico_consecutive g (by omega : 0 ≤ 56000) (by omega : 56000 ≤ 64000),
        ← Finset.sum_Ico_consecutive g (by omega : 0 ≤ 48000) (by omega : 48000 ≤ 56000),
        ← Finset.sum_Ico_consecutive g (by omega : 0 ≤ 40000) (by omega : 40000 ≤ 48000),
        ← Finset.sum_Ico_consecutive g (by omega : 0 ≤ 32000) (by omega : 32000 ≤ 40000),
        ← Finset.sum_Ico_consecutive g (by omega : 0 ≤ 24000) (by omega : 24000 ≤ 32000),
        ← Finset.sum_Ico_consecutive g (by omega : 0 ≤ 16000) (by omega : 16000 ≤ 24000),
        ← Finset.sum_Ico_consecutive g (by omega : 0 ≤ 8000) (by omega : 8000 ≤ 16000)]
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
    refine (mul_le_mul_of_nonneg_right hps_le (div_nonneg (Nat.cast_nonneg _) (by norm_num))).trans (le_of_eq ?_)
    have hmul_list : ∀ (L : List (ℕ × ℕ × ℕ × ℕ)) (c : ℕ),
        (L.map (fun pc => 4001 * pc.2.2.2 * radUbInt s1 pc.2.2.1 * radUbInt s2 pc.2.2.1 * c)).sum =
        (L.map (fun pc => 4001 * pc.2.2.2 * radUbInt s1 pc.2.2.1 * radUbInt s2 pc.2.2.1)).sum * c := by
      intro L c
      induction L with
      | nil => simp
      | cons pc rest ih => simp [ih, add_mul]
    rw [hmul_list]
    push_cast
    have h58 : (10 : ℝ) ^ 58 = (10 : ℝ) ^ 56 * 100 := by rw [show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num, ← pow_add]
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
          have hhead : ∑ s1 : Fin 11, ∑ s2 : Fin 11,
              ((4001 * pc.2.2.2 * radUbInt s1 pc.2.2.1 * radUbInt s2 pc.2.2.1 *
                (40 ^ ((trialAngularList s1).length + (trialAngularList s2).length) *
                  (if (trialAngularList s1).length + (trialAngularList s2).length = 0 then 327 else 191)) : ℕ) : ℝ) /
                (10 : ℝ) ^ 58 = (aliasPieceTot pc : ℝ) / (10 : ℝ) ^ 58 := by
            simp only [← Finset.sum_div]
            rw [← Nat.cast_sum, ← Nat.cast_sum, piece_sum_eq_aliasPieceTot pc]
          rw [hhead]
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
        mul_nonneg (Finset.sum_nonneg (fun r _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)) (div_nonneg (Nat.cast_nonneg _) (by norm_num)))))
      (div_nonneg (by norm_num) (pow_nonneg (by norm_num) 59))
  refine hprod.trans ?_
  have hok_r : (aliasTotInt : ℝ) * 122 ≤ 15 * (10 : ℝ) ^ 92 := by exact_mod_cast aliasTotInt_ok
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (pow_pos (by norm_num) 59) (pow_pos (by norm_num) 58)) (pow_pos (by norm_num) 25)]
  have hpow : (10 : ℝ) ^ 59 * (10 : ℝ) ^ 58 = (10 : ℝ) ^ 92 * (10 : ℝ) ^ 25 := by
    rw [← pow_add, ← pow_add]
  rw [hpow]
  calc (122 : ℝ) * (aliasTotInt : ℝ) * (10 : ℝ) ^ 25
      = ((aliasTotInt : ℝ) * 122) * (10 : ℝ) ^ 25 := by ring
    _ ≤ (15 * (10 : ℝ) ^ 92) * (10 : ℝ) ^ 25 := mul_le_mul_of_nonneg_right hok_r (pow_nonneg (by norm_num) 25)
    _ = 15 * ((10 : ℝ) ^ 92 * (10 : ℝ) ^ 25) := by ring

end TrialIHCertAlias

end PrimeGap186
