import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertAliasConv
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertAliasExp

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertAlias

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
    intro s; fin_cases s <;> simp [trialAngularList]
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
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu d.val) (div_nonneg (Nat.cast_nonneg _) (by norm_num))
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
          rw [← pow_add, Nat.add_sub_of_le hd, show (1000 : ℝ) = (10 : ℝ) ^ 3 by norm_num, ← pow_mul]
        push_cast
        rw [div_pow, div_mul_div_comm, div_eq_div_iff
          (mul_pos (by norm_num) (pow_pos (by norm_num) d)).ne' (pow_pos (by norm_num) 28).ne']
        have h28 : (10 : ℝ) ^ 28 = 10000000000 * (10 : ℝ) ^ 18 := by
          rw [show (10000000000 : ℝ) = (10 : ℝ) ^ 10 by norm_num, ← pow_add]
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
    exact mul_le_mul_of_nonneg_right (mul_le_mul hr1 hr2 (abs_nonneg _) (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) 28))) (Real.exp_pos _).le
  have h1 := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at h1
  have hgeom := geom_sum_exp_pos_le hu.1.le
  have hexp_diff : Real.exp ((b : ℝ) / 4000) - Real.exp ((a : ℝ) / 4000) ≤ (ed : ℝ) :=
    aliasPiece_exp_diff_le (a, b, um, ed) hpc
  have h2 : ∑ r ∈ Finset.Ico a b, Real.exp ((r : ℝ) / 4000) ≤ 4001 * (ed : ℝ) :=
    hgeom.trans (mul_le_mul_of_nonneg_left hexp_diff (by norm_num))
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) 28)) (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) 28)))).trans (le_of_eq ?_))
  push_cast; ring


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
