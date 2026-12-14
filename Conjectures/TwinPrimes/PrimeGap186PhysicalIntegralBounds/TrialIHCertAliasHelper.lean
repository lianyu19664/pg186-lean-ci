import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertAliasExp

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertAliasHelper

private lemma fin7_sum_eq_list {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ d : Fin 7, f d.val = ([0, 1, 2, 3, 4, 5, 6].map f).sum := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

private lemma fin11_sum_eq_list {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ s : Fin 11, f s.val = ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map f).sum := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

private lemma piece_sum_eq_abstract (ed : ℕ) (f : ℕ → ℕ) :
    ∑ s1 : Fin 11, ∑ s2 : Fin 11,
      4001 * ed * f s1.val * f s2.val *
        (40 ^ ((trialAngularList s1).length + (trialAngularList s2).length) *
          (if (trialAngularList s1).length + (trialAngularList s2).length = 0 then 327 else 191)) =
    4001 * ed * (191 * (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (fun s => f s * 40 ^ angLen s)).sum) *
        (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (fun s => f s * 40 ^ angLen s)).sum) +
      136 * f 0 * f 0) := by
  have hlen0 : ∀ s : Fin 11, (trialAngularList s).length = 0 ↔ s = 0 := by
    intro s; fin_cases s <;> simp [trialAngularList]
  have hlen_zero : (trialAngularList 0).length = 0 := (hlen0 0).mpr rfl
  have hterm : ∀ s1 s2 : Fin 11,
      4001 * ed * f s1.val * f s2.val *
        (40 ^ ((trialAngularList s1).length + (trialAngularList s2).length) *
          (if (trialAngularList s1).length + (trialAngularList s2).length = 0 then 327 else 191)) =
      4001 * ed * (191 * ((f s1.val * 40 ^ angLen s1.val) * (f s2.val * 40 ^ angLen s2.val)) +
        if s1 = 0 ∧ s2 = 0 then 136 * f 0 * f 0 else 0) := by
    intro s1 s2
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
      (if s1 = 0 ∧ s2 = 0 then 136 * f 0 * f 0 else 0) =
      136 * f 0 * f 0 := by
    have hinner : ∀ s1 : Fin 11,
        ∑ s2 : Fin 11, (if s1 = 0 ∧ s2 = 0 then 136 * f 0 * f 0 else 0) =
        if s1 = 0 then 136 * f 0 * f 0 else 0 := by
      intro s1
      by_cases h1 : s1 = 0
      · subst h1; simp [Finset.sum_ite_eq']
      · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hdiag, ← mul_assoc,
    fin11_sum_eq_list (fun s => f s * 40 ^ angLen s)]

lemma piece_sum_eq_aliasPieceTot (pc : ℕ × ℕ × ℕ × ℕ) :
    ∑ s1 : Fin 11, ∑ s2 : Fin 11,
      4001 * pc.2.2.2 * radUbInt s1 pc.2.2.1 * radUbInt s2 pc.2.2.1 *
        (40 ^ ((trialAngularList s1).length + (trialAngularList s2).length) *
          (if (trialAngularList s1).length + (trialAngularList s2).length = 0 then 327 else 191)) =
    aliasPieceTot pc :=
  piece_sum_eq_abstract pc.2.2.2 (fun s => radUbNat s pc.2.2.1)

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

lemma piece_radial_sum_le (s1 s2 : Fin 11) (pc : ℕ × ℕ × ℕ × ℕ) (hpc : pc ∈ aliasAllPieces) :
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

end TrialIHCertAliasHelper

end PrimeGap186
