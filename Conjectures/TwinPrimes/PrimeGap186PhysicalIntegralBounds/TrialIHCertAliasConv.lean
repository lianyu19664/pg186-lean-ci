import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertAliasConv3

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertAliasConv

private lemma map_abs_fst_mul_sum_le (f : List ℕ → ℝ) (B : ℝ) (P : List (ℕ × List ℕ))
    (hP : ∀ p ∈ P, f p.2 ≤ B) :
    (P.map (fun p => |(p.1 : ℝ)| * f p.2)).sum ≤ ((P.map Prod.fst).sum : ℝ) * B := by
  induction P with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
      rw [abs_of_nonneg (Nat.cast_nonneg x.1)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hP x (by simp)) (Nat.cast_nonneg x.1))
        (ih (fun y hy => hP y (by simp [hy])))

private lemma trialAngularList_props (s : Fin 11) :
    (∀ x ∈ trialAngularList s, 2 ≤ x) ∧ (trialAngularList s).sum ≤ 6 := by
  fin_cases s <;> simp [trialAngularList]

lemma expand_conv_sum_le (C : ℕ) (hC : 46580 ≤ C) (s1 s2 : Fin 11) :
    ((expandSignature 40 (trialAngularList s1 ++ trialAngularList s2)).map (fun p =>
      |p.1| * ∑ n ∈ Finset.range (40 * 98264 + 1),
        blockConv 40 (truncSeq 98264 (normWeight C)) p.2 n)).sum ≤
      ((40 ^ ((trialAngularList s1).length + (trialAngularList s2).length) *
        (if (trialAngularList s1).length + (trialAngularList s2).length = 0 then 327 else 191) : ℕ) : ℝ) / 100 := by
  set L := trialAngularList s1 ++ trialAngularList s2
  have hL_props : (∀ x ∈ L, 2 ≤ x) ∧ L.sum ≤ 12 := by
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [List.mem_append] at hx
      rcases hx with h | h
      · exact (trialAngularList_props s1).1 x h
      · exact (trialAngularList_props s2).1 x h
    · rw [List.sum_append]
      have h1 := (trialAngularList_props s1).2
      have h2 := (trialAngularList_props s2).2
      omega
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
        ((if L.length = 0 then (327 : ℝ) else 191) / 100) :=
    map_abs_fst_mul_sum_le
      (fun B => ∑ n ∈ Finset.range (40 * 98264 + 1), blockConv 40 (truncSeq 98264 (normWeight C)) B n)
      ((if L.length = 0 then (327 : ℝ) else 191) / 100)
      (expandSignatureNat 40 L) hbfac
  refine hsum.trans (le_of_eq ?_)
  have hfst : ((expandSignatureNat 40 L).map Prod.fst).sum = 40 ^ L.length :=
    expandFromNat_sum_fst 40 L [] (by simp)
  rw [hfst]
  have hlen : L.length = (trialAngularList s1).length + (trialAngularList s2).length := List.length_append
  rw [hlen]
  split_ifs <;> push_cast <;> ring

end TrialIHCertAliasConv

end PrimeGap186
