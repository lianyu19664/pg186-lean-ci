import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertAliasConv2

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertAliasConv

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


lemma expand_conv_sum_le (C : ℕ) (hC : 46580 ≤ C) (s1 s2 : Fin 11) :
    ((expandSignature 40 (trialAngularList s1 ++ trialAngularList s2)).map (fun p =>
      |p.1| * ∑ n ∈ Finset.range (40 * 98264 + 1),
        blockConv 40 (truncSeq 98264 (normWeight C)) p.2 n)).sum ≤
      ((40 ^ ((trialAngularList s1).length + (trialAngularList s2).length) *
        (if (trialAngularList s1).length + (trialAngularList s2).length = 0 then 327 else 191) : ℕ) : ℝ) / 100 := by
  set L := trialAngularList s1 ++ trialAngularList s2
  have hL_props : (∀ x ∈ L, 2 ≤ x) ∧ L.sum ≤ 12 := by
    have hs : ∀ s : Fin 11, (∀ x ∈ trialAngularList s, 2 ≤ x) ∧ (trialAngularList s).sum ≤ 6 := by
      intro s; revert s; decide +kernel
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


end TrialIHCertAliasConv

end PrimeGap186
