import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsDFTKind1

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set

namespace PrimeGap186

section MarkedAndPartitionPolynomialBridges

private lemma discreteConv_comm (f g : ℕ → ℝ) (r : ℕ) :
    discreteConv f g r = discreteConv g f r := by
  unfold discreteConv
  refine Finset.sum_nbij (fun j => r - j) ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
  · intro j1 hj1 j2 hj2 heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_range] at hj1 hj2; omega
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_range] at hk
    exact ⟨r - k, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
  · intro j hj
    simp only [Finset.mem_range] at hj
    have hsub : r - (r - j) = j := by omega
    rw [hsub, mul_comm]

private lemma discreteConv_assoc (f g h : ℕ → ℝ) (r : ℕ) :
    discreteConv f (discreteConv g h) r = discreteConv (discreteConv f g) h r := by
  unfold discreteConv
  have hL : ∑ j ∈ Finset.range (r + 1), f j * ∑ k ∈ Finset.range (r - j + 1), g k * h (r - j - k) =
      ∑ p ∈ (Finset.range (r + 1)).sigma (fun j => Finset.range (r - j + 1)),
        f p.1 * g p.2 * h (r - p.1 - p.2) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  have hR : ∑ m ∈ Finset.range (r + 1), (∑ j ∈ Finset.range (m + 1), f j * g (m - j)) * h (r - m) =
      ∑ p ∈ (Finset.range (r + 1)).sigma (fun m => Finset.range (m + 1)),
        f p.2 * g (p.1 - p.2) * h (r - p.1) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.sum_mul]
  rw [hL, hR]
  refine Finset.sum_nbij (fun p => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
  · intro p1 _ p2 _ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases p1 with ⟨a1, b1⟩; rcases p2 with ⟨a2, b2⟩
    dsimp only at heq
    ext
    · exact heq.2
    · simp only [heq_eq_eq]; omega
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨q.2, q.1 - q.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
    · ext
      · dsimp only; omega
      · simp only [heq_eq_eq]
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have h1 : p.1 + p.2 - p.1 = p.2 := by omega
    have h2 : r - (p.1 + p.2) = r - p.1 - p.2 := by omega
    rw [h1, h2]

private lemma discreteConv_const_mul_right (c : ℝ) (f g : ℕ → ℝ) (r : ℕ) :
    discreteConv f (fun k => c * g k) r = c * discreteConv f g r := by
  unfold discreteConv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => by ring)

private lemma discreteConv_add_right (f g1 g2 : ℕ → ℝ) (r : ℕ) :
    discreteConv f (fun k => g1 k + g2 k) r = discreteConv f g1 r + discreteConv f g2 r := by
  unfold discreteConv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => by ring)

private lemma hasDerivAt_finset_sum_zero {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) 0) :
    HasDerivAt (fun ε => ∑ i ∈ s, f i ε) (∑ i ∈ s, f' i) 0 := by
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | insert a s ha ih =>
    have ha_d : HasDerivAt (f a) (f' a) 0 := hf a (Finset.mem_insert_self a s)
    have hs_d := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun ε => ∑ i ∈ insert a s, f i ε) = (fun ε => f a ε + ∑ i ∈ s, f i ε) := by
      funext ε; exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact ha_d.add hs_d

private lemma hasDerivAt_linear_finset_prod_zero {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ℝ) :
    HasDerivAt (fun ε => ∏ i ∈ s, (a i + ε * b i))
      (∑ k ∈ s, ∏ i ∈ s, if i = k then b i else a i) 0 := by
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | insert j s hj ih =>
    have hj_d : HasDerivAt (fun ε => a j + ε * b j) (b j) 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).mul_const (b j)).const_add (a j) using 1
      · ext ε; simp [mul_comm]
      · ring
    have hmul := hj_d.mul ih
    have heq : (fun ε => ∏ i ∈ insert j s, (a i + ε * b i)) =
        (fun ε => (a j + ε * b j) * ∏ i ∈ s, (a i + ε * b i)) := by
      funext ε; exact Finset.prod_insert hj
    rw [heq]
    have hval : b j * (∏ i ∈ s, (a i + (0 : ℝ) * b i)) +
        (a j + (0 : ℝ) * b j) * (∑ k ∈ s, ∏ i ∈ s, if i = k then b i else a i) =
        ∑ k ∈ insert j s, ∏ i ∈ insert j s, if i = k then b i else a i := by
      rw [Finset.sum_insert hj, Finset.prod_insert hj]
      simp only [zero_mul, add_zero, ↓reduceIte]
      congr 1
      · congr 1
        refine Finset.prod_congr rfl (fun i hi => ?_)
        have hne : i ≠ j := fun h => hj (h ▸ hi)
        simp [hne]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        rw [Finset.prod_insert hj]
        have hne : j ≠ k := fun h => hj (h ▸ hk)
        simp [hne]
    rw [← hval]
    exact hmul

private lemma hasDerivAt_discreteConv {f f' g g' : ℕ → ℝ → ℝ}
    (hf : ∀ j, HasDerivAt (f j) (f' j 0) 0)
    (hg : ∀ j, HasDerivAt (g j) (g' j 0) 0) (r : ℕ) :
    HasDerivAt (fun ε => discreteConv (fun j => f j ε) (fun j => g j ε) r)
      (discreteConv (fun j => f' j 0) (fun j => g j 0) r +
       discreteConv (fun j => f j 0) (fun j => g' j 0) r) 0 := by
  unfold discreteConv
  rw [← Finset.sum_add_distrib]
  exact hasDerivAt_finset_sum_zero (Finset.range (r + 1)) _ _ (fun j _ => (hf j).mul (hg (r - j)))

private lemma hasDerivAt_discreteConvPow (f0 f1 : ℕ → ℝ) :
    ∀ (d r : ℕ),
      HasDerivAt (fun ε => discreteConvPow (fun j => f0 j + ε * f1 j) d r)
        ((d : ℝ) * discreteConv f1 (discreteConvPow f0 (d - 1)) r) 0
  | 0, r => by
      simp only [discreteConvPow, Nat.cast_zero, zero_mul]
      exact hasDerivAt_const 0 _
  | d + 1, r => by
      have hf : ∀ j, HasDerivAt (fun ε => f0 j + ε * f1 j) (f1 j) 0 := fun j => by
        convert ((hasDerivAt_id (0 : ℝ)).mul_const (f1 j)).const_add (f0 j) using 1
        · ext ε; simp [mul_comm]
        · ring
      have hg : ∀ k, HasDerivAt (fun ε => discreteConvPow (fun j => f0 j + ε * f1 j) d k)
          ((d : ℝ) * discreteConv f1 (discreteConvPow f0 (d - 1)) k) 0 :=
        fun k => hasDerivAt_discreteConvPow f0 f1 d k
      have hconv := hasDerivAt_discreteConv
        (f := fun j ε => f0 j + ε * f1 j) (f' := fun j _ => f1 j)
        (g := fun k ε => discreteConvPow (fun j => f0 j + ε * f1 j) d k)
        (g' := fun k _ => (d : ℝ) * discreteConv f1 (discreteConvPow f0 (d - 1)) k)
        hf hg r
      have h0 : (fun j => f0 j + (0 : ℝ) * f1 j) = f0 := by funext j; ring
      rw [h0] at hconv
      have hrhs : discreteConv f1 (discreteConvPow f0 d) r +
          discreteConv f0 (fun k => (d : ℝ) * discreteConv f1 (discreteConvPow f0 (d - 1)) k) r =
          ((d + 1 : ℕ) : ℝ) * discreteConv f1 (discreteConvPow f0 d) r := by
        cases d with
        | zero =>
            simp only [Nat.cast_zero, zero_mul, discreteConv, mul_zero, Finset.sum_const_zero,
              add_zero, zero_add, Nat.cast_one, one_mul]
        | succ d' =>
            have hcomm : discreteConv f0 f1 = discreteConv f1 f0 := funext (discreteConv_comm f0 f1)
            rw [discreteConv_const_mul_right,
              discreteConv_assoc, hcomm, ← discreteConv_assoc]
            have hstep : discreteConv f0 (discreteConvPow f0 d') = discreteConvPow f0 (d' + 1) := rfl
            rw [Nat.add_sub_cancel, hstep]
            push_cast; ring
      simpa [discreteConvPow, hrhs] using hconv

private lemma hasDerivAt_blockConv (f0 f1 : ℕ → ℝ) :
    ∀ (B : List ℕ) (d r : ℕ), B.length ≤ d →
      HasDerivAt (fun ε => blockConv d (fun j => f0 j + ε * f1 j) B r)
        (oneMarkedBlockConv d f0 f1 B r) 0
  | [], d, r, _ => by
      unfold oneMarkedBlockConv
      simp only [List.length_nil, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
        List.finRange_zero, List.map_nil, List.sum_nil, add_zero, blockConv]
      exact hasDerivAt_discreteConvPow f0 f1 d r
  | _ :: _, 0, _, hB => by simp at hB
  | e :: rest, d + 1, r, hB => by
      have hrest : rest.length ≤ d := by simp at hB; omega
      have hf : ∀ j, HasDerivAt (fun ε => (f0 j + ε * f1 j) * (trialCellMidpoint j : ℝ) ^ e)
          (f1 j * (trialCellMidpoint j : ℝ) ^ e) 0 := fun j => by
        simpa using ((hasDerivAt_const 0 (f0 j)).add ((hasDerivAt_id 0).mul_const (f1 j))).mul_const
          ((trialCellMidpoint j : ℝ) ^ e)
      have hg : ∀ k, HasDerivAt (fun ε => blockConv d (fun j => f0 j + ε * f1 j) rest k)
          (oneMarkedBlockConv d f0 f1 rest k) 0 :=
        fun k => hasDerivAt_blockConv f0 f1 rest d k hrest
      have hconv := hasDerivAt_discreteConv
        (f := fun j ε => (f0 j + ε * f1 j) * (trialCellMidpoint j : ℝ) ^ e)
        (f' := fun j _ => f1 j * (trialCellMidpoint j : ℝ) ^ e)
        (g := fun k ε => blockConv d (fun j => f0 j + ε * f1 j) rest k)
        (g' := fun k _ => oneMarkedBlockConv d f0 f1 rest k)
        hf hg r
      have h0 : (fun j => f0 j + (0 : ℝ) * f1 j) = f0 := by funext j; ring
      have h0e : (fun j => (f0 j + (0 : ℝ) * f1 j) * (trialCellMidpoint j : ℝ) ^ e) =
          (fun j => f0 j * (trialCellMidpoint j : ℝ) ^ e) := by funext j; ring
      rw [h0, h0e] at hconv
      have hrhs :
          discreteConv (fun j => f1 j * (trialCellMidpoint j : ℝ) ^ e) (blockConv d f0 rest) r +
          discreteConv (fun j => f0 j * (trialCellMidpoint j : ℝ) ^ e)
            (oneMarkedBlockConv d f0 f1 rest) r =
          oneMarkedBlockConv (d + 1) f0 f1 (e :: rest) r := by
        unfold oneMarkedBlockConv
        rw [if_pos hB]
        simp only [hrest, ↓reduceIte, List.length_cons, Nat.add_sub_add_right, Nat.add_sub_cancel]
        rw [discreteConv_add_right, discreteConv_const_mul_right]
        have h1 : ((d - rest.length : ℕ) : ℝ) *
            discreteConv (fun j => f0 j * (trialCellMidpoint j : ℝ) ^ e)
              (discreteConv f1 (blockConv (d - 1) f0 rest)) r =
            ((d - rest.length : ℕ) : ℝ) *
              discreteConv f1 (blockConv d f0 (e :: rest)) r := by
          cases d with
          | zero => simp
          | succ d' =>
              congr 1
              have hcomm : discreteConv (fun j => f0 j * (trialCellMidpoint j : ℝ) ^ e) f1 =
                  discreteConv f1 (fun j => f0 j * (trialCellMidpoint j : ℝ) ^ e) :=
                funext (discreteConv_comm _ _)
              rw [discreteConv_assoc, hcomm, ← discreteConv_assoc]; rfl
        have h2 : discreteConv (fun j => f0 j * (trialCellMidpoint j : ℝ) ^ e)
            (fun k => ((List.finRange rest.length).map (fun idx =>
              discreteConv (fun j => f1 j * (trialCellMidpoint j : ℝ) ^ (rest.get idx))
                (blockConv (d - 1) f0 (rest.eraseIdx idx.val)) k)).sum) r =
            ((List.finRange rest.length).map (fun idx =>
              discreteConv (fun j => f1 j * (trialCellMidpoint j : ℝ) ^ (rest.get idx))
                (blockConv d f0 (e :: rest.eraseIdx idx.val)) r)).sum := by
          have hsum_conv : ∀ (L : List (ℕ → ℝ)),
              discreteConv (fun j => f0 j * (trialCellMidpoint j : ℝ) ^ e)
                (fun k => (L.map (fun g => g k)).sum) r =
              (L.map (fun g => discreteConv (fun j => f0 j * (trialCellMidpoint j : ℝ) ^ e) g r)).sum := by
            intro L
            induction L with
            | nil => simp [discreteConv]
            | cons g gs ih => simp only [List.map_cons, List.sum_cons]; rw [discreteConv_add_right, ih]
          have hrew : (fun k => ((List.finRange rest.length).map (fun idx =>
              discreteConv (fun j => f1 j * (trialCellMidpoint j : ℝ) ^ (rest.get idx))
                (blockConv (d - 1) f0 (rest.eraseIdx idx.val)) k)).sum) =
              (fun k => (((List.finRange rest.length).map (fun idx =>
                discreteConv (fun j => f1 j * (trialCellMidpoint j : ℝ) ^ (rest.get idx))
                  (blockConv (d - 1) f0 (rest.eraseIdx idx.val)))).map (fun g => g k)).sum) := by
            funext k; rw [List.map_map]; rfl
          rw [hrew, hsum_conv, List.map_map]
          refine congrArg List.sum (List.map_congr_left (fun idx _ => ?_))
          simp only [Function.comp_def]
          have hd1 : 1 ≤ d := by have := idx.isLt; omega
          obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
          have hcomm : discreteConv (fun j => f0 j * (trialCellMidpoint j : ℝ) ^ e)
              (fun j => f1 j * (trialCellMidpoint j : ℝ) ^ (rest.get idx)) =
              discreteConv (fun j => f1 j * (trialCellMidpoint j : ℝ) ^ (rest.get idx))
              (fun j => f0 j * (trialCellMidpoint j : ℝ) ^ e) :=
            funext (discreteConv_comm _ _)
          rw [discreteConv_assoc, hcomm, ← discreteConv_assoc]; rfl
        have hfin_succ : ((List.finRange (rest.length + 1)).map (fun idx : Fin (rest.length + 1) =>
            discreteConv (fun j => f1 j * (trialCellMidpoint j : ℝ) ^ ((e :: rest).get idx))
              (blockConv d f0 ((e :: rest).eraseIdx idx.val)) r)).sum =
            discreteConv (fun j => f1 j * (trialCellMidpoint j : ℝ) ^ e) (blockConv d f0 rest) r +
            ((List.finRange rest.length).map (fun idx : Fin rest.length =>
              discreteConv (fun j => f1 j * (trialCellMidpoint j : ℝ) ^ (rest.get idx))
                (blockConv d f0 (e :: rest.eraseIdx idx.val)) r)).sum := by
          rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]; rfl
        rw [h1, h2, hfin_succ]; ring
      have hbc : (fun ε => blockConv (d + 1) (fun j => f0 j + ε * f1 j) (e :: rest) r) =
          (fun ε => discreteConv (fun j => (f0 j + ε * f1 j) * (trialCellMidpoint j : ℝ) ^ e)
            (blockConv d (fun j => f0 j + ε * f1 j) rest) r) := by funext ε; rfl
      rw [hbc, ← hrhs]
      exact hconv

/-- Exact `oneMarkedBlockConv` expansion for any symmetric angular monomial `L : List ℕ`
(proved via differentiation at `ε = 0` of `cellMoment_eq_sum_blockConv`). -/
theorem oneMarkedBlockMoment_eq_sum_oneMarkedBlockConv (d : ℕ) (f0 f1 : ℕ → ℝ) (L : List ℕ) (r : ℕ) :
    (∑ idx : Fin d → Fin (r + 1),
      if (∑ l : Fin d, (idx l).val) = r then
        (∑ k : Fin d, ∏ l : Fin d, if l = k then f1 (idx l).val else f0 (idx l).val) *
          trialAngularCell (L : Multiset ℕ) (fun l => (idx l).val)
      else 0) =
    ((expandSignature d L).map (fun p => p.1 * oneMarkedBlockConv d f0 f1 p.2 r)).sum := by
  have hLHS : HasDerivAt (fun ε : ℝ => cellMoment d (fun j => f0 j + ε * f1 j) (L : Multiset ℕ) r)
      (∑ idx : Fin d → Fin (r + 1),
        if (∑ l : Fin d, (idx l).val) = r then
          (∑ k : Fin d, ∏ l : Fin d, if l = k then f1 (idx l).val else f0 (idx l).val) *
            trialAngularCell (L : Multiset ℕ) (fun l => (idx l).val)
        else 0) 0 := by
    unfold cellMoment
    refine hasDerivAt_finset_sum_zero Finset.univ _ _ (fun idx _ => ?_)
    split_ifs with hsum
    · exact (hasDerivAt_linear_finset_prod_zero Finset.univ
        (fun l => f0 (idx l).val) (fun l => f1 (idx l).val)).mul_const _
    · exact hasDerivAt_const 0 0
  have hRHS : HasDerivAt (fun ε : ℝ =>
      ((expandSignature d L).map (fun p => p.1 * blockConv d (fun j => f0 j + ε * f1 j) p.2 r)).sum)
      (((expandSignature d L).map (fun p => p.1 * oneMarkedBlockConv d f0 f1 p.2 r)).sum) 0 := by
    have hlen : ∀ p ∈ expandSignature d L, p.2.length ≤ d := by
      have haux : ∀ (M : List ℕ) (blocks : List ℕ), blocks.length ≤ d →
          ∀ p ∈ expandFrom d blocks M, p.2.length ≤ d := by
        intro M
        induction M with
        | nil =>
            intro blocks hbl p hp
            simp only [expandFrom, List.mem_singleton] at hp
            subst hp; exact hbl
        | cons e rest ih =>
            intro blocks hbl p hp
            simp only [expandFrom, List.mem_append, List.mem_flatMap] at hp
            rcases hp with h1 | ⟨idx, _, h2⟩
            · split_ifs at h1 with hlt
              · rw [List.mem_map] at h1
                rcases h1 with ⟨q, hq, rfl⟩
                exact ih (e :: blocks) (by simp; omega) q hq
              · simp at h1
            · exact ih (blocks.set idx.val (blocks.get idx + e)) (by simpa [List.length_set] using hbl) p h2
      exact haux L [] (Nat.zero_le d)
    have hlist : ∀ (P : List (ℝ × List ℕ)), (∀ p ∈ P, p.2.length ≤ d) →
        HasDerivAt (fun ε : ℝ => (P.map (fun p => p.1 * blockConv d (fun j => f0 j + ε * f1 j) p.2 r)).sum)
          ((P.map (fun p => p.1 * oneMarkedBlockConv d f0 f1 p.2 r)).sum) 0 := by
      intro P
      induction P with
      | nil => intro _; simp [hasDerivAt_const]
      | cons p ps ih =>
          intro hP
          simp only [List.map_cons, List.sum_cons]
          exact ((hasDerivAt_blockConv f0 f1 p.2 d r (hP p (by simp))).const_mul p.1).add
            (ih (fun q hq => hP q (by simp [hq])))
    exact hlist (expandSignature d L) hlen
  have hfun : (fun ε : ℝ => cellMoment d (fun j => f0 j + ε * f1 j) (L : Multiset ℕ) r) =
      (fun ε : ℝ => ((expandSignature d L).map (fun p => p.1 * blockConv d (fun j => f0 j + ε * f1 j) p.2 r)).sum) :=
    funext (fun ε => cellMoment_eq_sum_blockConv d (fun j => f0 j + ε * f1 j) L r)
  rw [hfun] at hLHS
  exact hLHS.unique hRHS

/-- Helper: general 1-marked quadratic expansion for any `d`-dimensional kernel `K : Fin 11 → ℕ → ℝ`. -/
private lemma kernel_sq_oneMarked_eq_sum (d : ℕ) (K : Fin 11 → ℕ → ℝ) (f0 f1 : ℕ → ℝ) (r : ℕ) :
    (∑ idx : Fin d → Fin (r + 1),
      if (∑ l : Fin d, (idx l).val) = r then
        ((∏ l : Fin d, (trialProfileValue (idx l).val : ℝ) ^ 2) *
          (∑ s : Fin 11, K s r * trialAngularCell (trialAngularSignature s) (fun l => (idx l).val)) ^ 2) *
          (∑ k : Fin d, ∏ l : Fin d, if l = k then f1 (idx l).val else f0 (idx l).val)
      else 0) =
    ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
      K s₁ r * K s₂ r *
        ((expandSignature d (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          p.1 * oneMarkedBlockConv d
            (fun j => f0 j * (trialProfileValue j : ℝ) ^ 2)
            (fun j => f1 j * (trialProfileValue j : ℝ) ^ 2) p.2 r)).sum := by
  have hrew : ∀ idx : Fin d → Fin (r + 1),
      ((∏ l : Fin d, (trialProfileValue (idx l).val : ℝ) ^ 2) *
        (∑ s : Fin 11, K s r * trialAngularCell (trialAngularSignature s) (fun l => (idx l).val)) ^ 2) *
        (∑ k : Fin d, ∏ l : Fin d, if l = k then f1 (idx l).val else f0 (idx l).val) =
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        K s₁ r * K s₂ r *
          ((∑ k : Fin d, ∏ l : Fin d,
            if l = k then f1 (idx l).val * (trialProfileValue (idx l).val : ℝ) ^ 2
            else f0 (idx l).val * (trialProfileValue (idx l).val : ℝ) ^ 2) *
          trialAngularCell ((trialAngularList s₁ ++ trialAngularList s₂ : List ℕ) : Multiset ℕ)
            (fun l => (idx l).val)) := by
    intro idx
    have hprod_in : (∏ l : Fin d, (trialProfileValue (idx l).val : ℝ) ^ 2) *
        (∑ k : Fin d, ∏ l : Fin d, if l = k then f1 (idx l).val else f0 (idx l).val) =
        ∑ k : Fin d, ∏ l : Fin d,
          if l = k then f1 (idx l).val * (trialProfileValue (idx l).val : ℝ) ^ 2
          else f0 (idx l).val * (trialProfileValue (idx l).val : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun l _ => by split_ifs <;> ring)
    have hsq : (∑ s : Fin 11, K s r * trialAngularCell (trialAngularSignature s) (fun l => (idx l).val)) ^ 2 =
        ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          K s₁ r * K s₂ r *
            trialAngularCell ((trialAngularList s₁ ++ trialAngularList s₂ : List ℕ) : Multiset ℕ)
              (fun l => (idx l).val) := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₂ _ => ?_))
      have hang : trialAngularCell (trialAngularSignature s₁) (fun l => (idx l).val) *
          trialAngularCell (trialAngularSignature s₂) (fun l => (idx l).val) =
          trialAngularCell ((trialAngularList s₁ ++ trialAngularList s₂ : List ℕ) : Multiset ℕ)
            (fun l => (idx l).val) := by
        unfold trialAngularCell angularMonomial
        rw [trialAngularSignature_eq_coe s₁, trialAngularSignature_eq_coe s₂,
          ← Multiset.coe_add, Multiset.map_add, Multiset.prod_add]
      rw [← hang]; ring
    calc ((∏ l : Fin d, (trialProfileValue (idx l).val : ℝ) ^ 2) *
            (∑ s : Fin 11, K s r * trialAngularCell (trialAngularSignature s) (fun l => (idx l).val)) ^ 2) *
            (∑ k : Fin d, ∏ l : Fin d, if l = k then f1 (idx l).val else f0 (idx l).val)
        = (∑ s : Fin 11, K s r * trialAngularCell (trialAngularSignature s) (fun l => (idx l).val)) ^ 2 *
            ((∏ l : Fin d, (trialProfileValue (idx l).val : ℝ) ^ 2) *
              (∑ k : Fin d, ∏ l : Fin d, if l = k then f1 (idx l).val else f0 (idx l).val)) := by ring
      _ = (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
            K s₁ r * K s₂ r *
              trialAngularCell ((trialAngularList s₁ ++ trialAngularList s₂ : List ℕ) : Multiset ℕ)
                (fun l => (idx l).val)) *
            (∑ k : Fin d, ∏ l : Fin d,
              if l = k then f1 (idx l).val * (trialProfileValue (idx l).val : ℝ) ^ 2
              else f0 (idx l).val * (trialProfileValue (idx l).val : ℝ) ^ 2) := by rw [hsq, hprod_in]
      _ = _ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun s₁ _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun s₂ _ => by ring)
  have h1 : (∑ idx : Fin d → Fin (r + 1),
      if (∑ l : Fin d, (idx l).val) = r then
        ((∏ l : Fin d, (trialProfileValue (idx l).val : ℝ) ^ 2) *
          (∑ s : Fin 11, K s r * trialAngularCell (trialAngularSignature s) (fun l => (idx l).val)) ^ 2) *
          (∑ k : Fin d, ∏ l : Fin d, if l = k then f1 (idx l).val else f0 (idx l).val)
      else 0) =
    ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
      K s₁ r * K s₂ r *
        (∑ idx : Fin d → Fin (r + 1),
          if (∑ l : Fin d, (idx l).val) = r then
            (∑ k : Fin d, ∏ l : Fin d,
              if l = k then f1 (idx l).val * (trialProfileValue (idx l).val : ℝ) ^ 2
              else f0 (idx l).val * (trialProfileValue (idx l).val : ℝ) ^ 2) *
            trialAngularCell ((trialAngularList s₁ ++ trialAngularList s₂ : List ℕ) : Multiset ℕ)
              (fun l => (idx l).val)
          else 0) := by
    have hite : ∀ idx : Fin d → Fin (r + 1),
        (if (∑ l : Fin d, (idx l).val) = r then
          ((∏ l : Fin d, (trialProfileValue (idx l).val : ℝ) ^ 2) *
            (∑ s : Fin 11, K s r * trialAngularCell (trialAngularSignature s) (fun l => (idx l).val)) ^ 2) *
            (∑ k : Fin d, ∏ l : Fin d, if l = k then f1 (idx l).val else f0 (idx l).val)
        else 0) =
        ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          if (∑ l : Fin d, (idx l).val) = r then
            K s₁ r * K s₂ r *
              ((∑ k : Fin d, ∏ l : Fin d,
                if l = k then f1 (idx l).val * (trialProfileValue (idx l).val : ℝ) ^ 2
                else f0 (idx l).val * (trialProfileValue (idx l).val : ℝ) ^ 2) *
              trialAngularCell ((trialAngularList s₁ ++ trialAngularList s₂ : List ℕ) : Multiset ℕ)
                (fun l => (idx l).val))
          else 0 := by
      intro idx
      split_ifs
      · exact hrew idx
      · simp
    simp_rw [hite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s₁ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s₂ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun idx _ => by split_ifs <;> ring)
  rw [h1]
  refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₂ _ => ?_))
  rw [oneMarkedBlockMoment_eq_sum_oneMarkedBlockConv d
    (fun j => f0 j * (trialProfileValue j : ℝ) ^ 2)
    (fun j => f1 j * (trialProfileValue j : ℝ) ^ 2)
    (trialAngularList s₁ ++ trialAngularList s₂) r]

/-- Direct `OuterRoot` (`trialPolyCell ^ 2`) expansion into `oneMarkedBlockConv` for any 1-marked
40-coordinate weights `f0, f1`. -/
theorem outerRoot_oneMarked_eq_sum (f0 f1 : ℕ → ℝ) (r : ℕ) :
    (∑ idx : Fin 40 → Fin (r + 1),
      if (∑ l : Fin 40, (idx l).val) = r then
        ((∏ l : Fin 40, (trialProfileValue (idx l).val : ℝ) ^ 2) *
          trialPolyCell (fun l => (idx l).val) ^ 2) *
          (∑ k : Fin 40, ∏ l : Fin 40, if l = k then f1 (idx l).val else f0 (idx l).val)
      else 0) =
    ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
      trialRadialVal s₁ r * trialRadialVal s₂ r *
        ((expandSignature 40 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          p.1 * oneMarkedBlockConv 40
            (fun j => f0 j * (trialProfileValue j : ℝ) ^ 2)
            (fun j => f1 j * (trialProfileValue j : ℝ) ^ 2) p.2 r)).sum := by
  rw [← kernel_sq_oneMarked_eq_sum 40 trialRadialVal f0 f1 r]
  refine Finset.sum_congr rfl (fun idx _ => ?_)
  split_ifs with hsum
  · unfold trialPolyCell; rw [hsum]
  · rfl

private lemma outerShellPrefix_one_eq_kernel (y : Fin 39 → ℕ) :
    outerShellPrefix 1 y =
      (∏ l : Fin 39, (trialProfileValue (y l) : ℝ)) * (1 / (10000000000 : ℝ)) *
        ∑ s : Fin 11, trialKernel01 s (∑ l : Fin 39, y l) *
          trialAngularCell (trialAngularSignature s) y := by
  have hpref : outerShellPrefix 1 y =
      trialShellMarginal (68225 * (trialMesh : ℝ)) (fun r => r ≤ 89196) y +
      trialShellMarginal (49152 * (trialMesh : ℝ)) (fun r => 89196 < r ∧ r ≤ 95598) y := rfl
  have h1 := trialShellMarginal_eq_kernel 68225 0 89197 (fun u => u ≤ 89196) (fun u => by omega) y
  have h2 := trialShellMarginal_eq_kernel 49152 89197 95599 (fun u => 89196 < u ∧ u ≤ 95598) (fun u => by omega) y
  simp only [Nat.cast_ofNat] at h1 h2
  rw [hpref]
  unfold trialKernel01 trialKernel0
  rw [h1, h2, ← mul_add, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl (fun s _ => by ring))

private lemma outerShellPrefix_two_eq_kernel (y : Fin 39 → ℕ) :
    outerShellPrefix 2 y =
      (∏ l : Fin 39, (trialProfileValue (y l) : ℝ)) * (1 / (10000000000 : ℝ)) *
        ∑ s : Fin 11, trialKernel012 s (∑ l : Fin 39, y l) *
          trialAngularCell (trialAngularSignature s) y := by
  have hpref : outerShellPrefix 2 y =
      trialShellMarginal (68225 * (trialMesh : ℝ)) (fun r => r ≤ 89196) y +
      trialShellMarginal (49152 * (trialMesh : ℝ)) (fun r => 89196 < r ∧ r ≤ 95598) y +
      trialShellMarginal (46580 * (trialMesh : ℝ)) (fun r => 95598 < r ∧ r ≤ 98263) y := rfl
  have h1 := trialShellMarginal_eq_kernel 68225 0 89197 (fun u => u ≤ 89196) (fun u => by omega) y
  have h2 := trialShellMarginal_eq_kernel 49152 89197 95599 (fun u => 89196 < u ∧ u ≤ 95598) (fun u => by omega) y
  have h3 := trialShellMarginal_eq_kernel 46580 95599 98264 (fun u => 95598 < u ∧ u ≤ 98263) (fun u => by omega) y
  simp only [Nat.cast_ofNat] at h1 h2 h3
  rw [hpref]
  unfold trialKernel012 trialKernel01 trialKernel0
  rw [h1, h2, h3, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl (fun s _ => by ring))

/-- Direct `InnerMass` / `OuterFace1` (`outerShellPrefix 2 ^ 2`) expansion into `oneMarkedBlockConv`
for any 1-marked 39-coordinate weights `f0, f1`. -/
theorem innerMass_oneMarked_eq_sum (f0 f1 : ℕ → ℝ) (r : ℕ) :
    (∑ idx : Fin 39 → Fin (r + 1),
      if (∑ l : Fin 39, (idx l).val) = r then
        outerShellPrefix 2 (fun l => (idx l).val) ^ 2 *
          (∑ k : Fin 39, ∏ l : Fin 39, if l = k then f1 (idx l).val else f0 (idx l).val)
      else 0) =
    (1 / (10000000000 : ℝ)) ^ 2 *
    ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
      trialKernel012 s₁ r * trialKernel012 s₂ r *
        ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          p.1 * oneMarkedBlockConv 39
            (fun j => f0 j * (trialProfileValue j : ℝ) ^ 2)
            (fun j => f1 j * (trialProfileValue j : ℝ) ^ 2) p.2 r)).sum := by
  rw [← kernel_sq_oneMarked_eq_sum 39 trialKernel012 f0 f1 r, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun idx _ => ?_)
  split_ifs with hsum
  · rw [outerShellPrefix_two_eq_kernel (fun l => (idx l).val), hsum, mul_pow, mul_pow, Finset.prod_pow]
    ring
  · ring

/-- Direct `OuterFace0` (`outerShellPrefix 1 ^ 2 + outerShellPrefix 2 ^ 2`) expansion into
`oneMarkedBlockConv` for any 1-marked 39-coordinate weights `f0, f1`. -/
theorem outerFace0_oneMarked_eq_sum (f0 f1 : ℕ → ℝ) (r : ℕ) :
    (∑ idx : Fin 39 → Fin (r + 1),
      if (∑ l : Fin 39, (idx l).val) = r then
        (outerShellPrefix 1 (fun l => (idx l).val) ^ 2 +
          outerShellPrefix 2 (fun l => (idx l).val) ^ 2) *
          (∑ k : Fin 39, ∏ l : Fin 39, if l = k then f1 (idx l).val else f0 (idx l).val)
      else 0) =
    (1 / (10000000000 : ℝ)) ^ 2 *
    ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
      (trialKernel01 s₁ r * trialKernel01 s₂ r + trialKernel012 s₁ r * trialKernel012 s₂ r) *
        ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          p.1 * oneMarkedBlockConv 39
            (fun j => f0 j * (trialProfileValue j : ℝ) ^ 2)
            (fun j => f1 j * (trialProfileValue j : ℝ) ^ 2) p.2 r)).sum := by
  have h1 : (∑ idx : Fin 39 → Fin (r + 1),
      if (∑ l : Fin 39, (idx l).val) = r then
        outerShellPrefix 1 (fun l => (idx l).val) ^ 2 *
          (∑ k : Fin 39, ∏ l : Fin 39, if l = k then f1 (idx l).val else f0 (idx l).val)
      else 0) =
    (1 / (10000000000 : ℝ)) ^ 2 *
    ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
      trialKernel01 s₁ r * trialKernel01 s₂ r *
        ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          p.1 * oneMarkedBlockConv 39
            (fun j => f0 j * (trialProfileValue j : ℝ) ^ 2)
            (fun j => f1 j * (trialProfileValue j : ℝ) ^ 2) p.2 r)).sum := by
    rw [← kernel_sq_oneMarked_eq_sum 39 trialKernel01 f0 f1 r, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun idx _ => ?_)
    split_ifs with hsum
    · rw [outerShellPrefix_one_eq_kernel (fun l => (idx l).val), hsum, mul_pow, mul_pow, Finset.prod_pow]
      ring
    · ring
  have hsplit : (∑ idx : Fin 39 → Fin (r + 1),
      if (∑ l : Fin 39, (idx l).val) = r then
        (outerShellPrefix 1 (fun l => (idx l).val) ^ 2 +
          outerShellPrefix 2 (fun l => (idx l).val) ^ 2) *
          (∑ k : Fin 39, ∏ l : Fin 39, if l = k then f1 (idx l).val else f0 (idx l).val)
      else 0) =
      (∑ idx : Fin 39 → Fin (r + 1),
        if (∑ l : Fin 39, (idx l).val) = r then
          outerShellPrefix 1 (fun l => (idx l).val) ^ 2 *
            (∑ k : Fin 39, ∏ l : Fin 39, if l = k then f1 (idx l).val else f0 (idx l).val)
        else 0) +
      (∑ idx : Fin 39 → Fin (r + 1),
        if (∑ l : Fin 39, (idx l).val) = r then
          outerShellPrefix 2 (fun l => (idx l).val) ^ 2 *
            (∑ k : Fin 39, ∏ l : Fin 39, if l = k then f1 (idx l).val else f0 (idx l).val)
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun idx _ => by split_ifs <;> ring)
  rw [hsplit, h1, innerMass_oneMarked_eq_sum f0 f1 r, ← mul_add]
  refine congrArg ((1 / (10000000000 : ℝ)) ^ 2 * ·) ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun s₁ _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun s₂ _ => ?_)
  set C : ℝ := ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
    p.1 * oneMarkedBlockConv 39
      (fun j => f0 j * (trialProfileValue j : ℝ) ^ 2)
      (fun j => f1 j * (trialProfileValue j : ℝ) ^ 2) p.2 r)).sum
  ring

private lemma sum_prod_fin_eq_discreteConvPow {d : ℕ} (w : ℕ → ℝ) (r : ℕ) :
    (∑ idx : Fin d → Fin (r + 1),
      if (∑ l : Fin d, (idx l).val) = r then ∏ l : Fin d, w (idx l).val else 0) =
    discreteConvPow w d r := by
  have h := cellMoment_eq_sum_blockConv d w ([] : List ℕ) r
  unfold cellMoment at h
  simp only [Multiset.coe_nil, trialAngularCell, angularMonomial, Multiset.map_zero,
    Multiset.prod_zero, mul_one, expandSignature, expandFrom, List.map_singleton,
    List.sum_singleton, one_mul, blockConv] at h
  exact h

private lemma sum_prod_one_special_eq_discreteConv {d : ℕ} (w0 wA : ℕ → ℝ)
    (k : Fin (d + 1)) (r : ℕ) :
    (∑ idx : Fin (d + 1) → Fin (r + 1),
      if (∑ l : Fin (d + 1), (idx l).val) = r then
        ∏ l : Fin (d + 1), if l = k then wA (idx l).val else w0 (idx l).val
      else 0) =
    discreteConv wA (discreteConvPow w0 d) r := by
  have hsym := oneMarkedBlockMoment_eq_sum_oneMarkedBlockConv (d + 1) w0 wA ([] : List ℕ) r
  simp only [Multiset.coe_nil, trialAngularCell, angularMonomial, Multiset.map_zero,
    Multiset.prod_zero, mul_one, expandSignature, expandFrom, List.map_singleton,
    List.sum_singleton, one_mul, oneMarkedBlockConv, List.length_nil, Nat.zero_le, ↓reduceIte,
    Nat.add_sub_cancel, List.finRange_zero, List.map_nil, List.sum_nil, add_zero, blockConv] at hsym
  have heq_k : ∀ k1 k2 : Fin (d + 1),
      (∑ idx : Fin (d + 1) → Fin (r + 1),
        if (∑ l : Fin (d + 1), (idx l).val) = r then
          ∏ l : Fin (d + 1), if l = k1 then wA (idx l).val else w0 (idx l).val
        else 0) =
      (∑ idx : Fin (d + 1) → Fin (r + 1),
        if (∑ l : Fin (d + 1), (idx l).val) = r then
          ∏ l : Fin (d + 1), if l = k2 then wA (idx l).val else w0 (idx l).val
        else 0) := by
    intro k1 k2
    let σ := Equiv.swap k1 k2
    refine Finset.sum_nbij (fun idx => idx ∘ σ) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i1 _ i2 _ heq
      funext l
      have h := congrFun heq (σ l)
      simpa [σ] using h
    · intro idx _
      refine ⟨idx ∘ σ, Finset.mem_univ _, ?_⟩
      funext l; simp [σ]
    · intro idx _
      have hsum : (∑ l : Fin (d + 1), (idx (σ l)).val) = ∑ l : Fin (d + 1), (idx l).val :=
        Equiv.sum_comp σ (fun l => (idx l).val)
      dsimp only [Function.comp_apply]
      simp only [hsum]
      split_ifs
      · refine (Equiv.prod_comp σ (fun l => if l = k1 then wA (idx l).val else w0 (idx l).val)).symm.trans ?_
        refine Finset.prod_congr rfl (fun l _ => ?_)
        have hiff : σ l = k1 ↔ l = k2 := by
          constructor
          · intro h; have := congrArg σ h; simpa [σ] using this
          · intro h; subst h; simp [σ]
        by_cases h : l = k2
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (mt hiff.mp h), if_neg h]
      · rfl
  have hsum_eq : (∑ idx : Fin (d + 1) → Fin (r + 1),
      if (∑ l : Fin (d + 1), (idx l).val) = r then
        ∑ j : Fin (d + 1), ∏ l : Fin (d + 1), if l = j then wA (idx l).val else w0 (idx l).val
      else 0) =
    ((d + 1 : ℕ) : ℝ) * (∑ idx : Fin (d + 1) → Fin (r + 1),
      if (∑ l : Fin (d + 1), (idx l).val) = r then
        ∏ l : Fin (d + 1), if l = k then wA (idx l).val else w0 (idx l).val
      else 0) := by
    have hite : ∀ idx : Fin (d + 1) → Fin (r + 1),
        (if (∑ l : Fin (d + 1), (idx l).val) = r then
          ∑ j : Fin (d + 1), ∏ l : Fin (d + 1), if l = j then wA (idx l).val else w0 (idx l).val
        else 0) =
        ∑ j : Fin (d + 1), if (∑ l : Fin (d + 1), (idx l).val) = r then
          ∏ l : Fin (d + 1), if l = j then wA (idx l).val else w0 (idx l).val
        else 0 := fun idx => by split_ifs <;> simp
    simp_rw [hite]
    rw [Finset.sum_comm]
    have hconst : ∀ j : Fin (d + 1),
        (∑ idx : Fin (d + 1) → Fin (r + 1),
          if (∑ l : Fin (d + 1), (idx l).val) = r then
            ∏ l : Fin (d + 1), if l = j then wA (idx l).val else w0 (idx l).val
          else 0) =
        (∑ idx : Fin (d + 1) → Fin (r + 1),
          if (∑ l : Fin (d + 1), (idx l).val) = r then
            ∏ l : Fin (d + 1), if l = k then wA (idx l).val else w0 (idx l).val
          else 0) := fun j => heq_k j k
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_eq] at hsym
  have hd_pos : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  exact mul_left_cancel₀ hd_pos hsym

/-- Exact `kind = 2` 3-partition radial sum bridge: reduces the 3-partition combinatorial sum
(from `choose_sum_three_eq`) to `threePartitionConv d w0 w1 w2 w3 r` for any `d ≥ 3`. -/
theorem threePartition_sum_eq_threePartitionConv {d : ℕ} (hd : 3 ≤ d)
    (w0 w1 w2 w3 : ℕ → ℝ) (r : ℕ) :
    (∑ idx : Fin d → Fin (r + 1),
      if (∑ l : Fin d, (idx l).val) = r then
        (∑ k : Fin d, ∏ l : Fin d, if l = k then w3 (idx l).val else w0 (idx l).val) +
        (∑ k₁ : Fin d, ∑ k₂ : Fin d, if k₁ ≠ k₂ then
          ∏ l : Fin d, if l = k₁ then w2 (idx l).val else if l = k₂ then w1 (idx l).val else w0 (idx l).val
          else 0) +
        (∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d, if k₁ < k₂ ∧ k₂ < k₃ then
          ∏ l : Fin d, if l = k₁ ∨ l = k₂ ∨ l = k₃ then w1 (idx l).val else w0 (idx l).val
          else 0)
      else 0) =
    threePartitionConv d w0 w1 w2 w3 r := by
  -- Proof via `(w0 + ε₁ w1 + ε₂ w2 + ε₃ w3)^d` multilinear extraction or direct `Fin` peeling:
  -- We peel the 3 terms independently using `sum_prod_one_special_eq_discreteConv`!
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hd
  set D := 3 + d'
  have hsplit : (∑ idx : Fin D → Fin (r + 1),
      if (∑ l : Fin D, (idx l).val) = r then
        (∑ k : Fin D, ∏ l : Fin D, if l = k then w3 (idx l).val else w0 (idx l).val) +
        (∑ k₁ : Fin D, ∑ k₂ : Fin D, if k₁ ≠ k₂ then
          ∏ l : Fin D, if l = k₁ then w2 (idx l).val else if l = k₂ then w1 (idx l).val else w0 (idx l).val
          else 0) +
        (∑ k₁ : Fin D, ∑ k₂ : Fin D, ∑ k₃ : Fin D, if k₁ < k₂ ∧ k₂ < k₃ then
          ∏ l : Fin D, if l = k₁ ∨ l = k₂ ∨ l = k₃ then w1 (idx l).val else w0 (idx l).val
          else 0)
      else 0) =
    (∑ idx : Fin D → Fin (r + 1),
      if (∑ l : Fin D, (idx l).val) = r then
        ∑ k : Fin D, ∏ l : Fin D, if l = k then w3 (idx l).val else w0 (idx l).val
      else 0) +
    (∑ idx : Fin D → Fin (r + 1),
      if (∑ l : Fin D, (idx l).val) = r then
        ∑ k₁ : Fin D, ∑ k₂ : Fin D, if k₁ ≠ k₂ then
          ∏ l : Fin D, if l = k₁ then w2 (idx l).val else if l = k₂ then w1 (idx l).val else w0 (idx l).val
          else 0
      else 0) +
    (∑ idx : Fin D → Fin (r + 1),
      if (∑ l : Fin D, (idx l).val) = r then
        ∑ k₁ : Fin D, ∑ k₂ : Fin D, ∑ k₃ : Fin D, if k₁ < k₂ ∧ k₂ < k₃ then
          ∏ l : Fin D, if l = k₁ ∨ l = k₂ ∨ l = k₃ then w1 (idx l).val else w0 (idx l).val
          else 0
      else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun idx _ => by split_ifs <;> ring)
  rw [hsplit]
  unfold threePartitionConv
  -- Term 1: `(3)` partition
  have hT1 : (∑ idx : Fin D → Fin (r + 1),
      if (∑ l : Fin D, (idx l).val) = r then
        ∑ k : Fin D, ∏ l : Fin D, if l = k then w3 (idx l).val else w0 (idx l).val
      else 0) = (D : ℝ) * discreteConv w3 (discreteConvPow w0 (D - 1)) r := by
    have h := oneMarkedBlockMoment_eq_sum_oneMarkedBlockConv D w0 w3 ([] : List ℕ) r
    simp only [Multiset.coe_nil, trialAngularCell, angularMonomial, Multiset.map_zero,
      Multiset.prod_zero, mul_one, expandSignature, expandFrom, List.map_singleton,
      List.sum_singleton, one_mul, oneMarkedBlockConv, List.length_nil, Nat.zero_le, ↓reduceIte,
      Nat.sub_zero, List.finRange_zero, List.map_nil, List.sum_nil, add_zero, blockConv] at h
    exact h
  -- Helper 1: fixed-coordinate peeling in `Fin (n + 1) → Fin (m + 1)`
  have hpeel : ∀ {n : ℕ} (g_head : ℕ → ℝ) (g_tail : (Fin n → ℕ) → ℝ) (m : ℕ),
      (∑ idx : Fin (n + 1) → Fin (m + 1),
        if (∑ l : Fin (n + 1), (idx l).val) = m then
          g_head (idx 0).val * g_tail (fun j => (idx j.succ).val)
        else 0) =
      ∑ a ∈ Finset.range (m + 1), g_head a *
        (∑ tail : Fin n → Fin (m - a + 1),
          if (∑ j : Fin n, (tail j).val) = m - a then
            g_tail (fun j => (tail j).val)
          else 0) := by
    intro n g_head g_tail m
    have hstep1 : (∑ idx : Fin (n + 1) → Fin (m + 1),
        if (∑ l : Fin (n + 1), (idx l).val) = m then
          g_head (idx 0).val * g_tail (fun j => (idx j.succ).val)
        else 0) =
      ∑ a : Fin (m + 1), g_head a.val *
        (∑ tail : Fin n → Fin (m + 1),
          if (∑ j : Fin n, (tail j).val) = m - a.val ∧ a.val ≤ m then
            g_tail (fun j => (tail j).val)
          else 0) := by
      simp_rw [Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_nbij (fun idx => (idx 0, fun j : Fin n => idx j.succ)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i1 _ i2 _ heq
        rcases Prod.mk.inj heq with ⟨h0, hs⟩
        funext l; refine Fin.cases h0 (fun j => congrFun hs j) l
      · intro p _
        refine ⟨Fin.cons p.1 p.2, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
        ext <;> simp
      · intro idx _
        rw [Fin.sum_univ_succ]
        have ha : (idx 0).val ≤ m := Nat.lt_succ_iff.mp (idx 0).isLt
        have hiff : (idx 0).val + ∑ j : Fin n, (idx j.succ).val = m ↔
            (∑ j : Fin n, (idx j.succ).val) = m - (idx 0).val ∧ (idx 0).val ≤ m := by omega
        by_cases h : (idx 0).val + ∑ j : Fin n, (idx j.succ).val = m
        · simp [h, hiff.mp h]
        · have hn : ¬ ((∑ j : Fin n, (idx j.succ).val) = m - (idx 0).val ∧ (idx 0).val ≤ m) :=
            fun h' => h (hiff.mpr h')
          simp [h, hn]
    rw [hstep1, Fin.sum_univ_eq_sum_range (fun a => g_head a *
      (∑ tail : Fin n → Fin (m + 1),
        if (∑ j : Fin n, (tail j).val) = m - a ∧ a ≤ m then
          g_tail (fun j => (tail j).val)
        else 0)) (m + 1)]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    congr 1
    simp only [ham, and_true, ← Finset.sum_filter]
    refine Finset.sum_nbij (fun (tail : Fin n → Fin (m + 1)) (j : Fin n) =>
        (⟨min (tail j).val (m - a), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (m - a + 1))) ?_ ?_ ?_ ?_
    · intro tail htail
      rw [Finset.mem_filter] at htail ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hle : ∀ j : Fin n, (tail j).val ≤ m - a := fun j =>
        (Finset.single_le_sum (f := fun j => (tail j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans htail.2.le
      have hcongr : ∑ j : Fin n, min (tail j).val (m - a) = ∑ j : Fin n, (tail j).val :=
        Finset.sum_congr rfl (fun j _ => Nat.min_eq_left (hle j))
      simpa [hcongr] using htail.2
    · intro t1 ht1 t2 ht2 heq
      simp only [Finset.mem_coe, Finset.mem_filter] at ht1 ht2
      have hle1 : ∀ j : Fin n, (t1 j).val ≤ m - a := fun j =>
        (Finset.single_le_sum (f := fun j => (t1 j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans ht1.2.le
      have hle2 : ∀ j : Fin n, (t2 j).val ≤ m - a := fun j =>
        (Finset.single_le_sum (f := fun j => (t2 j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans ht2.2.le
      funext j
      apply Fin.ext
      have hj := congrArg Fin.val (congrFun heq j)
      dsimp only at hj
      rw [Nat.min_eq_left (hle1 j), Nat.min_eq_left (hle2 j)] at hj
      exact hj
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_filter] at hu
      refine ⟨fun j => ⟨(u j).val, by have := (u j).isLt; omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hu.2⟩
      · funext j
        apply Fin.ext
        have hle : (u j).val ≤ m - a := Nat.lt_succ_iff.mp (u j).isLt
        simpa using Nat.min_eq_left hle
    · intro tail htail
      rw [Finset.mem_filter] at htail
      have hle : ∀ j : Fin n, (tail j).val ≤ m - a := fun j =>
        (Finset.single_le_sum (f := fun j => (tail j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans htail.2.le
      congr 1; funext j; exact (Nat.min_eq_left (hle j)).symm
  -- Helper 2: coordinate permutation invariance
  have hperm : ∀ (σ : Equiv.Perm (Fin D)) (F : Fin D → ℕ → ℝ),
      (∑ idx : Fin D → Fin (r + 1),
        if (∑ l : Fin D, (idx l).val) = r then ∏ l : Fin D, F l (idx l).val else 0) =
      (∑ idx : Fin D → Fin (r + 1),
        if (∑ l : Fin D, (idx l).val) = r then ∏ l : Fin D, F (σ l) (idx l).val else 0) := by
    intro σ F
    refine Finset.sum_nbij (fun idx => idx ∘ σ) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i1 _ i2 _ heq
      funext l
      have h := congrFun heq (σ.symm l)
      simpa using h
    · intro idx _
      refine ⟨idx ∘ σ.symm, Finset.mem_univ _, ?_⟩
      funext l; simp
    · intro idx _
      dsimp only [Function.comp_apply]
      simp only [Equiv.sum_comp σ (fun l => (idx l).val)]
      split_ifs
      · exact (Equiv.prod_comp σ (fun l => F l (idx l).val)).symm
      · rfl
  -- Term 2: `(2, 1)` partition
  have hT2_single : ∀ (k₁ k₂ : Fin D), k₁ ≠ k₂ →
      (∑ idx : Fin D → Fin (r + 1),
        if (∑ l : Fin D, (idx l).val) = r then
          ∏ l : Fin D, if l = k₁ then w2 (idx l).val else if l = k₂ then w1 (idx l).val else w0 (idx l).val
        else 0) =
      discreteConv w2 (discreteConv w1 (discreteConvPow w0 (D - 2))) r := by
    intro k₁ k₂ hne
    let p0 : Fin D := ⟨0, by omega⟩
    let p1 : Fin D := ⟨1, by omega⟩
    have hp01 : p0 ≠ p1 := by intro h; have := congrArg Fin.val h; simp [p0, p1] at this
    let σ₁ : Equiv.Perm (Fin D) := Equiv.swap p0 k₁
    let σ₂ : Equiv.Perm (Fin D) := Equiv.swap p1 (σ₁.symm k₂)
    let σ : Equiv.Perm (Fin D) := σ₂.trans σ₁
    have hσ0 : σ p0 = k₁ := by
      have hne0 : p0 ≠ σ₁.symm k₂ := by
        intro h; apply hne
        have := congrArg σ₁ h; simp [σ₁] at this; exact this
      dsimp only [σ, σ₂, σ₁]
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hp01 hne0, Equiv.swap_apply_left]
    have hσ1 : σ p1 = k₂ := by
      dsimp only [σ, σ₂]
      rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]
    rw [hperm σ (fun l j => if l = k₁ then w2 j else if l = k₂ then w1 j else w0 j)]
    have hrew : ∀ (idx : Fin D → Fin (r + 1)),
        (∏ l : Fin D, if σ l = k₁ then w2 (idx l).val else if σ l = k₂ then w1 (idx l).val else w0 (idx l).val) =
        w2 (idx ⟨0, by omega⟩).val * (w1 (idx ⟨1, by omega⟩).val *
          ∏ j : Fin (D - 2), w0 (idx ⟨j.val + 2, by omega⟩).val) := by
      intro idx
      have hD_eq : D = (D - 2) + 2 := by omega
      have hprod_fin : ∀ (f : Fin D → ℝ),
          (∏ l : Fin D, f l) = f p0 * (f p1 * ∏ j : Fin (D - 2), f ⟨j.val + 2, by omega⟩) := by
        intro f
        have hstepA : (∏ l : Fin D, f l) = f ⟨0, by omega⟩ *
            ∏ m : Fin (D - 1), f ⟨m.val + 1, by omega⟩ := by
          have := Fin.prod_univ_succ (n := D - 1) (fun l : Fin (D - 1 + 1) => f ⟨l.val, by omega⟩)
          have h1 : (∏ l : Fin D, f l) = ∏ l : Fin (D - 1 + 1), f ⟨l.val, by omega⟩ :=
            Finset.prod_nbij (fun l => ⟨l.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun _ _ => rfl)
          rw [h1, this]; rfl
        have hstepB : (∏ m : Fin (D - 1), f ⟨m.val + 1, by omega⟩) = f ⟨1, by omega⟩ *
            ∏ j : Fin (D - 2), f ⟨j.val + 2, by omega⟩ := by
          have := Fin.prod_univ_succ (n := D - 2) (fun m : Fin (D - 2 + 1) => f ⟨m.val + 1, by omega⟩)
          have h1 : (∏ m : Fin (D - 1), f ⟨m.val + 1, by omega⟩) =
              ∏ m : Fin (D - 2 + 1), f ⟨m.val + 1, by omega⟩ :=
            Finset.prod_nbij (fun m => ⟨m.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun _ _ => rfl)
          rw [h1, this]; rfl
        rw [hstepA, hstepB]
      rw [hprod_fin]
      simp only [hσ0, hσ1, ↓reduceIte, hne.symm]
      congr 2
      refine Finset.prod_congr rfl (fun j _ => ?_)
      have hne0 : σ ⟨j.val + 2, by omega⟩ ≠ k₁ := by
        intro h; have := σ.injective (h.trans hσ0.symm)
        have hv := congrArg Fin.val this; simp [p0] at hv
      have hne1 : σ ⟨j.val + 2, by omega⟩ ≠ k₂ := by
        intro h; have := σ.injective (h.trans hσ1.symm)
        have hv := congrArg Fin.val this; simp [p1] at hv
      simp [hne0, hne1]
    simp_rw [hrew]
    -- Cast `Fin D` to `Fin ((D - 2) + 1 + 1)` and apply `hpeel` twice!
    have hcast1 : (∑ idx : Fin D → Fin (r + 1),
        if (∑ l : Fin D, (idx l).val) = r then
          w2 (idx ⟨0, by omega⟩).val * (w1 (idx ⟨1, by omega⟩).val *
            ∏ j : Fin (D - 2), w0 (idx ⟨j.val + 2, by omega⟩).val)
        else 0) =
      (∑ idx : Fin (D - 1 + 1) → Fin (r + 1),
        if (∑ l : Fin (D - 1 + 1), (idx l).val) = r then
          w2 (idx 0).val * (w1 (idx (Fin.succ ⟨0, by omega⟩)).val *
            ∏ j : Fin (D - 2), w0 (idx (Fin.succ ⟨j.val + 1, by omega⟩)).val)
        else 0) := by
      refine Finset.sum_nbij (fun idx l => idx ⟨l.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i1 _ i2 _ heq; funext l; exact congrFun heq ⟨l.val, by omega⟩
      · intro idx _; refine ⟨fun l => idx ⟨l.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
      · intro idx _
        have hs : (∑ l : Fin D, (idx l).val) = ∑ l : Fin (D - 1 + 1), (idx ⟨l.val, by omega⟩).val :=
          Finset.sum_nbij (fun l => ⟨l.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩) (fun _ _ => rfl)
        rw [hs]; rfl
    rw [hcast1, hpeel (n := D - 1) w2 (fun tail => w1 (tail ⟨0, by omega⟩) *
        ∏ j : Fin (D - 2), w0 (tail ⟨j.val + 1, by omega⟩)) r]
    unfold discreteConv
    refine Finset.sum_congr rfl (fun a _ => ?_)
    congr 1
    have hcast2 : (∑ tail : Fin (D - 1) → Fin (r - a + 1),
        if (∑ j : Fin (D - 1), (tail j).val) = r - a then
          w1 (tail ⟨0, by omega⟩).val * ∏ j : Fin (D - 2), w0 (tail ⟨j.val + 1, by omega⟩).val
        else 0) =
      (∑ tail : Fin (D - 2 + 1) → Fin (r - a + 1),
        if (∑ j : Fin (D - 2 + 1), (tail j).val) = r - a then
          w1 (tail 0).val * ∏ j : Fin (D - 2), w0 (tail j.succ).val
        else 0) := by
      refine Finset.sum_nbij (fun tail j => tail ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i1 _ i2 _ heq; funext l; exact congrFun heq ⟨l.val, by omega⟩
      · intro tail _; refine ⟨fun l => tail ⟨l.val, by omega⟩, Finset.mem_univ _, rfl⟩
      · intro tail _
        have hs : (∑ j : Fin (D - 1), (tail j).val) = ∑ j : Fin (D - 2 + 1), (tail ⟨j.val, by omega⟩).val :=
          Finset.sum_nbij (fun l => ⟨l.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
        rw [hs]; rfl
    rw [hcast2, hpeel w1 (fun tail => ∏ j : Fin (D - 2), w0 (tail j)) (r - a)]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    congr 1
    exact sum_prod_fin_eq_discreteConvPow w0 (r - a - b)
  have hT2 : (∑ idx : Fin D → Fin (r + 1),
      if (∑ l : Fin D, (idx l).val) = r then
        ∑ k₁ : Fin D, ∑ k₂ : Fin D, if k₁ ≠ k₂ then
          ∏ l : Fin D, if l = k₁ then w2 (idx l).val else if l = k₂ then w1 (idx l).val else w0 (idx l).val
          else 0
      else 0) =
    ((D * (D - 1) : ℕ) : ℝ) * discreteConv w2 (discreteConv w1 (discreteConvPow w0 (D - 2))) r := by
    have hite : ∀ idx : Fin D → Fin (r + 1),
        (if (∑ l : Fin D, (idx l).val) = r then
          ∑ k₁ : Fin D, ∑ k₂ : Fin D, if k₁ ≠ k₂ then
            ∏ l : Fin D, if l = k₁ then w2 (idx l).val else if l = k₂ then w1 (idx l).val else w0 (idx l).val
            else 0
        else 0) =
        ∑ k₁ : Fin D, ∑ k₂ : Fin D, if k₁ ≠ k₂ then
          (if (∑ l : Fin D, (idx l).val) = r then
            ∏ l : Fin D, if l = k₁ then w2 (idx l).val else if l = k₂ then w1 (idx l).val else w0 (idx l).val
          else 0)
        else 0 := fun idx => by split_ifs <;> simp
    simp_rw [hite]
    rw [Finset.sum_comm]
    have hinner : ∀ k₁ : Fin D,
        (∑ idx : Fin D → Fin (r + 1), ∑ k₂ : Fin D, if k₁ ≠ k₂ then
          (if (∑ l : Fin D, (idx l).val) = r then
            ∏ l : Fin D, if l = k₁ then w2 (idx l).val else if l = k₂ then w1 (idx l).val else w0 (idx l).val
          else 0) else 0) =
        ((D - 1 : ℕ) : ℝ) * discreteConv w2 (discreteConv w1 (discreteConvPow w0 (D - 2))) r := by
      intro k₁
      rw [Finset.sum_comm]
      have hterm : ∀ k₂ : Fin D,
          (∑ idx : Fin D → Fin (r + 1), if k₁ ≠ k₂ then
            (if (∑ l : Fin D, (idx l).val) = r then
              ∏ l : Fin D, if l = k₁ then w2 (idx l).val else if l = k₂ then w1 (idx l).val else w0 (idx l).val
            else 0) else 0) =
          if k₁ ≠ k₂ then discreteConv w2 (discreteConv w1 (discreteConvPow w0 (D - 2))) r else 0 := by
        intro k₂
        split_ifs with hne
        · exact hT2_single k₁ k₂ hne
        · simp
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun k₂ : Fin D => k₁ ≠ k₂)).card = D - 1 := by
        have heq : Finset.univ.filter (fun k₂ : Fin D => k₁ ≠ k₂) = Finset.univ.erase k₁ := by
          ext k₂; simp [ne_comm]
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ k₁), Finset.card_univ, Fintype.card_fin]
      rw [hcard]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  -- Term 3: `(1, 1, 1)` partition
  have hT3_single : ∀ (k₁ k₂ k₃ : Fin D), k₁ < k₂ ∧ k₂ < k₃ →
      (∑ idx : Fin D → Fin (r + 1),
        if (∑ l : Fin D, (idx l).val) = r then
          ∏ l : Fin D, if l = k₁ ∨ l = k₂ ∨ l = k₃ then w1 (idx l).val else w0 (idx l).val
        else 0) =
      discreteConv w1 (discreteConv w1 (discreteConv w1 (discreteConvPow w0 (D - 3)))) r := by
    intro k₁ k₂ k₃ ⟨h12, h23⟩
    have h13 : k₁ < k₃ := h12.trans h23
    have hne12 : k₁ ≠ k₂ := h12.ne
    have hne13 : k₁ ≠ k₃ := h13.ne
    have hne23 : k₂ ≠ k₃ := h23.ne
    let p0 : Fin D := ⟨0, by omega⟩
    let p1 : Fin D := ⟨1, by omega⟩
    let p2 : Fin D := ⟨2, by omega⟩
    have hp01 : p0 ≠ p1 := by intro h; have := congrArg Fin.val h; simp [p0, p1] at this
    have hp02 : p0 ≠ p2 := by intro h; have := congrArg Fin.val h; simp [p0, p2] at this
    have hp12 : p1 ≠ p2 := by intro h; have := congrArg Fin.val h; simp [p1, p2] at this
    let σ₁ : Equiv.Perm (Fin D) := Equiv.swap p0 k₁
    let σ₂ : Equiv.Perm (Fin D) := Equiv.swap p1 (σ₁.symm k₂)
    let τ₁₂ : Equiv.Perm (Fin D) := σ₂.trans σ₁
    let σ₃ : Equiv.Perm (Fin D) := Equiv.swap p2 (τ₁₂.symm k₃)
    let σ : Equiv.Perm (Fin D) := σ₃.trans τ₁₂
    have hτ0 : τ₁₂ p0 = k₁ := by
      have hne0 : p0 ≠ σ₁.symm k₂ := by
        intro h; apply hne12; have := congrArg σ₁ h; simp [σ₁] at this; exact this
      dsimp only [τ₁₂, σ₂, σ₁]
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hp01 hne0, Equiv.swap_apply_left]
    have hτ1 : τ₁₂ p1 = k₂ := by
      dsimp only [τ₁₂, σ₂]
      rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]
    have hσ0 : σ p0 = k₁ := by
      have hne0 : p0 ≠ τ₁₂.symm k₃ := by
        intro h; apply hne13; have := congrArg τ₁₂ h; rw [hτ0, Equiv.apply_symm_apply] at this; exact this
      dsimp only [σ, σ₃]
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hp02 hne0, hτ0]
    have hσ1 : σ p1 = k₂ := by
      have hne1 : p1 ≠ τ₁₂.symm k₃ := by
        intro h; apply hne23; have := congrArg τ₁₂ h; rw [hτ1, Equiv.apply_symm_apply] at this; exact this
      dsimp only [σ, σ₃]
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hp12 hne1, hτ1]
    have hσ2 : σ p2 = k₃ := by
      dsimp only [σ, σ₃]
      rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]
    rw [hperm σ (fun l j => if l = k₁ ∨ l = k₂ ∨ l = k₃ then w1 j else w0 j)]
    have hrew : ∀ (idx : Fin D → Fin (r + 1)),
        (∏ l : Fin D, if σ l = k₁ ∨ σ l = k₂ ∨ σ l = k₃ then w1 (idx l).val else w0 (idx l).val) =
        w1 (idx ⟨0, by omega⟩).val * (w1 (idx ⟨1, by omega⟩).val * (w1 (idx ⟨2, by omega⟩).val *
          ∏ j : Fin (D - 3), w0 (idx ⟨j.val + 3, by omega⟩).val)) := by
      intro idx
      have hprod_fin : ∀ (f : Fin D → ℝ),
          (∏ l : Fin D, f l) = f p0 * (f p1 * (f p2 * ∏ j : Fin (D - 3), f ⟨j.val + 3, by omega⟩)) := by
        intro f
        have hA : (∏ l : Fin D, f l) = f ⟨0, by omega⟩ * ∏ m : Fin (D - 1), f ⟨m.val + 1, by omega⟩ := by
          have := Fin.prod_univ_succ (n := D - 1) (fun l : Fin (D - 1 + 1) => f ⟨l.val, by omega⟩)
          have h1 : (∏ l : Fin D, f l) = ∏ l : Fin (D - 1 + 1), f ⟨l.val, by omega⟩ :=
            Finset.prod_nbij (fun l => ⟨l.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
          rw [h1, this]; rfl
        have hB : (∏ m : Fin (D - 1), f ⟨m.val + 1, by omega⟩) =
            f ⟨1, by omega⟩ * ∏ m : Fin (D - 2), f ⟨m.val + 2, by omega⟩ := by
          have := Fin.prod_univ_succ (n := D - 2) (fun m : Fin (D - 2 + 1) => f ⟨m.val + 1, by omega⟩)
          have h1 : (∏ m : Fin (D - 1), f ⟨m.val + 1, by omega⟩) =
              ∏ m : Fin (D - 2 + 1), f ⟨m.val + 1, by omega⟩ :=
            Finset.prod_nbij (fun m => ⟨m.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
          rw [h1, this]; rfl
        have hC : (∏ m : Fin (D - 2), f ⟨m.val + 2, by omega⟩) =
            f ⟨2, by omega⟩ * ∏ j : Fin (D - 3), f ⟨j.val + 3, by omega⟩ := by
          have := Fin.prod_univ_succ (n := D - 3) (fun m : Fin (D - 3 + 1) => f ⟨m.val + 2, by omega⟩)
          have h1 : (∏ m : Fin (D - 2), f ⟨m.val + 2, by omega⟩) =
              ∏ m : Fin (D - 3 + 1), f ⟨m.val + 2, by omega⟩ :=
            Finset.prod_nbij (fun m => ⟨m.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
          rw [h1, this]; rfl
        rw [hA, hB, hC]
      rw [hprod_fin]
      simp only [hσ0, hσ1, hσ2, true_or, or_true, ↓reduceIte]
      congr 3
      refine Finset.prod_congr rfl (fun j _ => ?_)
      have hne0 : σ ⟨j.val + 3, by omega⟩ ≠ k₁ := by
        intro h; have := congrArg Fin.val (σ.injective (h.trans hσ0.symm)); simp [p0] at this
      have hne1 : σ ⟨j.val + 3, by omega⟩ ≠ k₂ := by
        intro h; have := congrArg Fin.val (σ.injective (h.trans hσ1.symm)); simp [p1] at this
      have hne2 : σ ⟨j.val + 3, by omega⟩ ≠ k₃ := by
        intro h; have := congrArg Fin.val (σ.injective (h.trans hσ2.symm)); simp [p2] at this
      simp [hne0, hne1, hne2]
    simp_rw [hrew]
    have hcast1 : (∑ idx : Fin D → Fin (r + 1),
        if (∑ l : Fin D, (idx l).val) = r then
          w1 (idx ⟨0, by omega⟩).val * (w1 (idx ⟨1, by omega⟩).val * (w1 (idx ⟨2, by omega⟩).val *
            ∏ j : Fin (D - 3), w0 (idx ⟨j.val + 3, by omega⟩).val))
        else 0) =
      (∑ idx : Fin (D - 1 + 1) → Fin (r + 1),
        if (∑ l : Fin (D - 1 + 1), (idx l).val) = r then
          w1 (idx 0).val * (w1 (idx (Fin.succ ⟨0, by omega⟩)).val * (w1 (idx (Fin.succ ⟨1, by omega⟩)).val *
            ∏ j : Fin (D - 3), w0 (idx (Fin.succ ⟨j.val + 2, by omega⟩)).val))
        else 0) := by
      refine Finset.sum_nbij (fun idx l => idx ⟨l.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i1 _ i2 _ heq; funext l; exact congrFun heq ⟨l.val, by omega⟩
      · intro idx _; refine ⟨fun l => idx ⟨l.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
      · intro idx _
        have hs : (∑ l : Fin D, (idx l).val) = ∑ l : Fin (D - 1 + 1), (idx ⟨l.val, by omega⟩).val :=
          Finset.sum_nbij (fun l => ⟨l.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩) (fun _ _ => rfl)
        rw [hs]; rfl
    rw [hcast1, hpeel (n := D - 1) w1 (fun tail => w1 (tail ⟨0, by omega⟩) * (w1 (tail ⟨1, by omega⟩) *
        ∏ j : Fin (D - 3), w0 (tail ⟨j.val + 2, by omega⟩))) r]
    unfold discreteConv
    refine Finset.sum_congr rfl (fun a _ => ?_)
    congr 1
    have hcast2 : (∑ tail : Fin (D - 1) → Fin (r - a + 1),
        if (∑ j : Fin (D - 1), (tail j).val) = r - a then
          w1 (tail ⟨0, by omega⟩).val * (w1 (tail ⟨1, by omega⟩).val *
            ∏ j : Fin (D - 3), w0 (tail ⟨j.val + 2, by omega⟩).val)
        else 0) =
      (∑ tail : Fin (D - 2 + 1) → Fin (r - a + 1),
        if (∑ j : Fin (D - 2 + 1), (tail j).val) = r - a then
          w1 (tail 0).val * (w1 (tail (Fin.succ ⟨0, by omega⟩)).val *
            ∏ j : Fin (D - 3), w0 (tail (Fin.succ ⟨j.val + 1, by omega⟩)).val)
        else 0) := by
      refine Finset.sum_nbij (fun tail j => tail ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i1 _ i2 _ heq; funext l; exact congrFun heq ⟨l.val, by omega⟩
      · intro tail _; refine ⟨fun l => tail ⟨l.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
      · intro tail _
        have hs : (∑ j : Fin (D - 1), (tail j).val) = ∑ j : Fin (D - 2 + 1), (tail ⟨j.val, by omega⟩).val :=
          Finset.sum_nbij (fun l => ⟨l.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩) (fun _ _ => rfl)
        rw [hs]; rfl
    rw [hcast2, hpeel (n := D - 2) w1 (fun tail => w1 (tail ⟨0, by omega⟩) *
        ∏ j : Fin (D - 3), w0 (tail ⟨j.val + 1, by omega⟩)) (r - a)]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    congr 1
    have hcast3 : (∑ tail : Fin (D - 2) → Fin (r - a - b + 1),
        if (∑ j : Fin (D - 2), (tail j).val) = r - a - b then
          w1 (tail ⟨0, by omega⟩).val * ∏ j : Fin (D - 3), w0 (tail ⟨j.val + 1, by omega⟩).val
        else 0) =
      (∑ tail : Fin (D - 3 + 1) → Fin (r - a - b + 1),
        if (∑ j : Fin (D - 3 + 1), (tail j).val) = r - a - b then
          w1 (tail 0).val * ∏ j : Fin (D - 3), w0 (tail j.succ).val
        else 0) := by
      refine Finset.sum_nbij (fun tail j => tail ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i1 _ i2 _ heq; funext l; exact congrFun heq ⟨l.val, by omega⟩
      · intro tail _; refine ⟨fun l => tail ⟨l.val, by omega⟩, Finset.mem_univ _, rfl⟩
      · intro tail _
        have hs : (∑ j : Fin (D - 2), (tail j).val) = ∑ j : Fin (D - 3 + 1), (tail ⟨j.val, by omega⟩).val :=
          Finset.sum_nbij (fun l => ⟨l.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
        rw [hs]; rfl
    rw [hcast3, hpeel w1 (fun tail => ∏ j : Fin (D - 3), w0 (tail j)) (r - a - b)]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    congr 1
    exact sum_prod_fin_eq_discreteConvPow w0 (r - a - b - c)
  have hT3 : (∑ idx : Fin D → Fin (r + 1),
      if (∑ l : Fin D, (idx l).val) = r then
        ∑ k₁ : Fin D, ∑ k₂ : Fin D, ∑ k₃ : Fin D, if k₁ < k₂ ∧ k₂ < k₃ then
          ∏ l : Fin D, if l = k₁ ∨ l = k₂ ∨ l = k₃ then w1 (idx l).val else w0 (idx l).val
          else 0
      else 0) =
    ((D * (D - 1) * (D - 2) / 6 : ℕ) : ℝ) *
      discreteConv w1 (discreteConv w1 (discreteConv w1 (discreteConvPow w0 (D - 3)))) r := by
    set V : ℝ := discreteConv w1 (discreteConv w1 (discreteConv w1 (discreteConvPow w0 (D - 3)))) r
    have hite : ∀ idx : Fin D → Fin (r + 1),
        (if (∑ l : Fin D, (idx l).val) = r then
          ∑ k₁ : Fin D, ∑ k₂ : Fin D, ∑ k₃ : Fin D, if k₁ < k₂ ∧ k₂ < k₃ then
            ∏ l : Fin D, if l = k₁ ∨ l = k₂ ∨ l = k₃ then w1 (idx l).val else w0 (idx l).val
            else 0
        else 0) =
        ∑ k₁ : Fin D, ∑ k₂ : Fin D, ∑ k₃ : Fin D, if k₁ < k₂ ∧ k₂ < k₃ then
          (if (∑ l : Fin D, (idx l).val) = r then
            ∏ l : Fin D, if l = k₁ ∨ l = k₂ ∨ l = k₃ then w1 (idx l).val else w0 (idx l).val
          else 0)
        else 0 := fun idx => by split_ifs <;> simp
    simp_rw [hite]
    rw [Finset.sum_comm]
    have h1 : ∀ k₁ : Fin D,
        (∑ idx : Fin D → Fin (r + 1), ∑ k₂ : Fin D, ∑ k₃ : Fin D, if k₁ < k₂ ∧ k₂ < k₃ then
          (if (∑ l : Fin D, (idx l).val) = r then
            ∏ l : Fin D, if l = k₁ ∨ l = k₂ ∨ l = k₃ then w1 (idx l).val else w0 (idx l).val
          else 0) else 0) =
        ∑ k₂ : Fin D, ∑ k₃ : Fin D, if k₁ < k₂ ∧ k₂ < k₃ then V else 0 := by
      intro k₁
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k₂ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k₃ _ => ?_)
      split_ifs with hlt
      · exact hT3_single k₁ k₂ k₃ hlt
      · simp
    simp_rw [h1]
    have hcount_nat : ∀ n : ℕ,
        (∑ k₁ : Fin n, ∑ k₂ : Fin n, ∑ k₃ : Fin n, if k₁ < k₂ ∧ k₂ < k₃ then (1 : ℕ) else 0) =
        n * (n - 1) * (n - 2) / 6 := by
      intro n
      induction n with
      | zero => rfl
      | succ m ih =>
        have hsplit_succ : (∑ k₁ : Fin (m + 1), ∑ k₂ : Fin (m + 1), ∑ k₃ : Fin (m + 1),
            if k₁ < k₂ ∧ k₂ < k₃ then (1 : ℕ) else 0) =
          (∑ k₁ : Fin m, ∑ k₂ : Fin m, ∑ k₃ : Fin m, if k₁ < k₂ ∧ k₂ < k₃ then (1 : ℕ) else 0) +
          (∑ k₁ : Fin m, ∑ k₂ : Fin m, if k₁ < k₂ then (1 : ℕ) else 0) := by
          rw [Fin.sum_univ_castSucc]
          have hlast1 : (∑ k₂ : Fin (m + 1), ∑ k₃ : Fin (m + 1),
              if Fin.last m < k₂ ∧ k₂ < k₃ then (1 : ℕ) else 0) = 0 := by
            refine Finset.sum_eq_zero (fun k₂ _ => Finset.sum_eq_zero (fun k₃ _ => ?_))
            have hnot : ¬ (Fin.last m < k₂) := not_lt.mpr (Fin.le_last k₂)
            simp [hnot]
          rw [hlast1, add_zero]
          have hinner2 : ∀ k₁ : Fin m,
              (∑ k₂ : Fin (m + 1), ∑ k₃ : Fin (m + 1),
                if k₁.castSucc < k₂ ∧ k₂ < k₃ then (1 : ℕ) else 0) =
              (∑ k₂ : Fin m, ∑ k₃ : Fin m, if k₁ < k₂ ∧ k₂ < k₃ then (1 : ℕ) else 0) +
              (∑ k₂ : Fin m, if k₁ < k₂ then (1 : ℕ) else 0) := by
            intro k₁
            rw [Fin.sum_univ_castSucc]
            have hlast2 : (∑ k₃ : Fin (m + 1),
                if k₁.castSucc < Fin.last m ∧ Fin.last m < k₃ then (1 : ℕ) else 0) = 0 := by
              refine Finset.sum_eq_zero (fun k₃ _ => ?_)
              have hnot : ¬ (Fin.last m < k₃) := not_lt.mpr (Fin.le_last k₃)
              simp [hnot]
            rw [hlast2, add_zero, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun k₂ _ => ?_)
            rw [Fin.sum_univ_castSucc]
            congr 1
            have hlt_last : k₂.castSucc < Fin.last m := Fin.castSucc_lt_last k₂
            simp [Fin.castSucc_lt_castSucc_iff, hlt_last]
          simp_rw [hinner2, Finset.sum_add_distrib]
        have hpairs : ∀ m : ℕ, (∑ k₁ : Fin m, ∑ k₂ : Fin m, if k₁ < k₂ then (1 : ℕ) else 0) =
            m * (m - 1) / 2 := by
          intro m
          induction m with
          | zero => rfl
          | succ p ihp =>
            rw [Fin.sum_univ_castSucc]
            have hl : (∑ k₂ : Fin (p + 1), if Fin.last p < k₂ then (1 : ℕ) else 0) = 0 :=
              Finset.sum_eq_zero (fun k₂ _ => by simp [not_lt.mpr (Fin.le_last k₂)])
            rw [hl, add_zero]
            have hi : ∀ k₁ : Fin p, (∑ k₂ : Fin (p + 1), if k₁.castSucc < k₂ then (1 : ℕ) else 0) =
                (∑ k₂ : Fin p, if k₁ < k₂ then (1 : ℕ) else 0) + 1 := by
              intro k₁
              rw [Fin.sum_univ_castSucc]
              simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, ↓reduceIte]
            simp_rw [hi, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one, ihp]
            cases p with
            | zero => rfl
            | succ q =>
              have h2 : 2 ∣ (q + 1) * q := by
                rcases Nat.even_or_odd q with ⟨t, rfl⟩ | ⟨t, rfl⟩
                · exact ⟨(2 * t + 1) * t, by ring⟩
                · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
              have hmul2 : 2 * ((q + 1) * (q + 1 - 1) / 2 + (q + 1)) = (q + 1 + 1) * (q + 1 + 1 - 1) := by
                simp only [Nat.add_sub_cancel]
                rw [mul_add, Nat.mul_div_cancel' h2]; ring
              have hdiv2 := congrArg (· / 2) hmul2
              simpa [Nat.mul_div_right _ (by omega : 0 < 2)] using hdiv2
        rw [hsplit_succ, ih, hpairs m]
        have h6 : 6 ∣ m * (m - 1) * (m - 2) := by
          rcases Nat.lt_or_ge m 2 with hm | hm
          · interval_cases m <;> simp
          · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hm
            have hmod : (q + 2) * (q + 1) * q % 6 = 0 := by
              have h6' : q % 6 < 6 := Nat.mod_lt q (by omega)
              have hmul : ((q + 2) * (q + 1) * q) % 6 =
                  (((q % 6 + 2) * (q % 6 + 1)) * (q % 6)) % 6 := by
                simp [Nat.mul_mod, Nat.add_mod]
              rw [hmul]
              generalize q % 6 = r at h6'
              interval_cases r <;> rfl
            have hcomm : (2 + q) * (2 + q - 1) * (2 + q - 2) = (q + 2) * (q + 1) * q := by
              have h1 : 2 + q - 1 = q + 1 := by omega
              have h2 : 2 + q - 2 = q := by omega
              rw [h1, h2]; ring
            rw [hcomm]
            exact Nat.dvd_of_mod_eq_zero hmod
        have h2 : 2 ∣ m * (m - 1) := by
          rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨t * (2 * t - 1), by ring⟩
          · exact ⟨(2 * t + 1) * t, by simp; ring⟩
        have h6' : 6 ∣ (m + 1) * m * (m - 1) := by
          cases m with
          | zero => simp
          | succ q =>
            have hmod : ((q + 2) * (q + 1) * q) % 6 = 0 := by
              have hlt : q % 6 < 6 := Nat.mod_lt q (by omega)
              have hmul : ((q + 2) * (q + 1) * q) % 6 =
                  (((q % 6 + 2) * (q % 6 + 1)) * (q % 6)) % 6 := by
                simp [Nat.mul_mod, Nat.add_mod]
              rw [hmul]
              generalize q % 6 = r at hlt
              interval_cases r <;> rfl
            exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.add_sub_cancel] using hmod)
        have hmul6 : 6 * (m * (m - 1) * (m - 2) / 6 + m * (m - 1) / 2) = (m + 1) * m * (m - 1) := by
          rw [mul_add, Nat.mul_div_cancel' h6]
          have h2' : 6 * (m * (m - 1) / 2) = 3 * (m * (m - 1)) := by
            have := Nat.mul_div_cancel' h2; omega
          rw [h2']
          cases m with
          | zero => simp
          | succ q =>
            cases q with
            | zero => simp
            | succ p =>
              have hsub2 : p + 1 + 1 - 2 = p := by omega
              rw [hsub2]; simp only [Nat.add_sub_cancel]; ring
        have hdiv6 := congrArg (· / 6) hmul6
        simpa [Nat.mul_div_right _ (by omega : 0 < 6)] using hdiv6
    have hV : (∑ k₁ : Fin D, ∑ k₂ : Fin D, ∑ k₃ : Fin D, if k₁ < k₂ ∧ k₂ < k₃ then V else 0) =
        ((∑ k₁ : Fin D, ∑ k₂ : Fin D, ∑ k₃ : Fin D, if k₁ < k₂ ∧ k₂ < k₃ then (1 : ℕ) else 0 : ℕ) : ℝ) * V := by
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k₁ _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k₂ _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k₃ _ => by split_ifs <;> simp)
    rw [hV, hcount_nat D]
  rw [hT1, hT2, hT3]

end MarkedAndPartitionPolynomialBridges

end PrimeGap186
