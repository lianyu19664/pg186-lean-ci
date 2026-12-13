import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHBounds

open scoped BigOperators
open Real Complex

namespace PrimeGap186

section MergedTupleReduction

/-- Insert a natural number into a sorted list of natural numbers. -/
def insertSortedNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSortedNat x ys

/-- Insertion sort on `List ℕ`. -/
def sortNatList : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertSortedNat x (sortNatList xs)

lemma insertSortedNat_perm (x : ℕ) : ∀ L : List ℕ, (insertSortedNat x L).Perm (x :: L)
  | [] => List.Perm.refl _
  | y :: ys => by
      unfold insertSortedNat
      split_ifs
      · exact List.Perm.refl _
      · exact (List.Perm.cons y (insertSortedNat_perm x ys)).trans (List.Perm.swap x y ys)

lemma sortNatList_perm : ∀ L : List ℕ, (sortNatList L).Perm L
  | [] => List.Perm.refl _
  | x :: xs => (insertSortedNat_perm x (sortNatList xs)).trans (List.Perm.cons x (sortNatList_perm xs))

lemma blockGenPoly_sortNatList (C : ℕ) (B : List ℕ) (z : ℂ) :
    blockGenPoly C (sortNatList B) z = blockGenPoly C B z :=
  blockGenPoly_perm C (sortNatList_perm B) z

/-- Exact natural-number counterpart of `expandFrom`. -/
def expandFromNat (d : ℕ) : List ℕ → List ℕ → List (ℕ × List ℕ)
  | blocks, [] => [(1, blocks)]
  | blocks, e :: rest =>
      (if blocks.length < d then
        (expandFromNat d (e :: blocks) rest).map (fun p => ((d - blocks.length) * p.1, p.2))
      else []) ++
      (List.finRange blocks.length).flatMap (fun idx =>
        expandFromNat d (blocks.set idx.val (blocks.get idx + e)) rest)

/-- Exact natural-number counterpart of `expandSignature`. -/
def expandSignatureNat (d : ℕ) (L : List ℕ) : List (ℕ × List ℕ) :=
  expandFromNat d [] L

lemma expandFrom_eq_map_nat (d : ℕ) :
    ∀ (L blocks : List ℕ),
      expandFrom d blocks L = (expandFromNat d blocks L).map (fun p => ((p.1 : ℝ), p.2))
  | [], blocks => by simp only [expandFrom, expandFromNat, List.map_cons, List.map_nil, Nat.cast_one]
  | e :: rest, blocks => by
      simp only [expandFrom, expandFromNat, List.map_append]
      congr 1
      · by_cases hlt : blocks.length < d
        · simp only [hlt, ↓reduceIte, List.map_map, Function.comp_def]
          rw [expandFrom_eq_map_nat d rest (e :: blocks), List.map_map]
          refine List.map_congr_left (fun p _ => ?_)
          simp only [Function.comp_def, Prod.mk.injEq, and_true]
          have hsub : ((d - blocks.length : ℕ) : ℝ) = (d : ℝ) - (blocks.length : ℝ) :=
            Nat.cast_sub hlt.le
          rw [Nat.cast_mul, hsub]
        · simp only [hlt, ↓reduceIte, List.map_nil]
      · rw [List.map_flatMap]
        refine List.flatMap_congr (fun idx _ => ?_)
        exact expandFrom_eq_map_nat d rest (blocks.set idx.val (blocks.get idx + e))

lemma expandSignature_eq_map_nat (d : ℕ) (L : List ℕ) :
    expandSignature d L = (expandSignatureNat d L).map (fun p => ((p.1 : ℝ), p.2)) :=
  expandFrom_eq_map_nat d L []

/-- Degree-`k` integer coefficient of the product of radial polynomials for `(s₁, s₂)`. -/
def radialPairCoeff (s₁ s₂ : Fin 11) (k : ℕ) : ℤ :=
  ((List.finRange 7).flatMap (fun d₁ =>
    (List.finRange 7).map (fun d₂ =>
      if d₁.val + d₂.val = k then trialCoefficientInteger s₁ d₁ * trialCoefficientInteger s₂ d₂ else 0))).sum

/-- Degree-0..12 integer coefficient list for a pair `(s₁, s₂)` scaled by `mult`. -/
def scaledRadialPairCoeffs (mult : ℕ) (s₁ s₂ : Fin 11) : List ℤ :=
  (List.range 13).map (fun k => (mult : ℤ) * radialPairCoeff s₁ s₂ k)

lemma scaledRadialPairCoeffs_length (mult : ℕ) (s₁ s₂ : Fin 11) :
    (scaledRadialPairCoeffs mult s₁ s₂).length = 13 := by
  simp only [scaledRadialPairCoeffs, List.length_map, List.length_range]

private lemma list_mul_sum {R : Type*} [Semiring R] (a : R) (L : List R) :
    a * L.sum = (L.map (fun x => a * x)).sum := by
  induction L with
  | nil => simp only [List.sum_nil, mul_zero, List.map_nil]
  | cons x xs ih => simp only [List.sum_cons, mul_add, List.map_cons, ih]

private lemma list_sum_flatMap {α M : Type*} [AddCommMonoid M] (L : List α) (f : α → List M) :
    (L.flatMap f).sum = (L.map (fun a => (f a).sum)).sum := by
  induction L with
  | nil => rfl
  | cons a as ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

lemma list_finRange_sum_eq {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  rw [← List.sum_toFinset f (List.nodup_finRange n)]
  have h : (List.finRange n).toFinset = Finset.univ := by
    ext i
    simp only [List.mem_toFinset, List.mem_finRange, Finset.mem_univ]
  rw [h]

lemma radialPairCoeff_eq_sum (s₁ s₂ : Fin 11) (k : ℕ) :
    radialPairCoeff s₁ s₂ k =
      ∑ d₁ : Fin 7, ∑ d₂ : Fin 7,
        if d₁.val + d₂.val = k then trialCoefficientInteger s₁ d₁ * trialCoefficientInteger s₂ d₂ else 0 := by
  unfold radialPairCoeff
  rw [list_sum_flatMap]
  rw [list_finRange_sum_eq (fun d₁ : Fin 7 =>
    ((List.finRange 7).map (fun d₂ : Fin 7 =>
      if d₁.val + d₂.val = k then trialCoefficientInteger s₁ d₁ * trialCoefficientInteger s₂ d₂ else 0)).sum)]
  refine Finset.sum_congr rfl (fun d₁ _ => ?_)
  exact list_finRange_sum_eq (fun d₂ : Fin 7 =>
    if d₁.val + d₂.val = k then trialCoefficientInteger s₁ d₁ * trialCoefficientInteger s₂ d₂ else 0)

lemma radial_pair_sum_eq_range13 (s₁ s₂ : Fin 11) (Q : ℕ → ℂ) :
    (∑ d₁ : Fin 7, ∑ d₂ : Fin 7,
      (((trialCoefficientInteger s₁ d₁ : ℝ) / 10000000000) *
        ((trialCoefficientInteger s₂ d₂ : ℝ) / 10000000000) : ℂ) * Q (d₁.val + d₂.val)) =
      (1 / ((100000000000000000000 : ℝ) : ℂ)) *
        ((List.range 13).map (fun k => ((radialPairCoeff s₁ s₂ k : ℤ) : ℂ) * Q k)).sum := by
  have hrange : ((List.range 13).map (fun k => ((radialPairCoeff s₁ s₂ k : ℤ) : ℂ) * Q k)).sum =
      ∑ k ∈ Finset.range 13, ((radialPairCoeff s₁ s₂ k : ℤ) : ℂ) * Q k := by
    rw [← List.sum_toFinset _ (List.nodup_range)]
    rfl
  rw [hrange]
  have hinner : ∑ k ∈ Finset.range 13, ((radialPairCoeff s₁ s₂ k : ℤ) : ℂ) * Q k =
      ∑ d₁ : Fin 7, ∑ d₂ : Fin 7,
        (((trialCoefficientInteger s₁ d₁ * trialCoefficientInteger s₂ d₂ : ℤ) : ℂ) * Q (d₁.val + d₂.val)) := by
    have h1 : ∀ k ∈ Finset.range 13,
        ((radialPairCoeff s₁ s₂ k : ℤ) : ℂ) * Q k =
          ∑ d₁ : Fin 7, ∑ d₂ : Fin 7,
            (if d₁.val + d₂.val = k then
              ((trialCoefficientInteger s₁ d₁ * trialCoefficientInteger s₂ d₂ : ℤ) : ℂ) * Q k
            else 0) := by
      intro k _
      rw [radialPairCoeff_eq_sum]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun d₁ _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun d₂ _ => ?_)
      split_ifs <;> simp only [zero_mul]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d₁ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d₂ _ => ?_)
    have hlt : d₁.val + d₂.val ∈ Finset.range 13 := by
      rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (d₁.val + d₂.val)]
    · simp only [↓reduceIte]
    · intro k _ hne; simp only [hne.symm, ↓reduceIte]
    · intro hnot; exact absurd hlt hnot
  rw [hinner, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d₁ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d₂ _ => ?_)
  push_cast
  ring

/-- Pointwise addition of two integer coefficient lists. -/
def addCoeffLists (a b : List ℤ) : List ℤ :=
  List.zipWith (· + ·) a b

/-- Insert `(B, cs)` into an association list of sorted block tuples, summing coefficients on collision. -/
def insertTupleCoeff (B : List ℕ) (cs : List ℤ) : List (List ℕ × List ℤ) → List (List ℕ × List ℤ)
  | [] => [(B, cs)]
  | (B', cs') :: rest =>
      if B' == B then (B', addCoeffLists cs' cs) :: rest
      else (B', cs') :: insertTupleCoeff B cs rest

/-- Merged table of `(sortedBlockTuple, degree0To12IntCoeffs)` across all 121 pairs `(s₁, s₂)`. -/
def mergedTrialTuples : List (List ℕ × List ℤ) :=
  (List.finRange 11).foldl (fun acc s₁ =>
    (List.finRange 11).foldl (fun acc' s₂ =>
      (expandSignatureNat 40 (trialAngularList s₁ ++ trialAngularList s₂)).foldl (fun acc'' p =>
        insertTupleCoeff (sortNatList p.2) (scaledRadialPairCoeffs p.1 s₁ s₂) acc'') acc') acc) []

/-- Evaluate a single `(B, cs)` entry given radial DFT weights `Q` and block polynomials `Bval`. -/
def evalMergedEntry (Q : ℕ → ℂ) (Bval : List ℕ → ℂ) (entry : List ℕ × List ℤ) : ℂ :=
  ((List.range 13).map (fun k => ((entry.2.getD k 0 : ℤ) : ℂ) * Q k)).sum * Bval entry.1

private lemma addCoeffLists_length {a b : List ℤ} (ha : a.length = 13) (hb : b.length = 13) :
    (addCoeffLists a b).length = 13 := by
  simp only [addCoeffLists, List.length_zipWith, ha, hb, min_self]

private lemma addCoeffLists_getD {a b : List ℤ} (ha : a.length = 13) (hb : b.length = 13)
    {k : ℕ} (hk : k < 13) :
    (addCoeffLists a b).getD k 0 = a.getD k 0 + b.getD k 0 := by
  have h1 : k < a.length := by omega
  have h2 : k < b.length := by omega
  have h3 : k < (List.zipWith (· + ·) a b).length := by
    rw [List.length_zipWith, ha, hb, min_self]; exact hk
  simp only [addCoeffLists, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h3, Option.getD_some, List.getElem_zipWith]

private lemma insertTupleCoeff_mem_len (B : List ℕ) (cs : List ℤ) (hcs : cs.length = 13) :
    ∀ acc : List (List ℕ × List ℤ), (∀ e ∈ acc, e.2.length = 13) →
      ∀ e ∈ insertTupleCoeff B cs acc, e.2.length = 13
  | [], _, e, he => by
      simp only [insertTupleCoeff, List.mem_singleton] at he
      subst he; exact hcs
  | (B', cs') :: rest, hacc, e, he => by
      unfold insertTupleCoeff at he
      split_ifs at he with hbeq
      · simp only [List.mem_cons] at he
        rcases he with rfl | hrest
        · exact addCoeffLists_length (hacc _ (List.mem_cons_self ..)) hcs
        · exact hacc _ (List.mem_cons_of_mem _ hrest)
      · simp only [List.mem_cons] at he
        rcases he with rfl | hrest
        · exact hacc _ (List.mem_cons_self ..)
        · exact insertTupleCoeff_mem_len B cs hcs rest (fun x hx => hacc x (List.mem_cons_of_mem _ hx)) e hrest

private lemma evalMerged_insertTupleCoeff (Q : ℕ → ℂ) (Bval : List ℕ → ℂ)
    (B : List ℕ) (cs : List ℤ) (hcs : cs.length = 13) :
    ∀ (acc : List (List ℕ × List ℤ)), (∀ e ∈ acc, e.2.length = 13) →
      ((insertTupleCoeff B cs acc).map (evalMergedEntry Q Bval)).sum =
        (acc.map (evalMergedEntry Q Bval)).sum + evalMergedEntry Q Bval (B, cs)
  | [], _ => by
      simp only [insertTupleCoeff, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, zero_add]
  | (B', cs') :: rest, hacc => by
      have hcs' : cs'.length = 13 := hacc _ (List.mem_cons_self ..)
      unfold insertTupleCoeff
      split_ifs with hbeq
      · have hBeq : B' = B := beq_iff_eq.mp hbeq
        subst hBeq
        simp only [List.map_cons, List.sum_cons]
        have hsum_add : evalMergedEntry Q Bval (B', addCoeffLists cs' cs) =
            evalMergedEntry Q Bval (B', cs') + evalMergedEntry Q Bval (B', cs) := by
          unfold evalMergedEntry
          rw [← add_mul]
          congr 1
          have hl : ∀ k ∈ List.range 13,
              (((addCoeffLists cs' cs).getD k 0 : ℤ) : ℂ) * Q k =
                ((cs'.getD k 0 : ℤ) : ℂ) * Q k + ((cs.getD k 0 : ℤ) : ℂ) * Q k := by
            intro k hk
            rw [List.mem_range] at hk
            rw [addCoeffLists_getD hcs' hcs hk]
            push_cast; ring
          rw [List.map_congr_left hl]
          clear hl
          induction (List.range 13) with
          | nil => simp only [List.map_nil, List.sum_nil, add_zero]
          | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons, ih]
            ring
        rw [hsum_add]; ring
      · simp only [List.map_cons, List.sum_cons]
        rw [evalMerged_insertTupleCoeff Q Bval B cs hcs rest (fun x hx => hacc x (List.mem_cons_of_mem _ hx))]
        ring

private lemma evalMerged_foldl_insert (Q : ℕ → ℂ) (Bval : List ℕ → ℂ)
    (s₁ s₂ : Fin 11) :
    ∀ (ps : List (ℕ × List ℕ)) (acc : List (List ℕ × List ℤ)),
      (∀ e ∈ acc, e.2.length = 13) →
      (∀ e ∈ ps.foldl (fun acc'' p =>
          insertTupleCoeff (sortNatList p.2) (scaledRadialPairCoeffs p.1 s₁ s₂) acc'') acc,
        e.2.length = 13) ∧
      ((ps.foldl (fun acc'' p =>
          insertTupleCoeff (sortNatList p.2) (scaledRadialPairCoeffs p.1 s₁ s₂) acc'') acc).map
          (evalMergedEntry Q Bval)).sum =
        (acc.map (evalMergedEntry Q Bval)).sum +
        (ps.map (fun p =>
          evalMergedEntry Q Bval (sortNatList p.2, scaledRadialPairCoeffs p.1 s₁ s₂))).sum
  | [], acc, hacc => by
      simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
      exact ⟨hacc, trivial⟩
  | p :: ps, acc, hacc => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hacc1 := insertTupleCoeff_mem_len (sortNatList p.2) (scaledRadialPairCoeffs p.1 s₁ s₂)
        (scaledRadialPairCoeffs_length p.1 s₁ s₂) acc hacc
      have ih := evalMerged_foldl_insert Q Bval s₁ s₂ ps
        (insertTupleCoeff (sortNatList p.2) (scaledRadialPairCoeffs p.1 s₁ s₂) acc) hacc1
      refine ⟨ih.1, ?_⟩
      rw [ih.2, evalMerged_insertTupleCoeff Q Bval (sortNatList p.2)
        (scaledRadialPairCoeffs p.1 s₁ s₂) (scaledRadialPairCoeffs_length p.1 s₁ s₂) acc hacc]
      ring

private lemma evalMerged_foldl_s2 (Q : ℕ → ℂ) (Bval : List ℕ → ℂ) (s₁ : Fin 11) :
    ∀ (L₂ : List (Fin 11)) (acc : List (List ℕ × List ℤ)),
      (∀ e ∈ acc, e.2.length = 13) →
      (∀ e ∈ L₂.foldl (fun acc' s₂ =>
          (expandSignatureNat 40 (trialAngularList s₁ ++ trialAngularList s₂)).foldl (fun acc'' p =>
            insertTupleCoeff (sortNatList p.2) (scaledRadialPairCoeffs p.1 s₁ s₂) acc'') acc') acc,
        e.2.length = 13) ∧
      ((L₂.foldl (fun acc' s₂ =>
          (expandSignatureNat 40 (trialAngularList s₁ ++ trialAngularList s₂)).foldl (fun acc'' p =>
            insertTupleCoeff (sortNatList p.2) (scaledRadialPairCoeffs p.1 s₁ s₂) acc'') acc') acc).map
          (evalMergedEntry Q Bval)).sum =
        (acc.map (evalMergedEntry Q Bval)).sum +
        (L₂.map (fun s₂ =>
          ((expandSignatureNat 40 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
            evalMergedEntry Q Bval (sortNatList p.2, scaledRadialPairCoeffs p.1 s₁ s₂))).sum)).sum
  | [], acc, hacc => by
      simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
      exact ⟨hacc, trivial⟩
  | s₂ :: rest, acc, hacc => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have h1 := evalMerged_foldl_insert Q Bval s₁ s₂
        (expandSignatureNat 40 (trialAngularList s₁ ++ trialAngularList s₂)) acc hacc
      have ih := evalMerged_foldl_s2 Q Bval s₁ rest _ h1.1
      refine ⟨ih.1, ?_⟩
      rw [ih.2, h1.2]; ring

private lemma evalMerged_foldl_s1 (Q : ℕ → ℂ) (Bval : List ℕ → ℂ) :
    ∀ (L₁ : List (Fin 11)) (acc : List (List ℕ × List ℤ)),
      (∀ e ∈ acc, e.2.length = 13) →
      ((L₁.foldl (fun acc s₁ =>
          (List.finRange 11).foldl (fun acc' s₂ =>
            (expandSignatureNat 40 (trialAngularList s₁ ++ trialAngularList s₂)).foldl (fun acc'' p =>
              insertTupleCoeff (sortNatList p.2) (scaledRadialPairCoeffs p.1 s₁ s₂) acc'') acc') acc) acc).map
          (evalMergedEntry Q Bval)).sum =
        (acc.map (evalMergedEntry Q Bval)).sum +
        (L₁.map (fun s₁ =>
          ((List.finRange 11).map (fun s₂ =>
            ((expandSignatureNat 40 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
              evalMergedEntry Q Bval (sortNatList p.2, scaledRadialPairCoeffs p.1 s₁ s₂))).sum)).sum)).sum
  | [], acc, _ => by simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
  | s₁ :: rest, acc, hacc => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have h1 := evalMerged_foldl_s2 Q Bval s₁ (List.finRange 11) acc hacc
      have ih := evalMerged_foldl_s1 Q Bval rest _ h1.1
      rw [ih, h1.2]; ring

private lemma evalMerged_mergedTrialTuples (Q : ℕ → ℂ) (Bval : List ℕ → ℂ) :
    (mergedTrialTuples.map (evalMergedEntry Q Bval)).sum =
      ((List.finRange 11).map (fun s₁ =>
        ((List.finRange 11).map (fun s₂ =>
          ((expandSignatureNat 40 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
            evalMergedEntry Q Bval (sortNatList p.2, scaledRadialPairCoeffs p.1 s₁ s₂))).sum)).sum)).sum := by
  have h := evalMerged_foldl_s1 Q Bval (List.finRange 11) [] (fun _ he => by cases he)
  simp only [List.map_nil, List.sum_nil, zero_add] at h
  exact h

/-- Exact identity rewriting `shellFreqTerm` as a single sum over the merged 77-tuple table. -/
theorem shellFreqTerm_eq_merged (M : ℕ) (σ : ℝ) (A B_end C m : ℕ) :
    shellFreqTerm M σ A B_end C m =
      (1 / ((100000000000000000000 : ℝ) : ℂ)) *
        (mergedTrialTuples.map
          (evalMergedEntry (fun k => radialDFTWeight M σ A B_end k m)
            (fun B => blockGenPoly C B (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m)))).sum := by
  set z : ℂ := Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m
  set Q : ℕ → ℂ := fun k => radialDFTWeight M σ A B_end k m
  set Bval : List ℕ → ℂ := fun B => blockGenPoly C B z
  change shellFreqTerm M σ A B_end C m =
    (1 / ((100000000000000000000 : ℝ) : ℂ)) *
      (mergedTrialTuples.map (evalMergedEntry Q Bval)).sum
  rw [evalMerged_mergedTrialTuples Q Bval]
  rw [list_finRange_sum_eq, Finset.mul_sum]
  unfold shellFreqTerm
  refine Finset.sum_congr rfl (fun s₁ _ => ?_)
  rw [list_finRange_sum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s₂ _ => ?_)
  rw [radial_pair_sum_eq_range13 s₁ s₂ Q]
  rw [expandSignature_eq_map_nat, List.map_map, mul_assoc]
  congr 1
  rw [list_mul_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left (fun p _ => ?_))
  simp only [Function.comp_def, evalMergedEntry]
  rw [show Bval (sortNatList p.2) = Bval p.2 from blockGenPoly_sortNatList C p.2 z]
  have hscale : ((List.range 13).map (fun k =>
      (((scaledRadialPairCoeffs p.1 s₁ s₂).getD k 0 : ℤ) : ℂ) * Q k)).sum =
      (p.1 : ℂ) * ((List.range 13).map (fun k => ((radialPairCoeff s₁ s₂ k : ℤ) : ℂ) * Q k)).sum := by
    rw [list_mul_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left (fun k hk => ?_))
    rw [List.mem_range] at hk
    have hlt : k < ((List.range 13).map (fun k => (p.1 : ℤ) * radialPairCoeff s₁ s₂ k)).length := by
      simp only [List.length_map, List.length_range]; exact hk
    have hget : (scaledRadialPairCoeffs p.1 s₁ s₂).getD k 0 = (p.1 : ℤ) * radialPairCoeff s₁ s₂ k := by
      unfold scaledRadialPairCoeffs
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
        List.getElem_map, List.getElem_range]
    rw [hget]
    simp only [Function.comp_def]
    push_cast; ring
  rw [hscale]
  change (((List.range 13).map (fun k => ((radialPairCoeff s₁ s₂ k : ℤ) : ℂ) * Q k)).sum) *
      ((p.1 : ℂ) * Bval p.2) =
    (p.1 : ℂ) * ((List.range 13).map (fun k => ((radialPairCoeff s₁ s₂ k : ℤ) : ℂ) * Q k)).sum *
      Bval p.2
  ring

/-- Universal norm bound on `shellFreqTerm` factoring out `P_0(z)^34`, valid for any table `T = mergedTrialTuples`
whose block tuples have length at most 6. -/
theorem norm_shellFreqTerm_le_of_P0 {M A B_end C m : ℕ} {σ : ℝ}
    {T : List (List ℕ × List ℤ)} (hT : mergedTrialTuples = T)
    (hlen : ∀ entry ∈ T, entry.1.length ≤ 6)
    {P0_hi : ℝ} (hP0_le : ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m)‖ ≤ P0_hi)
    (hP0_one : P0_hi ≤ 1)
    {Pe_hi : ℕ → ℝ} (hPe_nn : ∀ e, 0 ≤ Pe_hi e)
    (hPe : ∀ e, ‖shellGenPoly C e (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m)‖ ≤ Pe_hi e)
    {Q_hi : ℕ → ℝ} (hQ_nn : ∀ k, 0 ≤ Q_hi k)
    (hQ : ∀ k, ‖radialDFTWeight M σ A B_end k m‖ ≤ Q_hi k) :
    ‖shellFreqTerm M σ A B_end C m‖ ≤
      P0_hi ^ 34 * ((1 / (100000000000000000000 : ℝ)) *
        (T.map (fun entry =>
          ((List.range 13).map (fun k => |(entry.2.getD k 0 : ℝ)| * Q_hi k)).sum *
          (entry.1.map Pe_hi).prod)).sum) := by
  set z : ℂ := Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m
  set Q : ℕ → ℂ := fun k => radialDFTWeight M σ A B_end k m
  have hP0_nn : 0 ≤ P0_hi := (norm_nonneg _).trans hP0_le
  rw [shellFreqTerm_eq_merged, hT, norm_mul]
  have hc_norm : ‖(1 / ((100000000000000000000 : ℝ) : ℂ))‖ = 1 / (100000000000000000000 : ℝ) := by
    rw [one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by norm_num), one_div]
  rw [hc_norm]
  have hsum_bound : ∀ L : List (List ℕ × List ℤ), (∀ entry ∈ L, entry.1.length ≤ 6) →
      ‖(L.map (evalMergedEntry Q (fun B => blockGenPoly C B z))).sum‖ ≤
        P0_hi ^ 34 * (L.map (fun entry =>
          ((List.range 13).map (fun k => |(entry.2.getD k 0 : ℝ)| * Q_hi k)).sum *
          (entry.1.map Pe_hi).prod)).sum := by
    intro L hL
    induction L with
    | nil => simp only [List.map_nil, List.sum_nil, norm_zero, mul_zero, le_refl]
    | cons entry rest ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      refine (norm_add_le _ _).trans (add_le_add ?_ (ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))))
      unfold evalMergedEntry
      rw [norm_mul]
      have hQsum : ‖((List.range 13).map (fun k => ((entry.2.getD k 0 : ℤ) : ℂ) * Q k)).sum‖ ≤
          ((List.range 13).map (fun k => |(entry.2.getD k 0 : ℝ)| * Q_hi k)).sum := by
        induction (List.range 13) with
        | nil => simp only [List.map_nil, List.sum_nil, norm_zero, le_refl]
        | cons k ks ihk =>
          simp only [List.map_cons, List.sum_cons]
          refine (norm_add_le _ _).trans (add_le_add ?_ ihk)
          rw [norm_mul, Complex.norm_intCast]
          exact mul_le_mul_of_nonneg_left (hQ k) (abs_nonneg _)
      have hBbound : ‖blockGenPoly C entry.1 z‖ ≤ P0_hi ^ 34 * (entry.1.map Pe_hi).prod := by
        unfold blockGenPoly
        rw [norm_mul, norm_pow]
        have hlen_e : entry.1.length ≤ 6 := hL entry (List.mem_cons_self ..)
        have hpow_le : ‖shellGenPoly C 0 z‖ ^ (40 - entry.1.length) ≤ P0_hi ^ 34 := by
          calc ‖shellGenPoly C 0 z‖ ^ (40 - entry.1.length)
              ≤ P0_hi ^ (40 - entry.1.length) := pow_le_pow_left₀ (norm_nonneg _) hP0_le _
            _ ≤ P0_hi ^ 34 := pow_le_pow_of_le_one hP0_nn hP0_one (by omega)
        have hprod_le : ‖(entry.1.map (fun e => shellGenPoly C e z)).prod‖ ≤ (entry.1.map Pe_hi).prod := by
          clear hlen_e hpow_le hQsum
          induction entry.1 with
          | nil => simp only [List.map_nil, List.prod_nil, norm_one, le_refl]
          | cons e es ihe =>
            simp only [List.map_cons, List.prod_cons, norm_mul]
            exact mul_le_mul (hPe e) ihe (norm_nonneg _) (hPe_nn e)
        have hprod_nn : 0 ≤ (entry.1.map Pe_hi).prod :=
          (norm_nonneg _).trans hprod_le
        have hmul := mul_le_mul hprod_le hpow_le (pow_nonneg (norm_nonneg _) _) hprod_nn
        linarith only [hmul]
      have hQsum_nn : 0 ≤ ((List.range 13).map (fun k => |(entry.2.getD k 0 : ℝ)| * Q_hi k)).sum :=
        List.sum_nonneg (fun x hx => by
          rw [List.mem_map] at hx
          rcases hx with ⟨k, _, rfl⟩
          exact mul_nonneg (abs_nonneg _) (hQ_nn k))
      have hmul := mul_le_mul hQsum hBbound (norm_nonneg _) hQsum_nn
      linarith only [hmul]
  have h1 := mul_le_mul_of_nonneg_left (hsum_bound T hlen) (by norm_num : (0 : ℝ) ≤ 1 / 100000000000000000000)
  linarith only [h1]

end MergedTupleReduction

section AbelHighFreqTail

/-- `rhoBar C j` is antitone in `j` for `0 < C`. -/
lemma rhoBar_antitone {C : ℕ} (hC : 0 < C) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    rhoBar C j₂ ≤ rhoBar C j₁ := by
  have hc_pos : (0 : ℝ) < (C : ℝ) * (trialMesh : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hC) trialMesh_pos
  have h := trialCellWeight_antitone_j hc_pos hj
  rw [trialCellWeight_eq_mesh_mul_rhoBar, trialCellWeight_eq_mesh_mul_rhoBar] at h
  exact le_of_mul_le_mul_left h trialMesh_pos

/-- `trialProfile t` is nonnegative for `0 ≤ t`. -/
lemma trialProfile_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ trialProfile t := by
  unfold trialProfile
  have h1 : (0 : ℝ) < 1 + t / 100 := by linarith only [ht]
  have h2 : (0 : ℝ) < 1 + (907 / 5 : ℝ) * t := by linarith only [ht]
  positivity

/-- `trialProfile t` is antitone on `[0, ∞)`. -/
lemma trialProfile_antitone {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h : t₁ ≤ t₂) :
    trialProfile t₂ ≤ trialProfile t₁ := by
  unfold trialProfile
  have h1 : (0 : ℝ) < 1 + t₁ / 100 := by linarith only [ht₁]
  have h2 : (0 : ℝ) < 1 + (907 / 5 : ℝ) * t₁ := by linarith only [ht₁]
  have hd1 : (21 / 200 : ℝ) / (1 + t₂ / 100) ≤ (21 / 200 : ℝ) / (1 + t₁ / 100) :=
    div_le_div_of_nonneg_left (by norm_num) h1 (by linarith only [h])
  have hd2 : (179 / 200 : ℝ) / (1 + (907 / 5 : ℝ) * t₂) ≤ (179 / 200 : ℝ) / (1 + (907 / 5 : ℝ) * t₁) :=
    div_le_div_of_nonneg_left (by norm_num) h2 (by linarith only [h])
  linarith only [hd1, hd2]

/-- `normWeight C j` is antitone in `j` for `0 < C`. -/
lemma normWeight_antitone {C : ℕ} (hC : 0 < C) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    normWeight C j₂ ≤ normWeight C j₁ := by
  unfold normWeight
  apply div_le_div_of_nonneg_right _ cNorm_pos.le
  have hrho := rhoBar_antitone hC hj
  have hmid_nn : (0 : ℝ) ≤ (trialCellMidpoint j₁ : ℝ) := by
    unfold trialCellMidpoint; push_cast
    exact mul_nonneg (by positivity) trialMesh_pos.le
  have hmid_le : (trialCellMidpoint j₁ : ℝ) ≤ (trialCellMidpoint j₂ : ℝ) := by
    unfold trialCellMidpoint; push_cast
    have hjr : (j₁ : ℝ) ≤ (j₂ : ℝ) := Nat.cast_le.mpr hj
    exact mul_le_mul_of_nonneg_right (by linarith only [hjr]) trialMesh_pos.le
  have hprof1 : (trialProfileValue j₁ : ℝ) = trialProfile (trialCellMidpoint j₁ : ℝ) := by
    unfold trialProfileValue; exact (trialProfile_ratCast _).symm
  have hprof2 : (trialProfileValue j₂ : ℝ) = trialProfile (trialCellMidpoint j₂ : ℝ) := by
    unfold trialProfileValue; exact (trialProfile_ratCast _).symm
  have hprof_le : (trialProfileValue j₂ : ℝ) ≤ (trialProfileValue j₁ : ℝ) := by
    rw [hprof1, hprof2]; exact trialProfile_antitone hmid_nn hmid_le
  have hprof2_nn : 0 ≤ (trialProfileValue j₂ : ℝ) := by
    rw [hprof2]; exact trialProfile_nonneg (hmid_nn.trans hmid_le)
  have hsq : (trialProfileValue j₂ : ℝ) ^ 2 ≤ (trialProfileValue j₁ : ℝ) ^ 2 :=
    sq_le_sq' (by linarith only [hprof2_nn, hprof_le]) hprof_le
  exact mul_le_mul (mul_le_mul_of_nonneg_left hrho trialMesh_pos.le) hsq
    (sq_nonneg _) (mul_nonneg trialMesh_pos.le (rhoBar_nonneg C j₁))

/-- Abel summation bound on `‖shellGenPoly C 0 z_m‖` for `0 < m < M` and `σ ≥ 0`. -/
theorem norm_shellGenPoly_zero_abel_le {M C m : ℕ} (hC : 0 < C) (hm0 : 0 < m) (hmM : m < M)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m)‖ ≤
      normWeight C 0 / Real.sin (Real.pi * (m : ℝ) / (M : ℝ)) := by
  have hMpos : 0 < M := lt_trans hm0 hmM
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  set θ : ℝ := 2 * Real.pi * (m : ℝ) / (M : ℝ)
  have hθ0 : 0 < θ := by
    dsimp [θ]; positivity
  have hθ2pi : θ < 2 * Real.pi := by
    dsimp [θ]
    have hmr : (m : ℝ) < (M : ℝ) := Nat.cast_lt.mpr hmM
    rw [div_lt_iff₀ hMr]
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    nlinarith only [hmr, hpi]
  have hrew : shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m) =
      ∑ j ∈ Finset.Ico 0 98264,
        ((normWeight C j * Real.exp (-σ * (j : ℝ)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ)) := by
    unfold shellGenPoly genPoly
    rw [Finset.range_eq_Ico]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [pow_zero, mul_one, mul_pow, ← Complex.exp_nat_mul, rootOfUnity_pow]
    push_cast
    have harg1 : (j : ℂ) * -(σ : ℂ) = -(σ : ℂ) * (j : ℂ) := by ring
    have harg2 : (j : ℂ) * ((m : ℂ) * (2 * ↑Real.pi * Complex.I / ↑M)) = Complex.I * (θ : ℂ) * (j : ℂ) := by
      dsimp [θ]; push_cast; ring
    rw [harg1, harg2]
    ring
  rw [hrew]
  have habel := norm_sum_antitone_exp_I_le (J := 0) (N := 98264) (by omega)
    (a := fun j => normWeight C j * Real.exp (-σ * (j : ℝ)))
    (fun j _ _ => mul_nonneg (normWeight_nonneg C j) (Real.exp_pos _).le)
    (fun j _ _ => by
      have hw := normWeight_antitone hC (Nat.le_succ j)
      have he : Real.exp (-σ * ((j + 1 : ℕ) : ℝ)) ≤ Real.exp (-σ * (j : ℝ)) := by
        apply Real.exp_le_exp.mpr
        push_cast; nlinarith only [hσ]
      exact mul_le_mul hw he (Real.exp_pos _).le (normWeight_nonneg C j))
    hθ0 hθ2pi
  have hθhalf : θ / 2 = Real.pi * (m : ℝ) / (M : ℝ) := by dsimp [θ]; ring
  simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, hθhalf,
    (by decide : 0 < 98264), ↓reduceIte] at habel
  exact habel

/-- Elementary sine lower bound `(95/96) * x ≤ sin x` on `[0, 1/4]`. -/
lemma sin_ge_95_96_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    (95 / 96 : ℝ) * x ≤ Real.sin x := by
  have h := (abs_le.mp (sin_taylor5_bound hx0)).1
  have hsq : x ^ 2 ≤ 1 / 16 := by nlinarith only [hx0, hx1]
  have hx5 : 0 ≤ x ^ 5 := pow_nonneg hx0 5
  have hrem : x ^ 7 / 5040 ≤ x ^ 5 / 120 := by
    have h7 : x ^ 7 = x ^ 2 * x ^ 5 := by ring
    have hmul : x ^ 2 * x ^ 5 ≤ (1 / 16 : ℝ) * x ^ 5 := mul_le_mul_of_nonneg_right hsq hx5
    linarith only [h7, hmul, hx5]
  have hlo : x - x ^ 3 / 6 ≤ Real.sin x := by linarith only [h, hrem]
  have h3 : x ^ 3 = x ^ 2 * x := by ring
  have hmul3 : x ^ 2 * x ≤ (1 / 16 : ℝ) * x := mul_le_mul_of_nonneg_right hsq hx0
  linarith only [hlo, h3, hmul3, hx0]

/-- Elementary sine lower bound `0.23 ≤ sin x` on `[1/4, π/2]`. -/
lemma sin_ge_23_100 {x : ℝ} (hx1 : 1 / 4 ≤ x) (hx2 : x ≤ Real.pi / 2) :
    (23 / 100 : ℝ) ≤ Real.sin x := by
  have hmono : Real.sin (1 / 4) ≤ Real.sin x :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [Real.pi_gt_three]) hx2 hx1
  have hbase : (95 / 96 : ℝ) * (1 / 4) ≤ Real.sin (1 / 4) :=
    sin_ge_95_96_mul (by norm_num) (le_refl _)
  linarith only [hmono, hbase]

private lemma sum_Ico_sub_succ (f : ℕ → ℝ) (a : ℕ) :
    ∀ b : ℕ, a ≤ b → ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b
  | 0, h => by
      have ha : a = 0 := by omega
      subst ha
      simp only [Finset.Ico_self, Finset.sum_empty, sub_self]
  | b + 1, h => by
      by_cases hab : a ≤ b
      · rw [Finset.sum_Ico_succ_top hab, sum_Ico_sub_succ f a b hab]
        ring
      · have ha : a = b + 1 := by omega
        subst ha
        simp only [Finset.Ico_self, Finset.sum_empty, sub_self]

/-- Elementary telescoping bound `∑_{m=m_hi}^{m_end-1} (1/m)^p ≤ (1/m_hi)^p + (1/(p-1)) * (1/m_hi)^(p-1)`. -/
lemma sum_inv_pow_le {m_hi m_end p : ℕ} (hm : 1 ≤ m_hi) (hp : 2 ≤ p) :
    ∑ m ∈ Finset.Ico m_hi m_end, (1 / (m : ℝ)) ^ p ≤
      (1 / (m_hi : ℝ)) ^ p + (1 / ((p - 1 : ℕ) : ℝ)) * (1 / (m_hi : ℝ)) ^ (p - 1) := by
  by_cases hle : m_end ≤ m_hi
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    positivity
  · have hlt : m_hi < m_end := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
    apply add_le_add (le_refl _)
    have hstep : ∀ k : ℕ, 1 ≤ k →
        (1 / ((k + 1 : ℕ) : ℝ)) ^ p ≤
          (1 / ((p - 1 : ℕ) : ℝ)) *
            ((1 / (k : ℝ)) ^ (p - 1) - (1 / ((k + 1 : ℕ) : ℝ)) ^ (p - 1)) := by
      intro k hk
      set q : ℕ := p - 1
      have hq1 : 1 ≤ q := by omega
      have hqp : q + 1 = p := by omega
      have hkr : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk1r : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hqr : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      set x : ℝ := 1 / (k : ℝ)
      set y : ℝ := 1 / ((k + 1 : ℕ) : ℝ)
      have hy0 : 0 ≤ y := by dsimp [y]; positivity
      have hyx : y ≤ x := by
        dsimp [x, y]
        exact one_div_le_one_div_of_le hkr (by push_cast; linarith)
      have hgeom : x ^ q - y ^ q = (x - y) * ∑ i ∈ Finset.range q, x ^ i * y ^ (q - 1 - i) := by
        simpa [mul_comm] using (geom_sum₂_mul x y q).symm
      have hsum_ge : (q : ℝ) * y ^ (q - 1) ≤ ∑ i ∈ Finset.range q, x ^ i * y ^ (q - 1 - i) := by
        calc (q : ℝ) * y ^ (q - 1)
            = ∑ _i ∈ Finset.range q, y ^ (q - 1) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ i ∈ Finset.range q, x ^ i * y ^ (q - 1 - i) := by
              refine Finset.sum_le_sum (fun i hi => ?_)
              rw [Finset.mem_range] at hi
              have hpow : y ^ i * y ^ (q - 1 - i) = y ^ (q - 1) := by
                rw [← pow_add, show i + (q - 1 - i) = q - 1 by omega]
              rw [← hpow]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy0 hyx i) (pow_nonneg hy0 _)
      have hdiff_ge : y ^ 2 ≤ x - y := by
        have hsub : x - y = 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
          dsimp [x, y]
          field_simp [hkr.ne', hk1r.ne']
          push_cast; ring
        rw [hsub]
        dsimp [y]
        rw [one_div_pow]
        apply one_div_le_one_div_of_le (mul_pos hkr hk1r)
        have hkk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith only [hkr, hk1r, hkk]
      have h1 : (q : ℝ) * y ^ (q + 1) ≤ x ^ q - y ^ q := by
        rw [hgeom]
        have hmul := mul_le_mul hdiff_ge hsum_ge (mul_nonneg hqr.le (pow_nonneg hy0 _)) (by linarith only [hyx])
        have heq : y ^ 2 * ((q : ℝ) * y ^ (q - 1)) = (q : ℝ) * y ^ (q + 1) := by
          rw [← mul_assoc, mul_comm (y ^ 2), mul_assoc, ← pow_add, show 2 + (q - 1) = q + 1 by omega]
        linarith only [hmul, heq]
      rw [← hqp]
      have h2 := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hqr.le)
      have h3 : (1 / (q : ℝ)) * ((q : ℝ) * y ^ (q + 1)) = y ^ (q + 1) := by
        field_simp [hqr.ne']
      linarith only [h2, h3]
    have hbij : ∑ m ∈ Finset.Ico (m_hi + 1) m_end, (1 / (m : ℝ)) ^ p =
        ∑ k ∈ Finset.Ico m_hi (m_end - 1), (1 / ((k + 1 : ℕ) : ℝ)) ^ p := by
      refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Ico] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_Ico] at hm₁ hm₂; omega
      · intro k hk; rw [Finset.mem_Ico] at hk
        exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        rw [Finset.mem_Ico] at hm
        have hm1 : m - 1 + 1 = m := by omega
        simp only [hm1]
    rw [hbij]
    calc ∑ k ∈ Finset.Ico m_hi (m_end - 1), (1 / ((k + 1 : ℕ) : ℝ)) ^ p
        ≤ ∑ k ∈ Finset.Ico m_hi (m_end - 1),
            (1 / ((p - 1 : ℕ) : ℝ)) *
              ((1 / (k : ℝ)) ^ (p - 1) - (1 / ((k + 1 : ℕ) : ℝ)) ^ (p - 1)) :=
          Finset.sum_le_sum (fun k hk => hstep k (by rw [Finset.mem_Ico] at hk; omega))
      _ = (1 / ((p - 1 : ℕ) : ℝ)) *
            ∑ k ∈ Finset.Ico m_hi (m_end - 1),
              ((1 / (k : ℝ)) ^ (p - 1) - (1 / ((k + 1 : ℕ) : ℝ)) ^ (p - 1)) := by
          rw [← Finset.mul_sum]
      _ = (1 / ((p - 1 : ℕ) : ℝ)) *
            ((1 / (m_hi : ℝ)) ^ (p - 1) - (1 / ((m_end - 1 : ℕ) : ℝ)) ^ (p - 1)) := by
          rw [sum_Ico_sub_succ (fun k : ℕ => (1 / (k : ℝ)) ^ (p - 1)) m_hi (m_end - 1) (by omega)]
      _ ≤ (1 / ((p - 1 : ℕ) : ℝ)) * (1 / (m_hi : ℝ)) ^ (p - 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hnn : (0 : ℝ) ≤ (1 / ((m_end - 1 : ℕ) : ℝ)) ^ (p - 1) := by positivity
          linarith only [hnn]

/-- Three-region conjugate-symmetric split of an even-length DFT sum `∑_{m < 2*H} (f m).re`. -/
theorem dft_sum_re_three_region {H K m_hi : ℕ} (hK1 : 1 ≤ K) (hKm : K ≤ m_hi) (hmH : m_hi ≤ H)
    (f : ℕ → ℂ) (hconj : ∀ m, 1 ≤ m → m < H → f (2 * H - m) = star (f m)) :
    (∑ m ∈ Finset.range (2 * H), f m).re =
      (f 0).re +
        2 * (∑ m ∈ Finset.Ico 1 K, (f m).re) +
        2 * (∑ m ∈ Finset.Ico K m_hi, (f m).re) +
        2 * (∑ m ∈ Finset.Ico m_hi H, (f m).re) +
        (f H).re := by
  have hsplit := dft_sum_re_split (M := 2 * H) (K := H) (by omega) (by omega) f hconj
  have hmid : Finset.Ico H (2 * H - H + 1) = {H} := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [hmid, Finset.sum_singleton] at hsplit
  have h1H : ∑ m ∈ Finset.Ico 1 H, (f m).re =
      (∑ m ∈ Finset.Ico 1 K, (f m).re) +
      (∑ m ∈ Finset.Ico K m_hi, (f m).re) +
      (∑ m ∈ Finset.Ico m_hi H, (f m).re) := by
    rw [Finset.sum_Ico_consecutive _ hK1 hKm,
      Finset.sum_Ico_consecutive _ (by omega : 1 ≤ m_hi) hmH]
  rw [hsplit, h1H]
  ring

/-- Closed-form Abel high-frequency tail bound for `m ∈ Ico m_hi (H + 1)` with `M = 2 * H`. -/
theorem abel_high_freq_tail_bound {H C m_hi m_cut : ℕ} (hC : 0 < C)
    (hm_hi : 1 ≤ m_hi) (hcut1 : m_hi ≤ m_cut) (hcut2 : m_cut ≤ H)
    (hcut_pi : Real.pi * (m_cut : ℝ) / ((2 * H : ℕ) : ℝ) ≤ 1 / 4)
    (hcut_lo : (1 / 4 : ℝ) ≤ Real.pi * ((m_cut : ℝ)) / ((2 * H : ℕ) : ℝ) ∨ m_cut = H)
    {σ A_const w0_hi : ℝ} (hσ : 0 ≤ σ)
    (hw0 : normWeight C 0 ≤ w0_hi)
    (hA : w0_hi * ((2 * H : ℕ) : ℝ) / ((95 / 96 : ℝ) * Real.pi) ≤ A_const) :
    2 * (∑ m ∈ Finset.Ico m_hi H,
        ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 34) +
      ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ H)‖ ^ 34 ≤
      2 * (A_const ^ 34 * ((1 / (m_hi : ℝ)) ^ 34 + (1 / (33 : ℝ)) * (1 / (m_hi : ℝ)) ^ 33) +
        ((H - m_cut : ℕ) : ℝ) * (w0_hi / (23 / 100 : ℝ)) ^ 34) +
      (w0_hi / (23 / 100 : ℝ)) ^ 34 := by
  have hHpos : 0 < H := by omega
  have h2Hpos : (0 : ℝ) < ((2 * H : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw0_nn : 0 ≤ w0_hi := (normWeight_nonneg C 0).trans hw0
  have hA_nn : 0 ≤ A_const := le_trans (by positivity) hA
  have hterm_small : ∀ m ∈ Finset.Ico m_hi m_cut,
      ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 34 ≤
        A_const ^ 34 * (1 / (m : ℝ)) ^ 34 := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    have hm_pos : 0 < m := by omega
    have hmr : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have habel := norm_shellGenPoly_zero_abel_le (M := 2 * H) hC hm_pos (by omega) hσ
    set x : ℝ := Real.pi * (m : ℝ) / ((2 * H : ℕ) : ℝ)
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    have hx1 : x ≤ 1 / 4 := by
      refine le_trans ?_ hcut_pi
      dsimp [x]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) Real.pi_pos.le) h2Hpos.le
    have hsin : (95 / 96 : ℝ) * x ≤ Real.sin x := sin_ge_95_96_mul hx0 hx1
    have hsin_pos : 0 < (95 / 96 : ℝ) * x := by
      dsimp [x]; positivity
    have hdiv : normWeight C 0 / Real.sin x ≤ A_const * (1 / (m : ℝ)) := by
      calc normWeight C 0 / Real.sin x
          ≤ w0_hi / ((95 / 96 : ℝ) * x) :=
            div_le_div₀ hw0_nn hw0 hsin_pos hsin
        _ = (w0_hi * ((2 * H : ℕ) : ℝ) / ((95 / 96 : ℝ) * Real.pi)) * (1 / (m : ℝ)) := by
            dsimp [x]; field_simp [h2Hpos.ne', Real.pi_ne_zero, hmr.ne']
        _ ≤ A_const * (1 / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hA (by positivity)
    calc ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 34
        ≤ (A_const * (1 / (m : ℝ))) ^ 34 :=
          pow_le_pow_left₀ (norm_nonneg _) (habel.trans hdiv) 34
      _ = A_const ^ 34 * (1 / (m : ℝ)) ^ 34 := mul_pow _ _ _
  have hterm_far : ∀ m, m_cut ≤ m → m ≤ H → (m_cut < H) →
      ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 34 ≤
        (w0_hi / (23 / 100 : ℝ)) ^ 34 := by
    intro m hm1 hm2 hlt_cut
    have hm_pos : 0 < m := by omega
    have habel := norm_shellGenPoly_zero_abel_le (M := 2 * H) hC hm_pos (by omega) hσ
    set x : ℝ := Real.pi * (m : ℝ) / ((2 * H : ℕ) : ℝ)
    have hx1 : 1 / 4 ≤ x := by
      rcases hcut_lo with hlo | heq
      · refine hlo.trans ?_
        dsimp [x]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm1) Real.pi_pos.le) h2Hpos.le
      · omega
    have hx2 : x ≤ Real.pi / 2 := by
      dsimp [x]
      rw [div_le_div_iff₀ h2Hpos (by norm_num : (0 : ℝ) < 2)]
      have hmr : (m : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr hm2
      have h2H_cast : ((2 * H : ℕ) : ℝ) = 2 * (H : ℝ) := by push_cast; ring
      rw [h2H_cast]
      nlinarith only [hmr, Real.pi_pos]
    have hsin : (23 / 100 : ℝ) ≤ Real.sin x := sin_ge_23_100 hx1 hx2
    have hdiv : normWeight C 0 / Real.sin x ≤ w0_hi / (23 / 100 : ℝ) :=
      div_le_div₀ hw0_nn hw0 (by norm_num) hsin
    exact pow_le_pow_left₀ (norm_nonneg _) (habel.trans hdiv) 34
  have hH_term : ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ H)‖ ^ 34 ≤
      (w0_hi / (23 / 100 : ℝ)) ^ 34 := by
    have habel := norm_shellGenPoly_zero_abel_le (M := 2 * H) hC hHpos (by omega) hσ
    have hx : Real.pi * (H : ℝ) / ((2 * H : ℕ) : ℝ) = Real.pi / 2 := by
      have h2H_cast : ((2 * H : ℕ) : ℝ) = 2 * (H : ℝ) := by push_cast; ring
      have hHr : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hHpos.ne'
      rw [h2H_cast]; field_simp [hHr]
    rw [hx, Real.sin_pi_div_two] at habel
    have hdiv : normWeight C 0 / 1 ≤ w0_hi / (23 / 100 : ℝ) :=
      div_le_div₀ hw0_nn hw0 (by norm_num) (by norm_num)
    exact pow_le_pow_left₀ (norm_nonneg _) (habel.trans hdiv) 34
  have hsplit_sum : ∑ m ∈ Finset.Ico m_hi H,
      ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 34 =
      (∑ m ∈ Finset.Ico m_hi m_cut,
        ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 34) +
      (∑ m ∈ Finset.Ico m_cut H,
        ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 34) :=
    (Finset.sum_Ico_consecutive _ hcut1 hcut2).symm
  have h1 : ∑ m ∈ Finset.Ico m_hi m_cut,
      ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 34 ≤
      A_const ^ 34 * ((1 / (m_hi : ℝ)) ^ 34 + (1 / (33 : ℝ)) * (1 / (m_hi : ℝ)) ^ 33) := by
    calc ∑ m ∈ Finset.Ico m_hi m_cut,
          ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 34
        ≤ ∑ m ∈ Finset.Ico m_hi m_cut, A_const ^ 34 * (1 / (m : ℝ)) ^ 34 :=
          Finset.sum_le_sum hterm_small
      _ = A_const ^ 34 * ∑ m ∈ Finset.Ico m_hi m_cut, (1 / (m : ℝ)) ^ 34 := by
          rw [← Finset.mul_sum]
      _ ≤ A_const ^ 34 * ((1 / (m_hi : ℝ)) ^ 34 + (1 / ((34 - 1 : ℕ) : ℝ)) * (1 / (m_hi : ℝ)) ^ (34 - 1)) :=
          mul_le_mul_of_nonneg_left (sum_inv_pow_le hm_hi (by omega)) (pow_nonneg hA_nn 34)
      _ = A_const ^ 34 * ((1 / (m_hi : ℝ)) ^ 34 + (1 / (33 : ℝ)) * (1 / (m_hi : ℝ)) ^ 33) := by
          norm_num
  have h2 : ∑ m ∈ Finset.Ico m_cut H,
      ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 34 ≤
      ((H - m_cut : ℕ) : ℝ) * (w0_hi / (23 / 100 : ℝ)) ^ 34 := by
    by_cases hlt : m_cut < H
    · calc ∑ m ∈ Finset.Ico m_cut H,
            ‖shellGenPoly C 0 (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ ^ 34
          ≤ ∑ _m ∈ Finset.Ico m_cut H, (w0_hi / (23 / 100 : ℝ)) ^ 34 :=
            Finset.sum_le_sum (fun m hm => by
              rw [Finset.mem_Ico] at hm
              exact hterm_far m hm.1 hm.2.le hlt)
        _ = ((H - m_cut : ℕ) : ℝ) * (w0_hi / (23 / 100 : ℝ)) ^ 34 := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    · have heq : m_cut = H := by omega
      subst heq
      simp only [Finset.Ico_self, Finset.sum_empty, Nat.sub_self, Nat.cast_zero, zero_mul, le_refl]
  linarith only [hsplit_sum, h1, h2, hH_term]

end AbelHighFreqTail

section MomentTaylorCert

/-- Widen both real and imaginary intervals of a `CBox` by `err : ℤ` (at scale `iScale`). -/
def CBox.widen (b : CBox) (err : ℤ) : CBox :=
  ⟨b.re.widen err, b.im.widen err⟩

/-- Soundness of `CBox.widen` from a complex norm bound `‖z - z₀‖ ≤ err / iScale`. -/
lemma CBox.mem_widen {z z₀ : ℂ} {b : CBox} {err : ℤ}
    (hb : b.mem z₀) (hd : ‖z - z₀‖ ≤ (err : ℝ) / (iScale : ℝ)) :
    (b.widen err).mem z := by
  have hre : |z.re - z₀.re| ≤ (err : ℝ) / (iScale : ℝ) := by
    have h1 := Complex.abs_re_le_norm (z - z₀)
    simpa only [Complex.sub_re] using h1.trans hd
  have him : |z.im - z₀.im| ≤ (err : ℝ) / (iScale : ℝ) := by
    have h1 := Complex.abs_im_le_norm (z - z₀)
    simpa only [Complex.sub_im] using h1.trans hd
  exact ⟨IBox.mem_widen hb.1 hre, IBox.mem_widen hb.2 him⟩

/-- Enclosure of `Complex.exp (x + y * I)` from `IBox` enclosures of `Real.exp x`, `Real.cos y`, `Real.sin y`. -/
def CBox.ofPolar (rBox cBox sBox : IBox) : CBox :=
  ⟨rBox.mulFast cBox, rBox.mulFast sBox⟩

lemma CBox.mem_ofPolar {x y : ℝ} {rBox cBox sBox : IBox}
    (hr : rBox.mem (Real.exp x)) (hc : cBox.mem (Real.cos y)) (hs : sBox.mem (Real.sin y)) :
    (CBox.ofPolar rBox cBox sBox).mem (Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)) := by
  have heq : Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((Real.exp x * Real.cos y : ℝ) : ℂ) + ((Real.exp x * Real.sin y : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    push_cast; ring
  rw [heq]
  constructor
  · simp only [CBox.ofPolar, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    exact IBox.mem_mulFast hr hc
  · simp only [CBox.ofPolar, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    exact IBox.mem_mulFast hr hs

/-- Periodicity of `rootOfUnity M ^ k` modulo `M`. -/
lemma rootOfUnity_pow_mod {M : ℕ} (hM : 0 < M) (k : ℕ) :
    rootOfUnity M ^ k = rootOfUnity M ^ (k % M) := by
  conv_lhs => rw [← Nat.div_add_mod k M]
  rw [pow_add, pow_mul, rootOfUnity_pow_M hM, one_pow, one_mul]

/-- Exact `CBox` enclosure of `Complex.exp (-(σ : ℂ) * jc) * (rootOfUnity M ^ m) ^ jc`
using modular angle reduction and `k_exp`/`k_trig` halvings. -/
def CBox.expNegRoot (M m jc k_exp k_trig : ℕ) (sigmaNum sigmaDen : ℤ) : CBox :=
  let xBox := IBox.ofRat (-sigmaNum * (jc : ℤ)) sigmaDen
  let rBox := xBox.expHalve k_exp
  let rem : ℕ := (m * jc) % M
  let thetaBox := IBox.pi.mulFast (IBox.ofRat (2 * (rem : ℤ)) (M : ℤ))
  let cs := thetaBox.cosSinHalve k_trig
  CBox.ofPolar rBox cs.1 cs.2

lemma CBox.mem_expNegRoot {M m jc k_exp k_trig : ℕ} (hM : 0 < M)
    {sigmaNum sigmaDen : ℤ} (hden : 0 < sigmaDen)
    (hsmall : |(-((sigmaNum : ℝ) / (sigmaDen : ℝ)) * (jc : ℝ)) / ((2 ^ k_exp : ℕ) : ℝ)| ≤ 1 / 1000) :
    (CBox.expNegRoot M m jc k_exp k_trig sigmaNum sigmaDen).mem
      (Complex.exp ((-((sigmaNum : ℝ) / (sigmaDen : ℝ)) : ℂ) * (jc : ℂ)) *
        (rootOfUnity M ^ m) ^ jc) := by
  unfold CBox.expNegRoot
  dsimp only
  set σ : ℝ := (sigmaNum : ℝ) / (sigmaDen : ℝ)
  set rem : ℕ := (m * jc) % M
  set θ : ℝ := Real.pi * (2 * (rem : ℝ) / (M : ℝ))
  have hx : (IBox.ofRat (-sigmaNum * (jc : ℤ)) sigmaDen).mem (-σ * (jc : ℝ)) := by
    have h1 := IBox.mem_ofRat (-sigmaNum * (jc : ℤ)) hden
    have heq : ((-sigmaNum * (jc : ℤ) : ℤ) : ℝ) / (sigmaDen : ℝ) = -σ * (jc : ℝ) := by
      dsimp [σ]; push_cast; ring
    rwa [heq] at h1
  have hr : ((IBox.ofRat (-sigmaNum * (jc : ℤ)) sigmaDen).expHalve k_exp).mem
      (Real.exp (-σ * (jc : ℝ))) :=
    IBox.mem_expHalve k_exp hx hsmall
  have hθ_nn : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ_mem : (IBox.pi.mulFast (IBox.ofRat (2 * (rem : ℤ)) (M : ℤ))).mem θ := by
    have hM_int : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
    have hrat := IBox.mem_ofRat (2 * (rem : ℤ)) hM_int
    have hcast : ((2 * (rem : ℤ) : ℤ) : ℝ) / ((M : ℤ) : ℝ) = 2 * (rem : ℝ) / (M : ℝ) := by
      push_cast; ring
    rw [hcast] at hrat
    exact IBox.mem_mulFast IBox.mem_pi hrat
  have hcs := IBox.mem_cosSinHalve k_trig hθ_nn hθ_mem
  have hpolar := CBox.mem_ofPolar hr hcs.1 hcs.2
  have hval : Complex.exp ((-((sigmaNum : ℝ) / (sigmaDen : ℝ)) : ℂ) * (jc : ℂ)) *
      (rootOfUnity M ^ m) ^ jc =
      Complex.exp (((-σ * (jc : ℝ) : ℝ) : ℂ) + (θ : ℂ) * Complex.I) := by
    rw [← pow_mul, rootOfUnity_pow_mod hM, rootOfUnity_pow, Complex.exp_add]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg Complex.exp ?_; dsimp [σ]; push_cast; ring
    · refine congrArg Complex.exp ?_; dsimp [θ]; push_cast; ring
  rwa [hval]

/-- Exact `CBox` enclosure of `Complex.exp ((σ : ℂ) * jc) * rootOfUnity M ^ (-(m * jc : ℤ))`
(used for `radialDFTWeight`). -/
def CBox.expPosConjRoot (M m jc k_exp k_trig : ℕ) (sigmaNum sigmaDen : ℤ) : CBox :=
  let xBox := IBox.ofRat (sigmaNum * (jc : ℤ)) sigmaDen
  let rBox := xBox.expHalve k_exp
  let rem : ℕ := (m * jc) % M
  let thetaBox := IBox.pi.mulFast (IBox.ofRat (2 * (rem : ℤ)) (M : ℤ))
  let cs := thetaBox.cosSinHalve k_trig
  CBox.ofPolar rBox cs.1 cs.2.neg

lemma CBox.mem_expPosConjRoot {M m jc k_exp k_trig : ℕ} (hM : 0 < M)
    {sigmaNum sigmaDen : ℤ} (hden : 0 < sigmaDen)
    (hsmall : |(((sigmaNum : ℝ) / (sigmaDen : ℝ)) * (jc : ℝ)) / ((2 ^ k_exp : ℕ) : ℝ)| ≤ 1 / 1000) :
    (CBox.expPosConjRoot M m jc k_exp k_trig sigmaNum sigmaDen).mem
      (Complex.exp ((((sigmaNum : ℝ) / (sigmaDen : ℝ)) : ℂ) * (jc : ℂ)) *
        rootOfUnity M ^ (-((m * jc : ℕ) : ℤ))) := by
  unfold CBox.expPosConjRoot
  dsimp only
  set σ : ℝ := (sigmaNum : ℝ) / (sigmaDen : ℝ)
  set rem : ℕ := (m * jc) % M
  set θ : ℝ := Real.pi * (2 * (rem : ℝ) / (M : ℝ))
  have hx : (IBox.ofRat (sigmaNum * (jc : ℤ)) sigmaDen).mem (σ * (jc : ℝ)) := by
    have h1 := IBox.mem_ofRat (sigmaNum * (jc : ℤ)) hden
    have heq : ((sigmaNum * (jc : ℤ) : ℤ) : ℝ) / (sigmaDen : ℝ) = σ * (jc : ℝ) := by
      dsimp [σ]; push_cast; ring
    rwa [heq] at h1
  have hr : ((IBox.ofRat (sigmaNum * (jc : ℤ)) sigmaDen).expHalve k_exp).mem
      (Real.exp (σ * (jc : ℝ))) :=
    IBox.mem_expHalve k_exp hx hsmall
  have hθ_nn : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ_mem : (IBox.pi.mulFast (IBox.ofRat (2 * (rem : ℤ)) (M : ℤ))).mem θ := by
    have hM_int : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
    have hrat := IBox.mem_ofRat (2 * (rem : ℤ)) hM_int
    have hcast : ((2 * (rem : ℤ) : ℤ) : ℝ) / ((M : ℤ) : ℝ) = 2 * (rem : ℝ) / (M : ℝ) := by
      push_cast; ring
    rw [hcast] at hrat
    exact IBox.mem_mulFast IBox.mem_pi hrat
  set cs := (IBox.pi.mulFast (IBox.ofRat (2 * (rem : ℤ)) (M : ℤ))).cosSinHalve k_trig
  have hcs : cs.1.mem (Real.cos θ) ∧ cs.2.mem (Real.sin θ) :=
    IBox.mem_cosSinHalve k_trig hθ_nn hθ_mem
  have hc_neg : cs.1.mem (Real.cos (-θ)) := by
    rw [Real.cos_neg]; exact hcs.1
  have hs_neg : cs.2.neg.mem (Real.sin (-θ)) := by
    rw [Real.sin_neg]; exact IBox.mem_neg hcs.2
  have hpolar := CBox.mem_ofPolar hr hc_neg hs_neg
  have hval : Complex.exp ((((sigmaNum : ℝ) / (sigmaDen : ℝ)) : ℂ) * (jc : ℂ)) *
      rootOfUnity M ^ (-((m * jc : ℕ) : ℤ)) =
      Complex.exp (((σ * (jc : ℝ) : ℝ) : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I) := by
    rw [zpow_neg, zpow_natCast, rootOfUnity_pow_mod hM, rootOfUnity_pow, ← Complex.exp_neg, Complex.exp_add]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg Complex.exp ?_; dsimp [σ]; push_cast; ring
    · refine congrArg Complex.exp ?_; dsimp [θ]; push_cast; ring
  rwa [hval]

/-- Divide a `CBox` by a positive natural number `d` (fast integer division). -/
def CBox.divNat (b : CBox) (d : ℕ) : CBox :=
  ⟨⟨fdivNat b.re.lo d, cdivNat b.re.hi d⟩,
   ⟨fdivNat b.im.lo d, cdivNat b.im.hi d⟩⟩

private lemma IBox.mem_divNat {x : ℝ} {a : IBox} {d : ℕ} (hd : 0 < d) (ha : a.mem x) :
    (⟨fdivNat a.lo d, cdivNat a.hi d⟩ : IBox).mem (x / (d : ℝ)) := by
  have hdr : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdi : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
  have hs : (0 : ℝ) < (iScale : ℝ) := iScale_pos
  unfold IBox.mem at ha ⊢
  dsimp only
  rw [fdivNat_eq_ediv _ hd, cdivNat_eq_intDivCeil _ hd]
  have hfl := intDivFloor_le a.lo hdi
  have hcl := le_intDivCeil a.hi hdi
  constructor
  · have h1 : ((a.lo / (d : ℤ) : ℤ) : ℝ) ≤ (a.lo : ℝ) / (d : ℝ) := by
      simpa only [intDivFloor, Int.cast_natCast] using hfl
    have h2 : (a.lo : ℝ) / (d : ℝ) / (iScale : ℝ) = ((a.lo : ℝ) / (iScale : ℝ)) / (d : ℝ) := by ring
    calc ((a.lo / (d : ℤ) : ℤ) : ℝ) / (iScale : ℝ)
        ≤ ((a.lo : ℝ) / (d : ℝ)) / (iScale : ℝ) := div_le_div_of_nonneg_right h1 hs.le
      _ = ((a.lo : ℝ) / (iScale : ℝ)) / (d : ℝ) := h2
      _ ≤ x / (d : ℝ) := div_le_div_of_nonneg_right ha.1 hdr.le
  · have h1 : (a.hi : ℝ) / (d : ℝ) ≤ ((intDivCeil a.hi (d : ℤ) : ℤ) : ℝ) := by
      simpa only [Int.cast_natCast] using hcl
    have h2 : ((a.hi : ℝ) / (iScale : ℝ)) / (d : ℝ) = ((a.hi : ℝ) / (d : ℝ)) / (iScale : ℝ) := by ring
    calc x / (d : ℝ)
        ≤ ((a.hi : ℝ) / (iScale : ℝ)) / (d : ℝ) := div_le_div_of_nonneg_right ha.2 hdr.le
      _ = ((a.hi : ℝ) / (d : ℝ)) / (iScale : ℝ) := h2
      _ ≤ ((intDivCeil a.hi (d : ℤ) : ℤ) : ℝ) / (iScale : ℝ) := div_le_div_of_nonneg_right h1 hs.le

lemma CBox.mem_divNat {z : ℂ} {b : CBox} {d : ℕ} (hd : 0 < d) (hb : b.mem z) :
    (b.divNat d).mem (z / (d : ℂ)) := by
  have hre_eq : (z / (d : ℂ)).re = z.re / (d : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
  have him_eq : (z / (d : ℂ)).im = z.im / (d : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_im]
  exact ⟨by rw [hre_eq]; exact IBox.mem_divNat hd hb.1,
    by rw [him_eq]; exact IBox.mem_divNat hd hb.2⟩

/-- Evaluate the degree-`Nt` moment-Taylor polynomial `∑_{n < Nt} moms[n] * (u^n / n!)` as a `CBox`. -/
def evalMomentTaylorAux (u : CBox) : ℕ → CBox → List IBox → CBox → CBox
  | _, _, [], acc => acc
  | n, cur, m :: ms, acc =>
      let term := (CBox.ofIBox m).mulFast cur
      let nextCur := (cur.mulFast u).divNat (n + 1)
      evalMomentTaylorAux u (n + 1) nextCur ms (acc.add term)

/-- Soundness of `evalMomentTaylorAux`. -/
lemma mem_evalMomentTaylorAux {u : ℂ} {uBox : CBox} (hu : uBox.mem u) :
    ∀ (moms : List IBox) (mvals : List ℝ) (n : ℕ) (cur : CBox) (acc : CBox) (accVal : ℂ)
      (hlen : moms.length = mvals.length),
      cur.mem (u ^ n / (Nat.factorial n : ℂ)) →
      acc.mem accVal →
      (∀ i (hi : i < moms.length), (moms[i]'hi).mem (mvals[i]'(by omega))) →
      (evalMomentTaylorAux uBox n cur moms acc).mem
        (accVal + ∑ i : Fin mvals.length,
          ((mvals[i.val]'i.isLt : ℝ) : ℂ) * (u ^ (n + i.val) / (Nat.factorial (n + i.val) : ℂ)))
  | [], [], n, cur, acc, accVal, _, _, hacc, _ => by
      simp only [evalMomentTaylorAux, List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      exact hacc
  | m :: ms, mv :: mvs, n, cur, acc, accVal, hlen, hcur, hacc, hmem => by
      simp only [evalMomentTaylorAux]
      have hlen' : ms.length = mvs.length := by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hlen
      have hm0 : m.mem mv := hmem 0 (by simp only [List.length_cons]; omega)
      have hterm : ((CBox.ofIBox m).mulFast cur).mem
          ((mv : ℂ) * (u ^ n / (Nat.factorial n : ℂ))) :=
        CBox.mem_mulFast (CBox.mem_ofIBox hm0) hcur
      have hnextCur : ((cur.mulFast uBox).divNat (n + 1)).mem
          (u ^ (n + 1) / (Nat.factorial (n + 1) : ℂ)) := by
        have h1 := CBox.mem_divNat (Nat.succ_pos n) (CBox.mem_mulFast hcur hu)
        have hfne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hsne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        have heq : (u ^ n / (Nat.factorial n : ℂ)) * u / ((n + 1 : ℕ) : ℂ) =
            u ^ (n + 1) / (Nat.factorial (n + 1) : ℂ) := by
          rw [pow_succ, Nat.factorial_succ]
          push_cast
          field_simp [hfne, hsne]
        rwa [heq] at h1
      have hmem' : ∀ i (hi : i < ms.length), (ms[i]'hi).mem (mvs[i]'(by omega)) := by
        intro i hi
        exact hmem (i + 1) (by simp only [List.length_cons]; omega)
      have ih := mem_evalMomentTaylorAux hu ms mvs (n + 1)
        ((cur.mulFast uBox).divNat (n + 1)) (acc.add ((CBox.ofIBox m).mulFast cur))
        (accVal + (mv : ℂ) * (u ^ n / (Nat.factorial n : ℂ)))
        hlen' hnextCur (CBox.mem_add hacc hterm) hmem'
      have hsum_eq : accVal + ∑ i : Fin (mv :: mvs).length,
          (((mv :: mvs)[i.val]'i.isLt : ℝ) : ℂ) * (u ^ (n + i.val) / (Nat.factorial (n + i.val) : ℂ)) =
          (accVal + (mv : ℂ) * (u ^ n / (Nat.factorial n : ℂ))) +
          ∑ i : Fin mvs.length,
            ((mvs[i.val]'i.isLt : ℝ) : ℂ) * (u ^ (n + 1 + i.val) / (Nat.factorial (n + 1 + i.val) : ℂ)) := by
        have hstep : ∑ i : Fin (mvs.length + 1),
            (((mv :: mvs)[i.val]'i.isLt : ℝ) : ℂ) * (u ^ (n + i.val) / (Nat.factorial (n + i.val) : ℂ)) =
            (mv : ℂ) * (u ^ n / (Nat.factorial n : ℂ)) +
            ∑ i : Fin mvs.length,
              ((mvs[i.val]'i.isLt : ℝ) : ℂ) * (u ^ (n + 1 + i.val) / (Nat.factorial (n + 1 + i.val) : ℂ)) := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, add_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
          congr 1
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hidx : n + (i.val + 1) = n + 1 + i.val := by omega
          rw [hidx]
        change accVal + ∑ i : Fin (mvs.length + 1),
            (((mv :: mvs)[i.val]'i.isLt : ℝ) : ℂ) * (u ^ (n + i.val) / (Nat.factorial (n + i.val) : ℂ)) = _
        rw [hstep]
        ring
      rw [hsum_eq]
      exact ih
  | _ :: _, [], _, _, _, _, hlen, _, _, _ => by simp at hlen
  | [], _ :: _, _, _, _, _, hlen, _, _, _ => by simp at hlen

/-- Certified block-sum evaluator using `block_exp_taylor_bound` + `complex_exp_sub_sum_le`. -/
def evalExpBlock (expJcBox uBox : CBox) (moms : List IBox) (err : ℤ) : CBox :=
  let poly := evalMomentTaylorAux uBox 0 (CBox.ofIBox (IBox.ofInt 1)) moms (CBox.ofIBox (IBox.ofInt 0))
  (expJcBox.mulFast poly).widen err

theorem mem_evalExpBlock {a b jc W Nt : ℕ} (hW : 0 < W)
    (hdist : ∀ j ∈ Finset.Ico a b, |(j : ℝ) - (jc : ℝ)| ≤ (W : ℝ))
    (g : ℕ → ℝ) (w : ℂ)
    {expJcBox uBox : CBox} (hexp : expJcBox.mem (Complex.exp (w * (jc : ℂ))))
    (hu : uBox.mem (w * (W : ℂ)))
    {moms : List IBox} (hlen : moms.length = Nt)
    (hmoms : ∀ n (hn : n < Nt),
      (moms[n]'(by omega)).mem (∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n))
    {err : ℤ}
    (herr : Real.exp (w.re * (jc : ℝ)) * (∑ j ∈ Finset.Ico a b, |g j|) *
      ((‖w‖ * (W : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (W : ℝ))) ≤
      (err : ℝ) / (iScale : ℝ)) :
    (evalExpBlock expJcBox uBox moms err).mem
      (∑ j ∈ Finset.Ico a b, (g j : ℂ) * Complex.exp (w * (j : ℂ))) := by
  unfold evalExpBlock
  let mvals : List ℝ := (List.range Nt).map
    (fun n => ∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n)
  have hmvals_len : mvals.length = Nt := by simp only [mvals, List.length_map, List.length_range]
  have hcur0 : (CBox.ofIBox (IBox.ofInt 1)).mem ((w * (W : ℂ)) ^ 0 / (Nat.factorial 0 : ℂ)) := by
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    simpa only [Int.cast_one, Complex.ofReal_one] using CBox.mem_ofIBox (IBox.mem_ofInt 1)
  have hacc0 : (CBox.ofIBox (IBox.ofInt 0)).mem (0 : ℂ) := by
    simpa only [Int.cast_zero, Complex.ofReal_zero] using CBox.mem_ofIBox (IBox.mem_ofInt 0)
  have hpoly := mem_evalMomentTaylorAux hu moms mvals 0 (CBox.ofIBox (IBox.ofInt 1))
    (CBox.ofIBox (IBox.ofInt 0)) 0 (by omega) hcur0 hacc0 (fun i hi => by
      have hiNt : i < Nt := by omega
      have hget : mvals[i]'(by omega) =
          ∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ i := by
        simp only [mvals, List.getElem_map, List.getElem_range]
      rw [hget]
      exact hmoms i hiNt)
  have hpoly_eq : (0 : ℂ) + ∑ i : Fin mvals.length,
      ((mvals[i.val]'i.isLt : ℝ) : ℂ) * ((w * (W : ℂ)) ^ (0 + i.val) / (Nat.factorial (0 + i.val) : ℂ)) =
      ∑ n ∈ Finset.range Nt,
        ((∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n : ℝ) : ℂ) *
          ((w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ)) := by
    rw [zero_add]
    have hfin : ∑ i : Fin mvals.length,
        ((mvals[i.val]'i.isLt : ℝ) : ℂ) * ((w * (W : ℂ)) ^ (0 + i.val) / (Nat.factorial (0 + i.val) : ℂ)) =
        ∑ i : Fin Nt,
          ((∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ i.val : ℝ) : ℂ) *
            ((w * (W : ℂ)) ^ i.val / (Nat.factorial i.val : ℂ)) := by
      refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; ext; simpa using congrArg Fin.val h
      · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩
      · intro i _
        have hget : mvals[i.val]'i.isLt =
            ∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ i.val := by
          simp only [mvals, List.getElem_map, List.getElem_range]
        rw [hget, zero_add]
    rw [hfin]
    exact Fin.sum_univ_eq_sum_range
      (fun n => ((∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n : ℝ) : ℂ) *
        ((w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ))) Nt
  rw [hpoly_eq] at hpoly
  have hprod := CBox.mem_mulFast hexp hpoly
  have htail := block_exp_taylor_bound hW hdist g w (fun z hz => complex_exp_sub_sum_le hz Nt)
  exact CBox.mem_widen hprod (htail.trans herr)

end MomentTaylorCert

end PrimeGap186
