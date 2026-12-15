import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsDFTReduction
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCore

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set

namespace PrimeGap186

section GeneratingPolynomialIdentities

private lemma genPoly_add (D : ℕ) (f g : ℕ → ℝ) (z : ℂ) :
    genPoly D (fun r => f r + g r) z = genPoly D f z + genPoly D g z := by
  unfold genPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  push_cast
  ring

private lemma genPoly_const_mul (D : ℕ) (a : ℝ) (f : ℕ → ℝ) (z : ℂ) :
    genPoly D (fun r => a * f r) z = (a : ℂ) * genPoly D f z := by
  unfold genPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  push_cast
  ring

private lemma genPoly_list_sum (D : ℕ) (z : ℂ) :
    ∀ (L : List (ℕ → ℝ)),
      genPoly D (fun r => (L.map (fun f => f r)).sum) z =
        (L.map (fun f => genPoly D f z)).sum
  | [] => by
      simp [genPoly]
  | f :: rest => by
      simp only [List.map_cons, List.sum_cons]
      rw [genPoly_add, genPoly_list_sum D z rest]

/-- Support bound for `discreteConv f g` from individual support bounds on `f` and `g`. -/
lemma discreteConv_eq_zero_of_support {N₁ N₂ : ℕ} {f g : ℕ → ℝ}
    (hf : ∀ r, N₁ ≤ r → f r = 0) (hg : ∀ r, N₂ ≤ r → g r = 0) :
    ∀ r, N₁ + N₂ ≤ r → discreteConv f g r = 0 := by
  intro r hr
  unfold discreteConv
  refine Finset.sum_eq_zero (fun j hj => ?_)
  have hjr : j ≤ r := Finset.mem_range_succ_iff.mp hj
  by_cases hj1 : j < N₁
  · have h2 : N₂ ≤ r - j := by omega
    rw [hg (r - j) h2, mul_zero]
  · rw [hf j (by omega), zero_mul]

/-- Generating polynomial of `discreteConv f g` for supported sequences `f` and `g`. -/
lemma genPoly_discreteConv_of_support {N₁ N₂ : ℕ} {f g : ℕ → ℝ}
    (hf : ∀ r, N₁ ≤ r → f r = 0) (hg : ∀ r, N₂ ≤ r → g r = 0) (z : ℂ) :
    genPoly (N₁ + N₂) (discreteConv f g) z = genPoly N₁ f z * genPoly N₂ g z := by
  have htr1 : truncSeq N₁ f = f := by
    funext r
    unfold truncSeq
    by_cases hr : r < N₁
    · simp [hr]
    · simp only [hr, ↓reduceIte]; exact (hf r (by omega)).symm
  have htr2 : truncSeq N₂ g = g := by
    funext r
    unfold truncSeq
    by_cases hr : r < N₂
    · simp [hr]
    · simp only [hr, ↓reduceIte]; exact (hg r (by omega)).symm
  have hmul := genPoly_mul_eq_discreteConv (N₁ := N₁) (N₂ := N₂) f g z
  rw [htr1, htr2] at hmul
  exact hmul.symm

private lemma truncSeq_support (N : ℕ) (f : ℕ → ℝ) :
    ∀ r, N ≤ r → truncSeq N f r = 0 := by
  intro r hr
  unfold truncSeq
  have hnot : ¬ r < N := by omega
  simp [hnot]

private lemma genPoly_truncSeq_eq (N : ℕ) (f : ℕ → ℝ) (z : ℂ) :
    genPoly N (truncSeq N f) z = genPoly N f z := by
  unfold genPoly
  refine Finset.sum_congr rfl (fun r hr => ?_)
  simp [truncSeq, Finset.mem_range.mp hr]

private lemma length_eraseIdx_lt {α : Type*} :
    ∀ (L : List α) (i : ℕ), i < L.length → (L.eraseIdx i).length = L.length - 1
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => by simp [List.eraseIdx]
  | _ :: rest, i + 1, hi => by
      simp only [List.eraseIdx, List.length_cons] at hi ⊢
      have ih := length_eraseIdx_lt rest i (by omega)
      omega

private lemma mem_of_mem_eraseIdx_aux {α : Type*} :
    ∀ (L : List α) (i : ℕ) {x : α}, x ∈ L.eraseIdx i → x ∈ L
  | [], _, _, hx => by simp [List.eraseIdx] at hx
  | _ :: _, 0, _, hx => List.mem_cons_of_mem _ hx
  | a :: rest, i + 1, x, hx => by
      simp only [List.eraseIdx, List.mem_cons] at hx ⊢
      rcases hx with rfl | hx'
      · exact Or.inl rfl
      · exact Or.inr (mem_of_mem_eraseIdx_aux rest i hx')

private lemma get_mem_aux {α : Type*} :
    ∀ (L : List α) (idx : Fin L.length), L.get idx ∈ L
  | [], idx => Fin.elim0 idx
  | a :: _, ⟨0, _⟩ => by simp
  | a :: rest, ⟨i + 1, hi⟩ =>
      List.mem_cons_of_mem a (get_mem_aux rest ⟨i, Nat.lt_of_succ_lt_succ hi⟩)

/-- Exact generating-polynomial identity for `oneMarkedBlockConv` with truncated inputs. -/
theorem oneMarkedBlockConv_genPoly_eq {d N : ℕ} (hd : 1 ≤ d)
    (f0 f1 : ℕ → ℝ) (B : List ℕ) (z : ℂ) :
    genPoly (d * N + 1) (oneMarkedBlockConv d (truncSeq N f0) (truncSeq N f1) B) z =
      oneMarkedBlockGenPoly d N f0 f1 B z := by
  unfold oneMarkedBlockConv oneMarkedBlockGenPoly
  by_cases hB : B.length ≤ d
  · simp only [hB, ↓reduceIte]
    rw [genPoly_add]
    have hterm1 :
        genPoly (d * N + 1)
          (fun r => ((d - B.length : ℕ) : ℝ) *
            discreteConv (truncSeq N f1) (blockConv (d - 1) (truncSeq N f0) B) r) z =
        ((d - B.length : ℕ) : ℂ) * sourceShellGenPoly N f1 0 z *
          (B.map (fun e => sourceShellGenPoly N f0 e z)).prod *
          (sourceShellGenPoly N f0 0 z) ^ (d - 1 - B.length) := by
      by_cases hBeq : B.length = d
      · have hsub : d - B.length = 0 := by omega
        simp only [hsub, Nat.cast_zero, zero_mul, genPoly, Complex.ofReal_zero, Finset.sum_const_zero]
      · have hB1 : B.length ≤ d - 1 := by omega
        have hlen : N + ((d - 1) * N + 1) = d * N + 1 := by
          have : d = (d - 1) + 1 := by omega
          nth_rw 2 [this]
          ring
        rw [genPoly_const_mul, ← hlen,
          genPoly_discreteConv_of_support (truncSeq_support N f1)
            (fun r hr => blockConv_truncSeq_eq_zero f0 B (d - 1) r hB1 hr) z,
          genPoly_truncSeq_eq, genPoly_blockConv f0 z (d - 1) B hB1,
          ← sourceShellGenPoly_zero N f1 z, ← sourceShellGenPoly_zero N f0 z]
        have hmap : B.map (fun e => genPoly N (fun j => f0 j * (trialCellMidpoint j : ℝ) ^ e) z) =
            B.map (fun e => sourceShellGenPoly N f0 e z) := rfl
        rw [hmap, Complex.ofReal_natCast]
        ring
    have hterm2 :
        genPoly (d * N + 1)
          (fun r => ((List.finRange B.length).map (fun idx =>
            discreteConv (fun j => truncSeq N f1 j * (trialCellMidpoint j : ℝ) ^ (B.get idx))
              (blockConv (d - 1) (truncSeq N f0) (B.eraseIdx idx.val)) r)).sum) z =
        ((List.finRange B.length).map (fun idx =>
          sourceShellGenPoly N f1 (B.get idx) z *
            ((B.eraseIdx idx.val).map (fun e => sourceShellGenPoly N f0 e z)).prod *
            (sourceShellGenPoly N f0 0 z) ^ (d - B.length))).sum := by
      have hconv_sum :
          (fun r => ((List.finRange B.length).map (fun idx =>
            discreteConv (fun j => truncSeq N f1 j * (trialCellMidpoint j : ℝ) ^ (B.get idx))
              (blockConv (d - 1) (truncSeq N f0) (B.eraseIdx idx.val)) r)).sum) =
          (fun r => (((List.finRange B.length).map (fun idx =>
            discreteConv (fun j => truncSeq N f1 j * (trialCellMidpoint j : ℝ) ^ (B.get idx))
              (blockConv (d - 1) (truncSeq N f0) (B.eraseIdx idx.val)))).map (fun f => f r)).sum) := by
        funext r
        rw [List.map_map]
        rfl
      rw [hconv_sum, genPoly_list_sum, List.map_map]
      refine congrArg List.sum (List.map_congr_left (fun idx _ => ?_))
      simp only [Function.comp_def]
      have hidx_lt : idx.val < B.length := idx.isLt
      have herase_len : (B.eraseIdx idx.val).length = B.length - 1 :=
        length_eraseIdx_lt B idx.val hidx_lt
      have herase_le : (B.eraseIdx idx.val).length ≤ d - 1 := by omega
      have hsub_eq : d - 1 - (B.eraseIdx idx.val).length = d - B.length := by omega
      have hlen : N + ((d - 1) * N + 1) = d * N + 1 := by
        have : d = (d - 1) + 1 := by omega
        nth_rw 2 [this]
        ring
      have hfe : (fun j => truncSeq N f1 j * (trialCellMidpoint j : ℝ) ^ (B.get idx)) =
          truncSeq N (fun j => f1 j * (trialCellMidpoint j : ℝ) ^ (B.get idx)) := by
        funext j
        unfold truncSeq
        split_ifs <;> simp
      rw [hfe, ← hlen,
        genPoly_discreteConv_of_support
          (truncSeq_support N (fun j => f1 j * (trialCellMidpoint j : ℝ) ^ (B.get idx)))
          (fun r hr => blockConv_truncSeq_eq_zero f0 (B.eraseIdx idx.val) (d - 1) r herase_le hr) z,
        genPoly_truncSeq_eq, genPoly_blockConv f0 z (d - 1) (B.eraseIdx idx.val) herase_le,
        hsub_eq, ← sourceShellGenPoly_zero N f0 z]
      have hmap1 : genPoly N (fun j => f1 j * (trialCellMidpoint j : ℝ) ^ (B.get idx)) z =
          sourceShellGenPoly N f1 (B.get idx) z := rfl
      have hmap2 : (B.eraseIdx idx.val).map
            (fun e => genPoly N (fun j => f0 j * (trialCellMidpoint j : ℝ) ^ e) z) =
          (B.eraseIdx idx.val).map (fun e => sourceShellGenPoly N f0 e z) := rfl
      rw [hmap1, hmap2]
      ring
    rw [hterm1, hterm2]
  · simp only [hB, ↓reduceIte, genPoly, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]

/-- Exact generating-polynomial identity for `threePartitionConv` with truncated inputs. -/
theorem threePartitionConv_genPoly_eq {d N : ℕ} (hd : 3 ≤ d)
    (w0 w1 w2 w3 : ℕ → ℝ) (z : ℂ) :
    genPoly (d * N + 1)
        (threePartitionConv d (truncSeq N w0) (truncSeq N w1) (truncSeq N w2) (truncSeq N w3)) z =
      threePartitionGenPoly d N w0 w1 w2 w3 z := by
  unfold threePartitionConv threePartitionGenPoly
  rw [genPoly_add, genPoly_add, genPoly_const_mul, genPoly_const_mul, genPoly_const_mul]
  have h1len : N + ((d - 1) * N + 1) = d * N + 1 := by
    have : d = (d - 1) + 1 := by omega
    nth_rw 2 [this]
    ring
  have h2len : N + (N + ((d - 2) * N + 1)) = d * N + 1 := by
    have : d = (d - 2) + 2 := by omega
    nth_rw 2 [this]
    ring
  have h3len : N + (N + (N + ((d - 3) * N + 1))) = d * N + 1 := by
    have : d = (d - 3) + 3 := by omega
    nth_rw 2 [this]
    ring
  have ht1 :
      genPoly (d * N + 1)
        (discreteConv (truncSeq N w3) (discreteConvPow (truncSeq N w0) (d - 1))) z =
      genPoly N w3 z * (genPoly N w0 z) ^ (d - 1) := by
    rw [← h1len,
      genPoly_discreteConv_of_support (truncSeq_support N w3)
        (fun r hr => discreteConvPow_truncSeq_eq_zero w0 (d - 1) r hr) z,
      genPoly_truncSeq_eq, genPoly_discreteConvPow w0 z (d - 1)]
  have hsupp_12 : ∀ r, N + ((d - 2) * N + 1) ≤ r →
      discreteConv (truncSeq N w1) (discreteConvPow (truncSeq N w0) (d - 2)) r = 0 :=
    discreteConv_eq_zero_of_support (truncSeq_support N w1)
      (fun r hr => discreteConvPow_truncSeq_eq_zero w0 (d - 2) r hr)
  have ht2 :
      genPoly (d * N + 1)
        (discreteConv (truncSeq N w2)
          (discreteConv (truncSeq N w1) (discreteConvPow (truncSeq N w0) (d - 2)))) z =
      genPoly N w2 z * (genPoly N w1 z * (genPoly N w0 z) ^ (d - 2)) := by
    rw [← h2len,
      genPoly_discreteConv_of_support (truncSeq_support N w2) hsupp_12 z,
      genPoly_discreteConv_of_support (truncSeq_support N w1)
        (fun r hr => discreteConvPow_truncSeq_eq_zero w0 (d - 2) r hr) z,
      genPoly_truncSeq_eq, genPoly_truncSeq_eq, genPoly_discreteConvPow w0 z (d - 2)]
  have hsupp_13 : ∀ r, N + ((d - 3) * N + 1) ≤ r →
      discreteConv (truncSeq N w1) (discreteConvPow (truncSeq N w0) (d - 3)) r = 0 :=
    discreteConv_eq_zero_of_support (truncSeq_support N w1)
      (fun r hr => discreteConvPow_truncSeq_eq_zero w0 (d - 3) r hr)
  have hsupp_23 : ∀ r, N + (N + ((d - 3) * N + 1)) ≤ r →
      discreteConv (truncSeq N w1)
        (discreteConv (truncSeq N w1) (discreteConvPow (truncSeq N w0) (d - 3))) r = 0 :=
    discreteConv_eq_zero_of_support (truncSeq_support N w1) hsupp_13
  have ht3 :
      genPoly (d * N + 1)
        (discreteConv (truncSeq N w1)
          (discreteConv (truncSeq N w1)
            (discreteConv (truncSeq N w1) (discreteConvPow (truncSeq N w0) (d - 3))))) z =
      (genPoly N w1 z) ^ 3 * (genPoly N w0 z) ^ (d - 3) := by
    rw [← h3len,
      genPoly_discreteConv_of_support (truncSeq_support N w1) hsupp_23 z,
      genPoly_discreteConv_of_support (truncSeq_support N w1) hsupp_13 z,
      genPoly_discreteConv_of_support (truncSeq_support N w1)
        (fun r hr => discreteConvPow_truncSeq_eq_zero w0 (d - 3) r hr) z,
      genPoly_truncSeq_eq, genPoly_discreteConvPow w0 z (d - 3)]
    ring
  rw [ht1, ht2, ht3, Complex.ofReal_natCast, Complex.ofReal_natCast, Complex.ofReal_natCast]
  ring

/-- Rewrite the inner `n`-sum of `dft_radial_sum_upper_le` as `genPoly D c`. -/
lemma dft_n_sum_eq_genPoly (M D m : ℕ) (σ : ℝ) (c : ℕ → ℝ) :
    (∑ n ∈ Finset.range D,
      (c n : ℂ) * Complex.exp ((-(σ : ℂ)) * (n : ℂ)) * (rootOfUnity M ^ (n : ℤ)) ^ m) =
    genPoly D c (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m) := by
  unfold genPoly
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [mul_pow, ← Complex.exp_nat_mul, ← pow_mul, ← zpow_natCast (rootOfUnity M) n,
    ← zpow_natCast (rootOfUnity M ^ (n : ℤ)) m, ← zpow_mul]
  have h1 : (-(σ : ℂ)) * (n : ℂ) = (n : ℂ) * (-(σ : ℂ)) := by ring
  have h2 : ((n : ℤ) * (m : ℤ)) = ((m * n : ℕ) : ℤ) := by push_cast; ring
  rw [h1, h2, zpow_natCast]
  ring

/-- Rewrite the inner `r`-sum of `dft_radial_sum_upper_le` using `exp(σ) * rootOfUnity M ^ (-m)`. -/
lemma dft_r_sum_eq_pow (M r1 r2 m : ℕ) (σ : ℝ) (R : ℕ → ℝ) :
    (∑ r ∈ Finset.Icc r1 r2,
      (R r : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity M ^ (-(r : ℤ))) ^ m) =
    ∑ r ∈ Finset.Icc r1 r2,
      (R r : ℂ) * (Complex.exp (σ : ℂ) * rootOfUnity M ^ (-(m : ℤ))) ^ r := by
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [mul_pow, ← Complex.exp_nat_mul,
    ← zpow_natCast (rootOfUnity M ^ (-(m : ℤ))) r, ← zpow_mul,
    ← zpow_natCast (rootOfUnity M ^ (-(r : ℤ))) m, ← zpow_mul]
  have h1 : (σ : ℂ) * (r : ℂ) = (r : ℂ) * (σ : ℂ) := by ring
  have h2 : (-(r : ℤ)) * (m : ℤ) = (-(m : ℤ)) * (r : ℤ) := by ring
  rw [h1, h2]
  ring

/-- Conjugate symmetry of the radial `r`-sum under `m ↦ M - m`. -/
lemma dft_r_sum_conj {M : ℕ} (hM : 0 < M) (r1 r2 : ℕ) (σ : ℝ) (R : ℕ → ℝ)
    {m : ℕ} (hm : m ≤ M) :
    (∑ r ∈ Finset.Icc r1 r2,
      (R r : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity M ^ (-(r : ℤ))) ^ (M - m)) =
    star (∑ r ∈ Finset.Icc r1 r2,
      (R r : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity M ^ (-(r : ℤ))) ^ m) := by
  rw [Complex.star_def, map_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [map_mul, map_mul, Complex.conj_ofReal]
  have hexp : (starRingEnd ℂ) (Complex.exp ((σ : ℂ) * (r : ℂ))) =
      Complex.exp ((σ : ℂ) * (r : ℂ)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_natCast]
  have hrot : (rootOfUnity M ^ (-(r : ℤ))) ^ (M - m) =
      (starRingEnd ℂ) ((rootOfUnity M ^ (-(r : ℤ))) ^ m) := by
    have h := rootOfUnity_zpow_conj hM (-(r : ℤ)) hm
    simpa [Complex.star_def] using h
  rw [hexp, hrot]

end GeneratingPolynomialIdentities

section CBox2GenPolyEvaluators

/-- Safe `l1` norm upper bound `|re|_max + |im|_max` in units of `1 / iScale2` for a `CBox2`. -/
def CBox2.l1Bound (b : CBox2) : ℤ :=
  max (|b.re.lo|) (|b.re.hi|) + max (|b.im.lo|) (|b.im.hi|)

private lemma abs_le_max_abs_of_mem {x : ℝ} {a : IBox2} (ha : a.mem x) :
    |x| ≤ ((max (|a.lo|) (|a.hi|) : ℤ) : ℝ) / (iScale2 : ℝ) := by
  have hpos : (0 : ℝ) < (iScale2 : ℝ) := iScale2_pos
  have hlo : -((max (|a.lo|) (|a.hi|) : ℤ) : ℝ) / (iScale2 : ℝ) ≤ x := by
    have h1 : -(max (|a.lo|) (|a.hi|) : ℤ) ≤ a.lo := by
      have : |a.lo| ≤ max (|a.lo|) (|a.hi|) := le_max_left _ _
      exact neg_le.mp ((neg_le_abs a.lo).trans this)
    have h1R : -((max (|a.lo|) (|a.hi|) : ℤ) : ℝ) / (iScale2 : ℝ) ≤ (a.lo : ℝ) / (iScale2 : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hpos.le
      exact_mod_cast h1
    exact h1R.trans ha.1
  have hhi : x ≤ ((max (|a.lo|) (|a.hi|) : ℤ) : ℝ) / (iScale2 : ℝ) := by
    have h2 : a.hi ≤ max (|a.lo|) (|a.hi|) := (le_abs_self a.hi).trans (le_max_right _ _)
    have h2R : (a.hi : ℝ) / (iScale2 : ℝ) ≤ ((max (|a.lo|) (|a.hi|) : ℤ) : ℝ) / (iScale2 : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hpos.le
      exact_mod_cast h2
    exact ha.2.trans h2R
  rw [abs_le]
  exact ⟨by linarith, hhi⟩

/-- `‖z‖ ≤ b.l1Bound / iScale2` whenever `b.mem z`. -/
lemma CBox2.norm_le_l1Bound {z : ℂ} {b : CBox2} (hb : b.mem z) :
    ‖z‖ ≤ (b.l1Bound : ℝ) / (iScale2 : ℝ) := by
  have hre : |z.re| ≤ ((max (|b.re.lo|) (|b.re.hi|) : ℤ) : ℝ) / (iScale2 : ℝ) :=
    abs_le_max_abs_of_mem hb.1
  have him : |z.im| ≤ ((max (|b.im.lo|) (|b.im.hi|) : ℤ) : ℝ) / (iScale2 : ℝ) :=
    abs_le_max_abs_of_mem hb.2
  have hnorm : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
  unfold CBox2.l1Bound
  push_cast
  rw [add_div]
  linarith

/-- Product of `CBox2` values indexed by a list of exponents. -/
def evalExpProd2 (boxes : List CBox2) : List ℕ → CBox2
  | [] => CBox2.ofIBox (IBox2.ofInt 1)
  | e :: rest => (boxes.getD e (CBox2.ofIBox (IBox2.ofInt 0))).mulFast (evalExpProd2 boxes rest)

lemma mem_evalExpProd2 {boxes : List CBox2} {g : ℕ → ℂ}
    (hboxes : ∀ e, e < boxes.length → (boxes.getD e (CBox2.ofIBox (IBox2.ofInt 0))).mem (g e)) :
    ∀ (L : List ℕ), (∀ e ∈ L, e < boxes.length) →
      (evalExpProd2 boxes L).mem ((L.map g).prod)
  | [], _ => by
      simpa [evalExpProd2] using CBox2.mem_ofIBox (IBox2.mem_ofInt 1)
  | e :: rest, hL => by
      simp only [evalExpProd2, List.map_cons, List.prod_cons]
      have he : e < boxes.length := hL e (by simp)
      have hrest : ∀ e' ∈ rest, e' < boxes.length := fun e' he' => hL e' (by simp [he'])
      exact CBox2.mem_mulFast (hboxes e he) (mem_evalExpProd2 hboxes rest hrest)

/-- Computable `CBox2` evaluator for `oneMarkedBlockGenPoly d N f0 f1 B z`. -/
def evalOneMarkedBlock2 (d : ℕ) (f0Boxes f1Boxes : List CBox2) (B : List ℕ) : CBox2 :=
  if B.length ≤ d then
    let f0_0 := f0Boxes.getD 0 (CBox2.ofIBox (IBox2.ofInt 0))
    let f1_0 := f1Boxes.getD 0 (CBox2.ofIBox (IBox2.ofInt 0))
    let t1 := CBox2.scaleInt ((d - B.length : ℕ) : ℤ)
      ((f1_0.mulFast (evalExpProd2 f0Boxes B)).mulFast (f0_0.pow (d - 1 - B.length)))
    let t2 := (List.finRange B.length).foldl (fun acc idx =>
      let f1_e := f1Boxes.getD (B.get idx) (CBox2.ofIBox (IBox2.ofInt 0))
      let term := (f1_e.mulFast (evalExpProd2 f0Boxes (B.eraseIdx idx.val))).mulFast
        (f0_0.pow (d - B.length))
      acc.add term) (CBox2.ofIBox (IBox2.ofInt 0))
    t1.add t2
  else CBox2.ofIBox (IBox2.ofInt 0)

private lemma mem_foldl_cbox_add {α : Type*} (bf : α → CBox2) (vf : α → ℂ)
    (hmem : ∀ a, (bf a).mem (vf a)) :
    ∀ (L : List α) (initB : CBox2) (initV : ℂ),
      initB.mem initV →
      (L.foldl (fun acc a => acc.add (bf a)) initB).mem (initV + (L.map vf).sum)
  | [], initB, initV, hinit => by
      simpa using hinit
  | a :: rest, initB, initV, hinit => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hstep := mem_foldl_cbox_add bf vf hmem rest (initB.add (bf a)) (initV + vf a)
        (CBox2.mem_add hinit (hmem a))
      have heq : initV + vf a + (rest.map vf).sum = initV + (vf a + (rest.map vf).sum) := by ring
      rwa [heq] at hstep

/-- Soundness of `evalOneMarkedBlock2`. -/
theorem mem_evalOneMarkedBlock2 {d N : ℕ} {f0 f1 : ℕ → ℝ} {z : ℂ}
    {f0Boxes f1Boxes : List CBox2} {B : List ℕ}
    (hf0_0 : 0 < f0Boxes.length) (hf1_0 : 0 < f1Boxes.length)
    (hB0 : ∀ e ∈ B, e < f0Boxes.length) (hB1 : ∀ e ∈ B, e < f1Boxes.length)
    (hf0 : ∀ e, e < f0Boxes.length →
      (f0Boxes.getD e (CBox2.ofIBox (IBox2.ofInt 0))).mem (sourceShellGenPoly N f0 e z))
    (hf1 : ∀ e, e < f1Boxes.length →
      (f1Boxes.getD e (CBox2.ofIBox (IBox2.ofInt 0))).mem (sourceShellGenPoly N f1 e z)) :
    (evalOneMarkedBlock2 d f0Boxes f1Boxes B).mem (oneMarkedBlockGenPoly d N f0 f1 B z) := by
  unfold evalOneMarkedBlock2 oneMarkedBlockGenPoly
  split_ifs with hB
  · have ht1 :
        (CBox2.scaleInt ((d - B.length : ℕ) : ℤ)
          (((f1Boxes.getD 0 (CBox2.ofIBox (IBox2.ofInt 0))).mulFast
            (evalExpProd2 f0Boxes B)).mulFast
            ((f0Boxes.getD 0 (CBox2.ofIBox (IBox2.ofInt 0))).pow (d - 1 - B.length)))).mem
          (((d - B.length : ℕ) : ℂ) * sourceShellGenPoly N f1 0 z *
            (B.map (fun e => sourceShellGenPoly N f0 e z)).prod *
            (sourceShellGenPoly N f0 0 z) ^ (d - 1 - B.length)) := by
      have hm1 := CBox2.mem_mulFast (hf1 0 hf1_0) (mem_evalExpProd2 hf0 B hB0)
      have hm2 := CBox2.mem_mulFast hm1 (CBox2.mem_pow (hf0 0 hf0_0) (d - 1 - B.length))
      have hs := CBox2.mem_scaleInt ((d - B.length : ℕ) : ℤ) hm2
      have heq : (((d - B.length : ℕ) : ℤ) : ℂ) *
          (sourceShellGenPoly N f1 0 z *
            (B.map (fun e => sourceShellGenPoly N f0 e z)).prod *
            (sourceShellGenPoly N f0 0 z) ^ (d - 1 - B.length)) =
          ((d - B.length : ℕ) : ℂ) * sourceShellGenPoly N f1 0 z *
            (B.map (fun e => sourceShellGenPoly N f0 e z)).prod *
            (sourceShellGenPoly N f0 0 z) ^ (d - 1 - B.length) := by
        push_cast
        ring
      rwa [heq] at hs
    have ht2 :
        ((List.finRange B.length).foldl (fun acc idx =>
          let f1_e := f1Boxes.getD (B.get idx) (CBox2.ofIBox (IBox2.ofInt 0))
          let term := (f1_e.mulFast (evalExpProd2 f0Boxes (B.eraseIdx idx.val))).mulFast
            ((f0Boxes.getD 0 (CBox2.ofIBox (IBox2.ofInt 0))).pow (d - B.length))
          acc.add term) (CBox2.ofIBox (IBox2.ofInt 0))).mem
          (((List.finRange B.length).map (fun idx =>
            sourceShellGenPoly N f1 (B.get idx) z *
              ((B.eraseIdx idx.val).map (fun e => sourceShellGenPoly N f0 e z)).prod *
              (sourceShellGenPoly N f0 0 z) ^ (d - B.length))).sum) := by
      have hterm : ∀ idx : Fin B.length,
          (((f1Boxes.getD (B.get idx) (CBox2.ofIBox (IBox2.ofInt 0))).mulFast
              (evalExpProd2 f0Boxes (B.eraseIdx idx.val))).mulFast
            ((f0Boxes.getD 0 (CBox2.ofIBox (IBox2.ofInt 0))).pow (d - B.length))).mem
            (sourceShellGenPoly N f1 (B.get idx) z *
              ((B.eraseIdx idx.val).map (fun e => sourceShellGenPoly N f0 e z)).prod *
              (sourceShellGenPoly N f0 0 z) ^ (d - B.length)) := by
        intro idx
        have hget1 : B.get idx < f1Boxes.length := hB1 (B.get idx) (get_mem_aux B idx)
        have herase0 : ∀ e ∈ B.eraseIdx idx.val, e < f0Boxes.length := fun e he =>
          hB0 e (mem_of_mem_eraseIdx_aux B idx.val he)
        exact CBox2.mem_mulFast
          (CBox2.mem_mulFast (hf1 (B.get idx) hget1) (mem_evalExpProd2 hf0 (B.eraseIdx idx.val) herase0))
          (CBox2.mem_pow (hf0 0 hf0_0) (d - B.length))
      have h0 : (CBox2.ofIBox (IBox2.ofInt 0)).mem (0 : ℂ) := by
        simpa using CBox2.mem_ofIBox (IBox2.mem_ofInt 0)
      have hfold := mem_foldl_cbox_add _ _ hterm (List.finRange B.length) _ 0 h0
      simpa only [zero_add] using hfold
    exact CBox2.mem_add ht1 ht2
  · simpa using CBox2.mem_ofIBox (IBox2.mem_ofInt 0)

/-- Computable `CBox2` evaluator for `threePartitionGenPoly d N w0 w1 w2 w3 z`. -/
def evalThreePartition2 (d : ℕ) (w0Box w1Box w2Box w3Box : CBox2) : CBox2 :=
  let t1 := CBox2.scaleInt (d : ℤ) (w3Box.mulFast (w0Box.pow (d - 1)))
  let t2 := CBox2.scaleInt ((d * (d - 1) : ℕ) : ℤ)
    ((w2Box.mulFast w1Box).mulFast (w0Box.pow (d - 2)))
  let t3 := CBox2.scaleInt ((d * (d - 1) * (d - 2) / 6 : ℕ) : ℤ)
    ((w1Box.pow 3).mulFast (w0Box.pow (d - 3)))
  (t1.add t2).add t3

/-- Soundness of `evalThreePartition2`. -/
theorem mem_evalThreePartition2 {d N : ℕ} {w0 w1 w2 w3 : ℕ → ℝ} {z : ℂ}
    {w0Box w1Box w2Box w3Box : CBox2}
    (h0 : w0Box.mem (genPoly N w0 z)) (h1 : w1Box.mem (genPoly N w1 z))
    (h2 : w2Box.mem (genPoly N w2 z)) (h3 : w3Box.mem (genPoly N w3 z)) :
    (evalThreePartition2 d w0Box w1Box w2Box w3Box).mem
      (threePartitionGenPoly d N w0 w1 w2 w3 z) := by
  unfold evalThreePartition2 threePartitionGenPoly
  have ht1 : (CBox2.scaleInt (d : ℤ) (w3Box.mulFast (w0Box.pow (d - 1)))).mem
      ((d : ℂ) * genPoly N w3 z * (genPoly N w0 z) ^ (d - 1)) := by
    have h := CBox2.mem_scaleInt (d : ℤ) (CBox2.mem_mulFast h3 (CBox2.mem_pow h0 (d - 1)))
    have heq : ((d : ℤ) : ℂ) * (genPoly N w3 z * (genPoly N w0 z) ^ (d - 1)) =
        (d : ℂ) * genPoly N w3 z * (genPoly N w0 z) ^ (d - 1) := by push_cast; ring
    rwa [heq] at h
  have ht2 : (CBox2.scaleInt ((d * (d - 1) : ℕ) : ℤ)
      ((w2Box.mulFast w1Box).mulFast (w0Box.pow (d - 2)))).mem
      (((d * (d - 1) : ℕ) : ℂ) * genPoly N w2 z * genPoly N w1 z *
        (genPoly N w0 z) ^ (d - 2)) := by
    have h := CBox2.mem_scaleInt ((d * (d - 1) : ℕ) : ℤ)
      (CBox2.mem_mulFast (CBox2.mem_mulFast h2 h1) (CBox2.mem_pow h0 (d - 2)))
    have heq : (((d * (d - 1) : ℕ) : ℤ) : ℂ) *
        (genPoly N w2 z * genPoly N w1 z * (genPoly N w0 z) ^ (d - 2)) =
        ((d * (d - 1) : ℕ) : ℂ) * genPoly N w2 z * genPoly N w1 z *
          (genPoly N w0 z) ^ (d - 2) := by push_cast; ring
    rwa [heq] at h
  have ht3 : (CBox2.scaleInt ((d * (d - 1) * (d - 2) / 6 : ℕ) : ℤ)
      ((w1Box.pow 3).mulFast (w0Box.pow (d - 3)))).mem
      (((d * (d - 1) * (d - 2) / 6 : ℕ) : ℂ) * (genPoly N w1 z) ^ 3 *
        (genPoly N w0 z) ^ (d - 3)) := by
    have h := CBox2.mem_scaleInt ((d * (d - 1) * (d - 2) / 6 : ℕ) : ℤ)
      (CBox2.mem_mulFast (CBox2.mem_pow h1 3) (CBox2.mem_pow h0 (d - 3)))
    have heq : (((d * (d - 1) * (d - 2) / 6 : ℕ) : ℤ) : ℂ) *
        ((genPoly N w1 z) ^ 3 * (genPoly N w0 z) ^ (d - 3)) =
        ((d * (d - 1) * (d - 2) / 6 : ℕ) : ℂ) * (genPoly N w1 z) ^ 3 *
          (genPoly N w0 z) ^ (d - 3) := by push_cast; ring
    rwa [heq] at h
  exact CBox2.mem_add (CBox2.mem_add ht1 ht2) ht3

end CBox2GenPolyEvaluators

section SourceDFTVerifier

/-- Upper bound (in units of `1 / iScale2`) on `(F 0).re + 2 * ∑ m ∈ Ico 1 K, (F m).re`. -/
def dftLowReUpper2 (f0 : CBox2) (fRest : List CBox2) : ℤ :=
  f0.re.hi + 2 * fRest.foldl (fun acc b => acc + b.re.hi) 0

/-- Upper bound (in units of `1 / iScale2`) on `2 * ∑ m ∈ Ico K m_hi, ‖F m‖`. -/
def dftMidNormUpper2 (fMid : List CBox2) : ℤ :=
  2 * fMid.foldl (fun acc b => acc + b.l1Bound) 0

/-- Pure-integer certificate check for a three-region DFT radial upper bound against
`sourceTargetBound target / cNorm ^ 40 = (target * 23685317815) / (40 * 10 ^ 42)`. -/
def checkSourceDFTUpper2 (H : ℕ) (f0 : CBox2) (fRest fMid : List CBox2)
    (hiScaled aliasScaled : ℤ) (target : ℕ) : Bool :=
  let totalScaled : ℤ :=
    dftLowReUpper2 f0 fRest + dftMidNormUpper2 fMid + hiScaled + (2 * (H : ℤ)) * aliasScaled
  decide (0 < H ∧ totalScaled * 40 * (10 : ℤ) ^ 22 ≤
    (target : ℤ) * 23685317815 * (2 * (H : ℤ)))

private lemma foldl_int_add_eq_sum (g : CBox2 → ℤ) :
    ∀ (L : List CBox2) (init : ℤ),
      L.foldl (fun acc b => acc + g b) init = init + (L.map g).sum
  | [], init => by simp
  | b :: rest, init => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [foldl_int_add_eq_sum g rest (init + g b)]
      ring

private lemma list_sum_re_le_foldl {K : ℕ} {F : ℕ → ℂ} {fRest : List CBox2}
    (hlen : fRest.length = K - 1)
    (hmem : ∀ j (hj : j < fRest.length), (fRest[j]'hj).mem (F (1 + j))) :
    ∑ m ∈ Finset.Ico 1 K, (F m).re ≤
      ((fRest.foldl (fun acc b => acc + b.re.hi) 0 : ℤ) : ℝ) / (iScale2 : ℝ) := by
  have hre : ∀ j (hj : j < K - 1),
      (F (1 + j)).re ≤ (((fRest[j]'(by omega)).re.hi : ℤ) : ℝ) / (iScale2 : ℝ) :=
    fun j hj => (hmem j (by omega)).1.2
  have hsum_ico : ∑ m ∈ Finset.Ico 1 K, (F m).re = ∑ j ∈ Finset.range (K - 1), (F (1 + j)).re := by
    by_cases hK : 1 ≤ K
    · rw [Finset.sum_Ico_eq_sum_range]
    · have hK0 : K = 0 := by omega
      subst hK0
      simp
  rw [hsum_ico]
  have hle : ∑ j ∈ Finset.range (K - 1), (F (1 + j)).re ≤
      ∑ j ∈ Finset.range fRest.length,
        (((fRest.getD j (CBox2.ofIBox (IBox2.ofInt 0))).re.hi : ℤ) : ℝ) / (iScale2 : ℝ) := by
    rw [hlen]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hj' : j < K - 1 := Finset.mem_range.mp hj
    have hjf : j < fRest.length := by omega
    rw [List.getD_eq_getElem _ _ hjf]
    exact hre j hj'
  refine hle.trans (le_of_eq ?_)
  rw [foldl_int_add_eq_sum (fun b => b.re.hi) fRest 0, zero_add, ← Finset.sum_div]
  congr 1
  have hlist : ∀ (L : List CBox2),
      ∑ j ∈ Finset.range L.length,
        (((L.getD j (CBox2.ofIBox (IBox2.ofInt 0))).re.hi : ℤ) : ℝ) =
      (((L.map (fun b => b.re.hi)).sum : ℤ) : ℝ) := by
    intro L
    induction L with
    | nil => simp
    | cons b rest ih =>
        simp only [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons,
          Int.cast_add]
        have h0 : ((b :: rest).getD 0 (CBox2.ofIBox (IBox2.ofInt 0))) = b := rfl
        have hs : ∀ j, ((b :: rest).getD (j + 1) (CBox2.ofIBox (IBox2.ofInt 0))) =
            rest.getD j (CBox2.ofIBox (IBox2.ofInt 0)) := fun _ => rfl
        simp only [h0, hs]
        rw [ih, add_comm]
  exact hlist fRest

private lemma list_sum_norm_le_foldl {K m_hi : ℕ} (hKm : K ≤ m_hi)
    {F : ℕ → ℂ} {fMid : List CBox2}
    (hlen : fMid.length = m_hi - K)
    (hmem : ∀ j (hj : j < fMid.length), (fMid[j]'hj).mem (F (K + j))) :
    ∑ m ∈ Finset.Ico K m_hi, ‖F m‖ ≤
      ((fMid.foldl (fun acc b => acc + b.l1Bound) 0 : ℤ) : ℝ) / (iScale2 : ℝ) := by
  have hsum_ico : ∑ m ∈ Finset.Ico K m_hi, ‖F m‖ =
      ∑ j ∈ Finset.range (m_hi - K), ‖F (K + j)‖ := Finset.sum_Ico_eq_sum_range _ K m_hi
  rw [hsum_ico]
  have hle : ∑ j ∈ Finset.range (m_hi - K), ‖F (K + j)‖ ≤
      ∑ j ∈ Finset.range fMid.length,
        (((fMid.getD j (CBox2.ofIBox (IBox2.ofInt 0))).l1Bound : ℤ) : ℝ) / (iScale2 : ℝ) := by
    rw [hlen]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hj' : j < m_hi - K := Finset.mem_range.mp hj
    have hjf : j < fMid.length := by omega
    rw [List.getD_eq_getElem _ _ hjf]
    exact CBox2.norm_le_l1Bound (hmem j hjf)
  refine hle.trans (le_of_eq ?_)
  rw [foldl_int_add_eq_sum (fun b => b.l1Bound) fMid 0, zero_add, ← Finset.sum_div]
  congr 1
  have hlist : ∀ (L : List CBox2),
      ∑ j ∈ Finset.range L.length,
        (((L.getD j (CBox2.ofIBox (IBox2.ofInt 0))).l1Bound : ℤ) : ℝ) =
      (((L.map (fun b => b.l1Bound)).sum : ℤ) : ℝ) := by
    intro L
    induction L with
    | nil => simp
    | cons b rest ih =>
        simp only [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons,
          Int.cast_add]
        have h0 : ((b :: rest).getD 0 (CBox2.ofIBox (IBox2.ofInt 0))) = b := rfl
        have hs : ∀ j, ((b :: rest).getD (j + 1) (CBox2.ofIBox (IBox2.ofInt 0))) =
            rest.getD j (CBox2.ofIBox (IBox2.ofInt 0)) := fun _ => rfl
        simp only [h0, hs]
        rw [ih, add_comm]
  exact hlist fMid

/-- Soundness of `checkSourceDFTUpper2`: combines `dft_radial_sum_upper_le` and
`dft_three_region_upper_le` to certify `∑ r ∈ Icc r1 r2, R r * c r ≤ (target * 23685317815) / (40 * 10^42)`. -/
theorem checkSourceDFTUpper2_sound {H K m_hi D r1 r2 target : ℕ}
    (hK1 : 1 ≤ K) (hKm : K ≤ m_hi) (hmH : m_hi ≤ H)
    (hr12 : r1 ≤ r2) (hr2M : r2 < 2 * H) (hr2D : r2 < D)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (R c : ℕ → ℝ) (hc_nn : ∀ n, 0 ≤ c n)
    {f0 : CBox2} {fRest fMid : List CBox2} {hiScaled aliasScaled : ℤ}
    (hchk : checkSourceDFTUpper2 H f0 fRest fMid hiScaled aliasScaled target = true)
    (hlenRest : fRest.length = K - 1)
    (hlenMid : fMid.length = m_hi - K)
    (hconj : ∀ m, 1 ≤ m → m < H →
      (∑ r ∈ Finset.Icc r1 r2,
          (R r : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity (2 * H) ^ (-(r : ℤ))) ^ (2 * H - m)) *
        genPoly D c (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ (2 * H - m)) =
      star ((∑ r ∈ Finset.Icc r1 r2,
          (R r : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity (2 * H) ^ (-(r : ℤ))) ^ m) *
        genPoly D c (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)))
    (hf0 : f0.mem
      ((∑ r ∈ Finset.Icc r1 r2,
          (R r : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity (2 * H) ^ (-(r : ℤ))) ^ 0) *
        genPoly D c (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ 0)))
    (hfRest : ∀ j (hj : j < fRest.length),
      (fRest[j]'hj).mem
        ((∑ r ∈ Finset.Icc r1 r2,
            (R r : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity (2 * H) ^ (-(r : ℤ))) ^ (1 + j)) *
          genPoly D c (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ (1 + j))))
    (hfMid : ∀ j (hj : j < fMid.length),
      (fMid[j]'hj).mem
        ((∑ r ∈ Finset.Icc r1 r2,
            (R r : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity (2 * H) ^ (-(r : ℤ))) ^ (K + j)) *
          genPoly D c (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ (K + j))))
    (hhi : 2 * ∑ m ∈ Finset.Ico m_hi H,
        ‖(∑ r ∈ Finset.Icc r1 r2,
            (R r : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity (2 * H) ^ (-(r : ℤ))) ^ m) *
          genPoly D c (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)‖ +
        ‖(∑ r ∈ Finset.Icc r1 r2,
            (R r : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity (2 * H) ^ (-(r : ℤ))) ^ H) *
          genPoly D c (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ H)‖ ≤
        (hiScaled : ℝ) / (iScale2 : ℝ))
    (halias : (∑ r ∈ Finset.Icc r1 r2, |R r| * Real.exp (σ * (r : ℝ))) *
        Real.exp (-σ * ((2 * H : ℕ) : ℝ)) * ∑ n ∈ Finset.range D, c n ≤
        (aliasScaled : ℝ) / (iScale2 : ℝ)) :
    ∑ r ∈ Finset.Icc r1 r2, R r * c r ≤
      ((target : ℝ) * 23685317815) / (40 * (10 : ℝ) ^ 42) := by
  unfold checkSourceDFTUpper2 at hchk
  dsimp only at hchk
  rw [decide_eq_true_eq] at hchk
  rcases hchk with ⟨hH, hle⟩
  have hMpos : 0 < 2 * H := by omega
  let F : ℕ → ℂ := fun m =>
    (∑ r ∈ Finset.Icc r1 r2,
        (R r : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity (2 * H) ^ (-(r : ℤ))) ^ m) *
      genPoly D c (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m)
  have hrad := dft_radial_sum_upper_le (M := 2 * H) (D := D) (r1 := r1) (r2 := r2)
    hMpos hr12 hr2M hr2D hσ R c hc_nn
  have hrew : ∑ m ∈ Finset.range (2 * H),
      (∑ r ∈ Finset.Icc r1 r2,
        (R r : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity (2 * H) ^ (-(r : ℤ))) ^ m) *
      (∑ n ∈ Finset.range D,
        (c n : ℂ) * Complex.exp ((-(σ : ℂ)) * (n : ℂ)) * (rootOfUnity (2 * H) ^ (n : ℤ)) ^ m) =
      ∑ m ∈ Finset.range (2 * H), F m := by
    refine Finset.sum_congr rfl (fun m _ => ?_)
    dsimp only [F]
    rw [dft_n_sum_eq_genPoly]
  rw [hrew] at hrad
  have hlo : (F 0).re + 2 * ∑ m ∈ Finset.Ico 1 K, (F m).re ≤
      (dftLowReUpper2 f0 fRest : ℝ) / (iScale2 : ℝ) := by
    have h0le : (F 0).re ≤ (f0.re.hi : ℝ) / (iScale2 : ℝ) := hf0.1.2
    have hrest := list_sum_re_le_foldl hlenRest hfRest
    unfold dftLowReUpper2
    push_cast
    rw [add_div, mul_div_assoc]
    linarith
  have hmid : 2 * ∑ m ∈ Finset.Ico K m_hi, ‖F m‖ ≤
      (dftMidNormUpper2 fMid : ℝ) / (iScale2 : ℝ) := by
    have hm := list_sum_norm_le_foldl hKm hlenMid hfMid
    unfold dftMidNormUpper2
    push_cast
    rw [mul_div_assoc]
    linarith
  have h3 := dft_three_region_upper_le hH hK1 hKm hmH F hconj hlo hmid hhi
  have h2Hpos : (0 : ℝ) < ((2 * H : ℕ) : ℝ) := Nat.cast_pos.mpr hMpos
  have hscPos : (0 : ℝ) < (iScale2 : ℝ) := iScale2_pos
  have hcomb :
      ((dftLowReUpper2 f0 fRest : ℝ) / (iScale2 : ℝ) +
          (dftMidNormUpper2 fMid : ℝ) / (iScale2 : ℝ) +
          (hiScaled : ℝ) / (iScale2 : ℝ)) / ((2 * H : ℕ) : ℝ) +
        (aliasScaled : ℝ) / (iScale2 : ℝ) =
      ((dftLowReUpper2 f0 fRest + dftMidNormUpper2 fMid + hiScaled +
          2 * (H : ℤ) * aliasScaled : ℤ) : ℝ) / (((2 * H : ℕ) : ℝ) * (iScale2 : ℝ)) := by
    push_cast
    field_simp [h2Hpos.ne', hscPos.ne']
    ring
  have hfinal :
      ((dftLowReUpper2 f0 fRest + dftMidNormUpper2 fMid + hiScaled +
          2 * (H : ℤ) * aliasScaled : ℤ) : ℝ) / (((2 * H : ℕ) : ℝ) * (iScale2 : ℝ)) ≤
      ((target : ℝ) * 23685317815) / (40 * (10 : ℝ) ^ 42) := by
    have hdenL : (0 : ℝ) < ((2 * H : ℕ) : ℝ) * (iScale2 : ℝ) := mul_pos h2Hpos hscPos
    have hdenR : (0 : ℝ) < 40 * (10 : ℝ) ^ 42 := by positivity
    rw [div_le_div_iff₀ hdenL hdenR]
    have hleR : ((dftLowReUpper2 f0 fRest + dftMidNormUpper2 fMid + hiScaled +
        2 * (H : ℤ) * aliasScaled : ℤ) : ℝ) * 40 * (10 : ℝ) ^ 22 ≤
        (target : ℝ) * 23685317815 * (2 * (H : ℝ)) := by
      exact_mod_cast hle
    have hiSc : (iScale2 : ℝ) = (10 : ℝ) ^ 20 := by
      unfold iScale2
      norm_num
    rw [hiSc]
    have h2H : ((2 * H : ℕ) : ℝ) = 2 * (H : ℝ) := by push_cast; ring
    rw [h2H]
    have hmul : ((dftLowReUpper2 f0 fRest + dftMidNormUpper2 fMid + hiScaled +
          2 * (H : ℤ) * aliasScaled : ℤ) : ℝ) * (40 * (10 : ℝ) ^ 42) =
        (((dftLowReUpper2 f0 fRest + dftMidNormUpper2 fMid + hiScaled +
          2 * (H : ℤ) * aliasScaled : ℤ) : ℝ) * 40 * (10 : ℝ) ^ 22) * (10 : ℝ) ^ 20 := by ring
    have hrhs : (target : ℝ) * 23685317815 * (2 * (H : ℝ) * (10 : ℝ) ^ 20) =
        ((target : ℝ) * 23685317815 * (2 * (H : ℝ))) * (10 : ℝ) ^ 20 := by ring
    rw [hmul, hrhs]
    exact mul_le_mul_of_nonneg_right hleR (by positivity)
  linarith

end SourceDFTVerifier

section DFTWitnessConstructors

/-- Construct an `OuterRootWitness` directly at `sourceTargetBound target`
(retaining full precision with zero rational rounding loss). -/
noncomputable def mkOuterRootWitness_dft (g : Fin 6) (j target : ℕ)
    (hlint : ∀ i : Fin 40,
      ∫⁻ X : Fin 40 → FiniteMeasure ℝ,
        ENNReal.ofReal (physicalSourceCover g j X *
          ((∏ k : Fin 40, (trialProfileValue (trialCellIndex (X k)) : ℝ) ^ 2) *
            trialPolyCell (fun k => trialCellIndex (X k)) ^ 2))
        ∂Measure.pi (fun _ : Fin 40 => trialPhysicalMeasure) ≤
        ENNReal.ofReal (sourceTargetBound target)) :
    OuterRootWitness g j target :=
  { B := sourceTargetBound target
    hB_nonneg := sourceTargetBound_nonneg target
    hlintegral := fun i => (outerRoot_lintegral_le_drop_faceWeight g j i).trans (hlint i)
    hnum := sourceTargetBound_hnum target }

/-- Construct an `OuterFace0Witness` directly at `sourceTargetBound target`,
automatically dropping `faceWeightCell ≤ 1` and discharging `hcap`. -/
noncomputable def mkOuterFace0Witness_dft (j target : ℕ)
    (hlint : ∀ i : Fin 40,
      ∫⁻ X : Fin 40 → FiniteMeasure ℝ,
        ENNReal.ofReal (physicalSourceCover 0 j X *
          (outerShellPrefix 1 (fun k => trialCellIndex (i.removeNth X k)) ^ 2 +
            outerShellPrefix 2 (fun k => trialCellIndex (i.removeNth X k)) ^ 2))
        ∂Measure.pi (fun _ : Fin 40 => trialPhysicalMeasure) ≤
        ENNReal.ofReal (sourceTargetBound target)) :
    OuterFace0Witness j target :=
  { B := sourceTargetBound target
    hB_nonneg := sourceTargetBound_nonneg target
    hcap := outer0_hcap j
    hlintegral := fun i => (outerFace0_lintegral_le_drop_faceWeight j i).trans (hlint i)
    hnum := sourceTargetBound_hnum target }

/-- Construct an `OuterFace1Witness` directly at `sourceTargetBound target`,
automatically dropping `faceWeightCell ≤ 1` and discharging `hcap`. -/
noncomputable def mkOuterFace1Witness_dft (j target : ℕ)
    (hlint : ∀ i : Fin 40,
      ∫⁻ X : Fin 40 → FiniteMeasure ℝ,
        ENNReal.ofReal (physicalSourceCover 1 j X *
          outerShellPrefix 2 (fun k => trialCellIndex (i.removeNth X k)) ^ 2)
        ∂Measure.pi (fun _ : Fin 40 => trialPhysicalMeasure) ≤
        ENNReal.ofReal (sourceTargetBound target)) :
    OuterFace1Witness j target :=
  { B := sourceTargetBound target
    hB_nonneg := sourceTargetBound_nonneg target
    hcap := outer1_hcap j
    hlintegral := fun i => (outerFace1_lintegral_le_drop_faceWeight j i).trans (hlint i)
    hnum := sourceTargetBound_hnum target }

/-- Construct an `InnerMassWitness` for `g = 2, 3, 4, 5` directly at `sourceTargetBound target`. -/
noncomputable def mkInnerMassWitness_dft (g : Fin 6) (hg : 2 ≤ g.val) (j target : ℕ)
    (hlint : ∫⁻ Y : Fin 39 → FiniteMeasure ℝ,
        ENNReal.ofReal (physicalSourceCover g j Y *
          outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2)
        ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure) ≤
        ENNReal.ofReal (sourceTargetBound target)) :
    InnerMassWitness g j target :=
  { B := sourceTargetBound target
    hB_nonneg := sourceTargetBound_nonneg target
    hcap := by
      fin_cases g
      · exfalso; dsimp at hg; omega
      · exfalso; dsimp at hg; omega
      · exact inner2_hcap j
      · exact inner3_hcap j
      · exact inner4_hcap j
      · exact inner5_hcap j
    hlintegral := hlint
    hnum := sourceTargetBound_hnum target }

end DFTWitnessConstructors

end PrimeGap186
