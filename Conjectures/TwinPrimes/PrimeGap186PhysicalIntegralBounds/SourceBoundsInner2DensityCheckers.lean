import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2JetSum

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set PrimeGap186PhysicalIntegralBounds

namespace PrimeGap186

section Kind12HSBoundsAndCombine
/-- Public copy of the `outerShellPrefix 2` kernel expansion. -/
lemma outerShellPrefix_two_eq_kernel' (y : Fin 39 → ℕ) :
    outerShellPrefix 2 y =
      (∏ l : Fin 39, (trialProfileValue (y l) : ℝ)) * (1 / (10000000000 : ℝ)) *
        ∑ s : Fin 11, trialKernel012 s (∑ l : Fin 39, y l) *
          trialAngularCell (trialAngularSignature s) y := by
  unfold outerShellPrefix trialKernel012 trialKernel01 trialKernel0
  have h0 := trialShellMarginal_eq_kernel 68225 0 89197 (fun u => u ≤ 89196) (fun u => by omega) y
  have h1 := trialShellMarginal_eq_kernel 49152 89197 95599 (fun u => 89196 < u ∧ u ≤ 95598) (fun u => by omega) y
  have h2 := trialShellMarginal_eq_kernel 46580 95599 98264 (fun u => 95598 < u ∧ u ≤ 98263) (fun u => by omega) y
  simp only [Nat.cast_ofNat] at h0 h1 h2
  change trialShellMarginal (68225 * (trialMesh : ℝ)) (fun r => r ≤ 89196) y +
      trialShellMarginal (49152 * (trialMesh : ℝ)) (fun r => 89196 < r ∧ r ≤ 95598) y +
      trialShellMarginal (46580 * (trialMesh : ℝ)) (fun r => 95598 < r ∧ r ≤ 98263) y = _
  rw [h0, h1, h2, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine congr_arg₂ (· * ·) rfl (Finset.sum_congr rfl (fun s _ => by ring))

/-- Reindexing identity discharging `hS_bound` in `certify_inner2_kind1_cell_row_scaled` (`j = 5`). -/
theorem inner2_kind1_hS_bound (N_bins : ℕ) (t : ℕ → ℝ) :
    let thr : ℝ := (physicalSourceGroup 2).threshold
    let ord : ℝ := (physicalSourceGroup 2).order
    let w00 : ℕ → ℕ → ℝ := fun m j =>
      trialCellWeight (t (m + 1)) j * (trialProfileValue j : ℝ) ^ 2 / (cNorm : ℝ)
    let w10 : ℕ → ℕ → ℝ := fun m j =>
      (trialCellWeight (t (m + 1)) j - trialCellWeight ((thr - t (m + 1)) / ord) j) *
        (trialProfileValue j : ℝ) ^ 2 / (cNorm : ℝ)
    let w01 : ℕ → ℕ → ℝ := fun m j =>
      (∑ dq ∈ Finset.Icc ⌊t m / (trialMesh : ℝ)⌋₊ (min (⌊t (m + 1) / (trialMesh : ℝ)⌋₊ + 1) j),
        trialCellWeight (t (m + 1)) (j - dq)) * (trialProfileValue j : ℝ) ^ 2 / (cNorm : ℝ)
    let w11 : ℕ → ℕ → ℝ := fun m j =>
      (∑ dq ∈ Finset.Icc ⌊t m / (trialMesh : ℝ)⌋₊ (min (⌊t (m + 1) / (trialMesh : ℝ)⌋₊ + 1) j),
        (trialCellWeight (t (m + 1)) (j - dq) -
          trialCellWeight ((thr - t (m + 1)) / ord) (j - dq))) *
        (trialProfileValue j : ℝ) ^ 2 / (cNorm : ℝ)
    let S : Fin 11 → Fin 11 → ℕ → ℝ := fun s₁ s₂ n =>
      ∑ m ∈ Finset.range N_bins, (3 * (trialMesh : ℝ) / t m) *
        inner2Kind1BinSeq (w00 m) (w10 m) (w01 m) (w11 m) s₁ s₂ n
    (∑ m ∈ Finset.range N_bins,
      (3 * (trialMesh : ℝ) / t m) *
        ∑ dq ∈ Finset.Icc ⌊t m / (trialMesh : ℝ)⌋₊ (⌊t (m + 1) / (trialMesh : ℝ)⌋₊ + 1),
          ∑ r ∈ Finset.Icc 84931 87233,
            if dq ≤ r then
              ∑ idx : Fin 39 → Fin (r - dq + 1),
                if (∑ l : Fin 39, (idx l).val) = r - dq then
                  ∑ k : Fin 39,
                    outerShellPrefix 2 (fun l => if l = k then (idx l).val + dq else (idx l).val) ^ 2 *
                    ∑ i : Fin 39,
                      ∏ l : Fin 39,
                        if l = i then
                          (trialCellWeight (t (m + 1)) (idx l).val -
                            trialCellWeight ((thr - t (m + 1)) / ord) (idx l).val)
                        else trialCellWeight (t (m + 1)) (idx l).val
                else 0
            else 0) ≤
      (cNorm : ℝ) ^ 40 * ∑ r ∈ Finset.Icc 84931 87233, (1 / (cNorm : ℝ)) *
        ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (trialKernel012 s₁ r / (10000000000 : ℝ)) *
          (trialKernel012 s₂ r / (10000000000 : ℝ)) * S s₁ s₂ r := by
  intro thr ord w00 w10 w01 w11 S
  refine le_of_eq ?_
  have hc0 : (cNorm : ℝ) ≠ 0 := cNorm_pos.ne'
  have hrhs_pull : (cNorm : ℝ) ^ 40 * ∑ r ∈ Finset.Icc 84931 87233, (1 / (cNorm : ℝ)) *
        ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (trialKernel012 s₁ r / (10000000000 : ℝ)) *
          (trialKernel012 s₂ r / (10000000000 : ℝ)) * S s₁ s₂ r =
      ∑ m ∈ Finset.range N_bins, (3 * (trialMesh : ℝ) / t m) *
        ∑ r ∈ Finset.Icc 84931 87233, (cNorm : ℝ) ^ 39 *
          ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
            (trialKernel012 s₁ r / (10000000000 : ℝ)) *
            (trialKernel012 s₂ r / (10000000000 : ℝ)) *
              inner2Kind1BinSeq (w00 m) (w10 m) (w01 m) (w11 m) s₁ s₂ r := by
    simp only [S, Finset.mul_sum]
    have h1 : ∀ r ∈ Finset.Icc 84931 87233,
        (cNorm : ℝ) ^ 40 * ((1 / (cNorm : ℝ)) *
          ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, ∑ m ∈ Finset.range N_bins,
            (trialKernel012 s₁ r / (10000000000 : ℝ)) *
            (trialKernel012 s₂ r / (10000000000 : ℝ)) *
              ((3 * (trialMesh : ℝ) / t m) *
                inner2Kind1BinSeq (w00 m) (w10 m) (w01 m) (w11 m) s₁ s₂ r)) =
        ∑ m ∈ Finset.range N_bins, (3 * (trialMesh : ℝ) / t m) * ((cNorm : ℝ) ^ 39 *
          ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
            (trialKernel012 s₁ r / (10000000000 : ℝ)) *
            (trialKernel012 s₂ r / (10000000000 : ℝ)) *
              inner2Kind1BinSeq (w00 m) (w10 m) (w01 m) (w11 m) s₁ s₂ r) := by
      intro r _
      have hswap1 : ∀ s₁ : Fin 11,
          (∑ s₂ : Fin 11, ∑ m ∈ Finset.range N_bins,
            (trialKernel012 s₁ r / (10000000000 : ℝ)) *
            (trialKernel012 s₂ r / (10000000000 : ℝ)) *
              ((3 * (trialMesh : ℝ) / t m) *
                inner2Kind1BinSeq (w00 m) (w10 m) (w01 m) (w11 m) s₁ s₂ r)) =
          ∑ m ∈ Finset.range N_bins, ∑ s₂ : Fin 11,
            (trialKernel012 s₁ r / (10000000000 : ℝ)) *
            (trialKernel012 s₂ r / (10000000000 : ℝ)) *
              ((3 * (trialMesh : ℝ) / t m) *
                inner2Kind1BinSeq (w00 m) (w10 m) (w01 m) (w11 m) s₁ s₂ r) :=
        fun _ => Finset.sum_comm
      simp_rw [hswap1]
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₂ _ => ?_))
      field_simp [hc0]
    rw [Finset.sum_congr rfl (fun r hr => by simpa [Finset.mul_sum] using h1 r hr)]
    rw [Finset.sum_comm]
  rw [hrhs_pull]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  refine congrArg ((3 * (trialMesh : ℝ) / t m) * ·) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have hr_lt : r < 87234 := by have := (Finset.mem_Icc.mp hr).2; omega
  rw [inner2Kind1BinSeq_quad_eq, Finset.mul_sum]
  set dqLo : ℕ := ⌊t m / (trialMesh : ℝ)⌋₊
  set dqHi : ℕ := ⌊t (m + 1) / (trialMesh : ℝ)⌋₊ + 1
  have hrhs_cell : ∀ idx : Fin 39 → Fin (r + 1),
      (cNorm : ℝ) ^ 39 *
        (if (∑ l : Fin 39, (idx l).val) = r then
          (∑ s : Fin 11, (trialKernel012 s r / (10000000000 : ℝ)) *
            trialAngularCell (trialAngularSignature s) (fun l => (idx l).val)) ^ 2 *
          (∑ k : Fin 39, ∑ i : Fin 39, ∏ l : Fin 39,
            if l = k then
              (if l = i then truncSeq 87234 (w11 m) (idx l).val else truncSeq 87234 (w01 m) (idx l).val)
            else (if l = i then truncSeq 87234 (w10 m) (idx l).val else truncSeq 87234 (w00 m) (idx l).val))
        else 0) =
      if (∑ l : Fin 39, (idx l).val) = r then
        ∑ k : Fin 39, ∑ dq ∈ Finset.Icc dqLo (min dqHi (idx k).val),
          outerShellPrefix 2 (fun l => (idx l).val) ^ 2 *
            ∑ i : Fin 39, ∏ l : Fin 39,
              if l = i then
                (trialCellWeight (t (m + 1)) (if l = k then (idx l).val - dq else (idx l).val) -
                  trialCellWeight ((thr - t (m + 1)) / ord) (if l = k then (idx l).val - dq else (idx l).val))
              else trialCellWeight (t (m + 1)) (if l = k then (idx l).val - dq else (idx l).val)
      else 0 := by
    intro idx
    split_ifs with hsum
    · have hprof : outerShellPrefix 2 (fun l => (idx l).val) ^ 2 =
          (∏ l : Fin 39, (trialProfileValue (idx l).val : ℝ) ^ 2) *
          (∑ s : Fin 11, (trialKernel012 s r / (10000000000 : ℝ)) *
            trialAngularCell (trialAngularSignature s) (fun l => (idx l).val)) ^ 2 := by
        rw [outerShellPrefix_two_eq_kernel', hsum, mul_pow, mul_pow, ← Finset.prod_pow]
        have hker : (1 / (10000000000 : ℝ)) ^ 2 *
            (∑ s : Fin 11, trialKernel012 s r *
              trialAngularCell (trialAngularSignature s) (fun l => (idx l).val)) ^ 2 =
            (∑ s : Fin 11, (trialKernel012 s r / (10000000000 : ℝ)) *
              trialAngularCell (trialAngularSignature s) (fun l => (idx l).val)) ^ 2 := by
          rw [← mul_pow, Finset.mul_sum]
          refine congrArg (· ^ 2) (Finset.sum_congr rfl (fun s _ => by ring))
        calc (∏ l : Fin 39, (trialProfileValue (idx l).val : ℝ) ^ 2) *
              (1 / (10000000000 : ℝ)) ^ 2 *
              (∑ s : Fin 11, trialKernel012 s r *
                trialAngularCell (trialAngularSignature s) (fun l => (idx l).val)) ^ 2
            = (∏ l : Fin 39, (trialProfileValue (idx l).val : ℝ) ^ 2) *
              ((1 / (10000000000 : ℝ)) ^ 2 *
                (∑ s : Fin 11, trialKernel012 s r *
                  trialAngularCell (trialAngularSignature s) (fun l => (idx l).val)) ^ 2) := by ring
          _ = _ := by rw [hker]
      have hfactor : ∀ k i : Fin 39,
          (cNorm : ℝ) ^ 39 * (∏ l : Fin 39,
            if l = k then
              (if l = i then truncSeq 87234 (w11 m) (idx l).val else truncSeq 87234 (w01 m) (idx l).val)
            else (if l = i then truncSeq 87234 (w10 m) (idx l).val else truncSeq 87234 (w00 m) (idx l).val)) =
          (∏ l : Fin 39, (trialProfileValue (idx l).val : ℝ) ^ 2) *
            ∑ dq ∈ Finset.Icc dqLo (min dqHi (idx k).val),
              ∏ l : Fin 39,
                if l = i then
                  (trialCellWeight (t (m + 1)) (if l = k then (idx l).val - dq else (idx l).val) -
                    trialCellWeight ((thr - t (m + 1)) / ord) (if l = k then (idx l).val - dq else (idx l).val))
                else trialCellWeight (t (m + 1)) (if l = k then (idx l).val - dq else (idx l).val) := by
        intro k i
        have hc39 : (cNorm : ℝ) ^ 39 = ∏ _l : Fin 39, (cNorm : ℝ) := by simp
        rw [hc39, ← Finset.prod_mul_distrib]
        have htr_eq : ∀ l : Fin 39,
            (cNorm : ℝ) *
              (if l = k then
                (if l = i then truncSeq 87234 (w11 m) (idx l).val else truncSeq 87234 (w01 m) (idx l).val)
              else (if l = i then truncSeq 87234 (w10 m) (idx l).val else truncSeq 87234 (w00 m) (idx l).val)) =
            (trialProfileValue (idx l).val : ℝ) ^ 2 *
              (if l = k then
                ∑ dq ∈ Finset.Icc dqLo (min dqHi (idx k).val),
                  (if l = i then
                    (trialCellWeight (t (m + 1)) ((idx l).val - dq) -
                      trialCellWeight ((thr - t (m + 1)) / ord) ((idx l).val - dq))
                  else trialCellWeight (t (m + 1)) ((idx l).val - dq))
              else
                (if l = i then
                  (trialCellWeight (t (m + 1)) (idx l).val -
                    trialCellWeight ((thr - t (m + 1)) / ord) (idx l).val)
                else trialCellWeight (t (m + 1)) (idx l).val)) := by
          intro l
          have hlt : (idx l).val < 87234 := Nat.lt_of_lt_of_le (idx l).isLt hr_lt
          split_ifs with hlk hli
          · subst hlk; simp only [truncSeq, hlt, ↓reduceIte, w11, dqLo, dqHi]; rw [← mul_div_assoc, mul_div_cancel_left₀ _ hc0, mul_comm]
          · subst hlk; simp only [truncSeq, hlt, ↓reduceIte, w01, dqLo, dqHi]; rw [← mul_div_assoc, mul_div_cancel_left₀ _ hc0, mul_comm]
          · simp only [truncSeq, hlt, ↓reduceIte, w10]; rw [← mul_div_assoc, mul_div_cancel_left₀ _ hc0, mul_comm]
          · simp only [truncSeq, hlt, ↓reduceIte, w00]; rw [← mul_div_assoc, mul_div_cancel_left₀ _ hc0, mul_comm]
        rw [Finset.prod_congr rfl (fun l _ => htr_eq l), Finset.prod_mul_distrib]
        refine congr_arg₂ (· * ·) rfl ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        simp only [↓reduceIte, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun dq _ => ?_)
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        simp only [↓reduceIte]
        refine congr_arg₂ (· * ·) rfl ?_
        refine Finset.prod_congr rfl (fun l hl => ?_)
        have hne : l ≠ k := (Finset.mem_erase.mp hl).1
        simp [hne]
      rw [← mul_assoc, mul_comm ((cNorm : ℝ) ^ 39), mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum]
      simp_rw [hfactor k]
      rw [Finset.mul_sum]
      have hcomm_i : ∀ i : Fin 39,
          (∑ s : Fin 11, (trialKernel012 s r / (10000000000 : ℝ)) *
            trialAngularCell (trialAngularSignature s) (fun l => (idx l).val)) ^ 2 *
          ((∏ l : Fin 39, (trialProfileValue (idx l).val : ℝ) ^ 2) *
            ∑ dq ∈ Finset.Icc dqLo (min dqHi (idx k).val),
              ∏ l : Fin 39,
                if l = i then
                  (trialCellWeight (t (m + 1)) (if l = k then (idx l).val - dq else (idx l).val) -
                    trialCellWeight ((thr - t (m + 1)) / ord) (if l = k then (idx l).val - dq else (idx l).val))
                else trialCellWeight (t (m + 1)) (if l = k then (idx l).val - dq else (idx l).val)) =
          ∑ dq ∈ Finset.Icc dqLo (min dqHi (idx k).val),
            outerShellPrefix 2 (fun l => (idx l).val) ^ 2 *
              ∏ l : Fin 39,
                if l = i then
                  (trialCellWeight (t (m + 1)) (if l = k then (idx l).val - dq else (idx l).val) -
                    trialCellWeight ((thr - t (m + 1)) / ord) (if l = k then (idx l).val - dq else (idx l).val))
                else trialCellWeight (t (m + 1)) (if l = k then (idx l).val - dq else (idx l).val) := by
        intro i
        rw [hprof, ← mul_assoc, mul_comm ((∑ s : Fin 11, (trialKernel012 s r / (10000000000 : ℝ)) *
            trialAngularCell (trialAngularSignature s) (fun l => (idx l).val)) ^ 2), Finset.mul_sum]
      simp_rw [hcomm_i]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun dq _ => by rw [← Finset.mul_sum])
    · simp
  simp_rw [hrhs_cell]
  -- Swap sums on RHS to `∑ dq ∈ Icc dqLo dqHi, if dq ≤ r then ∑ idx', ... else 0`
  have hpush_dq : (∑ idx : Fin 39 → Fin (r + 1),
      if (∑ l : Fin 39, (idx l).val) = r then
        ∑ k : Fin 39, ∑ dq ∈ Finset.Icc dqLo (min dqHi (idx k).val),
          outerShellPrefix 2 (fun l => (idx l).val) ^ 2 *
            ∑ i : Fin 39, ∏ l : Fin 39,
              if l = i then
                (trialCellWeight (t (m + 1)) (if l = k then (idx l).val - dq else (idx l).val) -
                  trialCellWeight ((thr - t (m + 1)) / ord) (if l = k then (idx l).val - dq else (idx l).val))
              else trialCellWeight (t (m + 1)) (if l = k then (idx l).val - dq else (idx l).val)
      else 0) =
      ∑ dq ∈ Finset.Icc dqLo dqHi,
        if dq ≤ r then
          ∑ k : Fin 39, ∑ idx : Fin 39 → Fin (r + 1),
            if (∑ l : Fin 39, (idx l).val) = r ∧ dq ≤ (idx k).val then
              outerShellPrefix 2 (fun l => (idx l).val) ^ 2 *
                ∑ i : Fin 39, ∏ l : Fin 39,
                  if l = i then
                    (trialCellWeight (t (m + 1)) (if l = k then (idx l).val - dq else (idx l).val) -
                      trialCellWeight ((thr - t (m + 1)) / ord) (if l = k then (idx l).val - dq else (idx l).val))
                  else trialCellWeight (t (m + 1)) (if l = k then (idx l).val - dq else (idx l).val)
            else 0
        else 0 := by
    have hstep1 : ∀ idx : Fin 39 → Fin (r + 1),
        (if (∑ l : Fin 39, (idx l).val) = r then
          ∑ k : Fin 39, ∑ dq ∈ Finset.Icc dqLo (min dqHi (idx k).val),
            outerShellPrefix 2 (fun l => (idx l).val) ^ 2 *
              ∑ i : Fin 39, ∏ l : Fin 39,
                if l = i then
                  (trialCellWeight (t (m + 1)) (if l = k then (idx l).val - dq else (idx l).val) -
                    trialCellWeight ((thr - t (m + 1)) / ord) (if l = k then (idx l).val - dq else (idx l).val))
                else trialCellWeight (t (m + 1)) (if l = k then (idx l).val - dq else (idx l).val)
        else 0) =
        ∑ k : Fin 39, ∑ dq ∈ Finset.Icc dqLo dqHi,
          if dq ≤ r then
            if (∑ l : Fin 39, (idx l).val) = r ∧ dq ≤ (idx k).val then
              outerShellPrefix 2 (fun l => (idx l).val) ^ 2 *
                ∑ i : Fin 39, ∏ l : Fin 39,
                  if l = i then
                    (trialCellWeight (t (m + 1)) (if l = k then (idx l).val - dq else (idx l).val) -
                      trialCellWeight ((thr - t (m + 1)) / ord) (if l = k then (idx l).val - dq else (idx l).val))
                  else trialCellWeight (t (m + 1)) (if l = k then (idx l).val - dq else (idx l).val)
            else 0
          else 0 := by
      intro idx
      split_ifs with hsum
      · refine Finset.sum_congr rfl (fun k _ => ?_)
        simp_rw [hsum, true_and]
        rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext dq; simp only [Finset.mem_Icc, Finset.mem_filter]
        have hidx_le : (idx k).val ≤ r := Nat.lt_succ_iff.mp (idx k).isLt
        omega
      · simp [hsum]
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    have hswap2 : ∀ k : Fin 39,
        (∑ idx : Fin 39 → Fin (r + 1), ∑ dq ∈ Finset.Icc dqLo dqHi,
          if dq ≤ r then
            if (∑ l : Fin 39, (idx l).val) = r ∧ dq ≤ (idx k).val then
              outerShellPrefix 2 (fun l => (idx l).val) ^ 2 *
                ∑ i : Fin 39, ∏ l : Fin 39,
                  if l = i then
                    (trialCellWeight (t (m + 1)) (if l = k then (idx l).val - dq else (idx l).val) -
                      trialCellWeight ((thr - t (m + 1)) / ord) (if l = k then (idx l).val - dq else (idx l).val))
                  else trialCellWeight (t (m + 1)) (if l = k then (idx l).val - dq else (idx l).val)
            else 0
          else 0) =
        ∑ dq ∈ Finset.Icc dqLo dqHi, ∑ idx : Fin 39 → Fin (r + 1),
          if dq ≤ r then
            if (∑ l : Fin 39, (idx l).val) = r ∧ dq ≤ (idx k).val then
              outerShellPrefix 2 (fun l => (idx l).val) ^ 2 *
                ∑ i : Fin 39, ∏ l : Fin 39,
                  if l = i then
                    (trialCellWeight (t (m + 1)) (if l = k then (idx l).val - dq else (idx l).val) -
                      trialCellWeight ((thr - t (m + 1)) / ord) (if l = k then (idx l).val - dq else (idx l).val))
                  else trialCellWeight (t (m + 1)) (if l = k then (idx l).val - dq else (idx l).val)
            else 0
          else 0 := fun _ => Finset.sum_comm
    simp_rw [hswap2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun dq _ => ?_)
    split_ifs <;> simp
  rw [hpush_dq]
  refine Finset.sum_congr rfl (fun dq _ => ?_)
  split_ifs with hdq_r
  · have hswap_k : (∑ idx : Fin 39 → Fin (r - dq + 1),
        if (∑ l : Fin 39, (idx l).val) = r - dq then
          ∑ k : Fin 39,
            outerShellPrefix 2 (fun l => if l = k then (idx l).val + dq else (idx l).val) ^ 2 *
            ∑ i : Fin 39, ∏ l : Fin 39,
              if l = i then
                (trialCellWeight (t (m + 1)) (idx l).val -
                  trialCellWeight ((thr - t (m + 1)) / ord) (idx l).val)
              else trialCellWeight (t (m + 1)) (idx l).val
        else 0) =
        ∑ k : Fin 39, ∑ idx : Fin 39 → Fin (r - dq + 1),
          if (∑ l : Fin 39, (idx l).val) = r - dq then
            outerShellPrefix 2 (fun l => if l = k then (idx l).val + dq else (idx l).val) ^ 2 *
            ∑ i : Fin 39, ∏ l : Fin 39,
              if l = i then
                (trialCellWeight (t (m + 1)) (idx l).val -
                  trialCellWeight ((thr - t (m + 1)) / ord) (idx l).val)
              else trialCellWeight (t (m + 1)) (idx l).val
          else 0 := by
      have h1 : ∀ idx : Fin 39 → Fin (r - dq + 1),
          (if (∑ l : Fin 39, (idx l).val) = r - dq then
            ∑ k : Fin 39,
              outerShellPrefix 2 (fun l => if l = k then (idx l).val + dq else (idx l).val) ^ 2 *
              ∑ i : Fin 39, ∏ l : Fin 39,
                if l = i then
                  (trialCellWeight (t (m + 1)) (idx l).val -
                    trialCellWeight ((thr - t (m + 1)) / ord) (idx l).val)
                else trialCellWeight (t (m + 1)) (idx l).val
          else 0) =
          ∑ k : Fin 39, if (∑ l : Fin 39, (idx l).val) = r - dq then
            outerShellPrefix 2 (fun l => if l = k then (idx l).val + dq else (idx l).val) ^ 2 *
            ∑ i : Fin 39, ∏ l : Fin 39,
              if l = i then
                (trialCellWeight (t (m + 1)) (idx l).val -
                  trialCellWeight ((thr - t (m + 1)) / ord) (idx l).val)
              else trialCellWeight (t (m + 1)) (idx l).val
          else 0 := fun _ => by split_ifs <;> simp
      simp_rw [h1]; exact Finset.sum_comm
    rw [hswap_k]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij
      (fun idx l => if l = k then ⟨(idx l).val + dq, by have := (idx l).isLt; omega⟩
        else ⟨(idx l).val, by have := (idx l).isLt; omega⟩) ?_ ?_ ?_ ?_
    · intro idx hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
      refine ⟨?_, by simp⟩
      have hsum_add : (∑ l : Fin 39, (if l = k then (⟨(idx l).val + dq, by have := (idx l).isLt; omega⟩ : Fin (r + 1))
          else ⟨(idx l).val, by have := (idx l).isLt; omega⟩).val) =
          (∑ l : Fin 39, (idx l).val) + dq := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase Finset.univ (fun l => (idx l).val) (Finset.mem_univ k)]
        have herase : (∑ l ∈ Finset.univ.erase k,
            (if l = k then (⟨(idx l).val + dq, by have := (idx l).isLt; omega⟩ : Fin (r + 1))
              else ⟨(idx l).val, by have := (idx l).isLt; omega⟩).val) =
            ∑ l ∈ Finset.univ.erase k, (idx l).val := by
          refine Finset.sum_congr rfl (fun l hl => ?_)
          have hne : l ≠ k := (Finset.mem_erase.mp hl).1
          simp [hne]
        rw [herase]; simp; omega
      rw [hsum_add, hidx]; omega
    · intro idx1 _ idx2 _ heq
      funext l
      have hl := congrArg (fun f => (f l).val) heq
      by_cases hlk : l = k
      · subst hlk; simp at hl; exact Fin.ext hl
      · simp [hlk] at hl; exact Fin.ext hl
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hle_y : ∀ l : Fin 39, (if l = k then (y l).val - dq else (y l).val) < r - dq + 1 := by
        intro l
        have hle_sum : (y l).val ≤ ∑ j : Fin 39, (y j).val :=
          Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ l)
        by_cases hlk : l = k
        · subst hlk; simp; omega
        · have hpair : (y l).val + (y k).val ≤ ∑ j : Fin 39, (y j).val := by
            have := Finset.add_sum_erase Finset.univ (fun j => (y j).val) (Finset.mem_univ k)
            have hle' : (y l).val ≤ ∑ j ∈ Finset.univ.erase k, (y j).val :=
              Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hlk, Finset.mem_univ l⟩)
            omega
          simp [hlk]; omega
      refine ⟨fun l => ⟨if l = k then (y l).val - dq else (y l).val, hle_y l⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        have hy_sum := Finset.add_sum_erase Finset.univ (fun j => (y j).val) (Finset.mem_univ k)
        have herase : (∑ l ∈ Finset.univ.erase k, (if l = k then (y l).val - dq else (y l).val)) =
            ∑ l ∈ Finset.univ.erase k, (y l).val := by
          refine Finset.sum_congr rfl (fun l hl => ?_)
          simp [(Finset.mem_erase.mp hl).1]
        simp only [↓reduceIte]
        rw [herase]; omega
      · funext l
        by_cases hlk : l = k
        · subst hlk; apply Fin.ext; simp; omega
        · apply Fin.ext; simp [hlk]
    · intro idx _
      refine congr_arg₂ (· * ·) ?_ ?_
      · refine congrArg (fun f => outerShellPrefix 2 f ^ 2) ?_
        funext l; by_cases hlk : l = k <;> simp [hlk]
      · refine Finset.sum_congr rfl (fun i _ => Finset.prod_congr rfl (fun l _ => ?_))
        by_cases hlk : l = k <;> simp [hlk]
  · rfl

/-- Exact identity discharging `hS_bound` in `certify_inner2_kind2_row_scaled` (`j = 6`). -/
theorem inner2_kind2_hS_bound :
    let a : ℝ := (physicalSourceGroup 2).split
    let c : ℝ := (44781 : ℝ) * (trialMesh : ℝ)
    let w : ℕ → ℕ → ℝ := fun m j =>
      kind2Weight m a c j * (trialProfileValue j : ℝ) ^ 2 / (cNorm : ℝ)
    let S : Fin 11 → Fin 11 → ℕ → ℝ := inner2Kind2Seq (w 0) (w 1) (w 2) (w 3)
    (∑ r ∈ Finset.Icc 84931 87233,
      ∑ idx : Fin 39 → Fin (r + 1),
        if (∑ l : Fin 39, (idx l).val) = r then
          outerShellPrefix 2 (fun l => (idx l).val) ^ 2 *
            ∑ v ∈ (Finset.univ : Finset (Fin 39 → Fin 4)).filter (fun v => ∑ l : Fin 39, (v l).val = 3),
              ∏ l : Fin 39, kind2Weight (v l).val a c (idx l).val
        else 0) ≤
      (cNorm : ℝ) ^ 40 * ∑ r ∈ Finset.Icc 84931 87233, (1 / (cNorm : ℝ)) *
        ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (trialKernel012 s₁ r / (10000000000 : ℝ)) *
          (trialKernel012 s₂ r / (10000000000 : ℝ)) * S s₁ s₂ r := by
  intro a c w S
  refine le_of_eq ?_
  have hc0 : (cNorm : ℝ) ≠ 0 := cNorm_pos.ne'
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have hr_lt : r < 87234 := by have := (Finset.mem_Icc.mp hr).2; omega
  have hc39 : (cNorm : ℝ) ^ 40 * ((1 / (cNorm : ℝ)) *
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (trialKernel012 s₁ r / (10000000000 : ℝ)) *
        (trialKernel012 s₂ r / (10000000000 : ℝ)) * S s₁ s₂ r) =
      (cNorm : ℝ) ^ 39 *
        ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (trialKernel012 s₁ r / (10000000000 : ℝ)) *
          (trialKernel012 s₂ r / (10000000000 : ℝ)) * S s₁ s₂ r := by
    field_simp [hc0]
  rw [hc39, inner2Kind2Seq_quad_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun idx _ => ?_)
  split_ifs with hsum
  · have hprof : outerShellPrefix 2 (fun l => (idx l).val) ^ 2 =
        (∏ l : Fin 39, (trialProfileValue (idx l).val : ℝ) ^ 2) *
        (∑ s : Fin 11, (trialKernel012 s r / (10000000000 : ℝ)) *
          trialAngularCell (trialAngularSignature s) (fun l => (idx l).val)) ^ 2 := by
      rw [outerShellPrefix_two_eq_kernel', hsum, mul_pow, mul_pow, ← Finset.prod_pow]
      have hker : (1 / (10000000000 : ℝ)) ^ 2 *
          (∑ s : Fin 11, trialKernel012 s r *
            trialAngularCell (trialAngularSignature s) (fun l => (idx l).val)) ^ 2 =
          (∑ s : Fin 11, (trialKernel012 s r / (10000000000 : ℝ)) *
            trialAngularCell (trialAngularSignature s) (fun l => (idx l).val)) ^ 2 := by
        rw [← mul_pow, Finset.mul_sum]
        refine congrArg (· ^ 2) (Finset.sum_congr rfl (fun s _ => by ring))
      calc (∏ l : Fin 39, (trialProfileValue (idx l).val : ℝ) ^ 2) *
            (1 / (10000000000 : ℝ)) ^ 2 *
            (∑ s : Fin 11, trialKernel012 s r *
              trialAngularCell (trialAngularSignature s) (fun l => (idx l).val)) ^ 2
          = (∏ l : Fin 39, (trialProfileValue (idx l).val : ℝ) ^ 2) *
            ((1 / (10000000000 : ℝ)) ^ 2 *
              (∑ s : Fin 11, trialKernel012 s r *
                trialAngularCell (trialAngularSignature s) (fun l => (idx l).val)) ^ 2) := by ring
        _ = _ := by rw [hker]
    rw [hprof, mul_comm (∏ l : Fin 39, (trialProfileValue (idx l).val : ℝ) ^ 2), mul_assoc,
      ← mul_assoc ((cNorm : ℝ) ^ 39), mul_comm ((cNorm : ℝ) ^ 39), mul_assoc]
    refine congr_arg₂ (· * ·) rfl ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have hc39' : (cNorm : ℝ) ^ 39 = ∏ _l : Fin 39, (cNorm : ℝ) := by simp
    rw [hc39', ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun l _ => ?_)
    have hlt : (idx l).val < 87234 := Nat.lt_of_lt_of_le (idx l).isLt hr_lt
    have hvlt : (v l).val < 4 := (v l).isLt
    match hv : (v l).val with
    | 0 => simp only [truncSeq, hlt, ↓reduceIte, w]; rw [← mul_div_assoc, mul_div_cancel_left₀ _ hc0, mul_comm]
    | 1 => simp only [truncSeq, hlt, ↓reduceIte, w]; rw [← mul_div_assoc, mul_div_cancel_left₀ _ hc0, mul_comm]
    | 2 => simp only [truncSeq, hlt, ↓reduceIte, w]; rw [← mul_div_assoc, mul_div_cancel_left₀ _ hc0, mul_comm]
    | 3 => simp only [truncSeq, hlt, ↓reduceIte, w]; rw [← mul_div_assoc, mul_div_cancel_left₀ _ hc0, mul_comm]
    | n + 4 => omega
  · simp

end Kind12HSBoundsAndCombine

section IBox2ElemTaylorAndFTC

/-- Range-reduced `IBox2` enclosure of `Real.log (p / q)` for any positive integers `p, q > 0`,
reducing `p / q` into `[1, 2]` via powers of `2` and adding `k * IBox2.logRat2 2 1`. -/
def logRat2AnyAux : ℕ → ℤ → ℤ → ℤ → IBox2
  | 0, p, q, k =>
      let b := IBox2.logRat2 p q
      if k = 0 then b else b.add ((IBox2.ofInt k).mulFast (IBox2.logRat2 2 1))
  | fuel + 1, p, q, k =>
      if p > 2 * q then logRat2AnyAux fuel p (2 * q) (k + 1)
      else if p < q then logRat2AnyAux fuel (2 * p) q (k - 1)
      else
        let b := IBox2.logRat2 p q
        if k = 0 then b else b.add ((IBox2.ofInt k).mulFast (IBox2.logRat2 2 1))

def IBox2.logRat2Any (p q : ℤ) : IBox2 :=
  logRat2AnyAux 64 p q 0

private lemma logRat2AnyAux_sound : ∀ (fuel : ℕ) (p q k : ℤ),
    0 < p → 0 < q → p ≤ (2 : ℤ) ^ (fuel + 1) * q → q ≤ (2 : ℤ) ^ fuel * p →
    (logRat2AnyAux fuel p q k).mem (Real.log ((p : ℝ) / (q : ℝ)) + (k : ℝ) * Real.log 2)
  | 0, p, q, k, hp, hq, hhi, hlo => by
      simp only [pow_zero, one_mul] at hhi hlo
      have hhi' : p ≤ 2 * q := by simpa using hhi
      unfold logRat2AnyAux
      have hb : (IBox2.logRat2 p q).mem (Real.log ((p : ℝ) / (q : ℝ))) :=
        IBox2.mem_logRat2 hq hlo hhi'
      by_cases hk : k = 0
      · subst hk; simp only [↓reduceIte, Int.cast_zero, zero_mul, add_zero]; exact hb
      · simp only [hk, ↓reduceIte]
        have h2 : (IBox2.logRat2 2 1).mem (Real.log 2) := by
          simpa using IBox2.mem_logRat2 (p := 2) (q := 1) (by omega) (by omega) (by omega)
        exact IBox2.mem_add hb (IBox2.mem_mulFast (IBox2.mem_ofInt k) h2)
  | fuel + 1, p, q, k, hp, hq, hhi, hlo => by
      unfold logRat2AnyAux
      by_cases h1 : p > 2 * q
      · simp only [h1, ↓reduceIte]
        have hhi' : p ≤ (2 : ℤ) ^ (fuel + 1) * (2 * q) := by
          have hpow : (2 : ℤ) ^ (fuel + 1) * (2 * q) = (2 : ℤ) ^ (fuel + 1 + 1) * q := by ring
          linarith
        have hlo' : 2 * q ≤ (2 : ℤ) ^ fuel * p := by
          have h2p : (1 : ℤ) ≤ (2 : ℤ) ^ fuel := one_le_pow₀ (by omega)
          nlinarith
        have hih := logRat2AnyAux_sound fuel p (2 * q) (k + 1) hp (by omega) hhi' hlo'
        have heq : Real.log ((p : ℝ) / ((2 * q : ℤ) : ℝ)) + ((k + 1 : ℤ) : ℝ) * Real.log 2 =
            Real.log ((p : ℝ) / (q : ℝ)) + (k : ℝ) * Real.log 2 := by
          have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
          have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
          have hdiv : (p : ℝ) / ((2 * q : ℤ) : ℝ) = ((p : ℝ) / (q : ℝ)) / 2 := by push_cast; ring
          rw [hdiv, Real.log_div (div_pos hpR hqR).ne' (by norm_num : (2 : ℝ) ≠ 0)]
          push_cast; ring
        rwa [heq] at hih
      · by_cases h2 : p < q
        · simp only [h1, h2, ↓reduceIte]
          have hhi' : 2 * p ≤ (2 : ℤ) ^ (fuel + 1) * q := by
            have h2p : (2 : ℤ) ≤ (2 : ℤ) ^ (fuel + 1) := by
              calc (2 : ℤ) = (2 : ℤ) ^ 1 := by norm_num
                _ ≤ (2 : ℤ) ^ (fuel + 1) := pow_le_pow_right₀ (by omega) (by omega)
            nlinarith
          have hlo' : q ≤ (2 : ℤ) ^ fuel * (2 * p) := by
            have hpow : (2 : ℤ) ^ fuel * (2 * p) = (2 : ℤ) ^ (fuel + 1) * p := by ring
            linarith
          have hih := logRat2AnyAux_sound fuel (2 * p) q (k - 1) (by omega) hq hhi' hlo'
          have heq : Real.log (((2 * p : ℤ) : ℝ) / (q : ℝ)) + ((k - 1 : ℤ) : ℝ) * Real.log 2 =
              Real.log ((p : ℝ) / (q : ℝ)) + (k : ℝ) * Real.log 2 := by
            have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
            have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
            have hmul : ((2 * p : ℤ) : ℝ) / (q : ℝ) = 2 * ((p : ℝ) / (q : ℝ)) := by push_cast; ring
            rw [hmul, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (div_pos hpR hqR).ne']
            push_cast; ring
          rwa [heq] at hih
        · simp only [h1, h2, ↓reduceIte]
          have h1' : p ≤ 2 * q := by omega
          have h2' : q ≤ p := by omega
          have hb : (IBox2.logRat2 p q).mem (Real.log ((p : ℝ) / (q : ℝ))) :=
            IBox2.mem_logRat2 hq h2' h1'
          by_cases hk : k = 0
          · subst hk; simp only [↓reduceIte, Int.cast_zero, zero_mul, add_zero]; exact hb
          · simp only [hk, ↓reduceIte]
            have h2l : (IBox2.logRat2 2 1).mem (Real.log 2) := by
              simpa using IBox2.mem_logRat2 (p := 2) (q := 1) (by omega) (by omega) (by omega)
            exact IBox2.mem_add hb (IBox2.mem_mulFast (IBox2.mem_ofInt k) h2l)

theorem IBox2.mem_logRat2Any {p q : ℤ} (hp : 0 < p) (hq : 0 < q)
    (hhi : p ≤ (2 : ℤ) ^ 65 * q) (hlo : q ≤ (2 : ℤ) ^ 64 * p) :
    (IBox2.logRat2Any p q).mem (Real.log ((p : ℝ) / (q : ℝ))) := by
  unfold IBox2.logRat2Any
  simpa using logRat2AnyAux_sound 64 p q 0 hp hq hhi hlo

/-- Computable `IBox2` antiderivative `∫_{-1}^u evalPoly cs t dt` (0 at `u = -1`). -/
def polyIntegTail2 : ℕ → List IBox2 → List IBox2
  | _, [] => []
  | k, c :: cs => (c.mulFast (IBox2.ofRat 1 (k : ℤ))) :: polyIntegTail2 (k + 1) cs

def polyIntegFromNegOne2_dc (cs : List IBox2) : List IBox2 :=
  let tail := polyIntegTail2 1 cs
  let valNeg1 := evalPoly2 (IBox2.ofInt 0 :: tail) (IBox2.ofInt (-1))
  valNeg1.neg :: tail

noncomputable def polyIntegTailR : ℕ → List ℝ → List ℝ
  | _, [] => []
  | k, c :: cs => (c / (k : ℝ)) :: polyIntegTailR (k + 1) cs

noncomputable def polyIntegFromNegOneR (cs : List ℝ) : List ℝ :=
  let tail := polyIntegTailR 1 cs
  (-evalPoly (0 :: tail) (-1)) :: tail

lemma polyDerivAux_polyIntegTailR : ∀ (k : ℕ) (cs : List ℝ), 0 < k →
    polyDerivAux k (polyIntegTailR k cs) = cs
  | _, [], _ => rfl
  | k, c :: cs, hk => by
      simp only [polyIntegTailR, polyDerivAux]
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      rw [mul_div_cancel₀ c hk0, polyDerivAux_polyIntegTailR (k + 1) cs (by omega)]

lemma polyDeriv_polyIntegFromNegOneR (cs : List ℝ) :
    polyDeriv (polyIntegFromNegOneR cs) = cs := by
  unfold polyIntegFromNegOneR polyDeriv
  exact polyDerivAux_polyIntegTailR 1 cs (by omega)

lemma evalPoly_polyIntegFromNegOneR_neg_one (cs : List ℝ) :
    evalPoly (polyIntegFromNegOneR cs) (-1) = 0 := by
  unfold polyIntegFromNegOneR
  simp only [evalPoly]
  ring

lemma mem_polyIntegTail2 : ∀ (k : ℕ), 0 < k → ∀ {csB : List IBox2} {cs : List ℝ},
    PolyMem2 csB cs → PolyMem2 (polyIntegTail2 k csB) (polyIntegTailR k cs)
  | _, _, [], [], _ => trivial
  | _, _, [], _ :: _, h => False.elim h
  | _, _, _ :: _, [], h => False.elim h
  | k, hk, _ :: _, _ :: _, ⟨h1, h2⟩ => by
      have hkZ : (0 : ℤ) < (k : ℤ) := by omega
      have hinv : (IBox2.ofRat 1 (k : ℤ)).mem (1 / (k : ℝ)) := by
        simpa using IBox2.mem_ofRat 1 hkZ
      have hm := IBox2.mem_mulFast h1 hinv
      rw [mul_one_div] at hm
      exact ⟨hm, mem_polyIntegTail2 (k + 1) (by omega) h2⟩

lemma mem_polyIntegFromNegOne2_dc_dc {csB : List IBox2} {cs : List ℝ} (h : PolyMem2 csB cs) :
    PolyMem2 (polyIntegFromNegOne2_dc csB) (polyIntegFromNegOneR cs) := by
  unfold polyIntegFromNegOne2_dc polyIntegFromNegOneR
  have htail := mem_polyIntegTail2 1 (by omega) h
  have h0 : PolyMem2 (IBox2.ofInt 0 :: polyIntegTail2 1 csB) (0 :: polyIntegTailR 1 cs) :=
    ⟨by simpa using IBox2.mem_ofInt 0, htail⟩
  have hev := evalPoly_mem_evalPoly2 h0 (by simpa using IBox2.mem_ofInt (-1))
  exact ⟨IBox2.mem_neg hev, htail⟩

/-- Exact affine composition `P(c0 + c1 * u)` as an `IBox2` polynomial via Horner's rule. -/
def polyComposeAffine2 (cs : List IBox2) (c0 c1 : IBox2) : List IBox2 :=
  cs.reverse.foldl (fun acc c =>
    match acc with
    | [] => [c]
    | _ => polyAdd2 (polyMul2 acc [c0, c1]) [c]) []

/-- `IBox2` geometric-series Taylor polynomial for `1 / (xm + hw * u)` on `u ∈ [-1, 1]`. -/
def invLinearPoly2Aux (invXm negR : IBox2) : ℕ → IBox2 → List IBox2
  | 0, p => [invXm.mulFast p]
  | n + 1, p => invXm.mulFast p :: invLinearPoly2Aux invXm negR n (p.mulFast negR)

def invLinearPoly2 (xmNum xmDen hwNum hwDen : ℤ) (D : ℕ) : List IBox2 × IBox2 :=
  let invXm := IBox2.ofRat xmDen xmNum
  let negR := IBox2.ofRat (-(hwNum * xmDen)) (hwDen * xmNum)
  let rAbs := IBox2.ofRat (|hwNum| * xmDen) (hwDen * xmNum)
  let cs := invLinearPoly2Aux invXm negR D (IBox2.ofInt 1)
  let oneSubR := (IBox2.ofInt 1).sub rAbs
  let rem := (invXm.mulFast (rAbs.pow (D + 1))).mulFast (IBox2.ofRat iScale2 oneSubR.lo)
  (cs, rem)

/-- `IBox2` Mercator Taylor polynomial for `log(c0 + hw * u)` on `u ∈ [-1, 1]`. -/
def logLinearPoly2Aux (rBox : IBox2) : ℕ → ℕ → IBox2 → List IBox2
  | 0, _, _ => []
  | rem + 1, k, p =>
      let sgn : ℤ := if k % 2 = 1 then 1 else -1
      (p.mulFast (IBox2.ofRat sgn (k : ℤ))) :: logLinearPoly2Aux rBox rem (k + 1) (p.mulFast rBox)

def logLinearPoly2 (c0Num c0Den hwNum hwDen : ℤ) (D : ℕ) : List IBox2 × IBox2 :=
  let rBox := IBox2.ofRat (hwNum * c0Den) (hwDen * c0Num)
  let rAbs := IBox2.ofRat (|hwNum| * c0Den) (hwDen * c0Num)
  let cs := IBox2.logRat2Any c0Num c0Den :: logLinearPoly2Aux rBox D 1 rBox
  let oneSubR := (IBox2.ofInt 1).sub rAbs
  let rem := ((rAbs.pow (D + 1)).mulFast (IBox2.ofRat 1 ((D + 1 : ℕ) : ℤ))).mulFast
    (IBox2.ofRat iScale2 oneSubR.lo)
  (cs, rem)

/-- `IBox2` Taylor polynomial for `exp(c0 + hw * u)` on `u ∈ [-1, 1]`. -/
def expLinearPoly2Aux (hwBox : IBox2) : ℕ → ℕ → IBox2 → List IBox2
  | 0, _, term => [term]
  | n + 1, k, term =>
      term :: expLinearPoly2Aux hwBox n (k + 1)
        ((term.mulFast hwBox).mulFast (IBox2.ofRat 1 ((k + 1 : ℕ) : ℤ)))

def expLinearPoly2 (c0Num c0Den hwNum hwDen : ℤ) (D : ℕ) : List IBox2 × IBox2 :=
  let ec0 := IBox2.expSplit2 c0Num c0Den
  let hwBox := IBox2.ofRat hwNum hwDen
  let cs := expLinearPoly2Aux hwBox D 0 ec0
  let absHw := IBox2.ofRat |hwNum| hwDen
  let eHi := IBox2.expSplit2 (c0Num * hwDen + |hwNum| * c0Den) (c0Den * hwDen)
  let rem := (eHi.mulFast (absHw.pow (D + 1))).mulFast
    (IBox2.ofRat 1 ((Nat.factorial (D + 1) : ℕ) : ℤ))
  (cs, rem)

/-- Exact real Taylor series for `1 / (xm + hw * u)` up to degree `D`. -/
noncomputable def invLinearPolyR (xm hw : ℝ) (D : ℕ) : List ℝ :=
  (List.range (D + 1)).map (fun k => (1 / xm) * (-(hw / xm)) ^ k)

/-- Exact real Taylor series for `log (c0 + hw * u)` up to degree `D`. -/
noncomputable def logLinearPolyR (c0 hw : ℝ) (D : ℕ) : List ℝ :=
  Real.log c0 :: (List.range D).map (fun i =>
    let k : ℕ := i + 1
    ((if k % 2 = 1 then (1 : ℝ) else -1) / (k : ℝ)) * (hw / c0) ^ k)

/-- Exact real Taylor series for `exp (c0 + hw * u)` up to degree `D`. -/
noncomputable def expLinearPolyR (c0 hw : ℝ) (D : ℕ) : List ℝ :=
  (List.range (D + 1)).map (fun k => Real.exp c0 * (hw ^ k / (Nat.factorial k : ℝ)))

private lemma evalPoly_map_range (n : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    evalPoly ((List.range n).map f) x = ∑ k ∈ Finset.range n, f k * x ^ k := by
  rw [evalPoly_eq_sum]
  have h1 : (∑ i : Fin ((List.range n).map f).length, ((List.range n).map f)[i.val] * x ^ i.val) =
      ∑ i : Fin ((List.range n).map f).length, f i.val * x ^ i.val := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [List.getElem_map, List.getElem_range]
  rw [h1, Fin.sum_univ_eq_sum_range (fun k => f k * x ^ k), List.length_map, List.length_range]

lemma invLinearPolyR_error {xm hw u : ℝ} (hxm : 0 < xm) (hr : |hw| < xm) (hu : |u| ≤ 1) (D : ℕ) :
    |1 / (xm + hw * u) - evalPoly (invLinearPolyR xm hw D) u| ≤
      (1 / xm) * (|hw| / xm) ^ (D + 1) / (1 - |hw| / xm) := by
  set r : ℝ := -(hw / xm) * u
  have hr_abs : |r| ≤ |hw| / xm := by
    simp only [r, abs_mul, abs_neg, abs_div, abs_of_pos hxm]
    exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hxm.le) hu
  have hr_lt1 : |r| < 1 := hr_abs.trans_lt ((div_lt_one hxm).mpr hr)
  have h1r_pos : 0 < 1 - r := by linarith [(abs_lt.mp hr_lt1).2]
  have hsum : evalPoly (invLinearPolyR xm hw D) u =
      (1 / xm) * ∑ k ∈ Finset.range (D + 1), r ^ k := by
    unfold invLinearPolyR
    rw [evalPoly_map_range, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [r, mul_pow]; ring
  have hgeom := geom_sum_mul r (D + 1)
  have hden : xm + hw * u = xm * (1 - r) := by
    have hxm0 : xm ≠ 0 := hxm.ne'
    simp only [r]; field_simp [hxm0]; ring
  have hdiff : 1 / (xm + hw * u) - evalPoly (invLinearPolyR xm hw D) u =
      (1 / xm) * (r ^ (D + 1) / (1 - r)) := by
    rw [hsum, hden]
    have hxm0 : xm ≠ 0 := hxm.ne'
    have h1r0 : 1 - r ≠ 0 := h1r_pos.ne'
    have hgs : (∑ k ∈ Finset.range (D + 1), r ^ k) * (1 - r) = 1 - r ^ (D + 1) := by linarith
    field_simp [hxm0, h1r0]
    linarith
  rw [hdiff, abs_mul, abs_div, abs_div, abs_one, abs_of_pos hxm, abs_pow, abs_of_pos h1r_pos]
  have hden_le : 1 - |hw| / xm ≤ 1 - r := by linarith [(abs_le.mp hr_abs).2]
  have hden_pos : 0 < 1 - |hw| / xm := sub_pos.mpr ((div_lt_one hxm).mpr hr)
  calc 1 / xm * (|r| ^ (D + 1) / (1 - r))
      ≤ 1 / xm * ((|hw| / xm) ^ (D + 1) / (1 - |hw| / xm)) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_pos one_pos hxm).le
        exact div_le_div₀ (pow_nonneg (div_nonneg (abs_nonneg _) hxm.le) _)
          (pow_le_pow_left₀ (abs_nonneg _) hr_abs _) hden_pos hden_le
    _ = (1 / xm) * (|hw| / xm) ^ (D + 1) / (1 - |hw| / xm) := by ring

lemma logLinearPolyR_error {c0 hw u : ℝ} (hc0 : 0 < c0) (hr : |hw| < c0) (hu : |u| ≤ 1) (D : ℕ) :
    |Real.log (c0 + hw * u) - evalPoly (logLinearPolyR c0 hw D) u| ≤
      (|hw| / c0) ^ (D + 1) / (((D + 1 : ℕ) : ℝ) * (1 - |hw| / c0)) := by
  set t : ℝ := (hw / c0) * u
  have ht_abs : |t| ≤ |hw| / c0 := by
    simp only [t, abs_mul, abs_div, abs_of_pos hc0]
    exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hc0.le) hu
  have ht_lt1 : |t| < 1 := ht_abs.trans_lt ((div_lt_one hc0).mpr hr)
  have h1t_pos : 0 < 1 + t := by linarith [(abs_lt.mp ht_lt1).1]
  have hsplit : Real.log (c0 + hw * u) = Real.log c0 + Real.log (1 + t) := by
    have heq : c0 + hw * u = c0 * (1 + t) := by
      have hc00 : c0 ≠ 0 := hc0.ne'
      simp only [t]; field_simp [hc00]
    rw [heq, Real.log_mul hc0.ne' h1t_pos.ne']
  have hev : evalPoly (logLinearPolyR c0 hw D) u =
      Real.log c0 + ∑ k ∈ Finset.range D,
        ((if (k + 1) % 2 = 1 then (1 : ℝ) else -1) / ((k + 1 : ℕ) : ℝ)) * t ^ (k + 1) := by
    unfold logLinearPolyR evalPoly
    congr 1
    rw [evalPoly_map_range, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [t, mul_pow, pow_succ]; ring
  rw [hsplit, hev, add_sub_add_left_eq_sub]
  have hint_eq : Real.log (1 + t) -
        ∑ k ∈ Finset.range D,
          ((if (k + 1) % 2 = 1 then (1 : ℝ) else -1) / ((k + 1 : ℕ) : ℝ)) * t ^ (k + 1) =
      ∫ s in (0 : ℝ)..t, ((-1 : ℝ) ^ D * s ^ D) / (1 + s) := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun x => Real.log (1 + x) -
          ∑ k ∈ Finset.range D,
            ((if (k + 1) % 2 = 1 then (1 : ℝ) else -1) / ((k + 1 : ℕ) : ℝ)) * x ^ (k + 1))
          (((-1 : ℝ) ^ D * s ^ D) / (1 + s)) s := by
      intro s hs
      have hs_abs : |s| ≤ |t| := by
        rcases le_total 0 t with h0t | ht0
        · rw [Set.uIcc_of_le h0t] at hs
          rw [abs_of_nonneg hs.1, abs_of_nonneg h0t]; exact hs.2
        · rw [Set.uIcc_of_ge ht0] at hs
          rw [abs_of_nonpos hs.2, abs_of_nonpos ht0]; linarith [hs.1]
      have h1s_pos : 0 < 1 + s := by linarith [(abs_lt.mp (hs_abs.trans_lt ht_lt1)).1]
      have hlog : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + s)) s := by
        simpa using ((hasDerivAt_id s).const_add 1).log h1s_pos.ne'
      have hsum_d : HasDerivAt (fun x => ∑ k ∈ Finset.range D,
            ((if (k + 1) % 2 = 1 then (1 : ℝ) else -1) / ((k + 1 : ℕ) : ℝ)) * x ^ (k + 1))
          (∑ k ∈ Finset.range D, (-s) ^ k) s := by
        have hterm : ∀ k ∈ Finset.range D,
            HasDerivAt (fun x => ((if (k + 1) % 2 = 1 then (1 : ℝ) else -1) / ((k + 1 : ℕ) : ℝ)) * x ^ (k + 1))
              ((-s) ^ k) s := by
          intro k _
          have hd := ((hasDerivAt_pow (k + 1) s).const_mul
            ((if (k + 1) % 2 = 1 then (1 : ℝ) else -1) / ((k + 1 : ℕ) : ℝ)))
          have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hsgn : (if (k + 1) % 2 = 1 then (1 : ℝ) else -1) = (-1 : ℝ) ^ k := by
            rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
            · have h1 : (m + m + 1) % 2 = 1 := by omega
              simp only [h1, ↓reduceIte]; rw [← two_mul, pow_mul]; norm_num
            · have h1 : (2 * m + 1 + 1) % 2 ≠ 1 := by omega
              simp only [h1, ↓reduceIte]; rw [pow_succ, pow_mul]; norm_num
          convert hd using 1
          rw [Nat.add_sub_cancel, hsgn, neg_eq_neg_one_mul, mul_pow]
          field_simp [hk0]
        exact HasDerivAt.fun_sum hterm
      have hsub := hlog.sub hsum_d
      have halg : 1 / (1 + s) - ∑ k ∈ Finset.range D, (-s) ^ k =
          ((-1 : ℝ) ^ D * s ^ D) / (1 + s) := by
        have hgs := geom_sum_mul (-s) D
        have h1s0 : 1 + s ≠ 0 := h1s_pos.ne'
        have hmul : (∑ k ∈ Finset.range D, (-s) ^ k) * (1 + s) = 1 - (-1 : ℝ) ^ D * s ^ D := by
          have hpow : (-s) ^ D = (-1 : ℝ) ^ D * s ^ D := by rw [neg_eq_neg_one_mul, mul_pow]
          linarith
        field_simp [h1s0]
        linarith
      rwa [halg] at hsub
    have hcont : ContinuousOn (fun s => ((-1 : ℝ) ^ D * s ^ D) / (1 + s)) (Set.uIcc 0 t) := by
      refine ContinuousOn.div (continuous_const.mul (continuous_pow D)).continuousOn
        (continuous_const.add continuous_id).continuousOn (fun s hs => ?_)
      have hs_abs : |s| ≤ |t| := by
        rcases le_total 0 t with h0t | ht0
        · rw [Set.uIcc_of_le h0t] at hs
          rw [abs_of_nonneg hs.1, abs_of_nonneg h0t]; exact hs.2
        · rw [Set.uIcc_of_ge ht0] at hs
          rw [abs_of_nonpos hs.2, abs_of_nonpos ht0]; linarith [hs.1]
      exact (by linarith [(abs_lt.mp (hs_abs.trans_lt ht_lt1)).1] : (0 : ℝ) < 1 + s).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)
    simpa using hftc.symm
  rw [hint_eq]
  have hden_pos : 0 < 1 - |hw| / c0 := sub_pos.mpr ((div_lt_one hc0).mpr hr)
  have hbound : |∫ s in (0 : ℝ)..t, ((-1 : ℝ) ^ D * s ^ D) / (1 + s)| ≤
      |t| ^ (D + 1) / (((D + 1 : ℕ) : ℝ) * (1 - |hw| / c0)) := by
    have hle : ∀ s ∈ Set.uIoc (0 : ℝ) t,
        ‖((-1 : ℝ) ^ D * s ^ D) / (1 + s)‖ ≤ |s| ^ D / (1 - |hw| / c0) := by
      intro s hs
      have hs_abs : |s| ≤ |t| := by
        rcases le_total 0 t with h0t | ht0
        · rw [Set.uIoc_of_le h0t] at hs
          rw [abs_of_pos hs.1, abs_of_nonneg h0t]; exact hs.2
        · rw [Set.uIoc_of_ge ht0] at hs
          rw [abs_of_nonpos hs.2, abs_of_nonpos ht0]; linarith [hs.1]
      have h1s_ge : 1 - |hw| / c0 ≤ 1 + s := by linarith [(abs_le.mp (hs_abs.trans ht_abs)).1]
      have h1s_pos : 0 < 1 + s := hden_pos.trans_le h1s_ge
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, abs_of_pos h1s_pos]
      exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _) hden_pos h1s_ge
    rcases le_total 0 t with h0t | ht0
    · have hint1 : IntervalIntegrable (fun s => |s| ^ D / (1 - |hw| / c0)) volume 0 t :=
        ((continuous_abs.pow D).div_const _).intervalIntegrable 0 t
      have hni := intervalIntegral.norm_integral_le_of_norm_le h0t
        (Filter.Eventually.of_forall (fun s hs => hle s (by rw [Set.uIoc_of_le h0t]; exact hs))) hint1
      have heval : ∫ s in (0 : ℝ)..t, |s| ^ D / (1 - |hw| / c0) =
          t ^ (D + 1) / (((D + 1 : ℕ) : ℝ) * (1 - |hw| / c0)) := by
        rw [intervalIntegral.integral_div]
        have hpos : ∫ s in (0 : ℝ)..t, |s| ^ D = ∫ s in (0 : ℝ)..t, s ^ D :=
          intervalIntegral.integral_congr (fun s hs => by
            rw [Set.uIcc_of_le h0t] at hs; rw [abs_of_nonneg hs.1])
        rw [hpos, integral_pow, zero_pow (Nat.succ_ne_zero D), sub_zero, div_div, Nat.cast_add, Nat.cast_one]
      rw [Real.norm_eq_abs, heval] at hni
      rwa [abs_of_nonneg h0t]
    · rw [intervalIntegral.integral_symm, abs_neg]
      have hle' : ∀ s ∈ Set.Ioc t 0,
          ‖((-1 : ℝ) ^ D * s ^ D) / (1 + s)‖ ≤ (-s) ^ D / (1 - |hw| / c0) := by
        intro s hs
        have h1 := hle s (by rw [Set.uIoc_of_ge ht0]; exact hs)
        rwa [abs_of_nonpos hs.2] at h1
      have hint1 : IntervalIntegrable (fun s => (-s) ^ D / (1 - |hw| / c0)) volume t 0 :=
        ((continuous_neg.pow D).div_const _).intervalIntegrable t 0
      have hni := intervalIntegral.norm_integral_le_of_norm_le ht0 (Filter.Eventually.of_forall hle') hint1
      have heval : ∫ s in t..(0 : ℝ), (-s) ^ D / (1 - |hw| / c0) =
          (-t) ^ (D + 1) / (((D + 1 : ℕ) : ℝ) * (1 - |hw| / c0)) := by
        rw [intervalIntegral.integral_div]
        have hcomp := intervalIntegral.integral_comp_neg (f := fun s : ℝ => s ^ D) (a := t) (b := 0)
        simp only [neg_zero] at hcomp
        rw [hcomp, integral_pow, zero_pow (Nat.succ_ne_zero D), sub_zero, div_div, Nat.cast_add, Nat.cast_one]
      rw [Real.norm_eq_abs] at hni
      rw [heval] at hni
      rwa [abs_of_nonpos ht0]
  refine hbound.trans ?_
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht_abs _) (by positivity)

lemma expLinearPolyR_error {c0 hw u : ℝ} (hu : |u| ≤ 1) (D : ℕ) :
    |Real.exp (c0 + hw * u) - evalPoly (expLinearPolyR c0 hw D) u| ≤
      Real.exp (c0 + |hw|) * |hw| ^ (D + 1) / (Nat.factorial (D + 1) : ℝ) := by
  have hev : evalPoly (expLinearPolyR c0 hw D) u =
      Real.exp c0 * ∑ k ∈ Finset.range (D + 1), (hw * u) ^ k / (Nat.factorial k : ℝ) := by
    unfold expLinearPolyR
    rw [evalPoly_map_range, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [mul_pow]; ring
  rw [Real.exp_add, hev, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos c0)]
  have hts : |Real.exp (hw * u) - ∑ k ∈ Finset.range (D + 1), (hw * u) ^ k / (Nat.factorial k : ℝ)| ≤
      Real.exp |hw * u| * |hw * u| ^ (D + 1) / (Nat.factorial (D + 1) : ℝ) := by
    have hsum_eq : Real.exp (hw * u) = ∑' k : ℕ, (hw * u) ^ k / (Nat.factorial k : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have hs_abs : Summable (fun k : ℕ => |hw * u| ^ k / (Nat.factorial k : ℝ)) := by
      simpa [div_eq_mul_inv] using Real.summable_pow_div_factorial |hw * u|
    have hs_orig : Summable (fun k : ℕ => (hw * u) ^ k / (Nat.factorial k : ℝ)) := by
      simpa [div_eq_mul_inv] using Real.summable_pow_div_factorial (hw * u)
    rw [hsum_eq, ← Summable.sum_add_tsum_nat_add (D + 1) hs_orig, add_sub_cancel_left]
    have hnorm_le : |∑' i : ℕ, (hw * u) ^ (i + (D + 1)) / (Nat.factorial (i + (D + 1)) : ℝ)| ≤
        ∑' i : ℕ, |hw * u| ^ (i + (D + 1)) / (Nat.factorial (i + (D + 1)) : ℝ) := by
      have hs1 := (summable_nat_add_iff (D + 1)).mpr hs_abs
      have hnorm_eq : (fun i => ‖(hw * u) ^ (i + (D + 1)) / (Nat.factorial (i + (D + 1)) : ℝ)‖) =
          (fun i => |hw * u| ^ (i + (D + 1)) / (Nat.factorial (i + (D + 1)) : ℝ)) := by
        ext i
        have hfac : (0 : ℝ) < (Nat.factorial (i + (D + 1)) : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos _)
        rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hfac]
      have hle := norm_tsum_le_tsum_norm (f := fun i => (hw * u) ^ (i + (D + 1)) / (Nat.factorial (i + (D + 1)) : ℝ))
        (by rw [hnorm_eq]; exact hs1)
      rw [Real.norm_eq_abs, hnorm_eq] at hle
      exact hle
    refine hnorm_le.trans ?_
    have hfact_le : ∀ i : ℕ, (Nat.factorial i : ℝ) * (Nat.factorial (D + 1) : ℝ) ≤
        (Nat.factorial (i + (D + 1)) : ℝ) := by
      intro i
      have hch : 1 ≤ Nat.choose (i + (D + 1)) i := Nat.choose_pos (by omega)
      have hmul := Nat.choose_mul_factorial_mul_factorial (show i ≤ i + (D + 1) by omega)
      rw [Nat.add_sub_cancel_left] at hmul
      have hnat : Nat.factorial i * Nat.factorial (D + 1) ≤ Nat.factorial (i + (D + 1)) := by
        calc Nat.factorial i * Nat.factorial (D + 1)
            ≤ Nat.choose (i + (D + 1)) i * (Nat.factorial i * Nat.factorial (D + 1)) :=
              Nat.le_mul_of_pos_left _ hch
          _ = Nat.factorial (i + (D + 1)) := by linarith
      exact_mod_cast hnat
    have hterm_le : ∀ i : ℕ,
        |hw * u| ^ (i + (D + 1)) / (Nat.factorial (i + (D + 1)) : ℝ) ≤
        (|hw * u| ^ (D + 1) / (Nat.factorial (D + 1) : ℝ)) *
          (|hw * u| ^ i / (Nat.factorial i : ℝ)) := by
      intro i
      rw [pow_add]
      have hnn : 0 ≤ |hw * u| ^ (D + 1) * |hw * u| ^ i := by positivity
      have hpos : 0 < (Nat.factorial (D + 1) : ℝ) * (Nat.factorial i : ℝ) := by positivity
      calc |hw * u| ^ i * |hw * u| ^ (D + 1) / (Nat.factorial (i + (D + 1)) : ℝ)
          = |hw * u| ^ (D + 1) * |hw * u| ^ i / (Nat.factorial (i + (D + 1)) : ℝ) := by ring
        _ ≤ |hw * u| ^ (D + 1) * |hw * u| ^ i / ((Nat.factorial (D + 1) : ℝ) * (Nat.factorial i : ℝ)) :=
            div_le_div_of_nonneg_left hnn hpos (by linarith [hfact_le i])
        _ = (|hw * u| ^ (D + 1) / (Nat.factorial (D + 1) : ℝ)) * (|hw * u| ^ i / (Nat.factorial i : ℝ)) := by ring
    have hs1 := (summable_nat_add_iff (D + 1)).mpr hs_abs
    have htsum_le := Summable.tsum_le_tsum hterm_le hs1 (hs_abs.mul_left _)
    rw [tsum_mul_left] at htsum_le
    have hexp_abs : ∑' i : ℕ, |hw * u| ^ i / (Nat.factorial i : ℝ) = Real.exp |hw * u| := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [hexp_abs] at htsum_le
    exact htsum_le.trans_eq (by ring)
  have habs_le : |hw * u| ≤ |hw| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hu
  calc Real.exp c0 * |Real.exp (hw * u) - ∑ k ∈ Finset.range (D + 1), (hw * u) ^ k / (Nat.factorial k : ℝ)|
      ≤ Real.exp c0 * (Real.exp |hw * u| * |hw * u| ^ (D + 1) / (Nat.factorial (D + 1) : ℝ)) :=
        mul_le_mul_of_nonneg_left hts (Real.exp_pos _).le
    _ ≤ Real.exp c0 * (Real.exp |hw| * |hw| ^ (D + 1) / (Nat.factorial (D + 1) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact div_le_div_of_nonneg_right
          (mul_le_mul (Real.exp_le_exp.mpr habs_le) (pow_le_pow_left₀ (abs_nonneg _) habs_le _)
            (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le) (by positivity)
    _ = Real.exp (c0 + |hw|) * |hw| ^ (D + 1) / (Nat.factorial (D + 1) : ℝ) := by
        rw [Real.exp_add]; ring

/-- Symmetric second-order midpoint error bound for the cell average of a polynomial `P` on `[-1, 1]`:
`|(1 / h) * ∫_{m - h/2}^{m + h/2} P((x - xm)/hw) dx - P((m - xm)/hw)| ≤ (h^2 / (24 * hw^2)) * polyL1Norm (polyDeriv (polyDeriv P))`. -/
lemma poly_cell_avg_sub_midpoint_le (P : List ℝ) {xm hw m h : ℝ}
    (hhw : 0 < hw) (hh : 0 < h)
    (hlo : xm - hw ≤ m - h / 2) (hhi : m + h / 2 ≤ xm + hw) :
    |(1 / h) * (∫ x in (m - h / 2)..(m + h / 2), evalPoly P ((x - xm) / hw)) -
        evalPoly P ((m - xm) / hw)| ≤
      (h ^ 2 / (24 * hw ^ 2)) * polyL1Norm (polyDeriv (polyDeriv P)) := by
  set u0 : ℝ := (m - xm) / hw
  set M2 : ℝ := polyL1Norm (polyDeriv (polyDeriv P))
  have hM2_nn : 0 ≤ M2 := by
    unfold M2 polyL1Norm
    induction polyDeriv (polyDeriv P) with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons]; linarith [abs_nonneg a]
  have hsym_int : ∫ x in (m - h / 2)..(m + h / 2), (evalPoly P ((x - xm) / hw) - evalPoly P u0) =
      ∫ s in (0 : ℝ)..(h / 2),
        (evalPoly P (u0 + s / hw) + evalPoly P (u0 - s / hw) - 2 * evalPoly P u0) := by
    have hcont_f : Continuous (fun x => evalPoly P ((x - xm) / hw) - evalPoly P u0) :=
      ((continuous_iff_continuousAt.mpr fun u => (hasDerivAt_evalPoly P u).continuousAt).comp
        ((continuous_id.sub continuous_const).div_const hw)).sub continuous_const
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := m - h / 2) (b := m) (c := m + h / 2)
      (f := fun x => evalPoly P ((x - xm) / hw) - evalPoly P u0)
      (hcont_f.intervalIntegrable (μ := volume) _ _)
      (hcont_f.intervalIntegrable (μ := volume) _ _)
    rw [← hsplit]
    have hR : ∫ x in m..(m + h / 2), (evalPoly P ((x - xm) / hw) - evalPoly P u0) =
        ∫ s in (0 : ℝ)..(h / 2), (evalPoly P (u0 + s / hw) - evalPoly P u0) := by
      have hc := intervalIntegral.integral_comp_add_left (f := fun x => evalPoly P ((x - xm) / hw) - evalPoly P u0)
        m (a := 0) (b := h / 2)
      rw [add_zero] at hc
      rw [← hc]
      refine intervalIntegral.integral_congr (fun s _ => ?_)
      congr 2; simp only [u0]; field_simp [hhw.ne']; ring
    have hL : ∫ x in (m - h / 2)..m, (evalPoly P ((x - xm) / hw) - evalPoly P u0) =
        ∫ s in (0 : ℝ)..(h / 2), (evalPoly P (u0 - s / hw) - evalPoly P u0) := by
      have hc := intervalIntegral.integral_comp_sub_left (f := fun x => evalPoly P ((x - xm) / hw) - evalPoly P u0)
        m (a := 0) (b := h / 2)
      rw [sub_zero] at hc
      rw [← hc]
      refine intervalIntegral.integral_congr (fun s _ => ?_)
      congr 2; simp only [u0]; field_simp [hhw.ne']; ring
    rw [hL, hR, ← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_congr (fun s _ => by ring)
    · exact (((continuous_iff_continuousAt.mpr fun u => (hasDerivAt_evalPoly P u).continuousAt).comp
        (continuous_const.sub (continuous_id.div_const hw))).sub continuous_const).intervalIntegrable _ _
    · exact (((continuous_iff_continuousAt.mpr fun u => (hasDerivAt_evalPoly P u).continuousAt).comp
        (continuous_const.add (continuous_id.div_const hw))).sub continuous_const).intervalIntegrable _ _
  have hsub_eq : (1 / h) * (∫ x in (m - h / 2)..(m + h / 2), evalPoly P ((x - xm) / hw)) - evalPoly P u0 =
      (1 / h) * (∫ x in (m - h / 2)..(m + h / 2), (evalPoly P ((x - xm) / hw) - evalPoly P u0)) := by
    have hc1 : IntervalIntegrable (fun x => evalPoly P ((x - xm) / hw)) volume (m - h / 2) (m + h / 2) :=
      ((continuous_iff_continuousAt.mpr fun u => (hasDerivAt_evalPoly P u).continuousAt).comp
        ((continuous_id.sub continuous_const).div_const hw)).intervalIntegrable _ _
    have hc2 : IntervalIntegrable (fun _ : ℝ => evalPoly P u0) volume (m - h / 2) (m + h / 2) :=
      continuous_const.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_const, smul_eq_mul]
    have hh0 : h ≠ 0 := hh.ne'
    field_simp [hh0]; ring
  rw [hsub_eq, hsym_int, abs_mul, abs_of_pos (div_pos one_pos hh)]
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) (h / 2),
      |evalPoly P (u0 + s / hw) + evalPoly P (u0 - s / hw) - 2 * evalPoly P u0| ≤
        (s ^ 2 / hw ^ 2) * M2 := by
    intro s hs
    have hftc : evalPoly P (u0 + s / hw) + evalPoly P (u0 - s / hw) - 2 * evalPoly P u0 =
        ∫ t in (0 : ℝ)..s,
          (1 / hw) * (evalPoly (polyDeriv P) (u0 + t / hw) - evalPoly (polyDeriv P) (u0 - t / hw)) := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) s,
          HasDerivAt (fun y => evalPoly P (u0 + y / hw) + evalPoly P (u0 - y / hw) - 2 * evalPoly P u0)
            ((1 / hw) * (evalPoly (polyDeriv P) (u0 + t / hw) - evalPoly (polyDeriv P) (u0 - t / hw))) t := by
        intro t _
        have h1 : HasDerivAt (fun y => u0 + y / hw) (1 / hw) t := by
          simpa using ((hasDerivAt_id t).div_const hw).const_add u0
        have h2 : HasDerivAt (fun y => u0 - y / hw) (-(1 / hw)) t := by
          simpa using (((hasDerivAt_id t).div_const hw).const_sub u0)
        have h3 := ((hasDerivAt_evalPoly P _).comp t h1).add ((hasDerivAt_evalPoly P _).comp t h2)
        have h4 := h3.sub_const (2 * evalPoly P u0)
        have hfn : (fun y => evalPoly P (u0 + y / hw) + evalPoly P (u0 - y / hw) - 2 * evalPoly P u0) =
            (fun x => (((fun t => evalPoly P t) ∘ fun y => u0 + y / hw) +
              (fun t => evalPoly P t) ∘ fun y => u0 - y / hw) x - 2 * evalPoly P u0) := by
          ext y; rfl
        have hdv : (1 / hw) * (evalPoly (polyDeriv P) (u0 + t / hw) - evalPoly (polyDeriv P) (u0 - t / hw)) =
            evalPoly (polyDeriv P) (u0 + t / hw) * (1 / hw) + evalPoly (polyDeriv P) (u0 - t / hw) * -(1 / hw) := by
          ring
        rw [hfn, hdv]
        exact h4
      have hc : Continuous (fun t => (1 / hw) * (evalPoly (polyDeriv P) (u0 + t / hw) -
          evalPoly (polyDeriv P) (u0 - t / hw))) :=
        continuous_const.mul
          (((continuous_iff_continuousAt.mpr fun u => (hasDerivAt_evalPoly _ u).continuousAt).comp
            (continuous_const.add (continuous_id.div_const hw))).sub
           ((continuous_iff_continuousAt.mpr fun u => (hasDerivAt_evalPoly _ u).continuousAt).comp
            (continuous_const.sub (continuous_id.div_const hw))))
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 s)
      simpa [two_mul] using h.symm
    rw [hftc]
    have hle : ∀ t ∈ Set.Ioc (0 : ℝ) s,
        ‖(1 / hw) * (evalPoly (polyDeriv P) (u0 + t / hw) - evalPoly (polyDeriv P) (u0 - t / hw))‖ ≤
          (2 * t / hw ^ 2) * M2 := by
      intro t ht
      have hup : u0 + t / hw ∈ Set.Icc (-1 : ℝ) 1 := by
        constructor
        · have : m + t - xm ≥ -hw := by linarith [ht.1, hs.2, hlo]
          simp only [u0]; rw [← add_div, le_div_iff₀ hhw]; linarith
        · simp only [u0]; rw [← add_div, div_le_iff₀ hhw]; linarith [ht.2, hs.2, hhi]
      have hdn : u0 - t / hw ∈ Set.Icc (-1 : ℝ) 1 := by
        constructor
        · simp only [u0]; rw [← sub_div, le_div_iff₀ hhw]; linarith [ht.2, hs.2, hlo]
        · simp only [u0]; rw [← sub_div, div_le_iff₀ hhw]; linarith [ht.1, hs.2, hhi]
      have hdiff := poly_diff_le_deriv_l1 (polyDeriv P) hup hdn
      have hsub_u : |(u0 + t / hw) - (u0 - t / hw)| = 2 * t / hw := by
        have h1 : (u0 + t / hw) - (u0 - t / hw) = 2 * t / hw := by ring
        rw [h1, abs_of_pos (div_pos (mul_pos two_pos ht.1) hhw)]
      rw [hsub_u] at hdiff
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos one_pos hhw)]
      calc (1 / hw) * |evalPoly (polyDeriv P) (u0 + t / hw) - evalPoly (polyDeriv P) (u0 - t / hw)|
          ≤ (1 / hw) * (2 * t / hw * M2) := mul_le_mul_of_nonneg_left hdiff (div_pos one_pos hhw).le
        _ = (2 * t / hw ^ 2) * M2 := by ring
    have hint : IntervalIntegrable (fun t => (2 * t / hw ^ 2) * M2) volume 0 s :=
      (((continuous_const.mul continuous_id).div_const _).mul continuous_const).intervalIntegrable 0 s
    have hni := intervalIntegral.norm_integral_le_of_norm_le hs.1 (Filter.Eventually.of_forall hle) hint
    rw [Real.norm_eq_abs] at hni
    refine hni.trans (le_of_eq ?_)
    have hev : ∫ t in (0 : ℝ)..s, (2 * t / hw ^ 2) * M2 = (2 * M2 / hw ^ 2) * ∫ t in (0 : ℝ)..s, t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun t _ => by ring)
    rw [hev, integral_id]; ring
  have hint_s : IntervalIntegrable (fun s => (s ^ 2 / hw ^ 2) * M2) volume 0 (h / 2) :=
    (((continuous_pow 2).div_const _).mul continuous_const).intervalIntegrable 0 (h / 2)
  have hni_s : ‖∫ s in (0 : ℝ)..(h / 2),
      (evalPoly P (u0 + s / hw) + evalPoly P (u0 - s / hw) - 2 * evalPoly P u0)‖ ≤
      ∫ s in (0 : ℝ)..(h / 2), (s ^ 2 / hw ^ 2) * M2 :=
    intervalIntegral.norm_integral_le_of_norm_le (by linarith : (0 : ℝ) ≤ h / 2)
      (Filter.Eventually.of_forall (fun s hs => by
        rw [Real.norm_eq_abs]
        exact hpt s ⟨hs.1.le, hs.2⟩)) hint_s
  rw [Real.norm_eq_abs] at hni_s
  have hev_s : ∫ s in (0 : ℝ)..(h / 2), (s ^ 2 / hw ^ 2) * M2 = (h ^ 3 / (24 * hw ^ 2)) * M2 := by
    have h1 : ∫ s in (0 : ℝ)..(h / 2), (s ^ 2 / hw ^ 2) * M2 = (M2 / hw ^ 2) * ∫ s in (0 : ℝ)..(h / 2), s ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun s _ => by ring)
    rw [h1, integral_pow]; push_cast; ring
  rw [hev_s] at hni_s
  calc (1 / h) * |∫ s in (0 : ℝ)..(h / 2), (evalPoly P (u0 + s / hw) + evalPoly P (u0 - s / hw) - 2 * evalPoly P u0)|
      ≤ (1 / h) * ((h ^ 3 / (24 * hw ^ 2)) * M2) := mul_le_mul_of_nonneg_left hni_s (div_pos one_pos hh).le
    _ = (h / h) * (h ^ 2 / (24 * hw ^ 2) * M2) := by ring
    _ = (h ^ 2 / (24 * hw ^ 2)) * M2 := by rw [div_self hh.ne', one_mul]

end IBox2ElemTaylorAndFTC

section AbelTVAndShellGenBridges

/-- Total-variation upper bound for `g_e j = g j * (trialCellMidpoint j)^e` on `[0, 87234)`. -/
lemma tv_mul_midpoint_pow_le {g : ℕ → ℝ} (hg_nn : ∀ j < 87234, 0 ≤ g j)
    {M_g : ℝ} (hMg : ∀ j < 87234, g j ≤ M_g) (e : ℕ) :
    let ge : ℕ → ℝ := fun j => g j * (trialCellMidpoint j : ℝ) ^ e
    |ge 0| + (∑ j ∈ Finset.range 87233, |ge (j + 1) - ge j|) + |ge 87233| ≤
      g 0 + (∑ j ∈ Finset.range 87233, |g (j + 1) - g j|) + M_g + g 87233 := by
  intro ge
  have hm_nn : ∀ j < 87234, 0 ≤ (trialCellMidpoint j : ℝ) ^ e := fun j _ =>
    pow_nonneg (trialCellMidpoint_nonneg j) e
  have hm_le1 : ∀ j < 87234, (trialCellMidpoint j : ℝ) ^ e ≤ 1 := fun j hj =>
    pow_le_one₀ (trialCellMidpoint_nonneg j) (trialCellMidpoint_le_one_of_lt hj)
  have hm_inc : ∀ j ∈ Finset.Ico 0 87233,
      (trialCellMidpoint j : ℝ) ^ e ≤ (trialCellMidpoint (j + 1) : ℝ) ^ e := by
    intro j _
    refine pow_le_pow_left₀ (trialCellMidpoint_nonneg j) ?_ e
    unfold trialCellMidpoint
    have h1 : ((j : ℝ) + 1 / 2) * (trialMesh : ℝ) ≤ (((j + 1 : ℕ) : ℝ) + 1 / 2) * (trialMesh : ℝ) := by
      push_cast; nlinarith [trialMesh_pos]
    simpa [trialCellMidpoint] using h1
  have hsum := sum_abs_diff_mul_mono_inc (a := 0) (b := 87234) (by omega)
    g (fun j => (trialCellMidpoint j : ℝ) ^ e)
    (fun j hj => hg_nn j (Finset.mem_Ico.mp hj).2)
    (fun j hj => hm_nn j (Finset.mem_Ico.mp hj).2)
    hm_inc
    (fun j hj => hMg j (Finset.mem_Ico.mp hj).2)
  have hIco : Finset.Ico 0 87233 = Finset.range 87233 := Nat.Ico_zero_eq_range 87233
  rw [hIco] at hsum
  have hsym : ∀ j, |ge (j + 1) - ge j| = |g j * (trialCellMidpoint j : ℝ) ^ e -
      g (j + 1) * (trialCellMidpoint (j + 1) : ℝ) ^ e| := fun j => abs_sub_comm _ _
  have hsym0 : ∀ j, |g j - g (j + 1)| = |g (j + 1) - g j| := fun j => abs_sub_comm _ _
  simp_rw [hsym]
  simp_rw [hsym0] at hsum
  have h0 : |ge 0| ≤ g 0 := by
    simp only [ge, abs_mul, abs_of_nonneg (hg_nn 0 (by omega)), abs_of_nonneg (hm_nn 0 (by omega))]
    exact mul_le_of_le_one_right (hg_nn 0 (by omega)) (hm_le1 0 (by omega))
  have hlast : |ge 87233| ≤ g 87233 := by
    simp only [ge, abs_mul, abs_of_nonneg (hg_nn 87233 (by omega)), abs_of_nonneg (hm_nn 87233 (by omega))]
    exact mul_le_of_le_one_right (hg_nn 87233 (by omega)) (hm_le1 87233 (by omega))
  have hMg_nn : 0 ≤ M_g := (hg_nn 0 (by omega)).trans (hMg 0 (by omega))
  have hterm1 : (trialCellMidpoint 87233 : ℝ) ^ e * (∑ j ∈ Finset.range 87233, |g (j + 1) - g j|) ≤
      ∑ j ∈ Finset.range 87233, |g (j + 1) - g j| :=
    mul_le_of_le_one_left (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (hm_le1 87233 (by omega))
  have hterm2 : M_g * ((trialCellMidpoint 87233 : ℝ) ^ e - (trialCellMidpoint 0 : ℝ) ^ e) ≤ M_g := by
    have hdiff : (trialCellMidpoint 87233 : ℝ) ^ e - (trialCellMidpoint 0 : ℝ) ^ e ≤ 1 := by
      linarith [hm_le1 87233 (by omega), hm_nn 0 (by omega)]
    exact mul_le_of_le_one_right hMg_nn hdiff
  linarith

/-- Computable `C_tail` upper bound for a single `kind = 1` bin (`j = 5`). -/
def evalJet11TVBlock2 (d : ℕ) (tv00 tv10 tv01 tv11 : IBox2) : IBox2 :=
  let t1 := (IBox2.ofInt (d : ℤ)).mulFast ((tv00.pow (d - 1)).mulFast tv11)
  let t2 := (IBox2.ofInt ((d * (d - 1) : ℕ) : ℤ)).mulFast ((tv00.pow (d - 2)).mulFast (tv10.mulFast tv01))
  t1.add t2

def evalInner2Kind1BinTVEntry2 (tv00 tv10 tv01 tv11 : IBox2) (s₁ s₂ : Fin 11) : IBox2 :=
  (expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)).foldl
    (fun acc p => acc.add ((IBox2.ofInt (p.1 : ℤ)).mulFast (evalJet11TVBlock2 39 tv00 tv10 tv01 tv11)))
    (IBox2.ofInt 0)

/-- Computable `C_tail` upper bound for `kind = 2` (`j = 6`). -/
def evalJet3TVBlock2 (d : ℕ) (tv0 tv1 tv2 tv3 : IBox2) : IBox2 :=
  let t1 := (IBox2.ofInt (d : ℤ)).mulFast ((tv0.pow (d - 1)).mulFast tv3)
  let t2 := (IBox2.ofInt ((d * (d - 1) : ℕ) : ℤ)).mulFast ((tv0.pow (d - 2)).mulFast (tv1.mulFast tv2))
  let t3 := (IBox2.ofInt ((d * (d - 1) * (d - 2) / 6 : ℕ) : ℤ)).mulFast ((tv0.pow (d - 3)).mulFast (tv1.pow 3))
  (t1.add t2).add t3

def evalInner2Kind2TVEntry2 (tv0 tv1 tv2 tv3 : IBox2) (s₁ s₂ : Fin 11) : IBox2 :=
  (expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)).foldl
    (fun acc p => acc.add ((IBox2.ofInt (p.1 : ℤ)).mulFast (evalJet3TVBlock2 39 tv0 tv1 tv2 tv3)))
    (IBox2.ofInt 0)

end AbelTVAndShellGenBridges

section AbelTVSoundness

/-- Any valid `IBox2` (`b.lo ≤ b.hi`) encloses its upper endpoint `b.hi / iScale2`. -/
lemma IBox2.mem_hi_div {b : IBox2} (h : b.lo ≤ b.hi) :
    b.mem ((b.hi : ℝ) / (iScale2 : ℝ)) :=
  ⟨div_le_div_of_nonneg_right (by exact_mod_cast h) iScale2_pos.le, le_rfl⟩

/-- Every term in `expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)`
has block length `≤ 39` and every exponent `< 13`. -/
lemma expandSignatureNat_all_ok (s₁ s₂ : Fin 11) :
    ∀ p ∈ expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂),
      p.2.length ≤ 39 ∧ ∀ e ∈ p.2, e < 13 := by
  have hall : (List.finRange 11).all (fun a => (List.finRange 11).all (fun b =>
      (expandSignatureNat 39 (trialAngularList a ++ trialAngularList b)).all (fun q =>
        decide (q.2.length ≤ 39) && q.2.all (fun e => decide (e < 13))))) = true := by
    decide
  rw [List.all_eq_true] at hall
  have h1 := hall s₁ (List.mem_finRange s₁)
  rw [List.all_eq_true] at h1
  have h2 := h1 s₂ (List.mem_finRange s₂)
  rw [List.all_eq_true] at h2
  intro p hp
  have h3 := h2 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h3
  exact ⟨h3.1, fun e he => h3.2 e he⟩

/-- For `1 ≤ m < 8 * K_oct` and `0 ≤ σ`, `z = exp(-σ) * rootOfUnity (8 * K_oct) ^ m ≠ 1`. -/
lemma exp_neg_mul_rootOfUnity_ne_one {K_oct m : ℕ} (hK : 0 < K_oct)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 4 * K_oct) {σ : ℝ} (_hσ : 0 ≤ σ) :
    Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m ≠ 1 := by
  have hnorm_ge := norm_one_sub_exp_neg_root_ge (M := 8 * K_oct) (m := m) (by omega) (by omega) (σ := σ)
  intro hz1
  rw [hz1, sub_self, norm_zero] at hnorm_ge
  have hsin_pos : 0 < Real.sin (Real.pi * (m : ℝ) / ((8 * K_oct : ℕ) : ℝ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [div_lt_iff₀ (by positivity)]
      have hm_le : (m : ℝ) ≤ (4 * K_oct : ℝ) := by exact_mod_cast hm2
      have hK_pos : (0 : ℝ) < (K_oct : ℝ) := by exact_mod_cast hK
      have h8 : ((8 * K_oct : ℕ) : ℝ) = 2 * (4 * K_oct : ℝ) := by push_cast; ring
      rw [h8]; nlinarith [Real.pi_pos, hK_pos]
  have hpos : 0 < 2 * Real.exp (-σ / 2) * Real.sin (Real.pi * (m : ℝ) / ((8 * K_oct : ℕ) : ℝ)) := by
    positivity
  linarith

private lemma foldl_list_sum_mem_ibox2 {α : Type*} (xs : List α) (gB : α → IBox2) (gR : α → ℝ)
    (hg : ∀ x ∈ xs, (gB x).mem (gR x)) (accB : IBox2) (accR : ℝ) (hacc : accB.mem accR) :
    (xs.foldl (fun a x => a.add (gB x)) accB).mem (accR + (xs.map gR).sum) := by
  induction xs generalizing accB accR with
  | nil => simpa using hacc
  | cons x rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hstep := ih (fun y hy => hg y (List.mem_cons_of_mem x hy))
        (accB.add (gB x)) (accR + gR x) (IBox2.mem_add hacc (hg x List.mem_cons_self))
      have heq : accR + gR x + (rest.map gR).sum = accR + (gR x + (rest.map gR).sum) := by ring
      rwa [heq] at hstep

private lemma sum_fin_eq_finRange_map_sum {n : ℕ} (g : Fin n → ℝ) :
    ∑ i : Fin n, g i = ((List.finRange n).map g).sum := by
  rw [Fin.sum_univ_def]

private lemma foldl_fin11_sum_mem_ibox2 (fB : Fin 11 → Fin 11 → IBox2) (fR : Fin 11 → Fin 11 → ℝ)
    (hf : ∀ s₁ s₂, (fB s₁ s₂).mem (fR s₁ s₂)) :
    ((List.finRange 11).foldl (fun acc1 s₁ =>
      (List.finRange 11).foldl (fun acc2 s₂ => acc2.add (fB s₁ s₂)) acc1)
      (IBox2.ofInt 0)).mem (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, fR s₁ s₂) := by
  have hinner : ∀ (s₁ : Fin 11) (accB : IBox2) (accR : ℝ), accB.mem accR →
      ((List.finRange 11).foldl (fun acc2 s₂ => acc2.add (fB s₁ s₂)) accB).mem
        (accR + ∑ s₂ : Fin 11, fR s₁ s₂) := by
    intro s₁ accB accR hacc
    rw [sum_fin_eq_finRange_map_sum]
    exact foldl_list_sum_mem_ibox2 (List.finRange 11) (fB s₁) (fR s₁) (fun s₂ _ => hf s₁ s₂) accB accR hacc
  have houter : ∀ (xs : List (Fin 11)) (accB : IBox2) (accR : ℝ), accB.mem accR →
      (xs.foldl (fun acc1 s₁ => (List.finRange 11).foldl (fun acc2 s₂ => acc2.add (fB s₁ s₂)) acc1)
        accB).mem (accR + (xs.map (fun s₁ => ∑ s₂ : Fin 11, fR s₁ s₂)).sum) := by
    intro xs
    induction xs with
    | nil => intro accB accR hacc; simpa using hacc
    | cons s₁ rest ih =>
        intro accB accR hacc
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have hstep := ih _ _ (hinner s₁ accB accR hacc)
        have heq : accR + (∑ s₂ : Fin 11, fR s₁ s₂) +
            (rest.map (fun s => ∑ s₂ : Fin 11, fR s s₂)).sum =
            accR + ((∑ s₂ : Fin 11, fR s₁ s₂) +
            (rest.map (fun s => ∑ s₂ : Fin 11, fR s s₂)).sum) := by ring
        rwa [heq] at hstep
  rw [sum_fin_eq_finRange_map_sum]
  have h0 := houter (List.finRange 11) (IBox2.ofInt 0) 0 (by simpa using IBox2.mem_ofInt 0)
  simpa only [zero_add] using h0

/-- Computable `C_tail` upper bound for `kind = 1` (single bin, `10^3`-scaled TV boxes). -/
def evalInner2Kind1BinCTail2 (sigRadNum sigRadDen : ℤ)
    (tv00 tv10 tv01 tv11 : IBox2) : IBox2 :=
  let L1 := inner2RadL1Mat sigRadNum sigRadDen
  (List.finRange 11).foldl (fun acc1 s₁ =>
    (List.finRange 11).foldl (fun acc2 s₂ =>
      acc2.add ((imatGet2 L1 s₁ s₂).mulFast
        (evalInner2Kind1BinTVEntry2 tv00 tv10 tv01 tv11 s₁ s₂)))
      acc1) (IBox2.ofInt 0)

/-- Computable `C_tail` upper bound for `kind = 2` (`j = 6`, `10^3`-scaled TV boxes). -/
def evalInner2Kind2CTail2 (sigRadNum sigRadDen : ℤ)
    (tv0 tv1 tv2 tv3 : IBox2) : IBox2 :=
  let L1 := inner2RadL1Mat sigRadNum sigRadDen
  (List.finRange 11).foldl (fun acc1 s₁ =>
    (List.finRange 11).foldl (fun acc2 s₂ =>
      acc2.add ((imatGet2 L1 s₁ s₂).mulFast
        (evalInner2Kind2TVEntry2 tv0 tv1 tv2 tv3 s₁ s₂)))
      acc1) (IBox2.ofInt 0)

/-- `kind = 2` (`j = 6`) `hhi` certifier from 4 `10^3`-scaled TV upper bounds `tv0..tv3`
(for `m = 0..3`, using `∀ e < 13`, `TV(w_m * mid^e) ≤ TV(w_m) * (1 + ...)` enclosed in `tv_m`).
Discharges `hhi` of `certify_inner2_kind2_row_scaled` directly via `inner2_abel_tail_39_sound`
and `abelTail39_le_of_hi_scaled`. -/
private lemma nat_mul_pow_sub_one_mul (n : ℕ) (a : ℝ) :
    (n : ℝ) * a ^ (n - 1) * a = (n : ℝ) * a ^ n := by
  cases n with
  | zero => simp
  | succ m => rw [Nat.add_sub_cancel, mul_assoc, ← pow_succ]

private lemma choose2_mul_pow_sub_two_mul (n : ℕ) (a : ℝ) :
    ((n.choose 2 : ℕ) : ℝ) * a ^ (n - 2) * a = ((n.choose 2 : ℕ) : ℝ) * a ^ (n - 1) := by
  rcases n with _ | _ | m
  · simp
  · simp
  · have h1 : m + 1 + 1 - 2 = m := by omega
    have h2 : m + 1 + 1 - 1 = m + 1 := by omega
    rw [h1, h2, mul_assoc, ← pow_succ]

private lemma mul_pred_mul_pow_sub_two_mul (n : ℕ) (a : ℝ) :
    ((n * (n - 1) : ℕ) : ℝ) * a ^ (n - 2) * a = ((n * (n - 1) : ℕ) : ℝ) * a ^ (n - 1) := by
  rcases n with _ | _ | m
  · simp
  · simp
  · have h1 : m + 1 + 1 - 2 = m := by omega
    have h2 : m + 1 + 1 - 1 = m + 1 := by omega
    rw [h1, h2, mul_assoc, ← pow_succ]

private lemma choose3_mul_pow_sub_three_mul (n : ℕ) (a : ℝ) :
    ((n.choose 3 : ℕ) : ℝ) * a ^ (n - 3) * a = ((n.choose 3 : ℕ) : ℝ) * a ^ (n - 2) := by
  rcases n with _ | _ | _ | m
  · norm_num [Nat.choose]
  · norm_num [Nat.choose]
  · norm_num [Nat.choose]
  · have h1 : m + 1 + 1 + 1 - 3 = m := by omega
    have h2 : m + 1 + 1 + 1 - 2 = m + 1 := by omega
    rw [h1, h2, mul_assoc, ← pow_succ]

private lemma nat_mul_pred_step (n : ℕ) :
    ((n * (n - 1) : ℕ) : ℝ) + 2 * (n : ℝ) = (((n + 1) * n : ℕ) : ℝ) := by
  cases n with
  | zero => simp
  | succ m =>
    have hnat : (m + 1) * m + 2 * (m + 1) = (m + 2) * (m + 1) := by ring
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    exact_mod_cast hnat

private lemma cjet3_foldl_norm_bounds (jets : ℕ → CJet3) {a0 a1 a2 a3 : ℝ}
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (hje0 : ∀ e < 13, ‖(jets e).c0‖ ≤ a0)
    (hje1 : ∀ e < 13, ‖(jets e).c1‖ ≤ a1)
    (hje2 : ∀ e < 13, ‖(jets e).c2‖ ≤ a2)
    (hje3 : ∀ e < 13, ‖(jets e).c3‖ ≤ a3) :
    ∀ (xs : List ℕ), (∀ e ∈ xs, e < 13) →
      let n := xs.length
      let P := xs.foldl (fun acc e => acc.mul (jets e)) CJet3.one
      ‖P.c0‖ ≤ a0 ^ n ∧
      ‖P.c1‖ ≤ (n : ℝ) * a0 ^ (n - 1) * a1 ∧
      ‖P.c2‖ ≤ (n : ℝ) * a0 ^ (n - 1) * a2 +
        ((n.choose 2 : ℕ) : ℝ) * a0 ^ (n - 2) * a1 ^ 2 ∧
      ‖P.c3‖ ≤ (n : ℝ) * a0 ^ (n - 1) * a3 +
        ((n * (n - 1) : ℕ) : ℝ) * a0 ^ (n - 2) * (a1 * a2) +
        ((n.choose 3 : ℕ) : ℝ) * a0 ^ (n - 3) * a1 ^ 3 := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil =>
    intro _
    simp [CJet3.one]
  | append_singleton ys e ih =>
    intro hlt
    obtain ⟨h0, h1, h2, h3⟩ := ih (fun y hy => hlt y (List.mem_append_left _ hy))
    have he : e < 13 := hlt e (List.mem_append_right _ List.mem_cons_self)
    set n := ys.length
    set P := ys.foldl (fun acc x => acc.mul (jets x)) CJet3.one
    have hlen : (ys ++ [e]).length = n + 1 := by simp [n]
    have hfold : (ys ++ [e]).foldl (fun acc x => acc.mul (jets x)) CJet3.one = P.mul (jets e) := by
      simp [P]
    dsimp only
    rw [hlen, hfold]
    have hn1 : n + 1 - 1 = n := by omega
    have hn2 : n + 1 - 2 = n - 1 := by omega
    have hn3 : n + 1 - 3 = n - 2 := by omega
    rw [hn1, hn2, hn3]
    have he0 := hje0 e he
    have he1 := hje1 e he
    have he2 := hje2 e he
    have he3 := hje3 e he
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ‖P.c0 * (jets e).c0‖ ≤ a0 ^ (n + 1)
      rw [norm_mul, pow_succ]
      exact mul_le_mul h0 he0 (norm_nonneg _) (pow_nonneg ha0 _)
    · show ‖P.c0 * (jets e).c1 + P.c1 * (jets e).c0‖ ≤ ((n + 1 : ℕ) : ℝ) * a0 ^ n * a1
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have t1 := mul_le_mul h0 he1 (norm_nonneg _) (pow_nonneg ha0 _)
      have t2 := mul_le_mul h1 he0 (norm_nonneg _) (by positivity)
      refine (add_le_add t1 t2).trans_eq ?_
      have hs1 := nat_mul_pow_sub_one_mul n a0
      push_cast
      calc a0 ^ n * a1 + (n : ℝ) * a0 ^ (n - 1) * a1 * a0
          = a0 ^ n * a1 + ((n : ℝ) * a0 ^ (n - 1) * a0) * a1 := by ring
        _ = a0 ^ n * a1 + ((n : ℝ) * a0 ^ n) * a1 := by rw [hs1]
        _ = ((n : ℝ) + 1) * a0 ^ n * a1 := by ring
    · show ‖P.c0 * (jets e).c2 + P.c1 * (jets e).c1 + P.c2 * (jets e).c0‖ ≤
        ((n + 1 : ℕ) : ℝ) * a0 ^ n * a2 + (((n + 1).choose 2 : ℕ) : ℝ) * a0 ^ (n - 1) * a1 ^ 2
      refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
      rw [norm_mul, norm_mul, norm_mul]
      have t1 := mul_le_mul h0 he2 (norm_nonneg _) (pow_nonneg ha0 _)
      have t2 := mul_le_mul h1 he1 (norm_nonneg _) (by positivity)
      have t3 := mul_le_mul h2 he0 (norm_nonneg _) (by positivity)
      refine (add_le_add (add_le_add t1 t2) t3).trans_eq ?_
      have hs1 := nat_mul_pow_sub_one_mul n a0
      have hs2 := choose2_mul_pow_sub_two_mul n a0
      have hch2 : (((n + 1).choose 2 : ℕ) : ℝ) = ((n.choose 2 : ℕ) : ℝ) + (n : ℝ) := by
        simp only [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]; ring
      rw [hch2]; push_cast
      calc a0 ^ n * a2 + (n : ℝ) * a0 ^ (n - 1) * a1 * a1 +
            ((n : ℝ) * a0 ^ (n - 1) * a2 + ((n.choose 2 : ℕ) : ℝ) * a0 ^ (n - 2) * a1 ^ 2) * a0
          = a0 ^ n * a2 + ((n : ℝ) * a0 ^ (n - 1) * a0) * a2 +
            (n : ℝ) * a0 ^ (n - 1) * a1 ^ 2 +
            (((n.choose 2 : ℕ) : ℝ) * a0 ^ (n - 2) * a0) * a1 ^ 2 := by ring
        _ = a0 ^ n * a2 + ((n : ℝ) * a0 ^ n) * a2 +
            (n : ℝ) * a0 ^ (n - 1) * a1 ^ 2 +
            (((n.choose 2 : ℕ) : ℝ) * a0 ^ (n - 1)) * a1 ^ 2 := by rw [hs1, hs2]
        _ = ((n : ℝ) + 1) * a0 ^ n * a2 +
            (((n.choose 2 : ℕ) : ℝ) + (n : ℝ)) * a0 ^ (n - 1) * a1 ^ 2 := by ring
    · show ‖P.c0 * (jets e).c3 + P.c1 * (jets e).c2 + P.c2 * (jets e).c1 + P.c3 * (jets e).c0‖ ≤
        ((n + 1 : ℕ) : ℝ) * a0 ^ n * a3 +
        (((n + 1) * n : ℕ) : ℝ) * a0 ^ (n - 1) * (a1 * a2) +
        (((n + 1).choose 3 : ℕ) : ℝ) * a0 ^ (n - 2) * a1 ^ 3
      refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul]
      have t1 := mul_le_mul h0 he3 (norm_nonneg _) (pow_nonneg ha0 _)
      have t2 := mul_le_mul h1 he2 (norm_nonneg _) (by positivity)
      have t3 := mul_le_mul h2 he1 (norm_nonneg _) (by positivity)
      have t4 := mul_le_mul h3 he0 (norm_nonneg _) (by positivity)
      refine (add_le_add (add_le_add (add_le_add t1 t2) t3) t4).trans_eq ?_
      have hs1 := nat_mul_pow_sub_one_mul n a0
      have hs2 := mul_pred_mul_pow_sub_two_mul n a0
      have hs3 := choose3_mul_pow_sub_three_mul n a0
      have hmp := nat_mul_pred_step n
      have hch3 : (((n + 1).choose 3 : ℕ) : ℝ) = ((n.choose 3 : ℕ) : ℝ) + ((n.choose 2 : ℕ) : ℝ) := by
        simp only [Nat.choose_succ_succ, Nat.cast_add]; ring
      rw [hch3, ← hmp, Nat.cast_add, Nat.cast_one]
      calc a0 ^ n * a3 + (n : ℝ) * a0 ^ (n - 1) * a1 * a2 +
            ((n : ℝ) * a0 ^ (n - 1) * a2 + ((n.choose 2 : ℕ) : ℝ) * a0 ^ (n - 2) * a1 ^ 2) * a1 +
            ((n : ℝ) * a0 ^ (n - 1) * a3 + ((n * (n - 1) : ℕ) : ℝ) * a0 ^ (n - 2) * (a1 * a2) +
              ((n.choose 3 : ℕ) : ℝ) * a0 ^ (n - 3) * a1 ^ 3) * a0
          = a0 ^ n * a3 + ((n : ℝ) * a0 ^ (n - 1) * a0) * a3 +
            2 * (n : ℝ) * a0 ^ (n - 1) * (a1 * a2) +
            (((n * (n - 1) : ℕ) : ℝ) * a0 ^ (n - 2) * a0) * (a1 * a2) +
            ((n.choose 2 : ℕ) : ℝ) * a0 ^ (n - 2) * a1 ^ 3 +
            (((n.choose 3 : ℕ) : ℝ) * a0 ^ (n - 3) * a0) * a1 ^ 3 := by ring
        _ = a0 ^ n * a3 + ((n : ℝ) * a0 ^ n) * a3 +
            2 * (n : ℝ) * a0 ^ (n - 1) * (a1 * a2) +
            (((n * (n - 1) : ℕ) : ℝ) * a0 ^ (n - 1)) * (a1 * a2) +
            ((n.choose 2 : ℕ) : ℝ) * a0 ^ (n - 2) * a1 ^ 3 +
            (((n.choose 3 : ℕ) : ℝ) * a0 ^ (n - 2)) * a1 ^ 3 := by rw [hs1, hs2, hs3]
        _ = ((n : ℝ) + 1) * a0 ^ n * a3 +
            (((n * (n - 1) : ℕ) : ℝ) + 2 * (n : ℝ)) * a0 ^ (n - 1) * (a1 * a2) +
            (((n.choose 3 : ℕ) : ℝ) + ((n.choose 2 : ℕ) : ℝ)) * a0 ^ (n - 2) * a1 ^ 3 := by ring

private lemma genPoly_norm_le_div_sc {w : ℕ → ℝ} {v sc : ℝ} {z : ℂ}
    (hz_le : ‖z‖ ≤ 1) (hz_ne : z ≠ 1) (h1z_pos : 0 < ‖(1 : ℂ) - z‖)
    (hsc_eq : sc = (10 : ℝ) ^ 3 * ‖(1 : ℂ) - z‖) (hsc_pos : 0 < sc) {e : ℕ}
    (htv : (10 : ℝ) ^ 3 * (|truncSeq 87234 w 0 * (trialCellMidpoint 0 : ℝ) ^ e| +
      |truncSeq 87234 w 87233 * (trialCellMidpoint 87233 : ℝ) ^ e| +
      ∑ j ∈ Finset.range 87233,
        |truncSeq 87234 w (j + 1) * (trialCellMidpoint (j + 1) : ℝ) ^ e -
          truncSeq 87234 w j * (trialCellMidpoint j : ℝ) ^ e|) ≤ v) :
    ‖genPoly 87234 (fun j => truncSeq 87234 w j * (trialCellMidpoint j : ℝ) ^ e) z‖ ≤ v / sc := by
  refine (genPoly_norm_le_tv_div (by omega : 1 ≤ 87234) _ hz_le hz_ne).trans ?_
  rw [div_le_div_iff₀ h1z_pos hsc_pos, hsc_eq]
  calc _ * ((10 : ℝ) ^ 3 * ‖(1 : ℂ) - z‖)
      = ((10 : ℝ) ^ 3 * _) * ‖(1 : ℂ) - z‖ := by ring
    _ ≤ v * ‖(1 : ℂ) - z‖ := mul_le_mul_of_nonneg_right htv h1z_pos.le

private lemma cjet3_mul_comm (a b : CJet3) : a.mul b = b.mul a := by
  cases a; cases b
  simp only [CJet3.mul, CJet3.mk.injEq]
  exact ⟨mul_comm _ _, by ring, by ring, by ring⟩

private lemma cjet3_replicate_foldl (jets : ℕ → CJet3) (k : ℕ) :
    (List.replicate k 0).foldl (fun acc e => acc.mul (jets e)) CJet3.one = (jets 0).pow k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      cjet3_mul_comm]
    rfl

theorem inner2_kind2_hhi_of_tv {K_oct K_freq E_G : ℕ}
    (hK_oct : 0 < K_oct) (hK1 : 1 ≤ K_freq) (hKH : K_freq ≤ 4 * K_oct) (hEG : 39 ≤ E_G)
    {σ prefVal : ℝ} (hpref_nn : 0 ≤ prefVal)
    {sigRadNum sigRadDen : ℤ} (hden : 0 < sigRadDen) (hsig_nn : 0 ≤ sigRadNum)
    (hσ_ge : 0 ≤ σ) (hσ_eq : σ = (sigRadNum : ℝ) / (sigRadDen : ℝ))
    {prefBox : IBox2} (hpref : prefBox.mem prefVal)
    {w0 w1 w2 w3 : ℕ → ℝ} {tv0 tv1 tv2 tv3 : IBox2}
    (htv_ok : 0 ≤ tv0.hi ∧ tv0.lo ≤ tv0.hi ∧ 0 ≤ tv1.hi ∧ tv1.lo ≤ tv1.hi ∧
      0 ≤ tv2.hi ∧ tv2.lo ≤ tv2.hi ∧ 0 ≤ tv3.hi ∧ tv3.lo ≤ tv3.hi)
    (hL1_ok : ∀ s₁ s₂ : Fin 11,
      (imatGet2 (inner2RadL1Mat sigRadNum sigRadDen) s₁ s₂).lo ≤
      (imatGet2 (inner2RadL1Mat sigRadNum sigRadDen) s₁ s₂).hi)
    (htv0 : ∀ e < 13, (10 : ℝ) ^ 3 * (|truncSeq 87234 w0 0 * (trialCellMidpoint 0 : ℝ) ^ e| +
      |truncSeq 87234 w0 87233 * (trialCellMidpoint 87233 : ℝ) ^ e| +
      ∑ j ∈ Finset.range 87233,
        |truncSeq 87234 w0 (j + 1) * (trialCellMidpoint (j + 1) : ℝ) ^ e -
          truncSeq 87234 w0 j * (trialCellMidpoint j : ℝ) ^ e|) ≤ (tv0.hi : ℝ) / (iScale2 : ℝ))
    (htv1 : ∀ e < 13, (10 : ℝ) ^ 3 * (|truncSeq 87234 w1 0 * (trialCellMidpoint 0 : ℝ) ^ e| +
      |truncSeq 87234 w1 87233 * (trialCellMidpoint 87233 : ℝ) ^ e| +
      ∑ j ∈ Finset.range 87233,
        |truncSeq 87234 w1 (j + 1) * (trialCellMidpoint (j + 1) : ℝ) ^ e -
          truncSeq 87234 w1 j * (trialCellMidpoint j : ℝ) ^ e|) ≤ (tv1.hi : ℝ) / (iScale2 : ℝ))
    (htv2 : ∀ e < 13, (10 : ℝ) ^ 3 * (|truncSeq 87234 w2 0 * (trialCellMidpoint 0 : ℝ) ^ e| +
      |truncSeq 87234 w2 87233 * (trialCellMidpoint 87233 : ℝ) ^ e| +
      ∑ j ∈ Finset.range 87233,
        |truncSeq 87234 w2 (j + 1) * (trialCellMidpoint (j + 1) : ℝ) ^ e -
          truncSeq 87234 w2 j * (trialCellMidpoint j : ℝ) ^ e|) ≤ (tv2.hi : ℝ) / (iScale2 : ℝ))
    (htv3 : ∀ e < 13, (10 : ℝ) ^ 3 * (|truncSeq 87234 w3 0 * (trialCellMidpoint 0 : ℝ) ^ e| +
      |truncSeq 87234 w3 87233 * (trialCellMidpoint 87233 : ℝ) ^ e| +
      ∑ j ∈ Finset.range 87233,
        |truncSeq 87234 w3 (j + 1) * (trialCellMidpoint (j + 1) : ℝ) ^ e -
          truncSeq 87234 w3 j * (trialCellMidpoint j : ℝ) ^ e|) ≤ (tv3.hi : ℝ) / (iScale2 : ℝ))
    {hiScaled : ℤ}
    (hhi_ok :
      let cTailBox := evalInner2Kind2CTail2 sigRadNum sigRadDen tv0 tv1 tv2 tv3
      let cTailBox78 := cTailBox.mulFast (IBox2.ofInt ((10 : ℤ) ^ (E_G - 39)))
      (abelTail39HiBox2Scaled K_oct K_freq sigRadNum sigRadDen prefBox cTailBox78).hi ≤ hiScaled) :
    2 * ∑ m ∈ Finset.Ico K_freq (4 * K_oct),
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            ((prefVal * Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) *
          genPoly (39 * 87234 + 1) (fun n => (10 : ℝ) ^ E_G *
            inner2Kind2Seq w0 w1 w2 w3 s₁ s₂ n)
            (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m)‖ +
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            ((prefVal * Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ (4 * K_oct)) *
          genPoly (39 * 87234 + 1) (fun n => (10 : ℝ) ^ E_G *
            inner2Kind2Seq w0 w1 w2 w3 s₁ s₂ n)
            (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ (4 * K_oct))‖ ≤
        (hiScaled : ℝ) / (iScale2 : ℝ) := by
  set v0 : ℝ := (tv0.hi : ℝ) / (iScale2 : ℝ)
  set v1 : ℝ := (tv1.hi : ℝ) / (iScale2 : ℝ)
  set v2 : ℝ := (tv2.hi : ℝ) / (iScale2 : ℝ)
  set v3 : ℝ := (tv3.hi : ℝ) / (iScale2 : ℝ)
  have hv0_nn : 0 ≤ v0 := div_nonneg (by exact_mod_cast htv_ok.1) iScale2_pos.le
  have hv1_nn : 0 ≤ v1 := div_nonneg (by exact_mod_cast htv_ok.2.2.1) iScale2_pos.le
  have hv2_nn : 0 ≤ v2 := div_nonneg (by exact_mod_cast htv_ok.2.2.2.2.1) iScale2_pos.le
  have hv3_nn : 0 ≤ v3 := div_nonneg (by exact_mod_cast htv_ok.2.2.2.2.2.2.1) iScale2_pos.le
  set blkVal : ℝ := (39 : ℝ) * (v0 ^ 38 * v3) + (1482 : ℝ) * (v0 ^ 37 * (v1 * v2)) +
    (9139 : ℝ) * (v0 ^ 36 * v1 ^ 3)
  have hblk_nn : 0 ≤ blkVal := by positivity
  set sumCoeff : Fin 11 → Fin 11 → ℝ := fun s₁ s₂ =>
    (expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)).foldl
      (fun acc p => acc + (p.1 : ℝ) * blkVal) 0
  set C_G : Fin 11 → Fin 11 → ℝ := fun s₁ s₂ =>
    ((10 : ℝ) ^ E_G / (10 : ℝ) ^ 117) * sumCoeff s₁ s₂
  set L1 := inner2RadL1Mat sigRadNum sigRadDen
  set C_tail : ℝ := ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
    (((imatGet2 L1 s₁ s₂).hi : ℝ) / (iScale2 : ℝ)) * C_G s₁ s₂
  have hCG_nn : ∀ s₁ s₂, 0 ≤ C_G s₁ s₂ := by
    intro s₁ s₂
    refine mul_nonneg (by positivity) ?_
    suffices ∀ (L : List (ℕ × List ℕ)) (a : ℝ), 0 ≤ a →
        0 ≤ L.foldl (fun acc p => acc + (p.1 : ℝ) * blkVal) a by exact this _ 0 le_rfl
    intro L; induction L with
    | nil => intro a ha; exact ha
    | cons p ps ih => intro a ha; exact ih _ (add_nonneg ha (mul_nonneg (Nat.cast_nonneg _) hblk_nn))
  refine inner2_abel_tail_39_sound hK_oct hK1 hKH hpref_nn hden hsig_nn _ C_G hCG_nn
    (fun m hm1 hm2 s₁ s₂ => ?_) (le_rfl (a := C_tail)) ?_
  · dsimp only
    set z : ℂ := Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m
    have hz_le : ‖z‖ ≤ 1 := by
      rw [norm_mul, norm_pow, rootOfUnity_norm, one_pow, mul_one,
        Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
      exact Real.exp_le_one_iff.mpr (by linarith [hσ_ge])
    have hz_ne : z ≠ 1 := exp_neg_mul_rootOfUnity_ne_one hK_oct (by omega) hm2 hσ_ge
    have h1z_pos : 0 < ‖(1 : ℂ) - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne.symm)
    set sc : ℝ := (10 : ℝ) ^ 3 * ‖(1 : ℂ) - z‖
    have hsc_pos : 0 < sc := by positivity
    have hsc39 : sc ^ 39 = (10 : ℝ) ^ 117 * ‖(1 : ℂ) - z‖ ^ 39 := by simp only [sc, mul_pow]; norm_num
    -- Bound each `e < 13` generating polynomial by `v_m / sc`:
    have hg0 : ∀ e < 13, ‖genPoly 87234 (fun j => truncSeq 87234 w0 j * (trialCellMidpoint j : ℝ) ^ e) z‖ ≤ v0 / sc :=
      fun e he => genPoly_norm_le_div_sc hz_le hz_ne h1z_pos rfl hsc_pos (htv0 e he)
    have hg1 : ∀ e < 13, ‖genPoly 87234 (fun j => truncSeq 87234 w1 j * (trialCellMidpoint j : ℝ) ^ e) z‖ ≤ v1 / sc :=
      fun e he => genPoly_norm_le_div_sc hz_le hz_ne h1z_pos rfl hsc_pos (htv1 e he)
    have hg2 : ∀ e < 13, ‖genPoly 87234 (fun j => truncSeq 87234 w2 j * (trialCellMidpoint j : ℝ) ^ e) z‖ ≤ v2 / sc :=
      fun e he => genPoly_norm_le_div_sc hz_le hz_ne h1z_pos rfl hsc_pos (htv2 e he)
    have hg3 : ∀ e < 13, ‖genPoly 87234 (fun j => truncSeq 87234 w3 j * (trialCellMidpoint j : ℝ) ^ e) z‖ ≤ v3 / sc :=
      fun e he => genPoly_norm_le_div_sc hz_le hz_ne h1z_pos rfl hsc_pos (htv3 e he)
    -- Every `evalCJet3Block 39 jets B` has norm `≤ blkVal / sc^39` by `jet3` product norm bound:
    set jets : ℕ → CJet3 := fun e =>
      ⟨genPoly 87234 (fun j => truncSeq 87234 w0 j * (trialCellMidpoint j : ℝ) ^ e) z,
       genPoly 87234 (fun j => truncSeq 87234 w1 j * (trialCellMidpoint j : ℝ) ^ e) z,
       genPoly 87234 (fun j => truncSeq 87234 w2 j * (trialCellMidpoint j : ℝ) ^ e) z,
       genPoly 87234 (fun j => truncSeq 87234 w3 j * (trialCellMidpoint j : ℝ) ^ e) z⟩
    have hjet_mul := cjet3_foldl_norm_bounds jets
      (div_nonneg hv0_nn hsc_pos.le) (div_nonneg hv1_nn hsc_pos.le)
      (div_nonneg hv2_nn hsc_pos.le) (div_nonneg hv3_nn hsc_pos.le)
      hg0 hg1 hg2 hg3
    -- Now rewrite `genPoly ... (10^E_G * inner2Kind2Seq ...)` via `evalCJet3Block_eq_genPoly`:
    have hscale : genPoly (39 * 87234 + 1) (fun n => (10 : ℝ) ^ E_G * inner2Kind2Seq w0 w1 w2 w3 s₁ s₂ n) z =
        (((10 : ℝ) ^ E_G : ℝ) : ℂ) *
          (expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)).foldl
            (fun acc p => acc + (p.1 : ℂ) * evalCJet3Block 39 jets p.2) 0 := by
      -- Pull `(10 : ℝ)^E_G` out and match `inner2Kind2Seq` definition:
      have hpull : genPoly (39 * 87234 + 1) (fun n => (10 : ℝ) ^ E_G * inner2Kind2Seq w0 w1 w2 w3 s₁ s₂ n) z =
          (((10 : ℝ) ^ E_G : ℝ) : ℂ) * genPoly (39 * 87234 + 1) (inner2Kind2Seq w0 w1 w2 w3 s₁ s₂) z := by
        unfold genPoly; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => by push_cast; ring)
      rw [hpull]; refine congrArg ((((10 : ℝ) ^ E_G : ℝ) : ℂ) * ·) ?_
      -- `genPoly (39 * 87234 + 1) (inner2Kind2Seq ...)` equals the `expandSignatureNat` foldl of `evalCJet3Block`
      unfold inner2Kind2Seq
      have hfold_gen : ∀ (L : List (ℕ × List ℕ)),
          (∀ p ∈ L, p.2.length ≤ 39) →
          genPoly (39 * 87234 + 1) (fun n => (L.map (fun p => (p.1 : ℝ) *
            (seqJet3Block 39 87234 w0 w1 w2 w3 p.2).2.2.2 n)).sum) z =
          L.foldl (fun acc p => acc + (p.1 : ℂ) * evalCJet3Block 39 jets p.2) 0 := by
        intro L hL
        suffices ∀ (accF : ℕ → ℝ) (accC : ℂ), genPoly (39 * 87234 + 1) accF z = accC →
            genPoly (39 * 87234 + 1) (fun n => accF n + (L.map (fun p => (p.1 : ℝ) *
              (seqJet3Block 39 87234 w0 w1 w2 w3 p.2).2.2.2 n)).sum) z =
            L.foldl (fun acc p => acc + (p.1 : ℂ) * evalCJet3Block 39 jets p.2) accC by
          simpa using this (fun _ => 0) 0 (by simp [genPoly])
        induction L with
        | nil => intro accF accC hacc; simpa using hacc
        | cons p ps ih =>
            intro accF accC hacc
            simp only [List.map_cons, List.sum_cons, List.foldl_cons]
            have hadd_fn : (fun n => accF n + ((p.1 : ℝ) * (seqJet3Block 39 87234 w0 w1 w2 w3 p.2).2.2.2 n +
                (ps.map (fun q => (q.1 : ℝ) * (seqJet3Block 39 87234 w0 w1 w2 w3 q.2).2.2.2 n)).sum)) =
                (fun n => (accF n + (p.1 : ℝ) * (seqJet3Block 39 87234 w0 w1 w2 w3 p.2).2.2.2 n) +
                (ps.map (fun q => (q.1 : ℝ) * (seqJet3Block 39 87234 w0 w1 w2 w3 q.2).2.2.2 n)).sum) := by
              ext n; ring
            rw [hadd_fn]
            refine ih (fun q hq => hL q (List.mem_cons_of_mem p hq)) _ _ ?_
            have hp_eq := evalCJet3Block_eq_genPoly (d := 39) (N := 87234) w0 w1 w2 w3 p.2
              (hL p List.mem_cons_self) z
            unfold genPoly at hacc hp_eq ⊢
            simp_rw [Complex.ofReal_add, add_mul, Finset.sum_add_distrib, Complex.ofReal_mul,
              Complex.ofReal_natCast, mul_assoc, ← Finset.mul_sum]
            rw [hacc, ← hp_eq]; rfl
      exact hfold_gen _ (fun p hp => (expandSignatureNat_all_ok s₁ s₂ p hp).1)
    rw [hscale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hblk_norm : ∀ p ∈ expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂),
        ‖evalCJet3Block 39 jets p.2‖ ≤ blkVal / sc ^ 39 := by
      intro p hp
      obtain ⟨hlen, hlt⟩ := expandSignatureNat_all_ok s₁ s₂ p hp
      set xs := List.replicate (39 - p.2.length) 0 ++ p.2
      have hxs_len : xs.length = 39 := by simp [xs]; omega
      have hxs_lt : ∀ e ∈ xs, e < 13 := by
        intro e he; simp only [xs, List.mem_append, List.mem_replicate] at he
        rcases he with ⟨_, rfl⟩ | h2
        · omega
        · exact hlt e h2
      have heq_blk : evalCJet3Block 39 jets p.2 = (xs.foldl (fun acc e => acc.mul (jets e)) CJet3.one).c3 := by
        unfold evalCJet3Block; simp only [xs, List.foldl_append]
        rw [cjet3_replicate_foldl]
      rw [heq_blk]
      have h3 := (hjet_mul xs hxs_lt).2.2.2
      rw [hxs_len] at h3
      refine h3.trans_eq ?_
      have hch39_n : (39 : ℕ).choose 3 = 9139 := by decide
      have hch39 : ((39 : ℕ).choose 3 : ℝ) = 9139 := by exact_mod_cast hch39_n
      have h3938_n : 39 * (39 - 1) = 1482 := by decide
      have h3938 : ((39 * (39 - 1) : ℕ) : ℝ) = 1482 := by exact_mod_cast h3938_n
      rw [hch39, h3938]
      simp only [blkVal, Nat.reduceSub]; field_simp [hsc_pos.ne']; ring
    have hfold_norm : ‖(expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)).foldl
        (fun acc p => acc + (p.1 : ℂ) * evalCJet3Block 39 jets p.2) 0‖ ≤ sumCoeff s₁ s₂ / sc ^ 39 := by
      suffices ∀ (L : List (ℕ × List ℕ)) (accC : ℂ) (accR : ℝ),
          (∀ p ∈ L, p ∈ expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)) →
          ‖accC‖ ≤ accR / sc ^ 39 →
          ‖L.foldl (fun acc p => acc + (p.1 : ℂ) * evalCJet3Block 39 jets p.2) accC‖ ≤
            (L.foldl (fun acc p => acc + (p.1 : ℝ) * blkVal) accR) / sc ^ 39 by
        exact this _ 0 0 (fun _ hp => hp) (by simp)
      intro L accC accR hL hacc
      induction L generalizing accC accR with
      | nil => exact hacc
      | cons p ps ih =>
          refine ih _ _ (fun q hq => hL q (List.mem_cons_of_mem p hq)) ?_
          have h1 := hblk_norm p (hL p List.mem_cons_self)
          have h2 : ‖accC + (p.1 : ℂ) * evalCJet3Block 39 jets p.2‖ ≤
              accR / sc ^ 39 + (p.1 : ℝ) * (blkVal / sc ^ 39) :=
            (norm_add_le _ _).trans (add_le_add hacc
              (by rw [norm_mul, Complex.norm_natCast]; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)))
          exact h2.trans_eq (by ring)
    refine (mul_le_mul_of_nonneg_left hfold_norm (by positivity)).trans_eq ?_
    simp only [C_G, hsc39]; ring
  · -- Tail check via `abelTail39_le_of_hi_scaled`:
    rw [hσ_eq]
    have hblk_mem : (evalJet3TVBlock2 39 tv0 tv1 tv2 tv3).mem blkVal := by
      unfold evalJet3TVBlock2
      have h0 : tv0.mem v0 := IBox2.mem_hi_div htv_ok.2.1
      have h1 : tv1.mem v1 := IBox2.mem_hi_div htv_ok.2.2.2.1
      have h2 : tv2.mem v2 := IBox2.mem_hi_div htv_ok.2.2.2.2.2.1
      have h3 : tv3.mem v3 := IBox2.mem_hi_div htv_ok.2.2.2.2.2.2.2
      have hc1 : (IBox2.ofInt (39 : ℤ)).mem (39 : ℝ) := by simpa using IBox2.mem_ofInt 39
      have hc2 : (IBox2.ofInt ((39 * 38 : ℕ) : ℤ)).mem (1482 : ℝ) := by
        simpa using IBox2.mem_ofInt 1482
      have hc3 : (IBox2.ofInt ((39 * 38 * 37 / 6 : ℕ) : ℤ)).mem (9139 : ℝ) := by
        simpa using IBox2.mem_ofInt 9139
      exact IBox2.mem_add
        (IBox2.mem_add
          (IBox2.mem_mulFast hc1 (IBox2.mem_mulFast (IBox2.mem_pow h0 38) h3))
          (IBox2.mem_mulFast hc2 (IBox2.mem_mulFast (IBox2.mem_pow h0 37) (IBox2.mem_mulFast h1 h2))))
        (IBox2.mem_mulFast hc3 (IBox2.mem_mulFast (IBox2.mem_pow h0 36) (IBox2.mem_pow h1 3)))
    have hct117 : (evalInner2Kind2CTail2 sigRadNum sigRadDen tv0 tv1 tv2 tv3).mem
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (((imatGet2 L1 s₁ s₂).hi : ℝ) / (iScale2 : ℝ)) * sumCoeff s₁ s₂) := by
      unfold evalInner2Kind2CTail2
      refine foldl_fin11_sum_mem_ibox2 _ _ (fun s₁ s₂ => ?_)
      refine IBox2.mem_mulFast (IBox2.mem_hi_div (hL1_ok s₁ s₂)) ?_
      unfold evalInner2Kind2TVEntry2 sumCoeff
      suffices ∀ (L : List (ℕ × List ℕ)) (accB : IBox2) (accR : ℝ), accB.mem accR →
          (L.foldl (fun acc p => acc.add ((IBox2.ofInt (p.1 : ℤ)).mulFast
            (evalJet3TVBlock2 39 tv0 tv1 tv2 tv3))) accB).mem
          (L.foldl (fun acc p => acc + (p.1 : ℝ) * blkVal) accR) by
        exact this _ (IBox2.ofInt 0) 0 (by simpa using IBox2.mem_ofInt 0)
      intro L; induction L with
      | nil => intro accB accR hacc; exact hacc
      | cons p ps ih =>
          intro accB accR hacc
          exact ih _ _ (IBox2.mem_add hacc (IBox2.mem_mulFast (by simpa using IBox2.mem_ofInt (p.1 : ℤ)) hblk_mem))
    have hint10 : (IBox2.ofInt ((10 : ℤ) ^ (E_G - 39))).mem ((10 : ℝ) ^ (E_G - 39)) := by
      simpa using IBox2.mem_ofInt ((10 : ℤ) ^ (E_G - 39))
    have hct_mem : ((evalInner2Kind2CTail2 sigRadNum sigRadDen tv0 tv1 tv2 tv3).mulFast
        (IBox2.ofInt ((10 : ℤ) ^ (E_G - 39)))).mem ((10 : ℝ) ^ 78 * C_tail) := by
      have hmul := IBox2.mem_mulFast hct117 hint10
      have heq : (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (((imatGet2 L1 s₁ s₂).hi : ℝ) / (iScale2 : ℝ)) * sumCoeff s₁ s₂) * (10 : ℝ) ^ (E_G - 39) =
          (10 : ℝ) ^ 78 * C_tail := by
        simp only [C_tail, C_G, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₂ _ => ?_))
        have hpow : (10 : ℝ) ^ (E_G - 39) * (10 : ℝ) ^ 39 = (10 : ℝ) ^ E_G := by
          rw [← pow_add, Nat.sub_add_cancel hEG]
        field_simp [pow_ne_zero _ (by norm_num : (10 : ℝ) ≠ 0)]
        rw [← hpow]; ring
      rwa [heq] at hmul
    exact abelTail39_le_of_hi_scaled hK1 hden hpref hct_mem hhi_ok

end AbelTVSoundness

end PrimeGap186
