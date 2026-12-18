import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2J56Bridge
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCapFast

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set PrimeGap186PhysicalIntegralBounds

namespace PrimeGap186

section Kind01AbelHhi

/-- Helper: `genPoly (39 * 87234 + 1)` of a linear combination over `expandSignature 39`
of `oneMarkedBlockConv 39` terms equals the `expandSignatureNat` foldl. -/
private lemma genPoly_kind0_eq_foldl (f0 f1 : ℕ → ℝ) (s₁ s₂ : Fin 11) (z : ℂ) :
    genPoly (39 * 87234 + 1) (fun r =>
      ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
        p.1 * oneMarkedBlockConv 39 (truncSeq 87234 f0) (truncSeq 87234 f1) p.2 r)).sum) z =
    (expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)).foldl
      (fun acc p => acc + (p.1 : ℂ) *
        genPoly (39 * 87234 + 1)
          (oneMarkedBlockConv 39 (truncSeq 87234 f0) (truncSeq 87234 f1) p.2) z) 0 := by
  have hsum_eq : ∀ r, ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
      p.1 * oneMarkedBlockConv 39 (truncSeq 87234 f0) (truncSeq 87234 f1) p.2 r)).sum =
      ((expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
        (p.1 : ℝ) * oneMarkedBlockConv 39 (truncSeq 87234 f0) (truncSeq 87234 f1) p.2 r)).sum := by
    intro r
    rw [expandSignature_eq_map_nat]
    simp [List.map_map]; rfl
  simp_rw [hsum_eq]
  suffices ∀ (L : List (ℕ × List ℕ)) (accF : ℕ → ℝ) (accC : ℂ),
      genPoly (39 * 87234 + 1) accF z = accC →
      genPoly (39 * 87234 + 1) (fun r => accF r + (L.map (fun p =>
        (p.1 : ℝ) * oneMarkedBlockConv 39 (truncSeq 87234 f0) (truncSeq 87234 f1) p.2 r)).sum) z =
      L.foldl (fun acc p => acc + (p.1 : ℂ) *
        genPoly (39 * 87234 + 1)
          (oneMarkedBlockConv 39 (truncSeq 87234 f0) (truncSeq 87234 f1) p.2) z) accC by
    simpa using this _ (fun _ => 0) 0 (by simp [genPoly])
  intro L
  induction L with
  | nil => intro accF accC hacc; simpa using hacc
  | cons p ps ih =>
      intro accF accC hacc
      simp only [List.map_cons, List.sum_cons, List.foldl_cons]
      have hrew : (fun r => accF r + ((p.1 : ℝ) * oneMarkedBlockConv 39 (truncSeq 87234 f0) (truncSeq 87234 f1) p.2 r +
          (ps.map (fun q => (q.1 : ℝ) * oneMarkedBlockConv 39 (truncSeq 87234 f0) (truncSeq 87234 f1) q.2 r)).sum)) =
          (fun r => (accF r + (p.1 : ℝ) * oneMarkedBlockConv 39 (truncSeq 87234 f0) (truncSeq 87234 f1) p.2 r) +
          (ps.map (fun q => (q.1 : ℝ) * oneMarkedBlockConv 39 (truncSeq 87234 f0) (truncSeq 87234 f1) q.2 r)).sum) := by
        ext r; ring
      rw [hrew]
      refine ih _ _ ?_
      unfold genPoly at hacc ⊢
      simp_rw [Complex.ofReal_add, add_mul, Finset.sum_add_distrib, Complex.ofReal_mul,
        Complex.ofReal_natCast, mul_assoc, ← Finset.mul_sum]
      rw [hacc]

private lemma ibox2_list_foldl_mem {α : Type} (xs : List α) (gB : α → IBox2) (gR : α → ℝ)
    (hg : ∀ x ∈ xs, (gB x).mem (gR x)) :
    ∀ (accB : IBox2) (accR : ℝ), accB.mem accR →
      (xs.foldl (fun a x => a.add (gB x)) accB).mem (accR + (xs.map gR).sum) := by
  induction xs with
  | nil => intro accB accR h; simpa using h
  | cons x rest ih =>
      intro accB accR h; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hs := ih (fun y hy => hg y (List.mem_cons_of_mem x hy)) _ _ (IBox2.mem_add h (hg x List.mem_cons_self))
      have heq : accR + gR x + (rest.map gR).sum = accR + (gR x + (rest.map gR).sum) := by ring
      rwa [heq] at hs

private lemma ibox2_fin11_foldl_mem (fB : Fin 11 → Fin 11 → IBox2) (fR : Fin 11 → Fin 11 → ℝ)
    (hf : ∀ s₁ s₂, (fB s₁ s₂).mem (fR s₁ s₂)) :
    ((List.finRange 11).foldl (fun acc1 s₁ =>
      (List.finRange 11).foldl (fun acc2 s₂ => acc2.add (fB s₁ s₂)) acc1)
      (IBox2.ofInt 0)).mem (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, fR s₁ s₂) := by
  have hout : ∀ (xs : List (Fin 11)) (accB : IBox2) (accR : ℝ), accB.mem accR →
      (xs.foldl (fun acc1 s₁ => (List.finRange 11).foldl (fun acc2 s₂ => acc2.add (fB s₁ s₂)) acc1)
        accB).mem (accR + (xs.map (fun s₁ => ∑ s₂ : Fin 11, fR s₁ s₂)).sum) := by
    intro xs; induction xs with
    | nil => intro accB accR h; simpa using h
    | cons s₁ rest ih =>
        intro accB accR h; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have hin := ibox2_list_foldl_mem (List.finRange 11) (fB s₁) (fR s₁) (fun s₂ _ => hf s₁ s₂) accB accR h
        rw [← Fin.sum_univ_def] at hin
        have hs := ih _ _ hin
        have heq : accR + (∑ s₂ : Fin 11, fR s₁ s₂) + (rest.map (fun s => ∑ s₂ : Fin 11, fR s s₂)).sum =
            accR + ((∑ s₂ : Fin 11, fR s₁ s₂) + (rest.map (fun s => ∑ s₂ : Fin 11, fR s s₂)).sum) := by ring
        rwa [heq] at hs
  have h0 := hout (List.finRange 11) (IBox2.ofInt 0) 0 (by simpa using IBox2.mem_ofInt 0)
  rw [zero_add, ← Fin.sum_univ_def] at h0; exact h0

private lemma cjet11_foldl_norm_le (jets : ℕ → CJet11) {a0 a1 a2 a3 : ℝ}
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (hg00 : ∀ e < 13, ‖(jets e).c0‖ ≤ a0)
    (hg10 : ∀ e < 13, ‖(jets e).c1‖ ≤ a1)
    (hg01 : ∀ e < 13, ‖(jets e).c2‖ ≤ a2)
    (hg11 : ∀ e < 13, ‖(jets e).c12‖ ≤ a3) :
    ∀ (k : ℕ) (xs : List ℕ), (∀ e ∈ xs, e < 13) → xs.length = k →
      let P := xs.foldl (fun acc e => acc.mul (jets e)) CJet11.one
      ‖P.c0‖ ≤ a0 ^ k ∧
      ‖P.c1‖ ≤ (k : ℝ) * a0 ^ (k - 1) * a1 ∧
      ‖P.c2‖ ≤ (k : ℝ) * a0 ^ (k - 1) * a2 ∧
      ‖P.c12‖ ≤ (k : ℝ) * a0 ^ (k - 1) * a3 +
        ((k * (k - 1) : ℕ) : ℝ) * a0 ^ (k - 2) * (a1 * a2) := by
  intro k xs
  induction xs using List.reverseRecOn generalizing k with
  | nil => intro _ hk; subst hk; simp [CJet11.one]
  | append_singleton ys e ih =>
      intro hlt hk
      have hyl : ys.length = k - 1 := by simp at hk; omega
      have hk1 : 1 ≤ k := by simp at hk; omega
      obtain ⟨h0, h1, h2, h3⟩ := ih (k - 1) (fun y hy => hlt y (List.mem_append_left _ hy)) hyl
      have he : e < 13 := hlt e (List.mem_append_right _ List.mem_cons_self)
      set P := ys.foldl (fun acc x => acc.mul (jets x)) CJet11.one
      have hfold : (ys ++ [e]).foldl (fun acc x => acc.mul (jets x)) CJet11.one = P.mul (jets e) := by simp [P]
      rw [hfold]
      refine ⟨?_, ?_, ?_, ?_⟩
      · show ‖P.c0 * (jets e).c0‖ ≤ a0 ^ k
        rw [norm_mul, show k = (k - 1) + 1 by omega, pow_succ]
        exact mul_le_mul h0 (hg00 e he) (norm_nonneg _) (pow_nonneg ha0 _)
      · show ‖P.c0 * (jets e).c1 + P.c1 * (jets e).c0‖ ≤ (k : ℝ) * a0 ^ (k - 1) * a1
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
        have t1 := mul_le_mul h0 (hg10 e he) (norm_nonneg _) (pow_nonneg ha0 _)
        have t2 : ‖P.c1‖ * ‖(jets e).c0‖ ≤ ((k - 1 : ℕ) : ℝ) * a0 ^ (k - 1) * a1 := by
          have hm := mul_le_mul h1 (hg00 e he) (norm_nonneg _) (by positivity)
          cases k with | zero => omega | succ m =>
            cases m with
            | zero => simp at h1 ⊢; simp [h1]
            | succ m' =>
                have : a0 ^ m' * a0 = a0 ^ (m' + 1) := by rw [← pow_succ]
                simp only [Nat.add_sub_cancel] at hm ⊢
                exact hm.trans_eq (by rw [← this]; ring)
        have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by rw [Nat.cast_sub hk1]; ring
        exact (add_le_add t1 t2).trans_eq (by rw [← hcast]; ring)
      · show ‖P.c0 * (jets e).c2 + P.c2 * (jets e).c0‖ ≤ (k : ℝ) * a0 ^ (k - 1) * a2
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
        have t1 := mul_le_mul h0 (hg01 e he) (norm_nonneg _) (pow_nonneg ha0 _)
        have t2 : ‖P.c2‖ * ‖(jets e).c0‖ ≤ ((k - 1 : ℕ) : ℝ) * a0 ^ (k - 1) * a2 := by
          have hm := mul_le_mul h2 (hg00 e he) (norm_nonneg _) (by positivity)
          cases k with | zero => omega | succ m =>
            cases m with
            | zero => simp at h2 ⊢; simp [h2]
            | succ m' =>
                have : a0 ^ m' * a0 = a0 ^ (m' + 1) := by rw [← pow_succ]
                simp only [Nat.add_sub_cancel] at hm ⊢
                exact hm.trans_eq (by rw [← this]; ring)
        have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by rw [Nat.cast_sub hk1]; ring
        exact (add_le_add t1 t2).trans_eq (by rw [← hcast]; ring)
      · show ‖P.c0 * (jets e).c12 + P.c1 * (jets e).c2 + P.c2 * (jets e).c1 + P.c12 * (jets e).c0‖ ≤
          (k : ℝ) * a0 ^ (k - 1) * a3 + ((k * (k - 1) : ℕ) : ℝ) * a0 ^ (k - 2) * (a1 * a2)
        refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans ?_
        rw [norm_mul, norm_mul, norm_mul, norm_mul]
        have t1 := mul_le_mul h0 (hg11 e he) (norm_nonneg _) (pow_nonneg ha0 _)
        have t2 : ‖P.c1‖ * ‖(jets e).c2‖ ≤ ((k - 1 : ℕ) : ℝ) * a0 ^ (k - 2) * (a1 * a2) := by
          have hm := mul_le_mul h1 (hg01 e he) (norm_nonneg _) (by positivity)
          have : k - 1 - 1 = k - 2 := by omega
          rw [this] at hm; exact hm.trans_eq (by ring)
        have t3 : ‖P.c2‖ * ‖(jets e).c1‖ ≤ ((k - 1 : ℕ) : ℝ) * a0 ^ (k - 2) * (a1 * a2) := by
          have hm := mul_le_mul h2 (hg10 e he) (norm_nonneg _) (by positivity)
          have : k - 1 - 1 = k - 2 := by omega
          rw [this] at hm; exact hm.trans_eq (by ring)
        have t4 : ‖P.c12‖ * ‖(jets e).c0‖ ≤
            ((k - 1 : ℕ) : ℝ) * a0 ^ (k - 1) * a3 +
            (((k - 1) * (k - 2) : ℕ) : ℝ) * a0 ^ (k - 2) * (a1 * a2) := by
          have hm := mul_le_mul h3 (hg00 e he) (norm_nonneg _) (by positivity)
          cases k with | zero => omega | succ m =>
            cases m with
            | zero => simp at h3 ⊢; simp [h3]
            | succ m1 =>
                cases m1 with
                | zero => simp at hm ⊢; exact hm.trans_eq (by ring)
                | succ m2 =>
                    have hp1 : a0 ^ (m2 + 1) * a0 = a0 ^ (m2 + 2) := by rw [← pow_succ]
                    have hp2 : a0 ^ m2 * a0 = a0 ^ (m2 + 1) := by rw [← pow_succ]
                    have hs1 : m2 + 3 - 1 = m2 + 2 := by omega
                    have hs2 : m2 + 3 - 2 = m2 + 1 := by omega
                    have hs3 : m2 + 2 - 1 = m2 + 1 := by omega
                    have hs4 : m2 + 2 - 2 = m2 := by omega
                    simp only [hs1, hs2, hs3, hs4] at hm ⊢
                    exact hm.trans_eq (by rw [add_mul, ← hp1, ← hp2]; ring)
        have hcast1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by rw [Nat.cast_sub hk1]; ring
        have hcast2 : (((k - 1) * (k - 2) : ℕ) : ℝ) + 2 * ((k - 1 : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by
          cases k with | zero => omega | succ m =>
            cases m with | zero => simp | succ m' =>
              have hs1 : m' + 2 - 1 = m' + 1 := by omega
              have hs2 : m' + 2 - 2 = m' := by omega
              simp only [hs1, hs2, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring
        calc ‖P.c0‖ * ‖(jets e).c12‖ + ‖P.c1‖ * ‖(jets e).c2‖ + ‖P.c2‖ * ‖(jets e).c1‖ + ‖P.c12‖ * ‖(jets e).c0‖
            ≤ a0 ^ (k - 1) * a3 + ((k - 1 : ℕ) : ℝ) * a0 ^ (k - 2) * (a1 * a2) +
              ((k - 1 : ℕ) : ℝ) * a0 ^ (k - 2) * (a1 * a2) +
              (((k - 1 : ℕ) : ℝ) * a0 ^ (k - 1) * a3 + (((k - 1) * (k - 2) : ℕ) : ℝ) * a0 ^ (k - 2) * (a1 * a2)) := by linarith
          _ = (((k - 1 : ℕ) : ℝ) + 1) * a0 ^ (k - 1) * a3 +
              ((((k - 1) * (k - 2) : ℕ) : ℝ) + 2 * ((k - 1 : ℕ) : ℝ)) * a0 ^ (k - 2) * (a1 * a2) := by ring
          _ = (k : ℝ) * a0 ^ (k - 1) * a3 + ((k * (k - 1) : ℕ) : ℝ) * a0 ^ (k - 2) * (a1 * a2) := by rw [hcast1, hcast2]

/-- Uniform-TV `kind = 0` (`j = 0..4`) `hhi` certifier: from two `10^3`-scaled scalar TV bounds
`tv0, tv1` valid across all `e < 13`, discharges `hhi` of `certify_inner2_kind0_row_scaled`
via `inner2_abel_tail_39_sound` and `abelTail39_le_of_hi_scaled`. -/
theorem inner2_kind0_hhi_of_tv {K_oct K_freq E_G : ℕ}
    (hK_oct : 0 < K_oct) (hK1 : 1 ≤ K_freq) (hKH : K_freq ≤ 4 * K_oct) (hEG : E_G ≤ 39)
    {σ prefVal : ℝ} (hpref_nn : 0 ≤ prefVal)
    {sigRadNum sigRadDen : ℤ} (hden : 0 < sigRadDen) (hsig_nn : 0 ≤ sigRadNum)
    (hσ_ge : 0 ≤ σ) {sigNum sigDen : ℤ} (hsden : 0 < sigDen)
    (hσ_eq : σ = (sigNum : ℝ) / (sigDen : ℝ))
    {prefBox : IBox2} (hpref : prefBox.mem prefVal)
    {f0 f1 : ℕ → ℝ} {tv0 tv1 : IBox2}
    (htv_ok : 0 ≤ tv0.hi ∧ tv0.lo ≤ tv0.hi ∧ 0 ≤ tv1.hi ∧ tv1.lo ≤ tv1.hi)
    (hL1_ok : ∀ s₁ s₂ : Fin 11,
      (imatGet2 (inner2RadL1Mat sigRadNum sigRadDen) s₁ s₂).lo ≤
      (imatGet2 (inner2RadL1Mat sigRadNum sigRadDen) s₁ s₂).hi)
    (htv0 : ∀ e < 13, (10 : ℝ) ^ 3 * (|truncSeq 87234 f0 0 * (trialCellMidpoint 0 : ℝ) ^ e| +
      |truncSeq 87234 f0 87233 * (trialCellMidpoint 87233 : ℝ) ^ e| +
      ∑ j ∈ Finset.range 87233,
        |truncSeq 87234 f0 (j + 1) * (trialCellMidpoint (j + 1) : ℝ) ^ e -
          truncSeq 87234 f0 j * (trialCellMidpoint j : ℝ) ^ e|) ≤ (tv0.hi : ℝ) / (iScale2 : ℝ))
    (htv1 : ∀ e < 13, (10 : ℝ) ^ 3 * (|truncSeq 87234 f1 0 * (trialCellMidpoint 0 : ℝ) ^ e| +
      |truncSeq 87234 f1 87233 * (trialCellMidpoint 87233 : ℝ) ^ e| +
      ∑ j ∈ Finset.range 87233,
        |truncSeq 87234 f1 (j + 1) * (trialCellMidpoint (j + 1) : ℝ) ^ e -
          truncSeq 87234 f1 j * (trialCellMidpoint j : ℝ) ^ e|) ≤ (tv1.hi : ℝ) / (iScale2 : ℝ))
    {hiScaled : ℤ}
    (hhi_ok :
      let blkTV := ((IBox2.ofInt 39).mulFast (tv0.pow 38)).mulFast tv1
      let cTailBox :=
        let L1 := inner2RadL1Mat sigRadNum sigRadDen
        (List.finRange 11).foldl (fun acc1 s₁ =>
          (List.finRange 11).foldl (fun acc2 s₂ =>
            let coeff := (expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)).foldl
              (fun a p => a + p.1) (0 : ℕ)
            acc2.add ((imatGet2 L1 s₁ s₂).mulFast ((IBox2.ofInt (coeff : ℤ)).mulFast blkTV)))
            acc1) (IBox2.ofInt 0)
      let cTailBox78 := cTailBox.mulFast (IBox2.ofRat 1 ((10 : ℤ) ^ (39 - E_G)))
      (abelTail39HiBox2Scaled K_oct K_freq sigNum sigDen prefBox cTailBox78).hi ≤ hiScaled) :
    2 * ∑ m ∈ Finset.Ico K_freq (4 * K_oct),
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            ((prefVal * Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) *
          genPoly (39 * 87234 + 1) (fun r => (10 : ℝ) ^ E_G *
            ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
              p.1 * oneMarkedBlockConv 39 (truncSeq 87234 f0) (truncSeq 87234 f1) p.2 r)).sum)
            (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m)‖ +
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            ((prefVal * Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ (4 * K_oct)) *
          genPoly (39 * 87234 + 1) (fun r => (10 : ℝ) ^ E_G *
            ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
              p.1 * oneMarkedBlockConv 39 (truncSeq 87234 f0) (truncSeq 87234 f1) p.2 r)).sum)
            (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ (4 * K_oct))‖ ≤
        (hiScaled : ℝ) / (iScale2 : ℝ) := by
  set v0 : ℝ := (tv0.hi : ℝ) / (iScale2 : ℝ)
  set v1 : ℝ := (tv1.hi : ℝ) / (iScale2 : ℝ)
  have hv0_nn : 0 ≤ v0 := div_nonneg (by exact_mod_cast htv_ok.1) iScale2_pos.le
  have hv1_nn : 0 ≤ v1 := div_nonneg (by exact_mod_cast htv_ok.2.2.1) iScale2_pos.le
  set blkVal : ℝ := (39 : ℝ) * v0 ^ 38 * v1
  have hblk_nn : 0 ≤ blkVal := by positivity
  set coeffNat : Fin 11 → Fin 11 → ℕ := fun s₁ s₂ =>
    (expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)).foldl (fun a p => a + p.1) (0 : ℕ)
  set C_G : Fin 11 → Fin 11 → ℝ := fun s₁ s₂ =>
    ((10 : ℝ) ^ E_G / (10 : ℝ) ^ 117) * ((coeffNat s₁ s₂ : ℝ) * blkVal)
  set L1 := inner2RadL1Mat sigRadNum sigRadDen
  set C_tail : ℝ := ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
    (((imatGet2 L1 s₁ s₂).hi : ℝ) / (iScale2 : ℝ)) * C_G s₁ s₂
  have hCG_nn : ∀ s₁ s₂, 0 ≤ C_G s₁ s₂ := fun s₁ s₂ => by positivity
  refine inner2_abel_tail_39_sound hK_oct hK1 hKH hpref_nn hden hsig_nn _ C_G hCG_nn
    (fun m hm1 hm2 s₁ s₂ => ?_) (le_rfl (a := C_tail)) ?_
  · set z : ℂ := Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m
    have hz_le : ‖z‖ ≤ 1 := by
      simp only [z, norm_mul, norm_pow, rootOfUnity_norm, one_pow, mul_one,
        Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
      exact Real.exp_le_one_iff.mpr (by linarith)
    have hz_ne : z ≠ 1 := exp_neg_mul_rootOfUnity_ne_one hK_oct (by omega) hm2 hσ_ge
    have h1z_pos : 0 < ‖(1 : ℂ) - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne.symm)
    set sc : ℝ := (10 : ℝ) ^ 3 * ‖(1 : ℂ) - z‖
    have hsc_pos : 0 < sc := by positivity
    have hsc39 : sc ^ 39 = (10 : ℝ) ^ 117 * ‖(1 : ℂ) - z‖ ^ 39 := by simp only [sc, mul_pow]; norm_num
    have hg0 : ∀ e < 13, ‖genPoly 87234 (fun j => truncSeq 87234 f0 j * (trialCellMidpoint j : ℝ) ^ e) z‖ ≤ v0 / sc := by
      intro e he
      refine (genPoly_norm_le_tv_div (by omega : 1 ≤ 87234) _ hz_le hz_ne).trans ?_
      have h0 := htv0 e he; rw [div_le_div_iff₀ h1z_pos hsc_pos]; dsimp only [sc, v0]; rw [← mul_assoc, mul_comm _ ((10 : ℝ) ^ 3)]; exact mul_le_mul_of_nonneg_right h0 h1z_pos.le
    have hg1 : ∀ e < 13, ‖genPoly 87234 (fun j => truncSeq 87234 f1 j * (trialCellMidpoint j : ℝ) ^ e) z‖ ≤ v1 / sc := by
      intro e he
      refine (genPoly_norm_le_tv_div (by omega : 1 ≤ 87234) _ hz_le hz_ne).trans ?_
      have h0 := htv1 e he; rw [div_le_div_iff₀ h1z_pos hsc_pos]; dsimp only [sc, v1]; rw [← mul_assoc, mul_comm _ ((10 : ℝ) ^ 3)]; exact mul_le_mul_of_nonneg_right h0 h1z_pos.le
    have hs0 : ∀ e < 13, ‖sourceShellGenPoly 87234 f0 e z‖ ≤ v0 / sc := by
      intro e he
      have heq : sourceShellGenPoly 87234 f0 e z =
          genPoly 87234 (fun j => truncSeq 87234 f0 j * (trialCellMidpoint j : ℝ) ^ e) z := by
        unfold sourceShellGenPoly genPoly
        refine Finset.sum_congr rfl (fun j hj => ?_)
        simp only [truncSeq, Finset.mem_range.mp hj, ↓reduceIte]
      rw [heq]; exact hg0 e he
    have hs1 : ∀ e < 13, ‖sourceShellGenPoly 87234 f1 e z‖ ≤ v1 / sc := by
      intro e he
      have heq : sourceShellGenPoly 87234 f1 e z =
          genPoly 87234 (fun j => truncSeq 87234 f1 j * (trialCellMidpoint j : ℝ) ^ e) z := by
        unfold sourceShellGenPoly genPoly
        refine Finset.sum_congr rfl (fun j hj => ?_)
        simp only [truncSeq, Finset.mem_range.mp hj, ↓reduceIte]
      rw [heq]; exact hg1 e he
    have hprod_le : ∀ (L : List ℕ), (∀ e ∈ L, e < 13) →
        ‖(L.map (fun e => sourceShellGenPoly 87234 f0 e z)).prod‖ ≤ (v0 / sc) ^ L.length := by
      intro L; induction L with
      | nil => intro _; simp
      | cons e es ih =>
          intro hlt
          simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', norm_mul]
          exact mul_le_mul (hs0 e (hlt e List.mem_cons_self))
            (ih (fun x hx => hlt x (List.mem_cons_of_mem e hx)))
            (norm_nonneg _) (div_nonneg hv0_nn hsc_pos.le)
    have hblk_norm : ∀ p ∈ expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂),
        ‖genPoly (39 * 87234 + 1)
          (oneMarkedBlockConv 39 (truncSeq 87234 f0) (truncSeq 87234 f1) p.2) z‖ ≤ blkVal / sc ^ 39 := by
      intro p hp
      obtain ⟨hlen, hlt⟩ := expandSignatureNat_all_ok s₁ s₂ p hp
      rw [oneMarkedBlockConv_genPoly_eq (d := 39) (N := 87234) (by omega)]
      unfold oneMarkedBlockGenPoly; simp only [hlen, ↓reduceIte]
      have ht1 : ‖((39 - p.2.length : ℕ) : ℂ) * sourceShellGenPoly 87234 f1 0 z *
          (p.2.map (fun e => sourceShellGenPoly 87234 f0 e z)).prod *
          (sourceShellGenPoly 87234 f0 0 z) ^ (39 - 1 - p.2.length)‖ ≤
          ((39 - p.2.length : ℕ) : ℝ) * (v0 / sc) ^ 38 * (v1 / sc) := by
        by_cases h39 : p.2.length = 39
        · simp [h39]
        · rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
          have h1 := hs1 0 (by omega)
          have h0 := hs0 0 (by omega)
          have hpB := hprod_le p.2 hlt
          have hexp : p.2.length + (39 - 1 - p.2.length) = 38 := by omega
          have hmul := mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (39 - p.2.length))) hpB
              (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg (39 - p.2.length)) (div_nonneg hv1_nn hsc_pos.le)))
            (pow_le_pow_left₀ (norm_nonneg _) h0 (39 - 1 - p.2.length))
            (pow_nonneg (norm_nonneg _) (39 - 1 - p.2.length))
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg (39 - p.2.length)) (div_nonneg hv1_nn hsc_pos.le))
              (pow_nonneg (div_nonneg hv0_nn hsc_pos.le) p.2.length))
          refine hmul.trans_eq ?_
          have hre : ((39 - p.2.length : ℕ) : ℝ) * (v1 / sc) * (v0 / sc) ^ p.2.length * (v0 / sc) ^ (39 - 1 - p.2.length) =
              ((39 - p.2.length : ℕ) : ℝ) * ((v0 / sc) ^ p.2.length * (v0 / sc) ^ (39 - 1 - p.2.length)) * (v1 / sc) := by ring
          rw [hre, ← pow_add, hexp]
      have ht2 : ‖((List.finRange p.2.length).map (fun idx =>
          sourceShellGenPoly 87234 f1 (p.2.get idx) z *
            ((p.2.eraseIdx idx.val).map (fun e => sourceShellGenPoly 87234 f0 e z)).prod *
            (sourceShellGenPoly 87234 f0 0 z) ^ (39 - p.2.length))).sum‖ ≤
          (p.2.length : ℝ) * (v0 / sc) ^ 38 * (v1 / sc) := by
        have hterm : ∀ idx : Fin p.2.length,
            ‖sourceShellGenPoly 87234 f1 (p.2.get idx) z *
              ((p.2.eraseIdx idx.val).map (fun e => sourceShellGenPoly 87234 f0 e z)).prod *
              (sourceShellGenPoly 87234 f0 0 z) ^ (39 - p.2.length)‖ ≤
              (v0 / sc) ^ 38 * (v1 / sc) := by
          intro idx
          rw [norm_mul, norm_mul, norm_pow]
          have hget : p.2.get idx < 13 := hlt _ (List.get_mem p.2 idx)
          have herase_lt : ∀ e ∈ p.2.eraseIdx idx.val, e < 13 := fun e he =>
            hlt e (List.mem_of_mem_eraseIdx he)
          have herase_len : (p.2.eraseIdx idx.val).length = p.2.length - 1 := by
            rw [List.length_eraseIdx_of_lt idx.2]
          have h1 := hs1 _ hget
          have h0 := hs0 0 (by omega)
          have hpB := hprod_le (p.2.eraseIdx idx.val) herase_lt
          rw [herase_len] at hpB
          have hexp : (p.2.length - 1) + (39 - p.2.length) = 38 := by have := idx.2; omega
          have hmul := mul_le_mul
            (mul_le_mul h1 hpB (norm_nonneg _) (div_nonneg hv1_nn hsc_pos.le))
            (pow_le_pow_left₀ (norm_nonneg _) h0 (39 - p.2.length))
            (pow_nonneg (norm_nonneg _) (39 - p.2.length)) (mul_nonneg (div_nonneg hv1_nn hsc_pos.le) (pow_nonneg (div_nonneg hv0_nn hsc_pos.le) (p.2.length - 1)))
          refine hmul.trans_eq ?_
          have hre : (v1 / sc) * (v0 / sc) ^ (p.2.length - 1) * (v0 / sc) ^ (39 - p.2.length) =
              ((v0 / sc) ^ (p.2.length - 1) * (v0 / sc) ^ (39 - p.2.length)) * (v1 / sc) := by ring
          rw [hre, ← pow_add, hexp]
        have hsum_le : ∀ (L : List (Fin p.2.length)),
            ‖(L.map (fun idx =>
              sourceShellGenPoly 87234 f1 (p.2.get idx) z *
                ((p.2.eraseIdx idx.val).map (fun e => sourceShellGenPoly 87234 f0 e z)).prod *
                (sourceShellGenPoly 87234 f0 0 z) ^ (39 - p.2.length))).sum‖ ≤
              (L.length : ℝ) * ((v0 / sc) ^ 38 * (v1 / sc)) := by
          intro L; induction L with
          | nil => simp
          | cons idx rest ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
              exact ((norm_add_le _ _).trans (add_le_add (hterm idx) ih)).trans_eq (by ring)
        have hfin := hsum_le (List.finRange p.2.length)
        rw [List.length_finRange] at hfin
        exact hfin.trans_eq (by ring)
      refine ((norm_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq ?_
      have hsum39 : ((39 - p.2.length : ℕ) : ℝ) + (p.2.length : ℝ) = 39 := by
        rw [Nat.cast_sub hlen]; ring
      simp only [blkVal]; rw [← add_mul, ← add_mul, hsum39]; field_simp [hsc_pos.ne']
    have hpull : genPoly (39 * 87234 + 1) (fun r => (10 : ℝ) ^ E_G *
        ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          p.1 * oneMarkedBlockConv 39 (truncSeq 87234 f0) (truncSeq 87234 f1) p.2 r)).sum) z =
        (((10 : ℝ) ^ E_G : ℝ) : ℂ) *
          (expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)).foldl
            (fun acc p => acc + (p.1 : ℂ) * genPoly (39 * 87234 + 1)
              (oneMarkedBlockConv 39 (truncSeq 87234 f0) (truncSeq 87234 f1) p.2) z) 0 := by
      have h1 : genPoly (39 * 87234 + 1) (fun r => (10 : ℝ) ^ E_G *
          ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
            p.1 * oneMarkedBlockConv 39 (truncSeq 87234 f0) (truncSeq 87234 f1) p.2 r)).sum) z =
          (((10 : ℝ) ^ E_G : ℝ) : ℂ) * genPoly (39 * 87234 + 1) (fun r =>
            ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
              p.1 * oneMarkedBlockConv 39 (truncSeq 87234 f0) (truncSeq 87234 f1) p.2 r)).sum) z := by
        unfold genPoly; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => by push_cast; ring)
      rw [h1, genPoly_kind0_eq_foldl]
    dsimp only
    rw [hpull, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hfold_norm : ‖(expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)).foldl
        (fun acc p => acc + (p.1 : ℂ) * genPoly (39 * 87234 + 1)
          (oneMarkedBlockConv 39 (truncSeq 87234 f0) (truncSeq 87234 f1) p.2) z) 0‖ ≤
        ((coeffNat s₁ s₂ : ℝ) * blkVal) / sc ^ 39 := by
      suffices ∀ (L : List (ℕ × List ℕ)) (accC : ℂ) (accN : ℕ),
          (∀ p ∈ L, p ∈ expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)) →
          ‖accC‖ ≤ ((accN : ℝ) * blkVal) / sc ^ 39 →
          ‖L.foldl (fun acc p => acc + (p.1 : ℂ) * genPoly (39 * 87234 + 1)
            (oneMarkedBlockConv 39 (truncSeq 87234 f0) (truncSeq 87234 f1) p.2) z) accC‖ ≤
          (((L.foldl (fun a p => a + p.1) accN : ℕ) : ℝ) * blkVal) / sc ^ 39 by
        exact this _ 0 0 (fun _ hp => hp) (by simp)
      intro L accC accN hL hacc
      induction L generalizing accC accN with
      | nil => exact hacc
      | cons p ps ih =>
          refine ih _ (accN + p.1) (fun q hq => hL q (List.mem_cons_of_mem p hq)) ?_
          have h1 := hblk_norm p (hL p List.mem_cons_self)
          have h2 : ‖accC + (p.1 : ℂ) * genPoly (39 * 87234 + 1)
              (oneMarkedBlockConv 39 (truncSeq 87234 f0) (truncSeq 87234 f1) p.2) z‖ ≤
              ((accN : ℝ) * blkVal) / sc ^ 39 + (p.1 : ℝ) * (blkVal / sc ^ 39) :=
            (norm_add_le _ _).trans (add_le_add hacc
              (by rw [norm_mul, Complex.norm_natCast]; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)))
          exact h2.trans_eq (by push_cast; ring)
    refine (mul_le_mul_of_nonneg_left hfold_norm (by positivity)).trans_eq ?_
    simp only [C_G, hsc39]; ring
  · rw [hσ_eq]
    have hblk_mem : (((IBox2.ofInt 39).mulFast (tv0.pow 38)).mulFast tv1).mem blkVal :=
      IBox2.mem_mulFast (IBox2.mem_mulFast (by simpa using IBox2.mem_ofInt 39)
        (IBox2.mem_pow (IBox2.mem_hi_div htv_ok.2.1) 38)) (IBox2.mem_hi_div htv_ok.2.2.2)
    have hct117 : ((List.finRange 11).foldl (fun acc1 s₁ =>
        (List.finRange 11).foldl (fun acc2 s₂ =>
          acc2.add ((imatGet2 L1 s₁ s₂).mulFast
            ((IBox2.ofInt (coeffNat s₁ s₂ : ℤ)).mulFast
              (((IBox2.ofInt 39).mulFast (tv0.pow 38)).mulFast tv1)))) acc1)
        (IBox2.ofInt 0)).mem
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (((imatGet2 L1 s₁ s₂).hi : ℝ) / (iScale2 : ℝ)) * ((coeffNat s₁ s₂ : ℝ) * blkVal)) := by
      exact ibox2_fin11_foldl_mem _ _ (fun s₁ s₂ =>
        IBox2.mem_mulFast (IBox2.mem_hi_div (hL1_ok s₁ s₂))
          (IBox2.mem_mulFast (by simpa using IBox2.mem_ofInt (coeffNat s₁ s₂ : ℤ)) hblk_mem))
    have hrat : (IBox2.ofRat 1 ((10 : ℤ) ^ (39 - E_G))).mem (1 / (10 : ℝ) ^ (39 - E_G)) := by
      simpa using IBox2.mem_ofRat (1 : ℤ) (by positivity : (0 : ℤ) < (10 : ℤ) ^ (39 - E_G))
    have hct_mem : (((List.finRange 11).foldl (fun acc1 s₁ =>
        (List.finRange 11).foldl (fun acc2 s₂ =>
          acc2.add ((imatGet2 L1 s₁ s₂).mulFast
            ((IBox2.ofInt (coeffNat s₁ s₂ : ℤ)).mulFast
              (((IBox2.ofInt 39).mulFast (tv0.pow 38)).mulFast tv1)))) acc1)
        (IBox2.ofInt 0)).mulFast (IBox2.ofRat 1 ((10 : ℤ) ^ (39 - E_G)))).mem ((10 : ℝ) ^ 78 * C_tail) := by
      have hmul := IBox2.mem_mulFast hct117 hrat
      have heq : (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (((imatGet2 L1 s₁ s₂).hi : ℝ) / (iScale2 : ℝ)) * ((coeffNat s₁ s₂ : ℝ) * blkVal)) *
          (1 / (10 : ℝ) ^ (39 - E_G)) = (10 : ℝ) ^ 78 * C_tail := by
        simp only [C_tail, C_G, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₂ _ => ?_))
        have hpow : (10 : ℝ) ^ E_G * (10 : ℝ) ^ (39 - E_G) = (10 : ℝ) ^ 39 := by
          rw [← pow_add, Nat.add_sub_cancel' hEG]
        have h117 : (10 : ℝ) ^ 117 = (10 : ℝ) ^ 78 * (10 : ℝ) ^ 39 := by norm_num
        have h10 : (10 : ℝ) ≠ 0 := by norm_num
        rw [h117, ← hpow]; field_simp [h10]
      rwa [heq] at hmul
    exact abelTail39_le_of_hi_scaled hK1 hsden hpref hct_mem hhi_ok

/-- `kind = 1` (`j = 5`) `hhi` certifier across `N_bins` coarse `q`-bins:
given `10^3`-scaled TV bounds `tv00, tv10, tv01, tv11` and positive bin weight `wBin_m`
for each bin `m`, discharges `hhi` of `certify_inner2_kind1_cell_row_scaled` via
`inner2_abel_tail_39_sound` and `abelTail39_le_of_hi_scaled`. -/
theorem inner2_kind1_hhi_of_tv {K_oct K_freq E_G N_bins : ℕ}
    (hK_oct : 0 < K_oct) (hK1 : 1 ≤ K_freq) (hKH : K_freq ≤ 4 * K_oct) (hEG : E_G = 39)
    {σ prefVal : ℝ} (hpref_nn : 0 ≤ prefVal)
    {sigRadNum sigRadDen : ℤ} (hden : 0 < sigRadDen) (hsig_nn : 0 ≤ sigRadNum)
    (hσ_ge : 0 ≤ σ) (hσ_eq : σ = (sigRadNum : ℝ) / (sigRadDen : ℝ))
    {prefBox : IBox2} (hpref : prefBox.mem prefVal)
    (wBin : Fin N_bins → ℝ) (hwBin_nn : ∀ b, 0 ≤ wBin b)
    (wBinB : Fin N_bins → IBox2) (hwBinB : ∀ b, (wBinB b).mem (wBin b))
    (w00 w10 w01 w11 : Fin N_bins → ℕ → ℝ)
    (tv00 tv10 tv01 tv11 : Fin N_bins → IBox2)
    (htv_ok : ∀ b, 0 ≤ (tv00 b).hi ∧ (tv00 b).lo ≤ (tv00 b).hi ∧
      0 ≤ (tv10 b).hi ∧ (tv10 b).lo ≤ (tv10 b).hi ∧
      0 ≤ (tv01 b).hi ∧ (tv01 b).lo ≤ (tv01 b).hi ∧
      0 ≤ (tv11 b).hi ∧ (tv11 b).lo ≤ (tv11 b).hi)
    (hL1_ok : ∀ s₁ s₂ : Fin 11,
      (imatGet2 (inner2RadL1Mat sigRadNum sigRadDen) s₁ s₂).lo ≤
      (imatGet2 (inner2RadL1Mat sigRadNum sigRadDen) s₁ s₂).hi)
    (htv00 : ∀ b, ∀ e < 13, (10 : ℝ) ^ 3 * (|truncSeq 87234 (w00 b) 0 * (trialCellMidpoint 0 : ℝ) ^ e| +
      |truncSeq 87234 (w00 b) 87233 * (trialCellMidpoint 87233 : ℝ) ^ e| +
      ∑ j ∈ Finset.range 87233,
        |truncSeq 87234 (w00 b) (j + 1) * (trialCellMidpoint (j + 1) : ℝ) ^ e -
          truncSeq 87234 (w00 b) j * (trialCellMidpoint j : ℝ) ^ e|) ≤ ((tv00 b).hi : ℝ) / (iScale2 : ℝ))
    (htv10 : ∀ b, ∀ e < 13, (10 : ℝ) ^ 3 * (|truncSeq 87234 (w10 b) 0 * (trialCellMidpoint 0 : ℝ) ^ e| +
      |truncSeq 87234 (w10 b) 87233 * (trialCellMidpoint 87233 : ℝ) ^ e| +
      ∑ j ∈ Finset.range 87233,
        |truncSeq 87234 (w10 b) (j + 1) * (trialCellMidpoint (j + 1) : ℝ) ^ e -
          truncSeq 87234 (w10 b) j * (trialCellMidpoint j : ℝ) ^ e|) ≤ ((tv10 b).hi : ℝ) / (iScale2 : ℝ))
    (htv01 : ∀ b, ∀ e < 13, (10 : ℝ) ^ 3 * (|truncSeq 87234 (w01 b) 0 * (trialCellMidpoint 0 : ℝ) ^ e| +
      |truncSeq 87234 (w01 b) 87233 * (trialCellMidpoint 87233 : ℝ) ^ e| +
      ∑ j ∈ Finset.range 87233,
        |truncSeq 87234 (w01 b) (j + 1) * (trialCellMidpoint (j + 1) : ℝ) ^ e -
          truncSeq 87234 (w01 b) j * (trialCellMidpoint j : ℝ) ^ e|) ≤ ((tv01 b).hi : ℝ) / (iScale2 : ℝ))
    (htv11 : ∀ b, ∀ e < 13, (10 : ℝ) ^ 3 * (|truncSeq 87234 (w11 b) 0 * (trialCellMidpoint 0 : ℝ) ^ e| +
      |truncSeq 87234 (w11 b) 87233 * (trialCellMidpoint 87233 : ℝ) ^ e| +
      ∑ j ∈ Finset.range 87233,
        |truncSeq 87234 (w11 b) (j + 1) * (trialCellMidpoint (j + 1) : ℝ) ^ e -
          truncSeq 87234 (w11 b) j * (trialCellMidpoint j : ℝ) ^ e|) ≤ ((tv11 b).hi : ℝ) / (iScale2 : ℝ))
    {hiScaled : ℤ}
    (hhi_ok :
      let cTailBox78 := (List.finRange N_bins).foldl (fun acc b =>
        acc.add ((wBinB b).mulFast
          (evalInner2Kind1BinCTail2 sigRadNum sigRadDen (tv00 b) (tv10 b) (tv01 b) (tv11 b))))
        (IBox2.ofInt 0)
      (abelTail39HiBox2Scaled K_oct K_freq sigRadNum sigRadDen prefBox cTailBox78).hi ≤ hiScaled) :
    2 * ∑ m ∈ Finset.Ico K_freq (4 * K_oct),
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            ((prefVal * Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) *
          genPoly (39 * 87234 + 1) (fun n => (10 : ℝ) ^ E_G *
            ∑ b : Fin N_bins, wBin b *
              inner2Kind1BinSeq (w00 b) (w10 b) (w01 b) (w11 b) s₁ s₂ n)
            (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m)‖ +
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            ((prefVal * Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ (4 * K_oct)) *
          genPoly (39 * 87234 + 1) (fun n => (10 : ℝ) ^ E_G *
            ∑ b : Fin N_bins, wBin b *
              inner2Kind1BinSeq (w00 b) (w10 b) (w01 b) (w11 b) s₁ s₂ n)
            (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ (4 * K_oct))‖ ≤
        (hiScaled : ℝ) / (iScale2 : ℝ) := by
  subst hEG
  set v00 : Fin N_bins → ℝ := fun b => ((tv00 b).hi : ℝ) / (iScale2 : ℝ)
  set v10 : Fin N_bins → ℝ := fun b => ((tv10 b).hi : ℝ) / (iScale2 : ℝ)
  set v01 : Fin N_bins → ℝ := fun b => ((tv01 b).hi : ℝ) / (iScale2 : ℝ)
  set v11 : Fin N_bins → ℝ := fun b => ((tv11 b).hi : ℝ) / (iScale2 : ℝ)
  set blkVal : Fin N_bins → ℝ := fun b =>
    (39 : ℝ) * (v00 b ^ 38 * v11 b) + (1482 : ℝ) * (v00 b ^ 37 * (v10 b * v01 b))
  have hblk_nn : ∀ b, 0 ≤ blkVal b := fun b => by
    have h00 : 0 ≤ v00 b := div_nonneg (by exact_mod_cast (htv_ok b).1) iScale2_pos.le
    have h10 : 0 ≤ v10 b := div_nonneg (by exact_mod_cast (htv_ok b).2.2.1) iScale2_pos.le
    have h01 : 0 ≤ v01 b := div_nonneg (by exact_mod_cast (htv_ok b).2.2.2.2.1) iScale2_pos.le
    have h11 : 0 ≤ v11 b := div_nonneg (by exact_mod_cast (htv_ok b).2.2.2.2.2.2.1) iScale2_pos.le
    positivity
  set sumCoeff : Fin N_bins → Fin 11 → Fin 11 → ℝ := fun b s₁ s₂ =>
    (expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)).foldl
      (fun acc p => acc + (p.1 : ℝ) * blkVal b) 0
  set C_G : Fin 11 → Fin 11 → ℝ := fun s₁ s₂ =>
    ((10 : ℝ) ^ 39 / (10 : ℝ) ^ 117) * ∑ b : Fin N_bins, wBin b * sumCoeff b s₁ s₂
  set L1 := inner2RadL1Mat sigRadNum sigRadDen
  set C_tail : ℝ := ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
    (((imatGet2 L1 s₁ s₂).hi : ℝ) / (iScale2 : ℝ)) * C_G s₁ s₂
  have hsumCoeff_nn : ∀ b s₁ s₂, 0 ≤ sumCoeff b s₁ s₂ := by
    intro b s₁ s₂
    suffices ∀ (L : List (ℕ × List ℕ)) (a : ℝ), 0 ≤ a →
        0 ≤ L.foldl (fun acc p => acc + (p.1 : ℝ) * blkVal b) a by exact this _ 0 le_rfl
    intro L; induction L with
    | nil => intro a ha; exact ha
    | cons p ps ih => intro a ha; exact ih _ (add_nonneg ha (mul_nonneg (Nat.cast_nonneg _) (hblk_nn b)))
  have hCG_nn : ∀ s₁ s₂, 0 ≤ C_G s₁ s₂ := fun s₁ s₂ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun b _ => mul_nonneg (hwBin_nn b) (hsumCoeff_nn b s₁ s₂)))
  refine inner2_abel_tail_39_sound hK_oct hK1 hKH hpref_nn hden hsig_nn _ C_G hCG_nn
    (fun m hm1 hm2 s₁ s₂ => ?_) (le_rfl (a := C_tail)) ?_
  · set z : ℂ := Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m
    have hz_le : ‖z‖ ≤ 1 := by
      simp only [z, norm_mul, norm_pow, rootOfUnity_norm, one_pow, mul_one,
        Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
      exact Real.exp_le_one_iff.mpr (by linarith)
    have hz_ne : z ≠ 1 := exp_neg_mul_rootOfUnity_ne_one hK_oct (by omega) hm2 hσ_ge
    have h1z_pos : 0 < ‖(1 : ℂ) - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne.symm)
    set sc : ℝ := (10 : ℝ) ^ 3 * ‖(1 : ℂ) - z‖
    have hsc_pos : 0 < sc := by positivity
    have hsc39 : sc ^ 39 = (10 : ℝ) ^ 117 * ‖(1 : ℂ) - z‖ ^ 39 := by simp only [sc, mul_pow]; norm_num
    -- Split `genPoly` linearly across `b : Fin N_bins`:
    have hlin_bin : genPoly (39 * 87234 + 1) (fun n => (10 : ℝ) ^ 39 *
        ∑ b : Fin N_bins, wBin b * inner2Kind1BinSeq (w00 b) (w10 b) (w01 b) (w11 b) s₁ s₂ n) z =
        (((10 : ℝ) ^ 39 : ℝ) : ℂ) * ∑ b : Fin N_bins, ((wBin b : ℝ) : ℂ) *
          genPoly (39 * 87234 + 1) (inner2Kind1BinSeq (w00 b) (w10 b) (w01 b) (w11 b) s₁ s₂) z := by
      unfold genPoly
      rw [Finset.mul_sum]
      conv_rhs =>
        arg 2; ext b
        rw [Finset.mul_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      simp only [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun b _ => by ring)
    dsimp only
    rw [hlin_bin, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hbin_norm : ∀ b : Fin N_bins,
        ‖genPoly (39 * 87234 + 1) (inner2Kind1BinSeq (w00 b) (w10 b) (w01 b) (w11 b) s₁ s₂) z‖ ≤
          sumCoeff b s₁ s₂ / sc ^ 39 := by
      intro b
      have hv00_nn : 0 ≤ v00 b := div_nonneg (by exact_mod_cast (htv_ok b).1) iScale2_pos.le
      have hv10_nn : 0 ≤ v10 b := div_nonneg (by exact_mod_cast (htv_ok b).2.2.1) iScale2_pos.le
      have hv01_nn : 0 ≤ v01 b := div_nonneg (by exact_mod_cast (htv_ok b).2.2.2.2.1) iScale2_pos.le
      have hv11_nn : 0 ≤ v11 b := div_nonneg (by exact_mod_cast (htv_ok b).2.2.2.2.2.2.1) iScale2_pos.le
      have hg00 : ∀ e < 13, ‖genPoly 87234 (fun j => truncSeq 87234 (w00 b) j * (trialCellMidpoint j : ℝ) ^ e) z‖ ≤ v00 b / sc := by
        intro e he
        refine (genPoly_norm_le_tv_div (by omega : 1 ≤ 87234) _ hz_le hz_ne).trans ?_
        have h0 := htv00 b e he; rw [div_le_div_iff₀ h1z_pos hsc_pos]; dsimp only [sc, v00]; rw [← mul_assoc, mul_comm _ ((10 : ℝ) ^ 3)]; exact mul_le_mul_of_nonneg_right h0 h1z_pos.le
      have hg10 : ∀ e < 13, ‖genPoly 87234 (fun j => truncSeq 87234 (w10 b) j * (trialCellMidpoint j : ℝ) ^ e) z‖ ≤ v10 b / sc := by
        intro e he
        refine (genPoly_norm_le_tv_div (by omega : 1 ≤ 87234) _ hz_le hz_ne).trans ?_
        have h0 := htv10 b e he; rw [div_le_div_iff₀ h1z_pos hsc_pos]; dsimp only [sc, v10]; rw [← mul_assoc, mul_comm _ ((10 : ℝ) ^ 3)]; exact mul_le_mul_of_nonneg_right h0 h1z_pos.le
      have hg01 : ∀ e < 13, ‖genPoly 87234 (fun j => truncSeq 87234 (w01 b) j * (trialCellMidpoint j : ℝ) ^ e) z‖ ≤ v01 b / sc := by
        intro e he
        refine (genPoly_norm_le_tv_div (by omega : 1 ≤ 87234) _ hz_le hz_ne).trans ?_
        have h0 := htv01 b e he; rw [div_le_div_iff₀ h1z_pos hsc_pos]; dsimp only [sc, v01]; rw [← mul_assoc, mul_comm _ ((10 : ℝ) ^ 3)]; exact mul_le_mul_of_nonneg_right h0 h1z_pos.le
      have hg11 : ∀ e < 13, ‖genPoly 87234 (fun j => truncSeq 87234 (w11 b) j * (trialCellMidpoint j : ℝ) ^ e) z‖ ≤ v11 b / sc := by
        intro e he
        refine (genPoly_norm_le_tv_div (by omega : 1 ≤ 87234) _ hz_le hz_ne).trans ?_
        have h0 := htv11 b e he; rw [div_le_div_iff₀ h1z_pos hsc_pos]; dsimp only [sc, v11]; rw [← mul_assoc, mul_comm _ ((10 : ℝ) ^ 3)]; exact mul_le_mul_of_nonneg_right h0 h1z_pos.le
      set jets : ℕ → CJet11 := fun e =>
        ⟨genPoly 87234 (fun j => truncSeq 87234 (w00 b) j * (trialCellMidpoint j : ℝ) ^ e) z,
         genPoly 87234 (fun j => truncSeq 87234 (w10 b) j * (trialCellMidpoint j : ℝ) ^ e) z,
         genPoly 87234 (fun j => truncSeq 87234 (w01 b) j * (trialCellMidpoint j : ℝ) ^ e) z,
         genPoly 87234 (fun j => truncSeq 87234 (w11 b) j * (trialCellMidpoint j : ℝ) ^ e) z⟩
      have hjet_mul := cjet11_foldl_norm_le jets
        (div_nonneg hv00_nn hsc_pos.le) (div_nonneg hv10_nn hsc_pos.le)
        (div_nonneg hv01_nn hsc_pos.le) (div_nonneg hv11_nn hsc_pos.le)
        hg00 hg10 hg01 hg11
      -- Rewrite `genPoly ... (inner2Kind1BinSeq ...)` as `expandSignatureNat` foldl of `evalCJet11Block`:
      have hfold_gen : genPoly (39 * 87234 + 1) (inner2Kind1BinSeq (w00 b) (w10 b) (w01 b) (w11 b) s₁ s₂) z =
          (expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)).foldl
            (fun acc p => acc + (p.1 : ℂ) * evalCJet11Block 39 jets p.2) 0 := by
        unfold inner2Kind1BinSeq
        suffices ∀ (L : List (ℕ × List ℕ)), (∀ p ∈ L, p.2.length ≤ 39) →
            ∀ (accF : ℕ → ℝ) (accC : ℂ), genPoly (39 * 87234 + 1) accF z = accC →
            genPoly (39 * 87234 + 1) (fun n => accF n + (L.map (fun p => (p.1 : ℝ) *
              (seqJet11Block 39 87234 (w00 b) (w10 b) (w01 b) (w11 b) p.2).2.2.2 n)).sum) z =
            L.foldl (fun acc p => acc + (p.1 : ℂ) * evalCJet11Block 39 jets p.2) accC by
          have h0 := this (expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂))
            (fun p hp => (expandSignatureNat_all_ok s₁ s₂ p hp).1) (fun _ => 0) 0 (by simp [genPoly])
          rw [expandSignature_eq_map_nat]
          simpa only [List.map_map, Function.comp_def, zero_add] using h0
        intro L hL; induction L with
        | nil => intro accF accC hacc; simpa using hacc
        | cons p ps ih =>
            intro accF accC hacc; simp only [List.map_cons, List.sum_cons, List.foldl_cons]
            have hadd_fn : (fun n => accF n + ((p.1 : ℝ) * (seqJet11Block 39 87234 (w00 b) (w10 b) (w01 b) (w11 b) p.2).2.2.2 n +
                (ps.map (fun q => (q.1 : ℝ) * (seqJet11Block 39 87234 (w00 b) (w10 b) (w01 b) (w11 b) q.2).2.2.2 n)).sum)) =
                (fun n => (accF n + (p.1 : ℝ) * (seqJet11Block 39 87234 (w00 b) (w10 b) (w01 b) (w11 b) p.2).2.2.2 n) +
                (ps.map (fun q => (q.1 : ℝ) * (seqJet11Block 39 87234 (w00 b) (w10 b) (w01 b) (w11 b) q.2).2.2.2 n)).sum) := by
              ext n; ring
            rw [hadd_fn]; refine ih (fun q hq => hL q (List.mem_cons_of_mem p hq)) _ _ ?_
            have hp_eq := evalCJet11Block_eq_genPoly (d := 39) (N := 87234) (w00 b) (w10 b) (w01 b) (w11 b) p.2
              (hL p List.mem_cons_self) z
            unfold genPoly at hacc hp_eq ⊢
            simp_rw [Complex.ofReal_add, add_mul, Finset.sum_add_distrib, Complex.ofReal_mul,
              Complex.ofReal_natCast, mul_assoc, ← Finset.mul_sum]
            rw [hacc, ← hp_eq]; rfl
      rw [hfold_gen]
      have hblk_norm : ∀ p ∈ expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂),
          ‖evalCJet11Block 39 jets p.2‖ ≤ blkVal b / sc ^ 39 := by
        intro p hp
        obtain ⟨hlen, hlt⟩ := expandSignatureNat_all_ok s₁ s₂ p hp
        set xs := List.replicate (39 - p.2.length) 0 ++ p.2
        have hxs_len : xs.length = 39 := by simp [xs]; omega
        have hxs_lt : ∀ e ∈ xs, e < 13 := by
          intro e he
          rcases List.mem_append.mp he with h1 | h2
          · have h0 := (List.mem_replicate.mp h1).2; omega
          · exact hlt e h2
        have heq_blk : evalCJet11Block 39 jets p.2 = (xs.foldl (fun acc e => acc.mul (jets e)) CJet11.one).c12 := by
          unfold evalCJet11Block; simp only [xs, List.foldl_append]
          have hrep : ∀ k : ℕ, (List.replicate k 0).foldl (fun acc e => acc.mul (jets e)) CJet11.one =
              (jets 0).pow k := by
            have hcomm : ∀ x y : CJet11, x.mul y = y.mul x := by
              intro x y; cases x; cases y; simp only [CJet11.mul, CJet11.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring⟩
            intro k; induction k with
            | zero => rfl
            | succ m ih =>
                rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil, ih, hcomm]
                rfl
          rw [hrep]
        rw [heq_blk]
        have h3 := (hjet_mul 39 xs hxs_lt hxs_len).2.2.2
        refine h3.trans_eq ?_
        have h3938 : ((39 * (39 - 1) : ℕ) : ℝ) = 1482 := by norm_num
        rw [h3938]; simp only [blkVal, Nat.reduceSub, div_pow]; field_simp [hsc_pos.ne']; ring
      suffices ∀ (L : List (ℕ × List ℕ)) (accC : ℂ) (accR : ℝ),
          (∀ p ∈ L, p ∈ expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)) →
          ‖accC‖ ≤ accR / sc ^ 39 →
          ‖L.foldl (fun acc p => acc + (p.1 : ℂ) * evalCJet11Block 39 jets p.2) accC‖ ≤
            (L.foldl (fun acc p => acc + (p.1 : ℝ) * blkVal b) accR) / sc ^ 39 by
        exact this _ 0 0 (fun _ hp => hp) (by simp)
      intro L accC accR hL hacc
      induction L generalizing accC accR with
      | nil => exact hacc
      | cons p ps ih =>
          refine ih _ _ (fun q hq => hL q (List.mem_cons_of_mem p hq)) ?_
          have h1 := hblk_norm p (hL p List.mem_cons_self)
          have h2 : ‖accC + (p.1 : ℂ) * evalCJet11Block 39 jets p.2‖ ≤
              accR / sc ^ 39 + (p.1 : ℝ) * (blkVal b / sc ^ 39) :=
            (norm_add_le _ _).trans (add_le_add hacc
              (by rw [norm_mul, Complex.norm_natCast]; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)))
          exact h2.trans_eq (by ring)
    have hsum_bd : ‖∑ b : Fin N_bins, ((wBin b : ℝ) : ℂ) *
        genPoly (39 * 87234 + 1) (inner2Kind1BinSeq (w00 b) (w10 b) (w01 b) (w11 b) s₁ s₂) z‖ ≤
        (∑ b : Fin N_bins, wBin b * sumCoeff b s₁ s₂) / sc ^ 39 := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum (fun b _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwBin_nn b), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hbin_norm b) (hwBin_nn b)
    refine (mul_le_mul_of_nonneg_left hsum_bd (by positivity)).trans_eq ?_
    simp only [C_G, hsc39]; ring
  · rw [hσ_eq]
    have hct_bin : ∀ b : Fin N_bins,
        (evalInner2Kind1BinCTail2 sigRadNum sigRadDen (tv00 b) (tv10 b) (tv01 b) (tv11 b)).mem
          (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
            (((imatGet2 L1 s₁ s₂).hi : ℝ) / (iScale2 : ℝ)) * sumCoeff b s₁ s₂) := by
      intro b
      have hblk_mem : (evalJet11TVBlock2 39 (tv00 b) (tv10 b) (tv01 b) (tv11 b)).mem (blkVal b) := by
        unfold evalJet11TVBlock2
        exact IBox2.mem_add
          (IBox2.mem_mulFast (by simpa using IBox2.mem_ofInt 39)
            (IBox2.mem_mulFast (IBox2.mem_pow (IBox2.mem_hi_div (htv_ok b).2.1) 38)
              (IBox2.mem_hi_div (htv_ok b).2.2.2.2.2.2.2)))
          (IBox2.mem_mulFast (by simpa using IBox2.mem_ofInt 1482)
            (IBox2.mem_mulFast (IBox2.mem_pow (IBox2.mem_hi_div (htv_ok b).2.1) 37)
              (IBox2.mem_mulFast (IBox2.mem_hi_div (htv_ok b).2.2.2.1)
                (IBox2.mem_hi_div (htv_ok b).2.2.2.2.2.1))))
      unfold evalInner2Kind1BinCTail2
      have hfl : ∀ {α : Type} (xs : List α) (gB : α → IBox2) (gR : α → ℝ),
          (∀ x ∈ xs, (gB x).mem (gR x)) → ∀ (accB : IBox2) (accR : ℝ), accB.mem accR →
          (xs.foldl (fun a x => a.add (gB x)) accB).mem (accR + (xs.map gR).sum) := by
        intro α xs gB gR hg; induction xs with
        | nil => intro accB accR h; simpa using h
        | cons x rest ih =>
            intro accB accR h; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
            have hs := ih (fun y hy => hg y (List.mem_cons_of_mem x hy)) _ _ (IBox2.mem_add h (hg x List.mem_cons_self))
            have heq : accR + gR x + (rest.map gR).sum = accR + (gR x + (rest.map gR).sum) := by ring
            rwa [heq] at hs
      have hpair : ∀ s₁ s₂ : Fin 11,
          ((imatGet2 L1 s₁ s₂).mulFast (evalInner2Kind1BinTVEntry2 (tv00 b) (tv10 b) (tv01 b) (tv11 b) s₁ s₂)).mem
            ((((imatGet2 L1 s₁ s₂).hi : ℝ) / (iScale2 : ℝ)) * sumCoeff b s₁ s₂) := by
        intro s₁ s₂
        refine IBox2.mem_mulFast (IBox2.mem_hi_div (hL1_ok s₁ s₂)) ?_
        unfold evalInner2Kind1BinTVEntry2 sumCoeff
        suffices ∀ (L : List (ℕ × List ℕ)) (accB : IBox2) (accR : ℝ), accB.mem accR →
            (L.foldl (fun acc p => acc.add ((IBox2.ofInt (p.1 : ℤ)).mulFast
              (evalJet11TVBlock2 39 (tv00 b) (tv10 b) (tv01 b) (tv11 b)))) accB).mem
            (L.foldl (fun acc p => acc + (p.1 : ℝ) * blkVal b) accR) by
          exact this _ (IBox2.ofInt 0) 0 (by simpa using IBox2.mem_ofInt 0)
        intro L; induction L with
        | nil => intro accB accR h; exact h
        | cons p ps ih =>
            intro accB accR h
            exact ih _ _ (IBox2.mem_add h (IBox2.mem_mulFast (by simpa using IBox2.mem_ofInt (p.1 : ℤ)) hblk_mem))
      exact ibox2_fin11_foldl_mem _ _ hpair
    have hct_mem : ((List.finRange N_bins).foldl (fun acc b =>
        acc.add ((wBinB b).mulFast
          (evalInner2Kind1BinCTail2 sigRadNum sigRadDen (tv00 b) (tv10 b) (tv01 b) (tv11 b))))
        (IBox2.ofInt 0)).mem ((10 : ℝ) ^ 78 * C_tail) := by
      have hfl : ∀ (xs : List (Fin N_bins)) (accB : IBox2) (accR : ℝ), accB.mem accR →
          (xs.foldl (fun acc b => acc.add ((wBinB b).mulFast
            (evalInner2Kind1BinCTail2 sigRadNum sigRadDen (tv00 b) (tv10 b) (tv01 b) (tv11 b)))) accB).mem
          (accR + (xs.map (fun b => wBin b * ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
            (((imatGet2 L1 s₁ s₂).hi : ℝ) / (iScale2 : ℝ)) * sumCoeff b s₁ s₂)).sum) := by
        intro xs; induction xs with
        | nil => intro accB accR h; simpa using h
        | cons b rest ih =>
            intro accB accR h; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
            have hs := ih _ _ (IBox2.mem_add h (IBox2.mem_mulFast (hwBinB b) (hct_bin b)))
            have heq : accR + wBin b * ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
                (((imatGet2 L1 s₁ s₂).hi : ℝ) / (iScale2 : ℝ)) * sumCoeff b s₁ s₂ +
                (rest.map (fun b' => wBin b' * ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
                  (((imatGet2 L1 s₁ s₂).hi : ℝ) / (iScale2 : ℝ)) * sumCoeff b' s₁ s₂)).sum =
                accR + (wBin b * ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
                  (((imatGet2 L1 s₁ s₂).hi : ℝ) / (iScale2 : ℝ)) * sumCoeff b s₁ s₂ +
                (rest.map (fun b' => wBin b' * ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
                  (((imatGet2 L1 s₁ s₂).hi : ℝ) / (iScale2 : ℝ)) * sumCoeff b' s₁ s₂)).sum) := by ring
            rwa [heq] at hs
      have h0 := hfl (List.finRange N_bins) (IBox2.ofInt 0) 0 (by simpa using IBox2.mem_ofInt 0)
      rw [zero_add, ← Fin.sum_univ_def] at h0
      have heq : (∑ b : Fin N_bins, wBin b * ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (((imatGet2 L1 s₁ s₂).hi : ℝ) / (iScale2 : ℝ)) * sumCoeff b s₁ s₂) = (10 : ℝ) ^ 78 * C_tail := by
        simp only [C_tail, C_G, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun s₁ _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun s₂ _ => ?_)
        refine Finset.sum_congr rfl (fun b _ => ?_)
        have h117 : (10 : ℝ) ^ 117 = (10 : ℝ) ^ 78 * (10 : ℝ) ^ 39 := by norm_num
        have h10 : (10 : ℝ) ≠ 0 := by norm_num
        rw [h117]; field_simp [h10]
      rwa [heq] at h0
    exact abelTail39_le_of_hi_scaled hK1 hden hpref hct_mem hhi_ok

end Kind01AbelHhi

section PowerOfTwoUnitMoms

def unitMoms_512 : List IBox2 :=
  [⟨51199999999999999999000, 51200000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨17066796874999999999000, 17066796875000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨10240260416269302367164, 10240260416269302369165⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨7314676337298897123128, 7314676337298897125129⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨5689409716659162464079, 5689409716659162466080⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨4655196484291374153595, 4655196484291374155596⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨3939242766607073716119, 3939242766607073718120⟩, ⟨-100000000000000001000, -99999999999999999000⟩] ++
  [⟨3414244755507960548266, 3414244755507960550267⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨3012806316921170599146, 3012806316921170601147⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨2695908636049130458312, 2695908636049130460313⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨2439397208190936573636, 2439397208190936575637⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨2227519095222157339714, 2227519095222157341715⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨2049562298964341242410, 2049562298964341244411⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨1897988746390309393600, 1897988746390309395601⟩, ⟨-100000000000000001000, -99999999999999999000⟩] ++
  [⟨1767339832675543432602, 1767339832675543434603⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨1653565625003883782162, 1653565625003883784163⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨1553597992262073252060, 1553597992262073254061⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨1465070090267607842999, 1465070090267607845000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨1386126824760535261159, 1386126824760535263160⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨1315293633474707084806, 1315293633474707086807⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨1251383673456476010069, 1251383673456476012070⟩, ⟨-100000000000000001000, -99999999999999999000⟩]

theorem mem_unitMoms_512 :
    unitMoms_512.length = 42 ∧
    ∀ p (hp : p < 42), (unitMoms_512[p]'(Nat.lt_of_lt_of_eq hp rfl)).mem
      (∑ i ∈ Finset.range 512, (((i : ℝ) - (256 : ℝ)) / (256 : ℝ)) ^ p) := by
  have h := certify_unit_pows (L := 512) (ic := 256) (W := 256) (P := 41)
    (boxes := unitMoms_512) (by omega) (by decide +kernel)
  exact ⟨h.1, fun p hp => h.2 p (by omega)⟩

def unitMoms_256 : List IBox2 :=
  [⟨25599999999999999999000, 25600000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨8533593749999999999000, 8533593750000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨5120520830154418944312, 5120520830154418946313⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨3657924091248423791421, 3657924091248423793422⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨2845486066607603169552, 2845486066607603171553⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨2328574715244449552892, 2328574715244449554893⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨1970793094408770552551, 1970793094408770554552⟩, ⟨-100000000000000001000, -99999999999999999000⟩] ++
  [⟨1708489294098361695222, 1708489294098361697223⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨1507965241327371826198, 1507965241327371828199⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨1349711522751955367805, 1349711522751955369806⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨1221650880081686106569, 1221650880081686108570⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨1115906838320181191934, 1115906838320181193935⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨1027123392450576752410, 1027123392450576754411⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨951531500038894109796, 951531500038894111797⟩, ⟨-100000000000000001000, -99999999999999999000⟩] ++
  [⟨886401852760451894034, 886401852760451896035⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨829709478303431367694, 829709478303431369695⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨779920305216862272473, 779920305216862274474⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨735850905525259940887, 735850905525259942888⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨696573726225233746089, 696573726225233748090⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨661351480321819679413, 661351480321819681414⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨629590740488532589205, 629590740488532591206⟩, ⟨-100000000000000001000, -99999999999999999000⟩]

theorem mem_unitMoms_256 :
    unitMoms_256.length = 42 ∧
    ∀ p (hp : p < 42), (unitMoms_256[p]'(Nat.lt_of_lt_of_eq hp rfl)).mem
      (∑ i ∈ Finset.range 256, (((i : ℝ) - (128 : ℝ)) / (128 : ℝ)) ^ p) := by
  have h := certify_unit_pows (L := 256) (ic := 128) (W := 128) (P := 41)
    (boxes := unitMoms_256) (by omega) (by decide +kernel)
  exact ⟨h.1, fun p hp => h.2 p (by omega)⟩

def unitMoms_128 : List IBox2 :=
  [⟨12799999999999999999000, 12800000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨4267187499999999999000, 4267187500000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨2561041641235351561500, 2561041641235351563500⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨1830133801419287918998, 1830133801419287920999⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨1424305199558534694825, 1424305199558534696826⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨1166239767549818955426, 1166239767549818957427⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨987738986478306598282, 987738986478306600283⟩, ⟨-100000000000000001000, -99999999999999999000⟩] ++
  [⟨856976853896110156929, 856976853896110158930⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨757104285979558575865, 757104285979558577866⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨678366528865002183488, 678366528865002185489⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨614724906377366483531, 614724906377366485532⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨562241134173155603418, 562241134173155605419⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨518237163105702854276, 518237163105702856277⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨480828425549164940344, 480828425549164942345⟩, ⟨-100000000000000001000, -99999999999999999000⟩] ++
  [⟨448650221183814852355, 448650221183814854356⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨420690017969664857772, 420690017969664859773⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨396180734592031415952, 396180734592031417953⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨374530611790136012505, 374530611790136014506⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨355275828126381058878, 355275828126381060879⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨338047695525156883361, 338047695525156885362⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨322549456123157767071, 322549456123157769072⟩, ⟨-100000000000000001000, -99999999999999999000⟩]

theorem mem_unitMoms_128 :
    unitMoms_128.length = 42 ∧
    ∀ p (hp : p < 42), (unitMoms_128[p]'(Nat.lt_of_lt_of_eq hp rfl)).mem
      (∑ i ∈ Finset.range 128, (((i : ℝ) - (64 : ℝ)) / (64 : ℝ)) ^ p) := by
  have h := certify_unit_pows (L := 128) (ic := 64) (W := 64) (P := 41)
    (boxes := unitMoms_128) (by omega) (by decide +kernel)
  exact ⟨h.1, fun p hp => h.2 p (by omega)⟩

def unitMoms_64 : List IBox2 :=
  [⟨6399999999999999999000, 6400000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨2134374999999999999000, 2134375000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨1282083129882812499000, 1282083129882812501000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨917409697175025938941, 917409697175025940942⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨715274930794839746250, 715274930794839748251⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨587020417593444675640, 587020417593444677641⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨498546521242735775735, 498546521242735777736⟩, ⟨-100000000000000001000, -99999999999999999000⟩] ++
  [⟨433939866605365618692, 433939866605365620693⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨384775541533464008743, 384775541533464010744⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨346175803242956556590, 346175803242956558591⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨315120952867720932822, 315120952867720934823⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨289641493201669529940, 289641493201669531941⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨268398051030020919470, 268398051030020921471⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨250448000915515184563, 250448000915515186564⟩, ⟨-100000000000000001000, -99999999999999999000⟩] ++
  [⟨235108658688516989836, 235108658688516991837⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨221873432502362765525, 221873432502362767526⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨210358464593785979542, 210358464593785981543⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨200267567452194157697, 200267567452194159698⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨191368532175051765660, 191368532175051767661⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨183476726672446651400, 183476726672446653401⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨176443494490699078906, 176443494490699080907⟩, ⟨-100000000000000001000, -99999999999999999000⟩]

theorem mem_unitMoms_64 :
    unitMoms_64.length = 42 ∧
    ∀ p (hp : p < 42), (unitMoms_64[p]'(Nat.lt_of_lt_of_eq hp rfl)).mem
      (∑ i ∈ Finset.range 64, (((i : ℝ) - (32 : ℝ)) / (32 : ℝ)) ^ p) := by
  have h := certify_unit_pows (L := 64) (ic := 32) (W := 32) (P := 41)
    (boxes := unitMoms_64) (by omega) (by decide +kernel)
  exact ⟨h.1, fun p hp => h.2 p (by omega)⟩

def unitMoms_32 : List IBox2 :=
  [⟨3199999999999999999000, 3200000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨1068749999999999999000, 1068750000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨644165039062499999000, 644165039062500001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨463384723663330077125, 463384723663330079125⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨363866144791245459510, 363866144791245461511⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨301277119813312309725, 301277119813312311726⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨258564924923263105393, 258564924923263107394⟩, ⟨-100000000000000001000, -99999999999999999000⟩] ++
  [⟨227770059359748277104, 227770059359748279105⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨204677367008697587899, 204677367008697589900⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨186845408636623217223, 186845408636623219224⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨172761916271681772690, 172761916271681774691⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨161439887000024866989, 161439887000024868990⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨152207556695928849487, 152207556695928851488⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨144591721994326438681, 144591721994326440682⟩, ⟨-100000000000000001000, -99999999999999999000⟩] ++
  [⟨138249344565186357672, 138249344565186359673⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨132925631613819220443, 132925631613819222444⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨128427359226036174393, 128427359226036176394⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨124605340510066782710, 124605340510066784711⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨121342577568819414724, 121342577568819416725⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨118546056316730934271, 118546056316730936272⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨116140939738690109328, 116140939738690111329⟩, ⟨-100000000000000001000, -99999999999999999000⟩]

theorem mem_unitMoms_32 :
    unitMoms_32.length = 42 ∧
    ∀ p (hp : p < 42), (unitMoms_32[p]'(Nat.lt_of_lt_of_eq hp rfl)).mem
      (∑ i ∈ Finset.range 32, (((i : ℝ) - (16 : ℝ)) / (16 : ℝ)) ^ p) := by
  have h := certify_unit_pows (L := 32) (ic := 16) (W := 16) (P := 41)
    (boxes := unitMoms_32) (by omega) (by decide +kernel)
  exact ⟨h.1, fun p hp => h.2 p (by omega)⟩

def unitMoms_16 : List IBox2 :=
  [⟨1599999999999999999000, 1600000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨537499999999999999000, 537500000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨328320312499999999000, 328320312500000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨241006469726562499000, 241006469726562501000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨194263505935668944312, 194263505935668946313⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨165903309732675551368, 165903309732675553369⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨147379647486377506448, 147379647486377508449⟩, ⟨-100000000000000001000, -99999999999999999000⟩] ++
  [⟨134695585208282863186, 134695585208282865187⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨125729439163936261957, 125729439163936263958⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨119249683613818512450, 119249683613818514451⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨114492729094729766808, 114492729094729768809⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨110960862647709436823, 110960862647709438824⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨108316995296042855782, 108316995296042857783⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨106325983965590602178, 106325983965590604179⟩, ⟨-100000000000000001000, -99999999999999999000⟩] ++
  [⟨104820031098881446947, 104820031098881448948⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨103677293885615709025, 103677293885615711026⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨102808116713969100349, 102808116713969102350⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨102145861414805029890, 102145861414805031891⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨101640621035244628148, 101640621035244630149⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨101254805899619524431, 101254805899619526432⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨100959983143875372673, 100959983143875374674⟩, ⟨-100000000000000001000, -99999999999999999000⟩]

theorem mem_unitMoms_16 :
    unitMoms_16.length = 42 ∧
    ∀ p (hp : p < 42), (unitMoms_16[p]'(Nat.lt_of_lt_of_eq hp rfl)).mem
      (∑ i ∈ Finset.range 16, (((i : ℝ) - (8 : ℝ)) / (8 : ℝ)) ^ p) := by
  have h := certify_unit_pows (L := 16) (ic := 8) (W := 8) (P := 41)
    (boxes := unitMoms_16) (by omega) (by decide +kernel)
  exact ⟨h.1, fun p hp => h.2 p (by omega)⟩

def unitMoms_8 : List IBox2 :=
  [⟨799999999999999999000, 800000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨274999999999999999000, 275000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨176562499999999999000, 176562500000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨138769531249999999000, 138769531250000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨120806884765624999000, 120806884765625001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨111458206176757811500, 111458206176757813500⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨106384110450744627906, 106384110450744629907⟩, ⟨-100000000000000001000, -99999999999999999000⟩] ++
  [⟨103575797379016875220, 103575797379016877221⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨102007570955902337027, 102007570955902339028⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨101128304965095593525, 101128304965095595526⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨100634433122831977835, 100634433122831979836⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨100356809026857262233, 100356809026857264234⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨100200690176440331379, 100200690176440333380⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨100112884498957032230, 100112884498957034231⟩, ⟨-100000000000000001000, -99999999999999999000⟩] ++
  [⟨100063496599340733372, 100063496599340735373⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨100035716604298517042, 100035716604298519043⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨100020090531710254398, 100020090531710256399⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨100011300909535102428, 100011300909535104429⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨100006356757975515870, 100006356757975517871⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨100003575675451732538, 100003575675451734539⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨100002011317214225439, 100002011317214227440⟩, ⟨-100000000000000001000, -99999999999999999000⟩]

theorem mem_unitMoms_8 :
    unitMoms_8.length = 42 ∧
    ∀ p (hp : p < 42), (unitMoms_8[p]'(Nat.lt_of_lt_of_eq hp rfl)).mem
      (∑ i ∈ Finset.range 8, (((i : ℝ) - (4 : ℝ)) / (4 : ℝ)) ^ p) := by
  have h := certify_unit_pows (L := 8) (ic := 4) (W := 4) (P := 41)
    (boxes := unitMoms_8) (by omega) (by decide +kernel)
  exact ⟨h.1, fun p hp => h.2 p (by omega)⟩

def unitMoms_4 : List IBox2 :=
  [⟨399999999999999999000, 400000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨149999999999999999000, 150000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨112499999999999999000, 112500000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨103124999999999999000, 103125000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨100781249999999999000, 100781250000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨100195312499999999000, 100195312500000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨100048828124999999000, 100048828125000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩] ++
  [⟨100012207031249999000, 100012207031250001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨100003051757812499000, 100003051757812501000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨100000762939453124000, 100000762939453126000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨100000190734863280250, 100000190734863282250⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨100000047683715819312, 100000047683715821313⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨100000011920928954078, 100000011920928956079⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨100000002980232237769, 100000002980232239770⟩, ⟨-100000000000000001000, -99999999999999999000⟩] ++
  [⟨100000000745058058692, 100000000745058060693⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨100000000186264513923, 100000000186264515924⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨100000000046566127730, 100000000046566129731⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨100000000011641531182, 100000000011641533183⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨100000000002910382045, 100000000002910384046⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨100000000000727594761, 100000000000727596762⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨100000000000181897940, 100000000000181899941⟩, ⟨-100000000000000001000, -99999999999999999000⟩]

theorem mem_unitMoms_4 :
    unitMoms_4.length = 42 ∧
    ∀ p (hp : p < 42), (unitMoms_4[p]'(Nat.lt_of_lt_of_eq hp rfl)).mem
      (∑ i ∈ Finset.range 4, (((i : ℝ) - (2 : ℝ)) / (2 : ℝ)) ^ p) := by
  have h := certify_unit_pows (L := 4) (ic := 2) (W := 2) (P := 41)
    (boxes := unitMoms_4) (by omega) (by decide +kernel)
  exact ⟨h.1, fun p hp => h.2 p (by omega)⟩

def unitMoms_2 : List IBox2 :=
  [⟨199999999999999999000, 200000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨99999999999999999000, 100000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨99999999999999999000, 100000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨99999999999999999000, 100000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨99999999999999999000, 100000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨99999999999999999000, 100000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨99999999999999999000, 100000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩] ++
  [⟨99999999999999999000, 100000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨99999999999999999000, 100000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨99999999999999999000, 100000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨99999999999999999000, 100000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨99999999999999999000, 100000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨99999999999999999000, 100000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨99999999999999999000, 100000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩] ++
  [⟨99999999999999999000, 100000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨99999999999999999000, 100000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨99999999999999999000, 100000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨99999999999999999000, 100000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨99999999999999999000, 100000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨99999999999999999000, 100000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩, ⟨99999999999999999000, 100000000000000001000⟩, ⟨-100000000000000001000, -99999999999999999000⟩]

theorem mem_unitMoms_2 :
    unitMoms_2.length = 42 ∧
    ∀ p (hp : p < 42), (unitMoms_2[p]'(Nat.lt_of_lt_of_eq hp rfl)).mem
      (∑ i ∈ Finset.range 2, (((i : ℝ) - (1 : ℝ)) / (1 : ℝ)) ^ p) := by
  have h := certify_unit_pows (L := 2) (ic := 1) (W := 1) (P := 41)
    (boxes := unitMoms_2) (by omega) (by decide +kernel)
  exact ⟨h.1, fun p hp => h.2 p (by omega)⟩

/-- Lookup precomputed `unitMoms` for powers of 2 (`L ∈ {1024, 512, 256, 128, 64, 32, 16, 8, 4, 2}`). -/
def unitMomsPow2 : ℕ → List IBox2
  | 1024 => unitMoms_1024
  | 512 => unitMoms_512
  | 256 => unitMoms_256
  | 128 => unitMoms_128
  | 64 => unitMoms_64
  | 32 => unitMoms_32
  | 16 => unitMoms_16
  | 8 => unitMoms_8
  | 4 => unitMoms_4
  | 2 => unitMoms_2
  | _ => []

end PowerOfTwoUnitMoms

section DampedAbelAndMidBand

/-- Absorb radial damping `Complex.exp (-(σ : ℂ))` into the coefficients of `genPoly`. -/
lemma genPoly_damp_eq (D : ℕ) (a : ℕ → ℝ) (σ : ℝ) (z : ℂ) :
    genPoly D a (Complex.exp (-(σ : ℂ)) * z) =
      genPoly D (fun j => a j * Real.exp (-σ * (j : ℝ))) z := by
  unfold genPoly
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_pow, ← Complex.exp_nat_mul]
  have hre : ((Real.exp (-σ * (j : ℝ)) : ℝ) : ℂ) = Complex.exp (((j : ℕ) : ℂ) * (-(σ : ℂ))) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [Complex.ofReal_mul, hre]; ring

/-- For `0 < q ≤ 1` and `‖z‖ = 1`, `√q * ‖1 - z‖ ≤ ‖1 - q * z‖`. -/
lemma norm_one_sub_mul_ge_sqrt {q : ℝ} (hq : 0 < q) {z : ℂ} (hz : ‖z‖ = 1) :
    Real.sqrt q * ‖(1 : ℂ) - z‖ ≤ ‖(1 : ℂ) - (q : ℂ) * z‖ := by
  have hsq : (Real.sqrt q * ‖(1 : ℂ) - z‖) ^ 2 ≤ ‖(1 : ℂ) - (q : ℂ) * z‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hq.le]
    have hnorm2 : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hz2 : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := hnorm2 z; rw [hz, one_pow] at this; linarith
    rw [hnorm2 ((1 : ℂ) - z), hnorm2 ((1 : ℂ) - (q : ℂ) * z)]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      Complex.mul_re, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    have hdiff : ((1 - q * z.re) ^ 2 + (0 - q * z.im) ^ 2) - q * ((1 - z.re) ^ 2 + (0 - z.im) ^ 2) =
        (1 - q) ^ 2 + (q ^ 2 - q) * (z.re ^ 2 + z.im ^ 2 - 1) := by ring
    rw [hz2, sub_self, mul_zero, add_zero] at hdiff
    linarith [sq_nonneg (1 - q)]
  have h1 : 0 ≤ Real.sqrt q * ‖(1 : ℂ) - z‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have h2 : 0 ≤ ‖(1 : ℂ) - (q : ℂ) * z‖ := norm_nonneg _
  nlinarith

/-- Helper: algebraic identity for `q`-shifted Abel summation on `genPoly (N + 1) a z`. -/
lemma mul_one_sub_q_genPoly (N : ℕ) (a : ℕ → ℝ) (q : ℝ) (z : ℂ) :
    ((1 : ℂ) - (q : ℂ) * z) * genPoly (N + 1) a z =
      (a 0 : ℂ) - (q : ℂ) * (a N : ℂ) * z ^ (N + 1) +
        z * genPoly N (fun j => a (j + 1) - q * a j) z := by
  induction N with
  | zero =>
      simp only [genPoly, Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
        Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, pow_one]
      ring
  | succ n ih =>
      have h1 : genPoly (n + 2) a z = genPoly (n + 1) a z + (a (n + 1) : ℂ) * z ^ (n + 1) := by
        unfold genPoly; rw [Finset.sum_range_succ]
      have h2 : genPoly (n + 1) (fun j => a (j + 1) - q * a j) z =
          genPoly n (fun j => a (j + 1) - q * a j) z +
            ((a (n + 1) - q * a n : ℝ) : ℂ) * z ^ n := by
        unfold genPoly; rw [Finset.sum_range_succ]
      rw [h1, h2, mul_add, ih]
      push_cast; ring

/-- Two-step `q`-shifted Abel bound for `genPoly (N + 1) a z` on the unit circle `‖z‖ = 1`:
`‖genPoly (N + 1) a z‖ ≤ ((|a 0| + q * |a N| + TV(b) / δ) / √q) / ‖1 - z‖`, where
`b j = a (j + 1) - q * a j` and `0 < δ ≤ ‖1 - z‖`. -/
theorem genPoly_norm_le_q_abel2 {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℝ) {q δ : ℝ}
    (hq : 0 < q) (hδ : 0 < δ) {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (hδz : δ ≤ ‖(1 : ℂ) - z‖) :
    let b : ℕ → ℝ := fun j => a (j + 1) - q * a j
    ‖genPoly (N + 1) a z‖ ≤
      ((|a 0| + q * |a N| +
        (|b 0| + |b (N - 1)| + ∑ j ∈ Finset.range (N - 1), |b (j + 1) - b j|) / δ) /
        Real.sqrt q) / ‖(1 : ℂ) - z‖ := by
  intro b
  have h1z_pos : 0 < ‖(1 : ℂ) - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz1))
  have h1qz_ge : Real.sqrt q * ‖(1 : ℂ) - z‖ ≤ ‖(1 : ℂ) - (q : ℂ) * z‖ :=
    norm_one_sub_mul_ge_sqrt hq hz
  have h1qz_pos : 0 < ‖(1 : ℂ) - (q : ℂ) * z‖ :=
    lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr hq) h1z_pos) h1qz_ge
  have hb_bd : ‖genPoly N b z‖ ≤
      (|b 0| + |b (N - 1)| + ∑ j ∈ Finset.range (N - 1), |b (j + 1) - b j|) / δ := by
    have h1 := genPoly_norm_le_tv_div hN b (by rw [hz]) hz1
    refine h1.trans (div_le_div_of_nonneg_left ?_ hδ hδz)
    positivity
  have hmul_norm : ‖((1 : ℂ) - (q : ℂ) * z) * genPoly (N + 1) a z‖ ≤
      |a 0| + q * |a N| +
        (|b 0| + |b (N - 1)| + ∑ j ∈ Finset.range (N - 1), |b (j + 1) - b j|) / δ := by
    rw [mul_one_sub_q_genPoly]
    calc ‖(a 0 : ℂ) - (q : ℂ) * (a N : ℂ) * z ^ (N + 1) + z * genPoly N b z‖
        ≤ ‖(a 0 : ℂ) - (q : ℂ) * (a N : ℂ) * z ^ (N + 1)‖ + ‖z * genPoly N b z‖ := norm_add_le _ _
      _ ≤ (‖(a 0 : ℂ)‖ + ‖(q : ℂ) * (a N : ℂ) * z ^ (N + 1)‖) + ‖z‖ * ‖genPoly N b z‖ := by
          exact add_le_add (norm_sub_le _ _) (norm_mul_le _ _)
      _ = |a 0| + q * |a N| + ‖genPoly N b z‖ := by
          rw [norm_mul, norm_mul, norm_pow, hz, one_pow, mul_one, one_mul,
            Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hq]
      _ ≤ _ := by linarith
  rw [norm_mul] at hmul_norm
  have hdiv1 : ‖genPoly (N + 1) a z‖ ≤
      (|a 0| + q * |a N| +
        (|b 0| + |b (N - 1)| + ∑ j ∈ Finset.range (N - 1), |b (j + 1) - b j|) / δ) /
      ‖(1 : ℂ) - (q : ℂ) * z‖ := (le_div_iff₀' h1qz_pos).mpr hmul_norm
  refine hdiv1.trans ?_
  rw [div_div]
  refine div_le_div_of_nonneg_left ?_ (mul_pos (Real.sqrt_pos.mpr hq) h1z_pos) h1qz_ge
  positivity

/-- Three-step Abel bound (`q = 1` applied twice) for `genPoly (N + 1) a z` on `‖z‖ = 1`:
useful for `w_2, w_3` and `e ≥ 1` where boundary values vanish at `j = 0`. -/
theorem genPoly_norm_le_abel3 {N : ℕ} (hN : 2 ≤ N) (a : ℕ → ℝ) {δ : ℝ}
    (hδ : 0 < δ) {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (hδz : δ ≤ ‖(1 : ℂ) - z‖) :
    let d1 : ℕ → ℝ := fun j => a (j + 1) - a j
    let d2 : ℕ → ℝ := fun j => d1 (j + 1) - d1 j
    ‖genPoly (N + 1) a z‖ ≤
      (|a 0| + |a N| +
        (|d1 0| + |d1 (N - 1)| +
          (|d2 0| + |d2 (N - 2)| + ∑ j ∈ Finset.range (N - 2), |d2 (j + 1) - d2 j|) / δ) / δ) /
        ‖(1 : ℂ) - z‖ := by
  intro d1 d2
  have h1z_pos : 0 < ‖(1 : ℂ) - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz1))
  have hN1 : N = (N - 1) + 1 := by omega
  have hd1_bd : ‖genPoly N d1 z‖ ≤
      (|d1 0| + |d1 (N - 1)| +
        (|d2 0| + |d2 (N - 2)| + ∑ j ∈ Finset.range (N - 2), |d2 (j + 1) - d2 j|) / δ) / δ := by
    have hq1 := genPoly_norm_le_q_abel2 (N := N - 1) (by omega) d1 (q := 1) (δ := δ)
      one_pos hδ hz hz1 hδz
    rw [← hN1] at hq1
    have hsub : N - 1 - 1 = N - 2 := by omega
    rw [hsub] at hq1
    dsimp only at hq1 ⊢
    simp only [one_mul, Real.sqrt_one, div_one] at hq1
    refine hq1.trans (div_le_div_of_nonneg_left ?_ hδ hδz)
    positivity
  have hmul_norm : ‖((1 : ℂ) - z) * genPoly (N + 1) a z‖ ≤
      |a 0| + |a N| +
        (|d1 0| + |d1 (N - 1)| +
          (|d2 0| + |d2 (N - 2)| + ∑ j ∈ Finset.range (N - 2), |d2 (j + 1) - d2 j|) / δ) / δ := by
    have hm := mul_one_sub_q_genPoly N a 1 z
    simp only [Complex.ofReal_one, one_mul] at hm
    rw [hm]
    calc ‖(a 0 : ℂ) - (a N : ℂ) * z ^ (N + 1) + z * genPoly N d1 z‖
        ≤ ‖(a 0 : ℂ) - (a N : ℂ) * z ^ (N + 1)‖ + ‖z * genPoly N d1 z‖ := norm_add_le _ _
      _ ≤ (‖(a 0 : ℂ)‖ + ‖(a N : ℂ) * z ^ (N + 1)‖) + ‖z‖ * ‖genPoly N d1 z‖ := by
          exact add_le_add (norm_sub_le _ _) (norm_mul_le _ _)
      _ = |a 0| + |a N| + ‖genPoly N d1 z‖ := by
          rw [norm_mul, norm_pow, hz, one_pow, mul_one, one_mul,
            Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ _ := by linarith
  rw [norm_mul] at hmul_norm
  exact (le_div_iff₀' h1z_pos).mpr hmul_norm

/-- Split the high-frequency tail `Finset.Ico K_freq (4 * K_oct)` at `K_mid`:
bounds `[K_freq, K_mid)` by `midHi / iScale2` and `[K_mid, 4 * K_oct]` by `hiTail / iScale2`,
yielding `hhi` for `hiScaled` whenever `2 * midHi + hiTail ≤ hiScaled`. -/
theorem inner2_hhi_split_mid_band {K_oct K_freq K_mid D : ℕ}
    (hK_fm : K_freq ≤ K_mid) (hK_mH : K_mid ≤ 4 * K_oct)
    {σ prefVal : ℝ} {sigRadNum sigRadDen : ℤ}
    (S : Fin 11 → Fin 11 → ℕ → ℝ)
    {midHi hiTail hiScaled : ℤ}
    (hmid : ∑ m ∈ Finset.Ico K_freq K_mid,
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            ((prefVal * Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) *
          genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m)‖ ≤
      (midHi : ℝ) / (iScale2 : ℝ))
    (htail : 2 * ∑ m ∈ Finset.Ico K_mid (4 * K_oct),
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            ((prefVal * Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) *
          genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m)‖ +
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            ((prefVal * Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ (4 * K_oct)) *
          genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ (4 * K_oct))‖ ≤
      (hiTail : ℝ) / (iScale2 : ℝ))
    (hsum : 2 * midHi + hiTail ≤ hiScaled) :
    2 * ∑ m ∈ Finset.Ico K_freq (4 * K_oct),
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            ((prefVal * Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) *
          genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m)‖ +
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            ((prefVal * Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ (4 * K_oct)) *
          genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ (4 * K_oct))‖ ≤
      (hiScaled : ℝ) / (iScale2 : ℝ) := by
  have hsplit : Finset.Ico K_freq (4 * K_oct) =
      Finset.Ico K_freq K_mid ∪ Finset.Ico K_mid (4 * K_oct) :=
    (Finset.Ico_union_Ico_eq_Ico hK_fm hK_mH).symm
  have hdisj : Disjoint (Finset.Ico K_freq K_mid) (Finset.Ico K_mid (4 * K_oct)) :=
    Finset.Ico_disjoint_Ico_consecutive K_freq K_mid (4 * K_oct)
  rw [hsplit, Finset.sum_union hdisj, mul_add, add_assoc]
  have hsc_pos : (0 : ℝ) < (iScale2 : ℝ) := by norm_num [iScale2]
  have hsumR : 2 * ((midHi : ℝ) / (iScale2 : ℝ)) + (hiTail : ℝ) / (iScale2 : ℝ) ≤ (hiScaled : ℝ) / (iScale2 : ℝ) := by
    rw [← mul_div_assoc, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hsc_pos.le
    exact_mod_cast hsum
  linarith [mul_le_mul_of_nonneg_left hmid (by norm_num : (0 : ℝ) ≤ 2)]

/-- Per-exponent (`e < 13`) Abel tail bound for `kind = 0` (`j = 0..4`) on `[K_mid, 4 * K_oct]`
using damped sequences `w_m(j) * exp(-σ * j)` (so `‖z‖ = 1` and `exp(39*σ/2) = 1`). -/
def evalInner2Kind0TVPerExp2 (c0 c1 : List IBox2) (s₁ s₂ : Fin 11) : IBox2 :=
  let es := expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)
  es.foldl (fun acc p =>
    let xs := List.replicate (39 - p.2.length) 0 ++ p.2
    let j01 : IBox2 × IBox2 := xs.foldl (fun st e =>
      let a0 := c0.getD e (IBox2.ofInt 0)
      let a1 := c1.getD e (IBox2.ofInt 0)
      (st.1.mulFast a0, (st.1.mulFast a1).add (st.2.mulFast a0))) (IBox2.ofInt 1, IBox2.ofInt 0)
    acc.add ((IBox2.ofInt (p.1 : ℤ)).mulFast j01.2)) (IBox2.ofInt 0)

/-- Per-exponent (`e < 13`) Abel tail bound for `kind = 2` (`j = 6`) on `[K_mid, 4 * K_oct]`. -/
def evalInner2Kind2TVPerExp2 (c0 c1 c2 c3 : List IBox2) (s₁ s₂ : Fin 11) : IBox2 :=
  let es := expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)
  es.foldl (fun acc p =>
    let xs := List.replicate (39 - p.2.length) 0 ++ p.2
    let j03 : IBox2 × IBox2 × IBox2 × IBox2 := xs.foldl (fun st e =>
      let a0 := c0.getD e (IBox2.ofInt 0)
      let a1 := c1.getD e (IBox2.ofInt 0)
      let a2 := c2.getD e (IBox2.ofInt 0)
      let a3 := c3.getD e (IBox2.ofInt 0)
      let b0 := st.1.mulFast a0
      let b1 := (st.1.mulFast a1).add (st.2.1.mulFast a0)
      let b2 := ((st.1.mulFast a2).add (st.2.1.mulFast a1)).add (st.2.2.1.mulFast a0)
      let b3 := (((st.1.mulFast a3).add (st.2.1.mulFast a2)).add
        (st.2.2.1.mulFast a1)).add (st.2.2.2.mulFast a0)
      (b0, b1, b2, b3)) (IBox2.ofInt 1, IBox2.ofInt 0, IBox2.ofInt 0, IBox2.ofInt 0)
    acc.add ((IBox2.ofInt (p.1 : ℤ)).mulFast j03.2.2.2)) (IBox2.ofInt 0)

end DampedAbelAndMidBand

section DirectVolterraResidualChecker

/-- A single polynomial piece on `(t0, t1]` with midpoint coefficients `Q` in `IBox2`
representing `evalPoly Q ((2 * x - (t0 + t1)) / (t1 - t0))`. -/
structure VolterraPiece2 where
  t0Num : ℤ
  t0Den : ℤ
  t1Num : ℤ
  t1Den : ℤ
  Q : List IBox2

open Classical in
/-- Evaluate a list of `VolterraPiece2` pieces as a real function on `ℝ`:
`0` for `x ≤ 0`, `exp(-θ * x)` for `0 < x ≤ a`, and the midpoint polynomial of the first
matching piece `(t0, t1]` for `x > a`. -/
noncomputable def evalVolterraPiecesR (a θ : ℝ) (pcs : List VolterraPiece2) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if x ≤ a then Real.exp (-θ * x)
  else
    match pcs.find? (fun p =>
      decide ((p.t0Num : ℝ) / (p.t0Den : ℝ) < x ∧ x ≤ (p.t1Num : ℝ) / (p.t1Den : ℝ))) with
    | some p =>
        let t0 : ℝ := (p.t0Num : ℝ) / (p.t0Den : ℝ)
        let t1 : ℝ := (p.t1Num : ℝ) / (p.t1Den : ℝ)
        evalPoly (p.Q.map (fun b => ((b.lo + b.hi : ℤ) : ℝ) / (2 * (iScale2 : ℝ))))
          ((2 * x - (t0 + t1)) / (t1 - t0))
    | none => 0

/-- Helper: midpoint of an `IBox2` lies in the `IBox2` whenever `lo ≤ hi`. -/
lemma IBox2.mem_mid {b : IBox2} (h : b.lo ≤ b.hi) :
    b.mem (((b.lo + b.hi : ℤ) : ℝ) / (2 * (iScale2 : ℝ))) := by
  have hsc : (0 : ℝ) < (iScale2 : ℝ) := by norm_num [iScale2]
  have hle : (b.lo : ℝ) ≤ (b.hi : ℝ) := by exact_mod_cast h
  constructor
  · rw [div_le_div_iff₀ hsc (by positivity)]; push_cast; nlinarith
  · rw [div_le_div_iff₀ (by positivity) hsc]; push_cast; nlinarith

/-- Check that a piece's midpoint polynomial encloses `kind0ScaledDensity a c θ` on `(t0, t1]`
with uniform error `errHi / iScale2`, yielding a `List IBox2` polynomial enclosure on `[-1, 1]`
suitable for `cellAvgPoly2` and `buildShellMomBlk2`. -/
def addConstErrToPoly2 (Q : List IBox2) (errHi : ℤ) : List IBox2 :=
  match Q with
  | [] => [⟨-errHi, errHi⟩]
  | c0 :: cs => ⟨c0.lo - errHi, c0.hi + errHi⟩ :: cs

lemma mem_addConstErrToPoly2 {Q : List IBox2} {errHi : ℤ} {q : List ℝ}
    (hQlen : Q.length = q.length)
    (hQ : ∀ i (hi : i < q.length), (Q[i]'(by omega)).mem (q[i]'hi))
    {u val : ℝ} (hval : |val - evalPoly q u| ≤ (errHi : ℝ) / (iScale2 : ℝ)) :
    ∃ q' : List ℝ, ∃ hlen : (addConstErrToPoly2 Q errHi).length = q'.length,
      (∀ i (hi : i < q'.length), ((addConstErrToPoly2 Q errHi)[i]'(by omega)).mem (q'[i]'hi)) ∧
      evalPoly q' u = val := by
  have hsc : (0 : ℝ) < (iScale2 : ℝ) := by norm_num [iScale2]
  cases Q with
  | nil =>
      cases q with
      | nil =>
          refine ⟨[val], rfl, ?_, by simp [evalPoly]⟩
          intro i hi
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          simp only [addConstErrToPoly2, List.getElem_cons_zero, evalPoly, sub_zero] at hval ⊢
          rw [abs_le] at hval
          exact ⟨by rw [Int.cast_neg, neg_div]; exact hval.1, hval.2⟩
      | cons _ _ => simp at hQlen
  | cons c0 cs =>
      cases q with
      | nil => simp at hQlen
      | cons a0 as =>
          refine ⟨(a0 + (val - evalPoly (a0 :: as) u)) :: as, ?_, ?_, ?_⟩
          · simp [addConstErrToPoly2]; exact Nat.succ.inj hQlen
          · intro i hi
            cases i with
            | zero =>
                simp only [addConstErrToPoly2, List.getElem_cons_zero]
                have h0 := hQ 0 (by simp)
                simp only [List.getElem_cons_zero] at h0
                rw [abs_le] at hval
                constructor
                · push_cast; rw [sub_div]; linarith [h0.1, hval.1]
                · push_cast; rw [add_div]; linarith [h0.2, hval.2]
            | succ k =>
                simp only [addConstErrToPoly2, List.getElem_cons_succ]
                exact hQ (k + 1) hi
          · simp [evalPoly]; ring

/-- Direct-Taylor piecewise enclosure of `kind0ScaledDensity a c θ` from `checkUniformVolterra2_sound`:
given `Q` satisfying the two-stage weighted residual bounds `ε₁, ε₂` and `IBox2` contraction checks
`checkVolterraContraction2_ibox`, every point `x ∈ (t0, t1]` in Stage 1 (`≤ X₁`) or Stage 2 (`≤ X₂`)
satisfies `|kind0ScaledDensity a c θ x - Q x| ≤ errHi / iScale2`. -/
theorem kind0_density_piece_enclosure_of_volterra {a c θ Δ dL₁ q₁ ε₁ dL₂ q₂ ε₂ X₁ X₂ err₁ err₂ : ℝ}
    (ha : 0 < a) (hac : a ≤ c) (hθ_nn : 0 ≤ θ) (hΔ : 0 < Δ)
    (haX₁ : a ≤ X₁) (hX₁₂ : X₁ ≤ X₂)
    (hdL₁ : 0 < dL₁) (hq₁ : q₁ < 1) (hε₁ : 0 ≤ ε₁)
    (hq₁_bd : ((1 - Real.exp (-(θ + dL₁) * a)) / (θ + dL₁) +
      (Real.exp (-dL₁ * a) - Real.exp (-dL₁ * c)) / dL₁) / a ≤ q₁)
    (hdL₂ : 0 < dL₂) (hq₂ : q₂ < 1) (hε₂ : 0 ≤ ε₂)
    (hq₂_bd : ((1 - Real.exp (-(θ + dL₂) * a)) / (θ + dL₂) +
      (Real.exp (-dL₂ * a) - Real.exp (-dL₂ * c)) / dL₂) / X₁ ≤ q₂)
    (Q : ℝ → ℝ) (hQ_meas : Measurable Q)
    (hQ_nonpos : ∀ x ≤ 0, Q x = 0)
    (hQ_low : ∀ x, 0 < x → x ≤ a → Q x = Real.exp (-θ * x))
    (hQ_bdd : ∃ C : ℝ, ∀ x ∈ Set.Ioc 0 X₂, |Q x| ≤ C)
    (hres₁ : ∀ x ∈ Set.Ioc a X₁, Real.exp (-dL₁ * x) * |scaledVolterraOp a c θ Q x - Q x| ≤ ε₁)
    (hres₂ : ∀ x ∈ Set.Ioc X₁ X₂, Real.exp (-dL₂ * x) * |scaledVolterraOp a c θ Q x - Q x| ≤ ε₂)
    (herr₁ : (ε₁ / (1 - q₁)) * Real.exp (dL₁ * X₁) ≤ err₁)
    (herr₂ : max ((ε₁ / (1 - q₁)) * Real.exp (dL₁ * X₁)) (ε₂ / (1 - q₂)) *
      Real.exp (dL₂ * X₂) ≤ err₂) :
    (∀ x ≤ X₁, |kind0ScaledDensity a c θ x - Q x| ≤ err₁) ∧
    (∀ x ≤ X₂, |kind0ScaledDensity a c θ x - Q x| ≤ err₂) := by
  have h := checkUniformVolterra2_sound ha hac hθ_nn hΔ haX₁ hX₁₂ hdL₁ hq₁ hε₁ hq₁_bd
    hdL₂ hq₂ hε₂ hq₂_bd Q hQ_meas hQ_nonpos hQ_low hQ_bdd hres₁ hres₂
  exact ⟨fun x hx => (h.1 x hx).trans herr₁, fun x hx => (h.2 x hx).trans herr₂⟩

end DirectVolterraResidualChecker


section Inner2RadFast

private lemma finRange11_getD_eq {α : Type} (f : Fin 11 → α) (d : α) (s : Fin 11) :
    ((List.finRange 11).map f).getD s.1 d = f s := by
  have hlen : s.1 < ((List.finRange 11).map f).length := by simp [s.2]
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_map, List.getElem_finRange]
  rfl

private lemma foldl_congr_mem_i2 {α β : Type} (xs : List β) (f g : α → β → α)
    (h : ∀ acc, ∀ x ∈ xs, f acc x = g acc x) (init : α) :
    xs.foldl f init = xs.foldl g init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h init x List.mem_cons_self]
    exact ih (fun acc y hy => h acc y (List.mem_cons_of_mem x hy)) _

/-- Materialized, hoisted fast evaluator equivalent to `evalInner2RadBlockQuad2`:
computes `k012PolyBoxData`, `momsMat`, `expB`, `expRc`, `polyErrMat`, and `pBoundMat` ONCE per block,
and `zHi`, `expZHi`, `taylorFactor`, `expJc` ONCE per frequency. -/
def powSumShifted2Fast (P L jc_rel W : ℕ) : List IBox2 :=
  let pt := pascalTable P
  let raw := powSumRecFast pt P 25 L
  (List.range (P + 1)).map (fun p =>
    let row := pt.getD p []
    let num : ℤ := (List.range (p + 1)).foldl (fun acc r =>
      acc + ((row.getD r 0 : ℕ) : ℤ) * (-(jc_rel : ℤ)) ^ (p - r) * ((raw.getD r 0 : ℕ) : ℤ)) 0
    IBox2.ofRat num ((W : ℤ) ^ p))

lemma powSumShifted2Fast_eq (P L jc_rel W : ℕ) :
    powSumShifted2Fast P L jc_rel W = powSumShifted2 P L jc_rel W := by
  unfold powSumShifted2Fast powSumShifted2
  dsimp only
  rw [powSumRecFast_eq]
  refine List.map_congr_left (fun p hp => ?_)
  have hp' : p ≤ P := by have := List.mem_range.mp hp; omega
  congr 1
  refine foldl_congr_mem_i2 (List.range (p + 1)) _ _ (fun acc r _ => ?_) 0
  rw [pascalTable_getD hp']

structure Inner2RadPre where
  expRc : IBox2
  factNt : ℕ
  momsMatList : List (List (List IBox2))
  polyErrMat : List (List ℤ)
  pBoundMat : List (List IBox2)

def evalInner2RadWithPre (blk : Inner2RadBlk) (K_oct Nt : ℕ)
    (sigRadNum sigRadDen : ℤ) (pre : Inner2RadPre)
    (freqG : List (ℕ × List (List CBox2))) : IBox2 :=
  match pre with
  | ⟨expRc, factNt, momsMatList, polyErrMat, pBoundMat⟩ =>
    freqG.foldl (fun acc entry =>
      let m := entry.1
      let G := entry.2
      let cs := IBox2.cosSinOctant2 K_oct (m * blk.rc)
      let expJc := CBox2.ofPolar expRc cs.1 cs.2.neg
      let basis := evalBasis2 (radialWindowStepBox2 K_oct m blk.W sigRadNum sigRadDen) Nt
      let zHi := radStepNormHi2 K_oct m blk.W sigRadNum sigRadDen
      let expZHi := expSplit2Fast zHi.hi iScale2
      let taylorFactor := ((zHi.pow Nt).divNat factNt).mulFast expZHi
      let mSum : IBox2 := (List.finRange 11).foldl (fun acc1 s₁ =>
        let mRow := momsMatList.getD s₁.1 []
        let peRow := polyErrMat.getD s₁.1 []
        let pbRow := pBoundMat.getD s₁.1 []
        (List.finRange 11).foldl (fun acc2 s₂ =>
          if s₁.1 ≤ s₂.1 then
            let err := peRow.getD s₂.1 0 + max 0 ((pbRow.getD s₂.1 (IBox2.ofInt 0)).mulFast taylorFactor).hi
            let qBox := evalBlockFromBasis2 expJc (mRow.getD s₂.1 []) basis err
            let gBox := if s₁ = s₂ then cmatGet2 G s₁ s₂
                        else (cmatGet2 G s₁ s₂).add (cmatGet2 G s₂ s₁)
            acc2.add (qBox.mulFast gBox).re
          else acc2) acc1) (IBox2.ofInt 0)
      let wt : ℤ := if m = 0 then 1 else 2
      acc.add (mSum.mulFast (IBox2.ofInt wt))) (IBox2.ofInt 0)

def evalInner2RadBlockQuad2FastWithRData (blk : Inner2RadBlk)
    (rData : List (List IBox × ℤ × ℤ)) (K_oct Nt : ℕ)
    (sigRadNum sigRadDen : ℤ) (freqG : List (ℕ × List (List CBox2))) : IBox2 :=
  let L_poly : ℕ := 10
  let p2List : List (List IBox2) := rData.map (fun x => x.1.map IBox2.ofIBox)
  let e1List : List ℤ := rData.map (fun x => x.2.1)
  let e2List : List ℤ := rData.map (fun x => x.2.2)
  let S := powSumShifted2Fast (Nt + 2 * L_poly - 2) (blk.b - blk.a) (blk.rc - blk.a) blk.W
  let momsMatList : List (List (List IBox2)) :=
    (List.finRange 11).map (fun s₁ =>
      (List.finRange 11).map (fun s₂ =>
        if s₁.1 ≤ s₂.1 then
          polyMoments2 (radPolyMul2 (p2List.getD s₁.1 []) (p2List.getD s₂.1 [])) S Nt
        else []))
  let len : ℤ := ((blk.b - blk.a : ℕ) : ℤ)
  let expB := expSplit2Fast (sigRadNum * (blk.b : ℤ)) sigRadDen
  let expRc := expSplit2Fast (sigRadNum * (blk.rc : ℤ)) sigRadDen
  let factNt := Nat.factorial Nt
  let polyErrMat : List (List ℤ) :=
    (List.finRange 11).map (fun s₁ =>
      let e1 := e1List.getD s₁.1 0
      let B1 := e2List.getD s₁.1 0
      (List.finRange 11).map (fun s₂ =>
        if s₁.1 ≤ s₂.1 then
          let e2 := e1List.getD s₂.1 0
          let B2 := e2List.getD s₂.1 0
          let polyErrBox : IBox2 :=
            (IBox2.ofRat (len * (e1 * B2 + (B1 + e1) * e2)) 1000000000000000000000000000000000000).mulFast expB
          max 0 polyErrBox.hi
        else 0))
  let pBoundMat : List (List IBox2) :=
    (List.finRange 11).map (fun s₁ =>
      let e1 := e1List.getD s₁.1 0
      let B1 := e2List.getD s₁.1 0
      (List.finRange 11).map (fun s₂ =>
        if s₁.1 ≤ s₂.1 then
          let e2 := e1List.getD s₂.1 0
          let B2 := e2List.getD s₂.1 0
          expRc.mulFast (IBox2.ofRat (len * ((B1 + e1) * (B2 + e2))) 1000000000000000000000000000000000000)
        else IBox2.ofInt 0))
  evalInner2RadWithPre blk K_oct Nt sigRadNum sigRadDen
    ⟨expRc, factNt, momsMatList, polyErrMat, pBoundMat⟩ freqG

private lemma expPosConjRoot2_eq_fast (K_oct m rc : ℕ) (sigRadNum sigRadDen : ℤ) :
    CBox2.ofPolar (expSplit2Fast (sigRadNum * (rc : ℤ)) sigRadDen)
      (IBox2.cosSinOctant2 K_oct (m * rc)).1 (IBox2.cosSinOctant2 K_oct (m * rc)).2.neg =
    CBox2.expPosConjRoot2 K_oct m rc sigRadNum sigRadDen := by
  unfold CBox2.expPosConjRoot2
  dsimp only
  rw [expSplit2Fast_eq]

private lemma radPairBlockErr2_eq_fast (a b rc W K_oct m Nt : ℕ)
    (sigRadNum sigRadDen e1 B1 e2 B2 : ℤ) :
    let len : ℤ := ((b - a : ℕ) : ℤ)
    let expB := expSplit2Fast (sigRadNum * (b : ℤ)) sigRadDen
    let expRc := expSplit2Fast (sigRadNum * (rc : ℤ)) sigRadDen
    let zHi := radStepNormHi2 K_oct m W sigRadNum sigRadDen
    let expZHi := expSplit2Fast zHi.hi iScale2
    let taylorFactor := ((zHi.pow Nt).divNat (Nat.factorial Nt)).mulFast expZHi
    let polyErrBox : IBox2 :=
      (IBox2.ofRat (len * (e1 * B2 + (B1 + e1) * e2))
        1000000000000000000000000000000000000).mulFast expB
    let pBoundBox : IBox2 :=
      expRc.mulFast (IBox2.ofRat (len * ((B1 + e1) * (B2 + e2)))
        1000000000000000000000000000000000000)
    max 0 polyErrBox.hi + max 0 (pBoundBox.mulFast taylorFactor).hi =
      radPairBlockErr2 a b rc W K_oct m Nt sigRadNum sigRadDen e1 B1 e2 B2 := by
  unfold radPairBlockErr2
  dsimp only
  rw [expSplit2Fast_eq, expSplit2Fast_eq, expSplit2Fast_eq]

private lemma list_map_getD_eq {α β : Type} (l : List α) (f : α → β) (da : α) (db : β)
    (i : ℕ) (hi : i < l.length) :
    (l.map f).getD i db = f (l.getD i da) := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getD_eq_getElem _ _ hi]

private lemma evalInner2RadBlockQuad2Fast_loop_eq (blk : Inner2RadBlk) (K_oct Nt : ℕ)
    (sigRadNum sigRadDen : ℤ) (freqG : List (ℕ × List (List CBox2)))
    (expRc : IBox2) (factNt : ℕ)
    (momsMatList : List (List (List IBox2)))
    (polyErrMat : List (List ℤ))
    (pBoundMat : List (List IBox2))
    (momsMat : Fin 11 → Fin 11 → List IBox2)
    (errK kMax : Fin 11 → ℤ)
    (hexpRc : expRc = expSplit2Fast (sigRadNum * (blk.rc : ℤ)) sigRadDen)
    (hfactNt : factNt = Nat.factorial Nt)
    (hmoms : ∀ s₁ s₂ : Fin 11, s₁.1 ≤ s₂.1 →
      (momsMatList.getD s₁.1 []).getD s₂.1 [] = momsMat s₁ s₂)
    (herr : ∀ (m : ℕ) (s₁ s₂ : Fin 11), s₁.1 ≤ s₂.1 →
      let zHi := radStepNormHi2 K_oct m blk.W sigRadNum sigRadDen
      let expZHi := expSplit2Fast zHi.hi iScale2
      let taylorFactor := ((zHi.pow Nt).divNat factNt).mulFast expZHi
      (polyErrMat.getD s₁.1 []).getD s₂.1 0 +
        max 0 (((pBoundMat.getD s₁.1 []).getD s₂.1 (IBox2.ofInt 0)).mulFast taylorFactor).hi =
      radPairBlockErr2 blk.a blk.b blk.rc blk.W K_oct m Nt sigRadNum sigRadDen
        (errK s₁) (kMax s₁) (errK s₂) (kMax s₂)) :
    freqG.foldl (fun acc entry =>
      let m := entry.1
      let G := entry.2
      let cs := IBox2.cosSinOctant2 K_oct (m * blk.rc)
      let expJc := CBox2.ofPolar expRc cs.1 cs.2.neg
      let basis := evalBasis2 (radialWindowStepBox2 K_oct m blk.W sigRadNum sigRadDen) Nt
      let zHi := radStepNormHi2 K_oct m blk.W sigRadNum sigRadDen
      let expZHi := expSplit2Fast zHi.hi iScale2
      let taylorFactor := ((zHi.pow Nt).divNat factNt).mulFast expZHi
      let mSum : IBox2 := (List.finRange 11).foldl (fun acc1 s₁ =>
        let mRow := momsMatList.getD s₁.1 []
        let peRow := polyErrMat.getD s₁.1 []
        let pbRow := pBoundMat.getD s₁.1 []
        (List.finRange 11).foldl (fun acc2 s₂ =>
          if s₁.1 ≤ s₂.1 then
            let err := peRow.getD s₂.1 0 + max 0 ((pbRow.getD s₂.1 (IBox2.ofInt 0)).mulFast taylorFactor).hi
            let qBox := evalBlockFromBasis2 expJc (mRow.getD s₂.1 []) basis err
            let gBox := if s₁ = s₂ then cmatGet2 G s₁ s₂
                        else (cmatGet2 G s₁ s₂).add (cmatGet2 G s₂ s₁)
            acc2.add (qBox.mulFast gBox).re
          else acc2) acc1) (IBox2.ofInt 0)
      let wt : ℤ := if m = 0 then 1 else 2
      acc.add (mSum.mulFast (IBox2.ofInt wt))) (IBox2.ofInt 0) =
    freqG.foldl (fun acc entry =>
      let m := entry.1
      let G := entry.2
      let expJc := CBox2.expPosConjRoot2 K_oct m blk.rc sigRadNum sigRadDen
      let basis := evalBasis2 (radialWindowStepBox2 K_oct m blk.W sigRadNum sigRadDen) Nt
      let mSum : IBox2 := (List.finRange 11).foldl (fun acc1 s₁ =>
        (List.finRange 11).foldl (fun acc2 s₂ =>
          if s₁.1 ≤ s₂.1 then
            let err := radPairBlockErr2 blk.a blk.b blk.rc blk.W K_oct m Nt sigRadNum sigRadDen
              (errK s₁) (kMax s₁) (errK s₂) (kMax s₂)
            let qBox := evalBlockFromBasis2 expJc (momsMat s₁ s₂) basis err
            let gBox := if s₁ = s₂ then cmatGet2 G s₁ s₂
                        else (cmatGet2 G s₁ s₂).add (cmatGet2 G s₂ s₁)
            acc2.add (qBox.mulFast gBox).re
          else acc2) acc1) (IBox2.ofInt 0)
      let wt : ℤ := if m = 0 then 1 else 2
      acc.add (mSum.mulFast (IBox2.ofInt wt))) (IBox2.ofInt 0) := by
  subst hexpRc hfactNt
  refine foldl_congr_mem_i2 freqG _ _ (fun acc entry _ => ?_) _
  dsimp only
  refine congrArg (acc.add ·) (congrArg (fun x : IBox2 => x.mulFast (IBox2.ofInt (if entry.1 = 0 then 1 else 2))) ?_)
  refine foldl_congr_mem_i2 (List.finRange 11) _ _ (fun acc1 s₁ _ => ?_) _
  refine foldl_congr_mem_i2 (List.finRange 11) _ _ (fun acc2 s₂ _ => ?_) _
  by_cases hle : s₁.1 ≤ s₂.1
  · simp only [if_pos hle]
    refine congrArg (acc2.add ·) (congrArg CBox2.re (congrArg (fun q : CBox2 => q.mulFast _) ?_))
    rw [expPosConjRoot2_eq_fast, hmoms s₁ s₂ hle, herr entry.1 s₁ s₂ hle]
  · simp only [if_neg hle]

def evalInner2RadBlockQuad2Fast (blk : Inner2RadBlk) (K_oct Nt : ℕ)
    (sigRadNum sigRadDen : ℤ) (freqG : List (ℕ × List (List CBox2))) : IBox2 :=
  evalInner2RadBlockQuad2FastWithRData blk
    (k012PolyBoxDataMR blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2
      blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2
      blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2
      blk.a blk.b blk.rc blk.W 10)
    K_oct Nt sigRadNum sigRadDen freqG

theorem evalInner2RadBlockQuad2FastWithRData_eq (blk : Inner2RadBlk)
    (rData : List (List IBox × ℤ × ℤ)) (K_oct Nt : ℕ)
    (sigRadNum sigRadDen : ℤ) (freqG : List (ℕ × List (List CBox2)))
    (hr : rData = k012PolyBoxDataMR blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2
      blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2
      blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2
      blk.a blk.b blk.rc blk.W 10) :
    evalInner2RadBlockQuad2FastWithRData blk rData K_oct Nt sigRadNum sigRadDen freqG =
    evalInner2RadBlockQuad2 blk K_oct Nt sigRadNum sigRadDen freqG := by
  subst hr
  unfold evalInner2RadBlockQuad2FastWithRData evalInner2RadWithPre evalInner2RadBlockQuad2
  dsimp only
  set rData := k012PolyBoxDataMR blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2
    blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2
    blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2
    blk.a blk.b blk.rc blk.W 10
  set r012 := k012PolyBoxMR blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2
    blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2
    blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2
    blk.a blk.b blk.rc blk.W 10
  have hlen : rData.length = 11 := k012PolyBoxDataMR_len ..
  have hget : ∀ s : Fin 11, rData.getD s.1 ([], 0, 0) = (r012.1 s, r012.2.1 s, r012.2.2 s) :=
    fun _ => rfl
  have hp2 : ∀ s : Fin 11, (rData.map (fun x => x.1.map IBox2.ofIBox)).getD s.1 [] =
      (r012.1 s).map IBox2.ofIBox := fun s => by
    have hs : s.1 < rData.length := by have := s.2; omega
    rw [list_map_getD_eq rData _ ([], 0, 0) [] s.1 hs, hget s]
  have he1 : ∀ s : Fin 11, (rData.map (fun x => x.2.1)).getD s.1 0 = r012.2.1 s := fun s => by
    have hs : s.1 < rData.length := by have := s.2; omega
    rw [list_map_getD_eq rData _ ([], 0, 0) 0 s.1 hs, hget s]
  have he2 : ∀ s : Fin 11, (rData.map (fun x => x.2.2)).getD s.1 0 = r012.2.2 s := fun s => by
    have hs : s.1 < rData.length := by have := s.2; omega
    rw [list_map_getD_eq rData _ ([], 0, 0) 0 s.1 hs, hget s]
  refine evalInner2RadBlockQuad2Fast_loop_eq blk K_oct Nt sigRadNum sigRadDen freqG
    _ _ _ _ _ _ _ _ rfl rfl ?_ ?_
  · intro s₁ s₂ hle
    rw [finRange11_getD_eq, finRange11_getD_eq, if_pos hle, hp2 s₁, hp2 s₂, powSumShifted2Fast_eq]
  · intro m s₁ s₂ hle
    rw [finRange11_getD_eq, finRange11_getD_eq, if_pos hle,
        finRange11_getD_eq, finRange11_getD_eq, if_pos hle,
        he1 s₁, he2 s₁, he1 s₂, he2 s₂]
    exact radPairBlockErr2_eq_fast blk.a blk.b blk.rc blk.W K_oct m Nt sigRadNum sigRadDen
      (r012.2.1 s₁) (r012.2.2 s₁) (r012.2.1 s₂) (r012.2.2 s₂)

theorem evalInner2RadBlockQuad2Fast_eq (blk : Inner2RadBlk) (K_oct Nt : ℕ)
    (sigRadNum sigRadDen : ℤ) (freqG : List (ℕ × List (List CBox2))) :
    evalInner2RadBlockQuad2Fast blk K_oct Nt sigRadNum sigRadDen freqG =
    evalInner2RadBlockQuad2 blk K_oct Nt sigRadNum sigRadDen freqG :=
  evalInner2RadBlockQuad2FastWithRData_eq blk _ K_oct Nt sigRadNum sigRadDen freqG rfl


private lemma foldl_ibox2_add_shift {α : Type} (f : α → IBox2) (xs : List α) (a : IBox2) :
    xs.foldl (fun acc x => acc.add (f x)) a =
    a.add (xs.foldl (fun acc x => acc.add (f x)) (IBox2.ofInt 0)) := by
  induction xs generalizing a with
  | nil => cases a; simp [IBox2.add, IBox2.ofInt]
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (a := (IBox2.ofInt 0).add (f x))]
    cases a; cases f x; cases (xs.foldl (fun acc x => acc.add (f x)) (IBox2.ofInt 0))
    simp [IBox2.add, IBox2.ofInt]; omega

private lemma foldl_ibox2_add_hi_le {α : Type} (f g h : α → IBox2) (xs : List α)
    (hstep : ∀ x ∈ xs, (f x).hi ≤ (g x).hi + (h x).hi) (a b c : IBox2) (habc : a.hi ≤ b.hi + c.hi) :
    (xs.foldl (fun acc x => acc.add (f x)) a).hi ≤
    (xs.foldl (fun acc x => acc.add (g x)) b).hi + (xs.foldl (fun acc x => acc.add (h x)) c).hi := by
  induction xs generalizing a b c with
  | nil => exact habc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih (fun y hy => hstep y (List.mem_cons_of_mem x hy))
    have hx := hstep x (List.mem_cons_self ..)
    simp only [IBox2.add]; omega

private lemma ibox2_mulFast_ofInt_hi (a : IBox2) (wt : ℤ) (hwt : 0 ≤ wt) :
    (a.mulFast (IBox2.ofInt wt)).hi = max a.lo a.hi * wt := by
  unfold IBox2.mulFast IBox2.ofInt
  dsimp only
  simp only [intMaxFast_eq, cdivNat_eq_intDivCeil _ iScale2Nat_pos, iScale2Nat_cast]
  have h1 : max (max (a.lo * (wt * iScale2)) (a.lo * (wt * iScale2)))
      (max (a.hi * (wt * iScale2)) (a.hi * (wt * iScale2))) = (max a.lo a.hi * wt) * iScale2 := by
    simp only [max_self]
    have hs : (0 : ℤ) ≤ wt * iScale2 := mul_nonneg hwt (by unfold iScale2; norm_num)
    rw [← max_mul_of_nonneg _ _ hs]; ring
  rw [h1]
  unfold intDivCeil
  have hs_ne : (iScale2 : ℤ) ≠ 0 := by unfold iScale2; norm_num
  rw [← neg_mul, Int.mul_ediv_cancel _ hs_ne, neg_neg]

private lemma ibox2_add_mulFast_ofInt_hi (a b : IBox2) (wt : ℤ) (hwt : 0 ≤ wt) :
    ((a.add b).mulFast (IBox2.ofInt wt)).hi ≤
    (a.mulFast (IBox2.ofInt wt)).hi + (b.mulFast (IBox2.ofInt wt)).hi := by
  rw [ibox2_mulFast_ofInt_hi _ wt hwt, ibox2_mulFast_ofInt_hi _ wt hwt, ibox2_mulFast_ofInt_hi _ wt hwt]
  cases a with | mk alo ahi =>
  cases b with | mk blo bhi =>
  simp only [IBox2.add]
  have hmax : max (alo + blo) (ahi + bhi) ≤ max alo ahi + max blo bhi :=
    max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
           (add_le_add (le_max_right _ _) (le_max_right _ _))
  nlinarith

private lemma foldl_filterMap_if {α β γ : Type} (l : List α) (p : α → Prop) [DecidablePred p]
    (g : α → β) (f : γ → β → γ) (a : γ) :
    (l.filterMap (fun x => if p x then some (g x) else none)).foldl f a =
    l.foldl (fun acc x => if p x then f acc (g x) else acc) a := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, List.foldl_cons]
    split_ifs with hp
    · simp only [List.foldl_cons]; exact ih _
    · exact ih _

private lemma foldl_congr_eq {α β : Type} (l : List α) (f g : β → α → β) (a : β)
    (h : ∀ b x, x ∈ l → f b x = g b x) :
    l.foldl f a = l.foldl g a := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h a x (List.mem_cons_self ..)]
    exact ih _ (fun b y hy => h b y (List.mem_cons_of_mem x hy))

private lemma foldl_nested_ibox2_shift {α β : Type} (l : List (α × List β))
    (g : α → β → IBox2) (a : IBox2) :
    l.foldl (fun acc1 rd => rd.2.foldl (fun acc2 pd => acc2.add (g rd.1 pd)) acc1) a =
    a.add (l.foldl (fun acc1 rd => rd.2.foldl (fun acc2 pd => acc2.add (g rd.1 pd)) acc1) (IBox2.ofInt 0)) := by
  induction l generalizing a with
  | nil => cases a; simp [IBox2.add, IBox2.ofInt]
  | cons rd rest ih =>
    simp only [List.foldl_cons]
    rw [foldl_ibox2_add_shift, ih, ih (a := rd.2.foldl (fun acc2 pd => acc2.add (g rd.1 pd)) (IBox2.ofInt 0))]
    cases a; cases (rd.2.foldl (fun acc2 pd => acc2.add (g rd.1 pd)) (IBox2.ofInt 0))
    cases (rest.foldl (fun acc1 rd => rd.2.foldl (fun acc2 pd => acc2.add (g rd.1 pd)) acc1) (IBox2.ofInt 0))
    simp [IBox2.add]; omega

def evalInner2RadBlockQuad2Rows (blk : Inner2RadBlk)
    (rData : List (List IBox × ℤ × ℤ)) (K_oct Nt : ℕ)
    (sigRadNum sigRadDen : ℤ) (rows : List (Fin 11))
    (freqG : List (ℕ × List (List CBox2))) : IBox2 :=
  let L_poly : ℕ := 10
  let p2List : List (List IBox2) := rData.map (fun x => x.1.map IBox2.ofIBox)
  let e1List : List ℤ := rData.map (fun x => x.2.1)
  let e2List : List ℤ := rData.map (fun x => x.2.2)
  let S := powSumShifted2Fast (Nt + 2 * L_poly - 2) (blk.b - blk.a) (blk.rc - blk.a) blk.W
  let len : ℤ := ((blk.b - blk.a : ℕ) : ℤ)
  let expB := expSplit2Fast (sigRadNum * (blk.b : ℤ)) sigRadDen
  let expRc := expSplit2Fast (sigRadNum * (blk.rc : ℤ)) sigRadDen
  let factNt := Nat.factorial Nt
  let rowData : List (Fin 11 × List (Fin 11 × List IBox2 × ℤ × IBox2)) :=
    rows.map (fun s₁ =>
      let p1 := p2List.getD s₁.1 []
      let e1 := e1List.getD s₁.1 0
      let B1 := e2List.getD s₁.1 0
      (s₁, (List.finRange 11).filterMap (fun s₂ =>
        if s₁.1 ≤ s₂.1 then
          let moms := polyMoments2 (radPolyMul2 p1 (p2List.getD s₂.1 [])) S Nt
          let e2 := e1List.getD s₂.1 0
          let B2 := e2List.getD s₂.1 0
          let pe := max 0 ((IBox2.ofRat (len * (e1 * B2 + (B1 + e1) * e2)) 1000000000000000000000000000000000000).mulFast expB).hi
          let pb := expRc.mulFast (IBox2.ofRat (len * ((B1 + e1) * (B2 + e2))) 1000000000000000000000000000000000000)
          some (s₂, moms, pe, pb)
        else none)))
  freqG.foldl (fun acc entry =>
    let m := entry.1
    let G := entry.2
    let cs := IBox2.cosSinOctant2 K_oct (m * blk.rc)
    let expJc := CBox2.ofPolar expRc cs.1 cs.2.neg
    let basis := evalBasis2 (radialWindowStepBox2 K_oct m blk.W sigRadNum sigRadDen) Nt
    let zHi := radStepNormHi2 K_oct m blk.W sigRadNum sigRadDen
    let expZHi := expSplit2Fast zHi.hi iScale2
    let taylorFactor := ((zHi.pow Nt).divNat factNt).mulFast expZHi
    let mSum : IBox2 := rowData.foldl (fun acc1 rd =>
      rd.2.foldl (fun acc2 pd =>
        acc2.add ((evalBlockFromBasis2 expJc pd.2.1 basis
          (pd.2.2.1 + max 0 (pd.2.2.2.mulFast taylorFactor).hi)).mulFast
          (if rd.1 = pd.1 then cmatGet2 G rd.1 pd.1
           else (cmatGet2 G rd.1 pd.1).add (cmatGet2 G pd.1 rd.1))).re) acc1) (IBox2.ofInt 0)
    let wt : ℤ := if m = 0 then 1 else 2
    acc.add (mSum.mulFast (IBox2.ofInt wt))) (IBox2.ofInt 0)

lemma evalInner2RadBlockQuad2Rows_all (blk : Inner2RadBlk)
    (rData : List (List IBox × ℤ × ℤ)) (K_oct Nt : ℕ)
    (sigRadNum sigRadDen : ℤ) (freqG : List (ℕ × List (List CBox2))) :
    evalInner2RadBlockQuad2Rows blk rData K_oct Nt sigRadNum sigRadDen (List.finRange 11) freqG =
    evalInner2RadBlockQuad2FastWithRData blk rData K_oct Nt sigRadNum sigRadDen freqG := by
  unfold evalInner2RadBlockQuad2Rows evalInner2RadBlockQuad2FastWithRData evalInner2RadWithPre
  dsimp only
  apply foldl_congr_eq
  intro acc entry _
  dsimp only
  have hm :
      ((List.finRange 11).map (fun s₁ =>
        (s₁, (List.finRange 11).filterMap (fun s₂ =>
          if s₁.1 ≤ s₂.1 then
            some (s₂,
              polyMoments2 (radPolyMul2 ((rData.map (fun x => x.1.map IBox2.ofIBox)).getD s₁.1 [])
                ((rData.map (fun x => x.1.map IBox2.ofIBox)).getD s₂.1 []))
                (powSumShifted2Fast (Nt + 2 * 10 - 2) (blk.b - blk.a) (blk.rc - blk.a) blk.W) Nt,
              max 0 ((IBox2.ofRat (((blk.b - blk.a : ℕ) : ℤ) * ((rData.map (fun x => x.2.1)).getD s₁.1 0 * (rData.map (fun x => x.2.2)).getD s₂.1 0 + ((rData.map (fun x => x.2.2)).getD s₁.1 0 + (rData.map (fun x => x.2.1)).getD s₁.1 0) * (rData.map (fun x => x.2.1)).getD s₂.1 0)) 1000000000000000000000000000000000000).mulFast (expSplit2Fast (sigRadNum * (blk.b : ℤ)) sigRadDen)).hi,
              (expSplit2Fast (sigRadNum * (blk.rc : ℤ)) sigRadDen).mulFast (IBox2.ofRat (((blk.b - blk.a : ℕ) : ℤ) * (((rData.map (fun x => x.2.2)).getD s₁.1 0 + (rData.map (fun x => x.2.1)).getD s₁.1 0) * ((rData.map (fun x => x.2.2)).getD s₂.1 0 + (rData.map (fun x => x.2.1)).getD s₂.1 0))) 1000000000000000000000000000000000000))
          else none)))).foldl (fun acc1 rd =>
        rd.2.foldl (fun acc2 pd =>
          acc2.add ((evalBlockFromBasis2 (CBox2.ofPolar (expSplit2Fast (sigRadNum * (blk.rc : ℤ)) sigRadDen) (IBox2.cosSinOctant2 K_oct (entry.1 * blk.rc)).1 (IBox2.cosSinOctant2 K_oct (entry.1 * blk.rc)).2.neg) pd.2.1 (evalBasis2 (radialWindowStepBox2 K_oct entry.1 blk.W sigRadNum sigRadDen) Nt)
            (pd.2.2.1 + max 0 (pd.2.2.2.mulFast (((radStepNormHi2 K_oct entry.1 blk.W sigRadNum sigRadDen).pow Nt).divNat (Nat.factorial Nt) |>.mulFast (expSplit2Fast (radStepNormHi2 K_oct entry.1 blk.W sigRadNum sigRadDen).hi iScale2))).hi)).mulFast
            (if rd.1 = pd.1 then cmatGet2 entry.2 rd.1 pd.1
             else (cmatGet2 entry.2 rd.1 pd.1).add (cmatGet2 entry.2 pd.1 rd.1))).re) acc1) (IBox2.ofInt 0) =
      (List.finRange 11).foldl (fun acc1 s₁ =>
        (List.finRange 11).foldl (fun acc2 s₂ =>
          if s₁.1 ≤ s₂.1 then
            acc2.add ((evalBlockFromBasis2 (CBox2.ofPolar (expSplit2Fast (sigRadNum * (blk.rc : ℤ)) sigRadDen) (IBox2.cosSinOctant2 K_oct (entry.1 * blk.rc)).1 (IBox2.cosSinOctant2 K_oct (entry.1 * blk.rc)).2.neg)
              ((((List.finRange 11).map (fun s₁ => (List.finRange 11).map (fun s₂ => if s₁.1 ≤ s₂.1 then polyMoments2 (radPolyMul2 ((rData.map (fun x => x.1.map IBox2.ofIBox)).getD s₁.1 []) ((rData.map (fun x => x.1.map IBox2.ofIBox)).getD s₂.1 [])) (powSumShifted2Fast (Nt + 2 * 10 - 2) (blk.b - blk.a) (blk.rc - blk.a) blk.W) Nt else []))).getD s₁.1 []).getD s₂.1 [])
              (evalBasis2 (radialWindowStepBox2 K_oct entry.1 blk.W sigRadNum sigRadDen) Nt)
              (((((List.finRange 11).map (fun s₁ => (List.finRange 11).map (fun s₂ => if s₁.1 ≤ s₂.1 then max 0 ((IBox2.ofRat (((blk.b - blk.a : ℕ) : ℤ) * ((rData.map (fun x => x.2.1)).getD s₁.1 0 * (rData.map (fun x => x.2.2)).getD s₂.1 0 + ((rData.map (fun x => x.2.2)).getD s₁.1 0 + (rData.map (fun x => x.2.1)).getD s₁.1 0) * (rData.map (fun x => x.2.1)).getD s₂.1 0)) 1000000000000000000000000000000000000).mulFast (expSplit2Fast (sigRadNum * (blk.b : ℤ)) sigRadDen)).hi else 0))).getD s₁.1 []).getD s₂.1 0) +
                max 0 (((((List.finRange 11).map (fun s₁ => (List.finRange 11).map (fun s₂ => if s₁.1 ≤ s₂.1 then (expSplit2Fast (sigRadNum * (blk.rc : ℤ)) sigRadDen).mulFast (IBox2.ofRat (((blk.b - blk.a : ℕ) : ℤ) * (((rData.map (fun x => x.2.2)).getD s₁.1 0 + (rData.map (fun x => x.2.1)).getD s₁.1 0) * ((rData.map (fun x => x.2.2)).getD s₂.1 0 + (rData.map (fun x => x.2.1)).getD s₂.1 0))) 1000000000000000000000000000000000000) else IBox2.ofInt 0))).getD s₁.1 []).getD s₂.1 (IBox2.ofInt 0)).mulFast (((radStepNormHi2 K_oct entry.1 blk.W sigRadNum sigRadDen).pow Nt).divNat (Nat.factorial Nt) |>.mulFast (expSplit2Fast (radStepNormHi2 K_oct entry.1 blk.W sigRadNum sigRadDen).hi iScale2))).hi)).mulFast
              (if s₁ = s₂ then cmatGet2 entry.2 s₁ s₂ else (cmatGet2 entry.2 s₁ s₂).add (cmatGet2 entry.2 s₂ s₁))).re)
          else acc2) acc1) (IBox2.ofInt 0) := by
    rw [List.foldl_map]
    apply foldl_congr_eq
    intro acc1 s₁ _
    rw [foldl_filterMap_if]
    apply foldl_congr_eq
    intro acc2 s₂ _
    split_ifs with hle
    · simp only [finRange11_getD_eq, hle, ↓reduceIte]
    · rfl
  rw [hm]

lemma evalInner2RadBlockQuad2Rows_rows_append_hi (blk : Inner2RadBlk)
    (rData : List (List IBox × ℤ × ℤ)) (K_oct Nt : ℕ)
    (sigRadNum sigRadDen : ℤ) (rows1 rows2 : List (Fin 11))
    (freqG : List (ℕ × List (List CBox2))) :
    (evalInner2RadBlockQuad2Rows blk rData K_oct Nt sigRadNum sigRadDen (rows1 ++ rows2) freqG).hi ≤
    (evalInner2RadBlockQuad2Rows blk rData K_oct Nt sigRadNum sigRadDen rows1 freqG).hi +
    (evalInner2RadBlockQuad2Rows blk rData K_oct Nt sigRadNum sigRadDen rows2 freqG).hi := by
  unfold evalInner2RadBlockQuad2Rows
  dsimp only
  apply foldl_ibox2_add_hi_le _ _ _ freqG _ (IBox2.ofInt 0) (IBox2.ofInt 0) (IBox2.ofInt 0) (by simp [IBox2.ofInt])
  intro entry _
  dsimp only
  rw [List.map_append, List.foldl_append]
  rw [foldl_nested_ibox2_shift (g := fun s₁ pd =>
    ((evalBlockFromBasis2
        (CBox2.ofPolar (expSplit2Fast (sigRadNum * (blk.rc : ℤ)) sigRadDen)
          (IBox2.cosSinOctant2 K_oct (entry.1 * blk.rc)).1
          (IBox2.cosSinOctant2 K_oct (entry.1 * blk.rc)).2.neg)
        pd.2.1
        (evalBasis2 (radialWindowStepBox2 K_oct entry.1 blk.W sigRadNum sigRadDen) Nt)
        (pd.2.2.1 + max 0 (pd.2.2.2.mulFast
          ((((radStepNormHi2 K_oct entry.1 blk.W sigRadNum sigRadDen).pow Nt).divNat (Nat.factorial Nt)).mulFast
            (expSplit2Fast (radStepNormHi2 K_oct entry.1 blk.W sigRadNum sigRadDen).hi iScale2))).hi)).mulFast
      (if s₁ = pd.1 then cmatGet2 entry.2 s₁ pd.1
       else (cmatGet2 entry.2 s₁ pd.1).add (cmatGet2 entry.2 pd.1 s₁))).re)]
  apply ibox2_add_mulFast_ofInt_hi
  split_ifs <;> omega

lemma evalInner2RadBlockQuad2Rows_freq_append (blk : Inner2RadBlk)
    (rData : List (List IBox × ℤ × ℤ)) (K_oct Nt : ℕ)
    (sigRadNum sigRadDen : ℤ) (rows : List (Fin 11))
    (xs ys : List (ℕ × List (List CBox2))) :
    evalInner2RadBlockQuad2Rows blk rData K_oct Nt sigRadNum sigRadDen rows (xs ++ ys) =
    (evalInner2RadBlockQuad2Rows blk rData K_oct Nt sigRadNum sigRadDen rows xs).add
    (evalInner2RadBlockQuad2Rows blk rData K_oct Nt sigRadNum sigRadDen rows ys) := by
  unfold evalInner2RadBlockQuad2Rows
  dsimp only
  rw [List.foldl_append, foldl_ibox2_add_shift]

end Inner2RadFast

end PrimeGap186
