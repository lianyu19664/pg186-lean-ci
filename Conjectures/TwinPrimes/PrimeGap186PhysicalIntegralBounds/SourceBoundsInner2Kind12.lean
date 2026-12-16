import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2Volterra

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set PrimeGap186PhysicalIntegralBounds

namespace PrimeGap186

section Jet11Algebra

/-- Truncated bivariate jet `c0 + c1*ε1 + c2*ε2 + c12*ε1*ε2` modulo `(ε1^2, ε2^2)` over `ℂ`,
used to evaluate the exact `kind = 1` `(k = i) + (k ≠ i)` convolution in one pass. -/
structure CJet11 where
  c0 : ℂ
  c1 : ℂ
  c2 : ℂ
  c12 : ℂ

def CJet11.one : CJet11 := ⟨1, 0, 0, 0⟩

def CJet11.mul (a b : CJet11) : CJet11 :=
  ⟨a.c0 * b.c0,
   a.c0 * b.c1 + a.c1 * b.c0,
   a.c0 * b.c2 + a.c2 * b.c0,
   a.c0 * b.c12 + a.c1 * b.c2 + a.c2 * b.c1 + a.c12 * b.c0⟩

def CJet11.pow (a : CJet11) : ℕ → CJet11
  | 0 => CJet11.one
  | n + 1 => CJet11.mul a (a.pow n)

/-- `CBox2` interval version of `CJet11`. -/
structure Jet11Box2 where
  c0 : CBox2
  c1 : CBox2
  c2 : CBox2
  c12 : CBox2

def Jet11Box2.one : Jet11Box2 :=
  ⟨CBox2.ofIBox (IBox2.ofInt 1), CBox2.ofIBox (IBox2.ofInt 0),
   CBox2.ofIBox (IBox2.ofInt 0), CBox2.ofIBox (IBox2.ofInt 0)⟩

def Jet11Box2.zero : Jet11Box2 :=
  ⟨CBox2.ofIBox (IBox2.ofInt 0), CBox2.ofIBox (IBox2.ofInt 0),
   CBox2.ofIBox (IBox2.ofInt 0), CBox2.ofIBox (IBox2.ofInt 0)⟩

def Jet11Box2.mul (a b : Jet11Box2) : Jet11Box2 :=
  ⟨a.c0.mulFast b.c0,
   (a.c0.mulFast b.c1).add (a.c1.mulFast b.c0),
   (a.c0.mulFast b.c2).add (a.c2.mulFast b.c0),
   (((a.c0.mulFast b.c12).add (a.c1.mulFast b.c2)).add (a.c2.mulFast b.c1)).add (a.c12.mulFast b.c0)⟩

def Jet11Box2.pow (a : Jet11Box2) : ℕ → Jet11Box2
  | 0 => Jet11Box2.one
  | n + 1 => Jet11Box2.mul a (a.pow n)

def Jet11Box2.mem (B : Jet11Box2) (x : CJet11) : Prop :=
  B.c0.mem x.c0 ∧ B.c1.mem x.c1 ∧ B.c2.mem x.c2 ∧ B.c12.mem x.c12

lemma Jet11Box2.mem_one : Jet11Box2.one.mem CJet11.one :=
  ⟨CBox2.mem_ofIBox (IBox2.mem_ofInt 1), CBox2.mem_ofIBox (IBox2.mem_ofInt 0),
   CBox2.mem_ofIBox (IBox2.mem_ofInt 0), CBox2.mem_ofIBox (IBox2.mem_ofInt 0)⟩

lemma Jet11Box2.mem_mul {aB bB : Jet11Box2} {a b : CJet11}
    (ha : aB.mem a) (hb : bB.mem b) : (aB.mul bB).mem (a.mul b) :=
  ⟨CBox2.mem_mulFast ha.1 hb.1,
   CBox2.mem_add (CBox2.mem_mulFast ha.1 hb.2.1) (CBox2.mem_mulFast ha.2.1 hb.1),
   CBox2.mem_add (CBox2.mem_mulFast ha.1 hb.2.2.1) (CBox2.mem_mulFast ha.2.2.1 hb.1),
   CBox2.mem_add (CBox2.mem_add (CBox2.mem_add (CBox2.mem_mulFast ha.1 hb.2.2.2)
     (CBox2.mem_mulFast ha.2.1 hb.2.2.1)) (CBox2.mem_mulFast ha.2.2.1 hb.2.1))
     (CBox2.mem_mulFast ha.2.2.2 hb.1)⟩

lemma Jet11Box2.mem_pow {aB : Jet11Box2} {a : CJet11} (ha : aB.mem a) :
    ∀ n : ℕ, (aB.pow n).mem (a.pow n)
  | 0 => Jet11Box2.mem_one
  | n + 1 => Jet11Box2.mem_mul ha (Jet11Box2.mem_pow ha n)

/-- Evaluate the `ε1 * ε2` coefficient of `(jets[0])^(d - B.length) * ∏_{e ∈ B} jets[e]`. -/
def evalJet11Block2 (d : ℕ) (jets : List Jet11Box2) (B : List ℕ) : CBox2 :=
  let base := (jets.getD 0 Jet11Box2.zero).pow (d - B.length)
  let prod := B.foldl (fun acc e => acc.mul (jets.getD e Jet11Box2.zero)) base
  prod.c12

/-- Build the `11 × 11` frequency matrix `G(m)` for one `kind = 1` bin from `jets : List Jet11Box2`. -/
def evalInner2Kind1BinGEntry2 (jets : List Jet11Box2) (s₁ s₂ : Fin 11) : CBox2 :=
  (expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)).foldl
    (fun acc p => acc.add ((evalJet11Block2 39 jets p.2).scaleInt (p.1 : ℤ)))
    (CBox2.ofIBox (IBox2.ofInt 0))

def evalInner2Kind1BinGMat2 (jets : List Jet11Box2) : List (List CBox2) :=
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      evalInner2Kind1BinGEntry2 jets s₁ s₂

/-- Linear combination of `11 × 11` `CBox2` matrices weighted by `IBox2` scalars (used to collapse
the `B_q` coarse `q`-bins of `j = 5` into a single `freqG` matrix per frequency). -/
def combineCMat2 (terms : List (IBox2 × List (List CBox2))) : List (List CBox2) :=
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      terms.foldl (fun acc t => acc.add ((CBox2.ofIBox t.1).mulFast (cmatGet2 t.2 s₁ s₂)))
        (CBox2.ofIBox (IBox2.ofInt 0))

end Jet11Algebra

section Jet3Algebra

/-- Truncated univariate cubic jet `c0 + c1*ε + c2*ε^2 + c3*ε^3` modulo `ε^4` over `ℂ`,
used to evaluate the exact `kind = 2` `threePartition` convolution in one pass. -/
structure CJet3 where
  c0 : ℂ
  c1 : ℂ
  c2 : ℂ
  c3 : ℂ

def CJet3.one : CJet3 := ⟨1, 0, 0, 0⟩

def CJet3.mul (a b : CJet3) : CJet3 :=
  ⟨a.c0 * b.c0,
   a.c0 * b.c1 + a.c1 * b.c0,
   a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0,
   a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0⟩

def CJet3.pow (a : CJet3) : ℕ → CJet3
  | 0 => CJet3.one
  | n + 1 => CJet3.mul a (a.pow n)

/-- `CBox2` interval version of `CJet3`. -/
structure Jet3Box2 where
  c0 : CBox2
  c1 : CBox2
  c2 : CBox2
  c3 : CBox2

def Jet3Box2.one : Jet3Box2 :=
  ⟨CBox2.ofIBox (IBox2.ofInt 1), CBox2.ofIBox (IBox2.ofInt 0),
   CBox2.ofIBox (IBox2.ofInt 0), CBox2.ofIBox (IBox2.ofInt 0)⟩

def Jet3Box2.zero : Jet3Box2 :=
  ⟨CBox2.ofIBox (IBox2.ofInt 0), CBox2.ofIBox (IBox2.ofInt 0),
   CBox2.ofIBox (IBox2.ofInt 0), CBox2.ofIBox (IBox2.ofInt 0)⟩

def Jet3Box2.mul (a b : Jet3Box2) : Jet3Box2 :=
  ⟨a.c0.mulFast b.c0,
   (a.c0.mulFast b.c1).add (a.c1.mulFast b.c0),
   ((a.c0.mulFast b.c2).add (a.c1.mulFast b.c1)).add (a.c2.mulFast b.c0),
   (((a.c0.mulFast b.c3).add (a.c1.mulFast b.c2)).add (a.c2.mulFast b.c1)).add (a.c3.mulFast b.c0)⟩

def Jet3Box2.pow (a : Jet3Box2) : ℕ → Jet3Box2
  | 0 => Jet3Box2.one
  | n + 1 => Jet3Box2.mul a (a.pow n)

def Jet3Box2.mem (B : Jet3Box2) (x : CJet3) : Prop :=
  B.c0.mem x.c0 ∧ B.c1.mem x.c1 ∧ B.c2.mem x.c2 ∧ B.c3.mem x.c3

lemma Jet3Box2.mem_one : Jet3Box2.one.mem CJet3.one :=
  ⟨CBox2.mem_ofIBox (IBox2.mem_ofInt 1), CBox2.mem_ofIBox (IBox2.mem_ofInt 0),
   CBox2.mem_ofIBox (IBox2.mem_ofInt 0), CBox2.mem_ofIBox (IBox2.mem_ofInt 0)⟩

lemma Jet3Box2.mem_mul {aB bB : Jet3Box2} {a b : CJet3}
    (ha : aB.mem a) (hb : bB.mem b) : (aB.mul bB).mem (a.mul b) :=
  ⟨CBox2.mem_mulFast ha.1 hb.1,
   CBox2.mem_add (CBox2.mem_mulFast ha.1 hb.2.1) (CBox2.mem_mulFast ha.2.1 hb.1),
   CBox2.mem_add (CBox2.mem_add (CBox2.mem_mulFast ha.1 hb.2.2.1) (CBox2.mem_mulFast ha.2.1 hb.2.1))
     (CBox2.mem_mulFast ha.2.2.1 hb.1),
   CBox2.mem_add (CBox2.mem_add (CBox2.mem_add (CBox2.mem_mulFast ha.1 hb.2.2.2)
     (CBox2.mem_mulFast ha.2.1 hb.2.2.1)) (CBox2.mem_mulFast ha.2.2.1 hb.2.1))
     (CBox2.mem_mulFast ha.2.2.2 hb.1)⟩

lemma Jet3Box2.mem_pow {aB : Jet3Box2} {a : CJet3} (ha : aB.mem a) :
    ∀ n : ℕ, (aB.pow n).mem (a.pow n)
  | 0 => Jet3Box2.mem_one
  | n + 1 => Jet3Box2.mem_mul ha (Jet3Box2.mem_pow ha n)

/-- Evaluate the `ε^3` coefficient of `(jets[0])^(d - B.length) * ∏_{e ∈ B} jets[e]`. -/
def evalJet3Block2 (d : ℕ) (jets : List Jet3Box2) (B : List ℕ) : CBox2 :=
  let base := (jets.getD 0 Jet3Box2.zero).pow (d - B.length)
  let prod := B.foldl (fun acc e => acc.mul (jets.getD e Jet3Box2.zero)) base
  prod.c3

/-- Build the `11 × 11` frequency matrix `G(m)` for `kind = 2` from `jets : List Jet3Box2`. -/
def evalInner2Kind2GEntry2 (jets : List Jet3Box2) (s₁ s₂ : Fin 11) : CBox2 :=
  (expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)).foldl
    (fun acc p => acc.add ((evalJet3Block2 39 jets p.2).scaleInt (p.1 : ℤ)))
    (CBox2.ofIBox (IBox2.ofInt 0))

def evalInner2Kind2GMat2 (jets : List Jet3Box2) : List (List CBox2) :=
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      evalInner2Kind2GEntry2 jets s₁ s₂

end Jet3Algebra

section Inner2Kind1And2RowCertifiers

/-- Exact normalized `kind = 1` shifted-bin radial-sum upper bound for `j = 5` (`g = 2`):
connects `kind1_grid_lintegral_le_radial_sum` (with any `N`-bin monotone grid `t 0 = split ≤ ... ≤ t N = cap`)
directly to `inner2_quad_dft_of_blocks` via a single combined `freqG`. -/
theorem certify_inner2_kind1_row (target K_oct K_freq Nt N_bins : ℕ)
    (t : ℕ → ℝ) (ht_mono : ∀ m, t m ≤ t (m + 1))
    (ht0 : t 0 = ((physicalSourceComponentEndpoints 2 5).1 : ℝ))
    (htN : t N_bins = ((physicalSourceComponentEndpoints 2 5).2 : ℝ))
    (hk1 : physicalSourceComponentKind 2 5 = 1)
    (hq_lo : 0 < t 0) (hq_cap : t N_bins ≤ (trialLargestCap : ℝ))
    (hmu_pos : 0 < ((physicalSourceGroup 2).order : ℝ))
    (hr_lo_pos : 0 < (((physicalSourceGroup 2).threshold : ℝ) - t N_bins) /
      ((physicalSourceGroup 2).order : ℝ))
    (hr_lt_q : (((physicalSourceGroup 2).threshold : ℝ) - t 0) /
      ((physicalSourceGroup 2).order : ℝ) < t 0)
    (hK_oct : 0 < K_oct) (hK1 : 1 ≤ K_freq) (hKH : K_freq ≤ 4 * K_oct)
    (h87233_M : 87233 < 8 * K_oct) (hNt : 1 ≤ Nt)
    (σ : ℝ) {sigRadNum sigRadDen : ℤ} (hden : 0 < sigRadDen) (hsig_nn : 0 ≤ sigRadNum)
    (hσ_eq : σ = (sigRadNum : ℝ) / (sigRadDen : ℝ))
    {prefBox : IBox2} (hpref : prefBox.mem (1 / (cNorm : ℝ)))
    (S : Fin 11 → Fin 11 → ℕ → ℝ)
    (hS_bound : (∑ m ∈ Finset.range N_bins,
      Real.log (t (m + 1) / t m) *
        ∑ dq ∈ Finset.Icc ⌊t m / (trialMesh : ℝ)⌋₊ (⌊t (m + 1) / (trialMesh : ℝ)⌋₊ + 1),
          ∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            if dq ≤ r then
              ∑ idx : Fin 39 → Fin (r - dq + 1),
                if (∑ l : Fin 39, (idx l).val) = r - dq then
                  ∑ k : Fin 39,
                    outerShellPrefix 2 (fun l => if l = k then (idx l).val + dq else (idx l).val) ^ 2 *
                    ∑ i : Fin 39,
                      ∏ l : Fin 39,
                        if l = i then
                          (trialCellWeight (t (m + 1)) (idx l).val -
                            trialCellWeight ((((physicalSourceGroup 2).threshold : ℝ) - t (m + 1)) /
                              ((physicalSourceGroup 2).order : ℝ)) (idx l).val)
                        else trialCellWeight (t (m + 1)) (idx l).val
                else 0
            else 0) ≤
      (cNorm : ℝ) ^ 40 * ∑ r ∈ Finset.Icc (84931 : ℕ) 87233, (1 / (cNorm : ℝ)) *
        ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (trialKernel012 s₁ r / (10000000000 : ℝ)) *
          (trialKernel012 s₂ r / (10000000000 : ℝ)) * S s₁ s₂ r)
    (hPSD : ∀ r ∈ Finset.Icc (84931 : ℕ) 87233, ∀ n < 87234,
      0 ≤ ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (trialKernel012 s₁ r / (10000000000 : ℝ)) *
        (trialKernel012 s₂ r / (10000000000 : ℝ)) * S s₁ s₂ n)
    {freqG : List (ℕ × List (List CBox2))}
    (hfreq_ms : freqG.map Prod.fst = List.range K_freq)
    (hG : ∀ entry ∈ freqG, ∀ s₁ s₂ : Fin 11,
      (cmatGet2 entry.2 s₁ s₂).mem
        (genPoly 87234 (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ entry.1)))
    {blkHi : List ℤ} (hblkHi_len : blkHi.length = 13)
    (hblks : ∀ i (hi : i < 13),
      (evalInner2RadBlockQuad2 (inner2RBlks.getD i inner2RadBlkDef) K_oct Nt
        sigRadNum sigRadDen freqG).hi ≤ blkHi[i]'(by omega))
    {hiScaled : ℤ}
    (hhi : 2 * ∑ m ∈ Finset.Ico K_freq (4 * K_oct),
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            (((1 / (cNorm : ℝ)) *
              Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) *
          genPoly 87234 (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m)‖ +
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            (((1 / (cNorm : ℝ)) *
              Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ (4 * K_oct)) *
          genPoly 87234 (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ (4 * K_oct))‖ ≤
        (hiScaled : ℝ) / (iScale2 : ℝ))
    (hfinal :
      let loBox := prefBox.mulFast ⟨0, max 0 blkHi.sum⟩
      (loBox.hi + hiScaled) * 40 * (10 : ℤ) ^ 22 ≤
        (target : ℤ) * 23685317815 * (8 * (K_oct : ℤ))) :
    ∫⁻ Y : Fin 39 → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover 2 5 Y *
        outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2)
      ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure) ≤
    ENNReal.ofReal (sourceTargetBound target) := by
  have hcover_le : ∀ Y : Fin 39 → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover 2 5 Y *
        outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2) ≤
      ENNReal.ofReal (
        (if (∑ l : Fin 39, trialCellIndex (Y l)) ∈ Finset.Icc (84931 : ℕ) 87233 then (1 : ℝ) else 0) *
        (∫ q : ℝ in Set.Ioc (t 0) (t N_bins),
          (if physicalSourceCountMeasure Y (Set.Ioi q) = 0 ∧
              (2 : ℝ) ≤ (physicalSourceCountMeasure Y).real
                (Set.Ioc ((((physicalSourceGroup 2).threshold : ℝ) - q) /
                  ((physicalSourceGroup 2).order : ℝ)) q)
            then (1 : ℝ) else 0) ∂(physicalSourceCountMeasure Y)) *
        outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2) := by
    intro Y
    apply ENNReal.ofReal_le_ofReal
    unfold physicalSourceCover
    rw [hk1]
    simp only [one_ne_zero, ↓reduceIte, ht0, htN]
    by_cases hr : (∑ l : Fin 39, trialCellIndex (Y l)) ∈ Finset.Icc (84931 : ℕ) 87233
    · simp only [hr, ↓reduceIte, one_mul]
      have hmask : physicalSourceRadialMask 2 5 39 (∑ l : Fin 39, trialCellIndex (Y l)) ≤ 1 := by
        unfold physicalSourceRadialMask
        split_ifs
        · exact le_rfl
        · exact zero_le_one
      have hint_nn : 0 ≤ ∫ q : ℝ in Set.Ioc ((physicalSourceComponentEndpoints 2 5).1 : ℝ)
          ((physicalSourceComponentEndpoints 2 5).2 : ℝ),
          (if physicalSourceCountMeasure Y (Set.Ioi q) = 0 ∧
              (2 : ℝ) ≤ (physicalSourceCountMeasure Y).real
                (Set.Ioc ((((physicalSourceGroup 2).threshold : ℝ) - q) /
                  ((physicalSourceGroup 2).order : ℝ)) q)
            then (1 : ℝ) else 0) ∂(physicalSourceCountMeasure Y) :=
        MeasureTheory.integral_nonneg (fun _ => by split_ifs; exact zero_le_one; exact le_rfl)
      calc _ ≤ 1 * (∫ q : ℝ in Set.Ioc ((physicalSourceComponentEndpoints 2 5).1 : ℝ)
            ((physicalSourceComponentEndpoints 2 5).2 : ℝ),
            (if physicalSourceCountMeasure Y (Set.Ioi q) = 0 ∧
                (2 : ℝ) ≤ (physicalSourceCountMeasure Y).real
                  (Set.Ioc ((((physicalSourceGroup 2).threshold : ℝ) - q) /
                    ((physicalSourceGroup 2).order : ℝ)) q)
              then (1 : ℝ) else 0) ∂(physicalSourceCountMeasure Y)) *
            outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmask hint_nn) (sq_nonneg _)
        _ = _ := by rw [one_mul]
    · simp only [hr, ↓reduceIte, zero_mul, inner2_mask_eq_zero_outside 5 _ hr, le_rfl]
  have hgrid := (lintegral_mono hcover_le).trans
    (kind1_grid_lintegral_le_radial_sum (d := 38) 2 84931 87233 N_bins t ht_mono hq_lo hq_cap
      hmu_pos hr_lo_pos hr_lt_q (fun idx => outerShellPrefix 2 idx ^ 2) (fun _ => sq_nonneg _))
  refine hgrid.trans (ENNReal.ofReal_le_ofReal (hS_bound.trans ?_))
  have hdft := inner2_quad_dft_of_blocks (K_oct := K_oct) (K_freq := K_freq) (Nt := Nt)
    (D := 87234) (target := target) hK_oct hK1 hKH h87233_M (by omega) hNt
    σ (fun _ => 1 / (cNorm : ℝ)) (fun _ _ => div_nonneg zero_le_one cNorm_pos.le)
    hden hsig_nn (div_nonneg zero_le_one cNorm_pos.le) hpref
    (fun r _ => by rw [hσ_eq]) S hPSD hfreq_ms hG hblkHi_len hblks hhi hfinal
  have hmul := mul_le_mul_of_nonneg_left hdft (pow_nonneg cNorm_pos.le 40)
  have htgt_eq : (cNorm : ℝ) ^ 40 * (((target : ℝ) * 23685317815) / (40 * (10 : ℝ) ^ 42)) =
      sourceTargetBound target := by
    unfold sourceTargetBound; ring
  rwa [htgt_eq] at hmul

/-- Exact normalized `kind = 2` row certifier for `j = 6` (`g = 2`):
connects `inner2_kind2_lintegral_le_const_cap` directly to `inner2_quad_dft_of_blocks`. -/
theorem certify_inner2_kind2_row (target K_oct K_freq Nt : ℕ)
    (hk2 : physicalSourceComponentKind 2 6 = 2)
    (ha : 0 < ((physicalSourceGroup 2).split : ℝ))
    (ha_cap : ((physicalSourceGroup 2).split : ℝ) ≤ (trialLargestCap : ℝ))
    (hac : ((physicalSourceGroup 2).split : ℝ) ≤ (35265 : ℝ) * (trialMesh : ℝ))
    (hK_oct : 0 < K_oct) (hK1 : 1 ≤ K_freq) (hKH : K_freq ≤ 4 * K_oct)
    (h87233_M : 87233 < 8 * K_oct) (hNt : 1 ≤ Nt)
    (σ : ℝ) {sigRadNum sigRadDen : ℤ} (hden : 0 < sigRadDen) (hsig_nn : 0 ≤ sigRadNum)
    (hσ_eq : σ = (sigRadNum : ℝ) / (sigRadDen : ℝ))
    {prefBox : IBox2} (hpref : prefBox.mem (1 / (cNorm : ℝ)))
    (S : Fin 11 → Fin 11 → ℕ → ℝ)
    (hS_bound : (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
      ∑ idx : Fin 39 → Fin (r + 1),
        if (∑ l : Fin 39, (idx l).val) = r then
          outerShellPrefix 2 (fun l => (idx l).val) ^ 2 *
            ∑ v ∈ (Finset.univ : Finset (Fin 39 → Fin 4)).filter (fun v => ∑ l : Fin 39, (v l).val = 3),
              ∏ l : Fin 39,
                kind2Weight (v l).val ((physicalSourceGroup 2).split : ℝ)
                  ((44781 : ℝ) * (trialMesh : ℝ)) (idx l).val
        else 0) ≤
      (cNorm : ℝ) ^ 40 * ∑ r ∈ Finset.Icc (84931 : ℕ) 87233, (1 / (cNorm : ℝ)) *
        ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (trialKernel012 s₁ r / (10000000000 : ℝ)) *
          (trialKernel012 s₂ r / (10000000000 : ℝ)) * S s₁ s₂ r)
    (hPSD : ∀ r ∈ Finset.Icc (84931 : ℕ) 87233, ∀ n < 87234,
      0 ≤ ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (trialKernel012 s₁ r / (10000000000 : ℝ)) *
        (trialKernel012 s₂ r / (10000000000 : ℝ)) * S s₁ s₂ n)
    {freqG : List (ℕ × List (List CBox2))}
    (hfreq_ms : freqG.map Prod.fst = List.range K_freq)
    (hG : ∀ entry ∈ freqG, ∀ s₁ s₂ : Fin 11,
      (cmatGet2 entry.2 s₁ s₂).mem
        (genPoly 87234 (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ entry.1)))
    {blkHi : List ℤ} (hblkHi_len : blkHi.length = 13)
    (hblks : ∀ i (hi : i < 13),
      (evalInner2RadBlockQuad2 (inner2RBlks.getD i inner2RadBlkDef) K_oct Nt
        sigRadNum sigRadDen freqG).hi ≤ blkHi[i]'(by omega))
    {hiScaled : ℤ}
    (hhi : 2 * ∑ m ∈ Finset.Ico K_freq (4 * K_oct),
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            (((1 / (cNorm : ℝ)) *
              Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) *
          genPoly 87234 (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m)‖ +
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            (((1 / (cNorm : ℝ)) *
              Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ (4 * K_oct)) *
          genPoly 87234 (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ (4 * K_oct))‖ ≤
        (hiScaled : ℝ) / (iScale2 : ℝ))
    (hfinal :
      let loBox := prefBox.mulFast ⟨0, max 0 blkHi.sum⟩
      (loBox.hi + hiScaled) * 40 * (10 : ℤ) ^ 22 ≤
        (target : ℤ) * 23685317815 * (8 * (K_oct : ℤ))) :
    ∫⁻ Y : Fin 39 → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover 2 6 Y *
        outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2)
      ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure) ≤
    ENNReal.ofReal (sourceTargetBound target) := by
  have hstep := inner2_kind2_lintegral_le_const_cap hk2 ha ha_cap hac
  refine hstep.trans (ENNReal.ofReal_le_ofReal (hS_bound.trans ?_))
  have hdft := inner2_quad_dft_of_blocks (K_oct := K_oct) (K_freq := K_freq) (Nt := Nt)
    (D := 87234) (target := target) hK_oct hK1 hKH h87233_M (by omega) hNt
    σ (fun _ => 1 / (cNorm : ℝ)) (fun _ _ => div_nonneg zero_le_one cNorm_pos.le)
    hden hsig_nn (div_nonneg zero_le_one cNorm_pos.le) hpref
    (fun r _ => by rw [hσ_eq]) S hPSD hfreq_ms hG hblkHi_len hblks hhi hfinal
  have hmul := mul_le_mul_of_nonneg_left hdft (pow_nonneg cNorm_pos.le 40)
  have htgt_eq : (cNorm : ℝ) ^ 40 * (((target : ℝ) * 23685317815) / (40 * (10 : ℝ) ^ 42)) =
      sourceTargetBound target := by
    unfold sourceTargetBound; ring
  rwa [htgt_eq] at hmul

end Inner2Kind1And2RowCertifiers

end PrimeGap186
