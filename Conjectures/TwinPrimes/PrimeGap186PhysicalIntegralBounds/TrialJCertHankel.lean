import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCapEngine

open scoped BigOperators

namespace PrimeGap186

section TrialJCertHankel

private lemma PolyMem.length_eq {A : List IBox} {a : List ℝ} (h : PolyMem A a) : A.length = a.length := by
  induction A generalizing a with
  | nil => cases a with | nil => rfl | cons _ _ => cases h
  | cons x xs ih => cases a with | nil => cases h | cons y ys => simp [ih h.2]

private lemma PolyMem.getElem_mem {A : List IBox} {a : List ℝ} (h : PolyMem A a) (k : ℕ) (hk : k < A.length) :
    (A[k]'hk).mem (a[k]'(by rw [← h.length_eq]; exact hk)) := by
  induction A generalizing a k with
  | nil => simp at hk
  | cons x xs ih =>
    cases a with
    | nil => cases h
    | cons y ys =>
      cases k with
      | zero => exact h.1
      | succ j => exact ih h.2 j (by simpa using hk)

private lemma PolyMem.take {A : List IBox} {a : List ℝ} (h : PolyMem A a) (L : ℕ) :
    PolyMem (A.take L) (a.take L) := by
  induction L generalizing A a with
  | zero => simp [PolyMem]
  | succ n ih =>
    cases A with
    | nil => cases a with | nil => simp [PolyMem] | cons _ _ => cases h
    | cons x xs =>
      cases a with
      | nil => cases h
      | cons y ys => exact ⟨h.1, ih h.2⟩

private lemma PolyMem.replicate_zero (n : ℕ) :
    PolyMem (List.replicate n (IBox.ofInt 0)) (List.replicate n (0 : ℝ)) := by
  induction n with
  | zero => trivial
  | succ k ih => exact ⟨by simpa using IBox.mem_ofInt 0, ih⟩

private lemma PolyMem.append {A B : List IBox} {a b : List ℝ} (hA : PolyMem A a) (hB : PolyMem B b) :
    PolyMem (A ++ B) (a ++ b) := by
  induction A generalizing a with
  | nil => cases a with | nil => exact hB | cons _ _ => cases hA
  | cons x xs ih => cases a with | nil => cases hA | cons y ys => exact ⟨hA.1, ih hA.2⟩

private lemma IBox.mem_mk_zero_hi {z : ℤ} (hz : 0 ≤ z) :
    (IBox.mk 0 z).mem ((z : ℝ) / (iScale : ℝ)) :=
  ⟨by simp only [Int.cast_zero, zero_div]; exact div_nonneg (by exact_mod_cast hz : (0 : ℝ) ≤ _) iScale_pos.le, le_rfl⟩

/-! ### Radial Polynomial, L1, and Hankel Contraction Engine -/

/-- Build the `IBox` polynomial (in `u = (r - rc) / W_r`) approximating `margPref C_sh q (X - r)`
on `r ∈ [a, b)` when `X - r ∈ [N₀, N₁]` lies inside a single `margPref` block `[N₀, N₁]`. -/
def margPrefOnRadialBox (mp0Box : IBox) (N₀ N₁ X rc W_r : ℕ) (csBox : List IBox) : List IBox :=
  let W_b : ℕ := N₁ - N₀
  let c0 := IBox.ofRat ((X : ℤ) - (rc : ℤ) - (N₀ : ℤ)) (W_b : ℤ)
  let c1 := IBox.ofRat (-(W_r : ℤ)) (W_b : ℤ)
  polyComposeAffineBox (prefixIntegratePolyBox mp0Box W_b csBox) c0 c1

lemma mem_margPrefOnRadialBox {C_sh q N₀ N₁ X a b rc W_r : ℕ}
    (hN : N₀ < N₁) (hW_r : 0 < W_r) (hlo : N₀ + b ≤ X) (hhi : X ≤ N₁ + a)
    {mp0Box : IBox} (hmp0 : mp0Box.mem (margPref C_sh q N₀))
    {csBox : List IBox} {cs : List ℝ} (hcs : PolyMem csBox cs) (hlen : csBox.length ≤ 11)
    {err : ℝ} (herr : 0 ≤ err)
    (happrox : ∀ t ∈ Finset.range (N₁ - N₀),
      |margWeight C_sh (N₀ + t) * (trialCellMidpoint (N₀ + t) : ℝ) ^ q -
        evalPoly cs ((t : ℝ) / ((N₁ - N₀ : ℕ) : ℝ))| ≤ err) :
    let W_b : ℕ := N₁ - N₀
    let c0r : ℝ := ((X : ℝ) - (rc : ℝ) - (N₀ : ℝ)) / (W_b : ℝ)
    let c1r : ℝ := -((W_r : ℝ) / (W_b : ℝ))
    PolyMem (margPrefOnRadialBox mp0Box N₀ N₁ X rc W_r csBox)
      (polyComposeAffine (prefixIntegratePoly (margPref C_sh q N₀) W_b cs) c0r c1r) ∧
    ∀ r ∈ Finset.Ico a b,
      |margPref C_sh q (X - r) -
        evalPoly (polyComposeAffine (prefixIntegratePoly (margPref C_sh q N₀) W_b cs) c0r c1r)
          (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| ≤ ((W_b : ℝ) * err) := by
  have hWb : 0 < N₁ - N₀ := by omega
  have hWb_r : (0 : ℝ) < ((N₁ - N₀ : ℕ) : ℝ) := Nat.cast_pos.mpr hWb
  have hWr_r : (0 : ℝ) < (W_r : ℝ) := Nat.cast_pos.mpr hW_r
  have hc0 : (IBox.ofRat ((X : ℤ) - (rc : ℤ) - (N₀ : ℤ)) ((N₁ - N₀ : ℕ) : ℤ)).mem
      (((X : ℝ) - (rc : ℝ) - (N₀ : ℝ)) / ((N₁ - N₀ : ℕ) : ℝ)) := by
    have h1 := IBox.mem_ofRat ((X : ℤ) - (rc : ℤ) - (N₀ : ℤ)) (by exact_mod_cast hWb : (0 : ℤ) < ((N₁ - N₀ : ℕ) : ℤ))
    convert h1 using 1; push_cast; rfl
  have hc1 : (IBox.ofRat (-(W_r : ℤ)) ((N₁ - N₀ : ℕ) : ℤ)).mem (-((W_r : ℝ) / ((N₁ - N₀ : ℕ) : ℝ))) := by
    have h1 := IBox.mem_ofRat (-(W_r : ℤ)) (by exact_mod_cast hWb : (0 : ℤ) < ((N₁ - N₀ : ℕ) : ℤ))
    convert h1 using 1; push_cast; ring
  refine ⟨PolyMem_polyComposeAffineBox (PolyMem_prefixIntegratePolyBox hmp0 hWb hcs hlen) hc0 hc1, fun r hr => ?_⟩
  rw [Finset.mem_Ico] at hr
  have hN0_le : N₀ ≤ X - r := by omega
  have hN1_ge : X - r ≤ N₁ := by omega
  have hcs_len : cs.length ≤ 11 := by rw [← hcs.length_eq]; exact hlen
  have hpm := prefix_sum_poly_mem hN (fun j => margWeight C_sh j * (trialCellMidpoint j : ℝ) ^ q)
    cs hcs_len herr happrox hN0_le hN1_ge
  rw [evalPoly_polyComposeAffine]
  have hv_eq : (((X : ℝ) - (rc : ℝ) - (N₀ : ℝ)) / ((N₁ - N₀ : ℕ) : ℝ)) +
      (-((W_r : ℝ) / ((N₁ - N₀ : ℕ) : ℝ))) * (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) =
      (((X - r - N₀ : ℕ) : ℝ) / ((N₁ - N₀ : ℕ) : ℝ)) := by
    have hXr : ((X - r - N₀ : ℕ) : ℝ) = (X : ℝ) - (r : ℝ) - (N₀ : ℝ) := by
      have h1 : N₀ + r ≤ X := by omega
      have h2 : X - r - N₀ + (N₀ + r) = X := by omega
      have h3 : ((X - r - N₀ : ℕ) : ℝ) + ((N₀ : ℝ) + (r : ℝ)) = (X : ℝ) := by exact_mod_cast h2
      linarith
    rw [hXr]; field_simp [hWb_r.ne', hWr_r.ne']; ring
  rw [hv_eq]
  simpa only [margPref] using hpm

/-- Truncate a `List IBox` polynomial to length `L`, padding with zeros if shorter, and returning
`(pTrunc, errTotal)` where `errTotal = errBase + polyTruncErrHi pBox L`. -/
def truncPadPolyBox (pBox : List IBox) (errBase : ℤ) (L : ℕ) : List IBox × ℤ :=
  let t := pBox.take L
  let padded := t ++ List.replicate (L - t.length) (IBox.ofInt 0)
  (padded, errBase + polyTruncErrHi pBox L)

lemma length_truncPadPolyBox (pBox : List IBox) (errBase : ℤ) (L : ℕ) :
    (truncPadPolyBox pBox errBase L).1.length = L := by
  unfold truncPadPolyBox; simp

lemma mem_truncPadPolyBox {pBox : List IBox} {p : List ℝ} (hm : PolyMem pBox p)
    {errBase : ℤ} {g : ℝ} {u : ℝ} (hu : |u| ≤ 1) (L : ℕ)
    (happrox : |g - evalPoly p u| ≤ (errBase : ℝ) / (iScale : ℝ)) :
    let pT := p.take L ++ List.replicate (L - (p.take L).length) (0 : ℝ)
    PolyMem (truncPadPolyBox pBox errBase L).1 pT ∧
    |g - evalPoly pT u| ≤ ((truncPadPolyBox pBox errBase L).2 : ℝ) / (iScale : ℝ) := by
  have hlen_eq : L - (pBox.take L).length = L - (p.take L).length := by simp [hm.length_eq]
  have heval_rep0 : ∀ (xs : List ℝ) (n : ℕ), evalPoly (xs ++ List.replicate n 0) u = evalPoly xs u := by
    intro xs n
    have h0 : evalPoly (List.replicate n (0 : ℝ)) u = 0 := by
      induction n with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ, evalPoly, ih]
    induction xs with
    | nil => simpa using h0
    | cons a t ih => simp only [List.cons_append, evalPoly, ih]
  refine ⟨by dsimp only [truncPadPolyBox]; rw [hlen_eq]; exact (hm.take L).append (PolyMem.replicate_zero _), ?_⟩
  rw [heval_rep0]
  have htr := (evalPoly_take_sub_abs_le (p := p) hu L).trans (polyTruncErrHi_ge hm L)
  have htri : |g - evalPoly (p.take L) u| ≤ |g - evalPoly p u| + |evalPoly p u - evalPoly (p.take L) u| := by
    have : g - evalPoly (p.take L) u = (g - evalPoly p u) + (evalPoly p u - evalPoly (p.take L) u) := by ring
    rw [this]; exact abs_add_le _ _
  refine htri.trans ?_
  unfold truncPadPolyBox; dsimp only
  rw [Int.cast_add, add_div]
  exact add_le_add happrox htr

/-- Compute the `IBox` upper bound on `|maskVal * K s₁ r * K s₂ r|` over `r ∈ [a, b)`
and multiply by `geomSumPosBox a b`. -/
def evalKernelL1BlockBox (a b : ℕ) (maskAbsHi : ℤ) (kMax : Fin 11 → ℤ) (s₁ s₂ : Fin 11) : IBox :=
  let gsum := geomSumPosBox a b
  let prod := ((IBox.mk 0 maskAbsHi).mulFast (IBox.mk 0 (kMax s₁))).mulFast (IBox.mk 0 (kMax s₂))
  prod.mulFast gsum

lemma mem_evalKernelL1BlockBox {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 98264)
    {maskVal : ℝ} {maskAbsHi : ℤ} (hm_nn : 0 ≤ maskAbsHi) (hmask : |maskVal| ≤ (maskAbsHi : ℝ) / (iScale : ℝ))
    {K : Fin 11 → ℕ → ℝ} {kMax : Fin 11 → ℤ} (hk_nn : ∀ s, 0 ≤ kMax s)
    (hK : ∀ s, ∀ r ∈ Finset.Ico a b, |K s r| ≤ (kMax s : ℝ) / (iScale : ℝ)) (s₁ s₂ : Fin 11) :
    ∑ r ∈ Finset.Ico a b, |maskVal * K s₁ r * K s₂ r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤
      ((evalKernelL1BlockBox a b maskAbsHi kMax s₁ s₂).hi : ℝ) / (iScale : ℝ) := by
  have hg := mem_geomSumPosBox hab hb
  have hm_m : (IBox.mk 0 maskAbsHi).mem ((maskAbsHi : ℝ) / (iScale : ℝ)) :=
    IBox.mem_mk_zero_hi hm_nn
  have hk1_m : (IBox.mk 0 (kMax s₁)).mem ((kMax s₁ : ℝ) / (iScale : ℝ)) :=
    IBox.mem_mk_zero_hi (hk_nn s₁)
  have hk2_m : (IBox.mk 0 (kMax s₂)).mem ((kMax s₂ : ℝ) / (iScale : ℝ)) :=
    IBox.mem_mk_zero_hi (hk_nn s₂)
  have hprod := IBox.mem_mulFast (IBox.mem_mulFast (IBox.mem_mulFast hm_m hk1_m) hk2_m) hg
  have hterm : ∀ r ∈ Finset.Ico a b, |maskVal * K s₁ r * K s₂ r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤
      ((maskAbsHi : ℝ) / (iScale : ℝ)) * ((kMax s₁ : ℝ) / (iScale : ℝ)) * ((kMax s₂ : ℝ) / (iScale : ℝ)) *
        Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) := by
    intro r hr
    rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    exact mul_le_mul (mul_le_mul hmask (hK s₁ r hr) (abs_nonneg _) (div_nonneg (by exact_mod_cast hm_nn) iScale_pos.le))
      (hK s₂ r hr) (abs_nonneg _)
      (mul_nonneg (div_nonneg (by exact_mod_cast hm_nn) iScale_pos.le) (div_nonneg (by exact_mod_cast (hk_nn s₁)) iScale_pos.le))
  calc ∑ r ∈ Finset.Ico a b, |maskVal * K s₁ r * K s₂ r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ))
      ≤ ∑ r ∈ Finset.Ico a b, ((maskAbsHi : ℝ) / (iScale : ℝ)) * ((kMax s₁ : ℝ) / (iScale : ℝ)) *
          ((kMax s₂ : ℝ) / (iScale : ℝ)) * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = ((maskAbsHi : ℝ) / (iScale : ℝ)) * ((kMax s₁ : ℝ) / (iScale : ℝ)) * ((kMax s₂ : ℝ) / (iScale : ℝ)) *
          ∑ r ∈ Finset.Ico a b, Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ _ := hprod.2

/-- Upper bound for `|maskVal * ((K_A + K_d) s₁ r * (K_A + K_d) s₂ r - K_A s₁ r * K_A s₂ r)|` on `r ∈ [a, b)`. -/
def evalKernelDiffL1BlockBox (a b : ℕ) (maskAbsHi : ℤ) (kAMax kDMax : Fin 11 → ℤ) (s₁ s₂ : Fin 11) : IBox :=
  let gsum := geomSumPosBox a b
  let t1 := (IBox.mk 0 (kDMax s₁)).mulFast (IBox.mk 0 (kAMax s₂))
  let t2 := (IBox.mk 0 (kAMax s₁)).mulFast (IBox.mk 0 (kDMax s₂))
  let t3 := (IBox.mk 0 (kDMax s₁)).mulFast (IBox.mk 0 (kDMax s₂))
  let prod := (IBox.mk 0 maskAbsHi).mulFast ((t1.add t2).add t3)
  prod.mulFast gsum

lemma mem_evalKernelDiffL1BlockBox {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 98264)
    {maskVal : ℝ} {maskAbsHi : ℤ} (hm_nn : 0 ≤ maskAbsHi) (hmask : |maskVal| ≤ (maskAbsHi : ℝ) / (iScale : ℝ))
    {KA KD : Fin 11 → ℕ → ℝ} {kAMax kDMax : Fin 11 → ℤ}
    (hA_nn : ∀ s, 0 ≤ kAMax s) (hD_nn : ∀ s, 0 ≤ kDMax s)
    (hKA : ∀ s, ∀ r ∈ Finset.Ico a b, |KA s r| ≤ (kAMax s : ℝ) / (iScale : ℝ))
    (hKD : ∀ s, ∀ r ∈ Finset.Ico a b, |KD s r| ≤ (kDMax s : ℝ) / (iScale : ℝ)) (s₁ s₂ : Fin 11) :
    ∑ r ∈ Finset.Ico a b,
        |maskVal * ((KA s₁ r + KD s₁ r) * (KA s₂ r + KD s₂ r) - KA s₁ r * KA s₂ r)| *
          Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤
      ((evalKernelDiffL1BlockBox a b maskAbsHi kAMax kDMax s₁ s₂).hi : ℝ) / (iScale : ℝ) := by
  have hg := mem_geomSumPosBox hab hb
  have hm_m : (IBox.mk 0 maskAbsHi).mem ((maskAbsHi : ℝ) / (iScale : ℝ)) :=
    IBox.mem_mk_zero_hi hm_nn
  have hA1 : (IBox.mk 0 (kAMax s₁)).mem ((kAMax s₁ : ℝ) / (iScale : ℝ)) :=
    IBox.mem_mk_zero_hi (hA_nn s₁)
  have hA2 : (IBox.mk 0 (kAMax s₂)).mem ((kAMax s₂ : ℝ) / (iScale : ℝ)) :=
    IBox.mem_mk_zero_hi (hA_nn s₂)
  have hD1 : (IBox.mk 0 (kDMax s₁)).mem ((kDMax s₁ : ℝ) / (iScale : ℝ)) :=
    IBox.mem_mk_zero_hi (hD_nn s₁)
  have hD2 : (IBox.mk 0 (kDMax s₂)).mem ((kDMax s₂ : ℝ) / (iScale : ℝ)) :=
    IBox.mem_mk_zero_hi (hD_nn s₂)
  have hprod := IBox.mem_mulFast (IBox.mem_mulFast hm_m
    (IBox.mem_add (IBox.mem_add (IBox.mem_mulFast hD1 hA2) (IBox.mem_mulFast hA1 hD2)) (IBox.mem_mulFast hD1 hD2))) hg
  have hterm : ∀ r ∈ Finset.Ico a b,
      |maskVal * ((KA s₁ r + KD s₁ r) * (KA s₂ r + KD s₂ r) - KA s₁ r * KA s₂ r)| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤
      ((maskAbsHi : ℝ) / (iScale : ℝ)) *
        (((kDMax s₁ : ℝ) / (iScale : ℝ)) * ((kAMax s₂ : ℝ) / (iScale : ℝ)) +
         ((kAMax s₁ : ℝ) / (iScale : ℝ)) * ((kDMax s₂ : ℝ) / (iScale : ℝ)) +
         ((kDMax s₁ : ℝ) / (iScale : ℝ)) * ((kDMax s₂ : ℝ) / (iScale : ℝ))) *
        Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) := by
    intro r hr
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    rw [abs_mul]
    have hdiff_eq : (KA s₁ r + KD s₁ r) * (KA s₂ r + KD s₂ r) - KA s₁ r * KA s₂ r =
        (KD s₁ r * KA s₂ r + KA s₁ r * KD s₂ r) + KD s₁ r * KD s₂ r := by ring
    have hdiff_le : |(KA s₁ r + KD s₁ r) * (KA s₂ r + KD s₂ r) - KA s₁ r * KA s₂ r| ≤
        ((kDMax s₁ : ℝ) / (iScale : ℝ)) * ((kAMax s₂ : ℝ) / (iScale : ℝ)) +
        ((kAMax s₁ : ℝ) / (iScale : ℝ)) * ((kDMax s₂ : ℝ) / (iScale : ℝ)) +
        ((kDMax s₁ : ℝ) / (iScale : ℝ)) * ((kDMax s₂ : ℝ) / (iScale : ℝ)) := by
      rw [hdiff_eq]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [abs_mul]; exact mul_le_mul (hKD s₁ r hr) (hKA s₂ r hr) (abs_nonneg _) (div_nonneg (by exact_mod_cast (hD_nn s₁)) iScale_pos.le)
      · rw [abs_mul]; exact mul_le_mul (hKA s₁ r hr) (hKD s₂ r hr) (abs_nonneg _) (div_nonneg (by exact_mod_cast (hA_nn s₁)) iScale_pos.le)
      · rw [abs_mul]; exact mul_le_mul (hKD s₁ r hr) (hKD s₂ r hr) (abs_nonneg _) (div_nonneg (by exact_mod_cast (hD_nn s₁)) iScale_pos.le)
    exact mul_le_mul hmask hdiff_le (abs_nonneg _) (div_nonneg (by exact_mod_cast hm_nn) iScale_pos.le)
  calc ∑ r ∈ Finset.Ico a b,
          |maskVal * ((KA s₁ r + KD s₁ r) * (KA s₂ r + KD s₂ r) - KA s₁ r * KA s₂ r)| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ))
      ≤ ∑ r ∈ Finset.Ico a b, ((maskAbsHi : ℝ) / (iScale : ℝ)) *
          (((kDMax s₁ : ℝ) / (iScale : ℝ)) * ((kAMax s₂ : ℝ) / (iScale : ℝ)) +
           ((kAMax s₁ : ℝ) / (iScale : ℝ)) * ((kDMax s₂ : ℝ) / (iScale : ℝ)) +
           ((kDMax s₁ : ℝ) / (iScale : ℝ)) * ((kDMax s₂ : ℝ) / (iScale : ℝ))) *
          Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) := Finset.sum_le_sum hterm
    _ = ((maskAbsHi : ℝ) / (iScale : ℝ)) *
          (((kDMax s₁ : ℝ) / (iScale : ℝ)) * ((kAMax s₂ : ℝ) / (iScale : ℝ)) +
           ((kAMax s₁ : ℝ) / (iScale : ℝ)) * ((kDMax s₂ : ℝ) / (iScale : ℝ)) +
           ((kDMax s₁ : ℝ) / (iScale : ℝ)) * ((kDMax s₂ : ℝ) / (iScale : ℝ))) *
          ∑ r ∈ Finset.Ico a b, Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ _ := hprod.2

/-- Bilinear Hankel contraction of a single radial block `[a, b)` for `mask * K s₁ r * K s₂ r`
against the 11×11 angular matrix `PsiBox`, using precomputed radial power moments `EBox[0..2L-2]`. -/
def evalHankelBlockBox (a b L : ℕ) (maskBox : IBox)
    (pBox : Fin 11 → List IBox) (errK : Fin 11 → ℤ)
    (PsiBox : Fin 11 → Fin 11 → CBox) (EBox : List CBox) : CBox :=
  let zeroC := CBox.ofIBox (IBox.ofInt 0)
  let zeroI := IBox.ofInt 0
  let T : Fin 11 → ℕ → CBox := fun s₁ k₂ =>
    (List.finRange 11).foldl (fun acc s₂ =>
      acc.add (CBox.mulIBox ((pBox s₂).getD k₂ zeroI) (PsiBox s₁ s₂))) zeroC
  let Q : ℕ → ℕ → CBox := fun k₁ k₂ =>
    (List.finRange 11).foldl (fun acc s₁ =>
      acc.add (CBox.mulIBox ((pBox s₁).getD k₁ zeroI) (T s₁ k₂))) zeroC
  let mainSum : CBox := (List.range L).foldl (fun acc₁ k₁ =>
    (List.range L).foldl (fun acc₂ k₂ =>
      acc₂.add ((Q k₁ k₂).mulFast (EBox.getD (k₁ + k₂) zeroC))) acc₁) zeroC
  let mainBox := CBox.mulIBox maskBox mainSum
  let kMax : Fin 11 → ℤ := fun s => ((pBox s).map IBox.absHi).sum + errK s
  let errSum : IBox := (List.finRange 11).foldl (fun acc₁ s₁ =>
    (List.finRange 11).foldl (fun acc₂ s₂ =>
      let psiHi := IBox.mk 0 (PsiBox s₁ s₂).normL1Hi
      let e12 := ((IBox.mk 0 (errK s₁)).mulFast (IBox.mk 0 (kMax s₂))).add
        ((IBox.mk 0 (kMax s₁)).mulFast (IBox.mk 0 (errK s₂)))
      acc₂.add (psiHi.mulFast e12)) acc₁) zeroI
  let radErr := (((IBox.mk 0 maskBox.absHi).mulFast errSum).mulFast (geomSumPosBox a b)).hi
  mainBox.widen radErr

private lemma foldl_cbox_add_mem {α : Type*} (L : List α) (f : α → CBox) (g : α → ℂ)
    (h : ∀ x ∈ L, (f x).mem (g x)) (init : CBox) (z0 : ℂ) (h0 : init.mem z0) :
    (L.foldl (fun acc x => acc.add (f x)) init).mem (z0 + (L.map g).sum) := by
  induction L generalizing init z0 with
  | nil => simpa using h0
  | cons a t ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have h1 := ih (fun x hx => h x (by simp [hx])) (init.add (f a)) (z0 + g a) (CBox.mem_add h0 (h a (by simp)))
      rwa [add_assoc] at h1

private lemma sum_range_list_complex (n : ℕ) (g : ℕ → ℂ) :
    ((List.range n).map g).sum = ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih, Finset.sum_range_succ]

private lemma evalPoly_abs_le_absHi_sum {pBox : List IBox} {p : List ℝ} (hm : PolyMem pBox p)
    {u : ℝ} (hu : |u| ≤ 1) :
    |evalPoly p u| ≤ (((pBox.map IBox.absHi).sum : ℤ) : ℝ) / (iScale : ℝ) := by
  rw [evalPoly_eq_sum]
  have h1 : |∑ k : Fin p.length, (p[k.val]'k.isLt) * u ^ k.val| ≤
      ∑ k : Fin p.length, |(p[k.val]'k.isLt)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
    rw [abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hu)
  have h2 : ∑ k : Fin p.length, |(p[k.val]'k.isLt)| ≤
      ∑ k : Fin pBox.length, ((pBox[k.val]'k.isLt).absHi : ℝ) / (iScale : ℝ) := by
    have heq := hm.length_eq
    exact Finset.sum_bij (fun k _ => ⟨k.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun k _ => by exact IBox.abs_le_absHi (hm.getElem_mem k.val (by omega)))
  have h3 : ∑ k : Fin pBox.length, ((pBox[k.val]'k.isLt).absHi : ℝ) / (iScale : ℝ) =
      (((pBox.map IBox.absHi).sum : ℤ) : ℝ) / (iScale : ℝ) := by
    rw [← Finset.sum_div]
    congr 1
    have haux : ∀ L : List IBox, ∑ k : Fin L.length, ((L[k.val]'k.isLt).absHi : ℝ) = ((L.map IBox.absHi).sum : ℤ) := by
      intro L; induction L with
      | nil => simp
      | cons a t ih => simp only [List.length_cons, Fin.sum_univ_succ, List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons, List.sum_cons, Int.cast_add]; rw [ih]
    exact haux pBox
  exact (h1.trans h2).trans_eq h3

theorem mem_evalHankelBlockBox {a b rc W L m : ℕ} (hab : a ≤ b) (hW : 0 < W) (hb : b ≤ 98264)
    (hdist : ∀ r ∈ Finset.Ico a b, |(r : ℝ) - (rc : ℝ)| ≤ (W : ℝ))
    {maskVal : ℝ} {maskBox : IBox} (hmask : maskBox.mem maskVal)
    {K : Fin 11 → ℕ → ℝ} {pBox : Fin 11 → List IBox} {p : Fin 11 → List ℝ} {errK : Fin 11 → ℤ}
    (hplen : ∀ s, (pBox s).length = L) (hpm : ∀ s, PolyMem (pBox s) (p s))
    (herr_nn : ∀ s, 0 ≤ errK s)
    (hK : ∀ s, ∀ r ∈ Finset.Ico a b,
      |K s r - evalPoly (p s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤ (errK s : ℝ) / (iScale : ℝ))
    {PsiVal : Fin 11 → Fin 11 → ℂ} {PsiBox : Fin 11 → Fin 11 → CBox}
    (hPsi : ∀ s₁ s₂, (PsiBox s₁ s₂).mem (PsiVal s₁ s₂))
    {EBox : List CBox}
    (hE : ∀ d < 2 * L, (EBox.getD d (CBox.ofIBox (IBox.ofInt 0))).mem
      (∑ r ∈ Finset.Ico a b, (((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) *
        (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ))))) :
    (evalHankelBlockBox a b L maskBox pBox errK PsiBox EBox).mem
      (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (∑ r ∈ Finset.Ico a b, ((maskVal * K s₁ r * K s₂ r : ℝ) : ℂ) *
          (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) *
        PsiVal s₁ s₂) := by
  set EVal : ℕ → ℂ := fun d =>
    ∑ r ∈ Finset.Ico a b, (((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) *
      (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))
  set cVal : Fin 11 → ℕ → ℝ := fun s k => (p s).getD k 0
  have hc_mem : ∀ s (k : ℕ), k < L → ((pBox s).getD k (IBox.ofInt 0)).mem (cVal s k) := by
    intro s k hk
    have h1 : k < (pBox s).length := by rw [hplen s]; exact hk
    have h2 : k < (p s).length := by rw [← (hpm s).length_eq]; exact h1
    rw [List.getD_eq_getElem _ _ h1]
    dsimp [cVal]; rw [List.getD_eq_getElem _ _ h2]
    exact (hpm s).getElem_mem k h1
  have hT_mem : ∀ s₁ (k₂ : ℕ), k₂ < L →
      ((List.finRange 11).foldl (fun acc s₂ =>
        acc.add (CBox.mulIBox ((pBox s₂).getD k₂ (IBox.ofInt 0)) (PsiBox s₁ s₂)))
        (CBox.ofIBox (IBox.ofInt 0))).mem
      (∑ s₂ : Fin 11, ((cVal s₂ k₂ : ℝ) : ℂ) * PsiVal s₁ s₂) := by
    intro s₁ k₂ hk₂
    have h0 := foldl_cbox_add_mem (List.finRange 11)
      (fun s₂ => CBox.mulIBox ((pBox s₂).getD k₂ (IBox.ofInt 0)) (PsiBox s₁ s₂))
      (fun s₂ => ((cVal s₂ k₂ : ℝ) : ℂ) * PsiVal s₁ s₂)
      (fun s₂ _ => CBox.mem_mulIBox (hc_mem s₂ k₂ hk₂) (hPsi s₁ s₂))
      (CBox.ofIBox (IBox.ofInt 0)) 0 (CBox.mem_ofIBox (by simpa using IBox.mem_ofInt 0))
    rw [zero_add, sum_finRange_11_complex] at h0; exact h0
  have hQ_mem : ∀ k₁ k₂, k₁ < L → k₂ < L →
      ((List.finRange 11).foldl (fun acc s₁ =>
        acc.add (CBox.mulIBox ((pBox s₁).getD k₁ (IBox.ofInt 0))
          ((List.finRange 11).foldl (fun acc₂ s₂ =>
            acc₂.add (CBox.mulIBox ((pBox s₂).getD k₂ (IBox.ofInt 0)) (PsiBox s₁ s₂)))
            (CBox.ofIBox (IBox.ofInt 0)))))
        (CBox.ofIBox (IBox.ofInt 0))).mem
      (∑ s₁ : Fin 11, ((cVal s₁ k₁ : ℝ) : ℂ) * ∑ s₂ : Fin 11, ((cVal s₂ k₂ : ℝ) : ℂ) * PsiVal s₁ s₂) := by
    intro k₁ k₂ hk₁ hk₂
    have h0 := foldl_cbox_add_mem (List.finRange 11) _ _
      (fun s₁ _ => CBox.mem_mulIBox (hc_mem s₁ k₁ hk₁) (hT_mem s₁ k₂ hk₂))
      (CBox.ofIBox (IBox.ofInt 0)) 0 (CBox.mem_ofIBox (by simpa using IBox.mem_ofInt 0))
    rw [zero_add, sum_finRange_11_complex] at h0; exact h0
  have hmain_inner : ∀ k₁, k₁ < L → ∀ (init : CBox) (z0 : ℂ), init.mem z0 →
      ((List.range L).foldl (fun acc₂ k₂ =>
        acc₂.add (((List.finRange 11).foldl (fun acc s₁ =>
          acc.add (CBox.mulIBox ((pBox s₁).getD k₁ (IBox.ofInt 0))
            ((List.finRange 11).foldl (fun acc' s₂ =>
              acc'.add (CBox.mulIBox ((pBox s₂).getD k₂ (IBox.ofInt 0)) (PsiBox s₁ s₂)))
              (CBox.ofIBox (IBox.ofInt 0)))))
          (CBox.ofIBox (IBox.ofInt 0))).mulFast (EBox.getD (k₁ + k₂) (CBox.ofIBox (IBox.ofInt 0))))) init).mem
      (z0 + ∑ k₂ ∈ Finset.range L,
        (∑ s₁ : Fin 11, ((cVal s₁ k₁ : ℝ) : ℂ) * ∑ s₂ : Fin 11, ((cVal s₂ k₂ : ℝ) : ℂ) * PsiVal s₁ s₂) * EVal (k₁ + k₂)) := by
    intro k₁ hk₁ init z0 h0
    have h1 := foldl_cbox_add_mem (List.range L) _ _
      (fun k₂ hk₂ => CBox.mem_mulFast (hQ_mem k₁ k₂ hk₁ (List.mem_range.mp hk₂)) (hE (k₁ + k₂) (by have := List.mem_range.mp hk₂; omega)))
      init z0 h0
    rwa [sum_range_list_complex] at h1
  have hmain_outer : ∀ n, n ≤ L →
      ((List.range n).foldl (fun acc₁ k₁ =>
        (List.range L).foldl (fun acc₂ k₂ =>
          acc₂.add (((List.finRange 11).foldl (fun acc s₁ =>
            acc.add (CBox.mulIBox ((pBox s₁).getD k₁ (IBox.ofInt 0))
              ((List.finRange 11).foldl (fun acc' s₂ =>
                acc'.add (CBox.mulIBox ((pBox s₂).getD k₂ (IBox.ofInt 0)) (PsiBox s₁ s₂)))
                (CBox.ofIBox (IBox.ofInt 0)))))
            (CBox.ofIBox (IBox.ofInt 0))).mulFast (EBox.getD (k₁ + k₂) (CBox.ofIBox (IBox.ofInt 0))))) acc₁)
        (CBox.ofIBox (IBox.ofInt 0))).mem
      (∑ k₁ ∈ Finset.range n, ∑ k₂ ∈ Finset.range L,
        (∑ s₁ : Fin 11, ((cVal s₁ k₁ : ℝ) : ℂ) * ∑ s₂ : Fin 11, ((cVal s₂ k₂ : ℝ) : ℂ) * PsiVal s₁ s₂) * EVal (k₁ + k₂)) := by
    intro n; induction n with
    | zero => intro _; simpa using CBox.mem_ofIBox (IBox.mem_ofInt 0)
    | succ k ih =>
        intro hk
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
        exact hmain_inner k (by omega) _ _ (ih (by omega))
  have hmain_m := CBox.mem_mulIBox hmask (hmain_outer L le_rfl)
  -- Identify the polynomial double sum with the exact radial polynomial sum
  have hpoly_eq : ((maskVal : ℝ) : ℂ) *
      (∑ k₁ ∈ Finset.range L, ∑ k₂ ∈ Finset.range L,
        (∑ s₁ : Fin 11, ((cVal s₁ k₁ : ℝ) : ℂ) * ∑ s₂ : Fin 11, ((cVal s₂ k₂ : ℝ) : ℂ) * PsiVal s₁ s₂) * EVal (k₁ + k₂)) =
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (∑ r ∈ Finset.Ico a b,
          ((maskVal * evalPoly (p s₁) (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) *
              evalPoly (p s₂) (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) *
        PsiVal s₁ s₂ := by
    have hev : ∀ s (u : ℝ), evalPoly (p s) u = ∑ k ∈ Finset.range L, cVal s k * u ^ k := by
      intro s u
      rw [evalPoly_eq_sum]
      have hlen : (p s).length = L := by rw [← (hpm s).length_eq, hplen s]
      rw [← Finset.sum_range (fun k => cVal s k * u ^ k)]
      subst hlen
      refine Finset.sum_congr rfl (fun k _ => ?_)
      dsimp [cVal]; rw [List.getD_eq_getElem _ _ k.isLt]
    simp_rw [hev]
    -- Expand both sides into the 5-fold sum over (s₁, s₂, r, k₁, k₂)
    have h_rhs : ∀ s₁ s₂ : Fin 11,
        (∑ r ∈ Finset.Ico a b,
          ((maskVal * (∑ k₁ ∈ Finset.range L, cVal s₁ k₁ * (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ k₁) *
              (∑ k₂ ∈ Finset.range L, cVal s₂ k₂ * (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ k₂) : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) *
          PsiVal s₁ s₂ =
        ∑ k₁ ∈ Finset.range L, ∑ k₂ ∈ Finset.range L,
          ((maskVal : ℝ) : ℂ) * (((cVal s₁ k₁ : ℝ) : ℂ) * (((cVal s₂ k₂ : ℝ) : ℂ) * PsiVal s₁ s₂)) * EVal (k₁ + k₂) := by
      intro s₁ s₂
      rw [Finset.sum_mul]
      have h1 : ∀ r ∈ Finset.Ico a b,
          ((maskVal * (∑ k₁ ∈ Finset.range L, cVal s₁ k₁ * (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ k₁) *
              (∑ k₂ ∈ Finset.range L, cVal s₂ k₂ * (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ k₂) : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ))) * PsiVal s₁ s₂ =
          ∑ k₁ ∈ Finset.range L, ∑ k₂ ∈ Finset.range L,
            ((maskVal : ℝ) : ℂ) * (((cVal s₁ k₁ : ℝ) : ℂ) * (((cVal s₂ k₂ : ℝ) : ℂ) * PsiVal s₁ s₂)) *
              ((((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ (k₁ + k₂) : ℝ) : ℂ) *
                (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) := by
        intro r _
        push_cast
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k₁ _ => ?_)
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k₂ _ => ?_)
        rw [pow_add]; push_cast; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k₁ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k₂ _ => ?_)
      dsimp [EVal]; rw [Finset.mul_sum]
    simp_rw [h_rhs]
    rw [Finset.sum_comm]
    have hswap1 : ∀ s₁ : Fin 11,
        ∑ s₂ : Fin 11, ∑ k₁ ∈ Finset.range L, ∑ k₂ ∈ Finset.range L,
          ((maskVal : ℝ) : ℂ) * (((cVal s₁ k₁ : ℝ) : ℂ) * (((cVal s₂ k₂ : ℝ) : ℂ) * PsiVal s₁ s₂)) * EVal (k₁ + k₂) =
        ∑ k₁ ∈ Finset.range L, ∑ k₂ ∈ Finset.range L, ∑ s₂ : Fin 11,
          ((maskVal : ℝ) : ℂ) * (((cVal s₁ k₁ : ℝ) : ℂ) * (((cVal s₂ k₂ : ℝ) : ℂ) * PsiVal s₁ s₂)) * EVal (k₁ + k₂) := by
      intro s₁; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_comm)
    rw [Finset.sum_comm]
    simp_rw [hswap1]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k₁ _ => ?_)
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k₂ _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun s₁ _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun s₂ _ => by ring)
  rw [hpoly_eq] at hmain_m
  -- Now bound the approximation difference by `radErr / iScale`
  set kMaxZ : Fin 11 → ℤ := fun s => ((pBox s).map IBox.absHi).sum + errK s
  have hkMax_nn : ∀ s, 0 ≤ kMaxZ s := fun s => by
    have hsum_nn : (0 : ℤ) ≤ ((pBox s).map IBox.absHi).sum := by
      have h1 : ∀ L : List IBox, (0 : ℤ) ≤ (L.map IBox.absHi).sum := by
        intro L; induction L with
        | nil => simp
        | cons a t ih =>
            simp only [List.map_cons, List.sum_cons]
            have ha : 0 ≤ a.absHi := by unfold IBox.absHi; omega
            omega
      exact h1 (pBox s)
    dsimp [kMaxZ]; have := herr_nn s; omega
  have hP_le : ∀ s, ∀ r ∈ Finset.Ico a b,
      |evalPoly (p s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤ (kMaxZ s : ℝ) / (iScale : ℝ) := by
    intro s r hr
    have hu : |((r : ℝ) - (rc : ℝ)) / (W : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos (Nat.cast_pos.mpr hW), div_le_one (Nat.cast_pos.mpr hW)]
      exact hdist r hr
    have h1 := evalPoly_abs_le_absHi_sum (hpm s) hu
    have h2 : (((pBox s).map IBox.absHi).sum : ℝ) ≤ (kMaxZ s : ℝ) := by
      dsimp [kMaxZ]; push_cast; have : (0 : ℝ) ≤ (errK s : ℝ) := by exact_mod_cast herr_nn s; linarith
    exact h1.trans (div_le_div_of_nonneg_right h2 iScale_pos.le)
  have hK_le : ∀ s, ∀ r ∈ Finset.Ico a b, |K s r| ≤ (kMaxZ s : ℝ) / (iScale : ℝ) := by
    intro s r hr
    have hu : |((r : ℝ) - (rc : ℝ)) / (W : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos (Nat.cast_pos.mpr hW), div_le_one (Nat.cast_pos.mpr hW)]
      exact hdist r hr
    have h1 := evalPoly_abs_le_absHi_sum (hpm s) hu
    have h2 := hK s r hr
    have htri : |K s r| ≤ |evalPoly (p s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| +
        |K s r - evalPoly (p s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| := by
      have : K s r = evalPoly (p s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) +
          (K s r - evalPoly (p s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))) := by ring
      rw [this]; exact abs_add_le _ _
    refine htri.trans ?_
    have heq : (kMaxZ s : ℝ) / (iScale : ℝ) = (((pBox s).map IBox.absHi).sum : ℝ) / (iScale : ℝ) + (errK s : ℝ) / (iScale : ℝ) := by
      dsimp [kMaxZ]; push_cast; rw [add_div]
    rw [heq]; exact add_le_add h1 h2
  have hpsi_nn : ∀ s₁ s₂, (0 : ℤ) ≤ (PsiBox s₁ s₂).normL1Hi := fun s₁ s₂ => by
    have h1 := (norm_nonneg (PsiVal s₁ s₂)).trans (CBox.norm_le_normL1Hi (hPsi s₁ s₂))
    rw [le_div_iff₀ iScale_pos, zero_mul] at h1; exact_mod_cast h1
  have hmask_nn : (0 : ℤ) ≤ maskBox.absHi := by
    have h1 := (abs_nonneg maskVal).trans (IBox.abs_le_absHi hmask)
    rw [le_div_iff₀ iScale_pos, zero_mul] at h1; exact_mod_cast h1
  have herr_sum_mem : ((List.finRange 11).foldl (fun acc₁ s₁ =>
      (List.finRange 11).foldl (fun acc₂ s₂ =>
        acc₂.add ((IBox.mk 0 (PsiBox s₁ s₂).normL1Hi).mulFast
          (((IBox.mk 0 (errK s₁)).mulFast (IBox.mk 0 (kMaxZ s₂))).add
            ((IBox.mk 0 (kMaxZ s₁)).mulFast (IBox.mk 0 (errK s₂)))))) acc₁) (IBox.ofInt 0)).mem
      (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, (((PsiBox s₁ s₂).normL1Hi : ℝ) / (iScale : ℝ)) *
        (((errK s₁ : ℝ) / (iScale : ℝ)) * ((kMaxZ s₂ : ℝ) / (iScale : ℝ)) +
         ((kMaxZ s₁ : ℝ) / (iScale : ℝ)) * ((errK s₂ : ℝ) / (iScale : ℝ)))) := by
    have houter : ∀ (L : List (Fin 11)) (init : IBox) (x0 : ℝ), init.mem x0 →
        (L.foldl (fun acc₁ s₁ =>
          (List.finRange 11).foldl (fun acc₂ s₂ =>
            acc₂.add ((IBox.mk 0 (PsiBox s₁ s₂).normL1Hi).mulFast
              (((IBox.mk 0 (errK s₁)).mulFast (IBox.mk 0 (kMaxZ s₂))).add
                ((IBox.mk 0 (kMaxZ s₁)).mulFast (IBox.mk 0 (errK s₂)))))) acc₁) init).mem
        (x0 + (L.map (fun s₁ => ∑ s₂ : Fin 11, (((PsiBox s₁ s₂).normL1Hi : ℝ) / (iScale : ℝ)) *
          (((errK s₁ : ℝ) / (iScale : ℝ)) * ((kMaxZ s₂ : ℝ) / (iScale : ℝ)) +
           ((kMaxZ s₁ : ℝ) / (iScale : ℝ)) * ((errK s₂ : ℝ) / (iScale : ℝ))))).sum) := by
      intro L; induction L with
      | nil => intro init x0 h0; simpa using h0
      | cons a t ih =>
          intro init x0 h0
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          have h1 := foldl_ibox_add_mem (List.finRange 11) _ _ (fun s₂ _ =>
            IBox.mem_mulFast
              (IBox.mem_mk_zero_hi (hpsi_nn a s₂))
              (IBox.mem_add
                (IBox.mem_mulFast
                  (IBox.mem_mk_zero_hi (herr_nn a))
                  (IBox.mem_mk_zero_hi (hkMax_nn s₂)))
                (IBox.mem_mulFast
                  (IBox.mem_mk_zero_hi (hkMax_nn a))
                  (IBox.mem_mk_zero_hi (herr_nn s₂))))) init x0 h0
          rw [sum_finRange_11_real] at h1
          have h2 := ih _ _ h1
          rwa [add_assoc] at h2
    have h0 := houter (List.finRange 11) (IBox.ofInt 0) 0 (by simpa using IBox.mem_ofInt 0)
    rw [zero_add, sum_finRange_11_real] at h0; exact h0
  have hrad_mem := IBox.mem_mulFast
    (IBox.mem_mulFast (IBox.mem_mk_zero_hi hmask_nn :
      (IBox.mk 0 maskBox.absHi).mem ((maskBox.absHi : ℝ) / (iScale : ℝ))) herr_sum_mem)
    (mem_geomSumPosBox hab hb)
  have hdiff : ‖(∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (∑ r ∈ Finset.Ico a b, ((maskVal * K s₁ r * K s₂ r : ℝ) : ℂ) *
          (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) *
        PsiVal s₁ s₂) -
      (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (∑ r ∈ Finset.Ico a b,
          ((maskVal * evalPoly (p s₁) (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) *
              evalPoly (p s₂) (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) *
        PsiVal s₁ s₂)‖ ≤
      (((((IBox.mk 0 maskBox.absHi).mulFast
        ((List.finRange 11).foldl (fun acc₁ s₁ =>
          (List.finRange 11).foldl (fun acc₂ s₂ =>
            acc₂.add ((IBox.mk 0 (PsiBox s₁ s₂).normL1Hi).mulFast
              (((IBox.mk 0 (errK s₁)).mulFast (IBox.mk 0 (kMaxZ s₂))).add
                ((IBox.mk 0 (kMaxZ s₁)).mulFast (IBox.mk 0 (errK s₂)))))) acc₁) (IBox.ofInt 0))).mulFast
        (geomSumPosBox a b)).hi : ℤ) : ℝ) / (iScale : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hstep1 : ∑ s₁ : Fin 11, ‖∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Ico a b, ((maskVal * K s₁ r * K s₂ r : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) * PsiVal s₁ s₂ -
          ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Ico a b,
            ((maskVal * evalPoly (p s₁) (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) *
                evalPoly (p s₂) (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) : ℝ) : ℂ) *
              (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) * PsiVal s₁ s₂‖ ≤
        ((maskBox.absHi : ℝ) / (iScale : ℝ)) *
          (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, (((PsiBox s₁ s₂).normL1Hi : ℝ) / (iScale : ℝ)) *
            (((errK s₁ : ℝ) / (iScale : ℝ)) * ((kMaxZ s₂ : ℝ) / (iScale : ℝ)) +
             ((kMaxZ s₁ : ℝ) / (iScale : ℝ)) * ((errK s₂ : ℝ) / (iScale : ℝ)))) *
          (∑ r ∈ Finset.Ico a b, Real.exp ((7 / 20000 : ℝ) * (r : ℝ))) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum (fun s₁ _ => ?_)
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s₂ _ => ?_))
      rw [← sub_mul, ← Finset.sum_sub_distrib, norm_mul]
      have hr_le : ‖∑ r ∈ Finset.Ico a b,
            (((maskVal * K s₁ r * K s₂ r : ℝ) : ℂ) *
              (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ))) -
             ((maskVal * evalPoly (p s₁) (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) *
                evalPoly (p s₂) (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) : ℝ) : ℂ) *
              (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ))))‖ ≤
          ((maskBox.absHi : ℝ) / (iScale : ℝ)) *
            (((errK s₁ : ℝ) / (iScale : ℝ)) * ((kMaxZ s₂ : ℝ) / (iScale : ℝ)) +
             ((kMaxZ s₁ : ℝ) / (iScale : ℝ)) * ((errK s₂ : ℝ) / (iScale : ℝ))) *
            (∑ r ∈ Finset.Ico a b, Real.exp ((7 / 20000 : ℝ) * (r : ℝ))) := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun r hr => ?_)
        rw [← sub_mul, norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          rootOfUnity_zpow_norm, mul_one]
        have hexp : ‖Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ))‖ = Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) := by
          have : ((7 / 20000 : ℝ) : ℂ) * (r : ℂ) = (((7 / 20000 : ℝ) * (r : ℝ) : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.norm_exp_ofReal]
        rw [hexp]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
        have hfac : maskVal * K s₁ r * K s₂ r -
            maskVal * evalPoly (p s₁) (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) *
              evalPoly (p s₂) (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) =
            maskVal * ((K s₁ r - evalPoly (p s₁) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))) * K s₂ r +
              evalPoly (p s₁) (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) *
                (K s₂ r - evalPoly (p s₂) (((r : ℝ) - (rc : ℝ)) / (W : ℝ)))) := by ring
        rw [hfac, abs_mul]
        refine mul_le_mul (IBox.abs_le_absHi hmask) ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
          (div_nonneg (by exact_mod_cast hmask_nn) iScale_pos.le)
        · rw [abs_mul]; exact mul_le_mul (hK s₁ r hr) (hK_le s₂ r hr) (abs_nonneg _) (div_nonneg (by exact_mod_cast (herr_nn s₁)) iScale_pos.le)
        · rw [abs_mul]; exact mul_le_mul (hP_le s₁ r hr) (hK s₂ r hr) (abs_nonneg _) (div_nonneg (by exact_mod_cast (hkMax_nn s₁)) iScale_pos.le)
      have hmul := mul_le_mul hr_le (CBox.norm_le_normL1Hi (hPsi s₁ s₂)) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (div_nonneg (by exact_mod_cast hmask_nn) iScale_pos.le)
          (add_nonneg (mul_nonneg (div_nonneg (by exact_mod_cast (herr_nn s₁)) iScale_pos.le) (div_nonneg (by exact_mod_cast (hkMax_nn s₂)) iScale_pos.le))
            (mul_nonneg (div_nonneg (by exact_mod_cast (hkMax_nn s₁)) iScale_pos.le) (div_nonneg (by exact_mod_cast (herr_nn s₂)) iScale_pos.le))))
          (Finset.sum_nonneg (fun _ _ => Real.exp_nonneg _)))
      exact hmul.trans_eq (by ring)
    exact hstep1.trans hrad_mem.2
  exact CBox.mem_widen hmain_m hdiff

end TrialJCertHankel

end PrimeGap186
