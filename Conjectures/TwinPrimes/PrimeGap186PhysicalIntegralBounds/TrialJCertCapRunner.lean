import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertHankel

open scoped BigOperators

namespace PrimeGap186

section TrialJCertCapRunner

/-! ### Fast Shared-Basis Radial Block Power List (`E_0 .. E_{2L-2}`) -/

/-- Iterative `IBox` bound for `u ^ n / n!`, avoiding `IBox.ofRat 1 (n!)` underflow when `n! > iScale`. -/
def powDivFactBox (u : IBox) : ℕ → IBox
  | 0 => IBox.ofInt 1
  | k + 1 => (powDivFactBox u k).mulFast (u.mulFast (IBox.ofRat 1 ((k + 1 : ℕ) : ℤ)))

lemma mem_powDivFactBox {u : IBox} {x : ℝ} (hu : u.mem x) :
    ∀ n : ℕ, (powDivFactBox u n).mem (x ^ n / (Nat.factorial n : ℝ))
  | 0 => by
      simp only [powDivFactBox, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      simpa using IBox.mem_ofInt 1
  | k + 1 => by
      have ih := mem_powDivFactBox hu k
      have hk_pos : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) := by omega
      have hrat := IBox.mem_ofRat 1 hk_pos
      have hmul := IBox.mem_mulFast ih (IBox.mem_mulFast hu hrat)
      have heq : (x ^ k / (Nat.factorial k : ℝ)) * (x * (((1 : ℤ) : ℝ) / (((k + 1 : ℕ) : ℤ) : ℝ))) =
          x ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
        rw [pow_succ, Nat.factorial_succ]
        push_cast
        field_simp
      rwa [heq] at hmul



/-- Compute `[E_0(m), ..., E_{2*L-2}(m)]` on radial block `[a, b)` sharing `expRc`, `uBox`,
`basis`, `sps`, and `errInt` across all `d < 2 * L - 1`. -/
def evalRBlockPowListBox (a b rc W L Nt m : ℕ) (sps : List ℤ) : List CBox :=
  let expRc := CBox.expPosConjRoot jM m rc 16 8 jSigmaNum jSigmaDen
  let uBox := expArgPosBox jM m W jSigmaNum jSigmaDen
  let basis := evalCBasis uBox Nt
  let uRe := IBox.ofRat (7 * (W : ℤ)) 20000
  let uIm := IBox.pi.mulFast (IBox.ofRat (2 * (W : ℤ) * (m : ℤ)) (jM : ℤ))
  let uHi := uRe.add uIm
  let expU := uHi.expHalve 13
  let expRcHi := (IBox.ofRat (7 * (rc : ℤ)) 20000).expHalve 16
  let remBox := (powDivFactBox uHi Nt).mulFast expU
  let errInt := ((expRcHi.mulFast (IBox.ofInt ((b - a : ℕ) : ℤ))).mulFast remBox).hi
  (List.range (2 * L)).map (fun d =>
    let moms := (List.range Nt).map (fun n =>
      IBox.ofRat (sps.getD (d + n) 0) ((W : ℤ) ^ (d + n)))
    evalBlockFromBasis expRc moms basis errInt)

lemma length_evalRBlockPowListBox (a b rc W L Nt m : ℕ) (sps : List ℤ) :
    (evalRBlockPowListBox a b rc W L Nt m sps).length = 2 * L := by
  simp [evalRBlockPowListBox]

theorem mem_evalRBlockPowListBox {a b rc W L Nt P m : ℕ}
    (hab : a ≤ b) (hW : 0 < W) (hrc : rc ≤ 98264) (hW_le : W ≤ 1400) (hm : m < 112)
    (hdist : ∀ r ∈ Finset.Ico a b, |(r : ℝ) - (rc : ℝ)| ≤ (W : ℝ))
    (hP : 2 * L + Nt ≤ P + 1) :
    ∀ d < 2 * L,
      ((evalRBlockPowListBox a b rc W L Nt m (shiftedPowSums a b rc P)).getD d (CBox.ofIBox (IBox.ofInt 0))).mem
        (∑ r ∈ Finset.Ico a b, (((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) *
          (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) := by
  intro d hd
  set w : ℂ := ((7 / 20000 : ℝ) : ℂ) + (-(2 * Real.pi * (m : ℝ) / (jM : ℝ)) : ℝ) * Complex.I
  have hsum_eq : (∑ r ∈ Finset.Ico a b, (((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) *
        (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) =
      ∑ r ∈ Finset.Ico a b, (((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) * Complex.exp (w * (r : ℂ)) :=
    Finset.sum_congr rfl (fun r _ => by rw [exp_pos_conj_root_eq])
  rw [hsum_eq]
  have hrc_small : |(((jSigmaNum : ℝ) / (jSigmaDen : ℝ)) * (rc : ℝ)) / ((2 ^ 16 : ℕ) : ℝ)| ≤ 1 / 1000 := by
    dsimp [jSigmaNum, jSigmaDen]
    rw [abs_of_nonneg (by positivity)]
    have hrcr : (rc : ℝ) ≤ 98264 := by exact_mod_cast hrc
    norm_num; linarith only [hrcr]
  have hexp := CBox.mem_expPosConjRoot (M := jM) (m := m) (jc := rc) (k_exp := 16) (k_trig := 8)
    (by decide) (by decide) hrc_small
  have hexp_eq : Complex.exp ((((jSigmaNum : ℝ) / (jSigmaDen : ℝ)) : ℂ) * (rc : ℂ)) *
      rootOfUnity jM ^ (-((m * rc : ℕ) : ℤ)) = Complex.exp (w * (rc : ℂ)) := by
    have hs : (((jSigmaNum : ℝ) / (jSigmaDen : ℝ)) : ℂ) = ((7 / 20000 : ℝ) : ℂ) := by
      dsimp [jSigmaNum, jSigmaDen]; norm_num
    rw [hs]
    exact exp_pos_conj_root_eq jM m rc (7 / 20000 : ℝ)
  rw [hexp_eq] at hexp
  have hu := mem_expArgPosBox (M := jM) (m := m) (W := W) (by decide)
    (sigmaNum := jSigmaNum) (sigmaDen := jSigmaDen) (by decide)
  have hu_eq : ((((jSigmaNum : ℝ) / (jSigmaDen : ℝ) : ℝ) : ℂ) +
      (-(2 * Real.pi * (m : ℝ) / (jM : ℝ)) : ℝ) * Complex.I) * (W : ℂ) = w * (W : ℂ) := by
    dsimp [w, jSigmaNum, jSigmaDen]; push_cast; rfl
  rw [hu_eq] at hu
  have hbasis := mem_evalCBasis hu Nt
  have hWr : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  have hmoms : ∀ n (hn : n < Nt),
      (((List.range Nt).map (fun n => IBox.ofRat ((shiftedPowSums a b rc P).getD (d + n) 0) ((W : ℤ) ^ (d + n))))[n]'(by simp [hn])).mem
        (∑ r ∈ Finset.Ico a b, ((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d) * (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ n) := by
    intro n hn
    simp only [List.getElem_map, List.getElem_range]
    have hpow_pos : (0 : ℤ) < (W : ℤ) ^ (d + n) := pow_pos (Int.natCast_pos.mpr hW) (d + n)
    have hrat := IBox.mem_ofRat ((shiftedPowSums a b rc P).getD (d + n) 0) hpow_pos
    have hval : (((shiftedPowSums a b rc P).getD (d + n) 0 : ℤ) : ℝ) / (((W : ℤ) ^ (d + n) : ℤ) : ℝ) =
        ∑ r ∈ Finset.Ico a b, ((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d) * (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ n := by
      rw [shiftedPowSums_getD a b rc P hab (by omega), Finset.sum_div]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [← pow_add, div_pow]; push_cast; rfl
    rwa [hval] at hrat
  have herr : Real.exp (w.re * (rc : ℝ)) *
      (∑ r ∈ Finset.Ico a b, |(((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d|) *
      ((‖w‖ * (W : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (W : ℝ))) ≤
      ((((((IBox.ofRat (7 * (rc : ℤ)) 20000).expHalve 16).mulFast (IBox.ofInt ((b - a : ℕ) : ℤ))).mulFast
        ((powDivFactBox ((IBox.ofRat (7 * (W : ℤ)) 20000).add
          (IBox.pi.mulFast (IBox.ofRat (2 * (W : ℤ) * (m : ℤ)) (jM : ℤ)))) Nt).mulFast
          (((IBox.ofRat (7 * (W : ℤ)) 20000).add
            (IBox.pi.mulFast (IBox.ofRat (2 * (W : ℤ) * (m : ℤ)) (jM : ℤ)))).expHalve 13))).hi : ℤ) : ℝ) / (iScale : ℝ) := by
    set uReR : ℝ := (7 * (W : ℝ)) / 20000
    set uImR : ℝ := Real.pi * ((2 * (W : ℝ) * (m : ℝ)) / (jM : ℝ))
    have hw_le : ‖w‖ * (W : ℝ) ≤ uReR + uImR := by
      have hnorm : ‖w‖ ≤ |w.re| + |w.im| := by
        have h1 := norm_add_le (w.re : ℂ) ((w.im : ℂ) * Complex.I)
        have h2 : (w.re : ℂ) + (w.im : ℂ) * Complex.I = w := Complex.re_add_im w
        rw [h2, Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs] at h1
        exact h1
      have hwre : |w.re| = 7 / 20000 := by
        have : w.re = 7 / 20000 := by simp [w]
        rw [this]; norm_num
      have hwim : |w.im| = 2 * Real.pi * (m : ℝ) / (jM : ℝ) := by
        have : w.im = -(2 * Real.pi * (m : ℝ) / (jM : ℝ)) := by simp [w]
        rw [this, abs_neg, abs_of_nonneg (by positivity)]
      rw [hwre, hwim] at hnorm
      calc ‖w‖ * (W : ℝ) ≤ (7 / 20000 + 2 * Real.pi * (m : ℝ) / (jM : ℝ)) * (W : ℝ) :=
            mul_le_mul_of_nonneg_right hnorm (Nat.cast_nonneg W)
        _ = uReR + uImR := by dsimp [uReR, uImR]; ring
    have huRe_m : (IBox.ofRat (7 * (W : ℤ)) 20000).mem uReR := by
      simpa [uReR] using IBox.mem_ofRat (7 * (W : ℤ)) (by decide : (0 : ℤ) < 20000)
    have huIm_m : (IBox.pi.mulFast (IBox.ofRat (2 * (W : ℤ) * (m : ℤ)) (jM : ℤ))).mem uImR := by
      refine IBox.mem_mulFast IBox.mem_pi ?_
      simpa [uImR] using IBox.mem_ofRat (2 * (W : ℤ) * (m : ℤ)) (by decide : (0 : ℤ) < (jM : ℤ))
    have huHi_m := IBox.mem_add huRe_m huIm_m
    have huHi_small : |(uReR + uImR) / ((2 ^ 13 : ℕ) : ℝ)| ≤ 1 / 1000 := by
      rw [abs_of_nonneg (by dsimp [uReR, uImR]; positivity)]
      have hW_r : (W : ℝ) ≤ 1400 := by exact_mod_cast hW_le
      have hm_r : (m : ℝ) ≤ 111 := by exact_mod_cast Nat.le_pred_of_lt hm
      have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
      have huIm_le : uImR ≤ 4 * ((2 * 1400 * 111) / (jM : ℝ)) := by
        dsimp [uImR]
        refine mul_le_mul hpi ?_ (by positivity) (by norm_num)
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith only [hW_r, hm_r]
      have huRe_le : uReR ≤ 7 * 1400 / 20000 := by dsimp [uReR]; linarith only [hW_r]
      have hjM : (jM : ℝ) = 262144 := by unfold jM; norm_num
      rw [hjM] at huIm_le
      norm_num at huIm_le huRe_le ⊢; linarith only [huIm_le, huRe_le]
    have hexpU_m := IBox.mem_expHalve (k := 13) huHi_m huHi_small
    have hpdf_m := mem_powDivFactBox huHi_m Nt
    have hrem_m := IBox.mem_mulFast hpdf_m hexpU_m
    have hrc_m : (IBox.ofRat (7 * (rc : ℤ)) 20000).mem (w.re * (rc : ℝ)) := by
      have : w.re * (rc : ℝ) = (7 * (rc : ℝ)) / 20000 := by simp [w]; ring
      rw [this]
      simpa using IBox.mem_ofRat (7 * (rc : ℤ)) (by decide : (0 : ℤ) < 20000)
    have hrc_sm2 : |(w.re * (rc : ℝ)) / ((2 ^ 16 : ℕ) : ℝ)| ≤ 1 / 1000 := by
      have : w.re * (rc : ℝ) = (7 / 20000 : ℝ) * (rc : ℝ) := by simp [w]
      rw [this]; exact hrc_small
    have hexpRc_m := IBox.mem_expHalve (k := 16) hrc_m hrc_sm2
    have hba_m : (IBox.ofInt ((b - a : ℕ) : ℤ)).mem ((b - a : ℕ) : ℝ) := by
      simpa using IBox.mem_ofInt ((b - a : ℕ) : ℤ)
    have htot_m := IBox.mem_mulFast (IBox.mem_mulFast hexpRc_m hba_m) hrem_m
    have hsum_le : (∑ r ∈ Finset.Ico a b, |(((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d|) ≤ ((b - a : ℕ) : ℝ) := by
      calc (∑ r ∈ Finset.Ico a b, |(((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d|)
          ≤ ∑ _r ∈ Finset.Ico a b, (1 : ℝ) := by
            refine Finset.sum_le_sum (fun r hr => ?_)
            rw [abs_pow, abs_div, abs_of_pos hWr]
            exact pow_le_one₀ (div_nonneg (abs_nonneg _) hWr.le) ((div_le_one hWr).mpr (hdist r hr))
        _ = ((b - a : ℕ) : ℝ) := by simp [Nat.card_Ico]
    have hrem_le : (‖w‖ * (W : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (W : ℝ)) ≤
        ((uReR + uImR) ^ Nt / (Nat.factorial Nt : ℝ)) * Real.exp (uReR + uImR) := by
      exact mul_le_mul
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw_le Nt) (by positivity))
        (Real.exp_le_exp.mpr hw_le) (Real.exp_nonneg _) (by positivity)
    have hprod_le : Real.exp (w.re * (rc : ℝ)) *
        (∑ r ∈ Finset.Ico a b, |(((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d|) *
        ((‖w‖ * (W : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (W : ℝ))) ≤
        (Real.exp (w.re * (rc : ℝ)) * ((b - a : ℕ) : ℝ)) *
        (((uReR + uImR) ^ Nt / (Nat.factorial Nt : ℝ)) * Real.exp (uReR + uImR)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsum_le (Real.exp_nonneg _)) hrem_le
        (by positivity) (by positivity)
    exact hprod_le.trans htot_m.2
  have heval := mem_evalBlockFromBasis (a := a) (b := b) (jc := rc) (W := W) (Nt := Nt)
    hW hdist (g := fun r => (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d) (w := w)
    hexp hbasis.1 hbasis.2
    (moms := (List.range Nt).map (fun n => IBox.ofRat ((shiftedPowSums a b rc P).getD (d + n) 0) ((W : ℤ) ^ (d + n))))
    (by simp)
    (fun n hn => by rw [List.getD_eq_getElem _ _ (by simp [hn])]; exact hmoms n hn) herr
  unfold evalRBlockPowListBox
  dsimp only
  rw [List.getD_eq_getElem _ _ (by simp [hd]), List.getElem_map, List.getElem_range]
  exact heval

/-! ### Radial Polynomial Combinators (`addKernelPoly`, `evalHankelDiffBlockBox`) -/

/-- Sum two `Fin 11 → List IBox` polynomials of equal length `L` together with error and max bounds. -/
def addKernelPoly (p1 p2 : Fin 11 → List IBox) (e1 e2 k1 k2 : Fin 11 → ℤ) :
    (Fin 11 → List IBox) × (Fin 11 → ℤ) × (Fin 11 → ℤ) :=
  (fun s => List.zipWith IBox.add (p1 s) (p2 s),
   fun s => e1 s + e2 s,
   fun s => k1 s + k2 s)

private lemma polyMem_zipWith_add {p1Box p2Box : List IBox} {p1 p2 : List ℝ}
    (h1 : PolyMem p1Box p1) (h2 : PolyMem p2Box p2) (hlen : p1Box.length = p2Box.length) :
    PolyMem (List.zipWith IBox.add p1Box p2Box) (List.zipWith (· + ·) p1 p2) := by
  induction p1Box generalizing p2Box p1 p2 with
  | nil =>
      cases p2Box with
      | nil => cases p1 <;> cases p2 <;> simp_all [PolyMem]
      | cons _ _ => simp at hlen
  | cons a1 t1 ih =>
      cases p2Box with
      | nil => simp at hlen
      | cons a2 t2 =>
          cases p1 with
          | nil => exact False.elim h1
          | cons r1 s1 =>
              cases p2 with
              | nil => exact False.elim h2
              | cons r2 s2 =>
                  exact ⟨IBox.mem_add h1.1 h2.1, ih h1.2 h2.2 (by simpa using hlen)⟩

private lemma evalPoly_zipWith_add {p1 p2 : List ℝ} (hlen : p1.length = p2.length) (u : ℝ) :
    evalPoly (List.zipWith (· + ·) p1 p2) u = evalPoly p1 u + evalPoly p2 u := by
  induction p1 generalizing p2 with
  | nil =>
      cases p2 with
      | nil => simp [evalPoly]
      | cons _ _ => simp at hlen
  | cons a1 t1 ih =>
      cases p2 with
      | nil => simp at hlen
      | cons a2 t2 =>
          simp only [List.zipWith_cons_cons, evalPoly, ih (by simpa using hlen)]
          ring

lemma mem_addKernelPoly {a b rc W L : ℕ}
    {K1 K2 : Fin 11 → ℕ → ℝ}
    {p1Box p2Box : Fin 11 → List IBox} {p1 p2 : Fin 11 → List ℝ}
    {e1 e2 k1 k2 : Fin 11 → ℤ}
    (hlen1 : ∀ s, (p1Box s).length = L) (hlen2 : ∀ s, (p2Box s).length = L)
    (hp1 : ∀ s, PolyMem (p1Box s) (p1 s)) (hp2 : ∀ s, PolyMem (p2Box s) (p2 s))
    (happrox1 : ∀ s, ∀ r ∈ Finset.Ico a b,
      |K1 s r - evalPoly (p1 s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤ (e1 s : ℝ) / (iScale : ℝ))
    (happrox2 : ∀ s, ∀ r ∈ Finset.Ico a b,
      |K2 s r - evalPoly (p2 s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤ (e2 s : ℝ) / (iScale : ℝ))
    (hk1 : ∀ s, ∀ r ∈ Finset.Ico a b, |K1 s r| ≤ (k1 s : ℝ) / (iScale : ℝ))
    (hk2 : ∀ s, ∀ r ∈ Finset.Ico a b, |K2 s r| ≤ (k2 s : ℝ) / (iScale : ℝ)) :
    (∀ s, ((addKernelPoly p1Box p2Box e1 e2 k1 k2).1 s).length = L) ∧
    (∀ s, PolyMem ((addKernelPoly p1Box p2Box e1 e2 k1 k2).1 s) (List.zipWith (· + ·) (p1 s) (p2 s))) ∧
    (∀ s, ∀ r ∈ Finset.Ico a b,
      |(K1 s r + K2 s r) - evalPoly (List.zipWith (· + ·) (p1 s) (p2 s)) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤
        (((addKernelPoly p1Box p2Box e1 e2 k1 k2).2.1 s : ℤ) : ℝ) / (iScale : ℝ)) ∧
    (∀ s, ∀ r ∈ Finset.Ico a b,
      |K1 s r + K2 s r| ≤ (((addKernelPoly p1Box p2Box e1 e2 k1 k2).2.2 s : ℤ) : ℝ) / (iScale : ℝ)) := by
  refine ⟨fun s => by simp [addKernelPoly, hlen1 s, hlen2 s],
    fun s => polyMem_zipWith_add (hp1 s) (hp2 s) (by rw [hlen1 s, hlen2 s]),
    fun s r hr => ?_, fun s r hr => ?_⟩
  · have hlenR : (p1 s).length = (p2 s).length := by
      rw [← (hp1 s).length_eq, ← (hp2 s).length_eq, hlen1 s, hlen2 s]
    rw [evalPoly_zipWith_add hlenR]
    have hsplit : K1 s r + K2 s r - (evalPoly (p1 s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) +
        evalPoly (p2 s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))) =
        (K1 s r - evalPoly (p1 s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))) +
        (K2 s r - evalPoly (p2 s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))) := by ring
    rw [hsplit]
    calc |(K1 s r - evalPoly (p1 s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))) +
            (K2 s r - evalPoly (p2 s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ)))|
        ≤ |K1 s r - evalPoly (p1 s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| +
          |K2 s r - evalPoly (p2 s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| := abs_add_le _ _
      _ ≤ (e1 s : ℝ) / (iScale : ℝ) + (e2 s : ℝ) / (iScale : ℝ) := add_le_add (happrox1 s r hr) (happrox2 s r hr)
      _ = (((e1 s + e2 s : ℤ) : ℝ)) / (iScale : ℝ) := by push_cast; ring
  · calc |K1 s r + K2 s r| ≤ |K1 s r| + |K2 s r| := abs_add_le _ _
      _ ≤ (k1 s : ℝ) / (iScale : ℝ) + (k2 s : ℝ) / (iScale : ℝ) := add_le_add (hk1 s r hr) (hk2 s r hr)
      _ = (((k1 s + k2 s : ℤ) : ℝ)) / (iScale : ℝ) := by push_cast; ring

/-- Difference of two bilinear Hankel blocks: `mask * (K_A s₁ r * K_A s₂ r - K_B s₁ r * K_B s₂ r)`. -/
def evalHankelDiffBlockBox (a b L : ℕ) (maskBox : IBox)
    (pABox pBBox : Fin 11 → List IBox) (errA errB : Fin 11 → ℤ)
    (PsiBox : Fin 11 → Fin 11 → CBox) (EBox : List CBox) : CBox :=
  (evalHankelBlockBox a b L maskBox pABox errA PsiBox EBox).sub
    (evalHankelBlockBox a b L maskBox pBBox errB PsiBox EBox)

theorem mem_evalHankelDiffBlockBox {a b rc W L m : ℕ} (hab : a ≤ b) (hW : 0 < W) (hb : b ≤ 98264)
    (hdist : ∀ r ∈ Finset.Ico a b, |(r : ℝ) - (rc : ℝ)| ≤ (W : ℝ))
    {maskVal : ℝ} {maskBox : IBox} (hmask : maskBox.mem maskVal)
    {KA KB : Fin 11 → ℕ → ℝ}
    {pABox pBBox : Fin 11 → List IBox} {pA pB : Fin 11 → List ℝ}
    {errA errB : Fin 11 → ℤ}
    (hlenA : ∀ s, (pABox s).length = L) (hlenB : ∀ s, (pBBox s).length = L)
    (hpA : ∀ s, PolyMem (pABox s) (pA s)) (hpB : ∀ s, PolyMem (pBBox s) (pB s))
    (herrA_nn : ∀ s, 0 ≤ errA s) (herrB_nn : ∀ s, 0 ≤ errB s)
    (happroxA : ∀ s, ∀ r ∈ Finset.Ico a b,
      |KA s r - evalPoly (pA s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤ (errA s : ℝ) / (iScale : ℝ))
    (happroxB : ∀ s, ∀ r ∈ Finset.Ico a b,
      |KB s r - evalPoly (pB s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤ (errB s : ℝ) / (iScale : ℝ))
    {PsiVal : Fin 11 → Fin 11 → ℂ} {PsiBox : Fin 11 → Fin 11 → CBox}
    (hPsi : ∀ s₁ s₂, (PsiBox s₁ s₂).mem (PsiVal s₁ s₂))
    {EBox : List CBox}
    (hE : ∀ d < 2 * L, (EBox.getD d (CBox.ofIBox (IBox.ofInt 0))).mem
      (∑ r ∈ Finset.Ico a b, (((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) *
        (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ))))) :
    (evalHankelDiffBlockBox a b L maskBox pABox pBBox errA errB PsiBox EBox).mem
      (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (∑ r ∈ Finset.Ico a b,
          (((maskVal * (KA s₁ r * KA s₂ r - KB s₁ r * KB s₂ r) : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ))))) *
        PsiVal s₁ s₂) := by
  have hA := mem_evalHankelBlockBox hab hW hb hdist hmask hlenA hpA herrA_nn happroxA hPsi hE
  have hB := mem_evalHankelBlockBox hab hW hb hdist hmask hlenB hpB herrB_nn happroxB hPsi hE
  have hsub := CBox.mem_sub hA hB
  have heq : (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (∑ r ∈ Finset.Ico a b,
          (((maskVal * KA s₁ r * KA s₂ r : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ))))) *
        PsiVal s₁ s₂) -
      (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (∑ r ∈ Finset.Ico a b,
          (((maskVal * KB s₁ r * KB s₂ r : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ))))) *
        PsiVal s₁ s₂) =
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (∑ r ∈ Finset.Ico a b,
          (((maskVal * (KA s₁ r * KA s₂ r - KB s₁ r * KB s₂ r) : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ))))) *
        PsiVal s₁ s₂ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun s₁ _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun s₂ _ => ?_)
    rw [← sub_mul, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun r _ => ?_)
    push_cast; ring
  rw [heq] at hsub
  exact hsub

/-! ### Box Containment Checkers and Memoized `Psi` Matrix -/

def cboxSubset (a b : CBox) : Bool :=
  decide (b.re.lo ≤ a.re.lo ∧ a.re.hi ≤ b.re.hi ∧ b.im.lo ≤ a.im.lo ∧ a.im.hi ≤ b.im.hi)

lemma mem_of_cboxSubset {a b : CBox} {w : ℂ} (hsub : cboxSubset a b = true) (ha : a.mem w) :
    b.mem w := by
  have h := of_decide_eq_true hsub
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr h.1) iScale_pos.le) ha.1.1
  · exact le_trans ha.1.2 (div_le_div_of_nonneg_right (Int.cast_le.mpr h.2.1) iScale_pos.le)
  · exact le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr h.2.2.1) iScale_pos.le) ha.2.1
  · exact le_trans ha.2.2 (div_le_div_of_nonneg_right (Int.cast_le.mpr h.2.2.2) iScale_pos.le)

def cboxListSubset (n : ℕ) (xs ys : List CBox) : Bool :=
  (List.range n).all (fun e =>
    cboxSubset (xs.getD e (CBox.ofIBox (IBox.ofInt 0))) (ys.getD e (CBox.ofIBox (IBox.ofInt 0))))

lemma mem_of_cboxListSubset {n : ℕ} {xs ys : List CBox} {g : ℕ → ℂ}
    (hsub : cboxListSubset n xs ys = true)
    (hxs : ∀ e < n, (xs.getD e (CBox.ofIBox (IBox.ofInt 0))).mem (g e)) :
    ∀ e < n, (ys.getD e (CBox.ofIBox (IBox.ofInt 0))).mem (g e) := by
  intro e he
  have h1 := List.all_eq_true.mp hsub e (List.mem_range.mpr he)
  exact mem_of_cboxSubset h1 (hxs e he)

/-- Precompute the `11 × 11` angular matrix `Psi(s₁, s₂)` once per frequency `m`. -/
def evalPsiMat (pe8 : List CBox) : List (List CBox) :=
  let p0_33 := (pe8.getD 0 (CBox.ofIBox (IBox.ofInt 0))).pow 33
  (List.finRange 11).map (fun s₁ =>
    (List.finRange 11).map (fun s₂ => evalPairAngularBox pe8 p0_33 s₁ s₂))

def psiMatLookup (mat : List (List CBox)) (s₁ s₂ : Fin 11) : CBox :=
  (mat.getD s₁.1 []).getD s₂.1 (CBox.ofIBox (IBox.ofInt 0))

lemma psiMatLookup_evalPsiMat (pe8 : List CBox) (s₁ s₂ : Fin 11) :
    psiMatLookup (evalPsiMat pe8) s₁ s₂ =
      evalPairAngularBox pe8 ((pe8.getD 0 (CBox.ofIBox (IBox.ofInt 0))).pow 33) s₁ s₂ := by
  unfold psiMatLookup evalPsiMat
  dsimp only
  have houter : ((List.finRange 11).map (fun s₁ =>
      (List.finRange 11).map (fun s₂ =>
        evalPairAngularBox pe8 ((pe8.getD 0 (CBox.ofIBox (IBox.ofInt 0))).pow 33) s₁ s₂))).getD s₁.1 [] =
      (List.finRange 11).map (fun s₂ =>
        evalPairAngularBox pe8 ((pe8.getD 0 (CBox.ofIBox (IBox.ofInt 0))).pow 33) s₁ s₂) := by
    rw [List.getD_eq_getElem _ _ (by simp [s₁.2]), List.getElem_map, List.getElem_finRange]
    simp
  rw [houter, List.getD_eq_getElem _ _ (by simp [s₂.2]), List.getElem_map, List.getElem_finRange]
  simp

/-! ### Frequency-Chunked Block Evaluators (Sharing `sps` and Memoized `Psi`) -/

/-- Evaluate `∑_{(m, pe8)} c_m * Re(evalHankelBlockBox ...)` over a list of `(m, pe8_m)` pairs,
sharing `sps` across all frequencies in the chunk and memoizing `Psi` per `m`. -/
def evalBlockMChunk (a b rc W L Nt P : ℕ) (maskBox : IBox)
    (pBox : Fin 11 → List IBox) (err : Fin 11 → ℤ)
    (ms : List (ℕ × List CBox)) : IBox :=
  let sps := shiftedPowSums a b rc P
  ms.foldl (fun acc pair =>
    let m := pair.1
    let pe8 := pair.2
    let psiMat := evalPsiMat pe8
    let EBox := evalRBlockPowListBox a b rc W L Nt m sps
    let term := evalHankelBlockBox a b L maskBox pBox err (psiMatLookup psiMat) EBox
    let coeff := if m == 0 then IBox.ofInt 1 else IBox.ofInt 2
    acc.add (coeff.mulFast term.re)) (IBox.ofInt 0)

/-- Evaluate `∑_{(m, pe8)} c_m * Re(evalHankelDiffBlockBox ...)` over a list of `(m, pe8_m)` pairs,
sharing `sps` across all frequencies in the chunk and memoizing `Psi` per `m`. -/
def evalDiffBlockMChunk (a b rc W L Nt P : ℕ) (maskBox : IBox)
    (pABox pBBox : Fin 11 → List IBox) (errA errB : Fin 11 → ℤ)
    (ms : List (ℕ × List CBox)) : IBox :=
  let sps := shiftedPowSums a b rc P
  ms.foldl (fun acc pair =>
    let m := pair.1
    let pe8 := pair.2
    let psiMat := evalPsiMat pe8
    let EBox := evalRBlockPowListBox a b rc W L Nt m sps
    let term := evalHankelDiffBlockBox a b L maskBox pABox pBBox errA errB (psiMatLookup psiMat) EBox
    let coeff := if m == 0 then IBox.ofInt 1 else IBox.ofInt 2
    acc.add (coeff.mulFast term.re)) (IBox.ofInt 0)

/-! ### Soundness of Frequency-Chunked Block Evaluators -/

private lemma foldl_blockMChunk_mem {a b rc W L Nt P N_tr : ℕ}
    (hab : a ≤ b) (hW : 0 < W) (hb : b ≤ 98264) (hrc : rc ≤ 98264) (hW_le : W ≤ 1400)
    (hP : 2 * L + Nt ≤ P + 1)
    (hdist : ∀ r ∈ Finset.Ico a b, |(r : ℝ) - (rc : ℝ)| ≤ (W : ℝ))
    {f : ℕ → ℝ} {maskVal : ℝ} {maskBox : IBox} (hmask : maskBox.mem maskVal)
    {K : Fin 11 → ℕ → ℝ} {pBox : Fin 11 → List IBox} {p : Fin 11 → List ℝ}
    {err : Fin 11 → ℤ}
    (hlen : ∀ s, (pBox s).length = L) (hp : ∀ s, PolyMem (pBox s) (p s))
    (herr_nn : ∀ s, 0 ≤ err s)
    (happrox : ∀ s, ∀ r ∈ Finset.Ico a b,
      |K s r - evalPoly (p s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤ (err s : ℝ) / (iScale : ℝ))
    (ms : List (ℕ × List CBox))
    (hms : ∀ pair ∈ ms, pair.1 < 112 ∧ ∀ e < 13,
      (pair.2.getD e (CBox.ofIBox (IBox.ofInt 0))).mem
        (shellGenPolyN N_tr (fun j => 8 * f j) e
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1)))
    (init : IBox) (x0 : ℝ) (hinit : init.mem x0) :
    (ms.foldl (fun acc pair =>
      let m := pair.1
      let pe8 := pair.2
      let psiMat := evalPsiMat pe8
      let EBox := evalRBlockPowListBox a b rc W L Nt m (shiftedPowSums a b rc P)
      let term := evalHankelBlockBox a b L maskBox pBox err (psiMatLookup psiMat) EBox
      let coeff := if m == 0 then IBox.ofInt 1 else IBox.ofInt 2
      acc.add (coeff.mulFast term.re)) init).mem
      (x0 + (ms.map (fun pair =>
        (if pair.1 = 0 then (1 : ℝ) else 2) *
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Ico a b, (((maskVal * K s₁ r * K s₂ r : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) *
          (((pairTuples39 s₁ s₂).map (fun q =>
            (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
              (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum)).re)).sum) := by
  induction ms generalizing init x0 with
  | nil => simpa using hinit
  | cons pair tl ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hp_mem := hms pair (List.mem_cons_self ..)
      have hE := mem_evalRBlockPowListBox hab hW hrc hW_le hp_mem.1 hdist hP
      set z_m : ℂ := Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1
      have hp0_33 : ((pair.2.getD 0 (CBox.ofIBox (IBox.ofInt 0))).pow 33).mem
          (shellGenPolyN N_tr (fun j => 8 * f j) 0 z_m ^ 33) :=
        CBox.mem_pow (hp_mem.2 0 (by decide)) 33
      have hPsi : ∀ s₁ s₂ : Fin 11,
          (psiMatLookup (evalPsiMat pair.2) s₁ s₂).mem
            (((pairTuples39 s₁ s₂).map (fun q =>
              (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2 z_m)).sum) := by
        intro s₁ s₂
        rw [psiMatLookup_evalPsiMat]
        exact mem_evalPairAngularBox (hp_mem.2) hp0_33 s₁ s₂
      have hterm := mem_evalHankelBlockBox hab hW hb hdist hmask hlen hp herr_nn happrox hPsi hE
      have hcoeff : (if pair.1 == 0 then IBox.ofInt 1 else IBox.ofInt 2).mem
          (if pair.1 = 0 then (1 : ℝ) else 2) := by
        by_cases h0 : pair.1 = 0
        · simp [h0]; exact IBox.mem_ofInt 1
        · have hb0 : (pair.1 == 0) = false := beq_false_of_ne h0
          simpa [h0, hb0] using IBox.mem_ofInt 2
      have hadd := IBox.mem_add hinit (IBox.mem_mulFast hcoeff hterm.1)
      have hrec := ih (fun q hq => hms q (List.mem_cons_of_mem _ hq)) _ _ hadd
      rwa [add_assoc] at hrec

theorem mem_evalBlockMChunk {a b rc W L Nt P N_tr : ℕ}
    (hab : a ≤ b) (hW : 0 < W) (hb : b ≤ 98264) (hrc : rc ≤ 98264) (hW_le : W ≤ 1400)
    (hP : 2 * L + Nt ≤ P + 1)
    (hdist : ∀ r ∈ Finset.Ico a b, |(r : ℝ) - (rc : ℝ)| ≤ (W : ℝ))
    {f : ℕ → ℝ} {maskVal : ℝ} {maskBox : IBox} (hmask : maskBox.mem maskVal)
    {K : Fin 11 → ℕ → ℝ} {pBox : Fin 11 → List IBox} {p : Fin 11 → List ℝ}
    {err : Fin 11 → ℤ}
    (hlen : ∀ s, (pBox s).length = L) (hp : ∀ s, PolyMem (pBox s) (p s))
    (herr_nn : ∀ s, 0 ≤ err s)
    (happrox : ∀ s, ∀ r ∈ Finset.Ico a b,
      |K s r - evalPoly (p s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤ (err s : ℝ) / (iScale : ℝ))
    (ms : List (ℕ × List CBox))
    (hms : ∀ pair ∈ ms, pair.1 < 112 ∧ ∀ e < 13,
      (pair.2.getD e (CBox.ofIBox (IBox.ofInt 0))).mem
        (shellGenPolyN N_tr (fun j => 8 * f j) e
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))) :
    (evalBlockMChunk a b rc W L Nt P maskBox pBox err ms).mem
      ((ms.map (fun pair =>
        (if pair.1 = 0 then (1 : ℝ) else 2) *
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Ico a b, (((maskVal * K s₁ r * K s₂ r : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) *
          (((pairTuples39 s₁ s₂).map (fun q =>
            (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
              (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum)).re)).sum) := by
  unfold evalBlockMChunk; dsimp only
  have h1 := foldl_blockMChunk_mem hab hW hb hrc hW_le hP hdist hmask hlen hp herr_nn happrox
    ms hms (IBox.ofInt 0) 0 (by simpa using IBox.mem_ofInt 0)
  simpa only [zero_add] using h1

private lemma foldl_diffBlockMChunk_mem {a b rc W L Nt P N_tr : ℕ}
    (hab : a ≤ b) (hW : 0 < W) (hb : b ≤ 98264) (hrc : rc ≤ 98264) (hW_le : W ≤ 1400)
    (hP : 2 * L + Nt ≤ P + 1)
    (hdist : ∀ r ∈ Finset.Ico a b, |(r : ℝ) - (rc : ℝ)| ≤ (W : ℝ))
    {f : ℕ → ℝ} {maskVal : ℝ} {maskBox : IBox} (hmask : maskBox.mem maskVal)
    {KA KB : Fin 11 → ℕ → ℝ}
    {pABox pBBox : Fin 11 → List IBox} {pA pB : Fin 11 → List ℝ}
    {errA errB : Fin 11 → ℤ}
    (hlenA : ∀ s, (pABox s).length = L) (hlenB : ∀ s, (pBBox s).length = L)
    (hpA : ∀ s, PolyMem (pABox s) (pA s)) (hpB : ∀ s, PolyMem (pBBox s) (pB s))
    (herrA_nn : ∀ s, 0 ≤ errA s) (herrB_nn : ∀ s, 0 ≤ errB s)
    (happroxA : ∀ s, ∀ r ∈ Finset.Ico a b,
      |KA s r - evalPoly (pA s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤ (errA s : ℝ) / (iScale : ℝ))
    (happroxB : ∀ s, ∀ r ∈ Finset.Ico a b,
      |KB s r - evalPoly (pB s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤ (errB s : ℝ) / (iScale : ℝ))
    (ms : List (ℕ × List CBox))
    (hms : ∀ pair ∈ ms, pair.1 < 112 ∧ ∀ e < 13,
      (pair.2.getD e (CBox.ofIBox (IBox.ofInt 0))).mem
        (shellGenPolyN N_tr (fun j => 8 * f j) e
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1)))
    (init : IBox) (x0 : ℝ) (hinit : init.mem x0) :
    (ms.foldl (fun acc pair =>
      let m := pair.1
      let pe8 := pair.2
      let psiMat := evalPsiMat pe8
      let EBox := evalRBlockPowListBox a b rc W L Nt m (shiftedPowSums a b rc P)
      let term := evalHankelDiffBlockBox a b L maskBox pABox pBBox errA errB (psiMatLookup psiMat) EBox
      let coeff := if m == 0 then IBox.ofInt 1 else IBox.ofInt 2
      acc.add (coeff.mulFast term.re)) init).mem
      (x0 + (ms.map (fun pair =>
        (if pair.1 = 0 then (1 : ℝ) else 2) *
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Ico a b, (((maskVal * (KA s₁ r * KA s₂ r - KB s₁ r * KB s₂ r) : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) *
          (((pairTuples39 s₁ s₂).map (fun q =>
            (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
              (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum)).re)).sum) := by
  induction ms generalizing init x0 with
  | nil => simpa using hinit
  | cons pair tl ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hp_mem := hms pair (List.mem_cons_self ..)
      have hE := mem_evalRBlockPowListBox hab hW hrc hW_le hp_mem.1 hdist hP
      set z_m : ℂ := Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1
      have hp0_33 : ((pair.2.getD 0 (CBox.ofIBox (IBox.ofInt 0))).pow 33).mem
          (shellGenPolyN N_tr (fun j => 8 * f j) 0 z_m ^ 33) :=
        CBox.mem_pow (hp_mem.2 0 (by decide)) 33
      have hPsi : ∀ s₁ s₂ : Fin 11,
          (psiMatLookup (evalPsiMat pair.2) s₁ s₂).mem
            (((pairTuples39 s₁ s₂).map (fun q =>
              (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2 z_m)).sum) := by
        intro s₁ s₂
        rw [psiMatLookup_evalPsiMat]
        exact mem_evalPairAngularBox (hp_mem.2) hp0_33 s₁ s₂
      have hterm := mem_evalHankelDiffBlockBox hab hW hb hdist hmask hlenA hlenB hpA hpB
        herrA_nn herrB_nn happroxA happroxB hPsi hE
      have hcoeff : (if pair.1 == 0 then IBox.ofInt 1 else IBox.ofInt 2).mem
          (if pair.1 = 0 then (1 : ℝ) else 2) := by
        by_cases h0 : pair.1 = 0
        · simp [h0]; exact IBox.mem_ofInt 1
        · have hb0 : (pair.1 == 0) = false := beq_false_of_ne h0
          simpa [h0, hb0] using IBox.mem_ofInt 2
      have hadd := IBox.mem_add hinit (IBox.mem_mulFast hcoeff hterm.1)
      have hrec := ih (fun q hq => hms q (List.mem_cons_of_mem _ hq)) _ _ hadd
      rwa [add_assoc] at hrec

theorem mem_evalDiffBlockMChunk {a b rc W L Nt P N_tr : ℕ}
    (hab : a ≤ b) (hW : 0 < W) (hb : b ≤ 98264) (hrc : rc ≤ 98264) (hW_le : W ≤ 1400)
    (hP : 2 * L + Nt ≤ P + 1)
    (hdist : ∀ r ∈ Finset.Ico a b, |(r : ℝ) - (rc : ℝ)| ≤ (W : ℝ))
    {f : ℕ → ℝ} {maskVal : ℝ} {maskBox : IBox} (hmask : maskBox.mem maskVal)
    {KA KB : Fin 11 → ℕ → ℝ}
    {pABox pBBox : Fin 11 → List IBox} {pA pB : Fin 11 → List ℝ}
    {errA errB : Fin 11 → ℤ}
    (hlenA : ∀ s, (pABox s).length = L) (hlenB : ∀ s, (pBBox s).length = L)
    (hpA : ∀ s, PolyMem (pABox s) (pA s)) (hpB : ∀ s, PolyMem (pBBox s) (pB s))
    (herrA_nn : ∀ s, 0 ≤ errA s) (herrB_nn : ∀ s, 0 ≤ errB s)
    (happroxA : ∀ s, ∀ r ∈ Finset.Ico a b,
      |KA s r - evalPoly (pA s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤ (errA s : ℝ) / (iScale : ℝ))
    (happroxB : ∀ s, ∀ r ∈ Finset.Ico a b,
      |KB s r - evalPoly (pB s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤ (errB s : ℝ) / (iScale : ℝ))
    (ms : List (ℕ × List CBox))
    (hms : ∀ pair ∈ ms, pair.1 < 112 ∧ ∀ e < 13,
      (pair.2.getD e (CBox.ofIBox (IBox.ofInt 0))).mem
        (shellGenPolyN N_tr (fun j => 8 * f j) e
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))) :
    (evalDiffBlockMChunk a b rc W L Nt P maskBox pABox pBBox errA errB ms).mem
      ((ms.map (fun pair =>
        (if pair.1 = 0 then (1 : ℝ) else 2) *
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Ico a b, (((maskVal * (KA s₁ r * KA s₂ r - KB s₁ r * KB s₂ r) : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) *
          (((pairTuples39 s₁ s₂).map (fun q =>
            (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
              (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum)).re)).sum) := by
  unfold evalDiffBlockMChunk; dsimp only
  have h1 := foldl_diffBlockMChunk_mem hab hW hb hrc hW_le hP hdist hmask hlenA hlenB hpA hpB
    herrA_nn herrB_nn happroxA happroxB ms hms (IBox.ofInt 0) 0 (by simpa using IBox.mem_ofInt 0)
  simpa only [zero_add] using h1

/-! ### Four-Region Master Cap Lower Bound Wrapper -/

/-- Master cap-lower-bound theorem assembling `jCapSum_lower_of_four_region_cert` from
certified `main_lo`, `mid1_hi`, `rBd32`, and the `IBox` bounds `evalMid2BoundBox`,
`evalHiBoundBox`, `evalAliasBoundBox`. -/
theorem certifyCapLower_of_four {C N_tr K : ℕ}
    (hC : 35265 ≤ C) (hK1 : 1 ≤ K) (hK112 : K ≤ 112)
    (hN1 : 20444 ≤ N_tr) (hN2 : N_tr ≤ 98264)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j) (hf_anti : ∀ j₁ j₂, j₁ ≤ j₂ → f j₂ ≤ f j₁)
    (hw0 : f 0 ≤ (jW0Hi : ℝ)) (hf_le : ∀ j, f j ≤ normWeight C j)
    (hf_lt : ∀ j < 35265, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)
    (W : Fin 11 → Fin 11 → ℕ → ℝ)
    (rBd32 : Fin 11 → Fin 11 → ℤ) (hr_nn : ∀ s₁ s₂, 0 ≤ rBd32 s₁ s₂)
    (hR : ∀ s₁ s₂, ∑ r ∈ Finset.range N_tr, |W s₁ s₂ r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤
      ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) * (10 : ℝ) ^ 32)
    {main_lo mid1_hi target_lo : ℝ}
    (hmain : main_lo ≤ (1 / ((2 * jH : ℕ) : ℝ)) *
      ((jFreqTerm (2 * jH) (7 / 20000) N_tr f W 0).re +
        2 * ∑ m ∈ Finset.Ico 1 K, (jFreqTerm (2 * jH) (7 / 20000) N_tr f W m).re))
    (hmid1 : (1 / ((2 * jH : ℕ) : ℝ)) *
      (2 * ∑ m ∈ Finset.Ico K 112, ‖jFreqTerm (2 * jH) (7 / 20000) N_tr f W m‖) ≤ mid1_hi)
    (hcheck : target_lo ≤ main_lo - mid1_hi -
      ((evalMid2BoundBox rBd32).hi : ℝ) / (iScale : ℝ) -
      ((evalHiBoundBox rBd32).hi : ℝ) / (iScale : ℝ) -
      ((evalAliasBoundBox rBd32).hi : ℝ) / (iScale : ℝ)) :
    target_lo ≤ jCapSum N_tr f W := by
  have h4 := jCapSum_lower_of_four_region_cert hC hK1 hK112 hN1 hN2
    hf_nn hf_anti hw0 hf_le hf_lt W hR hmain hmid1
    (mem_evalMid2BoundBox hr_nn) (mem_evalHiBoundBox hr_nn) (mem_evalAliasBoundBox hr_nn)
  linarith only [h4, hcheck]


/-! ### Scaling Bridge from Scaled Block `Re` Sums to `jFreqTerm` Main Sum -/

/-- Convert a lower bound on the `8^39 / 10^32`-scaled frequency sum
`∑ m ∈ Finset.range K, c_m * (jFreqTerm jM σ N_tr (8 * f) (W / 10^32) m).re`
into the unscaled `hmain` hypothesis of `certifyCapLower_of_four`. -/
theorem main_lo_of_scaled_sum {N_tr K : ℕ} (hK1 : 1 ≤ K)
    {f : ℕ → ℝ} (W : Fin 11 → Fin 11 → ℕ → ℝ)
    {scaledLo : ℤ} {main_lo : ℝ}
    (hsum : (scaledLo : ℝ) / (iScale : ℝ) ≤
      ∑ m ∈ Finset.range K, (if m = 0 then (1 : ℝ) else 2) *
        (jFreqTerm (2 * jH) (7 / 20000) N_tr (fun j => 8 * f j)
          (fun s₁ s₂ r => W s₁ s₂ r / (10 : ℝ) ^ 32) m).re)
    (hchk : main_lo ≤ (1 / ((2 * jH : ℕ) : ℝ)) * (((10 : ℝ) ^ 32 / (8 : ℝ) ^ 39) *
      ((scaledLo : ℝ) / (iScale : ℝ)))) :
    main_lo ≤ (1 / ((2 * jH : ℕ) : ℝ)) *
      ((jFreqTerm (2 * jH) (7 / 20000) N_tr f W 0).re +
        2 * ∑ m ∈ Finset.Ico 1 K, (jFreqTerm (2 * jH) (7 / 20000) N_tr f W m).re) := by
  have hscale : ∀ m : ℕ,
      (jFreqTerm (2 * jH) (7 / 20000) N_tr (fun j => 8 * f j)
        (fun s₁ s₂ r => W s₁ s₂ r / (10 : ℝ) ^ 32) m).re =
      ((8 : ℝ) ^ 39 / (10 : ℝ) ^ 32) * (jFreqTerm (2 * jH) (7 / 20000) N_tr f W m).re := by
    intro m
    have hs := jFreqTerm_scale (2 * jH) (7 / 20000) N_tr f W (S := (8 : ℝ)) (T := (10 : ℝ) ^ 32)
      (by norm_num) (by positivity) m
    have hsc : jFreqTerm (2 * jH) (7 / 20000) N_tr (fun j => 8 * f j)
        (fun s₁ s₂ r => W s₁ s₂ r / (10 : ℝ) ^ 32) m =
        (((8 : ℝ) ^ 39 / (10 : ℝ) ^ 32 : ℝ) : ℂ) * jFreqTerm (2 * jH) (7 / 20000) N_tr f W m := by
      rw [hs, ← mul_assoc, ← Complex.ofReal_mul]
      have h1 : ((8 : ℝ) ^ 39 / (10 : ℝ) ^ 32) * ((10 : ℝ) ^ 32 / (8 : ℝ) ^ 39) = 1 := by
        field_simp
      rw [h1, Complex.ofReal_one, one_mul]
    rw [hsc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hsplit : ∑ m ∈ Finset.range K, (if m = 0 then (1 : ℝ) else 2) *
        (jFreqTerm (2 * jH) (7 / 20000) N_tr (fun j => 8 * f j)
          (fun s₁ s₂ r => W s₁ s₂ r / (10 : ℝ) ^ 32) m).re =
      ((8 : ℝ) ^ 39 / (10 : ℝ) ^ 32) *
        ((jFreqTerm (2 * jH) (7 / 20000) N_tr f W 0).re +
          2 * ∑ m ∈ Finset.Ico 1 K, (jFreqTerm (2 * jH) (7 / 20000) N_tr f W m).re) := by
    have hr0 : Finset.range K = insert 0 (Finset.Ico 1 K) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hr0, Finset.sum_insert (by simp)]
    simp only [↓reduceIte, one_mul, hscale 0]
    have hico : ∑ m ∈ Finset.Ico 1 K, (if m = 0 then (1 : ℝ) else 2) *
        (jFreqTerm (2 * jH) (7 / 20000) N_tr (fun j => 8 * f j)
          (fun s₁ s₂ r => W s₁ s₂ r / (10 : ℝ) ^ 32) m).re =
        ((8 : ℝ) ^ 39 / (10 : ℝ) ^ 32) * (2 * ∑ m ∈ Finset.Ico 1 K,
          (jFreqTerm (2 * jH) (7 / 20000) N_tr f W m).re) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      have hm0 : m ≠ 0 := by have := (Finset.mem_Ico.mp hm).1; omega
      simp only [hm0, ↓reduceIte, hscale m]; ring
    rw [hico]; ring
  rw [hsplit] at hsum
  have hpos : (0 : ℝ) < (10 : ℝ) ^ 32 / (8 : ℝ) ^ 39 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsum hpos.le
  have hcancel : ((10 : ℝ) ^ 32 / (8 : ℝ) ^ 39) *
      (((8 : ℝ) ^ 39 / (10 : ℝ) ^ 32) *
        ((jFreqTerm (2 * jH) (7 / 20000) N_tr f W 0).re +
          2 * ∑ m ∈ Finset.Ico 1 K, (jFreqTerm (2 * jH) (7 / 20000) N_tr f W m).re)) =
      (jFreqTerm (2 * jH) (7 / 20000) N_tr f W 0).re +
        2 * ∑ m ∈ Finset.Ico 1 K, (jFreqTerm (2 * jH) (7 / 20000) N_tr f W m).re := by ring
  rw [hcancel] at hmul
  have hMpos : (0 : ℝ) ≤ 1 / ((2 * jH : ℕ) : ℝ) := by positivity
  exact hchk.trans (mul_le_mul_of_nonneg_left hmul hMpos)

/-- Convert per-`m` upper bounds `‖jFreqTerm ... m‖ ≤ b_m / iScale` on `m ∈ [K, 112)` into
the `hmid1` hypothesis of `certifyCapLower_of_four`. -/
theorem mid1_hi_of_term_bounds {N_tr K : ℕ} {f : ℕ → ℝ} (W : Fin 11 → Fin 11 → ℕ → ℝ)
    {b : ℕ → ℤ} {mid1_hi : ℝ}
    (hb : ∀ m ∈ Finset.Ico K 112,
      ‖jFreqTerm (2 * jH) (7 / 20000) N_tr f W m‖ ≤ (b m : ℝ) / (iScale : ℝ))
    (hchk : (1 / ((2 * jH : ℕ) : ℝ)) * (2 * ((∑ m ∈ Finset.Ico K 112, b m : ℤ) : ℝ) / (iScale : ℝ)) ≤ mid1_hi) :
    (1 / ((2 * jH : ℕ) : ℝ)) *
      (2 * ∑ m ∈ Finset.Ico K 112, ‖jFreqTerm (2 * jH) (7 / 20000) N_tr f W m‖) ≤ mid1_hi := by
  have hsum : ∑ m ∈ Finset.Ico K 112, ‖jFreqTerm (2 * jH) (7 / 20000) N_tr f W m‖ ≤
      ((∑ m ∈ Finset.Ico K 112, b m : ℤ) : ℝ) / (iScale : ℝ) := by
    calc ∑ m ∈ Finset.Ico K 112, ‖jFreqTerm (2 * jH) (7 / 20000) N_tr f W m‖
        ≤ ∑ m ∈ Finset.Ico K 112, (b m : ℝ) / (iScale : ℝ) := Finset.sum_le_sum hb
      _ = ((∑ m ∈ Finset.Ico K 112, b m : ℤ) : ℝ) / (iScale : ℝ) := by
          rw [← Finset.sum_div]; push_cast; rfl
  have hMpos : (0 : ℝ) ≤ 1 / ((2 * jH : ℕ) : ℝ) := by positivity
  calc (1 / ((2 * jH : ℕ) : ℝ)) * (2 * ∑ m ∈ Finset.Ico K 112, ‖jFreqTerm (2 * jH) (7 / 20000) N_tr f W m‖)
      ≤ (1 / ((2 * jH : ℕ) : ℝ)) * (2 * (((∑ m ∈ Finset.Ico K 112, b m : ℤ) : ℝ) / (iScale : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by norm_num)) hMpos
    _ = (1 / ((2 * jH : ℕ) : ℝ)) * (2 * ((∑ m ∈ Finset.Ico K 112, b m : ℤ) : ℝ) / (iScale : ℝ)) := by ring
    _ ≤ mid1_hi := hchk


/-! ### Iterative factorial remainder and tight L2 `mid1` evaluation -/

/-- Remainder bound `u ^ Nt / Nt! * exp(u)` for a `W = 1400` block at frequency `m` using `powDivFactBox`. -/
def jRemBox1400Iter (m Nt : ℕ) : IBox :=
  let uRe := IBox.ofRat (7 * 1400) 20000
  let uIm := IBox.pi.mulFast (IBox.ofRat (2 * 1400 * (m : ℤ)) (jM : ℤ))
  let uHi := uRe.add uIm
  let expU := uHi.expHalve 13
  (powDivFactBox uHi Nt).mulFast expU

lemma mem_jRemBox1400Iter {m Nt : ℕ} (hm : m < 112) :
    let w : ℂ := (-((7 / 20000 : ℝ)) : ℝ) + ((2 * Real.pi * (m : ℝ) / (jM : ℝ)) : ℝ) * Complex.I
    ∃ B : ℝ, ((‖w‖ * (1400 : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (1400 : ℝ))) ≤ B ∧
      (jRemBox1400Iter m Nt).mem B := by
  set w : ℂ := (-((7 / 20000 : ℝ)) : ℝ) + ((2 * Real.pi * (m : ℝ) / (jM : ℝ)) : ℝ) * Complex.I
  set uRe : ℝ := (7 * 1400 : ℝ) / 20000
  set uIm : ℝ := Real.pi * ((2 * 1400 * (m : ℝ)) / (jM : ℝ))
  have hw_le : ‖w‖ * 1400 ≤ uRe + uIm := by
    have hnorm : ‖w‖ ≤ |w.re| + |w.im| := by
      have h1 := norm_add_le (w.re : ℂ) ((w.im : ℂ) * Complex.I)
      have h2 : (w.re : ℂ) + (w.im : ℂ) * Complex.I = w := Complex.re_add_im w
      rw [h2, Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs] at h1
      exact h1
    have hre : |w.re| = (7 / 20000 : ℝ) := by
      dsimp [w]; simp [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 20000)]
    have him : |w.im| = 2 * Real.pi * (m : ℝ) / (jM : ℝ) := by
      have hwim : w.im = 2 * Real.pi * (m : ℝ) / (jM : ℝ) := by
        dsimp [w]; simp
      rw [hwim]
      have hjMp : (0 : ℝ) < (jM : ℝ) := by unfold jM; norm_num
      exact abs_of_nonneg (by positivity)
    have hmul := mul_le_mul_of_nonneg_right (hnorm.trans_eq (by rw [hre, him])) (by norm_num : (0 : ℝ) ≤ 1400)
    convert hmul using 1; dsimp [uRe, uIm]; ring
  have huRe_m : (IBox.ofRat (7 * 1400) 20000).mem uRe := by
    convert IBox.mem_ofRat (7 * 1400) (by decide : (0 : ℤ) < 20000) using 1
    dsimp [uRe]; norm_num
  have huIm_m : (IBox.pi.mulFast (IBox.ofRat (2 * 1400 * (m : ℤ)) (jM : ℤ))).mem uIm := by
    have h1 := IBox.mem_ofRat (2 * 1400 * (m : ℤ)) (by decide : (0 : ℤ) < (jM : ℤ))
    have heq : ((2 * 1400 * (m : ℤ) : ℤ) : ℝ) / ((jM : ℤ) : ℝ) = (2 * 1400 * (m : ℝ)) / (jM : ℝ) := by
      push_cast; ring
    rw [heq] at h1
    exact IBox.mem_mulFast IBox.mem_pi h1
  have huHi_m := IBox.mem_add huRe_m huIm_m
  have huHi_small : |(uRe + uIm) / ((2 ^ 13 : ℕ) : ℝ)| ≤ 1 / 1000 := by
    rw [abs_of_nonneg (by dsimp [uRe, uIm]; positivity)]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hm_r : (m : ℝ) ≤ 112 := by exact_mod_cast (le_of_lt hm)
    dsimp [uRe, uIm, jM]; norm_num
    nlinarith only [hpi, hm_r]
  have hexp_m := IBox.mem_expHalve 13 huHi_m huHi_small
  have hpdf_m := mem_powDivFactBox huHi_m Nt
  have hrem_m := IBox.mem_mulFast hpdf_m hexp_m
  have hmono : (‖w‖ * 1400) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * 1400) ≤
      (uRe + uIm) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (uRe + uIm) :=
    mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw_le Nt) (by positivity))
      (Real.exp_le_exp.mpr hw_le) (Real.exp_nonneg _) (by positivity)
  exact ⟨(uRe + uIm) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (uRe + uIm), hmono, hrem_m⟩

lemma mem_evalPBlockDegsAuxIter {a b jc m Nt numDegs : ℕ} (hm : m < 112) (hjc : jc ≤ 98264)
    (hNt : 0 < Nt) (hNtDeg : Nt + numDegs ≤ 37)
    (hdist : ∀ j ∈ Finset.Ico a b, |(j : ℝ) - (jc : ℝ)| ≤ (1400 : ℝ))
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j)
    {moms : List IBox} (hmlen : moms.length = 36)
    (hmoms : ∀ r < 36, (moms.getD r (IBox.ofInt 0)).mem
      (∑ j ∈ Finset.Ico a b, (8 * f j) * (((j : ℝ) - (jc : ℝ)) / 1400) ^ r)) :
    let uBox := expArgNegBox jM m 1400 jSigmaNum jSigmaDen
    let basis := evalCBasis uBox Nt
    let z_jc := CBox.expNegRoot jM m jc 16 8 jSigmaNum jSigmaDen
    let expNeg := (IBox.ofRat (-7 * (jc : ℤ)) 20000).expHalve 16
    let cBox := IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)
    let dBox := IBox.ofRat (1400 * 2742997) 258046918656
    (evalPBlockDegsAux basis z_jc (jRemBox1400Iter m Nt) expNeg cBox dBox numDegs moms).length = numDegs ∧
    ∀ e < numDegs, ((evalPBlockDegsAux basis z_jc (jRemBox1400Iter m Nt) expNeg cBox dBox numDegs moms).getD e
      (CBox.ofIBox (IBox.ofInt 0))).mem
      (∑ j ∈ Finset.Ico a b, (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
        (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) := by
  set w : ℂ := (-((7 / 20000 : ℝ)) : ℝ) + ((2 * Real.pi * (m : ℝ) / (jM : ℝ)) : ℝ) * Complex.I
  set uBox := expArgNegBox jM m 1400 jSigmaNum jSigmaDen
  set basis := evalCBasis uBox Nt
  set z_jc := CBox.expNegRoot jM m jc 16 8 jSigmaNum jSigmaDen
  set expNeg := (IBox.ofRat (-7 * (jc : ℤ)) 20000).expHalve 16
  set cBox := IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)
  set dBox := IBox.ofRat (1400 * 2742997) 258046918656
  have hjc_sm : |(-((jSigmaNum : ℝ) / (jSigmaDen : ℝ)) * (jc : ℝ)) / ((2 ^ 16 : ℕ) : ℝ)| ≤ 1 / 1000 := by
    dsimp [jSigmaNum, jSigmaDen]; rw [neg_mul, neg_div, abs_neg, abs_of_nonneg (by positivity)]
    have hjcr : (jc : ℝ) ≤ 98264 := by exact_mod_cast hjc
    norm_num; linarith only [hjcr]
  have hz : z_jc.mem (Complex.exp (w * (jc : ℂ))) := by
    have h1 := CBox.mem_expNegRoot (M := jM) (m := m) (jc := jc) (k_exp := 16) (k_trig := 8) (by decide) (by decide) hjc_sm
    have heq : Complex.exp ((-((jSigmaNum : ℝ) / (jSigmaDen : ℝ)) : ℂ) * (jc : ℂ)) * (rootOfUnity jM ^ m) ^ jc =
        Complex.exp (w * (jc : ℂ)) := by
      have hs : (((jSigmaNum : ℝ) / (jSigmaDen : ℝ)) : ℂ) = ((7 / 20000 : ℝ) : ℂ) := by
        dsimp [jSigmaNum, jSigmaDen]; norm_num
      rw [hs, mul_comm _ (jc : ℂ), Complex.exp_nat_mul, ← mul_pow]
      simpa [w] using exp_neg_root_pow_eq jM m jc (7 / 20000 : ℝ)
    rwa [heq] at h1
  have hu : uBox.mem (w * (1400 : ℂ)) := by
    have h1 := mem_expArgNegBox (M := jM) (m := m) (W := 1400) (by decide) (sigmaNum := jSigmaNum) (sigmaDen := jSigmaDen) (by decide)
    convert h1 using 1; dsimp [w, jSigmaNum, jSigmaDen]; push_cast; rfl
  have hbas := mem_evalCBasis hu Nt
  have hexpNeg : expNeg.mem (Real.exp (w.re * (jc : ℝ))) := by
    have h1 : (IBox.ofRat (-7 * (jc : ℤ)) 20000).mem (w.re * (jc : ℝ)) := by
      have hr := IBox.mem_ofRat (-7 * (jc : ℤ)) (by decide : (0 : ℤ) < 20000)
      convert hr using 1; dsimp [w]; push_cast; simp; ring
    have hsm : |(w.re * (jc : ℝ)) / ((2 ^ 16 : ℕ) : ℝ)| ≤ 1 / 1000 := by
      have : w.re * (jc : ℝ) = -((jSigmaNum : ℝ) / (jSigmaDen : ℝ)) * (jc : ℝ) := by
        dsimp [w, jSigmaNum, jSigmaDen]; simp
      rw [this]; exact hjc_sm
    exact IBox.mem_expHalve 16 h1 hsm
  have hc_m : cBox.mem (trialCellMidpoint jc : ℝ) := by
    have h1 := IBox.mem_ofRat ((2 * (jc : ℤ) + 1) * 2742997) (by decide : (0 : ℤ) < 2 * 258046918656)
    have heq : (((2 * (jc : ℤ) + 1) * 2742997 : ℤ) : ℝ) / ((2 * 258046918656 : ℤ) : ℝ) = (trialCellMidpoint jc : ℝ) := by
      unfold trialCellMidpoint trialMesh; push_cast; ring
    rwa [heq] at h1
  have hd_m : dBox.mem ((1400 : ℝ) * (trialMesh : ℝ)) := by
    have h1 := IBox.mem_ofRat (1400 * 2742997) (by decide : (0 : ℤ) < 258046918656)
    have heq : ((1400 * 2742997 : ℤ) : ℝ) / ((258046918656 : ℤ) : ℝ) = (1400 : ℝ) * (trialMesh : ℝ) := by
      unfold trialMesh; push_cast; ring
    rwa [heq] at h1
  have hmid_eq : ∀ j : ℕ, (trialCellMidpoint jc : ℝ) + ((1400 : ℝ) * (trialMesh : ℝ)) * (((j : ℝ) - (jc : ℝ)) / 1400) =
      (trialCellMidpoint j : ℝ) := by
    intro j; unfold trialCellMidpoint trialMesh; push_cast; ring
  rcases mem_jRemBox1400Iter (m := m) (Nt := Nt) hm with ⟨B, hleB, hBm⟩
  have hstep : ∀ (rem e0 : ℕ) (ms : List IBox),
      Nt + rem ≤ ms.length + 1 →
      (∀ r < ms.length, (ms.getD r (IBox.ofInt 0)).mem
        (∑ j ∈ Finset.Ico a b, ((8 * f j) * (trialCellMidpoint j : ℝ) ^ e0) * (((j : ℝ) - (jc : ℝ)) / 1400) ^ r)) →
      (evalPBlockDegsAux basis z_jc (jRemBox1400Iter m Nt) expNeg cBox dBox rem ms).length = rem ∧
      ∀ k < rem, ((evalPBlockDegsAux basis z_jc (jRemBox1400Iter m Nt) expNeg cBox dBox rem ms).getD k
        (CBox.ofIBox (IBox.ofInt 0))).mem
        (∑ j ∈ Finset.Ico a b, (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ (e0 + k) : ℝ) : ℂ) *
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) := by
    intro rem
    induction rem with
    | zero => intro e0 ms _ _; exact ⟨rfl, fun k hk => by omega⟩
    | succ r ih =>
        intro e0 ms hlen hms
        have hms_pos : 0 < ms.length := by omega
        have hNt_le : Nt ≤ ms.length := by omega
        have hm0 := hms 0 hms_pos
        have hm0_abs : ∑ j ∈ Finset.Ico a b, |(8 * f j) * (trialCellMidpoint j : ℝ) ^ e0| ≤
            ((ms.getD 0 (IBox.ofInt 0)).absHi : ℝ) / (iScale : ℝ) := by
          have hnn : ∀ j ∈ Finset.Ico a b, 0 ≤ (8 * f j) * (trialCellMidpoint j : ℝ) ^ e0 := fun j _ =>
            mul_nonneg (mul_nonneg (by norm_num) (hf_nn j))
              (pow_nonneg (by unfold trialCellMidpoint trialMesh; positivity : (0 : ℝ) ≤ (trialCellMidpoint j : ℝ)) _)
          have hsum_eq : ∑ j ∈ Finset.Ico a b, |(8 * f j) * (trialCellMidpoint j : ℝ) ^ e0| =
              ∑ j ∈ Finset.Ico a b, ((8 * f j) * (trialCellMidpoint j : ℝ) ^ e0) * (((j : ℝ) - (jc : ℝ)) / 1400) ^ 0 := by
            refine Finset.sum_congr rfl (fun j hj => ?_)
            rw [abs_of_nonneg (hnn j hj), pow_zero, mul_one]
          rw [hsum_eq]
          exact (le_abs_self _).trans (IBox.abs_le_absHi hm0)
        have hm0_box : (IBox.mk 0 (ms.getD 0 (IBox.ofInt 0)).absHi).mem
            (∑ j ∈ Finset.Ico a b, |(8 * f j) * (trialCellMidpoint j : ℝ) ^ e0|) :=
          ⟨by simp only [Int.cast_zero, zero_div]; exact Finset.sum_nonneg (fun j _ => abs_nonneg _), hm0_abs⟩
        have herr_mem := IBox.mem_mulFast (IBox.mem_mulFast hBm hexpNeg) hm0_box
        have herr_le : Real.exp (w.re * (jc : ℝ)) * (∑ j ∈ Finset.Ico a b, |(8 * f j) * (trialCellMidpoint j : ℝ) ^ e0|) *
            ((‖w‖ * (1400 : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (1400 : ℝ))) ≤
            ((((jRemBox1400Iter m Nt).mulFast expNeg).mulFast (IBox.mk 0 (ms.getD 0 (IBox.ofInt 0)).absHi)).hi : ℝ) / (iScale : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hleB
            (mul_nonneg (Real.exp_nonneg (w.re * (jc : ℝ)))
              (Finset.sum_nonneg (s := Finset.Ico a b) (fun j _ =>
                abs_nonneg ((8 * f j) * (trialCellMidpoint j : ℝ) ^ e0))))
          exact (hmul.trans_eq (by ring)).trans herr_mem.2
        have hhead := mem_evalBlockFromBasis (a := a) (b := b) (jc := jc) (W := 1400) (Nt := Nt)
          (by decide) hdist (g := fun j => (8 * f j) * (trialCellMidpoint j : ℝ) ^ e0) (w := w) hz
          hbas.1 hbas.2 hNt_le (fun n hn => hms n (lt_of_lt_of_le hn hNt_le)) herr_le
        have hhead_eq : ∑ j ∈ Finset.Ico a b, ((((8 * f j) * (trialCellMidpoint j : ℝ) ^ e0 : ℝ) : ℂ) * Complex.exp (w * (j : ℂ))) =
            ∑ j ∈ Finset.Ico a b, (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ (e0 + 0) : ℝ) : ℂ) *
              (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j)) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [add_zero]
          congr 1
          have hpow : Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j) =
              (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m) ^ j := by
            rw [mul_pow, ← Complex.exp_nat_mul, ← pow_mul, mul_comm (j : ℂ)]
          rw [hpow]
          exact (exp_neg_root_pow_eq jM m j (7 / 20000 : ℝ)).symm
        rw [hhead_eq] at hhead
        have hstep_m := mem_stepLinearMoms hc_m hd_m (fun k hk => by
          rw [← List.getD_eq_getElem _ (IBox.ofInt 0) hk]; exact hms k hk)
        have hnext_len : (stepLinearMoms cBox dBox ms).length = ms.length - 1 :=
          length_stepLinearMoms cBox dBox ms
        have hnext_hms : ∀ k < (stepLinearMoms cBox dBox ms).length,
            ((stepLinearMoms cBox dBox ms).getD k (IBox.ofInt 0)).mem
              (∑ j ∈ Finset.Ico a b, ((8 * f j) * (trialCellMidpoint j : ℝ) ^ (e0 + 1)) * (((j : ℝ) - (jc : ℝ)) / 1400) ^ k) := by
          intro k hk
          rw [List.getD_eq_getElem _ _ hk]
          convert hstep_m k hk using 1
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [pow_succ, hmid_eq j]; ring
        have htail := ih (e0 + 1) (stepLinearMoms cBox dBox ms) (by omega) hnext_hms
        refine ⟨by simp [evalPBlockDegsAux, htail.1], fun k hk => ?_⟩
        cases k with
        | zero => simpa [evalPBlockDegsAux] using hhead
        | succ k' =>
            have hk'' : k' < r := by omega
            have ht := htail.2 k' hk''
            have heq : e0 + 1 + k' = e0 + (k' + 1) := by omega
            rw [heq] at ht
            simpa [evalPBlockDegsAux] using ht
  have hres := hstep numDegs 0 moms (by omega) (fun r hr => by simpa [pow_zero, mul_one] using hmoms r (by omega))
  exact ⟨hres.1, fun e he => by simpa [zero_add] using hres.2 e he⟩

/-- Accumulate `8 * P_e(z_m)` (`e < numDegs`) across `W = 1400` raw-moment blocks using `jRemBox1400Iter`. -/
def evalPBlocksFoldIter (m Nt numDegs : ℕ) (blocks : List (ℕ × ℕ × ℕ × List IBox)) (init : List CBox) : List CBox :=
  let uBox := expArgNegBox jM m 1400 jSigmaNum jSigmaDen
  let basis := evalCBasis uBox Nt
  let remBox := jRemBox1400Iter m Nt
  let dBox := IBox.ofRat (1400 * 2742997) 258046918656
  blocks.foldl (fun acc blk =>
    let jc := blk.2.2.1
    let moms := blk.2.2.2
    let z_jc := CBox.expNegRoot jM m jc 16 8 jSigmaNum jSigmaDen
    let expNeg := (IBox.ofRat (-7 * (jc : ℤ)) 20000).expHalve 16
    let cBox := IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)
    addCBoxLists acc (evalPBlockDegsAux basis z_jc remBox expNeg cBox dBox numDegs moms)) init

theorem mem_evalPBlocksFoldIter {m Nt numDegs A B : ℕ} (hm : m < 112) (hNt : 0 < Nt) (hNtDeg : Nt + numDegs ≤ 37)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j)
    {blocks : List (ℕ × ℕ × ℕ × List IBox)} (hne : 0 < blocks.length)
    (hstart : (blocks.getD 0 (0, 0, 0, [])).1 = A)
    (hend : (blocks.getD (blocks.length - 1) (0, 0, 0, [])).2.1 = B)
    (hlink : ∀ i, i + 1 < blocks.length →
      (blocks.getD i (0, 0, 0, [])).2.1 = (blocks.getD (i + 1) (0, 0, 0, [])).1)
    (hblks : ∀ blk ∈ blocks,
      blk.1 ≤ blk.2.1 ∧ blk.2.2.1 ≤ 98264 ∧ blk.2.2.1 ≤ blk.1 + 1400 ∧ blk.2.1 ≤ blk.2.2.1 + 1401 ∧
      blk.2.2.2.length = 36 ∧
      ∀ r < 36, (blk.2.2.2.getD r (IBox.ofInt 0)).mem
        (∑ j ∈ Finset.Ico blk.1 blk.2.1, (8 * f j) * (((j : ℝ) - (blk.2.2.1 : ℝ)) / 1400) ^ r))
    {init : List CBox} {g0 : ℕ → ℂ} (hilen : init.length = numDegs)
    (hinit : ∀ e < numDegs, (init.getD e (CBox.ofIBox (IBox.ofInt 0))).mem (g0 e)) :
    (evalPBlocksFoldIter m Nt numDegs blocks init).length = numDegs ∧
    ∀ e < numDegs, ((evalPBlocksFoldIter m Nt numDegs blocks init).getD e (CBox.ofIBox (IBox.ofInt 0))).mem
      (g0 e + ∑ j ∈ Finset.Ico A B, (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
        (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) := by
  unfold evalPBlocksFoldIter
  dsimp only
  induction blocks generalizing A init g0 with
  | nil => simp at hne
  | cons hd tl ih =>
      have hhd := hblks hd (List.mem_cons_self ..)
      have hhd_a : hd.1 = A := by simpa using hstart
      have hdist : ∀ j ∈ Finset.Ico hd.1 hd.2.1, |(j : ℝ) - (hd.2.2.1 : ℝ)| ≤ (1400 : ℝ) := by
        intro j hj
        have hj1 := (Finset.mem_Ico.mp hj).1
        have hj2 := (Finset.mem_Ico.mp hj).2
        rw [abs_le]
        constructor
        · have : (hd.2.2.1 : ℝ) ≤ (j : ℝ) + 1400 := by exact_mod_cast (by omega : hd.2.2.1 ≤ j + 1400)
          linarith
        · have : (j : ℝ) ≤ (hd.2.2.1 : ℝ) + 1400 := by exact_mod_cast (by omega : j ≤ hd.2.2.1 + 1400)
          linarith
      have hblk := mem_evalPBlockDegsAuxIter hm hhd.2.1 hNt hNtDeg hdist hf_nn hhd.2.2.2.2.1 hhd.2.2.2.2.2
      have hadd := mem_addCBoxLists hilen hblk.1 hinit hblk.2
      cases tl with
      | nil =>
          have hhd_b : hd.2.1 = B := by simpa using hend
          simpa [List.foldl_cons, List.foldl_nil, hhd_a, hhd_b] using hadd
      | cons hd2 tl2 =>
          have hlink0 : hd.2.1 = hd2.1 := by simpa using hlink 0 (by simp)
          have htl_ne : 0 < (hd2 :: tl2).length := by simp
          have htl_start : ((hd2 :: tl2).getD 0 (0, 0, 0, [])).1 = hd.2.1 := by simp [hlink0]
          have htl_end : ((hd2 :: tl2).getD ((hd2 :: tl2).length - 1) (0, 0, 0, [])).2.1 = B := by
            simpa using hend
          have htl_link : ∀ i, i + 1 < (hd2 :: tl2).length →
              ((hd2 :: tl2).getD i (0, 0, 0, [])).2.1 = ((hd2 :: tl2).getD (i + 1) (0, 0, 0, [])).1 := by
            intro i hi; simpa using hlink (i + 1) (by simpa using hi)
          have htl_blks : ∀ blk ∈ hd2 :: tl2, _ := fun blk hb => hblks blk (List.mem_cons_of_mem _ hb)
          have hrec := ih htl_ne htl_start htl_end htl_link htl_blks hadd.1 hadd.2
          have hA_le_mid : A ≤ hd.2.1 := by omega
          have hmid_le_B : hd.2.1 ≤ B := by
            have hchain : ∀ (L : List (ℕ × ℕ × ℕ × List IBox)), 0 < L.length →
                (∀ i, i + 1 < L.length → (L.getD i (0, 0, 0, [])).2.1 = (L.getD (i + 1) (0, 0, 0, [])).1) →
                (∀ x ∈ L, x.1 ≤ x.2.1) →
                (L.getD 0 (0, 0, 0, [])).1 ≤ (L.getD (L.length - 1) (0, 0, 0, [])).2.1 := by
              intro L; induction L with
              | nil => intro h; simp at h
              | cons x xs ihL =>
                  intro _ hlk hle
                  cases xs with
                  | nil => simpa using hle x (List.mem_cons_self ..)
                  | cons y ys =>
                      have h1 := hle x (List.mem_cons_self ..)
                      have h2 : x.2.1 = y.1 := by simpa using hlk 0 (by simp)
                      have h3 := ihL (by simp) (fun i hi => by simpa using hlk (i + 1) (by simpa using hi))
                        (fun z hz => hle z (List.mem_cons_of_mem _ hz))
                      simpa [h2] using h1.trans (h2.le.trans h3)
            have := hchain (hd2 :: tl2) htl_ne htl_link (fun x hx => (htl_blks x hx).1)
            rw [htl_start, htl_end] at this; exact this
          refine ⟨by simpa [List.foldl_cons] using hrec.1, fun e he => ?_⟩
          have hr := hrec.2 e he
          have hsum : (g0 e + ∑ j ∈ Finset.Ico hd.1 hd.2.1,
                (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
                  (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) +
              ∑ j ∈ Finset.Ico hd.2.1 B,
                (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
                  (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j)) =
              g0 e + ∑ j ∈ Finset.Ico A B,
                (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
                  (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j)) := by
            rw [add_assoc, hhd_a, Finset.sum_Ico_consecutive _ hA_le_mid hmid_le_B]
          rw [List.foldl_cons]; rwa [hsum] at hr

private lemma pCommonBlocks15_chain_runner :
    0 < pCommonBlocks15.length ∧
    (pCommonBlocks15.getD 0 (0, 0, 0, [])).1 = 0 ∧
    (pCommonBlocks15.getD (pCommonBlocks15.length - 1) (0, 0, 0, [])).2.1 = 35265 ∧
    (List.range (pCommonBlocks15.length - 1)).all (fun i =>
      (pCommonBlocks15.getD i (0, 0, 0, [])).2.1 == (pCommonBlocks15.getD (i + 1) (0, 0, 0, [])).1) = true ∧
    pCommonBlocks15.all (fun blk => decide (blk.2.2.1 ≤ 98264)) = true := by
  decide +kernel

/-- Tight `evalCapPeMain` (`Nt = 24`, `numDegs = 13`) using `jRemBox1400Iter` (no `24!` underflow). -/
def evalCapPeMain (m : ℕ) (tailBlocks : List (ℕ × ℕ × ℕ × List IBox)) : List CBox :=
  let zero13 := List.replicate 13 (CBox.ofIBox (IBox.ofInt 0))
  let pCommon := evalPBlocksFoldIter m 24 13 pCommonBlocks15 zero13
  let pAll := evalPBlocksFoldIter m 24 13 tailBlocks pCommon
  pAll.map (fun b => b.widen 40000)

/-- Tight `evalCapPeMid` (`Nt = 30`, `numDegs = 7`) for `m ∈ [K, 112)` using `jRemBox1400Iter`. -/
def evalCapPeMid (m : ℕ) (tailBlocks : List (ℕ × ℕ × ℕ × List IBox)) : List CBox :=
  let zero7 := List.replicate 7 (CBox.ofIBox (IBox.ofInt 0))
  let pCommon := evalPBlocksFoldIter m 30 7 pCommonBlocks15 zero7
  let pAll := evalPBlocksFoldIter m 30 7 tailBlocks pCommon
  pAll.map (fun b => b.widen 40000)

theorem mem_evalCapPeIter {C N_tr m Nt numDegs : ℕ} (hm : m < 112) (hN1 : 85000 ≤ N_tr) (hN2 : N_tr ≤ 98264)
    (hNt : 0 < Nt) (hNtDeg : Nt + numDegs ≤ 37) (hDeg13 : numDegs ≤ 13)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j) (hf_le : ∀ j, f j ≤ normWeight C j)
    (hf_lt : ∀ j < 35265, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)
    {tailBlocks : List (ℕ × ℕ × ℕ × List IBox)} (htne : 0 < tailBlocks.length)
    (htstart : (tailBlocks.getD 0 (0, 0, 0, [])).1 = 35265)
    (htend : (tailBlocks.getD (tailBlocks.length - 1) (0, 0, 0, [])).2.1 = 85000)
    (htlink : ∀ i, i + 1 < tailBlocks.length →
      (tailBlocks.getD i (0, 0, 0, [])).2.1 = (tailBlocks.getD (i + 1) (0, 0, 0, [])).1)
    (htblks : ∀ blk ∈ tailBlocks,
      blk.1 ≤ blk.2.1 ∧ blk.2.2.1 ≤ 98264 ∧ blk.2.2.1 ≤ blk.1 + 1400 ∧ blk.2.1 ≤ blk.2.2.1 + 1401 ∧
      blk.2.2.2.length = 36 ∧
      ∀ r < 36, (blk.2.2.2.getD r (IBox.ofInt 0)).mem
        (∑ j ∈ Finset.Ico blk.1 blk.2.1, (8 * f j) * (((j : ℝ) - (blk.2.2.1 : ℝ)) / 1400) ^ r)) :
    ∀ e < numDegs,
      (((evalPBlocksFoldIter m Nt numDegs tailBlocks
        (evalPBlocksFoldIter m Nt numDegs pCommonBlocks15
          (List.replicate numDegs (CBox.ofIBox (IBox.ofInt 0))))).map (fun b => b.widen 40000)).getD e
        (CBox.ofIBox (IBox.ofInt 0))).mem
      (shellGenPolyN N_tr (fun j => 8 * f j) e (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m)) := by
  have hch := pCommonBlocks15_chain_runner
  have hclink : ∀ i, i + 1 < pCommonBlocks15.length →
      (pCommonBlocks15.getD i (0, 0, 0, [])).2.1 = (pCommonBlocks15.getD (i + 1) (0, 0, 0, [])).1 := by
    intro i hi
    have h1 := List.all_eq_true.mp hch.2.2.2.1 i (List.mem_range.mpr (by omega))
    exact beq_iff_eq.mp h1
  have hcblks : ∀ blk ∈ pCommonBlocks15,
      blk.1 ≤ blk.2.1 ∧ blk.2.2.1 ≤ 98264 ∧ blk.2.2.1 ≤ blk.1 + 1400 ∧ blk.2.1 ≤ blk.2.2.1 + 1401 ∧
      blk.2.2.2.length = 36 ∧
      ∀ r < 36, (blk.2.2.2.getD r (IBox.ofInt 0)).mem
        (∑ j ∈ Finset.Ico blk.1 blk.2.1, (8 * f j) * (((j : ℝ) - (blk.2.2.1 : ℝ)) / 1400) ^ r) := by
    intro blk hblk
    have h1 := mem_pCommonBlocks15 hf_lt blk hblk
    have hjc : blk.2.2.1 ≤ 98264 := of_decide_eq_true (List.all_eq_true.mp hch.2.2.2.2 blk hblk)
    exact ⟨h1.1, hjc, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
  have hzero : ∀ e < numDegs,
      ((List.replicate numDegs (CBox.ofIBox (IBox.ofInt 0))).getD e (CBox.ofIBox (IBox.ofInt 0))).mem (0 : ℂ) := by
    intro e he
    rw [List.getD_eq_getElem _ _ (by simp [he]), List.getElem_replicate]
    simpa using CBox.mem_ofIBox (IBox.mem_ofInt 0)
  have hpc := mem_evalPBlocksFoldIter hm hNt hNtDeg hf_nn hch.1 hch.2.1 hch.2.2.1 hclink hcblks
    (List.length_replicate) hzero
  have hpt := mem_evalPBlocksFoldIter hm hNt hNtDeg hf_nn htne htstart htend htlink htblks hpc.1 hpc.2
  intro e he
  have h1 := hpt.2 e he
  rw [zero_add, Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 35265) (by omega : 35265 ≤ 85000)] at h1
  have hfull_eq : shellGenPolyN N_tr (fun j => 8 * f j) e (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m) =
      (∑ j ∈ Finset.Ico 0 85000, (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
        (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) +
      (∑ j ∈ Finset.Ico 85000 N_tr, (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
        (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) := by
    rw [Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 85000) hN1]
    unfold shellGenPolyN
    rw [Nat.Ico_zero_eq_range]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_pow, ← Complex.exp_nat_mul, ← pow_mul]
    congr 1; congr 1; congr 1; ring
  have htail := mainPTail85000_le (C := C) (N_tr := N_tr) (e := e) (m := m) hN1 hN2 (lt_of_lt_of_le he hDeg13) hf_nn hf_le
  have hdiff : ‖shellGenPolyN N_tr (fun j => 8 * f j) e (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m) -
      (∑ j ∈ Finset.Ico 0 85000, (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
        (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j)))‖ ≤
      ((40000 : ℤ) : ℝ) / (iScale : ℝ) := by
    rw [hfull_eq, add_sub_cancel_left]
    have hnorm_eq : ((40000 : ℤ) : ℝ) / (iScale : ℝ) = 4 / (100000000000000 : ℝ) := by
      unfold iScale; norm_num
    rw [hnorm_eq]
    exact htail
  have hw := CBox.mem_widen h1 hdiff
  have hlt : e < (evalPBlocksFoldIter m Nt numDegs tailBlocks
      (evalPBlocksFoldIter m Nt numDegs pCommonBlocks15
        (List.replicate numDegs (CBox.ofIBox (IBox.ofInt 0))))).length := by
    rw [hpt.1]; exact he
  rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map]
  rwa [List.getD_eq_getElem _ _ hlt] at hw

theorem mem_evalCapPeMain {C N_tr m : ℕ} (hm : m < 112) (hN1 : 85000 ≤ N_tr) (hN2 : N_tr ≤ 98264)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j) (hf_le : ∀ j, f j ≤ normWeight C j)
    (hf_lt : ∀ j < 35265, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)
    {tailBlocks : List (ℕ × ℕ × ℕ × List IBox)} (htne : 0 < tailBlocks.length)
    (htstart : (tailBlocks.getD 0 (0, 0, 0, [])).1 = 35265)
    (htend : (tailBlocks.getD (tailBlocks.length - 1) (0, 0, 0, [])).2.1 = 85000)
    (htlink : ∀ i, i + 1 < tailBlocks.length →
      (tailBlocks.getD i (0, 0, 0, [])).2.1 = (tailBlocks.getD (i + 1) (0, 0, 0, [])).1)
    (htblks : ∀ blk ∈ tailBlocks,
      blk.1 ≤ blk.2.1 ∧ blk.2.2.1 ≤ 98264 ∧ blk.2.2.1 ≤ blk.1 + 1400 ∧ blk.2.1 ≤ blk.2.2.1 + 1401 ∧
      blk.2.2.2.length = 36 ∧
      ∀ r < 36, (blk.2.2.2.getD r (IBox.ofInt 0)).mem
        (∑ j ∈ Finset.Ico blk.1 blk.2.1, (8 * f j) * (((j : ℝ) - (blk.2.2.1 : ℝ)) / 1400) ^ r)) :
    ∀ e < 13, ((evalCapPeMain m tailBlocks).getD e (CBox.ofIBox (IBox.ofInt 0))).mem
      (shellGenPolyN N_tr (fun j => 8 * f j) e (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m)) :=
  mem_evalCapPeIter hm hN1 hN2 (by decide) (by decide) (by decide) hf_nn hf_le hf_lt htne htstart htend htlink htblks

theorem mem_evalCapPeMid {C N_tr m : ℕ} (hm : m < 112) (hN1 : 85000 ≤ N_tr) (hN2 : N_tr ≤ 98264)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j) (hf_le : ∀ j, f j ≤ normWeight C j)
    (hf_lt : ∀ j < 35265, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)
    {tailBlocks : List (ℕ × ℕ × ℕ × List IBox)} (htne : 0 < tailBlocks.length)
    (htstart : (tailBlocks.getD 0 (0, 0, 0, [])).1 = 35265)
    (htend : (tailBlocks.getD (tailBlocks.length - 1) (0, 0, 0, [])).2.1 = 85000)
    (htlink : ∀ i, i + 1 < tailBlocks.length →
      (tailBlocks.getD i (0, 0, 0, [])).2.1 = (tailBlocks.getD (i + 1) (0, 0, 0, [])).1)
    (htblks : ∀ blk ∈ tailBlocks,
      blk.1 ≤ blk.2.1 ∧ blk.2.2.1 ≤ 98264 ∧ blk.2.2.1 ≤ blk.1 + 1400 ∧ blk.2.1 ≤ blk.2.2.1 + 1401 ∧
      blk.2.2.2.length = 36 ∧
      ∀ r < 36, (blk.2.2.2.getD r (IBox.ofInt 0)).mem
        (∑ j ∈ Finset.Ico blk.1 blk.2.1, (8 * f j) * (((j : ℝ) - (blk.2.2.1 : ℝ)) / 1400) ^ r)) :
    ∀ e < 7, ((evalCapPeMid m tailBlocks).getD e (CBox.ofIBox (IBox.ofInt 0))).mem
      (shellGenPolyN N_tr (fun j => 8 * f j) e (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m)) :=
  mem_evalCapPeIter hm hN1 hN2 (by decide) (by decide) (by decide) hf_nn hf_le hf_lt htne htstart htend htlink htblks

/-- Tight Euclidean upper bound on `‖w‖` for `w ∈ z` (avoids the `√2 ^ 39` L1 blowup in `mid1`). -/
def cboxNormL2Hi (z : CBox) : ℤ :=
  let r : ℕ := z.re.absHi.toNat
  let i : ℕ := z.im.absHi.toNat
  ((Nat.sqrt (r * r + i * i) + 1 : ℕ) : ℤ)

lemma cboxNormL2Hi_nonneg (z : CBox) : 0 ≤ cboxNormL2Hi z := by
  unfold cboxNormL2Hi; positivity

lemma norm_le_cboxNormL2Hi {z : CBox} {w : ℂ} (hw : z.mem w) :
    ‖w‖ ≤ (cboxNormL2Hi z : ℝ) / (iScale : ℝ) := by
  have hre : |w.re| ≤ (z.re.absHi : ℝ) / (iScale : ℝ) := IBox.abs_le_absHi hw.1
  have him : |w.im| ≤ (z.im.absHi : ℝ) / (iScale : ℝ) := IBox.abs_le_absHi hw.2
  have hre_nn : 0 ≤ z.re.absHi := by
    have h1 := (abs_nonneg w.re).trans hre
    rw [le_div_iff₀ iScale_pos, zero_mul] at h1; exact_mod_cast h1
  have him_nn : 0 ≤ z.im.absHi := by
    have h1 := (abs_nonneg w.im).trans him
    rw [le_div_iff₀ iScale_pos, zero_mul] at h1; exact_mod_cast h1
  set r : ℕ := z.re.absHi.toNat
  set i : ℕ := z.im.absHi.toNat
  have hr_eq : (r : ℝ) = (z.re.absHi : ℝ) := by
    have : (r : ℤ) = z.re.absHi := Int.toNat_of_nonneg hre_nn
    exact_mod_cast this
  have hi_eq : (i : ℝ) = (z.im.absHi : ℝ) := by
    have : (i : ℤ) = z.im.absHi := Int.toNat_of_nonneg him_nn
    exact_mod_cast this
  have hre_sq : w.re ^ 2 ≤ ((r : ℝ) / (iScale : ℝ)) ^ 2 := by
    rw [← sq_abs, hr_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) hre 2
  have him_sq : w.im ^ 2 ≤ ((i : ℝ) / (iScale : ℝ)) ^ 2 := by
    rw [← sq_abs, hi_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) him 2
  have hsq_nat : r * r + i * i ≤ (Nat.sqrt (r * r + i * i) + 1) ^ 2 := by
    have hlt := Nat.lt_succ_sqrt (r * r + i * i)
    rw [sq]; exact le_of_lt hlt
  have hsq_real : ((r : ℝ) / (iScale : ℝ)) ^ 2 + ((i : ℝ) / (iScale : ℝ)) ^ 2 ≤
      ((cboxNormL2Hi z : ℝ) / (iScale : ℝ)) ^ 2 := by
    have h1 : (r : ℝ) ^ 2 + (i : ℝ) ^ 2 ≤ (cboxNormL2Hi z : ℝ) ^ 2 := by
      unfold cboxNormL2Hi
      have hcast : ((r * r + i * i : ℕ) : ℝ) ≤ (((Nat.sqrt (r * r + i * i) + 1) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hsq_nat
      push_cast at hcast ⊢
      linarith only [hcast]
    rw [div_pow, div_pow, ← add_div, div_pow]
    exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
  have hnorm_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hle_sq : ‖w‖ ^ 2 ≤ ((cboxNormL2Hi z : ℝ) / (iScale : ℝ)) ^ 2 := by
    rw [hnorm_sq]; linarith only [hre_sq, him_sq, hsq_real]
  have hnn_rhs : 0 ≤ (cboxNormL2Hi z : ℝ) / (iScale : ℝ) :=
    div_nonneg (by exact_mod_cast (cboxNormL2Hi_nonneg z)) iScale_pos.le
  nlinarith [norm_nonneg w, hnn_rhs, hle_sq]

/-- Tight L2 `mid1` term bound using `pe7` (`e = 0..6`) and `8 * jPeM0HiInts[e]` (`e = 7..12`). -/
def peMidHiZ (pe7 : List CBox) (e : ℕ) : ℤ :=
  if e < 7 then cboxNormL2Hi (pe7.getD e (CBox.ofIBox (IBox.ofInt 0)))
  else 8 * jPeM0HiInts.getD e 0

def evalMid1TermBoxMid (rBd32 : Fin 11 → Fin 11 → ℤ) (pe7 : List CBox) : IBox :=
  let peHi : ℕ → IBox := fun e => IBox.mk 0 (peMidHiZ pe7 e)
  let p0 := peHi 0
  let p0_33 := p0.pow 33
  let fac := IBox.ofRat (10 ^ 32) (8 ^ 39)
  let sumAll := (List.finRange 11).foldl (fun acc₁ s₁ =>
    (List.finRange 11).foldl (fun acc₂ s₂ =>
      let rB := IBox.mk 0 (rBd32 s₁ s₂)
      let angB := (pairTuples39 s₁ s₂).foldl (fun a p =>
        let prodB := p.2.foldl (fun q e => q.mulFast (peHi e)) (IBox.ofInt (p.1 : ℤ))
        let remP := p0.pow (6 - p.2.length)
        a.add ((prodB.mulFast remP).mulFast p0_33)) (IBox.ofInt 0)
      acc₂.add (rB.mulFast angB)) acc₁) (IBox.ofInt 0)
  fac.mulFast sumAll

private lemma pairTuples39_valid_runner (s₁ s₂ : Fin 11) :
    ∀ p ∈ pairTuples39 s₁ s₂, p.2.length ≤ 6 ∧ ∀ e ∈ p.2, e < 13 := by
  have hall : (List.finRange 11).all (fun a => (List.finRange 11).all (fun b =>
      (pairTuples39 a b).all (fun p => decide (p.2.length ≤ 6) && p.2.all (fun e => decide (e < 13))))) = true := by
    decide +kernel
  have h1 := List.all_eq_true.mp hall s₁ (List.mem_finRange s₁)
  have h2 := List.all_eq_true.mp h1 s₂ (List.mem_finRange s₂)
  intro p hp
  have h3 := List.all_eq_true.mp h2 p hp
  rw [Bool.and_eq_true] at h3
  exact ⟨of_decide_eq_true h3.1, fun e he => of_decide_eq_true (List.all_eq_true.mp h3.2 e he)⟩

private lemma jPeM0HiInts_nonneg : ∀ e < 13, 0 ≤ jPeM0HiInts.getD e 0 := by
  have hall : (List.range 13).all (fun e => decide (0 ≤ jPeM0HiInts.getD e 0)) = true := by decide +kernel
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp hall e (List.mem_range.mpr he))

theorem mem_evalMid1TermBoxMid {C N_tr m : ℕ} (hN2 : N_tr ≤ 98264)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j) (hf_le : ∀ j, f j ≤ normWeight C j)
    (hf_lt : ∀ j < 35265, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)
    (W : Fin 11 → Fin 11 → ℕ → ℝ)
    {rBd32 : Fin 11 → Fin 11 → ℤ} (hr_nn : ∀ s₁ s₂, 0 ≤ rBd32 s₁ s₂)
    (hR : ∀ s₁ s₂, ∑ r ∈ Finset.range N_tr, |W s₁ s₂ r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤
      ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) * (10 : ℝ) ^ 32)
    {pe7 : List CBox}
    (hpe7 : ∀ e < 7, (pe7.getD e (CBox.ofIBox (IBox.ofInt 0))).mem
      (shellGenPolyN N_tr (fun j => 8 * f j) e (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m))) :
    ‖jFreqTerm (2 * jH) (7 / 20000) N_tr f W m‖ ≤ ((evalMid1TermBoxMid rBd32 pe7).hi : ℝ) / (iScale : ℝ) := by
  have hpe_nn : ∀ e < 13, 0 ≤ peMidHiZ pe7 e := by
    intro e he
    unfold peMidHiZ
    split_ifs
    · exact cboxNormL2Hi_nonneg _
    · have := jPeM0HiInts_nonneg e he; omega
  have hpe_bd : ∀ e < 13,
      ‖shellGenPolyN N_tr (fun j => 8 * f j) e (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m)‖ ≤
        (peMidHiZ pe7 e : ℝ) / (iScale : ℝ) := by
    intro e he
    unfold peMidHiZ
    split_ifs with hlt
    · exact norm_le_cboxNormL2Hi (hpe7 e hlt)
    · have hnorm_le : ‖shellGenPolyN N_tr (fun j => 8 * f j) e
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m)‖ ≤
          8 * ∑ j ∈ Finset.range N_tr, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-(7 / 20000 : ℝ) * (j : ℝ)) := by
        unfold shellGenPolyN
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [norm_mul, norm_pow, norm_mul, Complex.norm_exp,
          show (-(7 / 20000 : ℝ) : ℂ).re = -(7 / 20000 : ℝ) by simp,
          norm_pow, rootOfUnity_norm, one_pow, mul_one, ← Real.exp_nat_mul,
          Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hf_nn j))
            (pow_nonneg (by unfold trialCellMidpoint trialMesh; positivity : (0 : ℝ) ≤ (trialCellMidpoint j : ℝ)) _))]
        have hmul : (j : ℝ) * -(7 / 20000 : ℝ) = -(7 / 20000 : ℝ) * (j : ℝ) := by ring
        rw [hmul]; ring_nf; exact le_rfl
      have hm0 := shellGenPolyN_m0_le (C := C) (N_tr := N_tr) (e := e) hN2 he hf_nn hf_le hf_lt
      refine hnorm_le.trans ?_
      have := mul_le_mul_of_nonneg_left hm0 (by norm_num : (0 : ℝ) ≤ 8)
      convert this using 1; push_cast; ring
  have hnorm := norm_jFreqTerm_le_of_Pe8 W hR hpe_nn hpe_bd
  have hmk0 : ∀ (z : ℤ), 0 ≤ z → (IBox.mk 0 z).mem ((z : ℝ) / (iScale : ℝ)) := fun z hz =>
    ⟨by simp only [Int.cast_zero, zero_div]; exact div_nonneg (by exact_mod_cast hz) iScale_pos.le, le_rfl⟩
  have hpe_mem : ∀ e < 13, (IBox.mk 0 (peMidHiZ pe7 e)).mem ((peMidHiZ pe7 e : ℝ) / (iScale : ℝ)) := fun e he =>
    hmk0 _ (hpe_nn e he)
  have hr_mem : ∀ s₁ s₂, (IBox.mk 0 (rBd32 s₁ s₂)).mem ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) := fun s₁ s₂ =>
    hmk0 _ (hr_nn s₁ s₂)
  have hfac_mem : (IBox.ofRat (10 ^ 32) (8 ^ 39)).mem ((10 : ℝ) ^ 32 / (8 : ℝ) ^ 39) := by
    have h1 := IBox.mem_ofRat (10 ^ 32) (by norm_num : (0 : ℤ) < 8 ^ 39)
    have heq : ((10 ^ 32 : ℤ) : ℝ) / ((8 ^ 39 : ℤ) : ℝ) = (10 : ℝ) ^ 32 / (8 : ℝ) ^ 39 := by
      push_cast; norm_num
    rwa [heq] at h1
  have hang_mem : ∀ s₁ s₂ : Fin 11,
      ((pairTuples39 s₁ s₂).foldl (fun a p =>
        let prodB := p.2.foldl (fun q e => q.mulFast (IBox.mk 0 (peMidHiZ pe7 e))) (IBox.ofInt (p.1 : ℤ))
        let remP := (IBox.mk 0 (peMidHiZ pe7 0)).pow (6 - p.2.length)
        a.add ((prodB.mulFast remP).mulFast ((IBox.mk 0 (peMidHiZ pe7 0)).pow 33))) (IBox.ofInt 0)).mem
      (((pairTuples39 s₁ s₂).map (fun p =>
        (p.1 : ℝ) * (p.2.map (fun e => (peMidHiZ pe7 e : ℝ) / (iScale : ℝ))).prod *
          ((peMidHiZ pe7 0 : ℝ) / (iScale : ℝ)) ^ (39 - p.2.length))).sum) := by
    intro s₁ s₂
    have h0 := foldl_ibox_add_mem (pairTuples39 s₁ s₂)
      (fun p =>
        let prodB := p.2.foldl (fun q e => q.mulFast (IBox.mk 0 (peMidHiZ pe7 e))) (IBox.ofInt (p.1 : ℤ))
        let remP := (IBox.mk 0 (peMidHiZ pe7 0)).pow (6 - p.2.length)
        (prodB.mulFast remP).mulFast ((IBox.mk 0 (peMidHiZ pe7 0)).pow 33))
      (fun p =>
        (p.1 : ℝ) * (p.2.map (fun e => (peMidHiZ pe7 e : ℝ) / (iScale : ℝ))).prod *
          ((peMidHiZ pe7 0 : ℝ) / (iScale : ℝ)) ^ (39 - p.2.length))
      (fun p hp => by
        have hval := pairTuples39_valid_runner s₁ s₂ p hp
        have hp1 := foldl_ibox_mul_mem p.2 (fun e => IBox.mk 0 (peMidHiZ pe7 e))
          (fun e => (peMidHiZ pe7 e : ℝ) / (iScale : ℝ)) (fun e he => hpe_mem e (hval.2 e he))
          (IBox.ofInt (p.1 : ℤ)) (p.1 : ℝ) (by simpa using IBox.mem_ofInt (p.1 : ℤ))
        have hp2 := IBox.mem_pow (hpe_mem 0 (by decide)) (6 - p.2.length)
        have hp3 := IBox.mem_pow (hpe_mem 0 (by decide)) 33
        have hmul := IBox.mem_mulFast (IBox.mem_mulFast hp1 hp2) hp3
        have heq : (p.1 : ℝ) * (p.2.map (fun e => (peMidHiZ pe7 e : ℝ) / (iScale : ℝ))).prod *
            ((peMidHiZ pe7 0 : ℝ) / (iScale : ℝ)) ^ (6 - p.2.length) *
            ((peMidHiZ pe7 0 : ℝ) / (iScale : ℝ)) ^ 33 =
            (p.1 : ℝ) * (p.2.map (fun e => (peMidHiZ pe7 e : ℝ) / (iScale : ℝ))).prod *
              ((peMidHiZ pe7 0 : ℝ) / (iScale : ℝ)) ^ (39 - p.2.length) := by
          rw [mul_assoc, ← pow_add]
          have hlen : 6 - p.2.length + 33 = 39 - p.2.length := by have := hval.1; omega
          rw [hlen]
        rwa [heq] at hmul)
      (IBox.ofInt 0) 0 (by simpa using IBox.mem_ofInt 0)
    simpa only [zero_add] using h0
  have houter : ∀ (L : List (Fin 11)) (init : IBox) (x0 : ℝ), init.mem x0 →
      (L.foldl (fun acc₁ s₁ =>
        (List.finRange 11).foldl (fun acc₂ s₂ =>
          acc₂.add ((IBox.mk 0 (rBd32 s₁ s₂)).mulFast
            ((pairTuples39 s₁ s₂).foldl (fun a p =>
              let prodB := p.2.foldl (fun q e => q.mulFast (IBox.mk 0 (peMidHiZ pe7 e))) (IBox.ofInt (p.1 : ℤ))
              let remP := (IBox.mk 0 (peMidHiZ pe7 0)).pow (6 - p.2.length)
              a.add ((prodB.mulFast remP).mulFast ((IBox.mk 0 (peMidHiZ pe7 0)).pow 33))) (IBox.ofInt 0)))) acc₁) init).mem
        (x0 + (L.map (fun s₁ => ∑ s₂ : Fin 11, ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) *
          ((pairTuples39 s₁ s₂).map (fun p =>
            (p.1 : ℝ) * (p.2.map (fun e => (peMidHiZ pe7 e : ℝ) / (iScale : ℝ))).prod *
              ((peMidHiZ pe7 0 : ℝ) / (iScale : ℝ)) ^ (39 - p.2.length))).sum)).sum) := by
    intro L; induction L with
    | nil => intro init x0 h0; simpa using h0
    | cons a t ih =>
        intro init x0 h0
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have h1 := foldl_ibox_add_mem (List.finRange 11)
          (fun s₂ => (IBox.mk 0 (rBd32 a s₂)).mulFast _)
          (fun s₂ => ((rBd32 a s₂ : ℝ) / (iScale : ℝ)) * _)
          (fun s₂ _ => IBox.mem_mulFast (hr_mem a s₂) (hang_mem a s₂)) init x0 h0
        rw [sum_finRange_11_real] at h1
        have h2 := ih _ _ h1
        rwa [add_assoc] at h2
  have hsum_mem := houter (List.finRange 11) (IBox.ofInt 0) 0 (by simpa using IBox.mem_ofInt 0)
  rw [zero_add, sum_finRange_11_real] at hsum_mem
  have htot := IBox.mem_mulFast hfac_mem hsum_mem
  refine hnorm.trans ?_
  have heq : (1 / (8 : ℝ) ^ 39) * ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) * (10 : ℝ) ^ 32) *
          ((pairTuples39 s₁ s₂).map (fun p =>
            (p.1 : ℝ) * (p.2.map (fun e => (peMidHiZ pe7 e : ℝ) / (iScale : ℝ))).prod *
              ((peMidHiZ pe7 0 : ℝ) / (iScale : ℝ)) ^ (39 - p.2.length))).sum =
      ((10 : ℝ) ^ 32 / (8 : ℝ) ^ 39) * ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) *
          ((pairTuples39 s₁ s₂).map (fun p =>
            (p.1 : ℝ) * (p.2.map (fun e => (peMidHiZ pe7 e : ℝ) / (iScale : ℝ))).prod *
              ((peMidHiZ pe7 0 : ℝ) / (iScale : ℝ)) ^ (39 - p.2.length))).sum := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s₁ _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s₂ _ => by ring)
  rw [heq]
  exact htot.2

end TrialJCertCapRunner

end PrimeGap186
