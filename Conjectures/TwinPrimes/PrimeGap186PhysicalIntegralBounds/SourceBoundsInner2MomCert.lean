import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2Gen
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2Kind12
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2Bridge
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2VolterraCheck
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsVolterraCert

set_option Elab.async false

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set

namespace PrimeGap186

section SymMat66

/-- Compact quantized `CBox2` constructor:
`[(a - da) * s, (a + da) * s] + i [(b - db) * s, (b + db) * s]`. -/
def cbw (s a da b db : ℤ) : CBox2 :=
  ⟨⟨(a - da) * s, (a + da) * s⟩, ⟨(b - db) * s, (b + db) * s⟩⟩

/-- Symmetric upper-triangle index in `0..65` for `(s₁, s₂) : Fin 11 × Fin 11`. -/
def symIdx66 (s₁ s₂ : Fin 11) : ℕ :=
  let i := min s₁.1 s₂.1
  let j := max s₁.1 s₂.1
  i * (21 - i) / 2 + j

/-- Unpack a 66-entry upper-triangle list of `CBox2`s into a symmetric `11 × 11` matrix. -/
def symMat66 (entries : List CBox2) : List (List CBox2) :=
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      entries.getD (symIdx66 s₁ s₂) (CBox2.ofIBox (IBox2.ofInt 0))

lemma cmatGet2_symMat66 (entries : List CBox2) (s₁ s₂ : Fin 11) :
    cmatGet2 (symMat66 entries) s₁ s₂ =
      entries.getD (symIdx66 s₁ s₂) (CBox2.ofIBox (IBox2.ofInt 0)) := by
  unfold cmatGet2 symMat66
  simp [List.getD_eq_getElem]

lemma symIdx66_comm (s₁ s₂ : Fin 11) : symIdx66 s₁ s₂ = symIdx66 s₂ s₁ := by
  unfold symIdx66
  rw [min_comm, max_comm]

/-- Computable subset check `a ⊆ b` for `CBox2`. -/
def cbox2Sub (a b : CBox2) : Bool :=
  decide (b.re.lo ≤ a.re.lo) && decide (a.re.hi ≤ b.re.hi) &&
  decide (b.im.lo ≤ a.im.lo) && decide (a.im.hi ≤ b.im.hi)

lemma CBox2.mem_of_sub {a b : CBox2} {z : ℂ} (hsub : cbox2Sub a b = true) (ha : a.mem z) :
    b.mem z := by
  unfold cbox2Sub at hsub
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsub
  rcases hsub with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  have hs : (0 : ℝ) < (iScale2 : ℝ) := iScale2_pos
  exact ⟨⟨(div_le_div_of_nonneg_right (by exact_mod_cast h1) hs.le).trans ha.1.1,
          ha.1.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast h2) hs.le)⟩,
         ⟨(div_le_div_of_nonneg_right (by exact_mod_cast h3) hs.le).trans ha.2.1,
          ha.2.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast h4) hs.le)⟩⟩

/-- Check that `evalG s₁ s₂ ⊆ symMat66 lit66` across all 66 unordered pairs `s₁ ≤ s₂`. -/
def cmat66Sub (evalG : Fin 11 → Fin 11 → CBox2) (lit66 : List CBox2) : Bool :=
  (List.finRange 11).all fun s₁ =>
    (List.finRange 11).all fun s₂ =>
      if s₁.1 ≤ s₂.1 then
        cbox2Sub (evalG s₁ s₂) (lit66.getD (symIdx66 s₁ s₂) (CBox2.ofIBox (IBox2.ofInt 0)))
      else true

/-- Soundness of `cmat66Sub`: for any symmetric `G_real`, checking the 66 upper-triangle
entries certifies all 121 entries of `symMat66 lit66`. -/
theorem mem_symMat66_of_sub {evalG : Fin 11 → Fin 11 → CBox2} {lit66 : List CBox2}
    {G_real : Fin 11 → Fin 11 → ℂ}
    (hsymm : ∀ s₁ s₂, G_real s₁ s₂ = G_real s₂ s₁)
    (heval : ∀ s₁ s₂ : Fin 11, s₁.1 ≤ s₂.1 → (evalG s₁ s₂).mem (G_real s₁ s₂))
    (hsub : cmat66Sub evalG lit66 = true) :
    ∀ s₁ s₂ : Fin 11, (cmatGet2 (symMat66 lit66) s₁ s₂).mem (G_real s₁ s₂) := by
  intro s₁ s₂
  rw [cmatGet2_symMat66]
  unfold cmat66Sub at hsub
  by_cases hle : s₁.1 ≤ s₂.1
  · have h1 := List.all_eq_true.mp hsub s₁ (List.mem_finRange s₁)
    have h2 := List.all_eq_true.mp h1 s₂ (List.mem_finRange s₂)
    simp only [hle, ↓reduceIte] at h2
    exact CBox2.mem_of_sub h2 (heval s₁ s₂ hle)
  · have hle' : s₂.1 ≤ s₁.1 := by omega
    have h1 := List.all_eq_true.mp hsub s₂ (List.mem_finRange s₂)
    have h2 := List.all_eq_true.mp h1 s₁ (List.mem_finRange s₁)
    simp only [hle', ↓reduceIte] at h2
    rw [symIdx66_comm, hsymm s₁ s₂]
    exact CBox2.mem_of_sub h2 (heval s₂ s₁ hle')

/-- Check `evalG s₁ s₂ ⊆ symMat66 lit66` across all 121 pairs (no symmetry hypothesis needed). -/
def cmat121Sub (evalG : Fin 11 → Fin 11 → CBox2) (lit66 : List CBox2) : Bool :=
  (List.finRange 11).all fun s₁ =>
    (List.finRange 11).all fun s₂ =>
      cbox2Sub (evalG s₁ s₂) (lit66.getD (symIdx66 s₁ s₂) (CBox2.ofIBox (IBox2.ofInt 0)))

theorem mem_symMat66_of_sub121 {evalG : Fin 11 → Fin 11 → CBox2} {lit66 : List CBox2}
    {G_real : Fin 11 → Fin 11 → ℂ}
    (heval : ∀ s₁ s₂ : Fin 11, (evalG s₁ s₂).mem (G_real s₁ s₂))
    (hsub : cmat121Sub evalG lit66 = true) :
    ∀ s₁ s₂ : Fin 11, (cmatGet2 (symMat66 lit66) s₁ s₂).mem (G_real s₁ s₂) := by
  intro s₁ s₂
  rw [cmatGet2_symMat66]
  unfold cmat121Sub at hsub
  have h1 := List.all_eq_true.mp hsub s₁ (List.mem_finRange s₁)
  have h2 := List.all_eq_true.mp h1 s₂ (List.mem_finRange s₂)
  exact CBox2.mem_of_sub h2 (heval s₁ s₂)

end SymMat66

section ShellBlockGen2

/-- Precomputed `e = 0` moment block for a 1D sequence on `[a, b)` with center `jc`,
half-width `W`, `e = 0` moment boxes `moms` (length `≥ Nt + 12`), and `iScale2`-scaled
`L1` upper bound `l1Hi`. -/
structure ShellMomBlk2 where
  a : ℕ
  b : ℕ
  jc : ℕ
  W : ℕ
  moms : List IBox2
  l1Hi : ℤ

/-- Step box `(-σ + i * (2 * π * m / (8 * K_oct))) * W` for 1D shell generating functions. -/
def shellStepBox2 (K_oct m W : ℕ) (sigNum sigDen : ℤ) : CBox2 :=
  ⟨IBox2.ofRat (-(sigNum * (W : ℤ))) sigDen,
   (IBox2.ofRat (2 * (m : ℤ) * (W : ℤ)) (8 * (K_oct : ℤ))).mulFast IBox2.pi⟩

lemma mem_shellStepBox2 {K_oct m W : ℕ} (hK : 0 < K_oct) {sigNum sigDen : ℤ} (hden : 0 < sigDen) :
    (shellStepBox2 K_oct m W sigNum sigDen).mem
      ((-(((sigNum : ℝ) / (sigDen : ℝ) : ℝ) : ℂ) +
        (((2 * Real.pi * (m : ℝ) / ((8 * K_oct : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) * (W : ℂ)) := by
  unfold shellStepBox2
  constructor
  · have h1 := IBox2.mem_ofRat (-(sigNum * (W : ℤ))) hden
    have heq : ((-(sigNum * (W : ℤ)) : ℤ) : ℝ) / (sigDen : ℝ) =
        ((-(((sigNum : ℝ) / (sigDen : ℝ) : ℝ) : ℂ) +
          (((2 * Real.pi * (m : ℝ) / ((8 * K_oct : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) * (W : ℂ)).re := by
      simp only [Complex.mul_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im]
      push_cast; ring
    rwa [heq] at h1
  · have h8K : (0 : ℤ) < 8 * (K_oct : ℤ) := by omega
    have h1 := IBox2.mem_ofRat (2 * (m : ℤ) * (W : ℤ)) h8K
    have hmul := IBox2.mem_mulFast h1 IBox2.mem_pi
    have heq : (((2 * (m : ℤ) * (W : ℤ)) : ℤ) : ℝ) / ((8 * (K_oct : ℤ) : ℤ) : ℝ) * Real.pi =
        ((-(((sigNum : ℝ) / (sigDen : ℝ) : ℝ) : ℂ) +
          (((2 * Real.pi * (m : ℝ) / ((8 * K_oct : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) * (W : ℂ)).im := by
      simp only [Complex.mul_im, Complex.add_im, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im,
        Complex.add_re, Complex.neg_re]
      push_cast; ring
    rwa [heq] at hmul

/-- Upper bound on `‖w * W‖` for `w = -σ + i * 2π m / (8 * K_oct)`. -/
def shellStepNormHi2 (K_oct m W : ℕ) (sigNum sigDen : ℤ) : IBox2 :=
  let step := shellStepBox2 K_oct m W sigNum sigDen
  let rAbs := max (Int.natAbs step.re.lo : ℤ) (Int.natAbs step.re.hi : ℤ)
  let iAbs := max (Int.natAbs step.im.lo : ℤ) (Int.natAbs step.im.hi : ℤ)
  ⟨0, rAbs + iAbs⟩

/-- Taylor truncation error for `evalBlockFromBasis2` on one `ShellMomBlk2`. -/
def shellBlockErr2 (jc W K_oct m Nt : ℕ) (sigNum sigDen l1Hi : ℤ) : ℤ :=
  let zHi := shellStepNormHi2 K_oct m W sigNum sigDen
  let expZHi := IBox2.expSplit2 zHi.hi iScale2
  let taylorFactor := ((zHi.pow Nt).divNat (Nat.factorial Nt)).mulFast expZHi
  let expJc := IBox2.expSplit2 (-(sigNum * (jc : ℤ))) sigDen
  let errBox := (expJc.mulFast ⟨0, max 0 l1Hi⟩).mulFast taylorFactor
  max 0 errBox.hi

/-- Evaluate a single `ShellMomBlk2` across all 13 midpoint powers `e = 0..12` at frequency `m`. -/
def evalShellBlockGen2 (blk : ShellMomBlk2) (K_oct m Nt : ℕ) (sigNum sigDen : ℤ) : List CBox2 :=
  let expJc := CBox2.expNegRoot2 K_oct m blk.jc sigNum sigDen
  let basis := evalBasis2 (shellStepBox2 K_oct m blk.W sigNum sigDen) Nt
  let err := shellBlockErr2 blk.jc blk.W K_oct m Nt sigNum sigDen blk.l1Hi
  (List.range 13).map fun e =>
    evalBlockFromBasis2 expJc (liftMidpointMoments2 blk.jc blk.W e Nt blk.moms) basis err

/-- Sum `evalShellBlockGen2` across a list of `ShellMomBlk2`s covering `[0, 87234)`. -/
def evalShellGen2 (blks : List ShellMomBlk2) (K_oct m Nt : ℕ) (sigNum sigDen : ℤ) : List CBox2 :=
  blks.foldl (fun acc blk =>
    let cur := evalShellBlockGen2 blk K_oct m Nt sigNum sigDen
    (List.range 13).map fun e =>
      (acc.getD e (CBox2.ofIBox (IBox2.ofInt 0))).add (cur.getD e (CBox2.ofIBox (IBox2.ofInt 0))))
    (List.replicate 13 (CBox2.ofIBox (IBox2.ofInt 0)))

lemma trialCellMidpoint_le_one_of_lt {n : ℕ} (hn : n < 87234) :
    (trialCellMidpoint n : ℝ) ≤ 1 := by
  have h1 : ((2 * n + 1 : ℕ) : ℝ) * 2742997 ≤ 2 * 2624989 * 98304 := by
    have hnat : (2 * n + 1) * 2742997 ≤ 2 * 2624989 * 98304 := by omega
    exact_mod_cast hnat
  unfold trialCellMidpoint trialMesh
  push_cast
  have hden : (0 : ℝ) < 2 * 2624989 * 98304 := by norm_num
  have hdiv : ((2 * n + 1 : ℕ) : ℝ) * 2742997 / (2 * 2624989 * 98304) ≤ 1 := by
    rw [div_le_one hden]; exact h1
  have heq : (((n : ℝ) + 1 / 2) * ((2742997 : ℝ) / 2624989 / 98304)) =
      ((2 * n + 1 : ℕ) : ℝ) * 2742997 / (2 * 2624989 * 98304) := by
    push_cast; ring
  rw [heq]; exact hdiv

lemma trialCellMidpoint_nonneg (n : ℕ) : 0 ≤ (trialCellMidpoint n : ℝ) := by
  unfold trialCellMidpoint
  push_cast
  exact mul_nonneg (by positivity) trialMesh_pos.le


private lemma mem_shellStepNormHi2_ge {K_oct m W : ℕ} (hK : 0 < K_oct)
    {sigNum sigDen : ℤ} (hden : 0 < sigDen) :
    let w : ℂ := -(((sigNum : ℝ) / (sigDen : ℝ) : ℝ) : ℂ) +
      (((2 * Real.pi * (m : ℝ) / ((8 * K_oct : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)
    ‖w * (W : ℂ)‖ ≤ ((shellStepNormHi2 K_oct m W sigNum sigDen).hi : ℝ) / (iScale2 : ℝ) := by
  intro w
  have hstep := mem_shellStepBox2 (K_oct := K_oct) (m := m) (W := W) (sigNum := sigNum) hK hden
  have hre : |(w * (W : ℂ)).re| ≤
      ((max (Int.natAbs (shellStepBox2 K_oct m W sigNum sigDen).re.lo : ℤ)
            (Int.natAbs (shellStepBox2 K_oct m W sigNum sigDen).re.hi : ℤ) : ℤ) : ℝ) /
        (iScale2 : ℝ) := by
    rw [abs_le]
    have hlo_le : -((max (Int.natAbs (shellStepBox2 K_oct m W sigNum sigDen).re.lo : ℤ)
        (Int.natAbs (shellStepBox2 K_oct m W sigNum sigDen).re.hi : ℤ) : ℤ) : ℝ) ≤
        ((shellStepBox2 K_oct m W sigNum sigDen).re.lo : ℝ) := by
      have : -(max (Int.natAbs (shellStepBox2 K_oct m W sigNum sigDen).re.lo : ℤ)
          (Int.natAbs (shellStepBox2 K_oct m W sigNum sigDen).re.hi : ℤ)) ≤
          (shellStepBox2 K_oct m W sigNum sigDen).re.lo := by
        have := neg_abs_le (shellStepBox2 K_oct m W sigNum sigDen).re.lo; omega
      exact_mod_cast this
    have hhi_le : ((shellStepBox2 K_oct m W sigNum sigDen).re.hi : ℝ) ≤
        ((max (Int.natAbs (shellStepBox2 K_oct m W sigNum sigDen).re.lo : ℤ)
            (Int.natAbs (shellStepBox2 K_oct m W sigNum sigDen).re.hi : ℤ) : ℤ) : ℝ) := by
      have : (shellStepBox2 K_oct m W sigNum sigDen).re.hi ≤
          max (Int.natAbs (shellStepBox2 K_oct m W sigNum sigDen).re.lo : ℤ)
              (Int.natAbs (shellStepBox2 K_oct m W sigNum sigDen).re.hi : ℤ) := by
        have := le_abs_self (shellStepBox2 K_oct m W sigNum sigDen).re.hi; omega
      exact_mod_cast this
    constructor
    · rw [← neg_div]; exact (div_le_div_of_nonneg_right hlo_le iScale2_pos.le).trans hstep.1.1
    · exact hstep.1.2.trans (div_le_div_of_nonneg_right hhi_le iScale2_pos.le)
  have him : |(w * (W : ℂ)).im| ≤
      ((max (Int.natAbs (shellStepBox2 K_oct m W sigNum sigDen).im.lo : ℤ)
            (Int.natAbs (shellStepBox2 K_oct m W sigNum sigDen).im.hi : ℤ) : ℤ) : ℝ) /
        (iScale2 : ℝ) := by
    rw [abs_le]
    have hlo_le : -((max (Int.natAbs (shellStepBox2 K_oct m W sigNum sigDen).im.lo : ℤ)
        (Int.natAbs (shellStepBox2 K_oct m W sigNum sigDen).im.hi : ℤ) : ℤ) : ℝ) ≤
        ((shellStepBox2 K_oct m W sigNum sigDen).im.lo : ℝ) := by
      have : -(max (Int.natAbs (shellStepBox2 K_oct m W sigNum sigDen).im.lo : ℤ)
          (Int.natAbs (shellStepBox2 K_oct m W sigNum sigDen).im.hi : ℤ)) ≤
          (shellStepBox2 K_oct m W sigNum sigDen).im.lo := by
        have := neg_abs_le (shellStepBox2 K_oct m W sigNum sigDen).im.lo; omega
      exact_mod_cast this
    have hhi_le : ((shellStepBox2 K_oct m W sigNum sigDen).im.hi : ℝ) ≤
        ((max (Int.natAbs (shellStepBox2 K_oct m W sigNum sigDen).im.lo : ℤ)
            (Int.natAbs (shellStepBox2 K_oct m W sigNum sigDen).im.hi : ℤ) : ℤ) : ℝ) := by
      have : (shellStepBox2 K_oct m W sigNum sigDen).im.hi ≤
          max (Int.natAbs (shellStepBox2 K_oct m W sigNum sigDen).im.lo : ℤ)
              (Int.natAbs (shellStepBox2 K_oct m W sigNum sigDen).im.hi : ℤ) := by
        have := le_abs_self (shellStepBox2 K_oct m W sigNum sigDen).im.hi; omega
      exact_mod_cast this
    constructor
    · rw [← neg_div]; exact (div_le_div_of_nonneg_right hlo_le iScale2_pos.le).trans hstep.2.1
    · exact hstep.2.2.trans (div_le_div_of_nonneg_right hhi_le iScale2_pos.le)
  calc ‖w * (W : ℂ)‖ ≤ |(w * (W : ℂ)).re| + |(w * (W : ℂ)).im| :=
        Complex.norm_le_abs_re_add_abs_im (w * (W : ℂ))
    _ ≤ _ := by
      have hadd := add_le_add hre him
      unfold shellStepNormHi2; dsimp only; rw [Int.cast_add, add_div]; exact hadd

/-- Soundness of `evalShellBlockGen2` on a single `ShellMomBlk2` for all `e < 13`. -/
theorem mem_evalShellBlockGen2 (blk : ShellMomBlk2) {K_oct m Nt : ℕ}
    (hK : 0 < K_oct) (hW : 0 < blk.W) (hb_lt : blk.b ≤ 87234)
    (hdist : ∀ j ∈ Finset.Ico blk.a blk.b, |(j : ℝ) - (blk.jc : ℝ)| ≤ (blk.W : ℝ))
    {sigNum sigDen : ℤ} (hden : 0 < sigDen)
    {f : ℕ → ℝ}
    (hmoms_len : Nt + 12 ≤ blk.moms.length)
    (hmoms : ∀ q (hq : q < blk.moms.length),
      (blk.moms[q]'hq).mem (∑ j ∈ Finset.Ico blk.a blk.b, f j * (((j : ℝ) - (blk.jc : ℝ)) / (blk.W : ℝ)) ^ q))
    (hl1 : ∑ j ∈ Finset.Ico blk.a blk.b, |f j| ≤ (blk.l1Hi : ℝ) / (iScale2 : ℝ)) :
    (evalShellBlockGen2 blk K_oct m Nt sigNum sigDen).length = 13 ∧
    ∀ e (he : e < 13),
      ((evalShellBlockGen2 blk K_oct m Nt sigNum sigDen)[e]'(by simp [evalShellBlockGen2]; exact he)).mem
        (∑ j ∈ Finset.Ico blk.a blk.b,
          ((f j * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
            (Complex.exp (-(((sigNum : ℝ) / (sigDen : ℝ) : ℝ) : ℂ)) *
              rootOfUnity (8 * K_oct) ^ m) ^ j) := by
  refine ⟨by simp [evalShellBlockGen2], ?_⟩
  intro e he
  simp only [evalShellBlockGen2, List.getElem_map, List.getElem_range]
  set w : ℂ := -(((sigNum : ℝ) / (sigDen : ℝ) : ℝ) : ℂ) +
    (((2 * Real.pi * (m : ℝ) / ((8 * K_oct : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)
  have hexp_pow : ∀ j : ℕ,
      Complex.exp (w * (j : ℂ)) =
        (Complex.exp (-(((sigNum : ℝ) / (sigDen : ℝ) : ℝ) : ℂ)) * rootOfUnity (8 * K_oct) ^ m) ^ j := by
    intro j
    rw [mul_pow, ← Complex.exp_nat_mul, rootOfUnity_pow, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; simp only [w]; push_cast; ring
  have hexp_jc : (CBox2.expNegRoot2 K_oct m blk.jc sigNum sigDen).mem (Complex.exp (w * (blk.jc : ℂ))) := by
    rw [hexp_pow blk.jc]
    exact CBox2.mem_expNegRoot2 hK hden
  have hbasis := mem_evalBasis2 (mem_shellStepBox2 (K_oct := K_oct) (m := m) (W := blk.W) (sigNum := sigNum) hK hden) Nt
  have hlift : ∀ p (hp : p < Nt),
      ((liftMidpointMoments2 blk.jc blk.W e Nt blk.moms)[p]'(by rw [liftMidpointMoments2_length]; exact hp)).mem
        (∑ j ∈ Finset.Ico blk.a blk.b,
          (f j * (trialCellMidpoint j : ℝ) ^ e) * (((j : ℝ) - (blk.jc : ℝ)) / (blk.W : ℝ)) ^ p) := by
    intro p hp
    simp only [liftMidpointMoments2, List.getElem_map, List.getElem_range]
    exact mem_liftMidpointMomentBox2 hW (by omega) hmoms
  -- Bound `∑ |f j * mid^e| ≤ ∑ |f j| ≤ l1Hi / iScale2`
  have hl1_e : ∑ j ∈ Finset.Ico blk.a blk.b, |f j * (trialCellMidpoint j : ℝ) ^ e| ≤
      ((max 0 blk.l1Hi : ℤ) : ℝ) / (iScale2 : ℝ) := by
    have h1 : ∑ j ∈ Finset.Ico blk.a blk.b, |f j * (trialCellMidpoint j : ℝ) ^ e| ≤
        ∑ j ∈ Finset.Ico blk.a blk.b, |f j| := by
      refine Finset.sum_le_sum (fun j hj => ?_)
      rw [abs_mul, abs_pow, abs_of_nonneg (trialCellMidpoint_nonneg j)]
      have hjlt : j < 87234 := lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hb_lt
      have hpow : (trialCellMidpoint j : ℝ) ^ e ≤ 1 :=
        pow_le_one₀ (trialCellMidpoint_nonneg j) (trialCellMidpoint_le_one_of_lt hjlt)
      calc |f j| * (trialCellMidpoint j : ℝ) ^ e ≤ |f j| * 1 :=
            mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
        _ = |f j| := mul_one _
    exact h1.trans (hl1.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right 0 blk.l1Hi) iScale2_pos.le))
  have herr : Real.exp (w.re * (blk.jc : ℝ)) *
      (∑ j ∈ Finset.Ico blk.a blk.b, |f j * (trialCellMidpoint j : ℝ) ^ e|) *
      (‖w * (blk.W : ℂ)‖ ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp ‖w * (blk.W : ℂ)‖) ≤
      (shellBlockErr2 blk.jc blk.W K_oct m Nt sigNum sigDen blk.l1Hi : ℝ) / (iScale2 : ℝ) := by
    set zHi := shellStepNormHi2 K_oct m blk.W sigNum sigDen
    have hz_mem : zHi.mem ‖w * (blk.W : ℂ)‖ :=
      ⟨by simp [zHi, shellStepNormHi2]; exact norm_nonneg _,
       mem_shellStepNormHi2_ge hK hden⟩
    have hexpZ_mem : (IBox2.expSplit2 zHi.hi iScale2).mem (Real.exp ((zHi.hi : ℝ) / (iScale2 : ℝ))) :=
      IBox2.mem_expSplit2 zHi.hi iScale2_int_pos
    have hexpJc : (IBox2.expSplit2 (-(sigNum * (blk.jc : ℤ))) sigDen).mem (Real.exp (w.re * (blk.jc : ℝ))) := by
      have h1 := IBox2.mem_expSplit2 (-(sigNum * (blk.jc : ℤ))) hden
      have heq : ((-(sigNum * (blk.jc : ℤ)) : ℤ) : ℝ) / (sigDen : ℝ) = w.re * (blk.jc : ℝ) := by
        simp only [w, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_im]; push_cast; ring
      rwa [heq] at h1
    have hl1_mem : (⟨0, max 0 blk.l1Hi⟩ : IBox2).mem
        (∑ j ∈ Finset.Ico blk.a blk.b, |f j * (trialCellMidpoint j : ℝ) ^ e|) :=
      ⟨by simp; exact Finset.sum_nonneg (fun _ _ => abs_nonneg _), hl1_e⟩
    have hprod1 := IBox2.mem_mulFast hexpJc hl1_mem
    have hprod2 : (((IBox2.expSplit2 (-(sigNum * (blk.jc : ℤ))) sigDen).mulFast ⟨0, max 0 blk.l1Hi⟩).mulFast
        (((zHi.pow Nt).divNat (Nat.factorial Nt)).mulFast (IBox2.expSplit2 zHi.hi iScale2))).mem
        (Real.exp (w.re * (blk.jc : ℝ)) *
          (∑ j ∈ Finset.Ico blk.a blk.b, |f j * (trialCellMidpoint j : ℝ) ^ e|) *
          (‖w * (blk.W : ℂ)‖ ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp ((zHi.hi : ℝ) / (iScale2 : ℝ)))) :=
      IBox2.mem_mulFast hprod1 (IBox2.mem_mulFast
        (IBox2.mem_divNat (Nat.factorial_pos Nt) (IBox2.mem_pow hz_mem Nt)) hexpZ_mem)
    have hmono : Real.exp (w.re * (blk.jc : ℝ)) *
          (∑ j ∈ Finset.Ico blk.a blk.b, |f j * (trialCellMidpoint j : ℝ) ^ e|) *
          (‖w * (blk.W : ℂ)‖ ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp ‖w * (blk.W : ℂ)‖) ≤
        Real.exp (w.re * (blk.jc : ℝ)) *
          (∑ j ∈ Finset.Ico blk.a blk.b, |f j * (trialCellMidpoint j : ℝ) ^ e|) *
          (‖w * (blk.W : ℂ)‖ ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp ((zHi.hi : ℝ) / (iScale2 : ℝ))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz_mem.2)
        (div_nonneg (pow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)))
        (mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
    have hle := hmono.trans hprod2.2
    unfold shellBlockErr2
    exact hle.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right 0 _) iScale2_pos.le)
  have hblk := mem_evalBlockFromBasis2 hW hdist hexp_jc (evalBasis2_length _ Nt) hbasis
    (by rw [liftMidpointMoments2_length]) hlift herr
  have hsum_eq : ∑ j ∈ Finset.Ico blk.a blk.b,
        ((f j * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) * Complex.exp (w * (j : ℂ)) =
      ∑ j ∈ Finset.Ico blk.a blk.b,
        ((f j * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
          (Complex.exp (-(((sigNum : ℝ) / (sigDen : ℝ) : ℝ) : ℂ)) *
            rootOfUnity (8 * K_oct) ^ m) ^ j :=
    Finset.sum_congr rfl (fun j _ => by rw [hexp_pow j])
  rwa [hsum_eq] at hblk

end ShellBlockGen2

section AbelTail39Check

/-- Computable `IBox2` upper bound for the `d = 39` Abel tail expression in
`inner2_abel_tail_39_sound`. -/
def abelTail39HiBox2 (K_oct K_freq : ℕ) (sigNum sigDen : ℤ) (prefBox cTailBox : IBox2) : IBox2 :=
  let ratio := IBox2.ofRat (8 * (K_oct : ℤ)) (6 * (K_freq : ℤ))
  let factor := (IBox2.ofInt 1).add (IBox2.ofRat (K_freq : ℤ) 38)
  let sumTerm := ((ratio.pow 39).mulFast factor).add (IBox2.ofInt (4 * (K_oct : ℤ)))
  let expHalf := IBox2.expSplit2 (39 * sigNum) (2 * sigDen)
  ((((IBox2.ofInt 2).mulFast prefBox).mulFast cTailBox).mulFast expHalf).mulFast sumTerm

lemma mem_abelTail39HiBox2 {K_oct K_freq : ℕ} (hK1 : 1 ≤ K_freq)
    {sigNum sigDen : ℤ} (hden : 0 < sigDen)
    {prefVal C_tail : ℝ} {prefBox cTailBox : IBox2}
    (hpref : prefBox.mem prefVal) (hct : cTailBox.mem C_tail) :
    (abelTail39HiBox2 K_oct K_freq sigNum sigDen prefBox cTailBox).mem
      (2 * prefVal * C_tail * Real.exp (39 * ((sigNum : ℝ) / (sigDen : ℝ)) / 2) *
        ((((8 * K_oct : ℕ) : ℝ) / (6 * (K_freq : ℝ))) ^ 39 * (1 + (K_freq : ℝ) / 38) +
          ((4 * K_oct : ℕ) : ℝ))) := by
  unfold abelTail39HiBox2
  have h6K : (0 : ℤ) < 6 * (K_freq : ℤ) := by omega
  have hrat : (IBox2.ofRat (8 * (K_oct : ℤ)) (6 * (K_freq : ℤ))).mem
      (((8 * K_oct : ℕ) : ℝ) / (6 * (K_freq : ℝ))) := by
    have h := IBox2.mem_ofRat (8 * (K_oct : ℤ)) h6K
    have heq : ((8 * (K_oct : ℤ) : ℤ) : ℝ) / ((6 * (K_freq : ℤ) : ℤ) : ℝ) =
        ((8 * K_oct : ℕ) : ℝ) / (6 * (K_freq : ℝ)) := by push_cast; ring
    rwa [heq] at h
  have hfac : ((IBox2.ofInt 1).add (IBox2.ofRat (K_freq : ℤ) 38)).mem
      (1 + (K_freq : ℝ) / 38) := by
    have h1 := IBox2.mem_ofInt 1
    have h2 := IBox2.mem_ofRat (K_freq : ℤ) (by decide : (0 : ℤ) < 38)
    simpa using IBox2.mem_add h1 h2
  have hsum : (((IBox2.ofRat (8 * (K_oct : ℤ)) (6 * (K_freq : ℤ))).pow 39).mulFast
      ((IBox2.ofInt 1).add (IBox2.ofRat (K_freq : ℤ) 38))).add (IBox2.ofInt (4 * (K_oct : ℤ))) |>.mem
      ((((8 * K_oct : ℕ) : ℝ) / (6 * (K_freq : ℝ))) ^ 39 * (1 + (K_freq : ℝ) / 38) +
        ((4 * K_oct : ℕ) : ℝ)) := by
    have h3 : (IBox2.ofInt (4 * (K_oct : ℤ))).mem ((4 * K_oct : ℕ) : ℝ) := by
      simpa using IBox2.mem_ofInt (4 * (K_oct : ℤ))
    exact IBox2.mem_add (IBox2.mem_mulFast (IBox2.mem_pow hrat 39) hfac) h3
  have h2den : (0 : ℤ) < 2 * sigDen := by omega
  have hexp : (IBox2.expSplit2 (39 * sigNum) (2 * sigDen)).mem
      (Real.exp (39 * ((sigNum : ℝ) / (sigDen : ℝ)) / 2)) := by
    have h := IBox2.mem_expSplit2 (39 * sigNum) h2den
    have heq : ((39 * sigNum : ℤ) : ℝ) / ((2 * sigDen : ℤ) : ℝ) =
        39 * ((sigNum : ℝ) / (sigDen : ℝ)) / 2 := by push_cast; ring
    rwa [heq] at h
  have h2 : (IBox2.ofInt 2).mem (2 : ℝ) := by simpa using IBox2.mem_ofInt 2
  exact IBox2.mem_mulFast
    (IBox2.mem_mulFast (IBox2.mem_mulFast (IBox2.mem_mulFast h2 hpref) hct) hexp) hsum

lemma abelTail39_le_of_hi {K_oct K_freq : ℕ} (hK1 : 1 ≤ K_freq)
    {sigNum sigDen : ℤ} (hden : 0 < sigDen)
    {prefVal C_tail : ℝ} {prefBox cTailBox : IBox2}
    (hpref : prefBox.mem prefVal) (hct : cTailBox.mem C_tail)
    {hiScaled : ℤ}
    (hhi : (abelTail39HiBox2 K_oct K_freq sigNum sigDen prefBox cTailBox).hi ≤ hiScaled) :
    2 * prefVal * C_tail * Real.exp (39 * ((sigNum : ℝ) / (sigDen : ℝ)) / 2) *
      ((((8 * K_oct : ℕ) : ℝ) / (6 * (K_freq : ℝ))) ^ 39 * (1 + (K_freq : ℝ) / 38) +
        ((4 * K_oct : ℕ) : ℝ)) ≤ (hiScaled : ℝ) / (iScale2 : ℝ) := by
  have hm := (mem_abelTail39HiBox2 (K_oct := K_oct) (sigNum := sigNum) hK1 hden hpref hct).2
  exact hm.trans (div_le_div_of_nonneg_right (by exact_mod_cast hhi) iScale2_pos.le)

end AbelTail39Check

section Kind1CellRowCertifier

private lemma momcert_finset_sum_measure_apply {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (μ : ι → Measure ℝ) (A : Set ℝ) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_apply, ih]

private lemma momcert_measurableSet_coord_cap_zero (c : ℝ) :
    MeasurableSet {x : FiniteMeasure ℝ | (x : Measure ℝ) (Set.Ioi c) = 0} :=
  (measurableSet_singleton 0).preimage
    ((Measure.measurable_coe measurableSet_Ioi).comp measurable_subtype_coe)

private lemma momcert_measurableSet_all_cap_zero {d : ℕ} (c : ℝ) :
    MeasurableSet {X : Fin d → FiniteMeasure ℝ | ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi c) = 0} := by
  have heq : {X : Fin d → FiniteMeasure ℝ | ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi c) = 0} =
      ⋂ l : Fin d, {X : Fin d → FiniteMeasure ℝ | (X l : Measure ℝ) (Set.Ioi c) = 0} := by
    ext X; simp
  rw [heq]
  exact MeasurableSet.iInter (fun l =>
    (momcert_measurableSet_coord_cap_zero c).preimage (measurable_pi_apply l))

private lemma momcert_ioi_zero_of_count_zero {d : ℕ} (X : Fin d → FiniteMeasure ℝ) {q : ℝ}
    (hq : 0 < q) (hN : physicalSourceCountMeasure X (Set.Ioi q) = 0) :
    ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi q) = 0 := by
  intro l
  rw [physicalSourceCountMeasure_eq_sum] at hN
  have hle : unweightedCount (X l) (Set.Ioi q) ≤
      (∑ i : Fin d, unweightedCount (X i)) (Set.Ioi q) := by
    rw [momcert_finset_sum_measure_apply]
    exact Finset.single_le_sum (f := fun i => unweightedCount (X i) (Set.Ioi q))
      (fun _ _ => zero_le) (Finset.mem_univ l)
  have hu0 : unweightedCount (X l) (Set.Ioi q) = 0 := le_antisymm (hle.trans hN.le) zero_le
  unfold unweightedCount at hu0
  rw [withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi] at hu0
  have hsub : Set.Ioi q ∩ Set.Ioi (0 : ℝ) = Set.Ioi q :=
    Set.inter_eq_left.mpr (fun t ht => hq.trans ht)
  rw [hsub] at hu0
  have hae := (lintegral_eq_zero_iff (measurable_id.inv.ennreal_ofReal)).mp hu0
  have h1 : ∀ᵐ t ∂((X l : Measure ℝ).restrict (Set.Ioi q)), t ∉ Set.Ioi q := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with t ht hmem
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal t⁻¹ :=
      ENNReal.ofReal_pos.mpr (inv_pos.mpr (hq.trans hmem))
    exact absurd ht hpos.ne'
  have h2 : ∀ᵐ t ∂((X l : Measure ℝ).restrict (Set.Ioi q)), False := by
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioi] with t ht hmem
    exact ht hmem
  rw [ae_iff] at h2
  simpa [Measure.restrict_apply_univ] using h2

private lemma momcert_count_Ioc_eq_zero_of_all_ioi_zero {d : ℕ} (X : Fin d → FiniteMeasure ℝ)
    {c a b : ℝ} (hc : 0 < c) (hca : c ≤ a)
    (hzero : ∀ l : Fin d, (X l : Measure ℝ) (Set.Ioi c) = 0) :
    physicalSourceCountMeasure X (Set.Ioc a b) = 0 := by
  rw [physicalSourceCountMeasure_eq_sum, momcert_finset_sum_measure_apply]
  refine Finset.sum_eq_zero (fun l _ => ?_)
  have hsub : Set.Ioc a b ⊆ Set.Ioi c := fun x hx => lt_of_le_of_lt hca hx.1
  have hsub0 : Set.Ioc a b ∩ Set.Ioi (0 : ℝ) = Set.Ioc a b :=
    Set.inter_eq_left.mpr (fun x hx => hc.trans (hsub hx))
  unfold unweightedCount
  rw [withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, hsub0]
  have hnull : (X l : Measure ℝ) (Set.Ioc a b) = 0 := measure_mono_null hsub (hzero l)
  rw [Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure]

/-- Polymorphic cell-partitioned `kind = 1` upper bound with `3 * trialMesh / t m` weight. -/
theorem kind1_bin_grid_lintegral_le {d : ℕ} (g : Fin 6) (rLo rHi N : ℕ)
    (t : ℕ → ℝ) (ht_mono : ∀ m, t m ≤ t (m + 1))
    (ht0_pos : 0 < t 0)
    (htN_cap : t N ≤ (trialLargestCap : ℝ))
    (hmu_pos : 0 < ((physicalSourceGroup g).order : ℝ))
    (hr_lo_pos : 0 < (((physicalSourceGroup g).threshold : ℝ) - t N) /
      ((physicalSourceGroup g).order : ℝ))
    (hr_lt_q : (((physicalSourceGroup g).threshold : ℝ) - t 0) /
      ((physicalSourceGroup g).order : ℝ) < t 0)
    (W : (Fin (d + 1) → ℕ) → ℝ) (hW_nn : ∀ idx, 0 ≤ W idx) :
    ∫⁻ X : Fin (d + 1) → FiniteMeasure ℝ,
      ENNReal.ofReal (
        (if (∑ l : Fin (d + 1), trialCellIndex (X l)) ∈ Finset.Icc rLo rHi then (1 : ℝ) else 0) *
        (∫ q : ℝ in Set.Ioc (t 0) (t N),
          (if physicalSourceCountMeasure X (Set.Ioi q) = 0 ∧
              (2 : ℝ) ≤ (physicalSourceCountMeasure X).real
                (Set.Ioc ((((physicalSourceGroup g).threshold : ℝ) - q) /
                  ((physicalSourceGroup g).order : ℝ)) q)
            then (1 : ℝ) else 0) ∂(physicalSourceCountMeasure X)) *
        W (fun l => trialCellIndex (X l)))
      ∂Measure.pi (fun _ : Fin (d + 1) => trialPhysicalMeasure) ≤
    ENNReal.ofReal (∑ m ∈ Finset.range N,
      (3 * (trialMesh : ℝ) / t m) *
        ∑ dq ∈ Finset.Icc ⌊t m / (trialMesh : ℝ)⌋₊ (⌊t (m + 1) / (trialMesh : ℝ)⌋₊ + 1),
          ∑ r ∈ Finset.Icc rLo rHi,
            if dq ≤ r then
              ∑ idx : Fin (d + 1) → Fin (r - dq + 1),
                if (∑ l : Fin (d + 1), (idx l).val) = r - dq then
                  ∑ k : Fin (d + 1),
                    W (fun l => if l = k then (idx l).val + dq else (idx l).val) *
                    ∑ i : Fin (d + 1),
                      ∏ l : Fin (d + 1),
                        if l = i then
                          (trialCellWeight (t (m + 1)) (idx l).val -
                            trialCellWeight ((((physicalSourceGroup g).threshold : ℝ) - t (m + 1)) /
                              ((physicalSourceGroup g).order : ℝ)) (idx l).val)
                        else trialCellWeight (t (m + 1)) (idx l).val
                else 0
            else 0) := by
  have ht_le : ∀ m k, m ≤ k → t m ≤ t k := by
    intro m k hmk
    induction hmk with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (ht_mono _)
  let μpi : Measure (Fin (d + 1) → FiniteMeasure ℝ) :=
    Measure.pi (fun _ : Fin (d + 1) => trialPhysicalMeasure)
  let F : (Fin (d + 1) → FiniteMeasure ℝ) → ℝ≥0∞ := fun X =>
    ENNReal.ofReal (
      (if (∑ l : Fin (d + 1), trialCellIndex (X l)) ∈ Finset.Icc rLo rHi then (1 : ℝ) else 0) *
      (∫ q : ℝ in Set.Ioc (t 0) (t N),
        (if physicalSourceCountMeasure X (Set.Ioi q) = 0 ∧
            (2 : ℝ) ≤ (physicalSourceCountMeasure X).real
              (Set.Ioc ((((physicalSourceGroup g).threshold : ℝ) - q) /
                ((physicalSourceGroup g).order : ℝ)) q)
          then (1 : ℝ) else 0) ∂(physicalSourceCountMeasure X)) *
      W (fun l => trialCellIndex (X l)))
  let G : ℕ → (Fin (d + 1) → FiniteMeasure ℝ) → ℝ≥0∞ := fun m X =>
    ENNReal.ofReal (
      (if (∑ l : Fin (d + 1), trialCellIndex (X l)) ∈ Finset.Icc rLo rHi then (1 : ℝ) else 0) *
      (∫ q : ℝ in Set.Ioc (t m) (t (m + 1)),
        (if physicalSourceCountMeasure X (Set.Ioi q) = 0 ∧
            (2 : ℝ) ≤ (physicalSourceCountMeasure X).real
              (Set.Ioc ((((physicalSourceGroup g).threshold : ℝ) - q) /
                ((physicalSourceGroup g).order : ℝ)) q)
          then (1 : ℝ) else 0) ∂(physicalSourceCountMeasure X)) *
      W (fun l => trialCellIndex (X l)))
  have hpoint : ∀ X : Fin (d + 1) → FiniteMeasure ℝ, F X ≤ ∑ m ∈ Finset.range N, G m X := by
    intro X
    dsimp only [F, G]
    by_cases hfin : ∀ m < N,
        IntegrableOn (fun q : ℝ =>
          if physicalSourceCountMeasure X (Set.Ioi q) = 0 ∧
              (2 : ℝ) ≤ (physicalSourceCountMeasure X).real
                (Set.Ioc ((((physicalSourceGroup g).threshold : ℝ) - q) /
                  ((physicalSourceGroup g).order : ℝ)) q)
            then (1 : ℝ) else 0)
          (Set.Ioc (t m) (t (m + 1))) (physicalSourceCountMeasure X)
    · rw [setIntegral_Ioc_partition t ht_mono N hfin, Finset.mul_sum, Finset.sum_mul]
      exact ENNReal.ofReal_sum_of_nonneg (fun m _ => by
        refine mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) ?_) (hW_nn _)
        exact MeasureTheory.integral_nonneg (fun q => by split_ifs <;> norm_num)) |> le_of_eq
    · have hnot_all : ¬ IntegrableOn (fun q : ℝ =>
          if physicalSourceCountMeasure X (Set.Ioi q) = 0 ∧
              (2 : ℝ) ≤ (physicalSourceCountMeasure X).real
                (Set.Ioc ((((physicalSourceGroup g).threshold : ℝ) - q) /
                  ((physicalSourceGroup g).order : ℝ)) q)
            then (1 : ℝ) else 0)
          (Set.Ioc (t 0) (t N)) (physicalSourceCountMeasure X) := by
        intro hall
        apply hfin
        intro m hm
        exact hall.mono_set (Set.Ioc_subset_Ioc (ht_le 0 m (Nat.zero_le m)) (ht_le (m + 1) N (by omega)))
      rw [MeasureTheory.integral_undef hnot_all, mul_zero, zero_mul, ENNReal.ofReal_zero]
      exact bot_le
  let S : ℕ → Set (Fin (d + 1) → FiniteMeasure ℝ) := fun m =>
    {X | ∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi (t (m + 1))) = 0} ∩
    {X | ∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi (t m)) = 0}ᶜ
  have hS_meas : ∀ m, MeasurableSet (S m) := fun m =>
    (momcert_measurableSet_all_cap_zero (t (m + 1))).inter
      (momcert_measurableSet_all_cap_zero (t m)).compl
  have hS_disj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) S := by
    intro m1 _ m2 _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro X hX1 hX2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hX2.2 (fun l => measure_mono_null (Set.Ioi_subset_Ioi (ht_le (m1 + 1) m2 hlt)) (hX1.1 l))
    · exact hX1.2 (fun l => measure_mono_null (Set.Ioi_subset_Ioi (ht_le (m2 + 1) m1 hlt)) (hX2.1 l))
  have hF_le_ind : ∀ X, F X ≤ (⋃ m ∈ Finset.range N, S m).indicator F X := by
    intro X
    by_cases hmem : X ∈ ⋃ m ∈ Finset.range N, S m
    · simp only [Set.indicator, hmem, ↓reduceIte, le_rfl]
    · simp only [Set.indicator, hmem, ↓reduceIte]
      have hzero : ∫ q : ℝ in Set.Ioc (t 0) (t N),
          (if physicalSourceCountMeasure X (Set.Ioi q) = 0 ∧
              (2 : ℝ) ≤ (physicalSourceCountMeasure X).real
                (Set.Ioc ((((physicalSourceGroup g).threshold : ℝ) - q) /
                  ((physicalSourceGroup g).order : ℝ)) q)
            then (1 : ℝ) else 0) ∂(physicalSourceCountMeasure X) = 0 := by
        by_cases h0 : ∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi (t 0)) = 0
        · have hnull := momcert_count_Ioc_eq_zero_of_all_ioi_zero X (b := t N) ht0_pos le_rfl h0
          rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]
        · have hnot : ∀ k ≤ N, ¬ (∀ l : Fin (d + 1), (X l : Measure ℝ) (Set.Ioi (t k)) = 0) := by
            intro k hk
            induction k with
            | zero => exact h0
            | succ j ih =>
              intro hsucc
              apply hmem
              exact Set.mem_biUnion (Finset.mem_range.mpr (by omega)) ⟨hsucc, ih (by omega)⟩
          have hnotN := hnot N le_rfl
          refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (fun q hq => ?_)
          split_ifs with hqcond
          · exfalso
            apply hnotN
            intro l
            have hq0 := momcert_ioi_zero_of_count_zero X (ht0_pos.trans hq.1) hqcond.1 l
            exact measure_mono_null (Set.Ioi_subset_Ioi hq.2) hq0
          · rfl
      dsimp only [F]
      rw [hzero, mul_zero, zero_mul, ENNReal.ofReal_zero]
  have hstep1 : ∫⁻ X, F X ∂μpi ≤ ∑ m ∈ Finset.range N, ∫⁻ X in S m, F X ∂μpi := by
    calc ∫⁻ X, F X ∂μpi
        ≤ ∫⁻ X, (⋃ m ∈ Finset.range N, S m).indicator F X ∂μpi := lintegral_mono hF_le_ind
      _ = ∫⁻ X in ⋃ m ∈ Finset.range N, S m, F X ∂μpi :=
          lintegral_indicator (Finset.measurableSet_biUnion _ (fun m _ => hS_meas m)) F
      _ = ∑ m ∈ Finset.range N, ∫⁻ X in S m, F X ∂μpi :=
          lintegral_biUnion_finset hS_disj (fun m _ => hS_meas m) F
  have hstep2 : ∑ m ∈ Finset.range N, ∫⁻ X in S m, F X ∂μpi ≤
      ∑ m ∈ Finset.range N, ∫⁻ X, G m X ∂μpi := by
    refine Finset.sum_le_sum (fun m hm => ?_)
    have hFG : ∀ X ∈ S m, F X ≤ G m X := by
      intro X hXm
      refine (hpoint X).trans ?_
      have hsum_eq : ∑ m' ∈ Finset.range N, G m' X = G m X := by
        refine Finset.sum_eq_single m (fun m' hm' hne => ?_) (fun hnot => absurd hm hnot)
        have hzero : ∫ q : ℝ in Set.Ioc (t m') (t (m' + 1)),
            (if physicalSourceCountMeasure X (Set.Ioi q) = 0 ∧
                (2 : ℝ) ≤ (physicalSourceCountMeasure X).real
                  (Set.Ioc ((((physicalSourceGroup g).threshold : ℝ) - q) /
                    ((physicalSourceGroup g).order : ℝ)) q)
              then (1 : ℝ) else 0) ∂(physicalSourceCountMeasure X) = 0 := by
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (fun q hq => ?_)
            split_ifs with hqcond
            · exfalso
              apply hXm.2
              intro l
              have hq_pos : 0 < q := (ht0_pos.trans_le (ht_le 0 m' (Nat.zero_le _))).trans hq.1
              have hq0 := momcert_ioi_zero_of_count_zero X hq_pos hqcond.1 l
              exact measure_mono_null (Set.Ioi_subset_Ioi (hq.2.trans (ht_le (m' + 1) m hlt))) hq0
            · rfl
          · have htm1_pos : 0 < t (m + 1) := ht0_pos.trans_le (ht_le 0 (m + 1) (Nat.zero_le _))
            have hnull := momcert_count_Ioc_eq_zero_of_all_ioi_zero X (b := t (m' + 1)) htm1_pos (ht_le (m + 1) m' hlt) hXm.1
            rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]
        dsimp only [G]
        rw [hzero, mul_zero, zero_mul, ENNReal.ofReal_zero]
      exact le_of_eq hsum_eq
    have hae : ∀ᵐ X ∂(μpi.restrict (S m)), F X ≤ G m X := by
      filter_upwards [ae_restrict_mem (hS_meas m)] with X hXm
      exact hFG X hXm
    exact (lintegral_mono_ae hae).trans (setLIntegral_le_lintegral (S m) (G m))
  refine (hstep1.trans hstep2).trans ?_
  have hterm : ∀ m ∈ Finset.range N,
      ∫⁻ X, G m X ∂μpi ≤
      ENNReal.ofReal ((3 * (trialMesh : ℝ) / t m) *
        ∑ dq ∈ Finset.Icc ⌊t m / (trialMesh : ℝ)⌋₊ (⌊t (m + 1) / (trialMesh : ℝ)⌋₊ + 1),
          ∑ r ∈ Finset.Icc rLo rHi,
            if dq ≤ r then
              ∑ idx : Fin (d + 1) → Fin (r - dq + 1),
                if (∑ l : Fin (d + 1), (idx l).val) = r - dq then
                  ∑ k : Fin (d + 1),
                    W (fun l => if l = k then (idx l).val + dq else (idx l).val) *
                    ∑ i : Fin (d + 1),
                      ∏ l : Fin (d + 1),
                        if l = i then
                          (trialCellWeight (t (m + 1)) (idx l).val -
                            trialCellWeight ((((physicalSourceGroup g).threshold : ℝ) - t (m + 1)) /
                              ((physicalSourceGroup g).order : ℝ)) (idx l).val)
                        else trialCellWeight (t (m + 1)) (idx l).val
                else 0
            else 0) := by
    intro m hm
    rw [Finset.mem_range] at hm
    have htm0 : t 0 ≤ t m := ht_le 0 m (Nat.zero_le m)
    have htmN : t (m + 1) ≤ t N := ht_le (m + 1) N (by omega)
    exact kind1_bin_cell_weight_le (d := d) g rLo rHi
      (ht0_pos.trans_le htm0) (ht_mono m) (htmN.trans htN_cap) hmu_pos
      (hr_lo_pos.trans_le (div_le_div_of_nonneg_right (by linarith) hmu_pos.le))
      ((div_le_div_of_nonneg_right (by linarith) hmu_pos.le).trans_lt (hr_lt_q.trans_le htm0))
      W hW_nn
  refine (Finset.sum_le_sum hterm).trans (le_of_eq (ENNReal.ofReal_sum_of_nonneg ?_).symm)
  intro m hm
  rw [Finset.mem_range] at hm
  have htm_pos : 0 < t m := ht0_pos.trans_le (ht_le 0 m (Nat.zero_le m))
  have htmN : t (m + 1) ≤ t N := ht_le (m + 1) N (by omega)
  have hr_le_t : (((physicalSourceGroup g).threshold : ℝ) - t (m + 1)) /
      ((physicalSourceGroup g).order : ℝ) ≤ t (m + 1) :=
    ((div_le_div_of_nonneg_right (by linarith [ht_le 0 (m + 1) (Nat.zero_le _)]) hmu_pos.le).trans_lt
      (hr_lt_q.trans_le (ht_le 0 (m + 1) (Nat.zero_le _)))).le
  have hr_pos : 0 < (((physicalSourceGroup g).threshold : ℝ) - t (m + 1)) /
      ((physicalSourceGroup g).order : ℝ) :=
    hr_lo_pos.trans_le (div_le_div_of_nonneg_right (by linarith) hmu_pos.le)
  refine mul_nonneg (div_nonneg (mul_nonneg (by norm_num) trialMesh_pos.le) htm_pos.le) ?_
  refine Finset.sum_nonneg (fun dq _ => Finset.sum_nonneg (fun r _ => ?_))
  split_ifs
  · refine Finset.sum_nonneg (fun idx _ => ?_)
    split_ifs
    · refine Finset.sum_nonneg (fun k _ => mul_nonneg (hW_nn _)
        (Finset.sum_nonneg (fun i _ => Finset.prod_nonneg (fun l _ => ?_))))
      split_ifs
      · exact sub_nonneg.mpr (trialCellWeight_mono_c hr_pos hr_le_t (idx l).val)
      · exact trialCellWeight_nonneg (t (m + 1)) (idx l).val
    · exact le_rfl
  · exact le_rfl

/-- Bin-sum reduction of the `kind = 1` `lintegral` (`j = 5`, `g = 2`) across `N_bins` coarse bins
`[t m, t (m + 1)]` with weight `3 * trialMesh / t m` per `dq`. -/
theorem inner2_kind1_cell_lintegral_le_bins (N_bins : ℕ)
    (t : ℕ → ℝ) (ht_mono : ∀ m, t m ≤ t (m + 1))
    (ht0 : t 0 = ((physicalSourceComponentEndpoints 2 5).1 : ℝ))
    (htN : t N_bins = ((physicalSourceComponentEndpoints 2 5).2 : ℝ))
    (hk1 : physicalSourceComponentKind 2 5 = 1)
    (hq_lo : 0 < t 0) (hq_cap : t N_bins ≤ (trialLargestCap : ℝ))
    (hmu_pos : 0 < ((physicalSourceGroup 2).order : ℝ))
    (hr_lo_pos : 0 < (((physicalSourceGroup 2).threshold : ℝ) - t N_bins) /
      ((physicalSourceGroup 2).order : ℝ))
    (hr_lt_q : (((physicalSourceGroup 2).threshold : ℝ) - t 0) /
      ((physicalSourceGroup 2).order : ℝ) < t 0) :
    ∫⁻ Y : Fin 39 → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover 2 5 Y *
        outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2)
      ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure) ≤
    ENNReal.ofReal (∑ m ∈ Finset.range N_bins,
      (3 * (trialMesh : ℝ) / t m) *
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
            else 0) := by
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
    dsimp only
    rw [hk1]
    simp only [one_ne_zero, ↓reduceIte, ← ht0, ← htN]
    set I : ℝ := ∫ q : ℝ in Set.Ioc (t 0) (t N_bins),
      (if physicalSourceCountMeasure Y (Set.Ioi q) = 0 ∧
          (2 : ℝ) ≤ (physicalSourceCountMeasure Y).real
            (Set.Ioc ((((physicalSourceGroup 2).threshold : ℝ) - q) /
              ((physicalSourceGroup 2).order : ℝ)) q)
        then (1 : ℝ) else 0) ∂(physicalSourceCountMeasure Y)
    have hint_nn : 0 ≤ I :=
      MeasureTheory.integral_nonneg (fun _ => by split_ifs; exact zero_le_one; exact le_rfl)
    by_cases hr : (∑ l : Fin 39, trialCellIndex (Y l)) ∈ Finset.Icc (84931 : ℕ) 87233
    · simp only [hr, ↓reduceIte, one_mul]
      split_ifs
      · have hmask : physicalSourceRadialMask 2 5 39 (∑ l : Fin 39, trialCellIndex (Y l)) ≤ 1 :=
          physicalSourceRadialMask_le_one 2 5 39 _
        have h1 : physicalSourceRadialMask 2 5 39 (∑ l : Fin 39, trialCellIndex (Y l)) * I ≤ 1 * I :=
          mul_le_mul_of_nonneg_right hmask hint_nn
        rw [one_mul] at h1
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      · rw [zero_mul]
        exact mul_nonneg hint_nn (sq_nonneg _)
    · simp only [hr, ↓reduceIte, zero_mul]
      split_ifs
      · rw [inner2_mask_eq_zero_outside 5 _ hr, zero_mul, zero_mul]
      · rw [zero_mul]
  exact (lintegral_mono hcover_le).trans
    (kind1_bin_grid_lintegral_le (d := 38) 2 84931 87233 N_bins t ht_mono hq_lo hq_cap
      hmu_pos hr_lo_pos hr_lt_q (fun idx => outerShellPrefix 2 idx ^ 2) (fun _ => sq_nonneg _))

theorem certify_inner2_kind1_cell_row (target K_oct K_freq Nt N_bins : ℕ)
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
      (3 * (trialMesh : ℝ) / t m) *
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
    (hPSD : ∀ r ∈ Finset.Icc 84931 87233, ∀ n < 87234,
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
  have hlint_sum := inner2_kind1_cell_lintegral_le_bins N_bins t ht_mono ht0 htN hk1 hq_lo hq_cap hmu_pos hr_lo_pos hr_lt_q
  refine hlint_sum.trans (ENNReal.ofReal_le_ofReal (hS_bound.trans ?_))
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

end Kind1CellRowCertifier


section ScaledWrappers

/-- `10^78`-split variant of `abelTail39HiBox2` where `cTailBox78` encloses `10^78 * C_tail`
and `ratio` is divided by `100` (`100^39 = 10^78`), preventing `iScale2` underflow on tiny tails. -/
def abelTail39HiBox2Scaled (K_oct K_freq : ℕ) (sigNum sigDen : ℤ)
    (prefBox cTailBox78 : IBox2) : IBox2 :=
  let ratio := IBox2.ofRat (8 * (K_oct : ℤ)) (600 * (K_freq : ℤ))
  let factor := (IBox2.ofInt 1).add (IBox2.ofRat (K_freq : ℤ) 38)
  let sumTerm := ((ratio.pow 39).mulFast factor).add (IBox2.ofRat (4 * (K_oct : ℤ)) ((10 : ℤ) ^ 78))
  let expHalf := IBox2.expSplit2 (39 * sigNum) (2 * sigDen)
  ((((IBox2.ofInt 2).mulFast prefBox).mulFast cTailBox78).mulFast expHalf).mulFast sumTerm

lemma abelTail39_le_of_hi_scaled {K_oct K_freq : ℕ} (hK1 : 1 ≤ K_freq)
    {sigNum sigDen : ℤ} (hden : 0 < sigDen)
    {prefVal C_tail : ℝ} {prefBox cTailBox78 : IBox2}
    (hpref : prefBox.mem prefVal) (hct : cTailBox78.mem ((10 : ℝ) ^ 78 * C_tail))
    {hiScaled : ℤ}
    (hhi : (abelTail39HiBox2Scaled K_oct K_freq sigNum sigDen prefBox cTailBox78).hi ≤ hiScaled) :
    2 * prefVal * C_tail * Real.exp (39 * ((sigNum : ℝ) / (sigDen : ℝ)) / 2) *
      ((((8 * K_oct : ℕ) : ℝ) / (6 * (K_freq : ℝ))) ^ 39 * (1 + (K_freq : ℝ) / 38) +
        ((4 * K_oct : ℕ) : ℝ)) ≤ (hiScaled : ℝ) / (iScale2 : ℝ) := by
  have h600K : (0 : ℤ) < 600 * (K_freq : ℤ) := by omega
  have hrat : (IBox2.ofRat (8 * (K_oct : ℤ)) (600 * (K_freq : ℤ))).mem
      (((8 * K_oct : ℕ) : ℝ) / (600 * (K_freq : ℝ))) := by
    have h := IBox2.mem_ofRat (8 * (K_oct : ℤ)) h600K
    have heq : ((8 * (K_oct : ℤ) : ℤ) : ℝ) / ((600 * (K_freq : ℤ) : ℤ) : ℝ) =
        ((8 * K_oct : ℕ) : ℝ) / (600 * (K_freq : ℝ)) := by push_cast; ring
    rwa [heq] at h
  have hfac : ((IBox2.ofInt 1).add (IBox2.ofRat (K_freq : ℤ) 38)).mem
      (1 + (K_freq : ℝ) / 38) := by
    simpa using IBox2.mem_add (IBox2.mem_ofInt 1) (IBox2.mem_ofRat (K_freq : ℤ) (by decide : (0 : ℤ) < 38))
  have h10_78 : (0 : ℤ) < (10 : ℤ) ^ 78 := by positivity
  have hterm2 : (IBox2.ofRat (4 * (K_oct : ℤ)) ((10 : ℤ) ^ 78)).mem
      (((4 * K_oct : ℕ) : ℝ) / (10 : ℝ) ^ 78) := by
    have h := IBox2.mem_ofRat (4 * (K_oct : ℤ)) h10_78
    have heq : ((4 * (K_oct : ℤ) : ℤ) : ℝ) / (((10 : ℤ) ^ 78 : ℤ) : ℝ) =
        ((4 * K_oct : ℕ) : ℝ) / (10 : ℝ) ^ 78 := by push_cast; ring
    rwa [heq] at h
  have hsum := IBox2.mem_add (IBox2.mem_mulFast (IBox2.mem_pow hrat 39) hfac) hterm2
  have h2den : (0 : ℤ) < 2 * sigDen := by omega
  have hexp : (IBox2.expSplit2 (39 * sigNum) (2 * sigDen)).mem
      (Real.exp (39 * ((sigNum : ℝ) / (sigDen : ℝ)) / 2)) := by
    have h := IBox2.mem_expSplit2 (39 * sigNum) h2den
    have heq : ((39 * sigNum : ℤ) : ℝ) / ((2 * sigDen : ℤ) : ℝ) =
        39 * ((sigNum : ℝ) / (sigDen : ℝ)) / 2 := by push_cast; ring
    rwa [heq] at h
  have h2 : (IBox2.ofInt 2).mem (2 : ℝ) := by simpa using IBox2.mem_ofInt 2
  have hmem := IBox2.mem_mulFast
    (IBox2.mem_mulFast (IBox2.mem_mulFast (IBox2.mem_mulFast h2 hpref) hct) hexp) hsum
  have hval_eq : 2 * prefVal * ((10 : ℝ) ^ 78 * C_tail) *
        Real.exp (39 * ((sigNum : ℝ) / (sigDen : ℝ)) / 2) *
        ((((8 * K_oct : ℕ) : ℝ) / (600 * (K_freq : ℝ))) ^ 39 * (1 + (K_freq : ℝ) / 38) +
          ((4 * K_oct : ℕ) : ℝ) / (10 : ℝ) ^ 78) =
      2 * prefVal * C_tail * Real.exp (39 * ((sigNum : ℝ) / (sigDen : ℝ)) / 2) *
        ((((8 * K_oct : ℕ) : ℝ) / (6 * (K_freq : ℝ))) ^ 39 * (1 + (K_freq : ℝ) / 38) +
          ((4 * K_oct : ℕ) : ℝ)) := by
    have hK0 : (K_freq : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv : ((8 * K_oct : ℕ) : ℝ) / (600 * (K_freq : ℝ)) =
        (((8 * K_oct : ℕ) : ℝ) / (6 * (K_freq : ℝ))) / 100 := by field_simp; ring
    rw [hdiv, div_pow]
    have h100 : (100 : ℝ) ^ 39 = (10 : ℝ) ^ 78 := by norm_num
    rw [h100]
    have h10ne : (10 : ℝ) ^ 78 ≠ 0 := by positivity
    field_simp
  rw [hval_eq] at hmem
  exact hmem.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hhi) iScale2_pos.le)

/-- Power-of-10 scaled wrapper around `inner2_quad_dft_of_blocks`: scales `S` by `10 ^ E_G`
and `prefVal` by `10 ^ E_P` so `IBox2` (`iScale2 = 10^20`) never underflows on tiny densities. -/
theorem inner2_quad_dft_of_blocks_scaled {K_oct K_freq Nt D target E_G E_P : ℕ}
    (hK_oct : 0 < K_oct) (hK1 : 1 ≤ K_freq) (hKH : K_freq ≤ 4 * K_oct)
    (h87233_M : 87233 < 8 * K_oct) (h87233_D : 87233 < D) (hNt : 1 ≤ Nt)
    (σ : ℝ) (R_wt : ℕ → ℝ) (hR_nn : ∀ r ∈ Finset.Icc 84931 87233, 0 ≤ R_wt r)
    {sigRadNum sigRadDen : ℤ} (hden : 0 < sigRadDen) (hsig_nn : 0 ≤ sigRadNum)
    {prefVal : ℝ} (hpref_nn : 0 ≤ prefVal) {prefBox : IBox2}
    (hpref : prefBox.mem ((10 : ℝ) ^ E_P * prefVal))
    (hR_eq : ∀ r ∈ Finset.Icc 84931 87233,
      R_wt r * Real.exp (σ * (r : ℝ)) =
        prefVal * Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)))
    (S : Fin 11 → Fin 11 → ℕ → ℝ)
    (hPSD : ∀ r ∈ Finset.Icc 84931 87233, ∀ n < D,
      0 ≤ ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (trialKernel012 s₁ r / (10000000000 : ℝ)) *
        (trialKernel012 s₂ r / (10000000000 : ℝ)) * S s₁ s₂ n)
    {freqG : List (ℕ × List (List CBox2))}
    (hfreq_ms : freqG.map Prod.fst = List.range K_freq)
    (hG : ∀ entry ∈ freqG, ∀ s₁ s₂ : Fin 11,
      (cmatGet2 entry.2 s₁ s₂).mem
        (genPoly D (fun n => (10 : ℝ) ^ E_G * S s₁ s₂ n)
          (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ entry.1)))
    {blkHi : List ℤ} (hblkHi_len : blkHi.length = 13)
    (hblks : ∀ i (hi : i < 13),
      (evalInner2RadBlockQuad2 (inner2RBlks.getD i inner2RadBlkDef) K_oct Nt
        sigRadNum sigRadDen freqG).hi ≤ blkHi[i]'(by omega))
    {hiScaled : ℤ}
    (hhi : 2 * ∑ m ∈ Finset.Ico K_freq (4 * K_oct),
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            ((((10 : ℝ) ^ E_P * prefVal) * Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) *
          genPoly D (fun n => (10 : ℝ) ^ E_G * S s₁ s₂ n)
            (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m)‖ +
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            ((((10 : ℝ) ^ E_P * prefVal) * Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ (4 * K_oct)) *
          genPoly D (fun n => (10 : ℝ) ^ E_G * S s₁ s₂ n)
            (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ (4 * K_oct))‖ ≤
        (hiScaled : ℝ) / (iScale2 : ℝ))
    (hfinal :
      let loBox := prefBox.mulFast ⟨0, max 0 blkHi.sum⟩
      (loBox.hi + hiScaled) * 40 * (10 : ℤ) ^ 22 ≤
        (target : ℤ) * 23685317815 * (8 * (K_oct : ℤ)) * (10 : ℤ) ^ (E_G + E_P)) :
    ∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
      R_wt r *
        ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (trialKernel012 s₁ r / (10000000000 : ℝ)) *
          (trialKernel012 s₂ r / (10000000000 : ℝ)) * S s₁ s₂ r ≤
      ((target : ℝ) * 23685317815) / (40 * (10 : ℝ) ^ 42) := by
  have h10G_pos : (0 : ℝ) < (10 : ℝ) ^ E_G := by positivity
  have h10P_pos : (0 : ℝ) < (10 : ℝ) ^ E_P := by positivity
  have h10GP_pos : (0 : ℝ) < (10 : ℝ) ^ (E_G + E_P) := by positivity
  have hPSD' : ∀ r ∈ Finset.Icc 84931 87233, ∀ n < D,
      0 ≤ ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (trialKernel012 s₁ r / (10000000000 : ℝ)) *
        (trialKernel012 s₂ r / (10000000000 : ℝ)) * ((10 : ℝ) ^ E_G * S s₁ s₂ n) := by
    intro r hr n hn
    have hpull : ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (trialKernel012 s₁ r / (10000000000 : ℝ)) *
          (trialKernel012 s₂ r / (10000000000 : ℝ)) * ((10 : ℝ) ^ E_G * S s₁ s₂ n) =
        (10 : ℝ) ^ E_G * ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (trialKernel012 s₁ r / (10000000000 : ℝ)) *
          (trialKernel012 s₂ r / (10000000000 : ℝ)) * S s₁ s₂ n := by
      simp_rw [Finset.mul_sum]; congr 1; ext s₁; congr 1; ext s₂; ring
    rw [hpull]; exact mul_nonneg h10G_pos.le (hPSD r hr n hn)
  have hfinal' :
      let loBox := prefBox.mulFast ⟨0, max 0 blkHi.sum⟩
      (loBox.hi + hiScaled) * 40 * (10 : ℤ) ^ 22 ≤
        ((target * 10 ^ (E_G + E_P) : ℕ) : ℤ) * 23685317815 * (8 * (K_oct : ℤ)) := by
    have hrhs : ((target * 10 ^ (E_G + E_P) : ℕ) : ℤ) * 23685317815 * (8 * (K_oct : ℤ)) =
        (target : ℤ) * 23685317815 * (8 * (K_oct : ℤ)) * (10 : ℤ) ^ (E_G + E_P) := by
      push_cast; ring
    rw [hrhs]; exact hfinal
  have hmain := inner2_quad_dft_of_blocks (K_oct := K_oct) (K_freq := K_freq) (Nt := Nt)
    (D := D) (target := target * 10 ^ (E_G + E_P)) hK_oct hK1 hKH h87233_M h87233_D hNt
    σ (fun r => (10 : ℝ) ^ E_P * R_wt r)
    (fun r hr => mul_nonneg h10P_pos.le (hR_nn r hr))
    hden hsig_nn (mul_nonneg h10P_pos.le hpref_nn) hpref
    (fun r hr => by rw [mul_assoc, hR_eq r hr]; ring)
    (fun s₁ s₂ n => (10 : ℝ) ^ E_G * S s₁ s₂ n)
    hPSD' hfreq_ms hG hblkHi_len hblks hhi hfinal'
  have hlhs_eq : ∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
        ((10 : ℝ) ^ E_P * R_wt r) *
          ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
            (trialKernel012 s₁ r / (10000000000 : ℝ)) *
            (trialKernel012 s₂ r / (10000000000 : ℝ)) * ((10 : ℝ) ^ E_G * S s₁ s₂ r) =
      (10 : ℝ) ^ (E_G + E_P) * ∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
        R_wt r *
          ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
            (trialKernel012 s₁ r / (10000000000 : ℝ)) *
            (trialKernel012 s₂ r / (10000000000 : ℝ)) * S s₁ s₂ r := by
    rw [pow_add, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₂ _ => by ring))
  have hrhs_eq : (((target * 10 ^ (E_G + E_P) : ℕ) : ℝ) * 23685317815) / (40 * (10 : ℝ) ^ 42) =
      (10 : ℝ) ^ (E_G + E_P) * (((target : ℝ) * 23685317815) / (40 * (10 : ℝ) ^ 42)) := by
    push_cast; ring
  rw [hlhs_eq, hrhs_eq] at hmain
  exact le_of_mul_le_mul_left hmain h10GP_pos

end ScaledWrappers

end PrimeGap186
