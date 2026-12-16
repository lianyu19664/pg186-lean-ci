import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHMomentsEngine
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2ScaledCert
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2VolterraCheck

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set

namespace PrimeGap186

section PolyOps2

/-- Pointwise addition of two `IBox2` coefficient lists. -/
def polyAdd2 : List IBox2 → List IBox2 → List IBox2
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => x.add y :: polyAdd2 xs ys

/-- Pointwise subtraction of two `IBox2` coefficient lists. -/
def polySub2 : List IBox2 → List IBox2 → List IBox2
  | [], ys => ys.map IBox2.neg
  | xs, [] => xs
  | x :: xs, y :: ys => x.sub y :: polySub2 xs ys

/-- Scalar multiplication of an `IBox2` coefficient list. -/
def polyScale2 (s : IBox2) (xs : List IBox2) : List IBox2 :=
  xs.map (fun c => s.mulFast c)

/-- Pointwise addition of real coefficient lists. -/
def polyAddR : List ℝ → List ℝ → List ℝ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAddR xs ys

/-- Pointwise subtraction of real coefficient lists. -/
def polySubR : List ℝ → List ℝ → List ℝ
  | [], ys => ys.map Neg.neg
  | xs, [] => xs
  | x :: xs, y :: ys => (x - y) :: polySubR xs ys

/-- Scalar multiplication of a real coefficient list. -/
def polyScaleR (s : ℝ) (xs : List ℝ) : List ℝ :=
  xs.map (fun c => s * c)

lemma evalPoly_polyAddR (xs ys : List ℝ) (u : ℝ) :
    evalPoly (polyAddR xs ys) u = evalPoly xs u + evalPoly ys u := by
  induction xs generalizing ys with
  | nil => simp [polyAddR, evalPoly]
  | cons x xs ih =>
      cases ys with
      | nil => simp [polyAddR, evalPoly]
      | cons y ys => simp only [polyAddR, evalPoly, ih]; ring

lemma evalPoly_polySubR (xs ys : List ℝ) (u : ℝ) :
    evalPoly (polySubR xs ys) u = evalPoly xs u - evalPoly ys u := by
  induction xs generalizing ys with
  | nil =>
      induction ys with
      | nil => simp [polySubR, evalPoly]
      | cons y ys ih => simp only [polySubR, List.map, evalPoly] at ih ⊢; rw [ih]; ring
  | cons x xs ih =>
      cases ys with
      | nil => simp [polySubR, evalPoly]
      | cons y ys => simp only [polySubR, evalPoly, ih]; ring

lemma evalPoly_polyScaleR (s : ℝ) (xs : List ℝ) (u : ℝ) :
    evalPoly (polyScaleR s xs) u = s * evalPoly xs u := by
  induction xs with
  | nil => simp [polyScaleR, evalPoly]
  | cons x xs ih => simp only [polyScaleR, List.map, evalPoly] at ih ⊢; rw [ih]; ring

lemma mem_polyAdd2 {xsB ysB : List IBox2} {xs ys : List ℝ}
    (hx : PolyMem2 xsB xs) (hy : PolyMem2 ysB ys) :
    PolyMem2 (polyAdd2 xsB ysB) (polyAddR xs ys) := by
  induction xsB generalizing xs ysB ys with
  | nil =>
      cases xs with
      | nil => simpa [polyAdd2, polyAddR] using hy
      | cons _ _ => exact False.elim hx
  | cons b bs ih =>
      cases xs with
      | nil => exact False.elim hx
      | cons c cs =>
          cases ysB with
          | nil =>
              cases ys with
              | nil => exact ⟨hx.1, hx.2⟩
              | cons _ _ => exact False.elim hy
          | cons d ds =>
              cases ys with
              | nil => exact False.elim hy
              | cons e es => exact ⟨IBox2.mem_add hx.1 hy.1, ih hx.2 hy.2⟩

lemma mem_polySub2 {xsB ysB : List IBox2} {xs ys : List ℝ}
    (hx : PolyMem2 xsB xs) (hy : PolyMem2 ysB ys) :
    PolyMem2 (polySub2 xsB ysB) (polySubR xs ys) := by
  induction xsB generalizing xs ysB ys with
  | nil =>
      cases xs with
      | nil =>
          induction ysB generalizing ys with
          | nil =>
              cases ys with
              | nil => trivial
              | cons _ _ => exact False.elim hy
          | cons d ds ih2 =>
              cases ys with
              | nil => exact False.elim hy
              | cons e es => exact ⟨IBox2.mem_neg hy.1, ih2 hy.2⟩
      | cons _ _ => exact False.elim hx
  | cons b bs ih =>
      cases xs with
      | nil => exact False.elim hx
      | cons c cs =>
          cases ysB with
          | nil =>
              cases ys with
              | nil => exact ⟨hx.1, hx.2⟩
              | cons _ _ => exact False.elim hy
          | cons d ds =>
              cases ys with
              | nil => exact False.elim hy
              | cons e es => exact ⟨IBox2.mem_sub hx.1 hy.1, ih hx.2 hy.2⟩

lemma mem_polyScale2 {s : ℝ} {sB : IBox2} (hs : sB.mem s)
    {xsB : List IBox2} {xs : List ℝ} (hx : PolyMem2 xsB xs) :
    PolyMem2 (polyScale2 sB xsB) (polyScaleR s xs) := by
  induction xsB generalizing xs with
  | nil =>
      cases xs with
      | nil => trivial
      | cons _ _ => exact False.elim hx
  | cons b bs ih =>
      cases xs with
      | nil => exact False.elim hx
      | cons c cs => exact ⟨IBox2.mem_mulFast hs hx.1, ih hx.2⟩

/-- Backwards recurrence solving `β * d_k + (k + 1) * d_{k+1} = c_k` for `exp(β * u)` antiderivative.
Takes `βInv` enclosing `1 / β` and a reversed coefficient list (highest degree first) via `polyExpAntideriv2`. -/
def polyExpAntiderivRev2 (βInv : IBox2) : ℕ → List IBox2 → IBox2 → List IBox2
  | _, [], _ => []
  | deg, c :: rest, dNext =>
      let rhs := c.sub ((IBox2.ofInt ((deg + 1 : ℕ) : ℤ)).mulFast dNext)
      let dCur := rhs.mulFast βInv
      dCur :: polyExpAntiderivRev2 βInv (deg - 1) rest dCur

def polyExpAntideriv2 (βInv : IBox2) (cs : List IBox2) : List IBox2 :=
  match cs with
  | [] => []
  | _ => (polyExpAntiderivRev2 βInv (cs.length - 1) cs.reverse (IBox2.ofInt 0)).reverse

/-- Real exact exponential antiderivative `P` solving `β * P(u) + P'(u) = evalPoly cs u`. -/
noncomputable def polyExpAntiderivR (β : ℝ) : List ℝ → List ℝ
  | [] => []
  | [c] => [c / β]
  | c :: cs =>
      let ds := polyExpAntiderivR β cs
      let d1 : ℝ := match ds with | [] => 0 | d :: _ => d
      ((c - d1) / β) :: ds

/-- Exact polynomial derivative recurrence for `exp(β * u) * evalPoly (polyExpAntiderivR β cs) u`:
when `P(u) = ∑ d_k u^k` satisfies `β * P(u) + P'(u) = Q(u)`, `d/du (exp(β * u) * P(u)) = exp(β * u) * Q(u)`. -/
lemma hasDerivAt_exp_mul_evalPoly {β : ℝ} (ds cs : List ℝ)
    (hrec : ∀ u : ℝ, β * evalPoly ds u + evalPoly (polyDeriv ds) u = evalPoly cs u) (u : ℝ) :
    HasDerivAt (fun t => Real.exp (β * t) * evalPoly ds t)
      (Real.exp (β * u) * evalPoly cs u) u := by
  have hexp : HasDerivAt (fun t => Real.exp (β * t)) (Real.exp (β * u) * β) u := by
    have h1 : HasDerivAt (fun t => β * t) β u := by
      simpa using (hasDerivAt_id u).const_mul β
    exact h1.exp
  have hpoly : HasDerivAt (fun t => evalPoly ds t) (evalPoly (polyDeriv ds) u) u :=
    hasDerivAt_evalPoly ds u
  have hmul := hexp.mul hpoly
  have heq : Real.exp (β * u) * β * evalPoly ds u + Real.exp (β * u) * evalPoly (polyDeriv ds) u =
      Real.exp (β * u) * evalPoly cs u := by
    rw [← hrec u]; ring
  rwa [heq] at hmul

/-- Exact closed-form integral of `exp(β * u) * evalPoly cs u` via `hasDerivAt_exp_mul_evalPoly`. -/
lemma integral_exp_mul_evalPoly {β a b : ℝ} (ds cs : List ℝ)
    (hrec : ∀ u : ℝ, β * evalPoly ds u + evalPoly (polyDeriv ds) u = evalPoly cs u) :
    ∫ u in a..b, Real.exp (β * u) * evalPoly cs u =
      Real.exp (β * b) * evalPoly ds b - Real.exp (β * a) * evalPoly ds a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hasDerivAt_exp_mul_evalPoly ds cs hrec u) ?_
  have hcont : Continuous (fun u => Real.exp (β * u) * evalPoly cs u) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_iff_continuousAt.mpr fun u => (hasDerivAt_evalPoly cs u).continuousAt)
  exact hcont.intervalIntegrable a b

end PolyOps2

section FTCEnclosure2

/-- Fundamental Theorem of Calculus enclosure on a single interval `[a, b]`:
if `f` and `Q` have derivatives `f'` and `Q'` on `[a, b]` with `|f'(t) - Q'(t)| ≤ ε`
and `|f(a) - Q(a)| ≤ δ₀`, then `|f(x) - Q(x)| ≤ δ₀ + (x - a) * ε` for all `x ∈ [a, b]`. -/
theorem ftc_interval_enclosure {a b δ₀ ε : ℝ} (hab : a ≤ b) (hε : 0 ≤ ε)
    {f Q f' Q' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x)
    (hQ : ∀ x ∈ Set.uIcc a b, HasDerivAt Q (Q' x) x)
    (hf'_int : IntervalIntegrable f' MeasureTheory.volume a b)
    (hQ'_int : IntervalIntegrable Q' MeasureTheory.volume a b)
    (hinit : |f a - Q a| ≤ δ₀)
    (hres : ∀ x ∈ Set.Icc a b, |f' x - Q' x| ≤ ε) :
    ∀ x ∈ Set.Icc a b, |f x - Q x| ≤ δ₀ + (x - a) * ε := by
  intro x hx
  have hax : a ≤ x := hx.1
  have hxb : x ≤ b := hx.2
  have hsub : Set.uIcc a x ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le hax, Set.uIcc_of_le hab]
    exact Set.Icc_subset_Icc_right hxb
  have hderiv : ∀ t ∈ Set.uIcc a x, HasDerivAt (fun y => f y - Q y) (f' t - Q' t) t :=
    fun t ht => (hf t (hsub ht)).sub (hQ t (hsub ht))
  have hint : IntervalIntegrable (fun t => f' t - Q' t) MeasureTheory.volume a x :=
    (hf'_int.sub hQ'_int).mono_set hsub
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hdiff : f x - Q x = (f a - Q a) + ∫ t in a..x, (f' t - Q' t) := by linarith
  rw [hdiff]
  have hnorm : |∫ t in a..x, (f' t - Q' t)| ≤ ε * |x - a| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := x) (C := ε)
        (f := fun t => f' t - Q' t) (fun t ht => by
          rw [Set.uIoc_of_le hax] at ht
          simpa [Real.norm_eq_abs] using hres t ⟨ht.1.le, ht.2.trans hxb⟩)
  rw [abs_of_nonneg (sub_nonneg.mpr hax)] at hnorm
  calc |(f a - Q a) + ∫ t in a..x, (f' t - Q' t)|
      ≤ |f a - Q a| + |∫ t in a..x, (f' t - Q' t)| := abs_add_le _ _
    _ ≤ δ₀ + ε * (x - a) := add_le_add hinit hnorm
    _ = δ₀ + (x - a) * ε := by ring

end FTCEnclosure2

section ContractionAndPrefChecks

/-- Computable `IBox2` checker for the Volterra contraction bound
`((1 - exp(-(θ + dL) * a)) / (θ + dL) + (exp(-dL * a) - exp(-dL * c)) / dL) / X ≤ q`. -/
def checkVolterraContraction2_ibox (aNum aDen cNum cDen θ dLNum dLDen XNum XDen qNum qDen : ℤ) : Bool :=
  let tdNum := θ * dLDen + dLNum
  let e1 := IBox2.expSplit2 (-(tdNum * aNum)) (dLDen * aDen)
  let t1 := ((IBox2.ofInt 1).sub e1).mulFast (IBox2.ofRat dLDen tdNum)
  let e2a := IBox2.expSplit2 (-(dLNum * aNum)) (dLDen * aDen)
  let e2c := IBox2.expSplit2 (-(dLNum * cNum)) (dLDen * cDen)
  let t2 := (e2a.sub e2c).mulFast (IBox2.ofRat dLDen dLNum)
  let lhs := (t1.add t2).mulFast (IBox2.ofRat XDen XNum)
  let qBox := IBox2.ofRat qNum qDen
  decide (lhs.hi ≤ qBox.lo)

/-- Soundness of `checkVolterraContraction2_ibox`. -/
theorem checkVolterraContraction2_ibox_ibox_sound {aNum aDen cNum cDen θ dLNum dLDen XNum XDen qNum qDen : ℤ}
    (haDen : 0 < aDen) (hcDen : 0 < cDen) (hdLDen : 0 < dLDen)
    (hdLNum : 0 < dLNum) (hθ : 0 ≤ θ) (hXNum : 0 < XNum) (hXDen : 0 < XDen) (hqDen : 0 < qDen)
    (hok : checkVolterraContraction2_ibox aNum aDen cNum cDen θ dLNum dLDen XNum XDen qNum qDen = true) :
    ((1 - Real.exp (-((θ : ℝ) + (dLNum : ℝ) / (dLDen : ℝ)) * ((aNum : ℝ) / (aDen : ℝ)))) /
        ((θ : ℝ) + (dLNum : ℝ) / (dLDen : ℝ)) +
      (Real.exp (-((dLNum : ℝ) / (dLDen : ℝ)) * ((aNum : ℝ) / (aDen : ℝ))) -
        Real.exp (-((dLNum : ℝ) / (dLDen : ℝ)) * ((cNum : ℝ) / (cDen : ℝ)))) /
        ((dLNum : ℝ) / (dLDen : ℝ))) /
      ((XNum : ℝ) / (XDen : ℝ)) ≤ (qNum : ℝ) / (qDen : ℝ) := by
  unfold checkVolterraContraction2_ibox at hok
  simp only [decide_eq_true_eq] at hok
  set tdNum : ℤ := θ * dLDen + dLNum
  have htdPos : 0 < tdNum := by nlinarith
  have hdLa : 0 < dLDen * aDen := mul_pos hdLDen haDen
  have hdLc : 0 < dLDen * cDen := mul_pos hdLDen hcDen
  have he1 : (IBox2.expSplit2 (-(tdNum * aNum)) (dLDen * aDen)).mem
      (Real.exp (-((θ : ℝ) + (dLNum : ℝ) / (dLDen : ℝ)) * ((aNum : ℝ) / (aDen : ℝ)))) := by
    have h := IBox2.mem_expSplit2 (-(tdNum * aNum)) hdLa
    have heq : ((-(tdNum * aNum) : ℤ) : ℝ) / ((dLDen * aDen : ℤ) : ℝ) =
        -((θ : ℝ) + (dLNum : ℝ) / (dLDen : ℝ)) * ((aNum : ℝ) / (aDen : ℝ)) := by
      simp only [tdNum]; push_cast
      have h1 : (dLDen : ℝ) ≠ 0 := by exact_mod_cast hdLDen.ne'
      have h2 : (aDen : ℝ) ≠ 0 := by exact_mod_cast haDen.ne'
      field_simp [h1, h2]
    rwa [heq] at h
  have hinv_td : (IBox2.ofRat dLDen tdNum).mem (1 / ((θ : ℝ) + (dLNum : ℝ) / (dLDen : ℝ))) := by
    have h := IBox2.mem_ofRat dLDen htdPos
    have heq : (dLDen : ℝ) / (tdNum : ℝ) = 1 / ((θ : ℝ) + (dLNum : ℝ) / (dLDen : ℝ)) := by
      simp only [tdNum]; push_cast
      have h1 : (dLDen : ℝ) ≠ 0 := by exact_mod_cast hdLDen.ne'
      have h2 : (θ : ℝ) * (dLDen : ℝ) + (dLNum : ℝ) ≠ 0 := by exact_mod_cast htdPos.ne'
      field_simp [h1, h2]
    rwa [heq] at h
  have ht1 := IBox2.mem_mulFast (IBox2.mem_sub (by simpa using IBox2.mem_ofInt 1) he1) hinv_td
  have he2a : (IBox2.expSplit2 (-(dLNum * aNum)) (dLDen * aDen)).mem
      (Real.exp (-((dLNum : ℝ) / (dLDen : ℝ)) * ((aNum : ℝ) / (aDen : ℝ)))) := by
    have h := IBox2.mem_expSplit2 (-(dLNum * aNum)) hdLa
    have heq : ((-(dLNum * aNum) : ℤ) : ℝ) / ((dLDen * aDen : ℤ) : ℝ) =
        -((dLNum : ℝ) / (dLDen : ℝ)) * ((aNum : ℝ) / (aDen : ℝ)) := by
      push_cast
      have h1 : (dLDen : ℝ) ≠ 0 := by exact_mod_cast hdLDen.ne'
      have h2 : (aDen : ℝ) ≠ 0 := by exact_mod_cast haDen.ne'
      field_simp [h1, h2]
    rwa [heq] at h
  have he2c : (IBox2.expSplit2 (-(dLNum * cNum)) (dLDen * cDen)).mem
      (Real.exp (-((dLNum : ℝ) / (dLDen : ℝ)) * ((cNum : ℝ) / (cDen : ℝ)))) := by
    have h := IBox2.mem_expSplit2 (-(dLNum * cNum)) hdLc
    have heq : ((-(dLNum * cNum) : ℤ) : ℝ) / ((dLDen * cDen : ℤ) : ℝ) =
        -((dLNum : ℝ) / (dLDen : ℝ)) * ((cNum : ℝ) / (cDen : ℝ)) := by
      push_cast
      have h1 : (dLDen : ℝ) ≠ 0 := by exact_mod_cast hdLDen.ne'
      have h2 : (cDen : ℝ) ≠ 0 := by exact_mod_cast hcDen.ne'
      field_simp [h1, h2]
    rwa [heq] at h
  have hinv_dL : (IBox2.ofRat dLDen dLNum).mem (1 / ((dLNum : ℝ) / (dLDen : ℝ))) := by
    have h := IBox2.mem_ofRat dLDen hdLNum
    have heq : (dLDen : ℝ) / (dLNum : ℝ) = 1 / ((dLNum : ℝ) / (dLDen : ℝ)) := by
      have h1 : (dLDen : ℝ) ≠ 0 := by exact_mod_cast hdLDen.ne'
      have h2 : (dLNum : ℝ) ≠ 0 := by exact_mod_cast hdLNum.ne'
      field_simp [h1, h2]
    rwa [heq] at h
  have ht2 := IBox2.mem_mulFast (IBox2.mem_sub he2a he2c) hinv_dL
  have hinv_X : (IBox2.ofRat XDen XNum).mem (1 / ((XNum : ℝ) / (XDen : ℝ))) := by
    have h := IBox2.mem_ofRat XDen hXNum
    have heq : (XDen : ℝ) / (XNum : ℝ) = 1 / ((XNum : ℝ) / (XDen : ℝ)) := by
      have h1 : (XDen : ℝ) ≠ 0 := by exact_mod_cast hXDen.ne'
      have h2 : (XNum : ℝ) ≠ 0 := by exact_mod_cast hXNum.ne'
      field_simp [h1, h2]
    rwa [heq] at h
  have hlhs := IBox2.mem_mulFast (IBox2.mem_add ht1 ht2) hinv_X
  have hq := IBox2.mem_ofRat qNum hqDen
  have hle : (((1 - Real.exp (-((θ : ℝ) + (dLNum : ℝ) / (dLDen : ℝ)) * ((aNum : ℝ) / (aDen : ℝ)))) *
        (1 / ((θ : ℝ) + (dLNum : ℝ) / (dLDen : ℝ))) +
      (Real.exp (-((dLNum : ℝ) / (dLDen : ℝ)) * ((aNum : ℝ) / (aDen : ℝ))) -
        Real.exp (-((dLNum : ℝ) / (dLDen : ℝ)) * ((cNum : ℝ) / (cDen : ℝ)))) *
        (1 / ((dLNum : ℝ) / (dLDen : ℝ)))) *
      (1 / ((XNum : ℝ) / (XDen : ℝ)))) ≤ (qNum : ℝ) / (qDen : ℝ) :=
    hlhs.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hok) iScale2_pos.le).trans hq.1)
  simpa [div_eq_mul_inv] using hle

/-- Computable `IBox2` checker for the scaled `kind = 0` prefactor enclosure
`prefBox.mem (10^E_P * exp(θ * (b - thr)) / cNorm)`, using the underflow-free factorization
`10^E_P * exp(x) = (10 * exp(-23/10))^E_P * exp(x + (23/10) * E_P)`. -/
def checkKind0PrefBox2 (E_P : ℕ) (θ bNum bDen thrNum thrDen : ℤ) (prefBox : IBox2) : Bool :=
  let diffNum := bNum * thrDen - thrNum * bDen
  let diffDen := bDen * thrDen
  let remNum := 10 * θ * diffNum + 23 * (E_P : ℤ) * diffDen
  let remDen := 10 * diffDen
  let base10 := (IBox2.ofInt 10).mulFast (IBox2.expSplit2 (-23) 10)
  let invC := IBox2.ofRat 10000000000000000 212181325411832
  let prod := (invC.mulFast (base10.pow E_P)).mulFast (IBox2.expSplit2 remNum remDen)
  checkBoxSub prod prefBox

/-- Soundness of `checkKind0PrefBox2`. -/
theorem checkKind0PrefBox2_sound {E_P : ℕ} {θ bNum bDen thrNum thrDen : ℤ} {prefBox : IBox2}
    (hbDen : 0 < bDen) (hthrDen : 0 < thrDen)
    (hok : checkKind0PrefBox2 E_P θ bNum bDen thrNum thrDen prefBox = true) :
    prefBox.mem ((10 : ℝ) ^ E_P *
      (Real.exp ((θ : ℝ) * ((bNum : ℝ) / (bDen : ℝ) - (thrNum : ℝ) / (thrDen : ℝ))) /
        (cNorm : ℝ))) := by
  unfold checkKind0PrefBox2 at hok
  dsimp only at hok
  have hden : 0 < bDen * thrDen := mul_pos hbDen hthrDen
  have h10den : 0 < 10 * (bDen * thrDen) := by omega
  have hbase : ((IBox2.ofInt 10).mulFast (IBox2.expSplit2 (-23) 10)).mem
      ((10 : ℝ) * Real.exp (-(23 : ℝ) / 10)) := by
    have h1 : (IBox2.ofInt 10).mem (10 : ℝ) := by simpa using IBox2.mem_ofInt 10
    have h2 : (IBox2.expSplit2 (-23) 10).mem (Real.exp (-(23 : ℝ) / 10)) := by
      simpa using IBox2.mem_expSplit2 (-23) (by decide : (0 : ℤ) < 10)
    exact IBox2.mem_mulFast h1 h2
  have hpow := IBox2.mem_pow hbase E_P
  have hinvC : (IBox2.ofRat 10000000000000000 212181325411832).mem (1 / (cNorm : ℝ)) := by
    have h := IBox2.mem_ofRat 10000000000000000 (by decide : (0 : ℤ) < 212181325411832)
    have hcNorm : (cNorm : ℝ) = (212181325411832 : ℝ) / (10000000000000000 : ℝ) := by
      unfold cNorm; push_cast; norm_num
    have heq : (10000000000000000 : ℝ) / (212181325411832 : ℝ) = 1 / (cNorm : ℝ) := by
      rw [hcNorm]; field_simp
    push_cast at h
    rwa [heq] at h
  have hrem : (IBox2.expSplit2 (10 * θ * (bNum * thrDen - thrNum * bDen) +
        23 * (E_P : ℤ) * (bDen * thrDen)) (10 * (bDen * thrDen))).mem
      (Real.exp ((θ : ℝ) * ((bNum : ℝ) / (bDen : ℝ) - (thrNum : ℝ) / (thrDen : ℝ)) +
        (23 : ℝ) / 10 * (E_P : ℝ))) := by
    have h := IBox2.mem_expSplit2 (10 * θ * (bNum * thrDen - thrNum * bDen) +
        23 * (E_P : ℤ) * (bDen * thrDen)) h10den
    have heq : ((10 * θ * (bNum * thrDen - thrNum * bDen) +
          23 * (E_P : ℤ) * (bDen * thrDen) : ℤ) : ℝ) / ((10 * (bDen * thrDen) : ℤ) : ℝ) =
        (θ : ℝ) * ((bNum : ℝ) / (bDen : ℝ) - (thrNum : ℝ) / (thrDen : ℝ)) +
          (23 : ℝ) / 10 * (E_P : ℝ) := by
      push_cast
      have h1 : (bDen : ℝ) ≠ 0 := by exact_mod_cast hbDen.ne'
      have h2 : (thrDen : ℝ) ≠ 0 := by exact_mod_cast hthrDen.ne'
      field_simp [h1, h2]
    rwa [heq] at h
  have hmul := IBox2.mem_mulFast (IBox2.mem_mulFast hinvC hpow) hrem
  have heq : 1 / (cNorm : ℝ) * ((10 : ℝ) * Real.exp (-(23 : ℝ) / 10)) ^ E_P *
        Real.exp ((θ : ℝ) * ((bNum : ℝ) / (bDen : ℝ) - (thrNum : ℝ) / (thrDen : ℝ)) +
          (23 : ℝ) / 10 * (E_P : ℝ)) =
      (10 : ℝ) ^ E_P *
        (Real.exp ((θ : ℝ) * ((bNum : ℝ) / (bDen : ℝ) - (thrNum : ℝ) / (thrDen : ℝ))) / (cNorm : ℝ)) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have hexp_comb : Real.exp ((E_P : ℝ) * (-(23 : ℝ) / 10)) *
          Real.exp ((θ : ℝ) * ((bNum : ℝ) / (bDen : ℝ) - (thrNum : ℝ) / (thrDen : ℝ)) +
            (23 : ℝ) / 10 * (E_P : ℝ)) =
        Real.exp ((θ : ℝ) * ((bNum : ℝ) / (bDen : ℝ) - (thrNum : ℝ) / (thrDen : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    calc 1 / (cNorm : ℝ) * ((10 : ℝ) ^ E_P * Real.exp ((E_P : ℝ) * (-(23 : ℝ) / 10))) *
          Real.exp ((θ : ℝ) * ((bNum : ℝ) / (bDen : ℝ) - (thrNum : ℝ) / (thrDen : ℝ)) +
            (23 : ℝ) / 10 * (E_P : ℝ))
        = (10 : ℝ) ^ E_P * (1 / (cNorm : ℝ)) *
          (Real.exp ((E_P : ℝ) * (-(23 : ℝ) / 10)) *
            Real.exp ((θ : ℝ) * ((bNum : ℝ) / (bDen : ℝ) - (thrNum : ℝ) / (thrDen : ℝ)) +
              (23 : ℝ) / 10 * (E_P : ℝ))) := by ring
      _ = (10 : ℝ) ^ E_P * (1 / (cNorm : ℝ)) *
          Real.exp ((θ : ℝ) * ((bNum : ℝ) / (bDen : ℝ) - (thrNum : ℝ) / (thrDen : ℝ))) := by
            rw [hexp_comb]
      _ = _ := by ring
  rw [heq] at hmul
  exact mem_of_checkBoxSub hok hmul

/-- Computable `IBox2` checker for the unscaled prefactor `1 / cNorm` (`j = 5, 6`). -/
def checkInvCNormBox2 (prefBox : IBox2) : Bool :=
  checkBoxSub (IBox2.ofRat 10000000000000000 212181325411832) prefBox

theorem checkInvCNormBox2_sound {prefBox : IBox2} (hok : checkInvCNormBox2 prefBox = true) :
    prefBox.mem (1 / (cNorm : ℝ)) := by
  unfold checkInvCNormBox2 at hok
  have h := IBox2.mem_ofRat 10000000000000000 (by decide : (0 : ℤ) < 212181325411832)
  have hcNorm : (cNorm : ℝ) = (212181325411832 : ℝ) / (10000000000000000 : ℝ) := by
    unfold cNorm; push_cast; norm_num
  have heq : (10000000000000000 : ℝ) / (212181325411832 : ℝ) = 1 / (cNorm : ℝ) := by
    rw [hcNorm]; field_simp
  push_cast at h
  rw [heq] at h
  exact mem_of_checkBoxSub hok h

end ContractionAndPrefChecks

end PrimeGap186
