import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsVolterraCert

open scoped BigOperators ENNReal NNReal
open Real MeasureTheory Set

namespace PrimeGap186

section ExactPiecewiseIntegrals

/-- Exact antiderivative of `(y - x₀)^k` on `[p, q]`. -/
lemma integral_sub_pow_Ioc (x₀ p q : ℝ) (hpq : p ≤ q) (k : ℕ) :
    ∫ y in Set.Ioc p q, (y - x₀) ^ k =
      ((q - x₀) ^ (k + 1) - (p - x₀) ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) := by
  rw [← intervalIntegral.integral_of_le hpq]
  have hderiv : ∀ y ∈ Set.uIcc p q,
      HasDerivAt (fun t : ℝ => (t - x₀) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) ((y - x₀) ^ k) y := by
    intro y _
    have h1 : HasDerivAt (fun t : ℝ => t - x₀) 1 y := (hasDerivAt_id y).sub_const x₀
    have h2 : HasDerivAt (fun t : ℝ => (t - x₀) ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * (y - x₀) ^ k * 1) y :=
      h1.pow (k + 1)
    have h3 := h2.div_const ((k + 1 : ℕ) : ℝ)
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    simpa [mul_one, mul_div_cancel_left₀ _ hne] using h3
  have hint : IntervalIntegrable (fun y : ℝ => (y - x₀) ^ k) volume p q :=
    ((continuous_id.sub continuous_const).pow k).intervalIntegrable p q
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Closed-form antiderivative of `exp(-θ * y) * (y - x₀)^k` for `θ ≠ 0`:
`expPolyAntideriv θ x₀ k y = -exp(-θ * y) * ∑ r ∈ range (k + 1), (k! / (k - r)!) / θ^(r + 1) * (y - x₀)^(k - r)`. -/
noncomputable def expPolyAntideriv (θ x₀ : ℝ) : ℕ → ℝ → ℝ
  | 0, y => -(Real.exp (-θ * y) / θ)
  | k + 1, y => -(Real.exp (-θ * y) * (y - x₀) ^ (k + 1) / θ) +
      (((k + 1 : ℕ) : ℝ) / θ) * expPolyAntideriv θ x₀ k y

lemma hasDerivAt_expPolyAntideriv {θ : ℝ} (hθ : θ ≠ 0) (x₀ : ℝ) :
    ∀ (k : ℕ) (y : ℝ),
      HasDerivAt (expPolyAntideriv θ x₀ k) (Real.exp (-θ * y) * (y - x₀) ^ k) y
  | 0, y => by
      have h1 : HasDerivAt (fun t : ℝ => -θ * t) (-θ) y := by
        simpa using (hasDerivAt_id y).const_mul (-θ)
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-θ * t)) (Real.exp (-θ * y) * (-θ)) y :=
        (Real.hasDerivAt_exp (-θ * y)).comp y h1
      have h3 := (h2.div_const θ).neg
      have heq : -(Real.exp (-θ * y) * -θ / θ) = Real.exp (-θ * y) * (y - x₀) ^ 0 := by
        field_simp [hθ]
      simpa [expPolyAntideriv, heq] using h3
  | k + 1, y => by
      have h1 : HasDerivAt (fun t : ℝ => -θ * t) (-θ) y := by
        simpa using (hasDerivAt_id y).const_mul (-θ)
      have hexp : HasDerivAt (fun t : ℝ => Real.exp (-θ * t)) (Real.exp (-θ * y) * (-θ)) y :=
        (Real.hasDerivAt_exp (-θ * y)).comp y h1
      have hpow : HasDerivAt (fun t : ℝ => (t - x₀) ^ (k + 1))
          (((k + 1 : ℕ) : ℝ) * (y - x₀) ^ k * 1) y :=
        ((hasDerivAt_id y).sub_const x₀).pow (k + 1)
      have hprod := ((hexp.mul hpow).div_const θ).neg
      have hih := (hasDerivAt_expPolyAntideriv hθ x₀ k y).const_mul (((k + 1 : ℕ) : ℝ) / θ)
      have hsum := hprod.add hih
      have heq : -((Real.exp (-θ * y) * -θ * (y - x₀) ^ (k + 1) +
            Real.exp (-θ * y) * (((k + 1 : ℕ) : ℝ) * (y - x₀) ^ k * 1)) / θ) +
          ((k + 1 : ℕ) : ℝ) / θ * (Real.exp (-θ * y) * (y - x₀) ^ k) =
          Real.exp (-θ * y) * (y - x₀) ^ (k + 1) := by
        field_simp [hθ]
        ring
      simpa [expPolyAntideriv, heq] using hsum

/-- Exact closed-form integral of `exp(-θ * y) * (y - x₀)^k` on `Ioc p q` for `θ ≠ 0`. -/
lemma integral_exp_neg_mul_sub_pow_Ioc {θ : ℝ} (hθ : θ ≠ 0) (x₀ p q : ℝ) (hpq : p ≤ q) (k : ℕ) :
    ∫ y in Set.Ioc p q, Real.exp (-θ * y) * (y - x₀) ^ k =
      expPolyAntideriv θ x₀ k q - expPolyAntideriv θ x₀ k p := by
  rw [← intervalIntegral.integral_of_le hpq]
  have hint : IntervalIntegrable (fun y : ℝ => Real.exp (-θ * y) * (y - x₀) ^ k) volume p q :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_id.sub continuous_const).pow k)).intervalIntegrable p q
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => hasDerivAt_expPolyAntideriv hθ x₀ k y) hint

/-- Change-of-variables identity rewriting the Poisson-jump integral in `volterraOp` in terms of
`y = x - u`: `∫ u in Ioc a c, exp(θ * u) * P (x - u) = exp(θ * x) * ∫ y in Ioc (x - c) (x - a), exp(-θ * y) * P y`. -/
lemma integral_volterra_jump_eq_sub {a c θ x : ℝ} (hac : a ≤ c) (P : ℝ → ℝ) :
    ∫ u in Set.Ioc a c, Real.exp (θ * u) * P (x - u) =
      Real.exp (θ * x) * ∫ y in Set.Ioc (x - c) (x - a), Real.exp (-θ * y) * P y := by
  rw [← intervalIntegral.integral_of_le hac, ← intervalIntegral.integral_of_le (by linarith : x - c ≤ x - a)]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (f := fun y : ℝ => Real.exp (θ * (x - y)) * P y) (a := a) (b := c) x
  have hsub : ∀ u : ℝ, Real.exp (θ * (x - (x - u))) * P (x - u) = Real.exp (θ * u) * P (x - u) := by
    intro u; congr 2; ring
  simp_rw [hsub] at hcomp
  rw [hcomp]
  have hpull : ∀ y : ℝ, Real.exp (θ * (x - y)) * P y =
      Real.exp (θ * x) * (Real.exp (-θ * y) * P y) := by
    intro y
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  simp_rw [hpull]
  exact intervalIntegral.integral_const_mul _ _

/-- Computable `IBox2` evaluator for `expPolyAntideriv θ x₀ k y`, given `IBox2` enclosures
`expNegB` of `exp(-θ * y)`, `dxB` of `y - x₀`, and `invThB` of `1 / θ`. -/
def evalExpPolyAntideriv2 (expNegB dxB invThB : IBox2) : ℕ → IBox2
  | 0 => (expNegB.mulFast invThB).neg
  | k + 1 =>
      let t1 := ((expNegB.mulFast (dxB.pow (k + 1))).mulFast invThB).neg
      let t2 := ((IBox2.ofInt (k + 1 : ℤ)).mulFast invThB).mulFast
        (evalExpPolyAntideriv2 expNegB dxB invThB k)
      t1.add t2

lemma mem_evalExpPolyAntideriv2 {θ x₀ y : ℝ} {expNegB dxB invThB : IBox2}
    (hexp : expNegB.mem (Real.exp (-θ * y)))
    (hdx : dxB.mem (y - x₀))
    (hinv : invThB.mem (1 / θ)) :
    ∀ k : ℕ, (evalExpPolyAntideriv2 expNegB dxB invThB k).mem (expPolyAntideriv θ x₀ k y)
  | 0 => by
      unfold evalExpPolyAntideriv2 expPolyAntideriv
      have h1 := IBox2.mem_neg (IBox2.mem_mulFast hexp hinv)
      have heq : -(Real.exp (-θ * y) * (1 / θ)) = -(Real.exp (-θ * y) / θ) := by ring
      rwa [heq] at h1
  | k + 1 => by
      unfold evalExpPolyAntideriv2 expPolyAntideriv
      have hp := IBox2.mem_pow hdx (k + 1)
      have h1 := IBox2.mem_neg (IBox2.mem_mulFast (IBox2.mem_mulFast hexp hp) hinv)
      have heq1 : -(Real.exp (-θ * y) * (y - x₀) ^ (k + 1) * (1 / θ)) =
          -(Real.exp (-θ * y) * (y - x₀) ^ (k + 1) / θ) := by ring
      rw [heq1] at h1
      have hc : (IBox2.ofInt (k + 1 : ℤ)).mem (((k + 1 : ℕ) : ℝ)) := by
        simpa using IBox2.mem_ofInt (k + 1 : ℤ)
      have hih := mem_evalExpPolyAntideriv2 hexp hdx hinv k
      have h2 := IBox2.mem_mulFast (IBox2.mem_mulFast hc hinv) hih
      have heq2 : ((k + 1 : ℕ) : ℝ) * (1 / θ) * expPolyAntideriv θ x₀ k y =
          ((k + 1 : ℕ) : ℝ) / θ * expPolyAntideriv θ x₀ k y := by ring
      rw [heq2] at h2
      exact IBox2.mem_add h1 h2

end ExactPiecewiseIntegrals

section ContractionFactorCheck

/-- Computable `IBox2` check for the contraction constant `q < 1` in `volterra_contraction_enclosure`:
verifies `((1 - exp(-L * a)) / L + (exp((θ - L) * a) - exp((θ - L) * c)) / (L - θ)) / a ≤ q`. -/
def checkVolterraContraction2 (expNegLa expThLa expThLc invL invLTh invA qB : IBox2) : Bool :=
  let t1 := ((IBox2.ofInt 1).sub expNegLa).mulFast invL
  let t2 := (expThLa.sub expThLc).mulFast invLTh
  let tot := (t1.add t2).mulFast invA
  decide (tot.hi ≤ qB.lo)

lemma checkVolterraContraction2_sound {a c θ L q : ℝ}
    {expNegLa expThLa expThLc invL invLTh invA qB : IBox2}
    (h1 : expNegLa.mem (Real.exp (-L * a)))
    (h2 : expThLa.mem (Real.exp ((θ - L) * a)))
    (h3 : expThLc.mem (Real.exp ((θ - L) * c)))
    (hL : invL.mem (1 / L))
    (hLTh : invLTh.mem (1 / (L - θ)))
    (ha : invA.mem (1 / a))
    (hq : qB.mem q)
    (hchk : checkVolterraContraction2 expNegLa expThLa expThLc invL invLTh invA qB = true) :
    ((1 - Real.exp (-L * a)) / L +
      (Real.exp ((θ - L) * a) - Real.exp ((θ - L) * c)) / (L - θ)) / a ≤ q := by
  unfold checkVolterraContraction2 at hchk
  rw [decide_eq_true_eq] at hchk
  have ht1 := IBox2.mem_mulFast (IBox2.mem_sub (IBox2.mem_ofInt 1) h1) hL
  have ht2 := IBox2.mem_mulFast (IBox2.mem_sub h2 h3) hLTh
  have htot := IBox2.mem_mulFast (IBox2.mem_add ht1 ht2) ha
  have hval : ((1 - Real.exp (-L * a)) * (1 / L) +
      (Real.exp ((θ - L) * a) - Real.exp ((θ - L) * c)) * (1 / (L - θ))) * (1 / a) =
      ((1 - Real.exp (-L * a)) / L +
        (Real.exp ((θ - L) * a) - Real.exp ((θ - L) * c)) / (L - θ)) / a := by
    ring
  rw [← hval]
  have hscale : (0 : ℝ) < (iScale2 : ℝ) := by unfold iScale2; norm_num
  have hhi : ((1 - Real.exp (-L * a)) * (1 / L) +
      (Real.exp ((θ - L) * a) - Real.exp ((θ - L) * c)) * (1 / (L - θ))) * (1 / a) ≤
      ((((((IBox2.ofInt 1).sub expNegLa).mulFast invL).add
        ((expThLa.sub expThLc).mulFast invLTh)).mulFast invA).hi : ℝ) / (iScale2 : ℝ) := htot.2
  have hcmp : ((((((IBox2.ofInt 1).sub expNegLa).mulFast invL).add
      ((expThLa.sub expThLc).mulFast invLTh)).mulFast invA).hi : ℝ) / (iScale2 : ℝ) ≤
      (qB.lo : ℝ) / (iScale2 : ℝ) := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast hchk) hscale.le
  exact hhi.trans (hcmp.trans hq.1)

end ContractionFactorCheck

end PrimeGap186
