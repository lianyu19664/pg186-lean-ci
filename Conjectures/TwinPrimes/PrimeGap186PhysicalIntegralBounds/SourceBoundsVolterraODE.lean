import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsDFTQuad
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJKernelEngine

open scoped BigOperators ENNReal NNReal
open Real MeasureTheory Set

namespace PrimeGap186

section ScaledVolterraODEIdentity

/-- Exact 1st-order ODE integration identity for the sliding exponential integral
`I₁(x) = ∫ y in Ioc (x - a) x, exp(-θ * (x - y)) * Q(y)` on `[p₀, p₁]`:
whenever `Q` is continuous on `[p₀, p₁]` and on `[p₀ - a, p₁ - a]` (with `0 < a`),
for every `x ∈ [p₀, p₁]`:
`I₁(x) = exp(-θ * (x - p₀)) * I₁(p₀) + ∫ t in p₀..x, exp(-θ * (x - t)) * (Q t - exp(-θ * a) * Q (t - a))`. -/
theorem integral_sliding_exp_ode {a θ p₀ p₁ : ℝ} (ha : 0 < a) (hp : p₀ ≤ p₁)
    (Q : ℝ → ℝ)
    (hQ_int : IntervalIntegrable (fun y => Real.exp (θ * y) * Q y) volume (p₀ - a) p₁)
    (hQ_cont1 : ContinuousOn Q (Set.Icc p₀ p₁))
    (hQ_cont2 : ContinuousOn (fun t => Q (t - a)) (Set.Icc p₀ p₁))
    {x : ℝ} (hx0 : p₀ ≤ x) (hx1 : x ≤ p₁) :
    (∫ y in Set.Ioc (x - a) x, Real.exp (-θ * (x - y)) * Q y) =
      Real.exp (-θ * (x - p₀)) * (∫ y in Set.Ioc (p₀ - a) p₀, Real.exp (-θ * (p₀ - y)) * Q y) +
        ∫ t in p₀..x, Real.exp (-θ * (x - t)) * (Q t - Real.exp (-θ * a) * Q (t - a)) := by
  have hpull : ∀ u : ℝ,
      (∫ y in Set.Ioc (u - a) u, Real.exp (-θ * (u - y)) * Q y) =
        Real.exp (-θ * u) * (∫ y in (u - a)..u, Real.exp (θ * y) * Q y) := by
    intro u
    rw [← intervalIntegral.integral_of_le (by linarith : u - a ≤ u), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun y _ => ?_)
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hpull x, hpull p₀]
  have hsplit : (∫ y in (x - a)..x, Real.exp (θ * y) * Q y) -
      (∫ y in (p₀ - a)..p₀, Real.exp (θ * y) * Q y) =
      (∫ t in p₀..x, Real.exp (θ * t) * Q t) -
      (∫ t in (p₀ - a)..(x - a), Real.exp (θ * t) * Q t) := by
    have h1 : IntervalIntegrable (fun y => Real.exp (θ * y) * Q y) volume (p₀ - a) p₀ :=
      hQ_int.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hp⟩)))
    have h2 : IntervalIntegrable (fun y => Real.exp (θ * y) * Q y) volume p₀ x :=
      hQ_int.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hp⟩))
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hx1⟩)))
    have h3 : IntervalIntegrable (fun y => Real.exp (θ * y) * Q y) volume (p₀ - a) (x - a) :=
      hQ_int.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
    have h4 : IntervalIntegrable (fun y => Real.exp (θ * y) * Q y) volume (x - a) x :=
      hQ_int.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hx1⟩)))
    have hA := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hB := intervalIntegral.integral_add_adjacent_intervals h3 h4
    linarith
  have hshift : (∫ t in (p₀ - a)..(x - a), Real.exp (θ * t) * Q t) =
      ∫ t in p₀..x, Real.exp (θ * t) * (Real.exp (-θ * a) * Q (t - a)) := by
    have hcomp := intervalIntegral.integral_comp_sub_right
      (f := fun y => Real.exp (θ * y) * Q y) (a := p₀) (b := x) a
    rw [← hcomp]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hdiff_int : (∫ y in (x - a)..x, Real.exp (θ * y) * Q y) =
      (∫ y in (p₀ - a)..p₀, Real.exp (θ * y) * Q y) +
      ∫ t in p₀..x, Real.exp (θ * t) * (Q t - Real.exp (-θ * a) * Q (t - a)) := by
    have hi1 : IntervalIntegrable (fun t => Real.exp (θ * t) * Q t) volume p₀ x := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hx0]
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (hQ_cont1.mono (Set.Icc_subset_Icc_right hx1))
    have hi2 : IntervalIntegrable (fun t => Real.exp (θ * t) * (Real.exp (-θ * a) * Q (t - a))) volume p₀ x := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hx0]
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (continuousOn_const.mul (hQ_cont2.mono (Set.Icc_subset_Icc_right hx1)))
    have hsub_int : (∫ t in p₀..x, Real.exp (θ * t) * Q t) -
        (∫ t in p₀..x, Real.exp (θ * t) * (Real.exp (-θ * a) * Q (t - a))) =
        ∫ t in p₀..x, Real.exp (θ * t) * (Q t - Real.exp (-θ * a) * Q (t - a)) := by
      rw [← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr (fun t _ => by ring)
    linarith [hsplit, hshift, hsub_int]
  rw [hdiff_int, mul_add]
  congr 1
  · rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring

/-- Exact sliding-window identity for the unweighted integral
`I₂(x) = ∫ y in Ioc (x - c) (x - a), Q(y)` on `[p₀, p₁]`:
`I₂(x) = I₂(p₀) + ∫ t in p₀..x, (Q (t - a) - Q (t - c))`. -/
theorem integral_sliding_unweighted_ode {a c p₀ p₁ : ℝ} (hac : a ≤ c) (hp : p₀ ≤ p₁)
    (Q : ℝ → ℝ)
    (hQ_int : IntervalIntegrable Q volume (p₀ - c) (p₁ - a))
    (hQ_contA : ContinuousOn (fun t => Q (t - a)) (Set.Icc p₀ p₁))
    (hQ_contC : ContinuousOn (fun t => Q (t - c)) (Set.Icc p₀ p₁))
    {x : ℝ} (hx0 : p₀ ≤ x) (hx1 : x ≤ p₁) :
    (∫ y in Set.Ioc (x - c) (x - a), Q y) =
      (∫ y in Set.Ioc (p₀ - c) (p₀ - a), Q y) +
        ∫ t in p₀..x, (Q (t - a) - Q (t - c)) := by
  rw [← intervalIntegral.integral_of_le (by linarith : x - c ≤ x - a),
      ← intervalIntegral.integral_of_le (by linarith : p₀ - c ≤ p₀ - a)]
  have h1 : IntervalIntegrable Q volume (p₀ - c) (p₀ - a) :=
    hQ_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
  have h2 : IntervalIntegrable Q volume (p₀ - a) (x - a) :=
    hQ_int.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
  have h3 : IntervalIntegrable Q volume (p₀ - c) (x - c) :=
    hQ_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
  have h4 : IntervalIntegrable Q volume (x - c) (x - a) :=
    hQ_int.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
  have hA := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hB := intervalIntegral.integral_add_adjacent_intervals h3 h4
  have hsA := intervalIntegral.integral_comp_sub_right (f := Q) (a := p₀) (b := x) a
  have hsC := intervalIntegral.integral_comp_sub_right (f := Q) (a := p₀) (b := x) c
  have hiA : IntervalIntegrable (fun t => Q (t - a)) volume p₀ x :=
    (hQ_contA.mono (by rw [Set.uIcc_of_le hx0]; exact Set.Icc_subset_Icc_right hx1)).intervalIntegrable
  have hiC : IntervalIntegrable (fun t => Q (t - c)) volume p₀ x :=
    (hQ_contC.mono (by rw [Set.uIcc_of_le hx0]; exact Set.Icc_subset_Icc_right hx1)).intervalIntegrable
  rw [intervalIntegral.integral_sub hiA hiC, hsA, hsC]
  linarith

/-- Change of variables from `t ∈ [p₀, x]` (`p₀ = xc - hw`, `x = xc + hw * u`) to `v ∈ [-1, u]`. -/
lemma integral_piece_affine_sub {xc hw u : ℝ} (hhw : 0 < hw) (f : ℝ → ℝ) :
    ∫ t in (xc - hw)..(xc + hw * u), f t = hw * ∫ v in (-1 : ℝ)..u, f (xc + hw * v) := by
  have hcomp := intervalIntegral.integral_comp_mul_add (f := f) (a := (-1 : ℝ)) (b := u)
    (c := hw) (d := xc) hhw.ne'
  have h1 : hw * (-1 : ℝ) + xc = xc - hw := by ring
  have h2 : hw * u + xc = xc + hw * u := by ring
  rw [h1, h2] at hcomp
  have hrew : (fun v => f (hw * v + xc)) = (fun v => f (xc + hw * v)) := by
    funext v; congr 1; ring
  rw [hrew] at hcomp
  rw [hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hhw.ne', one_mul]

/-- Polynomial Taylor enclosure of `I₁(xc + hw * u)` on `u ∈ [-1, 1]` when `0 < α = θ * hw ≤ 1`,
given polynomial `R_poly` approximating `Q(xc + hw*v) - exp(-θ*a)*Q(xc + hw*v - a)` to accuracy `eR`,
and `M`-th order Taylor polynomials `expPos = expTaylorPoly α M`, `expNeg = expTaylorPoly (-α) M`. -/
theorem sliding_exp_poly_enclosure {α hw I1_p0 eR M_R : ℝ} {M : ℕ}
    (hhw : 0 < hw) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (heR : 0 ≤ eR) (hMR : 0 ≤ M_R)
    (R_fun : ℝ → ℝ) (R_poly : List ℝ)
    (hR_int : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      IntervalIntegrable (fun v => Real.exp (α * v) * R_fun v) volume (-1) u)
    (hR_approx : ∀ v ∈ Set.Icc (-1 : ℝ) 1, |R_fun v - evalPoly R_poly v| ≤ eR)
    (hR_bd : ∀ v ∈ Set.Icc (-1 : ℝ) 1, |evalPoly R_poly v| ≤ M_R)
    {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    let expPos := expTaylorPoly α M
    let expNeg := expTaylorPoly (-α) M
    let S_poly := polyIntegFromNegOne (polyMul expPos R_poly)
    let inner_poly := polyAdd [Real.exp (-α) * I1_p0] (polyScale hw S_poly)
    let I1_poly := polyMul expNeg inner_poly
    let δ_exp := α ^ (M + 1) * (((M + 1).succ : ℝ) / ((Nat.factorial (M + 1) : ℝ) * ((M + 1 : ℕ) : ℝ)))
    |Real.exp (-α * u) * (Real.exp (-α) * I1_p0 + hw * ∫ v in (-1 : ℝ)..u, Real.exp (α * v) * R_fun v) -
        evalPoly I1_poly u| ≤
      Real.exp α * (hw * (2 * Real.exp α * eR + 2 * δ_exp * M_R)) +
        δ_exp * (Real.exp (-α) * |I1_p0| + hw * (2 * (Real.exp α + δ_exp) * M_R)) := by
  dsimp only
  set expPos := expTaylorPoly α M
  set expNeg := expTaylorPoly (-α) M
  set S_poly := polyIntegFromNegOne (polyMul expPos R_poly)
  set inner_poly := polyAdd [Real.exp (-α) * I1_p0] (polyScale hw S_poly)
  set I1_poly := polyMul expNeg inner_poly
  set δ_exp := α ^ (M + 1) * (((M + 1).succ : ℝ) / ((Nat.factorial (M + 1) : ℝ) * ((M + 1 : ℕ) : ℝ)))
  have hδ_nn : 0 ≤ δ_exp := by positivity
  have hu_abs : |u| ≤ 1 := abs_le.mpr hu
  have hα_abs : |α| ≤ 1 := by rwa [abs_of_nonneg hα0]
  have hnα_abs : |-α| ≤ 1 := by rwa [abs_neg]
  -- Step 1: bound |∫_{-1}^u exp(α*v) * R_fun v - evalPoly S_poly u|
  have hS_eq : evalPoly S_poly u = ∫ v in (-1 : ℝ)..u, evalPoly expPos v * evalPoly R_poly v := by
    rw [← integral_evalPoly_eq_polyIntegFromNegOne (polyMul expPos R_poly) u]
    refine intervalIntegral.integral_congr (fun v _ => evalPoly_polyMul expPos R_poly v)
  have hcont_poly : ∀ cs : List ℝ, Continuous (fun v => evalPoly cs v) := by
    intro cs; induction cs with
    | nil => simpa [evalPoly] using continuous_const
    | cons c r ih =>
        change Continuous (fun v => c + v * evalPoly r v)
        exact continuous_const.add (continuous_id.mul ih)
  have hint_S : IntervalIntegrable (fun v => evalPoly expPos v * evalPoly R_poly v) volume (-1) u :=
    ((hcont_poly expPos).mul (hcont_poly R_poly)).intervalIntegrable (-1) u
  have hdiff_S : |(∫ v in (-1 : ℝ)..u, Real.exp (α * v) * R_fun v) - evalPoly S_poly u| ≤
      2 * Real.exp α * eR + 2 * δ_exp * M_R := by
    rw [hS_eq, ← intervalIntegral.integral_sub (hR_int u hu) hint_S]
    have hpt : ∀ v ∈ Set.Icc (-1 : ℝ) u,
        |Real.exp (α * v) * R_fun v - evalPoly expPos v * evalPoly R_poly v| ≤
          Real.exp α * eR + δ_exp * M_R := by
      intro v hv
      have hv_Icc : v ∈ Set.Icc (-1 : ℝ) 1 := ⟨hv.1, hv.2.trans hu.2⟩
      have hv_abs : |v| ≤ 1 := abs_le.mpr hv_Icc
      have hsplit : Real.exp (α * v) * R_fun v - evalPoly expPos v * evalPoly R_poly v =
          Real.exp (α * v) * (R_fun v - evalPoly R_poly v) +
          (Real.exp (α * v) - evalPoly expPos v) * evalPoly R_poly v := by ring
      rw [hsplit]
      have h1 : |Real.exp (α * v) * (R_fun v - evalPoly R_poly v)| ≤ Real.exp α * eR := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hv_Icc.2])) (hR_approx v hv_Icc)
          (abs_nonneg _) (Real.exp_nonneg _)
      have h2 : |(Real.exp (α * v) - evalPoly expPos v) * evalPoly R_poly v| ≤ δ_exp * M_R := by
        rw [abs_mul]
        have hexp_b := abs_exp_sub_expTaylorPoly_le (M := M) hv_abs hα_abs
        rw [abs_of_nonneg hα0] at hexp_b
        exact mul_le_mul hexp_b (hR_bd v hv_Icc) (abs_nonneg _) hδ_nn
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hbd := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun v => Real.exp (α * v) * R_fun v - evalPoly expPos v * evalPoly R_poly v) hu.1
    have hconst : ∫ _v in (-1 : ℝ)..u, (Real.exp α * eR + δ_exp * M_R) =
        (u - (-1 : ℝ)) * (Real.exp α * eR + δ_exp * M_R) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hmono : (∫ v in (-1 : ℝ)..u, |Real.exp (α * v) * R_fun v - evalPoly expPos v * evalPoly R_poly v|) ≤
        ∫ _v in (-1 : ℝ)..u, (Real.exp α * eR + δ_exp * M_R) := by
      refine intervalIntegral.integral_mono_on hu.1 ((hR_int u hu).sub hint_S).abs
        intervalIntegrable_const (fun v hv => hpt v hv)
    have hu_len : u - (-1 : ℝ) ≤ 2 := by linarith [hu.2]
    calc |∫ v in (-1 : ℝ)..u, (Real.exp (α * v) * R_fun v - evalPoly expPos v * evalPoly R_poly v)|
        ≤ (u - (-1 : ℝ)) * (Real.exp α * eR + δ_exp * M_R) := hbd.trans (hmono.trans (le_of_eq hconst))
      _ ≤ 2 * (Real.exp α * eR + δ_exp * M_R) :=
          mul_le_mul_of_nonneg_right hu_len (by positivity)
      _ = 2 * Real.exp α * eR + 2 * δ_exp * M_R := by ring
  -- Step 2: bound |evalPoly inner_poly u|
  have hinner_eq : evalPoly inner_poly u = Real.exp (-α) * I1_p0 + hw * evalPoly S_poly u := by
    rw [evalPoly_polyAdd, evalPoly_polyScale]
    simp [evalPoly]
  have hS_bd : |evalPoly S_poly u| ≤ 2 * (Real.exp α + δ_exp) * M_R := by
    rw [hS_eq]
    have hpt : ∀ v ∈ Set.Icc (-1 : ℝ) u,
        |evalPoly expPos v * evalPoly R_poly v| ≤ (Real.exp α + δ_exp) * M_R := by
      intro v hv
      have hv_Icc : v ∈ Set.Icc (-1 : ℝ) 1 := ⟨hv.1, hv.2.trans hu.2⟩
      have hv_abs : |v| ≤ 1 := abs_le.mpr hv_Icc
      rw [abs_mul]
      have hexp_b := abs_exp_sub_expTaylorPoly_le (M := M) hv_abs hα_abs
      rw [abs_of_nonneg hα0] at hexp_b
      have hep : |evalPoly expPos v| ≤ Real.exp α + δ_exp := by
        have htri : |evalPoly expPos v| ≤ |Real.exp (α * v)| + |Real.exp (α * v) - evalPoly expPos v| := by
          calc |evalPoly expPos v| = |Real.exp (α * v) - (Real.exp (α * v) - evalPoly expPos v)| := by congr 1; ring
            _ ≤ |Real.exp (α * v)| + |Real.exp (α * v) - evalPoly expPos v| := abs_sub _ _
        rw [abs_of_pos (Real.exp_pos _)] at htri
        exact htri.trans (add_le_add (Real.exp_le_exp.mpr (by nlinarith [hv_Icc.2])) hexp_b)
      exact mul_le_mul hep (hR_bd v hv_Icc) (abs_nonneg _) (by positivity)
    have hbd := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun v => evalPoly expPos v * evalPoly R_poly v) hu.1
    have hmono : (∫ v in (-1 : ℝ)..u, |evalPoly expPos v * evalPoly R_poly v|) ≤
        ∫ _v in (-1 : ℝ)..u, ((Real.exp α + δ_exp) * M_R) :=
      intervalIntegral.integral_mono_on hu.1 hint_S.abs intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    calc |∫ v in (-1 : ℝ)..u, evalPoly expPos v * evalPoly R_poly v|
        ≤ (u - (-1 : ℝ)) * ((Real.exp α + δ_exp) * M_R) := hbd.trans hmono
      _ ≤ 2 * ((Real.exp α + δ_exp) * M_R) :=
          mul_le_mul_of_nonneg_right (by linarith [hu.2]) (by positivity)
      _ = 2 * (Real.exp α + δ_exp) * M_R := by ring
  have hinner_bd : |evalPoly inner_poly u| ≤
      Real.exp (-α) * |I1_p0| + hw * (2 * (Real.exp α + δ_exp) * M_R) := by
    rw [hinner_eq]
    calc |Real.exp (-α) * I1_p0 + hw * evalPoly S_poly u|
        ≤ |Real.exp (-α) * I1_p0| + |hw * evalPoly S_poly u| := abs_add_le _ _
      _ = Real.exp (-α) * |I1_p0| + hw * |evalPoly S_poly u| := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hhw]
      _ ≤ Real.exp (-α) * |I1_p0| + hw * (2 * (Real.exp α + δ_exp) * M_R) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hS_bd hhw.le)
  -- Step 3: combine outer `exp(-α * u)` vs `evalPoly expNeg u`
  have hI1_eq : evalPoly I1_poly u = evalPoly expNeg u * evalPoly inner_poly u :=
    evalPoly_polyMul expNeg inner_poly u
  rw [hI1_eq]
  have hsplit_out :
      Real.exp (-α * u) * (Real.exp (-α) * I1_p0 + hw * ∫ v in (-1 : ℝ)..u, Real.exp (α * v) * R_fun v) -
        evalPoly expNeg u * evalPoly inner_poly u =
      Real.exp (-α * u) * (hw * ((∫ v in (-1 : ℝ)..u, Real.exp (α * v) * R_fun v) - evalPoly S_poly u)) +
      (Real.exp (-α * u) - evalPoly expNeg u) * evalPoly inner_poly u := by
    rw [hinner_eq]; ring
  rw [hsplit_out]
  have h1 : |Real.exp (-α * u) * (hw * ((∫ v in (-1 : ℝ)..u, Real.exp (α * v) * R_fun v) - evalPoly S_poly u))| ≤
      Real.exp α * (hw * (2 * Real.exp α * eR + 2 * δ_exp * M_R)) := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hhw]
    refine mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hu.1]))
      (mul_le_mul_of_nonneg_left hdiff_S hhw.le) (by positivity) (Real.exp_nonneg _)
  have h2 : |(Real.exp (-α * u) - evalPoly expNeg u) * evalPoly inner_poly u| ≤
      δ_exp * (Real.exp (-α) * |I1_p0| + hw * (2 * (Real.exp α + δ_exp) * M_R)) := by
    rw [abs_mul]
    have hexp_n := abs_exp_sub_expTaylorPoly_le (α := -α) (M := M) hu_abs hnα_abs
    rw [abs_neg, abs_of_nonneg hα0] at hexp_n
    exact mul_le_mul hexp_n hinner_bd (abs_nonneg _) hδ_nn
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

end ScaledVolterraODEIdentity

end PrimeGap186
