import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2Bridge

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set PrimeGap186PhysicalIntegralBounds

namespace PrimeGap186

section UniformVolterraCheck

/-- Evaluate a uniform-grid piecewise polynomial `Qs` on step `Δ > 0`:
for `x ≤ 0`, returns `0`; for `x > 0`, takes `m = ⌈x / Δ⌉₊ - 1` (so `x ∈ (m * Δ, (m + 1) * Δ]`)
and evaluates `Qs[m]` at local coordinate `u = (x - (m + 1/2) * Δ) / (Δ / 2) ∈ (-1, 1]`. -/
noncomputable def evalPiecewise (Δ : ℝ) (Qs : List (List ℝ)) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else
    let m : ℕ := Nat.ceil (x / Δ) - 1
    let xc : ℝ := ((m : ℝ) + 1 / 2) * Δ
    let hw : ℝ := Δ / 2
    evalPoly (Qs.getD m []) ((x - xc) / hw)

lemma evalPiecewise_nonpos (Δ : ℝ) (Qs : List (List ℝ)) {x : ℝ} (hx : x ≤ 0) :
    evalPiecewise Δ Qs x = 0 := by
  unfold evalPiecewise; simp [hx]

lemma evalPiecewise_eq_on_piece {Δ : ℝ} (hΔ : 0 < Δ) (Qs : List (List ℝ)) (m : ℕ)
    {x : ℝ} (hxlo : (m : ℝ) * Δ < x) (hxhi : x ≤ ((m + 1 : ℕ) : ℝ) * Δ) :
    evalPiecewise Δ Qs x =
      evalPoly (Qs.getD m []) ((x - ((m : ℝ) + 1 / 2) * Δ) / (Δ / 2)) := by
  have hxpos : 0 < x := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg m) hΔ.le) hxlo
  have hnotle : ¬ x ≤ 0 := not_le.mpr hxpos
  unfold evalPiecewise
  simp only [hnotle, ↓reduceIte]
  have hceil : Nat.ceil (x / Δ) = m + 1 := by
    have h1 : (m : ℝ) < x / Δ := (lt_div_iff₀ hΔ).mpr hxlo
    have h2 : x / Δ ≤ ((m + 1 : ℕ) : ℝ) := (div_le_iff₀ hΔ).mpr hxhi
    have hle : Nat.ceil (x / Δ) ≤ m + 1 := Nat.ceil_le.mpr h2
    have hlt : m < Nat.ceil (x / Δ) := Nat.lt_ceil.mpr h1
    omega
  rw [hceil]
  simp only [Nat.add_sub_cancel]

lemma evalPiecewise_measurable {Δ : ℝ} (hΔ : 0 < Δ) (Qs : List (List ℝ)) :
    Measurable (evalPiecewise Δ Qs) := by
  have hceil_nat : Measurable (fun x : ℝ => Nat.ceil (x / Δ)) := by
    intro s _
    have hpre_eq : (fun x : ℝ => Nat.ceil (x / Δ)) ⁻¹' s =
        ⋃ k ∈ s, (fun x : ℝ => Nat.ceil (x / Δ)) ⁻¹' {k} := by
      ext x; simp
    rw [hpre_eq]
    refine MeasurableSet.biUnion (Set.to_countable s) (fun k _ => ?_)
    have hpre : (fun x : ℝ => Nat.ceil (x / Δ)) ⁻¹' {k} =
        if k = 0 then Set.Iic 0 else Set.Ioc (((k - 1 : ℕ) : ℝ) * Δ) ((k : ℝ) * Δ) := by
      ext x
      by_cases hk : k = 0
      · subst hk
        simp only [Set.mem_preimage, Set.mem_singleton_iff, ↓reduceIte, Set.mem_Iic,
          Nat.ceil_eq_zero, div_le_iff₀ hΔ, zero_mul]
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, hk, ↓reduceIte, Set.mem_Ioc]
        constructor
        · intro h
          have h1 : ((k - 1 : ℕ) : ℝ) < x / Δ := Nat.lt_ceil.mp (by omega)
          have h2 : x / Δ ≤ (k : ℝ) := by rw [← h]; exact Nat.le_ceil _
          exact ⟨(lt_div_iff₀ hΔ).mp h1, (div_le_iff₀ hΔ).mp h2⟩
        · rintro ⟨h1, h2⟩
          have h1' : k - 1 < Nat.ceil (x / Δ) := Nat.lt_ceil.mpr ((lt_div_iff₀ hΔ).mpr h1)
          have h2' : Nat.ceil (x / Δ) ≤ k := Nat.ceil_le.mpr ((div_le_iff₀ hΔ).mpr h2)
          omega
    rw [hpre]
    split_ifs
    · exact measurableSet_Iic
    · exact measurableSet_Ioc
  have hceil_m : Measurable (fun x : ℝ => Nat.ceil (x / Δ) - 1) :=
    (measurable_from_top (f := fun n : ℕ => n - 1)).comp hceil_nat
  have hpoly_m : ∀ k : ℕ, Measurable (fun x : ℝ =>
      evalPoly (Qs.getD k []) ((x - ((k : ℝ) + 1 / 2) * Δ) / (Δ / 2))) := by
    intro k
    have hcont : Continuous (fun u : ℝ => evalPoly (Qs.getD k []) u) := by
      induction (Qs.getD k []) with
      | nil => simp only [evalPoly]; exact continuous_const
      | cons c r ih => simp only [evalPoly]; exact continuous_const.add (continuous_id.mul ih)
    exact (hcont.comp ((continuous_id.sub continuous_const).div_const (Δ / 2))).measurable
  have hite : evalPiecewise Δ Qs = fun x => if x ∈ Set.Iic (0 : ℝ) then 0 else
      let m : ℕ := Nat.ceil (x / Δ) - 1
      evalPoly (Qs.getD m []) ((x - ((m : ℝ) + 1 / 2) * Δ) / (Δ / 2)) := by
    ext x; unfold evalPiecewise; simp [Set.mem_Iic]
  rw [hite]
  have hpair : Measurable (fun p : ℕ × ℝ =>
      evalPoly (Qs.getD p.1 []) ((p.2 - ((p.1 : ℝ) + 1 / 2) * Δ) / (Δ / 2))) :=
    measurable_from_prod_countable_right (fun m => hpoly_m m)
  exact Measurable.ite measurableSet_Iic measurable_const
    (hpair.comp (hceil_m.prodMk measurable_id))

/-- Boundedness of `evalPiecewise Δ Qs` on `Set.Ioc 0 X` when `X ≤ N * Δ`. -/
lemma evalPiecewise_bdd {Δ X : ℝ} (hΔ : 0 < Δ) (Qs : List (List ℝ))
    (N : ℕ) (hX : X ≤ (N : ℝ) * Δ) :
    ∃ C : ℝ, ∀ x ∈ Set.Ioc 0 X, |evalPiecewise Δ Qs x| ≤ C := by
  have hpoly_bdd : ∀ cs : List ℝ, ∃ M : ℝ, ∀ u ∈ Set.Icc (-1 : ℝ) 1, |evalPoly cs u| ≤ M := by
    intro cs
    have hcont : Continuous (fun u : ℝ => |evalPoly cs u|) := by
      have hc : Continuous (fun u : ℝ => evalPoly cs u) := by
        induction cs with
        | nil => simp only [evalPoly]; exact continuous_const
        | cons c r ih => simp only [evalPoly]; exact continuous_const.add (continuous_id.mul ih)
      exact hc.abs
    rcases isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn with ⟨M, hM⟩
    exact ⟨M, fun u hu => by simpa [Real.norm_eq_abs, abs_abs] using hM u hu⟩
  choose Mfun hMfun using fun m : ℕ => hpoly_bdd (Qs.getD m [])
  refine ⟨∑ m ∈ Finset.range (N + 1), max 0 (Mfun m), fun x hx => ?_⟩
  have hm_lt : Nat.ceil (x / Δ) - 1 < N + 1 := by
    have hle : x / Δ ≤ (N : ℝ) := (div_le_iff₀ hΔ).mpr (hx.2.trans hX)
    have hc : Nat.ceil (x / Δ) ≤ N := Nat.ceil_le.mpr hle
    omega
  set m := Nat.ceil (x / Δ) - 1
  have hceil_pos : 1 ≤ Nat.ceil (x / Δ) := by
    have : (0 : ℝ) < x / Δ := div_pos hx.1 hΔ
    exact Nat.one_le_iff_ne_zero.mpr (by intro h0; have := Nat.ceil_eq_zero.mp h0; linarith)
  have hm_lo : (m : ℝ) * Δ < x := by
    have hlt : (m : ℝ) < x / Δ := by
      have h1 : m < Nat.ceil (x / Δ) := by omega
      exact Nat.lt_ceil.mp h1
    exact (lt_div_iff₀ hΔ).mp hlt
  have hm_hi : x ≤ ((m + 1 : ℕ) : ℝ) * Δ := by
    have hle : x / Δ ≤ ((m + 1 : ℕ) : ℝ) := by
      have h1 : Nat.ceil (x / Δ) = m + 1 := by omega
      rw [← h1]; exact Nat.le_ceil _
    exact (div_le_iff₀ hΔ).mp hle
  rw [evalPiecewise_eq_on_piece hΔ Qs m hm_lo hm_hi]
  have hu : (x - ((m : ℝ) + 1 / 2) * Δ) / (Δ / 2) ∈ Set.Icc (-1 : ℝ) 1 := by
    have hhw : 0 < Δ / 2 := half_pos hΔ
    constructor
    · rw [le_div_iff₀ hhw]; push_cast at hm_hi; linarith
    · rw [div_le_iff₀ hhw]; push_cast at hm_hi; linarith
  have h1 : |evalPoly (Qs.getD m []) ((x - ((m : ℝ) + 1 / 2) * Δ) / (Δ / 2))| ≤ max 0 (Mfun m) :=
    (hMfun m _ hu).trans (le_max_right _ _)
  exact h1.trans (Finset.single_le_sum (fun k _ => le_max_left 0 (Mfun k)) (Finset.mem_range.mpr hm_lt))

/-- Two-stage uniform-grid Volterra enclosure theorem for `kind0ScaledDensity a c θ`:
combines `kind0Scaled_contraction_enclosure` on `(0, X₁]` with `kind0Scaled_contraction_extend`
on `(X₁, X₂]` for a piecewise polynomial `Q = evalPiecewise Δ Qs` (exact `exp(-θ*x)` on `(0, a]`). -/
theorem checkUniformVolterra2_sound {a c θ Δ dL₁ q₁ ε₁ dL₂ q₂ ε₂ X₁ X₂ : ℝ}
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
    (hres₂ : ∀ x ∈ Set.Ioc X₁ X₂, Real.exp (-dL₂ * x) * |scaledVolterraOp a c θ Q x - Q x| ≤ ε₂) :
    (∀ x ≤ X₁, |kind0ScaledDensity a c θ x - Q x| ≤ (ε₁ / (1 - q₁)) * Real.exp (dL₁ * X₁)) ∧
    (∀ x ≤ X₂, |kind0ScaledDensity a c θ x - Q x| ≤
      max ((ε₁ / (1 - q₁)) * Real.exp (dL₁ * X₁)) (ε₂ / (1 - q₂)) * Real.exp (dL₂ * X₂)) := by
  have hQ_bdd₁ : ∃ C : ℝ, ∀ x ∈ Set.Ioc 0 X₁, |Q x| ≤ C := by
    rcases hQ_bdd with ⟨C, hC⟩
    exact ⟨C, fun x hx => hC x ⟨hx.1, hx.2.trans hX₁₂⟩⟩
  have hstage1 := kind0Scaled_contraction_enclosure ha hac hθ_nn hdL₁ hq₁ hε₁ hq₁_bd
    Q hQ_meas hQ_nonpos hQ_low hQ_bdd₁ hres₁
  have h1_unif : ∀ x ≤ X₁, |kind0ScaledDensity a c θ x - Q x| ≤
      (ε₁ / (1 - q₁)) * Real.exp (dL₁ * X₁) := by
    intro x hx
    refine (hstage1 x hx).trans ?_
    have h1q : 0 ≤ ε₁ / (1 - q₁) := div_nonneg hε₁ (sub_pos.mpr hq₁).le
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) h1q
  have hδ₀_nn : 0 ≤ (ε₁ / (1 - q₁)) * Real.exp (dL₁ * X₁) :=
    mul_nonneg (div_nonneg hε₁ (sub_pos.mpr hq₁).le) (Real.exp_nonneg _)
  have hstage2 := kind0Scaled_contraction_extend ha hac hθ_nn hdL₂ haX₁ hX₁₂ hq₂ hδ₀_nn hε₂ hq₂_bd
    Q hQ_meas hQ_nonpos hQ_bdd h1_unif hres₂
  refine ⟨h1_unif, fun x hx => (hstage2 x hx).trans ?_⟩
  have hm_nn : 0 ≤ max ((ε₁ / (1 - q₁)) * Real.exp (dL₁ * X₁)) (ε₂ / (1 - q₂)) :=
    le_trans hδ₀_nn (le_max_left _ _)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hm_nn

end UniformVolterraCheck

section Kind1CellWeightGrid

/-- Cell-level `q`-weight bound on a single coarse bin `[tLo, tHi]` for `kind = 1` (`j = 5`):
subdivides `[tLo, tHi]` into `K` subintervals of width `≤ trialMesh`, applies
`kind1_grid_lintegral_le_radial_sum`, uses `log(u_{k+1} / u_k) ≤ trialMesh / tLo`, and observes
that each integer `dq ∈ Icc ⌊tLo / h⌋₊ (⌊tHi / h⌋₊ + 1)` appears in at most 3 subintervals.
With `B_q = 4` coarse bins this yields a `2.31x` certified margin on `j = 5`. -/
theorem kind1_bin_cell_weight_le {d : ℕ} (g : Fin 6) (rLo rHi : ℕ)
    {tLo tHi : ℝ} (htLo_pos : 0 < tLo) (ht_le : tLo ≤ tHi)
    (htHi_cap : tHi ≤ (trialLargestCap : ℝ))
    (hmu_pos : 0 < ((physicalSourceGroup g).order : ℝ))
    (hr_lo_pos : 0 < (((physicalSourceGroup g).threshold : ℝ) - tHi) /
      ((physicalSourceGroup g).order : ℝ))
    (hr_lt_q : (((physicalSourceGroup g).threshold : ℝ) - tLo) /
      ((physicalSourceGroup g).order : ℝ) < tLo)
    (W : (Fin (d + 1) → ℕ) → ℝ) (hW_nn : ∀ idx, 0 ≤ W idx) :
    ∫⁻ X : Fin (d + 1) → FiniteMeasure ℝ,
      ENNReal.ofReal (
        (if (∑ l : Fin (d + 1), trialCellIndex (X l)) ∈ Finset.Icc rLo rHi then (1 : ℝ) else 0) *
        (∫ q : ℝ in Set.Ioc tLo tHi,
          (if physicalSourceCountMeasure X (Set.Ioi q) = 0 ∧
              (2 : ℝ) ≤ (physicalSourceCountMeasure X).real
                (Set.Ioc ((((physicalSourceGroup g).threshold : ℝ) - q) /
                  ((physicalSourceGroup g).order : ℝ)) q)
            then (1 : ℝ) else 0) ∂(physicalSourceCountMeasure X)) *
        W (fun l => trialCellIndex (X l)))
      ∂Measure.pi (fun _ : Fin (d + 1) => trialPhysicalMeasure) ≤
    ENNReal.ofReal ((3 * (trialMesh : ℝ) / tLo) *
      ∑ dq ∈ Finset.Icc ⌊tLo / (trialMesh : ℝ)⌋₊ (⌊tHi / (trialMesh : ℝ)⌋₊ + 1),
        ∑ r ∈ Finset.Icc rLo rHi,
          if dq ≤ r then
            ∑ idx : Fin (d + 1) → Fin (r - dq + 1),
              if (∑ l : Fin (d + 1), (idx l).val) = r - dq then
                ∑ k : Fin (d + 1),
                  W (fun l => if l = k then (idx l).val + dq else (idx l).val) *
                  ∑ i : Fin (d + 1),
                    ∏ l : Fin (d + 1),
                      if l = i then
                        (trialCellWeight tHi (idx l).val -
                          trialCellWeight ((((physicalSourceGroup g).threshold : ℝ) - tHi) /
                            ((physicalSourceGroup g).order : ℝ)) (idx l).val)
                      else trialCellWeight tHi (idx l).val
              else 0
          else 0) := by
  set h : ℝ := (trialMesh : ℝ)
  have hh : 0 < h := trialMesh_pos
  set dq0 : ℕ := ⌊tLo / h⌋₊
  set dq1 : ℕ := ⌊tHi / h⌋₊
  have hdq01 : dq0 ≤ dq1 := Nat.floor_mono (div_le_div_of_nonneg_right ht_le hh.le)
  -- Mesh-aligned fine grid `u m = min tHi (max tLo ((dq0 + m : ℕ) * h))` of length `N = dq1 - dq0 + 1`
  set N : ℕ := dq1 - dq0 + 1
  let u : ℕ → ℝ := fun m => if m = 0 then tLo else if m < N then ((dq0 + m : ℕ) : ℝ) * h else tHi
  have hu0 : u 0 = tLo := by simp [u]
  have huN : u N = tHi := by simp [u, N]
  have hu_mono : ∀ m, u m ≤ u (m + 1) := by
    intro m
    dsimp only [u]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, zero_add]
      split_ifs with h1
      · have hlt : tLo / h < ((dq0 + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one (tLo / h)
        exact ((div_lt_iff₀ hh).mp hlt).le
      · exact ht_le
    · simp only [hm0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      split_ifs with h1 h2 h3
      · have : (dq0 + m : ℝ) ≤ (dq0 + (m + 1) : ℝ) := by linarith
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : dq0 + m ≤ dq0 + (m + 1))) hh.le
      · have hle : dq0 + m ≤ dq1 := by omega
        have hfl : ((dq1 : ℕ) : ℝ) ≤ tHi / h := Nat.floor_le (div_nonneg (htLo_pos.trans_le ht_le).le hh.le)
        have hcast : ((dq0 + m : ℕ) : ℝ) ≤ ((dq1 : ℕ) : ℝ) := by exact_mod_cast hle
        exact (le_div_iff₀ hh).mp (hcast.trans hfl)
      · omega
      · exact le_rfl
  have hgrid := kind1_grid_lintegral_le_radial_sum (d := d) g rLo rHi N u hu_mono
    (by rwa [hu0]) (by rwa [huN]) hmu_pos (by rwa [huN]) (by rwa [hu0]) W hW_nn
  rw [hu0, huN] at hgrid
  refine hgrid.trans (ENNReal.ofReal_le_ofReal ?_)
  -- Define the nonneg per-`dq` radial sum `F dq` at the upper cap `tHi`
  let F : ℕ → ℝ := fun dq =>
    ∑ r ∈ Finset.Icc rLo rHi,
      if dq ≤ r then
        ∑ idx : Fin (d + 1) → Fin (r - dq + 1),
          if (∑ l : Fin (d + 1), (idx l).val) = r - dq then
            ∑ k : Fin (d + 1),
              W (fun l => if l = k then (idx l).val + dq else (idx l).val) *
              ∑ i : Fin (d + 1),
                ∏ l : Fin (d + 1),
                  if l = i then
                    (trialCellWeight tHi (idx l).val -
                      trialCellWeight ((((physicalSourceGroup g).threshold : ℝ) - tHi) /
                        ((physicalSourceGroup g).order : ℝ)) (idx l).val)
                  else trialCellWeight tHi (idx l).val
          else 0
      else 0
  have hdiff_nn : ∀ n, 0 ≤ trialCellWeight tHi n -
      trialCellWeight ((((physicalSourceGroup g).threshold : ℝ) - tHi) /
        ((physicalSourceGroup g).order : ℝ)) n := by
    intro n
    have hr_le : (((physicalSourceGroup g).threshold : ℝ) - tHi) /
        ((physicalSourceGroup g).order : ℝ) ≤ tHi := by
      have h1 : (((physicalSourceGroup g).threshold : ℝ) - tHi) /
          ((physicalSourceGroup g).order : ℝ) ≤
          (((physicalSourceGroup g).threshold : ℝ) - tLo) /
          ((physicalSourceGroup g).order : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hmu_pos.le
      exact h1.trans (hr_lt_q.le.trans ht_le)
    exact sub_nonneg.mpr (trialCellWeight_mono_c hr_lo_pos hr_le n)
  have hF_nn : ∀ dq, 0 ≤ F dq := fun dq =>
    Finset.sum_nonneg (fun r _ => by
      split_ifs
      · exact Finset.sum_nonneg (fun idx _ => by
          split_ifs
          · exact Finset.sum_nonneg (fun k _ => mul_nonneg (hW_nn _)
              (Finset.sum_nonneg (fun i _ => Finset.prod_nonneg (fun l _ => by
                split_ifs
                · exact hdiff_nn _
                · exact trialCellWeight_nonneg _ _))))
          · exact le_rfl)
      · exact le_rfl)
  -- For each `m < N`: `u m ≥ tLo`, `u (m + 1) - u m ≤ h`, `u (m + 1) ≤ tHi`,
  -- and `Icc ⌊u m / h⌋₊ (⌊u (m + 1) / h⌋₊ + 1) ⊆ Icc (dq0 + m) (dq0 + m + 2) ∩ Icc dq0 (dq1 + 1)`
  have hu_ge_tLo : ∀ m, tLo ≤ u m := by
    intro m; induction m with
    | zero => rw [hu0]
    | succ k ih => exact ih.trans (hu_mono k)
  have hu_le_tHi : ∀ m, m ≤ N → u m ≤ tHi := by
    intro m hm
    have : ∀ k, m ≤ k → u m ≤ u k := by
      intro k hmk; induction hmk with
      | refl => exact le_rfl
      | step _ ih => exact ih.trans (hu_mono _)
    exact (this N hm).trans (le_of_eq huN)
  have hstep_le : ∀ m ∈ Finset.range N,
      (Real.log (u (m + 1) / u m) *
        ∑ dq ∈ Finset.Icc ⌊u m / h⌋₊ (⌊u (m + 1) / h⌋₊ + 1),
          ∑ r ∈ Finset.Icc rLo rHi,
            if dq ≤ r then
              ∑ idx : Fin (d + 1) → Fin (r - dq + 1),
                if (∑ l : Fin (d + 1), (idx l).val) = r - dq then
                  ∑ k : Fin (d + 1),
                    W (fun l => if l = k then (idx l).val + dq else (idx l).val) *
                    ∑ i : Fin (d + 1),
                      ∏ l : Fin (d + 1),
                        if l = i then
                          (trialCellWeight (u (m + 1)) (idx l).val -
                            trialCellWeight ((((physicalSourceGroup g).threshold : ℝ) - u (m + 1)) /
                              ((physicalSourceGroup g).order : ℝ)) (idx l).val)
                        else trialCellWeight (u (m + 1)) (idx l).val
                else 0
            else 0) ≤
      (h / tLo) * ∑ dq ∈ (Finset.Icc dq0 (dq1 + 1)).filter (fun dq => dq0 + m ≤ dq ∧ dq ≤ dq0 + m + 2),
        F dq := by
    intro m hm
    have hm_lt : m < N := Finset.mem_range.mp hm
    have hum_pos : 0 < u m := lt_of_lt_of_le htLo_pos (hu_ge_tLo m)
    have hum1_le : u (m + 1) ≤ tHi := hu_le_tHi (m + 1) (by omega)
    have hum1_pos : 0 < u (m + 1) := lt_of_lt_of_le hum_pos (hu_mono m)
    -- Step A: `log(u(m+1)/u(m)) ≤ (u(m+1) - u(m)) / u(m) ≤ h / tLo`
    have hdiff_u : u (m + 1) - u m ≤ h := by
      dsimp only [u]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, zero_add]
        split_ifs with h1
        · have hfl : ((dq0 : ℕ) : ℝ) * h ≤ tLo := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg htLo_pos.le hh.le))
          push_cast; linarith
        · have hfl : ((dq0 : ℕ) : ℝ) * h ≤ tLo := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg htLo_pos.le hh.le))
          have hdq1_eq : dq1 = dq0 := by omega
          have hlt : tHi < ((dq1 + 1 : ℕ) : ℝ) * h := (div_lt_iff₀ hh).mp (by push_cast; exact Nat.lt_floor_add_one (tHi / h))
          rw [hdq1_eq] at hlt; push_cast at hlt; linarith
      · simp only [hm0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, hm_lt]
        split_ifs with h1
        · push_cast; ring_nf; exact le_rfl
        · have hmeq : dq0 + m = dq1 := by omega
          have hlt : tHi < ((dq1 + 1 : ℕ) : ℝ) * h := (div_lt_iff₀ hh).mp (by push_cast; exact Nat.lt_floor_add_one (tHi / h))
          rw [hmeq]; push_cast at hlt; linarith
    have hlog_le : Real.log (u (m + 1) / u m) ≤ h / tLo := by
      have h1 : Real.log (u (m + 1) / u m) ≤ u (m + 1) / u m - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hum1_pos hum_pos)
      have h2 : u (m + 1) / u m - 1 = (u (m + 1) - u m) / u m := by field_simp [hum_pos.ne']
      have h3 : (u (m + 1) - u m) / u m ≤ h / tLo :=
        (div_le_div_of_nonneg_right hdiff_u hum_pos.le).trans
          (div_le_div_of_nonneg_left hh.le htLo_pos (hu_ge_tLo m))
      linarith
    have hlog_nn : 0 ≤ Real.log (u (m + 1) / u m) :=
      Real.log_nonneg ((one_le_div hum_pos).mpr (hu_mono m))
    -- Step B: inner sum bounded by `F dq` via monotonicity of `trialCellWeight`
    have hinner_le : ∀ dq,
        (∑ r ∈ Finset.Icc rLo rHi,
          if dq ≤ r then
            ∑ idx : Fin (d + 1) → Fin (r - dq + 1),
              if (∑ l : Fin (d + 1), (idx l).val) = r - dq then
                ∑ k : Fin (d + 1),
                  W (fun l => if l = k then (idx l).val + dq else (idx l).val) *
                  ∑ i : Fin (d + 1),
                    ∏ l : Fin (d + 1),
                      if l = i then
                        (trialCellWeight (u (m + 1)) (idx l).val -
                          trialCellWeight ((((physicalSourceGroup g).threshold : ℝ) - u (m + 1)) /
                            ((physicalSourceGroup g).order : ℝ)) (idx l).val)
                      else trialCellWeight (u (m + 1)) (idx l).val
              else 0
          else 0) ≤ F dq := by
      intro dq
      refine Finset.sum_le_sum (fun r _ => ?_)
      split_ifs
      · refine Finset.sum_le_sum (fun idx _ => ?_)
        split_ifs
        · refine Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left ?_ (hW_nn _))
          refine Finset.sum_le_sum (fun i _ => ?_)
          have h_nn : ∀ l : Fin (d + 1), 0 ≤
              (if l = i then
                (trialCellWeight (u (m + 1)) (idx l).val -
                  trialCellWeight ((((physicalSourceGroup g).threshold : ℝ) - u (m + 1)) /
                    ((physicalSourceGroup g).order : ℝ)) (idx l).val)
              else trialCellWeight (u (m + 1)) (idx l).val) := by
            intro l; split_ifs
            · have hr_m_pos : 0 < (((physicalSourceGroup g).threshold : ℝ) - u (m + 1)) /
                  ((physicalSourceGroup g).order : ℝ) :=
                lt_of_lt_of_le hr_lo_pos (div_le_div_of_nonneg_right (by linarith) hmu_pos.le)
              have hr_m_le : (((physicalSourceGroup g).threshold : ℝ) - u (m + 1)) /
                  ((physicalSourceGroup g).order : ℝ) ≤ u (m + 1) := by
                have h1 : (((physicalSourceGroup g).threshold : ℝ) - u (m + 1)) /
                    ((physicalSourceGroup g).order : ℝ) ≤
                    (((physicalSourceGroup g).threshold : ℝ) - tLo) /
                    ((physicalSourceGroup g).order : ℝ) :=
                  div_le_div_of_nonneg_right (by linarith [hu_ge_tLo (m + 1)]) hmu_pos.le
                exact h1.trans (hr_lt_q.le.trans (hu_ge_tLo (m + 1)))
              exact sub_nonneg.mpr (trialCellWeight_mono_c hr_m_pos hr_m_le _)
            · exact trialCellWeight_nonneg _ _
          have h_le : ∀ l : Fin (d + 1),
              (if l = i then
                (trialCellWeight (u (m + 1)) (idx l).val -
                  trialCellWeight ((((physicalSourceGroup g).threshold : ℝ) - u (m + 1)) /
                    ((physicalSourceGroup g).order : ℝ)) (idx l).val)
              else trialCellWeight (u (m + 1)) (idx l).val) ≤
              (if l = i then
                (trialCellWeight tHi (idx l).val -
                  trialCellWeight ((((physicalSourceGroup g).threshold : ℝ) - tHi) /
                    ((physicalSourceGroup g).order : ℝ)) (idx l).val)
              else trialCellWeight tHi (idx l).val) := by
            intro l; split_ifs
            · have h1 := trialCellWeight_mono_c hum1_pos hum1_le (idx l).val
              have h2 := trialCellWeight_mono_c hr_lo_pos
                (div_le_div_of_nonneg_right (by linarith : ((physicalSourceGroup g).threshold : ℝ) - tHi ≤
                  ((physicalSourceGroup g).threshold : ℝ) - u (m + 1)) hmu_pos.le) (idx l).val
              linarith
            · exact trialCellWeight_mono_c hum1_pos hum1_le (idx l).val
          have hprod : ∀ S : Finset (Fin (d + 1)),
              (∏ l ∈ S, if l = i then
                (trialCellWeight (u (m + 1)) (idx l).val -
                  trialCellWeight ((((physicalSourceGroup g).threshold : ℝ) - u (m + 1)) /
                    ((physicalSourceGroup g).order : ℝ)) (idx l).val)
              else trialCellWeight (u (m + 1)) (idx l).val) ≤
              (∏ l ∈ S, if l = i then
                (trialCellWeight tHi (idx l).val -
                  trialCellWeight ((((physicalSourceGroup g).threshold : ℝ) - tHi) /
                    ((physicalSourceGroup g).order : ℝ)) (idx l).val)
              else trialCellWeight tHi (idx l).val) := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul (h_le a) ih (Finset.prod_nonneg (fun l _ => h_nn l)) ((h_nn a).trans (h_le a))
          exact hprod Finset.univ
        · exact le_rfl
      · exact le_rfl
    -- Step C: index set `Icc ⌊u m / h⌋₊ (⌊u (m + 1) / h⌋₊ + 1)` is a subset of the filtered set
    have hsub : Finset.Icc ⌊u m / h⌋₊ (⌊u (m + 1) / h⌋₊ + 1) ⊆
        (Finset.Icc dq0 (dq1 + 1)).filter (fun dq => dq0 + m ≤ dq ∧ dq ≤ dq0 + m + 2) := by
      intro dq hdq
      rw [Finset.mem_Icc] at hdq
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hfl_m : dq0 + m = ⌊u m / h⌋₊ := by
        dsimp only [u]
        by_cases hm0 : m = 0
        · subst hm0; simp [dq0]
        · simp only [hm0, hm_lt, ↓reduceIte]
          rw [mul_div_cancel_right₀ _ hh.ne', Nat.floor_natCast]
      have hfl_m1 : ⌊u (m + 1) / h⌋₊ ≤ dq0 + m + 1 := by
        dsimp only [u]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        split_ifs with h1
        · rw [mul_div_cancel_right₀ _ hh.ne', Nat.floor_natCast]; omega
        · change dq1 ≤ dq0 + m + 1; omega
      have hfl_m1_hi : ⌊u (m + 1) / h⌋₊ ≤ dq1 :=
        Nat.floor_mono (div_le_div_of_nonneg_right hum1_le hh.le)
      refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    have hsum_le : (∑ dq ∈ Finset.Icc ⌊u m / h⌋₊ (⌊u (m + 1) / h⌋₊ + 1), _) ≤
        ∑ dq ∈ (Finset.Icc dq0 (dq1 + 1)).filter (fun dq => dq0 + m ≤ dq ∧ dq ≤ dq0 + m + 2), F dq :=
      (Finset.sum_le_sum (fun dq _ => hinner_le dq)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun dq _ _ => hF_nn dq))
    exact mul_le_mul hlog_le hsum_le (Finset.sum_nonneg (fun dq _ => by
      -- inner sum is ≥ 0 since `W ≥ 0` and weights ≥ 0
      exact Finset.sum_nonneg (fun r _ => by
        split_ifs
        · exact Finset.sum_nonneg (fun idx _ => by
            split_ifs
            · exact Finset.sum_nonneg (fun k _ => mul_nonneg (hW_nn _)
                (Finset.sum_nonneg (fun i _ => Finset.prod_nonneg (fun l _ => by
                  split_ifs
                  · have hr_m_pos : 0 < (((physicalSourceGroup g).threshold : ℝ) - u (m + 1)) /
                        ((physicalSourceGroup g).order : ℝ) :=
                      lt_of_lt_of_le hr_lo_pos (div_le_div_of_nonneg_right (by linarith) hmu_pos.le)
                    have hr_m_le : (((physicalSourceGroup g).threshold : ℝ) - u (m + 1)) /
                        ((physicalSourceGroup g).order : ℝ) ≤ u (m + 1) := by
                      have h1 : (((physicalSourceGroup g).threshold : ℝ) - u (m + 1)) /
                          ((physicalSourceGroup g).order : ℝ) ≤
                          (((physicalSourceGroup g).threshold : ℝ) - tLo) /
                          ((physicalSourceGroup g).order : ℝ) :=
                        div_le_div_of_nonneg_right (by linarith [hu_ge_tLo (m + 1)]) hmu_pos.le
                      exact h1.trans (hr_lt_q.le.trans (hu_ge_tLo (m + 1)))
                    exact sub_nonneg.mpr (trialCellWeight_mono_c hr_m_pos hr_m_le _)
                  · exact trialCellWeight_nonneg _ _))))
            · exact le_rfl)
        · exact le_rfl))) (div_nonneg hh.le htLo_pos.le)
  -- Sum over `m ∈ range N` and swap the finite sums: each `dq` hits at most 3 values of `m`
  have htot := Finset.sum_le_sum hstep_le
  refine htot.trans ?_
  rw [← Finset.mul_sum]
  have hswap : ∑ m ∈ Finset.range N,
      ∑ dq ∈ (Finset.Icc dq0 (dq1 + 1)).filter (fun dq => dq0 + m ≤ dq ∧ dq ≤ dq0 + m + 2), F dq ≤
      3 * ∑ dq ∈ Finset.Icc dq0 (dq1 + 1), F dq := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum (fun dq _ => ?_)
    have hcard : ((Finset.range N).filter (fun m => dq0 + m ≤ dq ∧ dq ≤ dq0 + m + 2)).card ≤ 3 := by
      have hsub : (Finset.range N).filter (fun m => dq0 + m ≤ dq ∧ dq ≤ dq0 + m + 2) ⊆
          Finset.Icc (dq - dq0 - 2) (dq - dq0) := by
        intro m hm
        rw [Finset.mem_filter] at hm
        rw [Finset.mem_Icc]
        omega
      calc _ ≤ (Finset.Icc (dq - dq0 - 2) (dq - dq0)).card := Finset.card_le_card hsub
        _ ≤ 3 := by rw [Nat.card_Icc]; omega
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hF_nn dq)
  calc (h / tLo) * ∑ m ∈ Finset.range N,
        ∑ dq ∈ (Finset.Icc dq0 (dq1 + 1)).filter (fun dq => dq0 + m ≤ dq ∧ dq ≤ dq0 + m + 2), F dq
      ≤ (h / tLo) * (3 * ∑ dq ∈ Finset.Icc dq0 (dq1 + 1), F dq) :=
        mul_le_mul_of_nonneg_left hswap (div_nonneg hh.le htLo_pos.le)
    _ = (3 * h / tLo) * ∑ dq ∈ Finset.Icc dq0 (dq1 + 1), F dq := by ring

end Kind1CellWeightGrid

section Kind2FeedforwardDensities

/-- Iterated feedforward `kind = 2` density `f_m(x)` (`m = 0, 1, 2, 3`) on `a ≤ c`:
- `f_0(x) = dickmanRho (x / c)`
- `f_{m+1}(x) = (1 / (m + 1)) * ∫ v in Ioc a c, (1 / v) * f_m(x - v)`. -/
noncomputable def kind2Density (a c : ℝ) : ℕ → ℝ → ℝ
  | 0, x => dickmanRho (x / c)
  | m + 1, x => (1 / ((m + 1 : ℕ) : ℝ)) * ∫ v in Set.Ioc a c, (1 / v) * kind2Density a c m (x - v)

lemma kind2Density_zero (a c x : ℝ) : kind2Density a c 0 x = dickmanRho (x / c) := rfl

lemma kind2Density_nonneg {a c : ℝ} (ha : 0 < a) : ∀ m x, 0 ≤ kind2Density a c m x
  | 0, x => dickmanRho_nonneg (x / c)
  | m + 1, x => by
      unfold kind2Density
      refine mul_nonneg (by positivity) ?_
      exact MeasureTheory.setIntegral_nonneg measurableSet_Ioc (fun v hv =>
        mul_nonneg (div_nonneg zero_le_one (lt_trans ha hv.1).le) (kind2Density_nonneg ha m (x - v)))

/-- Exact `ENNReal` iterated-integral formula for `kind2Weight m a c n`:
expresses `kind2Weight m a c n` via `trialPhysicalMeasure_split_factorial` and
`trialPhysicalMeasure_split_exp_low` as an `m`-fold `logIntensity a c` integral of
the shifted `dickmanRho` cell integral. -/
theorem kind2Weight_eq_iterated_lintegral {a c : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hc : c ≤ (trialLargestCap : ℝ)) (m n : ℕ) :
    ENNReal.ofReal (kind2Weight m a c n) =
      ((Nat.factorial m : ℝ≥0∞))⁻¹ *
        ∫⁻ v : Fin m → ℝ,
          (∫⁻ x in Set.Ico ((n : ℝ) * (trialMesh : ℝ)) (((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ)),
            ENNReal.ofReal (dickmanRho ((x - ∑ r : Fin m, v r) / c)))
          ∂(Measure.pi (fun _ : Fin m => (logIntensity a c : Measure ℝ))) := by
  have hc0 : 0 < c := ha.trans_le hac
  set cell : Set ℝ := Set.Ico ((n : ℝ) * (trialMesh : ℝ)) (((n + 1 : ℕ) : ℝ) * (trialMesh : ℝ))
  let g : ℝ → ℝ≥0∞ := cell.indicator (1 : ℝ → ℝ≥0∞)
  have hg : Measurable g := measurable_const.indicator measurableSet_Ico
  rw [ofReal_kind2Weight ha hac hc m n]
  have hlhs : ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n},
      (Nat.choose ⌊(unweightedCount X).real (Set.Ioi a)⌋₊ m : ℝ≥0∞) ∂trialPhysicalMeasure =
      ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0},
        (Nat.choose ⌊(unweightedCount X).real (Set.Ioi a)⌋₊ m : ℝ≥0∞) * g (X.mass : ℝ)
        ∂trialPhysicalMeasure := by
    have hcell_m : MeasurableSet ((fun X : FiniteMeasure ℝ => (X.mass : ℝ)) ⁻¹' cell) :=
      measurableSet_Ico.preimage measurable_finiteMeasure_mass_real
    have hset : {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0 ∧ trialCellIndex X = n} =
        ((fun X : FiniteMeasure ℝ => (X.mass : ℝ)) ⁻¹' cell) ∩
          {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0} := by
      ext X
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, cell, trialCellIndex]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨?_, ?_⟩, h1⟩
        · have := Nat.floor_le (div_nonneg (X.mass : ℝ≥0).coe_nonneg trialMesh_pos.le)
          rw [h2] at this
          exact (le_div_iff₀ trialMesh_pos).mp this
        · have := Nat.lt_floor_add_one ((X.mass : ℝ) / (trialMesh : ℝ))
          rw [h2] at this
          exact (div_lt_iff₀ trialMesh_pos).mp (by push_cast; exact this)
      · rintro ⟨⟨hlo, hhi⟩, h1⟩
        refine ⟨h1, ?_⟩
        have h1' : (n : ℝ) ≤ (X.mass : ℝ) / (trialMesh : ℝ) := (le_div_iff₀ trialMesh_pos).mpr hlo
        have h2' : (X.mass : ℝ) / (trialMesh : ℝ) < ((n + 1 : ℕ) : ℝ) := (div_lt_iff₀ trialMesh_pos).mpr hhi
        exact le_antisymm (Nat.lt_succ_iff.mp (Nat.floor_lt' (by omega) |>.mpr h2'))
          (Nat.le_floor h1')
    rw [hset, ← Measure.restrict_restrict hcell_m,
      ← lintegral_indicator hcell_m]
    refine lintegral_congr (fun X => ?_)
    by_cases hX : (X.mass : ℝ) ∈ cell <;> simp [g, hX]
  rw [hlhs, trialPhysicalMeasure_split_factorial ha hac hc m g hg]
  congr 1
  refine lintegral_congr (fun v => ?_)
  set s : ℝ := ∑ r : Fin m, v r
  let gs : ℝ → ℝ≥0∞ := fun y => g (y + s)
  have hgs : Measurable gs := hg.comp (measurable_id.add measurable_const)
  have hinner := trialPhysicalMeasure_split_exp_low ha hac hc (θ := 0) gs hgs
  have hinner_lhs : ∫⁻ X in {X : FiniteMeasure ℝ | (X : Measure ℝ) (Set.Ioi c) = 0},
      ENNReal.ofReal (Real.exp (-0 * (X : Measure ℝ).real (Set.Ioc (0 : ℝ) a))) *
        gs (X.mass : ℝ) ∂trialPhysicalMeasure =
      ∫⁻ x in cell, ENNReal.ofReal (dickmanRho ((x - s) / c)) := by
    simp only [neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    have hdens_m : Measurable (fun t : ℝ => ENNReal.ofReal (dickmanRho (t / c))) :=
      (dickmanRho_measurable.comp (measurable_id.div_const c)).ennreal_ofReal
    rw [← lintegral_map hgs measurable_finiteMeasure_mass_real,
      map_mass_trialPhysicalMeasure_restrict_Ioi_eq_zero hc0 hc,
      lintegral_withDensity_eq_lintegral_mul _ hdens_m hgs]
    -- Change of variables `x = y + s` in Lebesgue `lintegral`
    have hchg : ∫⁻ y : ℝ, ENNReal.ofReal (dickmanRho (y / c)) * g (y + s) =
        ∫⁻ x : ℝ, ENNReal.ofReal (dickmanRho ((x - s) / c)) * g x := by
      rw [← lintegral_add_right_eq_self (fun x => ENNReal.ofReal (dickmanRho ((x - s) / c)) * g x) s]
      refine lintegral_congr (fun y => ?_)
      simp only [add_sub_cancel_right]
    simp only [Pi.mul_apply, gs]
    rw [hchg]
    have hind : (fun x : ℝ => ENNReal.ofReal (dickmanRho ((x - s) / c)) * g x) =
        cell.indicator (fun x : ℝ => ENNReal.ofReal (dickmanRho ((x - s) / c))) := by
      ext x; by_cases hx : x ∈ cell <;> simp [g, hx]
    rw [hind, lintegral_indicator measurableSet_Ico]
  have hinner_rhs : ∑' k : ℕ, ((Nat.factorial k : ℝ≥0∞))⁻¹ *
      ∫⁻ t : ℝ, ENNReal.ofReal (dickmanRho (t / a) * Real.exp (-0 * t)) *
        ∫⁻ u : Fin k → ℝ, gs (t + ∑ j : Fin k, u j)
          ∂(Measure.pi (fun _ : Fin k => (logIntensity a c : Measure ℝ))) =
      ∑' k : ℕ, ((Nat.factorial k : ℝ≥0∞))⁻¹ *
        ∫⁻ t : ℝ, ENNReal.ofReal (dickmanRho (t / a)) *
          ∫⁻ u : Fin k → ℝ, g (t + s + ∑ j : Fin k, u j)
            ∂(Measure.pi (fun _ : Fin k => (logIntensity a c : Measure ℝ))) := by
    refine tsum_congr (fun k => ?_)
    congr 1
    refine lintegral_congr (fun t => ?_)
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
    congr 1
    refine lintegral_congr (fun u => ?_)
    dsimp only [gs]
    congr 1; ring
  rw [← hinner_rhs, ← hinner, hinner_lhs]

end Kind2FeedforwardDensities

end PrimeGap186
