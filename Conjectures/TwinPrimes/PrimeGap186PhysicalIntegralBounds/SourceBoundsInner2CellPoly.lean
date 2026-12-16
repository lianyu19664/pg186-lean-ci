import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2VolterraIBox
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2UnitMoms

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set PrimeGap186PhysicalIntegralBounds

namespace PrimeGap186

section CellIntegralHelpers

/-- Sum of cell integrals over `k ∈ Finset.Ico a b` equals the single integral over `[a*h, b*h)`. -/
lemma integral_Ico_sum_cells {h : ℝ} (hh : 0 ≤ h) {f : ℝ → ℝ}
    {a b : ℕ} (hab : a ≤ b)
    (hint : ∀ k, a ≤ k → k < b →
      IntegrableOn f (Set.Ico ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h))) :
    ∑ k ∈ Finset.Ico a b,
      ∫ x in Set.Ico ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h), f x =
      ∫ x in Set.Ico ((a : ℝ) * h) ((b : ℝ) * h), f x := by
  induction b with
  | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; simp
  | succ b ih =>
      by_cases hlt : a ≤ b
      · rw [Finset.sum_Ico_succ_top hlt, ih hlt (fun k hk1 hk2 => hint k hk1 (by omega))]
        have hdisj : Disjoint (Set.Ico ((a : ℝ) * h) ((b : ℝ) * h))
            (Set.Ico ((b : ℝ) * h) (((b + 1 : ℕ) : ℝ) * h)) :=
          Set.disjoint_left.mpr (fun _ hx1 hx2 => not_lt.mpr hx2.1 hx1.2)
        have hunion : Set.Ico ((a : ℝ) * h) ((b : ℝ) * h) ∪
            Set.Ico ((b : ℝ) * h) (((b + 1 : ℕ) : ℝ) * h) =
            Set.Ico ((a : ℝ) * h) (((b + 1 : ℕ) : ℝ) * h) :=
          Set.Ico_union_Ico_eq_Ico (mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hh)
            (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ b) hh)
        have hint_left : IntegrableOn f (Set.Ico ((a : ℝ) * h) ((b : ℝ) * h)) := by
          have : ∀ m, a ≤ m → m ≤ b → IntegrableOn f (Set.Ico ((a : ℝ) * h) ((m : ℝ) * h)) := by
            intro m; induction m with
            | zero =>
                intro hm1 _; have ha0 : a = 0 := by omega
                subst ha0; simp [integrableOn_empty]
            | succ m ihm =>
                intro hm1 hm2
                by_cases ham : a ≤ m
                · have hu : Set.Ico ((a : ℝ) * h) ((m : ℝ) * h) ∪
                      Set.Ico ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h) =
                      Set.Ico ((a : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h) :=
                    Set.Ico_union_Ico_eq_Ico (mul_le_mul_of_nonneg_right (by exact_mod_cast ham) hh)
                      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hh)
                  rw [← hu]
                  exact (ihm ham (by omega)).union (hint m ham (by omega))
                · have haeq : a = m + 1 := by omega
                  subst haeq; simp [integrableOn_empty]
          exact this b hlt le_rfl
        rw [← setIntegral_union hdisj measurableSet_Ico hint_left (hint b hlt (Nat.lt_succ_self b)),
          hunion]
      · have haeq : a = b + 1 := by omega
        subst haeq; simp

/-- Shifted cell-weight sum `∑ dq ∈ Icc dqLo (min dqHi n), trialCellWeight u (n - dq)`
collapses to a single Dickman integral over `[(n - min dqHi n) * h, (n - dqLo + 1) * h)`. -/
lemma trialCellWeight_shifted_sum_eq_integral {u : ℝ} (hu : 0 < u)
    {dqLo dqHi n : ℕ} (hlo : dqLo ≤ n) :
    ∑ dq ∈ Finset.Icc dqLo (min dqHi n), trialCellWeight u (n - dq) =
      ∫ x in Set.Ico (((n - min dqHi n : ℕ) : ℝ) * (trialMesh : ℝ))
        (((n - dqLo + 1 : ℕ) : ℝ) * (trialMesh : ℝ)), dickmanRho (x / u) := by
  have hmin_le : min dqHi n ≤ n := Nat.min_le_right dqHi n
  have hbij : ∑ dq ∈ Finset.Icc dqLo (min dqHi n), trialCellWeight u (n - dq) =
      ∑ k ∈ Finset.Ico (n - min dqHi n) (n - dqLo + 1), trialCellWeight u k := by
    refine Finset.sum_nbij (fun dq => n - dq) ?_ ?_ ?_ ?_
    · intro dq hdq
      simp only [Finset.mem_Icc, Finset.mem_Ico] at hdq ⊢; omega
    · intro d1 hd1 d2 hd2 heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hd1 hd2; omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Ico] at hk
      refine ⟨n - k, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_Icc]; omega
    · intro dq _; rfl
  rw [hbij]
  unfold trialCellWeight
  by_cases hle : n - min dqHi n ≤ n - dqLo + 1
  · refine integral_Ico_sum_cells trialMesh_pos.le hle (fun k _ _ => ?_)
    have hmeas : Measurable (fun x : ℝ => dickmanRho (x / u)) :=
      dickmanRho_measurable.comp (measurable_id.div_const u)
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ico ((k : ℝ) * (trialMesh : ℝ))
        (((k + 1 : ℕ) : ℝ) * (trialMesh : ℝ)))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ico_lt_top⟩
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (dickmanRho_nonneg _)]
    exact dickmanRho_le_one _
  · have hemp1 : Finset.Ico (n - min dqHi n) (n - dqLo + 1) = ∅ :=
      Finset.Ico_eq_empty (by omega)
    have hemp2 : Set.Ico (((n - min dqHi n : ℕ) : ℝ) * (trialMesh : ℝ))
        (((n - dqLo + 1 : ℕ) : ℝ) * (trialMesh : ℝ)) = ∅ :=
      Set.Ico_eq_empty (not_lt.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast (show n - dqLo + 1 ≤ n - min dqHi n by omega)) trialMesh_pos.le))
    rw [hemp1, hemp2, Finset.sum_empty, Measure.restrict_empty, integral_zero_measure]

end CellIntegralHelpers

section PolyDiffAndTV

/-- L1 norm of a real polynomial coefficient list. -/
def polyL1Norm (cs : List ℝ) : ℝ := (cs.map (fun c => |c|)).sum

lemma abs_evalPoly_le_polyL1Norm (cs : List ℝ) {u : ℝ} (hu : |u| ≤ 1) :
    |evalPoly cs u| ≤ polyL1Norm cs := by
  induction cs with
  | nil => simp [evalPoly, polyL1Norm]
  | cons c rest ih =>
      simp only [evalPoly, polyL1Norm, List.map_cons, List.sum_cons] at ih ⊢
      have hmul : |u * evalPoly rest u| ≤ polyL1Norm rest := by
        rw [abs_mul]
        calc |u| * |evalPoly rest u| ≤ 1 * polyL1Norm rest :=
              mul_le_mul hu ih (abs_nonneg _) zero_le_one
          _ = polyL1Norm rest := one_mul _
      linarith [abs_add_le c (u * evalPoly rest u), show polyL1Norm rest = (rest.map (fun c => |c|)).sum from rfl]

/-- Mean-value Lipschitz bound for `evalPoly P` on `[-1, 1]` using `polyL1Norm (polyDeriv P)`. -/
lemma poly_diff_le_deriv_l1 (P : List ℝ) {u v : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    |evalPoly P u - evalPoly P v| ≤ |u - v| * polyL1Norm (polyDeriv P) := by
  have hnorm_nn : 0 ≤ polyL1Norm (polyDeriv P) := by
    unfold polyL1Norm
    induction polyDeriv P with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons]; linarith [abs_nonneg a]
  rcases lt_trichotomy u v with huv | rfl | hvu
  · have hcont : ContinuousOn (evalPoly P) (Set.Icc u v) :=
      (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_evalPoly P t).continuousAt).continuousOn
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (evalPoly P) (evalPoly (polyDeriv P))
      huv hcont (fun t _ => hasDerivAt_evalPoly P t)
    have hc_mem : c ∈ Set.Icc (-1 : ℝ) 1 := ⟨hu.1.trans hc.1.le, hc.2.le.trans hv.2⟩
    have hc_abs : |c| ≤ 1 := abs_le.mpr hc_mem
    have hdiff : evalPoly P u - evalPoly P v = -(evalPoly (polyDeriv P) c * (v - u)) := by
      have hne : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
      have := (eq_div_iff hne).mp hslope
      linarith
    rw [hdiff, abs_neg, abs_mul, abs_of_pos (sub_pos.mpr huv)]
    have h1 : |u - v| = v - u := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr huv)]
    rw [h1, mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_evalPoly_le_polyL1Norm (polyDeriv P) hc_abs) (sub_pos.mpr huv).le
  · simp
  · have hcont : ContinuousOn (evalPoly P) (Set.Icc v u) :=
      (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_evalPoly P t).continuousAt).continuousOn
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (evalPoly P) (evalPoly (polyDeriv P))
      hvu hcont (fun t _ => hasDerivAt_evalPoly P t)
    have hc_mem : c ∈ Set.Icc (-1 : ℝ) 1 := ⟨hv.1.trans hc.1.le, hc.2.le.trans hu.2⟩
    have hc_abs : |c| ≤ 1 := abs_le.mpr hc_mem
    have hdiff : evalPoly P u - evalPoly P v = evalPoly (polyDeriv P) c * (u - v) := by
      have hne : u - v ≠ 0 := sub_ne_zero.mpr hvu.ne'
      exact ((eq_div_iff hne).mp hslope).symm
    rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hvu), mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_evalPoly_le_polyL1Norm (polyDeriv P) hc_abs) (sub_pos.mpr hvu).le

/-- Block-level weighted TV bound for `g j * m j` where `g` is nonnegative and `m` is monotone increasing. -/
lemma sum_abs_diff_mul_mono_inc {a b : ℕ} (hab : a + 1 ≤ b)
    (g m : ℕ → ℝ) (hg_nn : ∀ j ∈ Finset.Ico a b, 0 ≤ g j)
    (hm_nn : ∀ j ∈ Finset.Ico a b, 0 ≤ m j)
    (hm_inc : ∀ j ∈ Finset.Ico a (b - 1), m j ≤ m (j + 1))
    {M_g : ℝ} (hMg : ∀ j ∈ Finset.Ico a b, g j ≤ M_g) :
    ∑ j ∈ Finset.Ico a (b - 1), |g j * m j - g (j + 1) * m (j + 1)| ≤
      m (b - 1) * (∑ j ∈ Finset.Ico a (b - 1), |g j - g (j + 1)|) +
        M_g * (m (b - 1) - m a) := by
  have hm_le_top : ∀ j ∈ Finset.Ico a b, m j ≤ m (b - 1) := by
    intro j hj
    have hjb : j ≤ b - 1 := by simp only [Finset.mem_Ico] at hj; omega
    have hja : a ≤ j := (Finset.mem_Ico.mp hj).1
    have hstep_d : ∀ d, j + d ≤ b - 1 → m j ≤ m (j + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
          intro hle
          have h1 : j + d < b - 1 := by omega
          exact (ih (by omega)).trans (hm_inc (j + d) (Finset.mem_Ico.mpr ⟨by omega, h1⟩))
    have h := hstep_d (b - 1 - j) (by omega)
    rwa [show j + (b - 1 - j) = b - 1 by omega] at h
  have hstep : ∀ j ∈ Finset.Ico a (b - 1),
      |g j * m j - g (j + 1) * m (j + 1)| ≤
        m (b - 1) * |g j - g (j + 1)| + M_g * (m (j + 1) - m j) := by
    intro j hj
    have hja : a ≤ j := (Finset.mem_Ico.mp hj).1
    have hjb : j < b - 1 := (Finset.mem_Ico.mp hj).2
    have hsplit : g j * m j - g (j + 1) * m (j + 1) =
        (g j - g (j + 1)) * m j - g (j + 1) * (m (j + 1) - m j) := by ring
    rw [hsplit]
    have h1 := abs_sub ((g j - g (j + 1)) * m j) (g (j + 1) * (m (j + 1) - m j))
    have h2 : |(g j - g (j + 1)) * m j| ≤ m (b - 1) * |g j - g (j + 1)| := by
      rw [abs_mul, abs_of_nonneg (hm_nn j (Finset.mem_Ico.mpr ⟨hja, by omega⟩)), mul_comm]
      exact mul_le_mul_of_nonneg_right (hm_le_top j (Finset.mem_Ico.mpr ⟨hja, by omega⟩)) (abs_nonneg _)
    have h3 : |g (j + 1) * (m (j + 1) - m j)| ≤ M_g * (m (j + 1) - m j) := by
      have hdm : 0 ≤ m (j + 1) - m j := sub_nonneg.mpr (hm_inc j hj)
      rw [abs_mul, abs_of_nonneg (hg_nn (j + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)),
        abs_of_nonneg hdm]
      exact mul_le_mul_of_nonneg_right (hMg (j + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)) hdm
    linarith
  calc ∑ j ∈ Finset.Ico a (b - 1), |g j * m j - g (j + 1) * m (j + 1)|
      ≤ ∑ j ∈ Finset.Ico a (b - 1), (m (b - 1) * |g j - g (j + 1)| + M_g * (m (j + 1) - m j)) :=
        Finset.sum_le_sum hstep
    _ = m (b - 1) * (∑ j ∈ Finset.Ico a (b - 1), |g j - g (j + 1)|) +
          M_g * (∑ j ∈ Finset.Ico a (b - 1), (m (j + 1) - m j)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = m (b - 1) * (∑ j ∈ Finset.Ico a (b - 1), |g j - g (j + 1)|) +
          M_g * (m (b - 1) - m a) := by
        congr 2
        have htele : ∀ n, a ≤ n → ∑ j ∈ Finset.Ico a n, (m (j + 1) - m j) = m n - m a := by
          intro n
          induction n with
          | zero =>
              intro ha0
              have ha_eq : a = 0 := by omega
              subst ha_eq; simp
          | succ n ih =>
              intro han
              by_cases h : a ≤ n
              · rw [Finset.sum_Ico_succ_top h, ih h]; ring
              · have : a = n + 1 := by omega
                subst this; simp
        exact htele (b - 1) (by omega)

end PolyDiffAndTV

section CellBlockFromPoly

/-- Unified piecewise-polynomial to `ShellMomBlk2` moment and L1 certifier:
encloses `g j = scale * (trialMesh / cNorm) * (trialProfileValue j)^2 * avg j` on `Ico a b`
using `profSqPoly2` (`4 * (trialMesh / cNorm) * prof^2`) multiplied by `avgPolyB` and scaled by `scale / 4`. -/
theorem certifyCellBlockFromPoly2 {a b jc W P Dp : ℕ}
    (hW : 0 < W) (hb : b ≤ 87234)
    (hdist : ∀ j ∈ Finset.Ico a b, |(j : ℝ) - (jc : ℝ)| ≤ (W : ℝ))
    (hr2 : (907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) /
      (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ)) < 1)
    {scale : ℝ} (hscale_nn : 0 ≤ scale) {scaleDiv4B : IBox2} (hscaleB : scaleDiv4B.mem (scale / 4))
    {avg : ℕ → ℝ} {avgPoly : List ℝ} {avgPolyB : List IBox2}
    (havg_pos : 0 < avgPolyB.length) (havg_mem : PolyMem2 avgPolyB avgPoly)
    {M_poly δ_avg : ℝ} (hM_poly : ∀ j ∈ Finset.Ico a b,
      |evalPoly avgPoly (((j : ℝ) - (jc : ℝ)) / (W : ℝ))| ≤ M_poly)
    (hδ_avg : ∀ j ∈ Finset.Ico a b,
      |avg j - evalPoly avgPoly (((j : ℝ) - (jc : ℝ)) / (W : ℝ))| ≤ δ_avg)
    {pows : List IBox2}
    (hpows_len : P + (Dp + avgPolyB.length) ≤ pows.length)
    (hpows : ∀ q (hq : q < P + (Dp + avgPolyB.length)),
      (pows[q]'(by omega)).mem
        (∑ j ∈ Finset.Ico a b, (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ q))
    {errTot : ℤ}
    (herrTot : ((b - a : ℕ) : ℝ) *
      ((scale / 4) * (4 * ((trialMesh : ℝ) / (cNorm : ℝ)) * δ_avg +
        profSqErrBound jc W Dp * M_poly)) ≤ (errTot : ℝ) / (iScale2 : ℝ)) :
    let prodPolyB := polyScale2 scaleDiv4B (polyMul2 (profSqPoly2 jc W Dp) avgPolyB)
    let moms := momsFromPoly2 prodPolyB pows P errTot
    let g : ℕ → ℝ := fun j => scale * ((trialMesh : ℝ) / (cNorm : ℝ)) *
      (trialProfileValue j : ℝ) ^ 2 * avg j
    moms.length = P ∧
    ∀ p (hp : p < P),
      (moms[p]'(by rw [momsFromPoly2_length]; exact hp)).mem
        (∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ p) := by
  intro prodPolyB moms g
  have hlen_avg : avgPolyB.length = avgPoly.length := by
    clear havg_pos hpows_len hpows hM_poly hδ_avg
    induction avgPolyB generalizing avgPoly with
    | nil => cases avgPoly with | nil => rfl | cons _ _ => cases havg_mem
    | cons _ _ ih => cases avgPoly with | nil => cases havg_mem | cons _ _ => simp [ih havg_mem.2]
  have hmul_len : (polyMul2 (profSqPoly2 jc W Dp) avgPolyB).length = Dp + avgPolyB.length := by
    rw [polyMul2_length (by rw [profSqPoly2_length]; omega) havg_pos, profSqPoly2_length]; omega
  have hprod_len : prodPolyB.length = Dp + avgPolyB.length := by
    simp [prodPolyB, polyScale2, hmul_len]
  set Dtot : ℕ := Dp + avgPolyB.length
  set c_mul : ℕ → ℝ := fun k =>
    ∑ i ∈ Finset.range (k + 1),
      (if i < Dp + 1 then profSqCoeff jc W i else 0) *
      (if k - i < avgPoly.length then avgPoly.getD (k - i) 0 else 0)
  set c : ℕ → ℝ := fun k => (scale / 4) * c_mul k
  have havg_get : ∀ k (hk : k < avgPolyB.length),
      (avgPolyB[k]'hk).mem (avgPoly.getD k 0) := by
    have haux : ∀ (B : List IBox2) (R : List ℝ), PolyMem2 B R →
        ∀ k (hk : k < B.length), (B[k]'hk).mem (R.getD k 0) := by
      intro B
      induction B with
      | nil => intro R _ k hk; simp at hk
      | cons b bs ih =>
          intro R hmem k hk
          cases R with
          | nil => cases hmem
          | cons x xs =>
              cases k with
              | zero => simpa using hmem.1
              | succ k' => exact ih xs hmem.2 k' (Nat.lt_of_succ_lt_succ hk)
    exact haux avgPolyB avgPoly havg_mem
  have hmul_mem : ∀ k (hk : k < Dtot),
      ((polyMul2 (profSqPoly2 jc W Dp) avgPolyB)[k]'(by rw [hmul_len]; exact hk)).mem (c_mul k) := by
    have hpm := mem_polyMul2 (p := profSqPoly2 jc W Dp) (q := avgPolyB)
      (fp := profSqCoeff jc W) (fq := fun i => avgPoly.getD i 0)
      (Nat.succ_pos Dp) havg_pos
      (profSqPoly2_length jc W Dp) rfl
      (mem_profSqPoly2 jc W Dp) havg_get
    intro k hk
    have h1 := hpm k (by omega)
    have heq : (∑ i ∈ Finset.range (k + 1),
        if i < Dp + 1 ∧ k - i < avgPolyB.length then
          profSqCoeff jc W i * avgPoly.getD (k - i) 0 else 0) = c_mul k := by
      simp only [c_mul, hlen_avg]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases h1' : i < Dp + 1 <;> by_cases h2' : k - i < avgPoly.length <;> simp [h1', h2']
    rw [heq] at h1
    exact h1
  have hprod_mem : ∀ k (hk : k < Dtot),
      (prodPolyB[k]'(by rw [hprod_len]; exact hk)).mem (c k) := by
    intro k hk
    simp only [prodPolyB, polyScale2, List.getElem_map, c]
    exact IBox2.mem_mulFast hscaleB (hmul_mem k hk)
  have herrPt : ∀ j ∈ Finset.Ico a b,
      |g j - ∑ k ∈ Finset.range Dtot, c k * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ k| ≤
        (scale / 4) * (4 * ((trialMesh : ℝ) / (cNorm : ℝ)) * δ_avg +
          profSqErrBound jc W Dp * M_poly) := by
    intro j hj
    set s : ℝ := ((j : ℝ) - (jc : ℝ)) / (W : ℝ)
    have hs : |s| ≤ 1 := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < (W : ℝ) from Nat.cast_pos.mpr hW), div_le_one (Nat.cast_pos.mpr hW)]
      exact hdist j hj
    have hpoly_prod : ∑ k ∈ Finset.range Dtot, c_mul k * s ^ k =
        (∑ i ∈ Finset.range (Dp + 1), profSqCoeff jc W i * s ^ i) *
        evalPoly avgPoly s := by
      have havg_sum : evalPoly avgPoly s = ∑ r ∈ Finset.range avgPoly.length, avgPoly.getD r 0 * s ^ r := by
        rw [evalPoly_eq_sum, Finset.sum_fin_eq_sum_range]
        refine Finset.sum_congr rfl (fun r hr => ?_)
        have hlt : r < avgPoly.length := Finset.mem_range.mp hr
        simp only [hlt, ↓reduceDIte, List.getD_eq_getElem _ 0 hlt]
      rw [havg_sum, Finset.sum_mul_sum]
      have hbi : ∑ k ∈ Finset.range Dtot, c_mul k * s ^ k =
          ∑ p ∈ Finset.range (Dp + 1) ×ˢ Finset.range avgPoly.length,
            profSqCoeff jc W p.1 * s ^ p.1 * (avgPoly.getD p.2 0 * s ^ p.2) := by
        trans (∑ k ∈ Finset.range Dtot, ∑ i ∈ Finset.range (k + 1),
            (if i < Dp + 1 ∧ k - i < avgPoly.length then
              profSqCoeff jc W i * avgPoly.getD (k - i) 0 * s ^ k else 0))
        · refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases h1 : i < Dp + 1 <;> by_cases h2 : k - i < avgPoly.length <;> simp [h1, h2]
        · rw [← Finset.sum_sigma (Finset.range Dtot) (fun k => Finset.range (k + 1))
            (fun q => if q.2 < Dp + 1 ∧ q.1 - q.2 < avgPoly.length then
              profSqCoeff jc W q.2 * avgPoly.getD (q.1 - q.2) 0 * s ^ q.1 else 0)]
          rw [← Finset.sum_filter (s := (Finset.range Dtot).sigma (fun k => Finset.range (k + 1)))
            (p := fun q => q.2 < Dp + 1 ∧ q.1 - q.2 < avgPoly.length)]
          refine Finset.sum_nbij (fun q => (q.2, q.1 - q.2)) ?_ ?_ ?_ ?_
          · intro q hq
            simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_product] at hq ⊢
            exact hq.2
          · intro q1 hq1 q2 hq2 heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hq1 hq2
            simp only [Prod.mk.injEq] at heq
            rcases q1 with ⟨k1, i1⟩; rcases q2 with ⟨k2, i2⟩
            dsimp only at hq1 hq2 heq
            ext
            · dsimp only; omega
            · dsimp only; exact heq_of_eq heq.1
          · intro p hp
            simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp
            refine ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_⟩
            · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]; omega
            · simp
          · intro q hq
            simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hq
            dsimp only
            have hk : q.2 + (q.1 - q.2) = q.1 := by omega
            have hp : s ^ q.1 = s ^ q.2 * s ^ (q.1 - q.2) := by rw [← pow_add, hk]
            rw [hp]; ring
      rw [hbi, Finset.sum_product]
    have hsum_c : ∑ k ∈ Finset.range Dtot, c k * s ^ k =
        (scale / 4) * ((∑ i ∈ Finset.range (Dp + 1), profSqCoeff jc W i * s ^ i) *
          evalPoly avgPoly s) := by
      rw [← hpoly_prod, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by simp only [c]; ring)
    have hg_eq : g j = (scale / 4) * (4 * ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2 * avg j) := by
      simp only [g]; ring
    rw [hg_eq, hsum_c, ← mul_sub, abs_mul, abs_of_nonneg (by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    set P_ex : ℝ := 4 * ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2
    set P_ap : ℝ := ∑ i ∈ Finset.range (Dp + 1), profSqCoeff jc W i * s ^ i
    have hP_err : |P_ex - P_ap| ≤ profSqErrBound jc W Dp := profSq_taylor_abs_le hW hs hr2
    have hP_le : |P_ex| ≤ 4 * ((trialMesh : ℝ) / (cNorm : ℝ)) := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg trialMesh_pos.le cNorm_pos.le)) (sq_nonneg _))]
      exact profSq_le_scale j
    have hsplit : P_ex * avg j - P_ap * evalPoly avgPoly s =
        P_ex * (avg j - evalPoly avgPoly s) + (P_ex - P_ap) * evalPoly avgPoly s := by ring
    rw [hsplit]
    have h1 : |P_ex * (avg j - evalPoly avgPoly s)| ≤ 4 * ((trialMesh : ℝ) / (cNorm : ℝ)) * δ_avg := by
      rw [abs_mul]
      exact mul_le_mul hP_le (hδ_avg j hj) (abs_nonneg _)
        (mul_nonneg (by norm_num) (div_nonneg trialMesh_pos.le cNorm_pos.le))
    have h2 : |(P_ex - P_ap) * evalPoly avgPoly s| ≤ profSqErrBound jc W Dp * M_poly := by
      rw [abs_mul]
      exact mul_le_mul hP_err (hM_poly j hj) (abs_nonneg _)
        (le_trans (abs_nonneg _) hP_err)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  exact ⟨momsFromPoly2_length .., mem_momsFromPoly2 hW hdist hprod_len (by omega) hprod_mem hpows herrPt herrTot⟩

/-- For nonnegative `g`, `∑ j ∈ Ico a b, |g j|` is bounded by `(moms[0].hi) / iScale2`. -/
lemma l1_le_of_nonneg_mom0 {a b jc W : ℕ} {g : ℕ → ℝ} (hg : ∀ j ∈ Finset.Ico a b, 0 ≤ g j)
    {m0 : IBox2} (hm0 : m0.mem (∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ 0))
    {l1Hi : ℤ} (hl1 : m0.hi ≤ l1Hi) :
    ∑ j ∈ Finset.Ico a b, |g j| ≤ (l1Hi : ℝ) / (iScale2 : ℝ) := by
  have heq : ∑ j ∈ Finset.Ico a b, |g j| =
      ∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ 0 :=
    Finset.sum_congr rfl (fun j hj => by rw [abs_of_nonneg (hg j hj), pow_zero, mul_one])
  rw [heq]
  exact hm0.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hl1) iScale2_pos.le)

end CellBlockFromPoly

section JetAlgebra

/-- Real 4-tuple of sequences representing a `CJet11` generating series `(c0, c1, c2, c12)`. -/
abbrev SeqJet11 := (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)

def seqJet11One : SeqJet11 :=
  (fun n => if n = 0 then 1 else 0, fun _ => 0, fun _ => 0, fun _ => 0)

def seqJet11Mul (a b : SeqJet11) : SeqJet11 :=
  (discreteConv a.1 b.1,
   fun n => discreteConv a.1 b.2.1 n + discreteConv a.2.1 b.1 n,
   fun n => discreteConv a.1 b.2.2.1 n + discreteConv a.2.2.1 b.1 n,
   fun n => discreteConv a.1 b.2.2.2 n + discreteConv a.2.1 b.2.2.1 n +
            discreteConv a.2.2.1 b.2.1 n + discreteConv a.2.2.2 b.1 n)

def seqJet11Pow (a : SeqJet11) : ℕ → SeqJet11
  | 0 => seqJet11One
  | k + 1 => seqJet11Mul a (seqJet11Pow a k)

def seqJet11Support (D : ℕ) (a : SeqJet11) : Prop :=
  (∀ n ≥ D, a.1 n = 0) ∧ (∀ n ≥ D, a.2.1 n = 0) ∧
  (∀ n ≥ D, a.2.2.1 n = 0) ∧ (∀ n ≥ D, a.2.2.2 n = 0)

noncomputable def seqJet11Gen (D : ℕ) (a : SeqJet11) (z : ℂ) : CJet11 :=
  ⟨genPoly D a.1 z, genPoly D a.2.1 z, genPoly D a.2.2.1 z, genPoly D a.2.2.2 z⟩

lemma seqJet11Support_one : seqJet11Support 1 seqJet11One := by
  refine ⟨fun n hn => ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  simp [seqJet11One, show n ≠ 0 by omega]

lemma seqJet11Support_mul {D1 D2 : ℕ} {a b : SeqJet11}
    (ha : seqJet11Support D1 a) (hb : seqJet11Support D2 b) :
    seqJet11Support (D1 + D2) (seqJet11Mul a b) := by
  refine ⟨fun n hn => discreteConv_eq_zero_of_support ha.1 hb.1 n hn,
    fun n hn => by
      simp only [seqJet11Mul]
      rw [discreteConv_eq_zero_of_support ha.1 hb.2.1 n hn,
          discreteConv_eq_zero_of_support ha.2.1 hb.1 n hn, add_zero],
    fun n hn => by
      simp only [seqJet11Mul]
      rw [discreteConv_eq_zero_of_support ha.1 hb.2.2.1 n hn,
          discreteConv_eq_zero_of_support ha.2.2.1 hb.1 n hn, add_zero],
    fun n hn => by
      simp only [seqJet11Mul]
      rw [discreteConv_eq_zero_of_support ha.1 hb.2.2.2 n hn,
          discreteConv_eq_zero_of_support ha.2.1 hb.2.2.1 n hn,
          discreteConv_eq_zero_of_support ha.2.2.1 hb.2.1 n hn,
          discreteConv_eq_zero_of_support ha.2.2.2 hb.1 n hn]
      ring⟩

lemma seqJet11Gen_one (z : ℂ) : seqJet11Gen 1 seqJet11One z = CJet11.one := by
  unfold seqJet11Gen seqJet11One CJet11.one genPoly
  simp

private lemma genPoly_add (D : ℕ) (f g : ℕ → ℝ) (z : ℂ) :
    genPoly D (fun n => f n + g n) z = genPoly D f z + genPoly D g z := by
  unfold genPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  push_cast; ring

lemma seqJet11Gen_mul {D1 D2 : ℕ} {a b : SeqJet11}
    (ha : seqJet11Support D1 a) (hb : seqJet11Support D2 b) (z : ℂ) :
    seqJet11Gen (D1 + D2) (seqJet11Mul a b) z =
      (seqJet11Gen D1 a z).mul (seqJet11Gen D2 b z) := by
  unfold seqJet11Gen seqJet11Mul CJet11.mul
  dsimp only
  congr 1
  · exact genPoly_discreteConv_of_support ha.1 hb.1 z
  · rw [genPoly_add, genPoly_discreteConv_of_support ha.1 hb.2.1 z,
      genPoly_discreteConv_of_support ha.2.1 hb.1 z]
  · rw [genPoly_add, genPoly_discreteConv_of_support ha.1 hb.2.2.1 z,
      genPoly_discreteConv_of_support ha.2.2.1 hb.1 z]
  · rw [genPoly_add, genPoly_add, genPoly_add,
      genPoly_discreteConv_of_support ha.1 hb.2.2.2 z,
      genPoly_discreteConv_of_support ha.2.1 hb.2.2.1 z,
      genPoly_discreteConv_of_support ha.2.2.1 hb.2.1 z,
      genPoly_discreteConv_of_support ha.2.2.2 hb.1 z]

lemma seqJet11Support_pow {D : ℕ} {a : SeqJet11} (ha : seqJet11Support D a) (k : ℕ) :
    seqJet11Support (k * D + 1) (seqJet11Pow a k) := by
  induction k with
  | zero => simpa [seqJet11Pow] using seqJet11Support_one
  | succ k ih =>
      have h := seqJet11Support_mul ha ih
      have heq : D + (k * D + 1) = (k + 1) * D + 1 := by ring
      rwa [heq] at h

lemma seqJet11Gen_pow {D : ℕ} {a : SeqJet11} (ha : seqJet11Support D a) (k : ℕ) (z : ℂ) :
    seqJet11Gen (k * D + 1) (seqJet11Pow a k) z = (seqJet11Gen D a z).pow k := by
  induction k with
  | zero => simpa [seqJet11Pow, CJet11.pow] using seqJet11Gen_one z
  | succ k ih =>
      have h := seqJet11Gen_mul ha (seqJet11Support_pow ha k) z
      have heq : D + (k * D + 1) = (k + 1) * D + 1 := by ring
      rw [heq] at h
      simpa [seqJet11Pow, CJet11.pow, ih] using h

/-- Shell `SeqJet11` at exponent `e` truncated to `N`. -/
noncomputable def seqJet11Shell (N : ℕ) (w00 w10 w01 w11 : ℕ → ℝ) (e : ℕ) : SeqJet11 :=
  (fun n => truncSeq N w00 n * (trialCellMidpoint n : ℝ) ^ e,
   fun n => truncSeq N w10 n * (trialCellMidpoint n : ℝ) ^ e,
   fun n => truncSeq N w01 n * (trialCellMidpoint n : ℝ) ^ e,
   fun n => truncSeq N w11 n * (trialCellMidpoint n : ℝ) ^ e)

lemma seqJet11Support_shell (N : ℕ) (w00 w10 w01 w11 : ℕ → ℝ) (e : ℕ) :
    seqJet11Support N (seqJet11Shell N w00 w10 w01 w11 e) := by
  refine ⟨fun n hn => by simp [seqJet11Shell, truncSeq, show ¬n < N by omega],
    fun n hn => by simp [seqJet11Shell, truncSeq, show ¬n < N by omega],
    fun n hn => by simp [seqJet11Shell, truncSeq, show ¬n < N by omega],
    fun n hn => by simp [seqJet11Shell, truncSeq, show ¬n < N by omega]⟩

/-- Sequence-level `CJet11` block product matching `evalCJet11Block d jets B`. -/
noncomputable def seqJet11Block (d N : ℕ) (w00 w10 w01 w11 : ℕ → ℝ) (B : List ℕ) : SeqJet11 :=
  let base := seqJet11Pow (seqJet11Shell N w00 w10 w01 w11 0) (d - B.length)
  B.foldl (fun acc e => seqJet11Mul acc (seqJet11Shell N w00 w10 w01 w11 e)) base

theorem evalCJet11Block_eq_genPoly {d N : ℕ} (w00 w10 w01 w11 : ℕ → ℝ) (B : List ℕ)
    (hB : B.length ≤ d) (z : ℂ) :
    evalCJet11Block d (fun e => seqJet11Gen N (seqJet11Shell N w00 w10 w01 w11 e) z) B =
      genPoly (d * N + 1) (seqJet11Block d N w00 w10 w01 w11 B).2.2.2 z := by
  unfold evalCJet11Block seqJet11Block
  dsimp only
  have hfold : ∀ (L : List ℕ) (k : ℕ) (acc : SeqJet11),
      seqJet11Support (k * N + 1) acc →
      seqJet11Gen ((k + L.length) * N + 1)
        (L.foldl (fun a e => seqJet11Mul a (seqJet11Shell N w00 w10 w01 w11 e)) acc) z =
      L.foldl (fun a e => a.mul (seqJet11Gen N (seqJet11Shell N w00 w10 w01 w11 e) z))
        (seqJet11Gen (k * N + 1) acc z) := by
    intro L
    induction L with
    | nil => intro k acc _; simp
    | cons e rest ih =>
        intro k acc hacc
        simp only [List.foldl_cons, List.length_cons]
        have hstep := seqJet11Gen_mul hacc (seqJet11Support_shell N w00 w10 w01 w11 e) z
        have hsupp := seqJet11Support_mul hacc (seqJet11Support_shell N w00 w10 w01 w11 e)
        have hlen1 : k * N + 1 + N = (k + 1) * N + 1 := by ring
        have hlen2 : (k + 1 + rest.length) * N + 1 = (k + (rest.length + 1)) * N + 1 := by ring
        rw [hlen1] at hstep hsupp
        rw [← hlen2, ih (k + 1) _ hsupp, hstep]
  have hbase_supp := seqJet11Support_pow (seqJet11Support_shell N w00 w10 w01 w11 0) (d - B.length)
  have hbase_gen := seqJet11Gen_pow (seqJet11Support_shell N w00 w10 w01 w11 0) (d - B.length) z
  have hmain := hfold B (d - B.length) _ hbase_supp
  have hd_eq : d - B.length + B.length = d := Nat.sub_add_cancel hB
  rw [hd_eq, hbase_gen] at hmain
  exact (congrArg CJet11.c12 hmain).symm

/-- Real 4-tuple of sequences representing a `CJet3` generating series `(c0, c1, c2, c3)`. -/
abbrev SeqJet3 := (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)

def seqJet3One : SeqJet3 :=
  (fun n => if n = 0 then 1 else 0, fun _ => 0, fun _ => 0, fun _ => 0)

def seqJet3Mul (a b : SeqJet3) : SeqJet3 :=
  (discreteConv a.1 b.1,
   fun n => discreteConv a.1 b.2.1 n + discreteConv a.2.1 b.1 n,
   fun n => discreteConv a.1 b.2.2.1 n + discreteConv a.2.1 b.2.1 n + discreteConv a.2.2.1 b.1 n,
   fun n => discreteConv a.1 b.2.2.2 n + discreteConv a.2.1 b.2.2.1 n +
            discreteConv a.2.2.1 b.2.1 n + discreteConv a.2.2.2 b.1 n)

def seqJet3Pow (a : SeqJet3) : ℕ → SeqJet3
  | 0 => seqJet3One
  | k + 1 => seqJet3Mul a (seqJet3Pow a k)

def seqJet3Support (D : ℕ) (a : SeqJet3) : Prop :=
  (∀ n ≥ D, a.1 n = 0) ∧ (∀ n ≥ D, a.2.1 n = 0) ∧
  (∀ n ≥ D, a.2.2.1 n = 0) ∧ (∀ n ≥ D, a.2.2.2 n = 0)

noncomputable def seqJet3Gen (D : ℕ) (a : SeqJet3) (z : ℂ) : CJet3 :=
  ⟨genPoly D a.1 z, genPoly D a.2.1 z, genPoly D a.2.2.1 z, genPoly D a.2.2.2 z⟩

lemma seqJet3Support_one : seqJet3Support 1 seqJet3One := by
  refine ⟨fun n hn => ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  simp [seqJet3One, show n ≠ 0 by omega]

lemma seqJet3Support_mul {D1 D2 : ℕ} {a b : SeqJet3}
    (ha : seqJet3Support D1 a) (hb : seqJet3Support D2 b) :
    seqJet3Support (D1 + D2) (seqJet3Mul a b) := by
  refine ⟨fun n hn => discreteConv_eq_zero_of_support ha.1 hb.1 n hn,
    fun n hn => by
      simp only [seqJet3Mul]
      rw [discreteConv_eq_zero_of_support ha.1 hb.2.1 n hn,
          discreteConv_eq_zero_of_support ha.2.1 hb.1 n hn, add_zero],
    fun n hn => by
      simp only [seqJet3Mul]
      rw [discreteConv_eq_zero_of_support ha.1 hb.2.2.1 n hn,
          discreteConv_eq_zero_of_support ha.2.1 hb.2.1 n hn,
          discreteConv_eq_zero_of_support ha.2.2.1 hb.1 n hn]
      ring,
    fun n hn => by
      simp only [seqJet3Mul]
      rw [discreteConv_eq_zero_of_support ha.1 hb.2.2.2 n hn,
          discreteConv_eq_zero_of_support ha.2.1 hb.2.2.1 n hn,
          discreteConv_eq_zero_of_support ha.2.2.1 hb.2.1 n hn,
          discreteConv_eq_zero_of_support ha.2.2.2 hb.1 n hn]
      ring⟩

lemma seqJet3Gen_one (z : ℂ) : seqJet3Gen 1 seqJet3One z = CJet3.one := by
  unfold seqJet3Gen seqJet3One CJet3.one genPoly
  simp

lemma seqJet3Gen_mul {D1 D2 : ℕ} {a b : SeqJet3}
    (ha : seqJet3Support D1 a) (hb : seqJet3Support D2 b) (z : ℂ) :
    seqJet3Gen (D1 + D2) (seqJet3Mul a b) z =
      (seqJet3Gen D1 a z).mul (seqJet3Gen D2 b z) := by
  unfold seqJet3Gen seqJet3Mul CJet3.mul
  dsimp only
  congr 1
  · exact genPoly_discreteConv_of_support ha.1 hb.1 z
  · rw [genPoly_add, genPoly_discreteConv_of_support ha.1 hb.2.1 z,
      genPoly_discreteConv_of_support ha.2.1 hb.1 z]
  · rw [genPoly_add, genPoly_add, genPoly_discreteConv_of_support ha.1 hb.2.2.1 z,
      genPoly_discreteConv_of_support ha.2.1 hb.2.1 z,
      genPoly_discreteConv_of_support ha.2.2.1 hb.1 z]
  · rw [genPoly_add, genPoly_add, genPoly_add,
      genPoly_discreteConv_of_support ha.1 hb.2.2.2 z,
      genPoly_discreteConv_of_support ha.2.1 hb.2.2.1 z,
      genPoly_discreteConv_of_support ha.2.2.1 hb.2.1 z,
      genPoly_discreteConv_of_support ha.2.2.2 hb.1 z]

lemma seqJet3Support_pow {D : ℕ} {a : SeqJet3} (ha : seqJet3Support D a) (k : ℕ) :
    seqJet3Support (k * D + 1) (seqJet3Pow a k) := by
  induction k with
  | zero => simpa [seqJet3Pow] using seqJet3Support_one
  | succ k ih =>
      have h := seqJet3Support_mul ha ih
      have heq : D + (k * D + 1) = (k + 1) * D + 1 := by ring
      rwa [heq] at h

lemma seqJet3Gen_pow {D : ℕ} {a : SeqJet3} (ha : seqJet3Support D a) (k : ℕ) (z : ℂ) :
    seqJet3Gen (k * D + 1) (seqJet3Pow a k) z = (seqJet3Gen D a z).pow k := by
  induction k with
  | zero => simpa [seqJet3Pow, CJet3.pow] using seqJet3Gen_one z
  | succ k ih =>
      have h := seqJet3Gen_mul ha (seqJet3Support_pow ha k) z
      have heq : D + (k * D + 1) = (k + 1) * D + 1 := by ring
      rw [heq] at h
      simpa [seqJet3Pow, CJet3.pow, ih] using h

/-- Shell `SeqJet3` at exponent `e` truncated to `N`. -/
noncomputable def seqJet3Shell (N : ℕ) (w0 w1 w2 w3 : ℕ → ℝ) (e : ℕ) : SeqJet3 :=
  (fun n => truncSeq N w0 n * (trialCellMidpoint n : ℝ) ^ e,
   fun n => truncSeq N w1 n * (trialCellMidpoint n : ℝ) ^ e,
   fun n => truncSeq N w2 n * (trialCellMidpoint n : ℝ) ^ e,
   fun n => truncSeq N w3 n * (trialCellMidpoint n : ℝ) ^ e)

lemma seqJet3Support_shell (N : ℕ) (w0 w1 w2 w3 : ℕ → ℝ) (e : ℕ) :
    seqJet3Support N (seqJet3Shell N w0 w1 w2 w3 e) := by
  refine ⟨fun n hn => by simp [seqJet3Shell, truncSeq, show ¬n < N by omega],
    fun n hn => by simp [seqJet3Shell, truncSeq, show ¬n < N by omega],
    fun n hn => by simp [seqJet3Shell, truncSeq, show ¬n < N by omega],
    fun n hn => by simp [seqJet3Shell, truncSeq, show ¬n < N by omega]⟩

/-- Sequence-level `CJet3` block product matching `evalCJet3Block d jets B`. -/
noncomputable def seqJet3Block (d N : ℕ) (w0 w1 w2 w3 : ℕ → ℝ) (B : List ℕ) : SeqJet3 :=
  let base := seqJet3Pow (seqJet3Shell N w0 w1 w2 w3 0) (d - B.length)
  B.foldl (fun acc e => seqJet3Mul acc (seqJet3Shell N w0 w1 w2 w3 e)) base

theorem evalCJet3Block_eq_genPoly {d N : ℕ} (w0 w1 w2 w3 : ℕ → ℝ) (B : List ℕ)
    (hB : B.length ≤ d) (z : ℂ) :
    evalCJet3Block d (fun e => seqJet3Gen N (seqJet3Shell N w0 w1 w2 w3 e) z) B =
      genPoly (d * N + 1) (seqJet3Block d N w0 w1 w2 w3 B).2.2.2 z := by
  unfold evalCJet3Block seqJet3Block
  dsimp only
  have hfold : ∀ (L : List ℕ) (k : ℕ) (acc : SeqJet3),
      seqJet3Support (k * N + 1) acc →
      seqJet3Gen ((k + L.length) * N + 1)
        (L.foldl (fun a e => seqJet3Mul a (seqJet3Shell N w0 w1 w2 w3 e)) acc) z =
      L.foldl (fun a e => a.mul (seqJet3Gen N (seqJet3Shell N w0 w1 w2 w3 e) z))
        (seqJet3Gen (k * N + 1) acc z) := by
    intro L
    induction L with
    | nil => intro k acc _; simp
    | cons e rest ih =>
        intro k acc hacc
        simp only [List.foldl_cons, List.length_cons]
        have hstep := seqJet3Gen_mul hacc (seqJet3Support_shell N w0 w1 w2 w3 e) z
        have hsupp := seqJet3Support_mul hacc (seqJet3Support_shell N w0 w1 w2 w3 e)
        have hlen1 : k * N + 1 + N = (k + 1) * N + 1 := by ring
        have hlen2 : (k + 1 + rest.length) * N + 1 = (k + (rest.length + 1)) * N + 1 := by ring
        rw [hlen1] at hstep hsupp
        rw [← hlen2, ih (k + 1) _ hsupp, hstep]
  have hbase_supp := seqJet3Support_pow (seqJet3Support_shell N w0 w1 w2 w3 0) (d - B.length)
  have hbase_gen := seqJet3Gen_pow (seqJet3Support_shell N w0 w1 w2 w3 0) (d - B.length) z
  have hmain := hfold B (d - B.length) _ hbase_supp
  have hd_eq : d - B.length + B.length = d := Nat.sub_add_cancel hB
  rw [hd_eq, hbase_gen] at hmain
  exact (congrArg CJet3.c3 hmain).symm

end JetAlgebra

end PrimeGap186
