import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsVolterra
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHMomentsEngine

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set

namespace PrimeGap186

section MidpointMomentLift2

/-- Exact `IBox2` enclosure for `trialCellMidpoint jc = (2 * jc + 1) * hNum / (2 * hDen)`. -/
def midpointCenterBox2 (jc : ℕ) : IBox2 :=
  IBox2.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 2624989 * 98304)

/-- Exact `IBox2` enclosure for `W * trialMesh`. -/
def midpointStepBox2 (W : ℕ) : IBox2 :=
  IBox2.ofRat ((W : ℤ) * 2742997) (2624989 * 98304)

lemma mem_midpointCenterBox2 (jc : ℕ) :
    (midpointCenterBox2 jc).mem (trialCellMidpoint jc : ℝ) := by
  unfold midpointCenterBox2
  have hden : (0 : ℤ) < 2 * 2624989 * 98304 := by decide
  have h := IBox2.mem_ofRat ((2 * (jc : ℤ) + 1) * 2742997) hden
  have heq : ((((2 * (jc : ℤ) + 1) * 2742997 : ℤ) : ℝ) / ((2 * 2624989 * 98304 : ℤ) : ℝ)) =
      (trialCellMidpoint jc : ℝ) := by
    unfold trialCellMidpoint trialMesh
    push_cast
    ring
  rwa [heq] at h

lemma mem_midpointStepBox2 (W : ℕ) :
    (midpointStepBox2 W).mem ((W : ℝ) * (trialMesh : ℝ)) := by
  unfold midpointStepBox2
  have hden : (0 : ℤ) < 2624989 * 98304 := by decide
  have h := IBox2.mem_ofRat ((W : ℤ) * 2742997) hden
  have heq : ((((W : ℤ) * 2742997 : ℤ) : ℝ) / ((2624989 * 98304 : ℤ) : ℝ)) =
      ((W : ℝ) * (trialMesh : ℝ)) := by
    unfold trialMesh
    push_cast
    ring
  rwa [heq] at h

private lemma trialCellMidpoint_shift {jc W : ℕ} (hW : 0 < W) (j : ℕ) :
    (trialCellMidpoint j : ℝ) =
      (trialCellMidpoint jc : ℝ) + ((W : ℝ) * (trialMesh : ℝ)) * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) := by
  have hWR : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
  unfold trialCellMidpoint
  push_cast
  field_simp [hWR]
  ring

/-- Binomial lifting of `e = 0` `IBox2` block moments `moms` to the `e`-th midpoint-power moment
`∑ j ∈ Ico a b, g j * (trialCellMidpoint j)^e * ((j - jc) / W)^p`. -/
def liftMidpointMomentBox2 (jc W e p : ℕ) (moms : List IBox2) : IBox2 :=
  let tcB := midpointCenterBox2 jc
  let stB := midpointStepBox2 W
  (List.range (e + 1)).foldl (fun acc k =>
    let coeff := (IBox2.ofInt (Nat.choose e k : ℤ)).mulFast
      ((tcB.pow (e - k)).mulFast (stB.pow k))
    acc.add (coeff.mulFast (moms.getD (p + k) (IBox2.ofInt 0))))
    (IBox2.ofInt 0)

/-- Lift an entire `P`-entry moment list `moms` (of length `≥ P + e`) to midpoint power `e`. -/
def liftMidpointMoments2 (jc W e P : ℕ) (moms : List IBox2) : List IBox2 :=
  (List.range P).map (fun p => liftMidpointMomentBox2 jc W e p moms)

lemma liftMidpointMoments2_length (jc W e P : ℕ) (moms : List IBox2) :
    (liftMidpointMoments2 jc W e P moms).length = P := by
  simp [liftMidpointMoments2]

private lemma foldl_liftMidpoint_mem {a b jc W e p : ℕ} {g : ℕ → ℝ} {moms : List IBox2}
    (hmoms_len : p + e < moms.length)
    (hmoms : ∀ q (hq : q < moms.length),
      (moms[q]'hq).mem (∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ q)) :
    ∀ n (hn : n ≤ e + 1),
      ((List.range n).foldl (fun acc k =>
        let coeff := (IBox2.ofInt (Nat.choose e k : ℤ)).mulFast
          (((midpointCenterBox2 jc).pow (e - k)).mulFast ((midpointStepBox2 W).pow k))
        acc.add (coeff.mulFast (moms.getD (p + k) (IBox2.ofInt 0))))
        (IBox2.ofInt 0)).mem
        (∑ k ∈ Finset.range n,
          (Nat.choose e k : ℝ) * (trialCellMidpoint jc : ℝ) ^ (e - k) *
            ((W : ℝ) * (trialMesh : ℝ)) ^ k *
            (∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ (p + k)))
  | 0, _ => by
      simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty]
      exact IBox2.mem_ofInt 0
  | n + 1, hn => by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
      have ih := foldl_liftMidpoint_mem (a := a) (b := b) (jc := jc) (W := W) (e := e) (p := p)
        hmoms_len hmoms n (by omega)
      have hch : (IBox2.ofInt (Nat.choose e n : ℤ)).mem (Nat.choose e n : ℝ) := by
        simpa using IBox2.mem_ofInt (Nat.choose e n : ℤ)
      have htc : ((midpointCenterBox2 jc).pow (e - n)).mem ((trialCellMidpoint jc : ℝ) ^ (e - n)) :=
        IBox2.mem_pow (mem_midpointCenterBox2 jc) (e - n)
      have hst : ((midpointStepBox2 W).pow n).mem (((W : ℝ) * (trialMesh : ℝ)) ^ n) :=
        IBox2.mem_pow (mem_midpointStepBox2 W) n
      have hcoeff : ((IBox2.ofInt (Nat.choose e n : ℤ)).mulFast
          (((midpointCenterBox2 jc).pow (e - n)).mulFast ((midpointStepBox2 W).pow n))).mem
          ((Nat.choose e n : ℝ) * ((trialCellMidpoint jc : ℝ) ^ (e - n) * ((W : ℝ) * (trialMesh : ℝ)) ^ n)) :=
        IBox2.mem_mulFast hch (IBox2.mem_mulFast htc hst)
      have hq : p + n < moms.length := by omega
      have hmom_n : (moms.getD (p + n) (IBox2.ofInt 0)).mem
          (∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ (p + n)) := by
        rw [List.getD_eq_getElem _ _ hq]
        exact hmoms (p + n) hq
      have hterm := IBox2.mem_mulFast hcoeff hmom_n
      have heq : (Nat.choose e n : ℝ) * ((trialCellMidpoint jc : ℝ) ^ (e - n) * ((W : ℝ) * (trialMesh : ℝ)) ^ n) *
            (∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ (p + n)) =
          (Nat.choose e n : ℝ) * (trialCellMidpoint jc : ℝ) ^ (e - n) * ((W : ℝ) * (trialMesh : ℝ)) ^ n *
            (∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ (p + n)) := by ring
      rw [heq] at hterm
      exact IBox2.mem_add ih hterm

/-- Soundness of `liftMidpointMomentBox2` for any `e` and `p`. -/
theorem mem_liftMidpointMomentBox2 {a b jc W e p : ℕ} (hW : 0 < W)
    {g : ℕ → ℝ} {moms : List IBox2}
    (hmoms_len : p + e < moms.length)
    (hmoms : ∀ q (hq : q < moms.length),
      (moms[q]'hq).mem (∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ q)) :
    (liftMidpointMomentBox2 jc W e p moms).mem
      (∑ j ∈ Finset.Ico a b, g j * (trialCellMidpoint j : ℝ) ^ e *
        (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ p) := by
  have h1 := foldl_liftMidpoint_mem (a := a) (b := b) (jc := jc) (W := W) (e := e) (p := p)
    hmoms_len hmoms (e + 1) (le_refl _)
  have heq : ∑ k ∈ Finset.range (e + 1),
        (Nat.choose e k : ℝ) * (trialCellMidpoint jc : ℝ) ^ (e - k) *
          ((W : ℝ) * (trialMesh : ℝ)) ^ k *
          (∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ (p + k)) =
      ∑ j ∈ Finset.Ico a b, g j * (trialCellMidpoint j : ℝ) ^ e *
        (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ p := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [trialCellMidpoint_shift hW j]
    rw [add_comm (trialCellMidpoint jc : ℝ), add_pow]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [mul_pow, pow_add]
    ring
  rw [heq] at h1
  exact h1

end MidpointMomentLift2

section DensityPolyBlockCert

/-- Scale an `IBox2` polynomial by `1 / 4` (converting `4 * (trialMesh / cNorm) * prof^2`
into `(trialMesh / cNorm) * prof^2`). -/
def scaleQuarterPoly2 (poly : List IBox2) : List IBox2 :=
  poly.map (fun b => (IBox2.ofRat 1 4).mulFast b)

lemma scaleQuarterPoly2_length (poly : List IBox2) :
    (scaleQuarterPoly2 poly).length = poly.length := by
  simp [scaleQuarterPoly2]

/-- Certify `e = 0` `IBox2` moments of `(w j / cNorm) * (trialProfileValue j)^2` on `[a, b)`
when `(w j / trialMesh)` is approximated by a certified `IBox2` polynomial `densPoly` of length
`Dd` with pointwise error `≤ errD` and `|w j / trialMesh| ≤ wMax`. -/
theorem certify_density_poly_block2 {a b jc W P Dp Dd : ℕ}
    {w : ℕ → ℝ} {cd : ℕ → ℝ} {densPoly pows boxes : List IBox2} {errTot : ℤ}
    (hW : 0 < W) (hDd : 0 < Dd)
    (hdist : ∀ j ∈ Finset.Ico a b, |(j : ℝ) - (jc : ℝ)| ≤ (W : ℝ))
    (hr2 : (907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) /
      (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ)) < 1)
    (hdens_len : densPoly.length = Dd)
    (hdens : ∀ k (hk : k < Dd), (densPoly[k]'(by omega)).mem (cd k))
    (hpows_len : P + (Dp + Dd) ≤ pows.length)
    (hpows : ∀ q (hq : q < P + (Dp + Dd)),
      (pows[q]'(by omega)).mem
        (∑ j ∈ Finset.Ico a b, (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ q))
    {errD wMax : ℝ}
    (hwMax : ∀ j ∈ Finset.Ico a b, |w j / (trialMesh : ℝ)| ≤ wMax)
    (herrD : ∀ j ∈ Finset.Ico a b,
      |w j / (trialMesh : ℝ) - ∑ k ∈ Finset.range Dd, cd k * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ k| ≤ errD)
    (herrTot : ((b - a : ℕ) : ℝ) *
      ((1 / 4 : ℝ) * (wMax * profSqErrBound jc W Dp +
        errD * (4 * ((trialMesh : ℝ) / (cNorm : ℝ)) + profSqErrBound jc W Dp))) ≤
      (errTot : ℝ) / (iScale2 : ℝ))
    (hchk : checkBoxListSub
      (momsFromPoly2 (scaleQuarterPoly2 (polyMul2 (profSqPoly2 jc W Dp) densPoly)) pows P errTot)
      boxes = true) :
    boxes.length = P ∧
    ∀ p (hp : p < boxes.length),
      (boxes[p]'hp).mem
        (∑ j ∈ Finset.Ico a b,
          (w j / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2 *
            (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ p) := by
  set D : ℕ := Dp + Dd
  have hD_eq : (Dp + 1) + Dd - 1 = D := by omega
  let prodPoly : List IBox2 := polyMul2 (profSqPoly2 jc W Dp) densPoly
  have hprod_len : prodPoly.length = D := by
    dsimp only [prodPoly]
    rw [polyMul2_length (by rw [profSqPoly2_length]; omega) (by rw [hdens_len]; omega),
      profSqPoly2_length, hdens_len]
    omega
  let qPoly : List IBox2 := scaleQuarterPoly2 prodPoly
  have hqPoly_len : qPoly.length = D := by
    rw [scaleQuarterPoly2_length, hprod_len]
  let cProd : ℕ → ℝ := fun k =>
    (1 / 4 : ℝ) * ∑ i ∈ Finset.range (k + 1),
      if i < Dp + 1 ∧ k - i < Dd then profSqCoeff jc W i * cd (k - i) else 0
  have hqPoly_mem : ∀ k (hk : k < D), (qPoly[k]'(by omega)).mem (cProd k) := by
    intro k hk
    simp only [qPoly, scaleQuarterPoly2, List.getElem_map]
    have hq4 : (IBox2.ofRat 1 4).mem (1 / 4 : ℝ) := by
      simpa using IBox2.mem_ofRat (num := 1) (den := 4) (by decide)
    have hpm := mem_polyMul2 (p := profSqPoly2 jc W Dp) (q := densPoly)
      (fp := profSqCoeff jc W) (fq := cd) (D1 := Dp + 1) (D2 := Dd)
      (by omega) hDd (profSqPoly2_length jc W Dp) hdens_len
      (mem_profSqPoly2 jc W Dp) hdens k (by omega)
    exact IBox2.mem_mulFast hq4 hpm
  have hpt : ∀ j ∈ Finset.Ico a b,
      |(w j / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2 -
        ∑ k ∈ Finset.range D, cProd k * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ k| ≤
      (1 / 4 : ℝ) * (wMax * profSqErrBound jc W Dp +
        errD * (4 * ((trialMesh : ℝ) / (cNorm : ℝ)) + profSqErrBound jc W Dp)) := by
    intro j hj
    set s : ℝ := ((j : ℝ) - (jc : ℝ)) / (W : ℝ)
    have hs : |s| ≤ 1 := by
      rw [abs_div, abs_of_pos (Nat.cast_pos.mpr hW : (0 : ℝ) < (W : ℝ)), div_le_one (Nat.cast_pos.mpr hW : (0 : ℝ) < (W : ℝ))]
      exact hdist j hj
    set A : ℝ := 4 * ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2
    set PA : ℝ := ∑ k ∈ Finset.range (Dp + 1), profSqCoeff jc W k * s ^ k
    set B : ℝ := w j / (trialMesh : ℝ)
    set PB : ℝ := ∑ k ∈ Finset.range Dd, cd k * s ^ k
    have hA_err : |A - PA| ≤ profSqErrBound jc W Dp := profSq_taylor_abs_le hW hs hr2
    have hB_err : |B - PB| ≤ errD := herrD j hj
    have hPA_abs : |PA| ≤ 4 * ((trialMesh : ℝ) / (cNorm : ℝ)) + profSqErrBound jc W Dp := by
      have hA_le : |A| ≤ 4 * ((trialMesh : ℝ) / (cNorm : ℝ)) := by
        have hA_nn : 0 ≤ A := by
          have hh := trialMesh_pos
          have hc : (0 : ℝ) < (cNorm : ℝ) := by unfold cNorm; norm_num
          positivity
        rw [abs_of_nonneg hA_nn]
        have hps := profSq_le_scale j
        exact hps
      have htri : |PA| ≤ |A| + |A - PA| := by
        calc |PA| = |A - (A - PA)| := by congr 1; ring
          _ ≤ |A| + |A - PA| := abs_sub A (A - PA)
      linarith
    have hprod_eq : ∑ k ∈ Finset.range D, cProd k * s ^ k = (1 / 4 : ℝ) * (PA * PB) := by
      have hcauchy := poly_cauchy_mul_eval (p := profSqCoeff jc W) (q := cd)
        (D1 := Dp + 1) (D2 := Dd) (by omega) hDd s
      rw [hD_eq] at hcauchy
      dsimp only [cProd, PA, PB]
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, ← hcauchy]
    have htarget_eq : (w j / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2 = (1 / 4 : ℝ) * (A * B) := by
      dsimp only [A, B]
      have hh : (trialMesh : ℝ) ≠ 0 := trialMesh_pos.ne'
      field_simp [hh]
    rw [htarget_eq, hprod_eq, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hsplit : A * B - PA * PB = B * (A - PA) + (B - PB) * PA := by ring
    rw [hsplit]
    calc |B * (A - PA) + (B - PB) * PA|
        ≤ |B * (A - PA)| + |(B - PB) * PA| := abs_add_le _ _
      _ = |B| * |A - PA| + |B - PB| * |PA| := by rw [abs_mul, abs_mul]
      _ ≤ wMax * profSqErrBound jc W Dp + errD * (4 * ((trialMesh : ℝ) / (cNorm : ℝ)) + profSqErrBound jc W Dp) :=
          add_le_add
            (mul_le_mul (hwMax j hj) hA_err (abs_nonneg _) (le_trans (abs_nonneg _) (hwMax j hj)))
            (mul_le_mul hB_err hPA_abs (abs_nonneg _) (le_trans (abs_nonneg _) hB_err))
  have hmoms := mem_momsFromPoly2 (a := a) (b := b) (jc := jc) (W := W) (P := P) (D := D)
    hW hdist hqPoly_len hpows_len hqPoly_mem hpows hpt herrTot
  have hlen_c : (momsFromPoly2 qPoly pows P errTot).length = P := momsFromPoly2_length qPoly pows P errTot
  have hsub := checkBoxListSub_sound hchk
  have hlen_b : boxes.length = P := by
    rw [← hsub.1, hlen_c]
  refine ⟨hlen_b, fun p hp => ?_⟩
  exact hsub.2 p (by omega) _ (hmoms p (by omega))

/-- Special-case low-cell certifier: on `[a, b)` where `b * trialMesh ≤ a_cut` (so
`kind0Weight0 a_cut c θ j = trialMesh`), directly certifies `(kind0Weight0 / cNorm) * prof^2`
moments using `profSqPoly2` alone. -/
theorem certify_low_kind0_block2 {a_cut c θ : ℝ} (ha_cut : 0 < a_cut) (hac : a_cut ≤ c)
    (hc : c ≤ (trialLargestCap : ℝ)) {a b jc W P Dp : ℕ}
    {pows boxes : List IBox2} {errTot : ℤ}
    (hW : 0 < W)
    (hb_le : (b : ℝ) * (trialMesh : ℝ) ≤ a_cut)
    (hdist : ∀ j ∈ Finset.Ico a b, |(j : ℝ) - (jc : ℝ)| ≤ (W : ℝ))
    (hr2 : (907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) /
      (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ)) < 1)
    (hpows_len : P + (Dp + 1) ≤ pows.length)
    (hpows : ∀ q (hq : q < P + (Dp + 1)),
      (pows[q]'(by omega)).mem
        (∑ j ∈ Finset.Ico a b, (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ q))
    (herrTot : ((b - a : ℕ) : ℝ) * ((1 / 4 : ℝ) * profSqErrBound jc W Dp) ≤
      (errTot : ℝ) / (iScale2 : ℝ))
    (hchk : checkBoxListSub
      (momsFromPoly2 (scaleQuarterPoly2 (profSqPoly2 jc W Dp)) pows P errTot)
      boxes = true) :
    boxes.length = P ∧
    ∀ p (hp : p < boxes.length),
      (boxes[p]'hp).mem
        (∑ j ∈ Finset.Ico a b,
          (kind0Weight0 a_cut c θ j / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2 *
            (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ p) := by
  let qPoly : List IBox2 := scaleQuarterPoly2 (profSqPoly2 jc W Dp)
  have hqPoly_len : qPoly.length = Dp + 1 := by
    rw [scaleQuarterPoly2_length, profSqPoly2_length]
  have hqPoly_mem : ∀ k (hk : k < Dp + 1), (qPoly[k]'(by omega)).mem ((1 / 4 : ℝ) * profSqCoeff jc W k) := by
    intro k hk
    simp only [qPoly, scaleQuarterPoly2, List.getElem_map]
    have hq4 : (IBox2.ofRat 1 4).mem (1 / 4 : ℝ) := by
      simpa using IBox2.mem_ofRat (num := 1) (den := 4) (by decide)
    exact IBox2.mem_mulFast hq4 (mem_profSqPoly2 jc W Dp k hk)
  have hpt : ∀ j ∈ Finset.Ico a b,
      |(kind0Weight0 a_cut c θ j / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2 -
        ∑ k ∈ Finset.range (Dp + 1),
          ((1 / 4 : ℝ) * profSqCoeff jc W k) * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ k| ≤
      (1 / 4 : ℝ) * profSqErrBound jc W Dp := by
    intro j hj
    have hj_lt : j + 1 ≤ b := (Finset.mem_Ico.mp hj).2
    have hj_mesh : ((j : ℝ) + 1) * (trialMesh : ℝ) ≤ a_cut := by
      have h1 : ((j : ℝ) + 1) ≤ (b : ℝ) := by exact_mod_cast hj_lt
      exact (mul_le_mul_of_nonneg_right h1 trialMesh_pos.le).trans hb_le
    rw [kind0Weight0_eq_mesh_of_le ha_cut hac hc hj_mesh]
    have hs : |((j : ℝ) - (jc : ℝ)) / (W : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos (Nat.cast_pos.mpr hW : (0 : ℝ) < (W : ℝ)), div_le_one (Nat.cast_pos.mpr hW : (0 : ℝ) < (W : ℝ))]
      exact hdist j hj
    have hsum : ∑ k ∈ Finset.range (Dp + 1),
        ((1 / 4 : ℝ) * profSqCoeff jc W k) * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ k =
        (1 / 4 : ℝ) * ∑ k ∈ Finset.range (Dp + 1),
          profSqCoeff jc W k * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ k := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    have htarget : ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2 =
        (1 / 4 : ℝ) * (4 * ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2) := by ring
    rw [htarget, hsum, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    exact mul_le_mul_of_nonneg_left (profSq_taylor_abs_le hW hs hr2) (by norm_num)
  have hmoms := mem_momsFromPoly2 (a := a) (b := b) (jc := jc) (W := W) (P := P) (D := Dp + 1)
    hW hdist hqPoly_len hpows_len hqPoly_mem hpows hpt herrTot
  have hlen_c : (momsFromPoly2 qPoly pows P errTot).length = P := momsFromPoly2_length qPoly pows P errTot
  have hsub := checkBoxListSub_sound hchk
  have hlen_b : boxes.length = P := by
    rw [← hsub.1, hlen_c]
  refine ⟨hlen_b, fun p hp => ?_⟩
  exact hsub.2 p (by omega) _ (hmoms p (by omega))

end DensityPolyBlockCert

section AbelTailBound

/-- Elementary Abel summation-by-parts identity for a finite geometric sum with complex ratio `z`. -/
lemma abel_sum_identity (N : ℕ) (a : ℕ → ℝ) (z : ℂ) :
    (1 - z) * (∑ j ∈ Finset.range (N + 1), (a j : ℂ) * z ^ j) =
      (a 0 : ℂ) - (a N : ℂ) * z ^ (N + 1) +
        ∑ j ∈ Finset.range N, ((a (j + 1) : ℂ) - (a j : ℂ)) * z ^ (j + 1) := by
  induction N with
  | zero =>
      simp; ring
  | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
      push_cast
      ring

/-- First-order Abel norm bound for a nonnegative antitone sequence `a` on `[0, N]` with `‖z‖ = 1`
and `z ≠ 1`: `‖∑ j ∈ range (N + 1), a j * z ^ j‖ ≤ 2 * a 0 / ‖1 - z‖`. -/
theorem abel_antitone_norm_le {N : ℕ} {a : ℕ → ℝ} {z : ℂ}
    (ha_nn : ∀ j ≤ N, 0 ≤ a j) (ha_anti : ∀ j < N, a (j + 1) ≤ a j)
    (hz_norm : ‖z‖ = 1) (hz_ne : z ≠ 1) :
    ‖∑ j ∈ Finset.range (N + 1), (a j : ℂ) * z ^ j‖ ≤ 2 * a 0 / ‖1 - z‖ := by
  have h1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne.symm)
  rw [le_div_iff₀ h1z_pos, mul_comm, ← norm_mul, abel_sum_identity]
  have htri : ‖(a 0 : ℂ) - (a N : ℂ) * z ^ (N + 1) +
        ∑ j ∈ Finset.range N, ((a (j + 1) : ℂ) - (a j : ℂ)) * z ^ (j + 1)‖ ≤
      ‖(a 0 : ℂ)‖ + ‖(a N : ℂ) * z ^ (N + 1)‖ +
        ∑ j ∈ Finset.range N, ‖((a (j + 1) : ℂ) - (a j : ℂ)) * z ^ (j + 1)‖ := by
    calc _ ≤ ‖(a 0 : ℂ) - (a N : ℂ) * z ^ (N + 1)‖ +
            ‖∑ j ∈ Finset.range N, ((a (j + 1) : ℂ) - (a j : ℂ)) * z ^ (j + 1)‖ := norm_add_le _ _
      _ ≤ (‖(a 0 : ℂ)‖ + ‖(a N : ℂ) * z ^ (N + 1)‖) +
            ∑ j ∈ Finset.range N, ‖((a (j + 1) : ℂ) - (a j : ℂ)) * z ^ (j + 1)‖ :=
          add_le_add (norm_sub_le _ _) (norm_sum_le _ _)
  have ha0 : ‖(a 0 : ℂ)‖ = a 0 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (ha_nn 0 (Nat.zero_le N))]
  have haN : ‖(a N : ℂ) * z ^ (N + 1)‖ = a N := by
    rw [norm_mul, norm_pow, hz_norm, one_pow, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (ha_nn N (le_refl N))]
  have hdiff_sum : ∑ j ∈ Finset.range N, ‖((a (j + 1) : ℂ) - (a j : ℂ)) * z ^ (j + 1)‖ = a 0 - a N := by
    have hterm : ∀ j ∈ Finset.range N,
        ‖((a (j + 1) : ℂ) - (a j : ℂ)) * z ^ (j + 1)‖ = a j - a (j + 1) := by
      intro j hj
      rw [norm_mul, norm_pow, hz_norm, one_pow, mul_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (ha_anti j (Finset.mem_range.mp hj)))]
      ring
    rw [Finset.sum_congr rfl hterm]
    have htele : ∀ n : ℕ, ∑ j ∈ Finset.range n, (a j - a (j + 1)) = a 0 - a n := by
      intro n
      induction n with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    exact htele N
  calc _ ≤ _ := htri
    _ = a 0 + a N + (a 0 - a N) := by rw [ha0, haN, hdiff_sum]
    _ = 2 * a 0 := by ring

end AbelTailBound

end PrimeGap186
