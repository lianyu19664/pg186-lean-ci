import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.ConvolutionCert
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.CellReduction
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.NormalizerBounds

open scoped BigOperators
open MeasureTheory

namespace PrimeGap186

section FastTranscendentals

/-- Repeated squaring of an `IBox` using `IBox.mulFast`: computes `a ^ (2 ^ k)`. -/
def IBox.sqPow : ℕ → IBox → IBox
  | 0, a => a
  | k + 1, a => IBox.sqPow k (a.mulFast a)

lemma IBox.mem_sqPow : ∀ (k : ℕ) {x : ℝ} {a : IBox}, a.mem x → (a.sqPow k).mem (x ^ (2 ^ k))
  | 0, x, a, hx => by simpa only [IBox.sqPow, pow_zero, pow_one] using hx
  | k + 1, x, a, hx => by
      have hsq : (a.mulFast a).mem (x * x) := IBox.mem_mulFast hx hx
      have h := IBox.mem_sqPow k hsq
      have heq : (x * x) ^ (2 ^ k) = x ^ (2 ^ (k + 1)) := by
        rw [← sq, ← pow_mul, pow_succ', mul_comm]
      rw [heq] at h
      exact h

/-- `IBox` enclosure of `Real.exp x` via `k`-step halving (`x / 2^k`) + `expTiny` + `sqPow`. -/
def IBox.expHalve (k : ℕ) (a : IBox) : IBox :=
  let d : ℕ := 2 ^ k
  let half : IBox := ⟨fdivNat a.lo d, cdivNat a.hi d⟩
  (half.expTiny).sqPow k

lemma IBox.mem_expHalve (k : ℕ) {x : ℝ} {a : IBox} (hx : a.mem x)
    (hsmall : |x / ((2 ^ k : ℕ) : ℝ)| ≤ 1 / 1000) :
    (a.expHalve k).mem (Real.exp x) := by
  unfold IBox.expHalve
  set d : ℕ := 2 ^ k
  have hd_pos : 0 < d := pow_pos (by decide) k
  have hdr_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hs_pos : (0 : ℝ) < (iScale : ℝ) := by exact_mod_cast iScale_pos
  have hhalf : (⟨fdivNat a.lo d, cdivNat a.hi d⟩ : IBox).mem (x / (d : ℝ)) := by
    unfold IBox.mem at hx ⊢
    constructor
    · rw [fdivNat_eq_ediv a.lo hd_pos]
      have hle : ((a.lo / (d : ℤ) : ℤ) : ℝ) * (d : ℝ) ≤ (a.lo : ℝ) := by
        exact_mod_cast Int.ediv_mul_le a.lo (by exact_mod_cast hd_pos.ne')
      have h1 : ((a.lo / (d : ℤ) : ℤ) : ℝ) / (iScale : ℝ) ≤ (a.lo : ℝ) / (iScale : ℝ) / (d : ℝ) := by
        rw [div_div, div_le_div_iff₀ hs_pos (mul_pos hs_pos hdr_pos)]
        nlinarith only [hle, hs_pos]
      exact h1.trans (div_le_div_of_nonneg_right hx.1 hdr_pos.le)
    · rw [cdivNat_eq_intDivCeil a.hi hd_pos]
      have hge : (a.hi : ℝ) ≤ ((intDivCeil a.hi (d : ℤ) : ℤ) : ℝ) * (d : ℝ) := by
        unfold intDivCeil
        have h1 := Int.ediv_mul_le (-a.hi) (by exact_mod_cast hd_pos.ne' : (d : ℤ) ≠ 0)
        have h1r : (((-a.hi) / (d : ℤ) : ℤ) : ℝ) * (d : ℝ) ≤ (-a.hi : ℝ) := by exact_mod_cast h1
        push_cast
        linarith only [h1r]
      have h2 : (a.hi : ℝ) / (iScale : ℝ) / (d : ℝ) ≤ ((intDivCeil a.hi (d : ℤ) : ℤ) : ℝ) / (iScale : ℝ) := by
        rw [div_div, div_le_div_iff₀ (mul_pos hs_pos hdr_pos) hs_pos]
        nlinarith only [hge, hs_pos]
      exact (div_le_div_of_nonneg_right hx.2 hdr_pos.le).trans h2
  have hexp := IBox.mem_expTiny hhalf hsmall
  have hsq := IBox.mem_sqPow k hexp
  have heq : (Real.exp (x / (d : ℝ))) ^ d = Real.exp x := by
    rw [← Real.exp_nat_mul]
    refine congrArg Real.exp ?_
    field_simp [hdr_pos.ne']
  rw [heq] at hsq
  exact hsq

/-- `IBox` enclosure of `(Real.cos u, Real.sin u)` for small `0 ≤ u ≤ 1/16` via Taylor 4/5. -/
def IBox.cosSinTiny (u : IBox) : IBox × IBox :=
  let u2 := u.mulFast u
  let u3 := u2.mulFast u
  let u4 := u2.mulFast u2
  let u5 := u4.mulFast u
  let u6 := u4.mulFast u2
  let u7 := u6.mulFast u
  let one := IBox.ofInt 1
  let cPoly := (one.sub (u2.mulFast (IBox.ofRat 1 2))).add (u4.mulFast (IBox.ofRat 1 24))
  let sPoly := (u.sub (u3.mulFast (IBox.ofRat 1 6))).add (u5.mulFast (IBox.ofRat 1 120))
  let cErr := cdivNat (intMaxFast (Int.neg u6.lo) u6.hi) 720 + 1
  let sErr := cdivNat (intMaxFast (Int.neg u7.lo) u7.hi) 5040 + 1
  (cPoly.widen cErr, sPoly.widen sErr)

/-- Double-angle iteration: `(cos u, sin u) ↦ (cos (2^k * u), sin (2^k * u))`. -/
def IBox.doubleAngle : ℕ → IBox × IBox → IBox × IBox
  | 0, p => p
  | k + 1, (c, s) =>
      let two := IBox.ofInt 2
      let one := IBox.ofInt 1
      let c2 := (two.mulFast (c.mulFast c)).sub one
      let s2 := two.mulFast (s.mulFast c)
      IBox.doubleAngle k (c2, s2)

lemma IBox.mem_doubleAngle : ∀ (k : ℕ) {x : ℝ} {c s : IBox},
    c.mem (Real.cos x) → s.mem (Real.sin x) →
    let p := IBox.doubleAngle k (c, s)
    p.1.mem (Real.cos (((2 ^ k : ℕ) : ℝ) * x)) ∧ p.2.mem (Real.sin (((2 ^ k : ℕ) : ℝ) * x))
  | 0, x, c, s, hc, hs => by simpa only [IBox.doubleAngle, pow_zero, Nat.cast_one, one_mul] using ⟨hc, hs⟩
  | k + 1, x, c, s, hc, hs => by
      have h2 : (IBox.ofInt 2).mem (2 : ℝ) := by simpa only [Int.cast_ofNat] using IBox.mem_ofInt 2
      have h1 : (IBox.ofInt 1).mem (1 : ℝ) := by simpa only [Int.cast_one] using IBox.mem_ofInt 1
      have hc2 : (((IBox.ofInt 2).mulFast (c.mulFast c)).sub (IBox.ofInt 1)).mem (Real.cos (2 * x)) := by
        have h := IBox.mem_sub (IBox.mem_mulFast h2 (IBox.mem_mulFast hc hc)) h1
        have heq : 2 * (Real.cos x * Real.cos x) - 1 = Real.cos (2 * x) := by
          rw [Real.cos_two_mul]; ring
        rw [heq] at h
        exact h
      have hs2 : ((IBox.ofInt 2).mulFast (s.mulFast c)).mem (Real.sin (2 * x)) := by
        have h := IBox.mem_mulFast h2 (IBox.mem_mulFast hs hc)
        have heq : 2 * (Real.sin x * Real.cos x) = Real.sin (2 * x) := by
          rw [Real.sin_two_mul]; ring
        rw [heq] at h
        exact h
      have hrec := IBox.mem_doubleAngle k hc2 hs2
      have harg : ((2 ^ k : ℕ) : ℝ) * (2 * x) = ((2 ^ (k + 1) : ℕ) : ℝ) * x := by
        push_cast; ring
      rw [harg] at hrec
      exact hrec

lemma IBox.mem_cosSinTiny {x : ℝ} {u : IBox} (hx0 : 0 ≤ x) (hu : u.mem x) :
    let p := u.cosSinTiny
    p.1.mem (Real.cos x) ∧ p.2.mem (Real.sin x) := by
  unfold IBox.cosSinTiny
  have h2 : (u.mulFast u).mem (x ^ 2) := by rw [sq]; exact IBox.mem_mulFast hu hu
  have h3 : ((u.mulFast u).mulFast u).mem (x ^ 3) := by rw [pow_succ]; exact IBox.mem_mulFast h2 hu
  have h4 : ((u.mulFast u).mulFast (u.mulFast u)).mem (x ^ 4) := by
    have : x ^ 4 = x ^ 2 * x ^ 2 := by ring
    rw [this]; exact IBox.mem_mulFast h2 h2
  have h5 : (((u.mulFast u).mulFast (u.mulFast u)).mulFast u).mem (x ^ 5) := by
    rw [pow_succ]; exact IBox.mem_mulFast h4 hu
  have h6 : (((u.mulFast u).mulFast (u.mulFast u)).mulFast (u.mulFast u)).mem (x ^ 6) := by
    have : x ^ 6 = x ^ 4 * x ^ 2 := by ring
    rw [this]; exact IBox.mem_mulFast h4 h2
  have h7 : ((((u.mulFast u).mulFast (u.mulFast u)).mulFast (u.mulFast u)).mulFast u).mem (x ^ 7) := by
    rw [pow_succ]; exact IBox.mem_mulFast h6 hu
  have h1 : (IBox.ofInt 1).mem (1 : ℝ) := by simpa only [Int.cast_one] using IBox.mem_ofInt 1
  have hcPoly : (((IBox.ofInt 1).sub ((u.mulFast u).mulFast (IBox.ofRat 1 2))).add
      (((u.mulFast u).mulFast (u.mulFast u)).mulFast (IBox.ofRat 1 24))).mem
      (1 - x ^ 2 / 2 + x ^ 4 / 24) := by
    have hr2 : (IBox.ofRat 1 2).mem ((1 : ℝ) / 2) := by
      simpa only [Int.cast_one, Int.cast_ofNat] using IBox.mem_ofRat 1 (den := 2) (by decide)
    have hr24 : (IBox.ofRat 1 24).mem ((1 : ℝ) / 24) := by
      simpa only [Int.cast_one, Int.cast_ofNat] using IBox.mem_ofRat 1 (den := 24) (by decide)
    have h := IBox.mem_add (IBox.mem_sub h1 (IBox.mem_mulFast h2 hr2)) (IBox.mem_mulFast h4 hr24)
    have heq : 1 - x ^ 2 * (1 / 2) + x ^ 4 * (1 / 24) = 1 - x ^ 2 / 2 + x ^ 4 / 24 := by ring
    rw [heq] at h
    exact h
  have hsPoly : ((u.sub (((u.mulFast u).mulFast u).mulFast (IBox.ofRat 1 6))).add
      ((((u.mulFast u).mulFast (u.mulFast u)).mulFast u).mulFast (IBox.ofRat 1 120))).mem
      (x - x ^ 3 / 6 + x ^ 5 / 120) := by
    have hr6 : (IBox.ofRat 1 6).mem ((1 : ℝ) / 6) := by
      simpa only [Int.cast_one, Int.cast_ofNat] using IBox.mem_ofRat 1 (den := 6) (by decide)
    have hr120 : (IBox.ofRat 1 120).mem ((1 : ℝ) / 120) := by
      simpa only [Int.cast_one, Int.cast_ofNat] using IBox.mem_ofRat 1 (den := 120) (by decide)
    have h := IBox.mem_add (IBox.mem_sub hu (IBox.mem_mulFast h3 hr6)) (IBox.mem_mulFast h5 hr120)
    have heq : x - x ^ 3 * (1 / 6) + x ^ 5 * (1 / 120) = x - x ^ 3 / 6 + x ^ 5 / 120 := by ring
    rw [heq] at h
    exact h
  clear h1 h2 h3 h4 h5
  have hs_pos : (0 : ℝ) < (iScale : ℝ) := by exact_mod_cast iScale_pos
  have hbound_div : ∀ (b : IBox) (y : ℝ) (d : ℕ) (hd : 0 < d), b.mem y → 0 ≤ y →
      y / (d : ℝ) ≤ ((cdivNat (intMaxFast (Int.neg b.lo) b.hi) d + 1 : ℤ) : ℝ) / (iScale : ℝ) := by
    intro b y d hd hby hy0
    have hdr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have h1 : y ≤ ((intMaxFast (Int.neg b.lo) b.hi : ℤ) : ℝ) / (iScale : ℝ) := by
      rw [intMaxFast_eq]
      have hhi : y ≤ (b.hi : ℝ) / (iScale : ℝ) := hby.2
      have hmax : (b.hi : ℝ) ≤ ((max (Int.neg b.lo) b.hi : ℤ) : ℝ) := by
        exact_mod_cast le_max_right (Int.neg b.lo) b.hi
      exact hhi.trans (div_le_div_of_nonneg_right hmax hs_pos.le)
    rw [cdivNat_eq_intDivCeil _ hd]
    have hge : ((intMaxFast (Int.neg b.lo) b.hi : ℤ) : ℝ) ≤
        ((intDivCeil (intMaxFast (Int.neg b.lo) b.hi) (d : ℤ) : ℤ) : ℝ) * (d : ℝ) := by
      unfold intDivCeil
      have hq := Int.ediv_mul_le (-intMaxFast (Int.neg b.lo) b.hi) (by exact_mod_cast hd.ne' : (d : ℤ) ≠ 0)
      have hqr : (((-intMaxFast (Int.neg b.lo) b.hi) / (d : ℤ) : ℤ) : ℝ) * (d : ℝ) ≤
          (-intMaxFast (Int.neg b.lo) b.hi : ℝ) := by exact_mod_cast hq
      push_cast
      linarith only [hqr]
    have h2 : ((intMaxFast (Int.neg b.lo) b.hi : ℤ) : ℝ) / (iScale : ℝ) / (d : ℝ) ≤
        ((intDivCeil (intMaxFast (Int.neg b.lo) b.hi) (d : ℤ) + 1 : ℤ) : ℝ) / (iScale : ℝ) := by
      rw [div_div, div_le_div_iff₀ (mul_pos hs_pos hdr) hs_pos]
      push_cast
      nlinarith only [hge, hs_pos, hdr]
    exact (div_le_div_of_nonneg_right h1 hdr.le).trans h2
  have hc_err : |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)| ≤
      ((cdivNat (intMaxFast (Int.neg (((u.mulFast u).mulFast (u.mulFast u)).mulFast (u.mulFast u)).lo)
        (((u.mulFast u).mulFast (u.mulFast u)).mulFast (u.mulFast u)).hi) 720 + 1 : ℤ) : ℝ) / (iScale : ℝ) :=
    (cos_taylor4_bound hx0).trans (by
      simpa only [Nat.cast_ofNat] using hbound_div _ (x ^ 6) 720 (by decide) h6 (pow_nonneg hx0 6))
  have hs_err : |Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120)| ≤
      ((cdivNat (intMaxFast (Int.neg ((((u.mulFast u).mulFast (u.mulFast u)).mulFast (u.mulFast u)).mulFast u).lo)
        ((((u.mulFast u).mulFast (u.mulFast u)).mulFast (u.mulFast u)).mulFast u).hi) 5040 + 1 : ℤ) : ℝ) / (iScale : ℝ) :=
    (sin_taylor5_bound hx0).trans (by
      simpa only [Nat.cast_ofNat] using hbound_div _ (x ^ 7) 5040 (by decide) h7 (pow_nonneg hx0 7))
  exact ⟨IBox.mem_widen hcPoly hc_err, IBox.mem_widen hsPoly hs_err⟩

/-- `IBox` enclosure of `(Real.cos θ, Real.sin θ)` for `0 ≤ θ` via `k`-step halving + `doubleAngle`. -/
def IBox.cosSinHalve (k : ℕ) (a : IBox) : IBox × IBox :=
  let d : ℕ := 2 ^ k
  let half : IBox := ⟨fdivNat a.lo d, cdivNat a.hi d⟩
  IBox.doubleAngle k (half.cosSinTiny)

lemma IBox.mem_cosSinHalve (k : ℕ) {θ : ℝ} {a : IBox} (hθ : 0 ≤ θ) (ha : a.mem θ) :
    let p := a.cosSinHalve k
    p.1.mem (Real.cos θ) ∧ p.2.mem (Real.sin θ) := by
  unfold IBox.cosSinHalve
  set d : ℕ := 2 ^ k
  have hd_pos : 0 < d := pow_pos (by decide) k
  have hdr_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hs_pos : (0 : ℝ) < (iScale : ℝ) := by exact_mod_cast iScale_pos
  have hhalf : (⟨fdivNat a.lo d, cdivNat a.hi d⟩ : IBox).mem (θ / (d : ℝ)) := by
    unfold IBox.mem at ha ⊢
    constructor
    · rw [fdivNat_eq_ediv a.lo hd_pos]
      have hle : ((a.lo / (d : ℤ) : ℤ) : ℝ) * (d : ℝ) ≤ (a.lo : ℝ) := by
        exact_mod_cast Int.ediv_mul_le a.lo (by exact_mod_cast hd_pos.ne')
      have h1 : ((a.lo / (d : ℤ) : ℤ) : ℝ) / (iScale : ℝ) ≤ (a.lo : ℝ) / (iScale : ℝ) / (d : ℝ) := by
        rw [div_div, div_le_div_iff₀ hs_pos (mul_pos hs_pos hdr_pos)]
        nlinarith only [hle, hs_pos]
      exact h1.trans (div_le_div_of_nonneg_right ha.1 hdr_pos.le)
    · rw [cdivNat_eq_intDivCeil a.hi hd_pos]
      have hge : (a.hi : ℝ) ≤ ((intDivCeil a.hi (d : ℤ) : ℤ) : ℝ) * (d : ℝ) := by
        unfold intDivCeil
        have h1 := Int.ediv_mul_le (-a.hi) (by exact_mod_cast hd_pos.ne' : (d : ℤ) ≠ 0)
        have h1r : (((-a.hi) / (d : ℤ) : ℤ) : ℝ) * (d : ℝ) ≤ (-a.hi : ℝ) := by exact_mod_cast h1
        push_cast
        linarith only [h1r]
      have h2 : (a.hi : ℝ) / (iScale : ℝ) / (d : ℝ) ≤ ((intDivCeil a.hi (d : ℤ) : ℤ) : ℝ) / (iScale : ℝ) := by
        rw [div_div, div_le_div_iff₀ (mul_pos hs_pos hdr_pos) hs_pos]
        nlinarith only [hge, hs_pos]
      exact (div_le_div_of_nonneg_right ha.2 hdr_pos.le).trans h2
  have htiny := IBox.mem_cosSinTiny (div_nonneg hθ hdr_pos.le) hhalf
  have hda := IBox.mem_doubleAngle k htiny.1 htiny.2
  have harg : ((2 ^ k : ℕ) : ℝ) * (θ / ((2 ^ k : ℕ) : ℝ)) = θ := by
    have hne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    field_simp [hne]
  rw [harg] at hda
  exact hda

/-- Midpoint approximation for `rhoBar C j` on `[C, 2*C)` with `O(1/j^2)` error. -/
lemma rhoBar_one_two_midpoint_bound {C j : ℕ} (hC : 0 < C) (hlo : C ≤ j) (hhi : j + 1 ≤ 2 * C) :
    |rhoBar C j - (1 - Real.log (((j : ℝ) + 1 / 2) / (C : ℝ)))| ≤ 1 / (4 * (j : ℝ) ^ 2) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by
    have : 0 < j := lt_of_lt_of_le hC hlo
    exact_mod_cast this
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hh_pos : (0 : ℝ) < (trialMesh : ℝ) := trialMesh_pos
  have hc_pos : (0 : ℝ) < (C : ℝ) * (trialMesh : ℝ) := mul_pos hC_pos hh_pos
  have h1 : (C : ℝ) * (trialMesh : ℝ) ≤ (j : ℝ) * (trialMesh : ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hh_pos.le
  have h2 : ((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ) ≤ 2 * ((C : ℝ) * (trialMesh : ℝ)) := by
    have hle : ((j + 1 : ℕ) : ℝ) ≤ 2 * (C : ℝ) := by exact_mod_cast hhi
    nlinarith only [hle, hh_pos]
  have heq := trialCellWeight_eq_on_one_two hc_pos h1 h2
  have hrb : rhoBar C j =
      2 - (((j : ℝ) + 1) * Real.log (((j : ℝ) + 1) / (C : ℝ)) -
        (j : ℝ) * Real.log ((j : ℝ) / (C : ℝ))) := by
    unfold rhoBar
    rw [heq]
    have hdiv1 : ((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ) / ((C : ℝ) * (trialMesh : ℝ)) =
        ((j : ℝ) + 1) / (C : ℝ) := by push_cast; field_simp [hh_pos.ne', hC_pos.ne']
    have hdiv0 : (j : ℝ) * (trialMesh : ℝ) / ((C : ℝ) * (trialMesh : ℝ)) =
        (j : ℝ) / (C : ℝ) := by field_simp [hh_pos.ne', hC_pos.ne']
    rw [hdiv1, hdiv0]
    field_simp [hh_pos.ne']
    ring
  clear h1 h2 heq hc_pos hh_pos
  set x : ℝ := 1 / (2 * (j : ℝ) + 1)
  have hx_pos : 0 < x := by positivity
  have hx_le : x ≤ 1 / 3 := by
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by
      have : 1 ≤ j := lt_of_lt_of_le hC hlo
      exact_mod_cast this
    dsimp [x]
    rw [div_le_div_iff₀ (by linarith only [hj1]) (by norm_num)]
    linarith only [hj1]
  have hx_lt : |x| < 1 := by rw [abs_of_pos hx_pos]; linarith only [hx_le]
  have hnx_lt : |-x| < 1 := by rw [abs_neg]; exact hx_lt
  have hjm : (0 : ℝ) < (j : ℝ) + 1 / 2 := by linarith only [hj_pos]
  have hrat1 : ((j : ℝ) + 1) / (C : ℝ) = (((j : ℝ) + 1 / 2) / (C : ℝ)) * (1 + x) := by
    dsimp [x]; field_simp [hC_pos.ne']; ring
  have hrat0 : (j : ℝ) / (C : ℝ) = (((j : ℝ) + 1 / 2) / (C : ℝ)) * (1 - x) := by
    dsimp [x]; field_simp [hC_pos.ne']; ring
  have hlog1 : Real.log (((j : ℝ) + 1) / (C : ℝ)) =
      Real.log (((j : ℝ) + 1 / 2) / (C : ℝ)) + Real.log (1 + x) := by
    rw [hrat1, Real.log_mul (div_pos hjm hC_pos).ne' (by linarith only [hx_pos])]
  have hlog0 : Real.log ((j : ℝ) / (C : ℝ)) =
      Real.log (((j : ℝ) + 1 / 2) / (C : ℝ)) + Real.log (1 + (-x)) := by
    rw [hrat0, show 1 - x = 1 + (-x) by ring, Real.log_mul (div_pos hjm hC_pos).ne' (by linarith only [hx_le])]
  have hdiff : rhoBar C j - (1 - Real.log (((j : ℝ) + 1 / 2) / (C : ℝ))) =
      1 - ((j : ℝ) + 1) * Real.log (1 + x) + (j : ℝ) * Real.log (1 + (-x)) := by
    rw [hrb, hlog1, hlog0]; ring
  clear hrb hrat1 hrat0 hlog1 hlog0 hjm hC_pos
  have ht1 := log_one_add_sub_taylor_abs_le hx_lt 1
  have ht2 := log_one_add_sub_taylor_abs_le hnx_lt 1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, Nat.cast_one, one_mul, div_one, Nat.cast_ofNat,
    show (1 + 1 : ℕ) = 2 by rfl, show (1 + 2 : ℕ) = 3 by rfl] at ht1 ht2
  rw [abs_of_pos hx_pos] at ht1
  rw [abs_neg, abs_of_pos hx_pos] at ht2
  have h2j : (2 * (j : ℝ) + 1) * x = 1 := by dsimp [x]; field_simp
  have halg : 1 - ((j : ℝ) + 1) * (x - x ^ 2 / 2) + (j : ℝ) * (-x - x ^ 2 / 2) = x ^ 2 / 2 := by
    nlinarith only [h2j]
  have hrew : 1 - ((j : ℝ) + 1) * Real.log (1 + x) + (j : ℝ) * Real.log (1 + (-x)) =
      x ^ 2 / 2 - ((j : ℝ) + 1) * (Real.log (1 + x) - (x - x ^ 2 / 2)) +
        (j : ℝ) * (Real.log (1 + (-x)) - (-x - x ^ 2 / 2)) := by
    linarith only [halg]
  rw [hdiff, hrew]
  have htri : |x ^ 2 / 2 - ((j : ℝ) + 1) * (Real.log (1 + x) - (x - x ^ 2 / 2)) +
      (j : ℝ) * (Real.log (1 + (-x)) - (-x - x ^ 2 / 2))| ≤
      x ^ 2 / 2 + ((j : ℝ) + 1) * (x ^ 3 / (3 * (1 - x))) + (j : ℝ) * (x ^ 3 / (3 * (1 - x))) := by
    have h1a := abs_add_le (x ^ 2 / 2 - ((j : ℝ) + 1) * (Real.log (1 + x) - (x - x ^ 2 / 2)))
      ((j : ℝ) * (Real.log (1 + (-x)) - (-x - x ^ 2 / 2)))
    have h2a := abs_sub (x ^ 2 / 2) (((j : ℝ) + 1) * (Real.log (1 + x) - (x - x ^ 2 / 2)))
    have h3a : |x ^ 2 / 2| = x ^ 2 / 2 := abs_of_nonneg (by positivity)
    have hj1p : (0 : ℝ) < (j : ℝ) + 1 := by linarith only [hj_pos]
    have h4a : |((j : ℝ) + 1) * (Real.log (1 + x) - (x - x ^ 2 / 2))| ≤
        ((j : ℝ) + 1) * (x ^ 3 / (3 * (1 - x))) := by
      rw [abs_mul, abs_of_pos hj1p]
      refine mul_le_mul_of_nonneg_left ?_ hj1p.le
      convert ht1 using 2; ring
    have h5a : |(j : ℝ) * (Real.log (1 + (-x)) - (-x - x ^ 2 / 2))| ≤
        (j : ℝ) * (x ^ 3 / (3 * (1 - x))) := by
      rw [abs_mul, abs_of_pos hj_pos]
      refine mul_le_mul_of_nonneg_left ?_ hj_pos.le
      convert ht2 using 2; ring
    linarith only [h1a, h2a, h3a, h4a, h5a]
  refine htri.trans ?_
  have hterm : ((j : ℝ) + 1) * (x ^ 3 / (3 * (1 - x))) + (j : ℝ) * (x ^ 3 / (3 * (1 - x))) =
      x ^ 2 / (3 * (1 - x)) := by
    rw [← add_mul, ← mul_div_assoc]
    have hnum : ((j : ℝ) + 1 + (j : ℝ)) * x ^ 3 = ((2 * (j : ℝ) + 1) * x) * x ^ 2 := by ring
    rw [hnum, h2j, one_mul]
  have hdiv : x ^ 2 / (3 * (1 - x)) ≤ x ^ 2 / 2 :=
    div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num) (by linarith only [hx_le])
  have hx2 : x ^ 2 ≤ 1 / (4 * (j : ℝ) ^ 2) := by
    dsimp [x]
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hj_pos]
  linarith only [hterm, hdiv, hx2]

end FastTranscendentals

section TrialIHAlgebraicReduction

/-- Exact rational midpoint normalizer `cNorm ≈ trialMesh * trialProfileNormalizer`. -/
def cNorm : ℚ := 212181325411832 / 10000000000000000

lemma cNorm_pos : (0 : ℝ) < (cNorm : ℝ) := by
  unfold cNorm; norm_num

/-- Normalized 1D coordinate weight for cap `C`: `h * rhoBar C j * prof(j)^2 / cNorm`. -/
noncomputable def normWeight (C j : ℕ) : ℝ :=
  (trialMesh : ℝ) * rhoBar C j * (trialProfileValue j : ℝ) ^ 2 / (cNorm : ℝ)

lemma normWeight_nonneg (C j : ℕ) : 0 ≤ normWeight C j := by
  unfold normWeight
  exact div_nonneg (mul_nonneg (mul_nonneg trialMesh_pos.le (rhoBar_nonneg C j)) (sq_nonneg _)) cNorm_pos.le

lemma normFactor_bounds :
    ((212181325411832 : ℝ) / 212181325411850) ^ 40 ≤
      ((cNorm : ℝ) / ((trialMesh : ℝ) * (trialProfileNormalizer : ℝ))) ^ 40 ∧
    ((cNorm : ℝ) / ((trialMesh : ℝ) * (trialProfileNormalizer : ℝ))) ^ 40 ≤
      ((212181325411832 : ℝ) / 212181325411814) ^ 40 := by
  have hb := trialMesh_mul_trialProfileNormalizer_bounds
  have hpos : (0 : ℝ) < (trialMesh : ℝ) * (trialProfileNormalizer : ℝ) := by
    have h1 : (0 : ℝ) < (212181325411814 : ℝ) / (10 : ℝ) ^ 16 := by norm_num
    linarith only [hb.1, h1]
  have hlo : (212181325411832 : ℝ) / 212181325411850 ≤
      (cNorm : ℝ) / ((trialMesh : ℝ) * (trialProfileNormalizer : ℝ)) := by
    unfold cNorm; push_cast
    rw [div_le_div_iff₀ (by norm_num) hpos]
    have h2 := hb.2
    linarith only [h2]
  have hhi : (cNorm : ℝ) / ((trialMesh : ℝ) * (trialProfileNormalizer : ℝ)) ≤
      (212181325411832 : ℝ) / 212181325411814 := by
    unfold cNorm; push_cast
    rw [div_le_div_iff₀ hpos (by norm_num)]
    have h1 := hb.1
    linarith only [h1]
  exact ⟨pow_le_pow_left₀ (by norm_num) hlo 40,
    pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 212181325411832 / 212181325411850).trans hlo) hhi 40⟩

lemma trialAngularCell_mul {d : ℕ} (σ₁ σ₂ : Multiset ℕ) (j : Fin d → ℕ) :
    trialAngularCell σ₁ j * trialAngularCell σ₂ j = trialAngularCell (σ₁ + σ₂) j := by
  unfold trialAngularCell angularMonomial
  rw [Multiset.map_add, Multiset.prod_add]

/-- Normalized shell sum over radial range `[A, B_end)` with cap `C`. -/
noncomputable def shellRaw (A B_end C : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ico A B_end,
    ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
      trialRadialVal s₁ r * trialRadialVal s₂ r *
        cellMoment 40 (truncSeq 98264 (normWeight C))
          (trialAngularSignature s₁ + trialAngularSignature s₂) r

/-- Abstract per-`r` normalization identity for `trialIH` (keeps `N` symbolic). -/
private lemma trialIH_term_eq_gen (N r C : ℕ) (hr : r < N) :
    (∑ j : Fin 40 → Fin (r + 1),
      if (∑ i : Fin 40, (j i).val) = r then
        (∏ i : Fin 40,
          trialCellWeight ((C : ℝ) * (trialMesh : ℝ)) (j i).val *
            (trialProfileValue (j i).val : ℝ) ^ 2) *
        trialPolyCell (fun i => (j i).val) ^ 2
      else 0) =
    (cNorm : ℝ) ^ 40 *
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        trialRadialVal s₁ r * trialRadialVal s₂ r *
          cellMoment 40 (truncSeq N (normWeight C))
            (trialAngularSignature s₁ + trialAngularSignature s₂) r := by
  have hcne : (cNorm : ℝ) ≠ 0 := cNorm_pos.ne'
  rw [Finset.mul_sum]
  have hinner : ∀ j : Fin 40 → Fin (r + 1),
      (if (∑ i : Fin 40, (j i).val) = r then
        (∏ i : Fin 40,
          trialCellWeight ((C : ℝ) * (trialMesh : ℝ)) (j i).val *
            (trialProfileValue (j i).val : ℝ) ^ 2) *
        trialPolyCell (fun i => (j i).val) ^ 2
      else 0) =
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (cNorm : ℝ) ^ 40 * (trialRadialVal s₁ r * trialRadialVal s₂ r) *
          (if (∑ i : Fin 40, (j i).val) = r then
            (∏ i : Fin 40, truncSeq N (normWeight C) (j i).val) *
              trialAngularCell (trialAngularSignature s₁ + trialAngularSignature s₂)
                (fun i => (j i).val)
          else 0) := by
    intro j
    by_cases hsum : (∑ i : Fin 40, (j i).val) = r
    · simp only [hsum, ↓reduceIte]
      have hprod : (∏ i : Fin 40,
          trialCellWeight ((C : ℝ) * (trialMesh : ℝ)) (j i).val *
            (trialProfileValue (j i).val : ℝ) ^ 2) =
          (cNorm : ℝ) ^ 40 *
            ∏ i : Fin 40, truncSeq N (normWeight C) (j i).val := by
        have h40 : (cNorm : ℝ) ^ 40 = ∏ _ : Fin 40, (cNorm : ℝ) := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [h40, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        have hji : (j i).val < N := by have := (j i).isLt; omega
        unfold truncSeq normWeight
        simp only [hji, ↓reduceIte]
        rw [trialCellWeight_eq_mesh_mul_rhoBar]
        field_simp [hcne]
      have hsq : trialPolyCell (fun i => (j i).val) ^ 2 =
          ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
            (trialRadialVal s₁ r * trialRadialVal s₂ r) *
              trialAngularCell (trialAngularSignature s₁ + trialAngularSignature s₂)
                (fun i => (j i).val) := by
        unfold trialPolyCell
        rw [hsum, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun s₁ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s₂ _ => ?_)
        rw [← trialAngularCell_mul]
        ring
      rw [hprod, hsq, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s₁ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s₂ _ => ?_)
      ring
    · simp only [hsum, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s₁ _ => ?_)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s₂ _ => ?_)
  unfold cellMoment
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

/-- Abstract 3-shell split of a range sum `[0, N)` at breakpoints `0 ≤ B1 ≤ B2 ≤ N`. -/
private lemma sum_range_three_shells (g : ℕ → ℝ) {B1 B2 N : ℕ}
    (h1 : 0 ≤ B1) (h2 : B1 ≤ B2) (h3 : B2 ≤ N) :
    ∑ r ∈ Finset.range N, g r =
      (∑ r ∈ Finset.Ico 0 B1, g r) + (∑ r ∈ Finset.Ico B1 B2, g r) +
        (∑ r ∈ Finset.Ico B2 N, g r) := by
  rw [Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive g (h1.trans h2) h3,
    ← Finset.sum_Ico_consecutive g h1 h2]

/-- Exact 3-shell decomposition of `trialIH`. -/
theorem trialIH_eq_normFactor_mul_sum_shells :
    trialIH =
      ((cNorm : ℝ) / ((trialMesh : ℝ) * (trialProfileNormalizer : ℝ))) ^ 40 *
        (shellRaw 0 89197 68225 + shellRaw 89197 95599 49152 + shellRaw 95599 98264 46580) := by
  rw [trialIH_eq_discrete]
  unfold trialPhysicalNormalizer
  have hterm : ∀ r ∈ Finset.range 98264,
      (∑ j : Fin 40 → Fin (r + 1),
        if (∑ i : Fin 40, (j i).val) = r then
          (∏ i : Fin 40,
            trialCellWeight ((trialOuterCapIdx r : ℝ) * (trialMesh : ℝ)) (j i).val *
              (trialProfileValue (j i).val : ℝ) ^ 2) *
          trialPolyCell (fun i => (j i).val) ^ 2
        else 0) =
      (cNorm : ℝ) ^ 40 *
        ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          trialRadialVal s₁ r * trialRadialVal s₂ r *
            cellMoment 40 (truncSeq 98264 (normWeight (trialOuterCapIdx r)))
              (trialAngularSignature s₁ + trialAngularSignature s₂) r :=
    fun r hr => trialIH_term_eq_gen 98264 r (trialOuterCapIdx r) (Finset.mem_range.mp hr)
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsplit : (∑ r ∈ Finset.range 98264,
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        trialRadialVal s₁ r * trialRadialVal s₂ r *
          cellMoment 40 (truncSeq 98264 (normWeight (trialOuterCapIdx r)))
            (trialAngularSignature s₁ + trialAngularSignature s₂) r) =
      shellRaw 0 89197 68225 + shellRaw 89197 95599 49152 + shellRaw 95599 98264 46580 := by
    rw [sum_range_three_shells _ (by decide : 0 ≤ 89197) (by decide : 89197 ≤ 95599) (by decide : 95599 ≤ 98264)]
    unfold shellRaw
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · refine Finset.sum_congr rfl (fun r hr => ?_)
      have hle : r ≤ 89196 := by have := (Finset.mem_Ico.mp hr).2; omega
      have hc : trialOuterCapIdx r = 68225 := by unfold trialOuterCapIdx; simp only [hle, ↓reduceIte]
      rw [hc]
    · refine Finset.sum_congr rfl (fun r hr => ?_)
      have h1 : ¬ r ≤ 89196 := by have := (Finset.mem_Ico.mp hr).1; omega
      have h2 : r ≤ 95598 := by have := (Finset.mem_Ico.mp hr).2; omega
      have hc : trialOuterCapIdx r = 49152 := by unfold trialOuterCapIdx; simp only [h1, h2, ↓reduceIte]
      rw [hc]
    · refine Finset.sum_congr rfl (fun r hr => ?_)
      have h1 : ¬ r ≤ 89196 := by have := (Finset.mem_Ico.mp hr).1; omega
      have h2 : ¬ r ≤ 95598 := by have := (Finset.mem_Ico.mp hr).1; omega
      have hc : trialOuterCapIdx r = 46580 := by unfold trialOuterCapIdx; simp only [h1, h2, ↓reduceIte]
      rw [hc]
  rw [hsplit, div_pow, div_mul_eq_mul_div]

/-- Radial coordinate `u(r) = (r + 20) * trialMesh - 9 / 10`. -/
noncomputable def radialU (r : ℕ) : ℝ :=
  (((r : ℕ) : ℝ) + 20) * (trialMesh : ℝ) - 9 / 10

/-- `trialRadialVal s r` expanded explicitly as a degree-6 sum in `radialU r`. -/
lemma trialRadialVal_eq_sum (s : Fin 11) (r : ℕ) :
    trialRadialVal s r =
      ∑ d : Fin 7, ((trialCoefficientInteger s d : ℝ) / 10000000000) * radialU r ^ d.val := by
  unfold trialRadialVal trialRadialPolynomial radialU
  set p := Polynomial.ofFn 7 (fun d : Fin 7 => (trialCoefficientInteger s d : ℚ) / 10000000000)
  have hdeg : p.natDegree < 7 := Polynomial.ofFn_natDegree_lt (by decide) _
  rw [Polynomial.eval₂_eq_sum_range' (f := Rat.castHom ℝ) hdeg,
    ← Fin.sum_univ_eq_sum_range (fun d => (Rat.castHom ℝ) (p.coeff d) *
      ((((r : ℕ) : ℝ) + 20) * (trialMesh : ℝ) - 9 / 10) ^ d)]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  have hcoeff : p.coeff d.val = (trialCoefficientInteger s d : ℚ) / 10000000000 :=
    Polynomial.ofFn_coeff_eq_val_of_lt _ d.isLt
  rw [hcoeff]
  simp only [Rat.castHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]

/-- `genPoly` of a coordinate-power sequence `normWeight C j * midpoint(j)^e`. -/
noncomputable def shellGenPoly (C e : ℕ) (z : ℂ) : ℂ :=
  genPoly 98264 (fun j => normWeight C j * (trialCellMidpoint j : ℝ) ^ e) z

/-- Generating polynomial of a block tuple `B` in dimension 40. -/
noncomputable def blockGenPoly (C : ℕ) (B : List ℕ) (z : ℂ) : ℂ :=
  (B.map (fun e => shellGenPoly C e z)).prod * (shellGenPoly C 0 z) ^ (40 - B.length)

lemma blockGenPoly_perm (C : ℕ) {B₁ B₂ : List ℕ} (hp : B₁.Perm B₂) (z : ℂ) :
    blockGenPoly C B₁ z = blockGenPoly C B₂ z := by
  unfold blockGenPoly
  rw [hp.length_eq, (hp.map _).prod_eq]

/-- Radial DFT weight `Q_{A, B_end, k}(m) = ∑_{r ∈ Ico A B_end} radialU(r)^k * exp(σ r) * ω_M^{-m r}`. -/
noncomputable def radialDFTWeight (M : ℕ) (σ : ℝ) (A B_end k m : ℕ) : ℂ :=
  ∑ r ∈ Finset.Ico A B_end,
    ((radialU r ^ k * Real.exp (σ * (r : ℝ))) : ℂ) * (rootOfUnity M ^ (-(m : ℤ))) ^ r

end TrialIHAlgebraicReduction

section TrialIHDFTBridge

/-- Nonnegativity of `discreteConv` of nonnegative sequences. -/
lemma discreteConv_nonneg {f g : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (hg : ∀ j, 0 ≤ g j) (r : ℕ) :
    0 ≤ discreteConv f g r := by
  unfold discreteConv
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (hf j) (hg (r - j)))

lemma discreteConvPow_nonneg {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) :
    ∀ d r, 0 ≤ discreteConvPow f d r
  | 0, r => by unfold discreteConvPow; split_ifs <;> norm_num
  | d + 1, r => discreteConv_nonneg hf (discreteConvPow_nonneg hf d) r

lemma blockConv_nonneg {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) :
    ∀ d (B : List ℕ) r, 0 ≤ blockConv d f B r
  | d, [], r => discreteConvPow_nonneg hf d r
  | 0, _ :: _, _ => by simp only [blockConv, ↓reduceIte, le_rfl]
  | d + 1, e :: rest, r => by
      simp only [blockConv, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      refine discreteConv_nonneg (fun j => mul_nonneg (hf j) ?_) (blockConv_nonneg hf d rest) r
      have hmid : (0 : ℝ) ≤ (trialCellMidpoint j : ℝ) := by
        unfold trialCellMidpoint; push_cast; exact mul_nonneg (by positivity) trialMesh_pos.le
      exact pow_nonneg hmid e

lemma truncSeq_nonneg {N : ℕ} {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (j : ℕ) :
    0 ≤ truncSeq N f j := by
  unfold truncSeq; split_ifs
  · exact hf j
  · exact le_rfl

/-- Helper: `(rootOfUnity M ^ (-(m : ℤ))) ^ r = (rootOfUnity M ^ (-(r : ℤ))) ^ m`. -/
lemma rootOfUnity_neg_comm (M m r : ℕ) :
    (rootOfUnity M ^ (-(m : ℤ))) ^ r = (rootOfUnity M ^ (-(r : ℤ))) ^ m := by
  rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
  refine congrArg (rootOfUnity M ^ ·) (by ring)

lemma rootOfUnity_pos_comm (M m n : ℕ) :
    (rootOfUnity M ^ (n : ℤ)) ^ m = (rootOfUnity M ^ m) ^ n := by
  rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_mul]
  refine congrArg (rootOfUnity M ^ ·) (by ring)

/-- Frequency-domain summand for a single shell `(A, B_end, C)` at frequency `m`. -/
noncomputable def shellFreqTerm (M : ℕ) (σ : ℝ) (A B_end C m : ℕ) : ℂ :=
  let z : ℂ := Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m
  ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
    (∑ d₁ : Fin 7, ∑ d₂ : Fin 7,
      (((trialCoefficientInteger s₁ d₁ : ℝ) / 10000000000) *
        ((trialCoefficientInteger s₂ d₂ : ℝ) / 10000000000) : ℂ) *
        radialDFTWeight M σ A B_end (d₁.val + d₂.val) m) *
    ((expandSignature 40 (trialAngularList s₁ ++ trialAngularList s₂)).map
      (fun p => (p.1 : ℂ) * blockGenPoly C p.2 z)).sum

/-- Conjugate symmetry of `radialDFTWeight`: `Q(M - m) = star (Q(m))` for `m ≤ M`. -/
lemma radialDFTWeight_conj {M : ℕ} (hM : 0 < M) (σ : ℝ) (A B_end k : ℕ) {m : ℕ} (hm : m ≤ M) :
    radialDFTWeight M σ A B_end k (M - m) = star (radialDFTWeight M σ A B_end k m) := by
  unfold radialDFTWeight
  rw [star_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [star_mul', star_mul', star_pow, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.star_def]
  refine congrArg (((radialU r : ℂ) ^ k * (Real.exp (σ * (r : ℝ)) : ℂ)) * ·) ?_
  rw [rootOfUnity_neg_comm M (M - m) r, rootOfUnity_neg_comm M m r]
  exact rootOfUnity_zpow_conj hM (-(r : ℤ)) hm

/-- Conjugate symmetry of `shellGenPoly` at `z_m = exp(-σ) * ω_M^m`. -/
lemma shellGenPoly_conj {M : ℕ} (hM : 0 < M) (σ : ℝ) (C e : ℕ) {m : ℕ} (hm : m ≤ M) :
    shellGenPoly C e (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ (M - m)) =
      star (shellGenPoly C e (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m)) := by
  unfold shellGenPoly genPoly
  rw [star_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
  refine congrArg (_ * ·) ?_
  rw [mul_pow, mul_pow, star_mul', star_pow, star_pow]
  have hexp : star (Complex.exp (-(σ : ℂ))) = Complex.exp (-(σ : ℂ)) := by
    rw [Complex.star_def, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.conj_ofReal]
  have hrot : rootOfUnity M ^ (M - m) = star (rootOfUnity M ^ m) := by
    have h := rootOfUnity_zpow_conj hM 1 hm
    simpa only [zpow_one] using h
  rw [hexp, hrot]

/-- Conjugate symmetry of `blockGenPoly` at `z_m = exp(-σ) * ω_M^m`. -/
lemma blockGenPoly_conj {M : ℕ} (hM : 0 < M) (σ : ℝ) (C : ℕ) (B : List ℕ) {m : ℕ} (hm : m ≤ M) :
    blockGenPoly C B (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ (M - m)) =
      star (blockGenPoly C B (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m)) := by
  unfold blockGenPoly
  rw [star_mul', star_pow, ← shellGenPoly_conj hM σ C 0 hm]
  refine congrArg (· * _) ?_
  induction B with
  | nil => simp only [List.map_nil, List.prod_nil, star_one]
  | cons e es ih =>
      simp only [List.map_cons, List.prod_cons, star_mul']
      rw [ih, shellGenPoly_conj hM σ C e hm]

/-- Conjugate symmetry of `shellFreqTerm` for `m ≤ M`. -/
lemma shellFreqTerm_conj {M : ℕ} (hM : 0 < M) (σ : ℝ) (A B_end C : ℕ) {m : ℕ} (hm : m ≤ M) :
    shellFreqTerm M σ A B_end C (M - m) = star (shellFreqTerm M σ A B_end C m) := by
  unfold shellFreqTerm
  dsimp only
  rw [star_sum]
  refine Finset.sum_congr rfl (fun s₁ _ => ?_)
  rw [star_sum]
  refine Finset.sum_congr rfl (fun s₂ _ => ?_)
  rw [star_mul']
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [star_sum]
    refine Finset.sum_congr rfl (fun d₁ _ => ?_)
    rw [star_sum]
    refine Finset.sum_congr rfl (fun d₂ _ => ?_)
    rw [star_mul']
    have hc : star ((((trialCoefficientInteger s₁ d₁ : ℝ) / 10000000000) *
        ((trialCoefficientInteger s₂ d₂ : ℝ) / 10000000000) : ℂ)) =
        (((trialCoefficientInteger s₁ d₁ : ℝ) / 10000000000) *
        ((trialCoefficientInteger s₂ d₂ : ℝ) / 10000000000) : ℂ) := by
      simp only [Complex.star_def, map_mul, map_div₀, Complex.conj_ofReal, map_ofNat]
    rw [hc, radialDFTWeight_conj hM σ A B_end _ hm]
  · have hlist : ∀ L : List (ℝ × List ℕ),
        (L.map (fun p => (p.1 : ℂ) * blockGenPoly C p.2 (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ (M - m)))).sum =
        star (L.map (fun p => (p.1 : ℂ) * blockGenPoly C p.2 (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m))).sum := by
      intro L
      induction L with
      | nil => simp only [List.map_nil, List.sum_nil, star_zero]
      | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons, star_add, ih]
          rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.star_def,
            blockGenPoly_conj hM σ C p.2 hm]
    exact hlist _

/-- Helper: `expandSignature d L` only produces block lists of length `≤ d`. -/
lemma expandSignature_length_le (d : ℕ) (L : List ℕ) :
    ∀ p ∈ expandSignature d L, p.2.length ≤ d := by
  have hgen : ∀ (blocks : List ℕ) (hbl : blocks.length ≤ d) (L : List ℕ),
      ∀ p ∈ expandFrom d blocks L, p.2.length ≤ d := by
    intro blocks hbl L
    induction L generalizing blocks with
    | nil =>
        intro p hp
        simp only [expandFrom, List.mem_singleton] at hp
        rw [hp]; exact hbl
    | cons e rest ih =>
        intro p hp
        unfold expandFrom at hp
        rw [List.mem_append] at hp
        rcases hp with hnew | hexist
        · split_ifs at hnew with hlt
          · rw [List.mem_map] at hnew
            obtain ⟨q, hq, rfl⟩ := hnew
            exact ih (e :: blocks) (by simp only [List.length_cons]; omega) q hq
          · simp only [List.not_mem_nil] at hnew
        · rw [List.mem_flatMap] at hexist
          obtain ⟨idx, _, hq⟩ := hexist
          exact ih (blocks.set idx.val (blocks.get idx + e)) (by simpa only [List.length_set] using hbl) p hq
  exact hgen [] (Nat.zero_le d) L

/-- Abstract `genPoly` / `blockConv` equality (keeps `N`, `d` symbolic). -/
private lemma blockGenPoly_eq_genPoly_blockConv_gen (N d : ℕ) (f : ℕ → ℝ)
    (B : List ℕ) (hB : B.length ≤ d) (z : ℂ) :
    (B.map (fun e => genPoly N (fun j => f j * (trialCellMidpoint j : ℝ) ^ e) z)).prod *
      (genPoly N (fun j => f j * (trialCellMidpoint j : ℝ) ^ 0) z) ^ (d - B.length) =
    genPoly (d * N + 1) (blockConv d (truncSeq N f) B) z := by
  rw [genPoly_blockConv (N := N) f z d B hB]
  have h0 : genPoly N (fun j => f j * (trialCellMidpoint j : ℝ) ^ 0) z = genPoly N f z := by
    unfold genPoly
    refine Finset.sum_congr rfl (fun j _ => by simp only [pow_zero, mul_one])
  rw [h0]

lemma blockGenPoly_eq_genPoly_blockConv (C : ℕ) (B : List ℕ) (hB : B.length ≤ 40) (z : ℂ) :
    blockGenPoly C B z =
      genPoly (40 * 98264 + 1) (blockConv 40 (truncSeq 98264 (normWeight C)) B) z :=
  blockGenPoly_eq_genPoly_blockConv_gen 98264 40 (normWeight C) B hB z

/-- Radial DFT factor identity: degree-12 polynomial sum equals radial sum over `Ico A B_end`. -/
private lemma radialDFTWeight_sum_eq (M : ℕ) (σ : ℝ) (A B_end m : ℕ) (s₁ s₂ : Fin 11) :
    (∑ d₁ : Fin 7, ∑ d₂ : Fin 7,
      (((trialCoefficientInteger s₁ d₁ : ℝ) / 10000000000) *
        ((trialCoefficientInteger s₂ d₂ : ℝ) / 10000000000) : ℂ) *
        radialDFTWeight M σ A B_end (d₁.val + d₂.val) m) =
    ∑ r ∈ Finset.Ico A B_end,
      ((trialRadialVal s₁ r * trialRadialVal s₂ r : ℝ) : ℂ) *
        Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity M ^ (-(r : ℤ))) ^ m := by
  have hrad : ∀ r ∈ Finset.Ico A B_end,
      ((trialRadialVal s₁ r * trialRadialVal s₂ r : ℝ) : ℂ) =
      ∑ d₁ : Fin 7, ∑ d₂ : Fin 7,
        (((trialCoefficientInteger s₁ d₁ : ℝ) / 10000000000) *
          ((trialCoefficientInteger s₂ d₂ : ℝ) / 10000000000) : ℂ) *
          ((radialU r ^ (d₁.val + d₂.val) : ℝ) : ℂ) := by
    intro r _
    rw [trialRadialVal_eq_sum, trialRadialVal_eq_sum, Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl (fun d₁ _ => ?_)
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl (fun d₂ _ => ?_)
    rw [pow_add]; push_cast; ring
  calc (∑ d₁ : Fin 7, ∑ d₂ : Fin 7,
          (((trialCoefficientInteger s₁ d₁ : ℝ) / 10000000000) *
            ((trialCoefficientInteger s₂ d₂ : ℝ) / 10000000000) : ℂ) *
            radialDFTWeight M σ A B_end (d₁.val + d₂.val) m)
      = ∑ r ∈ Finset.Ico A B_end,
          (∑ d₁ : Fin 7, ∑ d₂ : Fin 7,
            (((trialCoefficientInteger s₁ d₁ : ℝ) / 10000000000) *
              ((trialCoefficientInteger s₂ d₂ : ℝ) / 10000000000) : ℂ) *
              ((radialU r ^ (d₁.val + d₂.val) : ℝ) : ℂ)) *
            Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity M ^ (-(r : ℤ))) ^ m := by
        unfold radialDFTWeight
        simp_rw [Finset.mul_sum]
        have hswap1 : ∀ d₁ : Fin 7,
            (∑ d₂ : Fin 7, ∑ r ∈ Finset.Ico A B_end,
              (((trialCoefficientInteger s₁ d₁ : ℝ) / 10000000000) *
                ((trialCoefficientInteger s₂ d₂ : ℝ) / 10000000000) : ℂ) *
              (((radialU r ^ (d₁.val + d₂.val) * Real.exp (σ * (r : ℝ))) : ℂ) *
                (rootOfUnity M ^ (-(m : ℤ))) ^ r)) =
            ∑ r ∈ Finset.Ico A B_end, ∑ d₂ : Fin 7,
              (((trialCoefficientInteger s₁ d₁ : ℝ) / 10000000000) *
                ((trialCoefficientInteger s₂ d₂ : ℝ) / 10000000000) : ℂ) *
              (((radialU r ^ (d₁.val + d₂.val) * Real.exp (σ * (r : ℝ))) : ℂ) *
                (rootOfUnity M ^ (-(m : ℤ))) ^ r) := fun _ => Finset.sum_comm
        simp_rw [hswap1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun d₁ _ => ?_)
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun d₂ _ => ?_)
          rw [rootOfUnity_neg_comm, Complex.ofReal_pow, Complex.ofReal_exp,
            Complex.ofReal_mul, Complex.ofReal_natCast]
          ring
    _ = ∑ r ∈ Finset.Ico A B_end,
          ((trialRadialVal s₁ r * trialRadialVal s₂ r : ℝ) : ℂ) *
            Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity M ^ (-(r : ℤ))) ^ m := by
        refine Finset.sum_congr rfl (fun r hr => ?_)
        rw [hrad r hr]

/-- Rewrite `shellFreqTerm` into radial sum times `genPoly D (blockConv ...)`, keeping `D` symbolic. -/
private lemma shellFreqTerm_eq_genPoly (M : ℕ) (σ : ℝ) (A B_end C D m : ℕ)
    (hAB : A < B_end) (hD_eq : 40 * 98264 + 1 = D) :
    shellFreqTerm M σ A B_end C m =
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (∑ r ∈ Finset.Icc A (B_end - 1),
          ((trialRadialVal s₁ r * trialRadialVal s₂ r : ℝ) : ℂ) *
            Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity M ^ (-(r : ℤ))) ^ m) *
        ((expandSignature 40 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          (p.1 : ℂ) * ∑ n ∈ Finset.range D,
            (blockConv 40 (truncSeq 98264 (normWeight C)) p.2 n : ℂ) *
              Complex.exp ((-(σ : ℂ)) * (n : ℂ)) * (rootOfUnity M ^ (n : ℤ)) ^ m)).sum := by
  have hIco : Finset.Ico A B_end = Finset.Icc A (B_end - 1) := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  unfold shellFreqTerm
  dsimp only
  refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₂ _ => ?_))
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [← hIco]
    exact radialDFTWeight_sum_eq M σ A B_end m s₁ s₂
  · refine congrArg List.sum (List.map_congr_left (fun p hp => ?_))
    have hlen : p.2.length ≤ 40 := expandSignature_length_le 40 _ p hp
    have hbg := blockGenPoly_eq_genPoly_blockConv C p.2 hlen (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m)
    rw [hD_eq] at hbg
    rw [hbg]
    refine congrArg (_ * ·) ?_
    unfold genPoly
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [mul_pow, ← Complex.exp_nat_mul, rootOfUnity_pos_comm]
    set bc : ℂ := (blockConv 40 (truncSeq 98264 (normWeight C)) p.2 n : ℂ)
    set rot : ℂ := (rootOfUnity M ^ (n : ℤ)) ^ m
    have hexp : (n : ℂ) * -(σ : ℂ) = (-(σ : ℂ)) * (n : ℂ) := by ring
    rw [hexp]
    set ex : ℂ := Complex.exp ((-(σ : ℂ)) * (n : ℂ))
    ring

/-- Expand `shellRaw` into `(s₁, s₂, p)` block-convolution sums over `Icc A (B_end - 1)`. -/
private lemma shellRaw_eq_expanded (A B_end C : ℕ) (hAB : A < B_end) :
    shellRaw A B_end C =
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        ((expandSignature 40 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          p.1 * ∑ r ∈ Finset.Icc A (B_end - 1),
            (trialRadialVal s₁ r * trialRadialVal s₂ r) *
              blockConv 40 (truncSeq 98264 (normWeight C)) p.2 r)).sum := by
  have hIco : Finset.Ico A B_end = Finset.Icc A (B_end - 1) := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  set f : ℕ → ℝ := normWeight C
  unfold shellRaw
  rw [hIco, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s₁ _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s₂ _ => ?_)
  have hcm : ∀ r ∈ Finset.Icc A (B_end - 1),
      trialRadialVal s₁ r * trialRadialVal s₂ r *
        cellMoment 40 (truncSeq 98264 f) (trialAngularSignature s₁ + trialAngularSignature s₂) r =
      ((expandSignature 40 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
        p.1 * (trialRadialVal s₁ r * trialRadialVal s₂ r *
          blockConv 40 (truncSeq 98264 f) p.2 r))).sum := by
    intro r _
    rw [trialAngularSignature_eq_coe, trialAngularSignature_eq_coe]
    have hcoe : (trialAngularList s₁ : Multiset ℕ) + (trialAngularList s₂ : Multiset ℕ) =
        ((trialAngularList s₁ ++ trialAngularList s₂ : List ℕ) : Multiset ℕ) :=
      (Multiset.coe_add _ _).symm
    rw [hcoe, cellMoment_eq_sum_blockConv]
    have hlmul : ∀ (c : ℝ) (L : List (ℝ × List ℕ)),
        c * (L.map (fun p => p.1 * blockConv 40 (truncSeq 98264 f) p.2 r)).sum =
        (L.map (fun p => p.1 * (c * blockConv 40 (truncSeq 98264 f) p.2 r))).sum := by
      intro c L; induction L with
      | nil => simp only [List.map_nil, List.sum_nil, mul_zero]
      | cons p ps ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]; ring
    exact hlmul _ _
  rw [Finset.sum_congr rfl hcm]
  have hswap_list : ∀ (L : List (ℝ × List ℕ)),
      ∑ r ∈ Finset.Icc A (B_end - 1),
        (L.map (fun p => p.1 * (trialRadialVal s₁ r * trialRadialVal s₂ r *
          blockConv 40 (truncSeq 98264 f) p.2 r))).sum =
      (L.map (fun p => p.1 * ∑ r ∈ Finset.Icc A (B_end - 1),
        trialRadialVal s₁ r * trialRadialVal s₂ r *
          blockConv 40 (truncSeq 98264 f) p.2 r)).sum := by
    intro L; induction L with
    | nil => simp only [List.map_nil, List.sum_nil, Finset.sum_const_zero]
    | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
  exact hswap_list _

/-- Expand the DFT average of `shellFreqTerm` using `dft_radial_identity`, keeping `D` symbolic. -/
private lemma shellDFT_eq_expanded {M : ℕ} (hMpos : 0 < M) (σ : ℝ) (A B_end C D : ℕ)
    (hAB : A < B_end) (hD_eq : 40 * 98264 + 1 = D) :
    (1 / (M : ℝ)) * (∑ m ∈ Finset.range M, shellFreqTerm M σ A B_end C m).re =
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        ((expandSignature 40 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          p.1 * ∑ r ∈ Finset.Icc A (B_end - 1),
            (trialRadialVal s₁ r * trialRadialVal s₂ r) *
            ∑ n ∈ Finset.range D,
              if (M : ℤ) ∣ ((n : ℤ) - (r : ℤ)) then
                blockConv 40 (truncSeq 98264 (normWeight C)) p.2 n * Real.exp (σ * ((r : ℝ) - (n : ℝ)))
              else 0)).sum := by
  set f : ℕ → ℝ := normWeight C
  have hfreq_rew : ∀ m ∈ Finset.range M,
      shellFreqTerm M σ A B_end C m =
        ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc A (B_end - 1),
            ((trialRadialVal s₁ r * trialRadialVal s₂ r : ℝ) : ℂ) *
              Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity M ^ (-(r : ℤ))) ^ m) *
          ((expandSignature 40 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
            (p.1 : ℂ) * ∑ n ∈ Finset.range D,
              (blockConv 40 (truncSeq 98264 f) p.2 n : ℂ) *
                Complex.exp ((-(σ : ℂ)) * (n : ℂ)) * (rootOfUnity M ^ (n : ℤ)) ^ m)).sum :=
    fun m _ => shellFreqTerm_eq_genPoly M σ A B_end C D m hAB hD_eq
  rw [Finset.sum_congr rfl hfreq_rew, Finset.sum_comm, Complex.re_sum, Finset.mul_sum]
  clear hfreq_rew
  refine Finset.sum_congr rfl (fun s₁ _ => ?_)
  rw [Finset.sum_comm, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s₂ _ => ?_)
  set R_fn : ℕ → ℝ := fun r => trialRadialVal s₁ r * trialRadialVal s₂ r
  have hswap_m : ∀ (L : List (ℝ × List ℕ)),
      (1 / (M : ℝ)) * (∑ m ∈ Finset.range M,
        (∑ r ∈ Finset.Icc A (B_end - 1),
          (R_fn r : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity M ^ (-(r : ℤ))) ^ m) *
        (L.map (fun p => (p.1 : ℂ) * ∑ n ∈ Finset.range D,
          (blockConv 40 (truncSeq 98264 f) p.2 n : ℂ) *
            Complex.exp ((-(σ : ℂ)) * (n : ℂ)) * (rootOfUnity M ^ (n : ℤ)) ^ m)).sum).re =
      (L.map (fun p => p.1 * ∑ r ∈ Finset.Icc A (B_end - 1), R_fn r *
        ∑ n ∈ Finset.range D,
          if (M : ℤ) ∣ ((n : ℤ) - (r : ℤ)) then
            blockConv 40 (truncSeq 98264 f) p.2 n * Real.exp (σ * ((r : ℝ) - (n : ℝ)))
          else 0)).sum := by
    intro L; induction L with
    | nil => simp only [List.map_nil, List.sum_nil, mul_zero, Finset.sum_const_zero, Complex.zero_re]
    | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib,
          Complex.add_re, ih]
        refine congrArg (· + _) ?_
        have hpull : (∑ m ∈ Finset.range M,
            (∑ r ∈ Finset.Icc A (B_end - 1),
              (R_fn r : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity M ^ (-(r : ℤ))) ^ m) *
            ((p.1 : ℂ) * ∑ n ∈ Finset.range D,
              (blockConv 40 (truncSeq 98264 f) p.2 n : ℂ) *
                Complex.exp ((-(σ : ℂ)) * (n : ℂ)) * (rootOfUnity M ^ (n : ℤ)) ^ m)) =
            (p.1 : ℂ) * ∑ m ∈ Finset.range M,
              (∑ r ∈ Finset.Icc A (B_end - 1),
                (R_fn r : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity M ^ (-(r : ℤ))) ^ m) *
              (∑ n ∈ Finset.range D,
                (blockConv 40 (truncSeq 98264 f) p.2 n : ℂ) *
                  Complex.exp ((-(σ : ℂ)) * (n : ℂ)) * (rootOfUnity M ^ (n : ℤ)) ^ m) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          set X : ℂ := ∑ r ∈ Finset.Icc A (B_end - 1),
            (R_fn r : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity M ^ (-(r : ℤ))) ^ m
          set Y : ℂ := ∑ n ∈ Finset.range D,
            (blockConv 40 (truncSeq 98264 f) p.2 n : ℂ) *
              Complex.exp ((-(σ : ℂ)) * (n : ℂ)) * (rootOfUnity M ^ (n : ℤ)) ^ m
          ring
        rw [hpull, Complex.re_ofReal_mul]
        have hid := dft_radial_identity (D := D) hMpos σ (r1 := A) (r2 := B_end - 1)
          R_fn (blockConv 40 (truncSeq 98264 f) p.2)
        rw [← hid]
        set S : ℝ := (∑ m ∈ Finset.range M,
          (∑ r ∈ Finset.Icc A (B_end - 1),
            (R_fn r : ℂ) * Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity M ^ (-(r : ℤ))) ^ m) *
          (∑ n ∈ Finset.range D,
            (blockConv 40 (truncSeq 98264 f) p.2 n : ℂ) *
              Complex.exp ((-(σ : ℂ)) * (n : ℂ)) * (rootOfUnity M ^ (n : ℤ)) ^ m)).re
        ring
  exact hswap_m _

/-- Exact difference between DFT average and `shellRaw`, keeping `D` symbolic. -/
private lemma shellDFT_sub_shellRaw_eq {M : ℕ} (hMpos : 0 < M) (σ : ℝ) (A B_end C D : ℕ)
    (hAB : A < B_end) (hD_eq : 40 * 98264 + 1 = D) :
    (1 / (M : ℝ)) * (∑ m ∈ Finset.range M, shellFreqTerm M σ A B_end C m).re -
      shellRaw A B_end C =
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        ((expandSignature 40 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          p.1 * ((∑ r ∈ Finset.Icc A (B_end - 1),
              (trialRadialVal s₁ r * trialRadialVal s₂ r) *
              ∑ n ∈ Finset.range D,
                if (M : ℤ) ∣ ((n : ℤ) - (r : ℤ)) then
                  blockConv 40 (truncSeq 98264 (normWeight C)) p.2 n * Real.exp (σ * ((r : ℝ) - (n : ℝ)))
                else 0) -
            ∑ r ∈ Finset.Icc A (B_end - 1),
              (trialRadialVal s₁ r * trialRadialVal s₂ r) *
                blockConv 40 (truncSeq 98264 (normWeight C)) p.2 r))).sum := by
  rw [shellDFT_eq_expanded hMpos σ A B_end C D hAB hD_eq, shellRaw_eq_expanded A B_end C hAB,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun s₁ _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun s₂ _ => ?_)
  have hsub_list : ∀ (L : List (ℝ × List ℕ)) (g₁ g₂ : ℝ × List ℕ → ℝ),
      (L.map g₁).sum - (L.map g₂).sum = (L.map (fun p => g₁ p - g₂ p)).sum := by
    intro L g₁ g₂; induction L with
    | nil => simp only [List.map_nil, List.sum_nil, sub_self]
    | cons p ps ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring
  rw [hsub_list]
  refine congrArg List.sum (List.map_congr_left (fun p _ => ?_))
  rw [← mul_sub]

/-- Triangle inequality + `dft_aliasing_abs_le` per `(s₁, s₂, p)`, keeping `D` symbolic. -/
private lemma shellDFT_sub_shellRaw_abs_le_sum {M : ℕ} (hM : 98264 ≤ M) {σ : ℝ} (hσ : 0 ≤ σ)
    {A B_end C D : ℕ} (hAB : A < B_end) (hB : B_end ≤ 98264) (hBD : B_end ≤ D) :
    |∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
      ((expandSignature 40 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
        p.1 * ((∑ r ∈ Finset.Icc A (B_end - 1),
            (trialRadialVal s₁ r * trialRadialVal s₂ r) *
            ∑ n ∈ Finset.range D,
              if (M : ℤ) ∣ ((n : ℤ) - (r : ℤ)) then
                blockConv 40 (truncSeq 98264 (normWeight C)) p.2 n * Real.exp (σ * ((r : ℝ) - (n : ℝ)))
              else 0) -
          ∑ r ∈ Finset.Icc A (B_end - 1),
            (trialRadialVal s₁ r * trialRadialVal s₂ r) *
              blockConv 40 (truncSeq 98264 (normWeight C)) p.2 r))).sum| ≤
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        Real.exp (-σ * (M : ℝ)) *
          (∑ r ∈ Finset.Ico A B_end, |trialRadialVal s₁ r * trialRadialVal s₂ r| * Real.exp (σ * (r : ℝ))) *
          ((expandSignature 40 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
            |p.1| * ∑ n ∈ Finset.range D, blockConv 40 (truncSeq 98264 (normWeight C)) p.2 n)).sum := by
  have hMpos : 0 < M := by omega
  have hIco : Finset.Ico A B_end = Finset.Icc A (B_end - 1) := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  set f : ℕ → ℝ := normWeight C
  have hf_nn : ∀ j, 0 ≤ f j := normWeight_nonneg C
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun s₁ _ => ?_))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun s₂ _ => ?_))
  set R_fn : ℕ → ℝ := fun r => trialRadialVal s₁ r * trialRadialVal s₂ r
  set E_M : ℝ := Real.exp (-σ * (M : ℝ))
  set R_sum : ℝ := ∑ r ∈ Finset.Ico A B_end, |R_fn r| * Real.exp (σ * (r : ℝ))
  have hlist_abs : ∀ (L : List (ℝ × List ℕ)),
      |(L.map (fun p => p.1 * ((∑ r ∈ Finset.Icc A (B_end - 1),
          R_fn r *
          ∑ n ∈ Finset.range D,
            if (M : ℤ) ∣ ((n : ℤ) - (r : ℤ)) then
              blockConv 40 (truncSeq 98264 f) p.2 n * Real.exp (σ * ((r : ℝ) - (n : ℝ)))
            else 0) -
        ∑ r ∈ Finset.Icc A (B_end - 1),
          R_fn r * blockConv 40 (truncSeq 98264 f) p.2 r))).sum| ≤
      E_M * R_sum *
        (L.map (fun p => |p.1| * ∑ n ∈ Finset.range D, blockConv 40 (truncSeq 98264 f) p.2 n)).sum := by
    intro L; induction L with
    | nil => simp only [List.map_nil, List.sum_nil, abs_zero, mul_zero, le_rfl]
    | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        refine (abs_add_le _ _).trans (add_le_add ?_ ih)
        rw [abs_mul]
        have hal := dft_aliasing_abs_le (D := D) hMpos (σ' := 0) hσ
          (r1 := A) (r2 := B_end - 1) (by omega) (by omega)
          R_fn (blockConv 40 (truncSeq 98264 f) p.2)
          (fun n => blockConv_nonneg (truncSeq_nonneg hf_nn) 40 p.2 n)
        simp only [sub_zero, neg_zero, zero_mul, Real.exp_zero, mul_one, ← hIco] at hal
        rw [← hIco]
        set B_sum : ℝ := ∑ n ∈ Finset.range D, blockConv 40 (truncSeq 98264 f) p.2 n
        calc |p.1| * |(∑ r ∈ Finset.Ico A B_end, _) - _|
            ≤ |p.1| * (R_sum * E_M * B_sum) := mul_le_mul_of_nonneg_left hal (abs_nonneg _)
          _ = E_M * R_sum * (|p.1| * B_sum) := by ring
  exact hlist_abs _

/-- Exact DFT-minus-aliasing bound for a single shell `(A, B_end, C)` with `A < B_end ≤ 98264`. -/
theorem shellRaw_sub_dft_abs_le {M : ℕ} (hM : 98264 ≤ M) {σ : ℝ} (hσ : 0 ≤ σ)
    {A B_end C : ℕ} (hAB : A < B_end) (hB : B_end ≤ 98264) :
    |(1 / (M : ℝ)) * (∑ m ∈ Finset.range M, shellFreqTerm M σ A B_end C m).re -
      shellRaw A B_end C| ≤
      Real.exp (-σ * (M : ℝ)) *
        ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Ico A B_end, |trialRadialVal s₁ r * trialRadialVal s₂ r| * Real.exp (σ * (r : ℝ))) *
          ((expandSignature 40 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
            |p.1| * ∑ n ∈ Finset.range (40 * 98264 + 1),
              blockConv 40 (truncSeq 98264 (normWeight C)) p.2 n)).sum := by
  have hMpos : 0 < M := by omega
  generalize hD_eq : 40 * 98264 + 1 = D
  rw [shellDFT_sub_shellRaw_eq hMpos σ A B_end C D hAB hD_eq]
  refine (shellDFT_sub_shellRaw_abs_le_sum hM hσ hAB hB (by omega)).trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s₁ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s₂ _ => ?_)
  set E_M : ℝ := Real.exp (-σ * (M : ℝ))
  set R_sum : ℝ := ∑ r ∈ Finset.Ico A B_end, |trialRadialVal s₁ r * trialRadialVal s₂ r| * Real.exp (σ * (r : ℝ))
  set L_sum : ℝ := ((expandSignature 40 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
    |p.1| * ∑ n ∈ Finset.range D, blockConv 40 (truncSeq 98264 (normWeight C)) p.2 n)).sum
  ring

end TrialIHDFTBridge

end PrimeGap186
