import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCapScale
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCore

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186 Complex

def toIBox2 (a : IBox2) : IBox :=
  ⟨fdivNat a.lo 100, cdivNat a.hi 100⟩

lemma mem_toIBox2 {a : IBox2} {x : ℝ} (hx : a.mem x) : (toIBox2 a).mem x := by
  unfold toIBox2 IBox.mem
  have h100 : (0 : ℕ) < 100 := by decide
  have h100z : (0 : ℤ) < 100 := by decide
  have hsc : (iScale2 : ℝ) = (100 : ℝ) * (iScale : ℝ) := by
    unfold iScale2 iScale; norm_num
  have hlo_z : fdivNat a.lo 100 * 100 ≤ a.lo := by
    rw [fdivNat_eq_ediv a.lo h100]
    exact Int.ediv_mul_le a.lo (by decide : (100 : ℤ) ≠ 0)
  have hhi_z : a.hi ≤ cdivNat a.hi 100 * 100 := by
    rw [cdivNat_eq_intDivCeil a.hi h100]
    unfold intDivCeil
    have hc := Int.ediv_mul_le (-a.hi) (by decide : (100 : ℤ) ≠ 0)
    push_cast; linarith
  have hlo_r : ((fdivNat a.lo 100 : ℤ) : ℝ) / (iScale : ℝ) ≤ (a.lo : ℝ) / (iScale2 : ℝ) := by
    rw [hsc, div_le_div_iff₀ iScale_pos (mul_pos (by norm_num) iScale_pos)]
    have : ((fdivNat a.lo 100 : ℤ) : ℝ) * 100 ≤ (a.lo : ℝ) := by exact_mod_cast hlo_z
    nlinarith [iScale_pos]
  have hhi_r : (a.hi : ℝ) / (iScale2 : ℝ) ≤ ((cdivNat a.hi 100 : ℤ) : ℝ) / (iScale : ℝ) := by
    rw [hsc, div_le_div_iff₀ (mul_pos (by norm_num) iScale_pos) iScale_pos]
    have : (a.hi : ℝ) ≤ ((cdivNat a.hi 100 : ℤ) : ℝ) * 100 := by exact_mod_cast hhi_z
    nlinarith [iScale_pos]
  exact ⟨hlo_r.trans hx.1, hx.2.trans hhi_r⟩

def cbExpNegRootTight2 (m jc shift : ℕ) : CBox :=
  let r2 := IBox2.expSplit2 (-(7 * ((jc - shift : ℕ) : ℤ))) 20000
  let cs := IBox2.cosSinOctant2 32768 (m * jc)
  ⟨toIBox2 (r2.mulFast cs.1), toIBox2 (r2.mulFast cs.2)⟩

lemma mem_cbExpNegRootTight2 (m jc shift : ℕ) :
    (cbExpNegRootTight2 m jc shift).mem
      (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (((jc - shift : ℕ) : ℝ) : ℂ)) *
        rootOfUnity jM ^ (m * jc)) := by
  unfold cbExpNegRootTight2; dsimp only
  have hr2 := IBox2.mem_expSplit2 (-(7 * ((jc - shift : ℕ) : ℤ))) (by decide : (0 : ℤ) < 20000)
  have hcs := IBox2.mem_cosSinOctant2 (K := 32768) (by decide) (m * jc)
  set r : ℝ := Real.exp ((-(7 * ((jc - shift : ℕ) : ℤ) : ℤ) : ℝ) / (20000 : ℝ))
  set θ : ℝ := 2 * Real.pi * ((m * jc : ℕ) : ℝ) / ((8 * 32768 : ℕ) : ℝ)
  have hre : (toIBox2 ((IBox2.expSplit2 (-(7 * ((jc - shift : ℕ) : ℤ))) 20000).mulFast
      (IBox2.cosSinOctant2 32768 (m * jc)).1)).mem (r * Real.cos θ) :=
    mem_toIBox2 (IBox2.mem_mulFast hr2 hcs.1)
  have him : (toIBox2 ((IBox2.expSplit2 (-(7 * ((jc - shift : ℕ) : ℤ))) 20000).mulFast
      (IBox2.cosSinOctant2 32768 (m * jc)).2)).mem (r * Real.sin θ) :=
    mem_toIBox2 (IBox2.mem_mulFast hr2 hcs.2)
  have hval : Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (((jc - shift : ℕ) : ℝ) : ℂ)) *
        rootOfUnity jM ^ (m * jc) =
      ((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [rootOfUnity_pow]
    have h1 : Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (((jc - shift : ℕ) : ℝ) : ℂ)) = (r : ℂ) := by
      dsimp [r]; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have h2 : Complex.exp (((m * jc : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (jM : ℂ))) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      congr 1; dsimp [θ, jM]; push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  rw [hval]
  exact ⟨by simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero] using hre,
         by simpa only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero] using him⟩

def cbExpPosConjRootTight2 (m rc : ℕ) : CBox :=
  let r2 := IBox2.expSplit2 (7 * (rc : ℤ)) 20000
  let cs := IBox2.cosSinOctant2 32768 (m * rc)
  ⟨toIBox2 (r2.mulFast cs.1), toIBox2 (r2.mulFast cs.2.neg)⟩

lemma mem_cbExpPosConjRootTight2 (m rc : ℕ) :
    (cbExpPosConjRootTight2 m rc).mem
      (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (rc : ℂ)) *
        rootOfUnity jM ^ (-((m * rc : ℕ) : ℤ))) := by
  unfold cbExpPosConjRootTight2; dsimp only
  have hr2 := IBox2.mem_expSplit2 (7 * (rc : ℤ)) (by decide : (0 : ℤ) < 20000)
  have hcs := IBox2.mem_cosSinOctant2 (K := 32768) (by decide) (m * rc)
  set r : ℝ := Real.exp (((7 * (rc : ℤ) : ℤ) : ℝ) / (20000 : ℝ))
  set θ : ℝ := 2 * Real.pi * ((m * rc : ℕ) : ℝ) / ((8 * 32768 : ℕ) : ℝ)
  have hre : (toIBox2 ((IBox2.expSplit2 (7 * (rc : ℤ)) 20000).mulFast
      (IBox2.cosSinOctant2 32768 (m * rc)).1)).mem (r * Real.cos θ) :=
    mem_toIBox2 (IBox2.mem_mulFast hr2 hcs.1)
  have him : (toIBox2 ((IBox2.expSplit2 (7 * (rc : ℤ)) 20000).mulFast
      (IBox2.cosSinOctant2 32768 (m * rc)).2.neg)).mem (r * (-Real.sin θ)) :=
    mem_toIBox2 (IBox2.mem_mulFast hr2 (IBox2.mem_neg hcs.2))
  have hval : Complex.exp (((7 / 20000 : ℝ) : ℂ) * (rc : ℂ)) *
        rootOfUnity jM ^ (-((m * rc : ℕ) : ℤ)) =
      ((r * Real.cos θ : ℝ) : ℂ) + ((r * (-Real.sin θ) : ℝ) : ℂ) * Complex.I := by
    have hzpow : rootOfUnity jM ^ (-((m * rc : ℕ) : ℤ)) = Complex.exp ((-(θ : ℂ)) * Complex.I) := by
      rw [zpow_neg, zpow_natCast, rootOfUnity_pow, ← Complex.exp_neg]
      congr 1; dsimp [θ, jM]; push_cast; ring
    have h1 : Complex.exp (((7 / 20000 : ℝ) : ℂ) * (rc : ℂ)) = (r : ℂ) := by
      dsimp [r]; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [h1, hzpow, show (-(θ : ℂ)) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_mul, Complex.ofReal_mul]
    push_cast; ring
  rw [hval]
  exact ⟨by simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero] using hre,
         by simpa only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero] using him⟩

private lemma norm_pow_sub_pow_le {w w₀ : ℂ} {R₀ R : ℝ}
    (h0 : ‖w₀‖ ≤ R₀) (hr : ‖w - w₀‖ ≤ R) :
    ∀ n : ℕ, ‖w ^ n - w₀ ^ n‖ ≤ (R₀ + R) ^ n - R₀ ^ n := by
  intro n
  have hR0 : 0 ≤ R₀ := (norm_nonneg w₀).trans h0
  have hR : 0 ≤ R := (norm_nonneg (w - w₀)).trans hr
  have hw : ‖w‖ ≤ R₀ + R := by
    have htri : ‖w‖ = ‖(w - w₀) + w₀‖ := by ring_nf
    rw [htri]
    exact (norm_add_le _ _).trans (by linarith only [h0, hr])
  induction n with
  | zero => simp
  | succ k ih =>
    have hfac : w ^ (k + 1) - w₀ ^ (k + 1) = (w - w₀) * w ^ k + w₀ * (w ^ k - w₀ ^ k) := by ring
    rw [hfac]
    have h1 : ‖(w - w₀) * w ^ k‖ ≤ R * (R₀ + R) ^ k := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul hr (pow_le_pow_left₀ (norm_nonneg w) hw k) (pow_nonneg (norm_nonneg w) k) hR
    have h2 : ‖w₀ * (w ^ k - w₀ ^ k)‖ ≤ R₀ * ((R₀ + R) ^ k - R₀ ^ k) := by
      rw [norm_mul]
      exact mul_le_mul h0 ih (norm_nonneg _) hR0
    have htot := (norm_add_le _ _).trans (add_le_add h1 h2)
    have hrhs : R * (R₀ + R) ^ k + R₀ * ((R₀ + R) ^ k - R₀ ^ k) = (R₀ + R) ^ (k + 1) - R₀ ^ (k + 1) := by
      rw [pow_succ, pow_succ]; ring
    linarith only [htot, hrhs]

def cboxPowCentered (z : CBox) (n : ℕ) : CBox :=
  let mx : ℤ := (z.re.lo + z.re.hi) / 2
  let my : ℤ := (z.im.lo + z.im.hi) / 2
  let z0 : CBox := ⟨⟨mx, mx⟩, ⟨my, my⟩⟩
  let dx : ℤ := intMaxFast (z.re.hi - mx) (mx - z.re.lo)
  let dy : ℤ := intMaxFast (z.im.hi - my) (my - z.im.lo)
  let r : ℤ := ((Nat.sqrt (dx.toNat * dx.toNat + dy.toNat * dy.toNat) + 1 : ℕ) : ℤ)
  let normZ0 : ℤ := ((Nat.sqrt (mx.natAbs * mx.natAbs + my.natAbs * my.natAbs) + 1 : ℕ) : ℤ)
  let pZ0 := z0.pow n
  let err := (((IBox.mk (normZ0 + r) (normZ0 + r)).pow n).sub ((IBox.mk normZ0 normZ0).pow n)).hi
  pZ0.widen err

lemma mem_cboxPowCentered {z : CBox} {w : ℂ} (hw : z.mem w) (n : ℕ) :
    (cboxPowCentered z n).mem (w ^ n) := by
  unfold cboxPowCentered; dsimp only
  set mx : ℤ := (z.re.lo + z.re.hi) / 2
  set my : ℤ := (z.im.lo + z.im.hi) / 2
  set z0 : CBox := ⟨⟨mx, mx⟩, ⟨my, my⟩⟩
  set dx : ℤ := intMaxFast (z.re.hi - mx) (mx - z.re.lo)
  set dy : ℤ := intMaxFast (z.im.hi - my) (my - z.im.lo)
  set r : ℤ := ((Nat.sqrt (dx.toNat * dx.toNat + dy.toNat * dy.toNat) + 1 : ℕ) : ℤ)
  set normZ0 : ℤ := ((Nat.sqrt (mx.natAbs * mx.natAbs + my.natAbs * my.natAbs) + 1 : ℕ) : ℤ)
  set w₀ : ℂ := ⟨(mx : ℝ) / (iScale : ℝ), (my : ℝ) / (iScale : ℝ)⟩
  have hz0 : z0.mem w₀ := ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩
  have hpZ0 : (z0.pow n).mem (w₀ ^ n) := CBox.mem_pow hz0 n
  have hre_le : z.re.lo ≤ z.re.hi := by
    have h1 := hw.1.1.trans hw.1.2
    rw [div_le_div_iff_of_pos_right iScale_pos] at h1; exact_mod_cast h1
  have him_le : z.im.lo ≤ z.im.hi := by
    have h1 := hw.2.1.trans hw.2.2
    rw [div_le_div_iff_of_pos_right iScale_pos] at h1; exact_mod_cast h1
  have hdx_nn : 0 ≤ dx := by
    have h1 : 0 ≤ z.re.hi - mx := by dsimp [mx]; omega
    exact h1.trans (by dsimp [dx]; rw [intMaxFast_eq]; exact le_max_left _ _)
  have hdy_nn : 0 ≤ dy := by
    have h1 : 0 ≤ z.im.hi - my := by dsimp [my]; omega
    exact h1.trans (by dsimp [dy]; rw [intMaxFast_eq]; exact le_max_left _ _)
  have hre_diff : |w.re - w₀.re| ≤ (dx : ℝ) / (iScale : ℝ) := by
    have hmax1 : z.re.hi - mx ≤ dx := by dsimp [dx]; rw [intMaxFast_eq]; exact le_max_left _ _
    have hmax2 : mx - z.re.lo ≤ dx := by dsimp [dx]; rw [intMaxFast_eq]; exact le_max_right _ _
    have h1 : ((z.re.hi - mx : ℤ) : ℝ) / (iScale : ℝ) ≤ (dx : ℝ) / (iScale : ℝ) :=
      div_le_div_of_nonneg_right (Int.cast_le.mpr hmax1) iScale_pos.le
    have h2 : ((mx - z.re.lo : ℤ) : ℝ) / (iScale : ℝ) ≤ (dx : ℝ) / (iScale : ℝ) :=
      div_le_div_of_nonneg_right (Int.cast_le.mpr hmax2) iScale_pos.le
    push_cast at h1 h2
    rw [sub_div] at h1 h2
    rw [abs_le]
    have hw0re : w₀.re = (mx : ℝ) / (iScale : ℝ) := rfl
    constructor <;> linarith [hw.1.1, hw.1.2, h1, h2, hw0re]
  have him_diff : |w.im - w₀.im| ≤ (dy : ℝ) / (iScale : ℝ) := by
    have hmax1 : z.im.hi - my ≤ dy := by dsimp [dy]; rw [intMaxFast_eq]; exact le_max_left _ _
    have hmax2 : my - z.im.lo ≤ dy := by dsimp [dy]; rw [intMaxFast_eq]; exact le_max_right _ _
    have h1 : ((z.im.hi - my : ℤ) : ℝ) / (iScale : ℝ) ≤ (dy : ℝ) / (iScale : ℝ) :=
      div_le_div_of_nonneg_right (Int.cast_le.mpr hmax1) iScale_pos.le
    have h2 : ((my - z.im.lo : ℤ) : ℝ) / (iScale : ℝ) ≤ (dy : ℝ) / (iScale : ℝ) :=
      div_le_div_of_nonneg_right (Int.cast_le.mpr hmax2) iScale_pos.le
    push_cast at h1 h2
    rw [sub_div] at h1 h2
    rw [abs_le]
    have hw0im : w₀.im = (my : ℝ) / (iScale : ℝ) := rfl
    constructor <;> linarith [hw.2.1, hw.2.2, h1, h2, hw0im]
  have hnorm_diff : ‖w - w₀‖ ≤ (r : ℝ) / (iScale : ℝ) := by
    have hdx_eq : (dx.toNat : ℝ) = (dx : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hdx_nn
    have hdy_eq : (dy.toNat : ℝ) = (dy : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hdy_nn
    have hsq1 : (w.re - w₀.re) ^ 2 ≤ ((dx.toNat : ℝ) / (iScale : ℝ)) ^ 2 := by
      rw [← sq_abs, hdx_eq]; exact pow_le_pow_left₀ (abs_nonneg _) hre_diff 2
    have hsq2 : (w.im - w₀.im) ^ 2 ≤ ((dy.toNat : ℝ) / (iScale : ℝ)) ^ 2 := by
      rw [← sq_abs, hdy_eq]; exact pow_le_pow_left₀ (abs_nonneg _) him_diff 2
    have hnat : dx.toNat * dx.toNat + dy.toNat * dy.toNat ≤
        (Nat.sqrt (dx.toNat * dx.toNat + dy.toNat * dy.toNat) + 1) ^ 2 :=
      le_of_lt (by simpa [sq] using Nat.lt_succ_sqrt (dx.toNat * dx.toNat + dy.toNat * dy.toNat))
    have hr_sq : ((dx.toNat : ℝ) / (iScale : ℝ)) ^ 2 + ((dy.toNat : ℝ) / (iScale : ℝ)) ^ 2 ≤
        ((r : ℝ) / (iScale : ℝ)) ^ 2 := by
      have hcast : ((dx.toNat * dx.toNat + dy.toNat * dy.toNat : ℕ) : ℝ) ≤
          (((Nat.sqrt (dx.toNat * dx.toNat + dy.toNat * dy.toNat) + 1) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      rw [div_pow, div_pow, ← add_div, div_pow]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      dsimp [r]; push_cast; linarith only [hcast]
    have hnsq : ‖w - w₀‖ ^ 2 = (w.re - w₀.re) ^ 2 + (w.im - w₀.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [Complex.sub_re, Complex.sub_im]; ring
    have hr_nn : 0 ≤ (r : ℝ) / (iScale : ℝ) := div_nonneg (by dsimp [r]; positivity) iScale_pos.le
    nlinarith [norm_nonneg (w - w₀), hr_nn, hnsq, hsq1, hsq2, hr_sq]
  have hnorm_w0 : ‖w₀‖ ≤ (normZ0 : ℝ) / (iScale : ℝ) := by
    have hnat : mx.natAbs * mx.natAbs + my.natAbs * my.natAbs ≤
        (Nat.sqrt (mx.natAbs * mx.natAbs + my.natAbs * my.natAbs) + 1) ^ 2 :=
      le_of_lt (by simpa [sq] using Nat.lt_succ_sqrt (mx.natAbs * mx.natAbs + my.natAbs * my.natAbs))
    have hcast : ((mx.natAbs * mx.natAbs + my.natAbs * my.natAbs : ℕ) : ℝ) ≤
        (((Nat.sqrt (mx.natAbs * mx.natAbs + my.natAbs * my.natAbs) + 1) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hmx : ((mx.natAbs : ℝ)) ^ 2 = (mx : ℝ) ^ 2 := by
      have : (mx.natAbs : ℝ) = |(mx : ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [this, sq_abs]
    have hmy : ((my.natAbs : ℝ)) ^ 2 = (my : ℝ) ^ 2 := by
      have : (my.natAbs : ℝ) = |(my : ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [this, sq_abs]
    have hsq_r : (w₀.re) ^ 2 + (w₀.im) ^ 2 ≤ ((normZ0 : ℝ) / (iScale : ℝ)) ^ 2 := by
      have h1 : (mx : ℝ) ^ 2 + (my : ℝ) ^ 2 ≤ (normZ0 : ℝ) ^ 2 := by
        dsimp [normZ0]; push_cast at hcast ⊢; nlinarith only [hcast, hmx, hmy]
      have hw0re : w₀.re = (mx : ℝ) / (iScale : ℝ) := rfl
      have hw0im : w₀.im = (my : ℝ) / (iScale : ℝ) := rfl
      rw [hw0re, hw0im, div_pow, div_pow, ← add_div, div_pow]
      exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
    have hnsq : ‖w₀‖ ^ 2 = w₀.re ^ 2 + w₀.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hnn : 0 ≤ (normZ0 : ℝ) / (iScale : ℝ) := div_nonneg (by dsimp [normZ0]; positivity) iScale_pos.le
    nlinarith [norm_nonneg w₀, hnn, hnsq, hsq_r]
  have hsub_le := norm_pow_sub_pow_le hnorm_w0 hnorm_diff n
  have hbox_err : (((IBox.mk (normZ0 + r) (normZ0 + r)).pow n).sub ((IBox.mk normZ0 normZ0).pow n)).mem
      (((normZ0 : ℝ) / (iScale : ℝ) + (r : ℝ) / (iScale : ℝ)) ^ n - ((normZ0 : ℝ) / (iScale : ℝ)) ^ n) := by
    have h1 : (IBox.mk (normZ0 + r) (normZ0 + r)).mem ((normZ0 : ℝ) / (iScale : ℝ) + (r : ℝ) / (iScale : ℝ)) := by
      unfold IBox.mem; rw [← add_div]; push_cast; exact ⟨le_rfl, le_rfl⟩
    have h2 : (IBox.mk normZ0 normZ0).mem ((normZ0 : ℝ) / (iScale : ℝ)) := ⟨le_rfl, le_rfl⟩
    exact IBox.mem_sub (IBox.mem_pow h1 n) (IBox.mem_pow h2 n)
  exact CBox.mem_widen hpZ0 (hsub_le.trans hbox_err.2)

def evalPsiMat10Tight (Q : List CBox) : List (List CBox) :=
  let zeroC := CBox.ofIBox (IBox.ofInt 0)
  let p0 := Q.getD 0 zeroC
  let p0_33 := cboxPowCentered p0 33
  let p0_0 := CBox.ofIBox (IBox.ofInt 1)
  let p0_1 := p0_0.mulFast p0
  let p0_2 := p0_1.mulFast p0
  let p0_3 := p0_2.mulFast p0
  let p0_4 := p0_3.mulFast p0
  let p0_5 := p0_4.mulFast p0
  let p0_6 := p0_5.mulFast p0
  let p0Pow : ℕ → CBox
    | 0 => p0_0 | 1 => p0_1 | 2 => p0_2 | 3 => p0_3 | 4 => p0_4 | 5 => p0_5 | _ => p0_6
  (List.finRange 11).map (fun s₁ =>
    (List.finRange 11).map (fun s₂ =>
      let acc := (pairTuples39 s₁ s₂).foldl (fun a p =>
        let prod := p.2.foldl (fun q e => q.mulFast (Q.getD e zeroC)) (CBox.ofIBox (IBox.ofInt (p.1 : ℤ)))
        a.add (prod.mulFast (p0Pow (6 - p.2.length)))) zeroC
      (acc.mulFast p0_33).divNat (10 ^ (trialAngularDeg s₁ + trialAngularDeg s₂))))

lemma mem_psiMatLookup_evalPsiMat10Tight {N_tr : ℕ} {f : ℕ → ℝ} {z : ℂ}
    {Q_boxes : List CBox}
    (hQ : ∀ e, e < 13 → (Q_boxes.getD e (CBox.ofIBox (IBox.ofInt 0))).mem
      (((10 : ℝ) ^ e : ℂ) * shellGenPolyN N_tr f e z))
    (s₁ s₂ : Fin 11) :
    (psiMatLookup (evalPsiMat10Tight Q_boxes) s₁ s₂).mem
      (((pairTuples39 s₁ s₂).map (fun p =>
        (p.1 : ℂ) * blockGenPoly39 N_tr f p.2 z)).sum) := by
  set zeroC := CBox.ofIBox (IBox.ofInt 0)
  set p0 := Q_boxes.getD 0 zeroC
  set v0 : ℂ := shellGenPolyN N_tr f 0 z
  have hp0 : p0.mem v0 := by simpa [p0, v0] using hQ 0 (by decide)
  have hp0_33 : (cboxPowCentered p0 33).mem (v0 ^ 33) := mem_cboxPowCentered hp0 33
  set p0_0 := CBox.ofIBox (IBox.ofInt 1)
  set p0_1 := p0_0.mulFast p0
  set p0_2 := p0_1.mulFast p0
  set p0_3 := p0_2.mulFast p0
  set p0_4 := p0_3.mulFast p0
  set p0_5 := p0_4.mulFast p0
  set p0_6 := p0_5.mulFast p0
  let p0Pow : ℕ → CBox
    | 0 => p0_0 | 1 => p0_1 | 2 => p0_2 | 3 => p0_3 | 4 => p0_4 | 5 => p0_5 | _ => p0_6
  have hp0_0 : p0_0.mem (v0 ^ 0) := by
    simpa [p0_0] using CBox.mem_ofIBox (IBox.mem_ofInt 1)
  have hp0_1 : p0_1.mem (v0 ^ 1) := by
    have h := CBox.mem_mulFast hp0_0 hp0; simpa [pow_zero, one_mul, pow_one] using h
  have hp0_2 : p0_2.mem (v0 ^ 2) := by
    have h := CBox.mem_mulFast hp0_1 hp0; simpa [pow_succ] using h
  have hp0_3 : p0_3.mem (v0 ^ 3) := by
    have h := CBox.mem_mulFast hp0_2 hp0; simpa [pow_succ] using h
  have hp0_4 : p0_4.mem (v0 ^ 4) := by
    have h := CBox.mem_mulFast hp0_3 hp0; simpa [pow_succ] using h
  have hp0_5 : p0_5.mem (v0 ^ 5) := by
    have h := CBox.mem_mulFast hp0_4 hp0; simpa [pow_succ] using h
  have hp0_6 : p0_6.mem (v0 ^ 6) := by
    have h := CBox.mem_mulFast hp0_5 hp0; simpa [pow_succ] using h
  have hpPow : ∀ k ≤ 6, (p0Pow k).mem (v0 ^ k) := by
    intro k hk
    interval_cases k
    · exact hp0_0
    · exact hp0_1
    · exact hp0_2
    · exact hp0_3
    · exact hp0_4
    · exact hp0_5
    · exact hp0_6
  have hprod : ∀ (L : List ℕ) (acc : CBox) (accVal : ℂ),
      (∀ e ∈ L, e < 13) → acc.mem accVal →
      (L.foldl (fun q e => q.mulFast (Q_boxes.getD e zeroC)) acc).mem
        (accVal * (((10 : ℝ) ^ L.sum : ℂ) * (L.map (fun e => shellGenPolyN N_tr f e z)).prod)) := by
    intro L; induction L with
    | nil => intro acc accVal _ ha; simpa using ha
    | cons e rest ih =>
      intro acc accVal hL ha
      simp only [List.foldl_cons, List.sum_cons, List.map_cons, List.prod_cons, pow_add]
      have he := hQ e (hL e (by simp))
      have hstep := ih (acc.mulFast (Q_boxes.getD e zeroC))
        (accVal * (((10 : ℝ) ^ e : ℂ) * shellGenPolyN N_tr f e z))
        (fun x hx => hL x (by simp [hx])) (CBox.mem_mulFast ha he)
      convert hstep using 1; push_cast; ring
  have hdeg := pairTuples39_deg_sum s₁ s₂
  have hfold : ∀ (L : List (ℕ × List ℕ)) (acc : CBox) (accVal : ℂ),
      (∀ p ∈ L, p.2.length ≤ 6 ∧ (∀ e ∈ p.2, e < 13) ∧
        p.2.sum = trialAngularDeg s₁ + trialAngularDeg s₂) →
      acc.mem accVal →
      (L.foldl (fun a p =>
        let prod := p.2.foldl (fun q e => q.mulFast (Q_boxes.getD e zeroC)) (CBox.ofIBox (IBox.ofInt (p.1 : ℤ)))
        a.add (prod.mulFast (p0Pow (6 - p.2.length)))) acc).mem
        (accVal + (((10 : ℝ) ^ (trialAngularDeg s₁ + trialAngularDeg s₂) : ℂ) *
          (L.map (fun p => (p.1 : ℂ) * (p.2.map (fun e => shellGenPolyN N_tr f e z)).prod *
            v0 ^ (6 - p.2.length))).sum)) := by
    intro L; induction L with
    | nil => intro acc accVal _ ha; simpa using ha
    | cons p ps ih =>
      intro acc accVal hL ha
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hp := hL p (by simp)
      have hc : (CBox.ofIBox (IBox.ofInt (p.1 : ℤ))).mem (p.1 : ℂ) := by
        simpa only [Int.cast_natCast, Complex.ofReal_natCast] using CBox.mem_ofIBox (IBox.mem_ofInt (p.1 : ℤ))
      have hpr := hprod p.2 (CBox.ofIBox (IBox.ofInt (p.1 : ℤ))) (p.1 : ℂ) hp.2.1 hc
      rw [hp.2.2] at hpr
      have hterm := CBox.mem_mulFast hpr (hpPow (6 - p.2.length) (by omega))
      have hrec := ih _ _ (fun q hq => hL q (by simp [hq])) (CBox.mem_add ha hterm)
      convert hrec using 1; ring
  have hacc := hfold (pairTuples39 s₁ s₂) zeroC 0 hdeg (by simpa [zeroC] using CBox.mem_ofIBox (IBox.mem_ofInt 0))
  rw [zero_add] at hacc
  have hmul33 := CBox.mem_mulFast hacc hp0_33
  have h10pos : 0 < 10 ^ (trialAngularDeg s₁ + trialAngularDeg s₂) := by positivity
  have hdiv := CBox.mem_divNat h10pos hmul33
  unfold psiMatLookup evalPsiMat10Tight
  have h1 : s₁.1 < ((List.finRange 11).map (fun s₁ =>
      (List.finRange 11).map (fun s₂ =>
        ((pairTuples39 s₁ s₂).foldl (fun a p =>
          let prod := p.2.foldl (fun q e => q.mulFast (Q_boxes.getD e zeroC)) (CBox.ofIBox (IBox.ofInt (p.1 : ℤ)))
          a.add (prod.mulFast (p0Pow (6 - p.2.length)))) zeroC).mulFast (cboxPowCentered p0 33)
        |>.divNat (10 ^ (trialAngularDeg s₁ + trialAngularDeg s₂))))).length := by simp [s₁.2]
  rw [List.getD_eq_getElem _ _ h1, List.getElem_map, List.getElem_finRange]
  rw [List.getD_eq_getElem _ _ (by simp [s₂.2]), List.getElem_map, List.getElem_finRange]
  simp only [Fin.cast_mk, Fin.eta]
  convert hdiv using 1
  have hne : ((10 ^ (trialAngularDeg s₁ + trialAngularDeg s₂) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by positivity)
  have hcast : (((10 : ℝ) ^ (trialAngularDeg s₁ + trialAngularDeg s₂) : ℝ) : ℂ) =
      ((10 ^ (trialAngularDeg s₁ + trialAngularDeg s₂) : ℕ) : ℂ) := by push_cast; rfl
  have hsum_mul : ((pairTuples39 s₁ s₂).map (fun p =>
        (p.1 : ℂ) * (p.2.map (fun e => shellGenPolyN N_tr f e z)).prod * v0 ^ (6 - p.2.length))).sum * v0 ^ 33 =
      ((pairTuples39 s₁ s₂).map (fun p => (p.1 : ℂ) * blockGenPoly39 N_tr f p.2 z)).sum := by
    have haux : ∀ L : List (ℕ × List ℕ), (∀ p ∈ L, p.2.length ≤ 6) →
        (L.map (fun p => (p.1 : ℂ) * (p.2.map (fun e => shellGenPolyN N_tr f e z)).prod *
          v0 ^ (6 - p.2.length))).sum * v0 ^ 33 =
        (L.map (fun p => (p.1 : ℂ) * blockGenPoly39 N_tr f p.2 z)).sum := by
      intro L hL; induction L with
      | nil => simp
      | cons p ps ih =>
        rw [List.map_cons, List.sum_cons, add_mul, ih (fun q hq => hL q (by simp [hq])), List.map_cons, List.sum_cons]
        refine congrArg (· + _) ?_
        unfold blockGenPoly39
        have hp_len := hL p (by simp)
        have hexp : 6 - p.2.length + 33 = 39 - p.2.length := by omega
        dsimp [v0]
        rw [mul_assoc, ← pow_add, hexp]
    exact haux (pairTuples39 s₁ s₂) (fun p hp => (hdeg p hp).1)
  rw [mul_assoc, hsum_mul]
  push_cast
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num : (10 : ℂ) ≠ 0))]

def evalRBlockPowListBoxTight2 (a b rc W L Nt m : ℕ) (sps : List ℤ) : List CBox :=
  let expRc := cbExpPosConjRootTight2 m rc
  let uBox := expArgPosBox jM m W jSigmaNum jSigmaDen
  let basis := evalCBasis uBox Nt
  let uRe := IBox.ofRat (7 * (W : ℤ)) 20000
  let uIm := IBox.pi.mulFast (IBox.ofRat (2 * (W : ℤ) * (m : ℤ)) (jM : ℤ))
  let uHi := uRe.add uIm
  let expU := uHi.expHalve 13
  let expRcHi := toIBox2 (IBox2.expSplit2 (7 * (rc : ℤ)) 20000)
  let remBox := (powDivFactBox uHi Nt).mulFast expU
  let errInt := ((expRcHi.mulFast (IBox.ofInt ((b - a : ℕ) : ℤ))).mulFast remBox).hi
  (List.range (2 * L)).map (fun d =>
    let moms := (List.range Nt).map (fun n =>
      IBox.ofRat (sps.getD (d + n) 0) ((W : ℤ) ^ (d + n)))
    evalBlockFromBasis expRc moms basis errInt)

theorem mem_evalRBlockPowListBoxTight2 {a b rc W L Nt P m : ℕ}
    (hab : a ≤ b) (hW : 0 < W) (hW_le : W ≤ 1400) (hm : m < 112)
    (hdist : ∀ r ∈ Finset.Ico a b, |(r : ℝ) - (rc : ℝ)| ≤ (W : ℝ))
    (hP : 2 * L + Nt ≤ P + 1) :
    ∀ d < 2 * L,
      ((evalRBlockPowListBoxTight2 a b rc W L Nt m (shiftedPowSums a b rc P)).getD d
        (CBox.ofIBox (IBox.ofInt 0))).mem
        (∑ r ∈ Finset.Ico a b, (((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) *
          (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) := by
  intro d hd
  set w : ℂ := ((7 / 20000 : ℝ) : ℂ) + (-(2 * Real.pi * (m : ℝ) / (jM : ℝ)) : ℝ) * Complex.I
  have hsum_eq : (∑ r ∈ Finset.Ico a b, (((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) *
        (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) =
      ∑ r ∈ Finset.Ico a b, (((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) * Complex.exp (w * (r : ℂ)) :=
    Finset.sum_congr rfl (fun r _ => by rw [exp_pos_conj_root_eq])
  rw [hsum_eq]
  have hexp : (cbExpPosConjRootTight2 m rc).mem (Complex.exp (w * (rc : ℂ))) := by
    have h := mem_cbExpPosConjRootTight2 m rc
    rwa [exp_pos_conj_root_eq jM m rc (7 / 20000 : ℝ)] at h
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
      rw [this, abs_neg, abs_of_nonneg (by unfold jM; positivity)]
    have h3 : (|w.re| + |w.im|) * (W : ℝ) = uReR + uImR := by rw [hwre, hwim]; dsimp [uReR, uImR]; ring
    nlinarith [hnorm, hWr]
  have huHi_m : ((IBox.ofRat (7 * (W : ℤ)) 20000).add
      (IBox.pi.mulFast (IBox.ofRat (2 * (W : ℤ) * (m : ℤ)) (jM : ℤ)))).mem (uReR + uImR) := by
    refine IBox.mem_add ?_ (IBox.mem_mulFast IBox.mem_pi ?_)
    · have h1 := IBox.mem_ofRat (7 * (W : ℤ)) (by decide : (0 : ℤ) < 20000)
      convert h1 using 1; dsimp [uReR]; push_cast; ring
    · have h1 := IBox.mem_ofRat (2 * (W : ℤ) * (m : ℤ)) (by decide : (0 : ℤ) < (jM : ℤ))
      convert h1 using 1; push_cast; ring
  have huHi_small : |(uReR + uImR) / ((2 ^ 13 : ℕ) : ℝ)| ≤ 1 / 1000 := by
    rw [abs_of_nonneg (by dsimp [uReR, uImR, jM]; positivity)]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hW_r : (W : ℝ) ≤ 1400 := by exact_mod_cast hW_le
    have hm_r : (m : ℝ) ≤ 112 := by exact_mod_cast (le_of_lt hm)
    have hprod : (W : ℝ) * (m : ℝ) ≤ 1400 * 112 :=
      mul_le_mul hW_r hm_r (Nat.cast_nonneg m) (by norm_num)
    dsimp [uReR, uImR, jM]
    have h1 : Real.pi * (2 * (W : ℝ) * (m : ℝ) / 262144) ≤ 4 * (2 * (1400 * 112) / 262144) := by
      have hwm_nn : 0 ≤ 2 * (W : ℝ) * (m : ℝ) / 262144 := by positivity
      have hwm_le : 2 * (W : ℝ) * (m : ℝ) / 262144 ≤ 2 * (1400 * 112) / 262144 := by linarith only [hprod]
      exact mul_le_mul hpi.le hwm_le hwm_nn (by norm_num)
    norm_num at h1 ⊢
    linarith only [hW_r, h1]
  have hexpRc_m : (toIBox2 (IBox2.expSplit2 (7 * (rc : ℤ)) 20000)).mem (Real.exp (w.re * (rc : ℝ))) := by
    have h := mem_toIBox2 (IBox2.mem_expSplit2 (7 * (rc : ℤ)) (by decide : (0 : ℤ) < 20000))
    convert h using 1; dsimp [w]; simp; ring
  have hba_m : (IBox.ofInt ((b - a : ℕ) : ℤ)).mem ((b - a : ℕ) : ℝ) := by
    simpa using IBox.mem_ofInt ((b - a : ℕ) : ℤ)
  have hrem_m := IBox.mem_mulFast (mem_powDivFactBox huHi_m Nt) (IBox.mem_expHalve 13 huHi_m huHi_small)
  have hprod_m := IBox.mem_mulFast (IBox.mem_mulFast hexpRc_m hba_m) hrem_m
  have hsum_abs : ∑ r ∈ Finset.Ico a b, |(((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d| ≤ ((b - a : ℕ) : ℝ) := by
    calc ∑ r ∈ Finset.Ico a b, |(((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d|
        ≤ ∑ _r ∈ Finset.Ico a b, (1 : ℝ) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [abs_pow]
          exact pow_le_one₀ (abs_nonneg _) (by rw [abs_div, abs_of_pos hWr, div_le_one hWr]; exact hdist r hr)
      _ = ((b - a : ℕ) : ℝ) := by simp
  have hmono_rem : (‖w‖ * (W : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (W : ℝ)) ≤
      (uReR + uImR) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (uReR + uImR) :=
    mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw_le Nt) (by positivity))
      (Real.exp_le_exp.mpr hw_le) (Real.exp_nonneg _) (by positivity)
  have herr : Real.exp (w.re * (rc : ℝ)) *
      (∑ r ∈ Finset.Ico a b, |(((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d|) *
      ((‖w‖ * (W : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (W : ℝ))) ≤
      (((((toIBox2 (IBox2.expSplit2 (7 * (rc : ℤ)) 20000)).mulFast (IBox.ofInt ((b - a : ℕ) : ℤ))).mulFast
        ((powDivFactBox ((IBox.ofRat (7 * (W : ℤ)) 20000).add
          (IBox.pi.mulFast (IBox.ofRat (2 * (W : ℤ) * (m : ℤ)) (jM : ℤ)))) Nt).mulFast
          (((IBox.ofRat (7 * (W : ℤ)) 20000).add
            (IBox.pi.mulFast (IBox.ofRat (2 * (W : ℤ) * (m : ℤ)) (jM : ℤ)))).expHalve 13))).hi : ℤ) : ℝ) / (iScale : ℝ) := by
    have hstep := mul_le_mul
      (mul_le_mul_of_nonneg_left hsum_abs (Real.exp_nonneg (w.re * (rc : ℝ))))
      hmono_rem (by positivity) (mul_nonneg (Real.exp_nonneg (w.re * (rc : ℝ))) (Nat.cast_nonneg _))
    exact hstep.trans hprod_m.2
  have hmain := mem_evalBlockFromBasis (a := a) (b := b) (jc := rc) (W := W) (Nt := Nt)
    hW hdist (g := fun r => (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d) (w := w) hexp
    hbasis.1 hbasis.2
    (moms := (List.range Nt).map (fun n => IBox.ofRat ((shiftedPowSums a b rc P).getD (d + n) 0) ((W : ℤ) ^ (d + n))))
    (by simp)
    (fun n hn => by
      have h1 := hmoms n hn
      rwa [List.getD_eq_getElem _ _ (by simp [hn])])
    herr
  unfold evalRBlockPowListBoxTight2; dsimp only
  rw [List.getD_eq_getElem _ _ (by simp [hd]), List.getElem_map, List.getElem_range]
  exact hmain

lemma mem_jRemBox1400Iter140 {m Nt : ℕ} (hm : m < 140) :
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
    have hwre : |w.re| = 7 / 20000 := by
      have : w.re = -(7 / 20000 : ℝ) := by simp [w]
      rw [this, abs_neg]; norm_num
    have hwim : |w.im| = 2 * Real.pi * (m : ℝ) / (jM : ℝ) := by
      have : w.im = 2 * Real.pi * (m : ℝ) / (jM : ℝ) := by simp [w]
      rw [this, abs_of_nonneg (by unfold jM; positivity)]
    have h3 : (|w.re| + |w.im|) * 1400 = uRe + uIm := by rw [hwre, hwim]; dsimp [uRe, uIm]; ring
    nlinarith [hnorm]
  have huHi_m : ((IBox.ofRat (7 * 1400) 20000).add
      (IBox.pi.mulFast (IBox.ofRat (2 * 1400 * (m : ℤ)) (jM : ℤ)))).mem (uRe + uIm) := by
    refine IBox.mem_add ?_ (IBox.mem_mulFast IBox.mem_pi ?_)
    · convert IBox.mem_ofRat (7 * 1400) (by decide : (0 : ℤ) < 20000) using 1; dsimp [uRe]; norm_num
    · have h1 := IBox.mem_ofRat (2 * 1400 * (m : ℤ)) (by decide : (0 : ℤ) < (jM : ℤ))
      convert h1 using 1; push_cast; ring
  have huHi_small : |(uRe + uIm) / ((2 ^ 13 : ℕ) : ℝ)| ≤ 1 / 1000 := by
    rw [abs_of_nonneg (by dsimp [uRe, uIm, jM]; positivity)]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hm_r : (m : ℝ) ≤ 140 := by exact_mod_cast (le_of_lt hm)
    dsimp [uRe, uIm, jM]; norm_num
    nlinarith only [hpi, hm_r]
  have hrem_m := IBox.mem_mulFast (mem_powDivFactBox huHi_m Nt) (IBox.mem_expHalve 13 huHi_m huHi_small)
  have hmono : (‖w‖ * 1400) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * 1400) ≤
      (uRe + uIm) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (uRe + uIm) :=
    mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw_le Nt) (by positivity))
      (Real.exp_le_exp.mpr hw_le) (Real.exp_nonneg _) (by positivity)
  exact ⟨(uRe + uIm) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (uRe + uIm), hmono, hrem_m⟩

lemma mem_evalPBlockDegsAuxTight10_2 {a b jc m Nt shift : ℕ}
    (hm : m < 140) (hsh : shift ≤ jc) (hNt : Nt + 13 ≤ 37)
    (hdist : ∀ j ∈ Finset.Ico a b, |(j : ℝ) - (jc : ℝ)| ≤ (1400 : ℝ))
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j)
    {moms : List IBox} (hmlen : moms.length = 36)
    (hmoms : ∀ r < 36, (moms.getD r (IBox.ofInt 0)).mem
      (∑ j ∈ Finset.Ico a b, (8 * f j) * (((j : ℝ) - (jc : ℝ)) / 1400) ^ r)) :
    let uBox := expArgNegBox jM m 1400 jSigmaNum jSigmaDen
    let basis := evalCBasis uBox Nt
    let z_jc := cbExpNegRootTight2 m jc shift
    let expNeg := toIBox2 (IBox2.expSplit2 (-(7 * ((jc - shift : ℕ) : ℤ))) 20000)
    let cBox := IBox.ofRat (10 * (2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)
    let dBox := IBox.ofRat (10 * 1400 * 2742997) 258046918656
    (evalPBlockDegsAux basis z_jc (jRemBox1400Iter m Nt) expNeg cBox dBox 13 moms).length = 13 ∧
    ∀ e < 13, ((evalPBlockDegsAux basis z_jc (jRemBox1400Iter m Nt) expNeg cBox dBox 13 moms).getD e
      (CBox.ofIBox (IBox.ofInt 0))).mem
      ((Real.exp ((7 / 20000 : ℝ) * (shift : ℝ)) : ℂ) *
        ∑ j ∈ Finset.Ico a b, (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ e : ℝ) : ℂ) *
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) := by
  set w : ℂ := (-((7 / 20000 : ℝ)) : ℝ) + ((2 * Real.pi * (m : ℝ) / (jM : ℝ)) : ℝ) * Complex.I
  set uBox := expArgNegBox jM m 1400 jSigmaNum jSigmaDen
  set basis := evalCBasis uBox Nt
  set z_jc := cbExpNegRootTight2 m jc shift
  set expNeg := toIBox2 (IBox2.expSplit2 (-(7 * ((jc - shift : ℕ) : ℤ))) 20000)
  set cBox := IBox.ofRat (10 * (2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)
  set dBox := IBox.ofRat (10 * 1400 * 2742997) 258046918656
  set s : ℝ := Real.exp ((7 / 20000 : ℝ) * (shift : ℝ))
  have hs_nn : 0 ≤ s := Real.exp_nonneg _
  have hu : uBox.mem (w * (1400 : ℂ)) := by
    have h := mem_expArgNegBox (M := jM) (m := m) (W := 1400) (sigmaNum := jSigmaNum) (sigmaDen := jSigmaDen) (by decide) (by decide)
    convert h using 1; dsimp [w, jSigmaNum, jSigmaDen]; push_cast; ring
  have hbas := mem_evalCBasis hu Nt
  have hw_exp : ∀ j : ℕ, Complex.exp (w * (j : ℂ)) =
      Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j) := by
    intro j
    have h := exp_neg_root_pow_eq jM m j (7 / 20000 : ℝ)
    rw [mul_pow, ← Complex.exp_nat_mul, ← pow_mul] at h
    have h1 : Complex.exp (w * (j : ℂ)) =
        Complex.exp ((-((7 / 20000 : ℝ) : ℂ) + (2 * Real.pi * (m : ℝ) / (jM : ℝ) : ℝ) * Complex.I) * (j : ℂ)) := by
      dsimp [w]; congr 1
    rw [h1, ← h, mul_comm (j : ℂ)]
  have hz : z_jc.mem ((s : ℂ) * Complex.exp (w * (jc : ℂ))) := by
    have h : z_jc.mem (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (((jc - shift : ℕ) : ℝ) : ℂ)) * rootOfUnity jM ^ (m * jc)) :=
      mem_cbExpNegRootTight2 m jc shift
    have hval : (s : ℂ) * Complex.exp (w * (jc : ℂ)) =
        Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (((jc - shift : ℕ) : ℝ) : ℂ)) * rootOfUnity jM ^ (m * jc) := by
      rw [hw_exp jc, ← mul_assoc]
      congr 1
      dsimp only [s]
      rw [Complex.ofReal_exp, ← Complex.exp_add, Nat.cast_sub hsh]
      congr 1
      push_cast; ring
    rw [hval]
    exact h
  have hexpNeg : expNeg.mem (s * Real.exp (w.re * (jc : ℝ))) := by
    have h := mem_toIBox2 (IBox2.mem_expSplit2 (-(7 * ((jc - shift : ℕ) : ℤ))) (by decide : (0 : ℤ) < 20000))
    dsimp only [expNeg]; convert h using 1
    have hsub : ((jc - shift : ℕ) : ℝ) = (jc : ℝ) - (shift : ℝ) := Nat.cast_sub hsh
    have hwre : w.re = -(7 / 20000 : ℝ) := by simp [w]
    dsimp [s]; rw [hwre, ← Real.exp_add]; push_cast; rw [hsub]; congr 1; ring
  have hc_m : cBox.mem (10 * (trialCellMidpoint jc : ℝ)) := by
    have h := IBox.mem_ofRat (10 * (2 * (jc : ℤ) + 1) * 2742997) (by decide : (0 : ℤ) < 2 * 258046918656)
    convert h using 1; unfold trialCellMidpoint trialMesh; push_cast; ring
  have hd_m : dBox.mem (10 * (1400 : ℝ) * (trialMesh : ℝ)) := by
    have h := IBox.mem_ofRat (10 * 1400 * 2742997) (by decide : (0 : ℤ) < 258046918656)
    convert h using 1; unfold trialMesh; push_cast; ring
  have hmid_eq : ∀ j : ℕ, 10 * (trialCellMidpoint jc : ℝ) + (10 * (1400 : ℝ) * (trialMesh : ℝ)) * (((j : ℝ) - (jc : ℝ)) / 1400) =
      10 * (trialCellMidpoint j : ℝ) := by
    intro j; unfold trialCellMidpoint trialMesh; push_cast; ring
  rcases mem_jRemBox1400Iter140 (m := m) (Nt := Nt) hm with ⟨Brem, hBrem_le, hBrem_mem⟩
  have hstep : ∀ (rem e0 : ℕ) (ms : List IBox),
      Nt + rem ≤ ms.length + 1 → rem ≤ ms.length →
      (∀ r < ms.length, (ms.getD r (IBox.ofInt 0)).mem
        (∑ j ∈ Finset.Ico a b, ((8 * f j) * (10 * (trialCellMidpoint j : ℝ)) ^ e0) * (((j : ℝ) - (jc : ℝ)) / 1400) ^ r)) →
      (evalPBlockDegsAux basis z_jc (jRemBox1400Iter m Nt) expNeg cBox dBox rem ms).length = rem ∧
      ∀ k < rem, ((evalPBlockDegsAux basis z_jc (jRemBox1400Iter m Nt) expNeg cBox dBox rem ms).getD k
        (CBox.ofIBox (IBox.ofInt 0))).mem
        ((s : ℂ) * ∑ j ∈ Finset.Ico a b, (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ (e0 + k) : ℝ) : ℂ) *
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) := by
    intro rem; induction rem with
    | zero => intro e0 ms _ _ _; exact ⟨rfl, fun k hk => by omega⟩
    | succ r ih =>
      intro e0 ms hlen hrem_le hms
      have hms_pos : 0 < ms.length := by omega
      have hNt_le : Nt ≤ ms.length := by omega
      have hm0 := hms 0 hms_pos
      have hm0_abs : ∑ j ∈ Finset.Ico a b, |(8 * f j) * (10 * (trialCellMidpoint j : ℝ)) ^ e0| ≤
          ((ms.getD 0 (IBox.ofInt 0)).absHi : ℝ) / (iScale : ℝ) := by
        have hnn : ∀ j ∈ Finset.Ico a b, 0 ≤ (8 * f j) * (10 * (trialCellMidpoint j : ℝ)) ^ e0 := fun j _ =>
          mul_nonneg (mul_nonneg (by norm_num) (hf_nn j)) (pow_nonneg (mul_nonneg (by norm_num) (by unfold trialCellMidpoint trialMesh; positivity)) _)
        have hsum_eq : ∑ j ∈ Finset.Ico a b, |(8 * f j) * (10 * (trialCellMidpoint j : ℝ)) ^ e0| =
            ∑ j ∈ Finset.Ico a b, ((8 * f j) * (10 * (trialCellMidpoint j : ℝ)) ^ e0) * (((j : ℝ) - (jc : ℝ)) / 1400) ^ 0 := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [abs_of_nonneg (hnn j hj), pow_zero, mul_one]
        rw [hsum_eq]
        exact (le_abs_self _).trans (IBox.abs_le_absHi hm0)
      have hm0_box : (IBox.mk 0 (ms.getD 0 (IBox.ofInt 0)).absHi).mem
          (∑ j ∈ Finset.Ico a b, |(8 * f j) * (10 * (trialCellMidpoint j : ℝ)) ^ e0|) :=
        ⟨by simp only [Int.cast_zero, zero_div]; exact Finset.sum_nonneg (fun j _ => abs_nonneg _), hm0_abs⟩
      have herr_mem := IBox.mem_mulFast (IBox.mem_mulFast hBrem_mem hexpNeg) hm0_box
      have herr_le : s * Real.exp (w.re * (jc : ℝ)) * (∑ j ∈ Finset.Ico a b, |(8 * f j) * (10 * (trialCellMidpoint j : ℝ)) ^ e0|) *
          ((‖w‖ * (1400 : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (1400 : ℝ))) ≤
          ((((jRemBox1400Iter m Nt).mulFast expNeg).mulFast (IBox.mk 0 (ms.getD 0 (IBox.ofInt 0)).absHi)).hi : ℝ) / (iScale : ℝ) := by
        have hnn_fac : 0 ≤ s * Real.exp (w.re * (jc : ℝ)) * (∑ j ∈ Finset.Ico a b, |(8 * f j) * (10 * (trialCellMidpoint j : ℝ)) ^ e0|) :=
          mul_nonneg (mul_nonneg hs_nn (Real.exp_nonneg _)) (Finset.sum_nonneg (fun j _ => abs_nonneg _))
        have h1 := mul_le_mul_of_nonneg_left hBrem_le hnn_fac
        have h2 := herr_mem.2
        linarith only [h1, h2]
      have hhead := mem_evalBlockFromBasis_scale (a := a) (b := b) (jc := jc) (W := 1400) (Nt := Nt)
        (by decide) hdist (g := fun j => (8 * f j) * (10 * (trialCellMidpoint j : ℝ)) ^ e0) (w := w) hs_nn hz
        hbas.1 hbas.2 hNt_le (fun n hn => hms n (lt_of_lt_of_le hn hNt_le)) herr_le
      have hhead_eq : ∑ j ∈ Finset.Ico a b, ((((8 * f j) * (10 * (trialCellMidpoint j : ℝ)) ^ e0 : ℝ) : ℂ) * Complex.exp (w * (j : ℂ))) =
          ∑ j ∈ Finset.Ico a b, (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ (e0 + 0) : ℝ) : ℂ) *
            (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j)) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [add_zero]; congr 1; exact hw_exp j
      rw [hhead_eq] at hhead
      have hlen_step := length_stepLinearMoms cBox dBox ms
      have hstep_m := mem_stepLinearMoms hc_m hd_m (fun k hk => by
        rw [← List.getD_eq_getElem _ (IBox.ofInt 0) hk]; exact hms k hk)
      have hnext_hms : ∀ k < (stepLinearMoms cBox dBox ms).length,
          ((stepLinearMoms cBox dBox ms).getD k (IBox.ofInt 0)).mem
            (∑ j ∈ Finset.Ico a b, ((8 * f j) * (10 * (trialCellMidpoint j : ℝ)) ^ (e0 + 1)) * (((j : ℝ) - (jc : ℝ)) / 1400) ^ k) := by
        intro k hk
        have hm_k := hstep_m k hk
        rw [List.getD_eq_getElem _ _ hk]
        convert hm_k using 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [pow_succ, hmid_eq j]; ring
      have htail := ih (e0 + 1) (stepLinearMoms cBox dBox ms) (by omega) (by omega) hnext_hms
      refine ⟨by simp [evalPBlockDegsAux, htail.1], fun k hk => ?_⟩
      cases k with
      | zero => simpa [evalPBlockDegsAux] using hhead
      | succ k' =>
        have hk'' : k' < r := by omega
        have ht := htail.2 k' hk''
        have heq : e0 + 1 + k' = e0 + (k' + 1) := by omega
        rw [heq] at ht
        simpa [evalPBlockDegsAux] using ht
  have hres := hstep 13 0 moms (by omega) (by omega) (fun r hr => by simpa [pow_zero, mul_one] using hmoms r (hmlen ▸ hr))
  exact ⟨hres.1, fun e he => by simpa [zero_add] using hres.2 e he⟩

def evalPBlocksFoldTight10_2 (m Nt shift : ℕ)
    (blocks : List (ℕ × ℕ × ℕ × List IBox)) (init : List CBox) : List CBox :=
  let uBox := expArgNegBox jM m 1400 jSigmaNum jSigmaDen
  let basis := evalCBasis uBox Nt
  let remBox := jRemBox1400Iter m Nt
  let dBox := IBox.ofRat (10 * 1400 * 2742997) 258046918656
  blocks.foldl (fun acc blk =>
    let jc := blk.2.2.1
    let moms := blk.2.2.2
    let eSh := toIBox2 (IBox2.expSplit2 (-(7 * ((jc - shift : ℕ) : ℤ))) 20000)
    let z_jc := cbExpNegRootTight2 m jc shift
    let cBox := IBox.ofRat (10 * (2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)
    let blkRes := evalPBlockDegsAux basis z_jc remBox eSh cBox dBox 13 moms
    List.zipWith CBox.add acc blkRes) init

def jExpNegShift35265Box : IBox := toIBox2 (IBox2.expSplit2 (-(7 * 35265)) 20000)

private lemma mem_jExpNegShift35265Box :
    jExpNegShift35265Box.mem (Real.exp (-((7 / 20000 : ℝ) * (35265 : ℝ)))) := by
  unfold jExpNegShift35265Box
  have h := mem_toIBox2 (IBox2.mem_expSplit2 (-(7 * 35265)) (by decide : (0 : ℤ) < 20000))
  convert h using 1; push_cast; ring

def evalCapPeMain10TightCore (m : ℕ) (commonBlocks tailBlocks : List (ℕ × ℕ × ℕ × List IBox)) : List CBox :=
  let z13 := List.replicate 13 (CBox.ofIBox (IBox.ofInt 0))
  let cRes := evalPBlocksFoldTight10_2 m 24 0 commonBlocks z13
  let tSh := evalPBlocksFoldTight10_2 m 24 35265 tailBlocks z13
  let tRes := tSh.map (fun z => ⟨z.re.mulFast jExpNegShift35265Box, z.im.mulFast jExpNegShift35265Box⟩)
  List.zipWith CBox.add cRes tRes

def evalCapPeMain10Tight (m : ℕ) (tailBlocks : List (ℕ × ℕ × ℕ × List IBox)) : List CBox :=
  evalCapPeMain10TightCore m pCommonBlocks15 tailBlocks

theorem mem_evalPBlocksFoldTight10_2 {m Nt shift A B : ℕ} (hm : m < 140) (hNt : Nt + 13 ≤ 37)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j)
    {blocks : List (ℕ × ℕ × ℕ × List IBox)}
    (hne : 0 < blocks.length)
    (hstart : (blocks.getD 0 (0, 0, 0, [])).1 = A)
    (hend : (blocks.getD (blocks.length - 1) (0, 0, 0, [])).2.1 = B)
    (hlink : ∀ i, i + 1 < blocks.length →
      (blocks.getD i (0, 0, 0, [])).2.1 = (blocks.getD (i + 1) (0, 0, 0, [])).1)
    (hblks : ∀ blk ∈ blocks,
      blk.1 ≤ blk.2.1 ∧ shift ≤ blk.2.2.1 ∧
      blk.2.2.1 ≤ blk.1 + 1400 ∧ blk.2.1 ≤ blk.2.2.1 + 1401 ∧
      blk.2.2.2.length = 36 ∧
      ∀ r < 36, (blk.2.2.2.getD r (IBox.ofInt 0)).mem
        (∑ j ∈ Finset.Ico blk.1 blk.2.1, (8 * f j) * (((j : ℝ) - (blk.2.2.1 : ℝ)) / 1400) ^ r))
    {init : List CBox} {initV : ℕ → ℂ}
    (hinit_len : init.length = 13)
    (hinit : ∀ e < 13, (init.getD e (CBox.ofIBox (IBox.ofInt 0))).mem (initV e)) :
    (evalPBlocksFoldTight10_2 m Nt shift blocks init).length = 13 ∧
    ∀ e < 13, ((evalPBlocksFoldTight10_2 m Nt shift blocks init).getD e (CBox.ofIBox (IBox.ofInt 0))).mem
      (initV e + (Real.exp ((7 / 20000 : ℝ) * (shift : ℝ)) : ℂ) *
        ∑ j ∈ Finset.Ico A B, (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ e : ℝ) : ℂ) *
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) := by
  unfold evalPBlocksFoldTight10_2; dsimp only
  induction blocks generalizing A init initV with
  | nil => simp at hne
  | cons hd tl ih =>
    have hhd := hblks hd (List.mem_cons_self ..)
    have hhd_a : hd.1 = A := by simpa using hstart
    have hdist : ∀ j ∈ Finset.Ico hd.1 hd.2.1, |(j : ℝ) - (hd.2.2.1 : ℝ)| ≤ (1400 : ℝ) := by
      intro j hj; rw [Finset.mem_Ico] at hj
      have h1 : (hd.1 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj.1
      have h2 : (j : ℝ) + 1 ≤ (hd.2.1 : ℝ) := by exact_mod_cast hj.2
      have h3 : (hd.2.2.1 : ℝ) ≤ (hd.1 : ℝ) + 1400 := by exact_mod_cast hhd.2.2.1
      have h4 : (hd.2.1 : ℝ) ≤ (hd.2.2.1 : ℝ) + 1401 := by exact_mod_cast hhd.2.2.2.1
      rw [abs_le]; constructor <;> linarith
    let basis := evalCBasis (expArgNegBox jM m 1400 jSigmaNum jSigmaDen) Nt
    let remBox := jRemBox1400Iter m Nt
    let dBox := IBox.ofRat (10 * 1400 * 2742997) 258046918656
    let z_jc := cbExpNegRootTight2 m hd.2.2.1 shift
    let eSh := toIBox2 (IBox2.expSplit2 (-(7 * ((hd.2.2.1 - shift : ℕ) : ℤ))) 20000)
    let cBox := IBox.ofRat (10 * (2 * (hd.2.2.1 : ℤ) + 1) * 2742997) (2 * 258046918656)
    have hblk := mem_evalPBlockDegsAuxTight10_2 (shift := shift) hm hhd.2.1 hNt hdist hf_nn
      hhd.2.2.2.2.1 hhd.2.2.2.2.2
    have hzip_len : (List.zipWith CBox.add init (evalPBlockDegsAux basis z_jc remBox eSh cBox dBox 13 hd.2.2.2)).length = 13 := by
      rw [List.length_zipWith, hinit_len, hblk.1, min_self]
    have hzip_mem : ∀ e < 13, ((List.zipWith CBox.add init (evalPBlockDegsAux basis z_jc remBox eSh cBox dBox 13 hd.2.2.2)).getD e
        (CBox.ofIBox (IBox.ofInt 0))).mem
        (initV e + (Real.exp ((7 / 20000 : ℝ) * (shift : ℝ)) : ℂ) *
          ∑ j ∈ Finset.Ico hd.1 hd.2.1, (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ e : ℝ) : ℂ) *
            (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) := by
      intro e he
      rw [List.getD_eq_getElem _ _ (by rw [hzip_len]; exact he), List.getElem_zipWith]
      have h1 := hinit e he; rw [List.getD_eq_getElem _ _ (by rw [hinit_len]; exact he)] at h1
      have h2 := hblk.2 e he; rw [List.getD_eq_getElem _ _ (by rw [hblk.1]; exact he)] at h2
      exact CBox.mem_add h1 h2
    cases tl with
    | nil =>
      have hhd_b : hd.2.1 = B := by simpa using hend
      refine ⟨by simpa only [List.foldl_cons, List.foldl_nil] using hzip_len, fun e he => ?_⟩
      simpa only [List.foldl_cons, List.foldl_nil, hhd_a, hhd_b] using hzip_mem e he
    | cons hd2 tl2 =>
      have hlink0 : hd.2.1 = hd2.1 := by simpa using hlink 0 (by simp)
      have hrec := ih (A := hd2.1) (by simp) (by simp) (by simpa using hend)
        (fun i hi => by simpa using hlink (i + 1) (by simp only [List.length_cons] at hi ⊢; omega))
        (fun b hb => hblks b (List.mem_cons_of_mem _ hb)) hzip_len hzip_mem
      refine ⟨by simpa only [List.foldl_cons] using hrec.1, fun e he => ?_⟩
      have hr := hrec.2 e he
      have hA_le_mid : A ≤ hd2.1 := by omega
      have hmid_le_B : hd2.1 ≤ B := by
        have hstep_le : ∀ (l : List (ℕ × ℕ × ℕ × List IBox)) (X : ℕ), 0 < l.length →
            (l.getD 0 (0, 0, 0, [])).1 = X → (l.getD (l.length - 1) (0, 0, 0, [])).2.1 = B →
            (∀ i, i + 1 < l.length → (l.getD i (0, 0, 0, [])).2.1 = (l.getD (i + 1) (0, 0, 0, [])).1) →
            (∀ b ∈ l, b.1 ≤ b.2.1) → X ≤ B := by
          intro l; induction l with
          | nil => intro _ h; simp at h
          | cons a1 rest ihr =>
            intro X _ hs1 he1 hl1 hb1
            have ha1 : a1.1 = X := by simpa using hs1
            have hab1 : a1.1 ≤ a1.2.1 := hb1 a1 (List.mem_cons_self ..)
            cases rest with
            | nil => have : a1.2.1 = B := by simpa using he1
                     omega
            | cons a2 r2 =>
              have hlk : a1.2.1 = a2.1 := by simpa using hl1 0 (by simp)
              have htail := ihr a2.1 (by simp) (by simp) (by simpa using he1)
                (fun i hi => by simpa using hl1 (i + 1) (by simp only [List.length_cons] at hi ⊢; omega))
                (fun b hb => hb1 b (List.mem_cons_of_mem _ hb))
              omega
        exact hstep_le (hd2 :: tl2) hd2.1 (by simp) (by simp) (by simpa using hend)
          (fun i hi => by simpa using hlink (i + 1) (by simp only [List.length_cons] at hi ⊢; omega))
          (fun b hb => (hblks b (List.mem_cons_of_mem _ hb)).1)
      have hsum : initV e + (Real.exp ((7 / 20000 : ℝ) * (shift : ℝ)) : ℂ) *
          (∑ j ∈ Finset.Ico hd.1 hd.2.1, (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ e : ℝ) : ℂ) *
            (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) +
          (Real.exp ((7 / 20000 : ℝ) * (shift : ℝ)) : ℂ) *
          (∑ j ∈ Finset.Ico hd2.1 B, (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ e : ℝ) : ℂ) *
            (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) =
          initV e + (Real.exp ((7 / 20000 : ℝ) * (shift : ℝ)) : ℂ) *
          (∑ j ∈ Finset.Ico A B, (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ e : ℝ) : ℂ) *
            (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) := by
        rw [add_assoc, ← mul_add, hhd_a, hlink0, Finset.sum_Ico_consecutive _ hA_le_mid hmid_le_B]
      rw [hsum] at hr
      simpa only [List.foldl_cons] using hr

private lemma pCommonBlocks15_chain_scale2 :
    0 < pCommonBlocks15.length ∧
    (pCommonBlocks15.getD 0 (0, 0, 0, [])).1 = 0 ∧
    (pCommonBlocks15.getD (pCommonBlocks15.length - 1) (0, 0, 0, [])).2.1 = 35265 ∧
    (List.range (pCommonBlocks15.length - 1)).all (fun i =>
      (pCommonBlocks15.getD i (0, 0, 0, [])).2.1 == (pCommonBlocks15.getD (i + 1) (0, 0, 0, [])).1) = true := by
  decide +kernel

private theorem mem_evalCapPeMain10TightCore {N_tr m : ℕ} (hm : m < 140) (hN1 : 35265 ≤ N_tr)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j)
    {commonBlocks tailBlocks : List (ℕ × ℕ × ℕ × List IBox)}
    (hcne : 0 < commonBlocks.length)
    (hcstart : (commonBlocks.getD 0 (0, 0, 0, [])).1 = 0)
    (hcend : (commonBlocks.getD (commonBlocks.length - 1) (0, 0, 0, [])).2.1 = 35265)
    (hclink : ∀ i, i + 1 < commonBlocks.length →
      (commonBlocks.getD i (0, 0, 0, [])).2.1 = (commonBlocks.getD (i + 1) (0, 0, 0, [])).1)
    (hcblks : ∀ blk ∈ commonBlocks,
      blk.1 ≤ blk.2.1 ∧ 0 ≤ blk.2.2.1 ∧
      blk.2.2.1 ≤ blk.1 + 1400 ∧ blk.2.1 ≤ blk.2.2.1 + 1401 ∧
      blk.2.2.2.length = 36 ∧
      ∀ r < 36, (blk.2.2.2.getD r (IBox.ofInt 0)).mem
        (∑ j ∈ Finset.Ico blk.1 blk.2.1, (8 * f j) * (((j : ℝ) - (blk.2.2.1 : ℝ)) / 1400) ^ r))
    (htne : 0 < tailBlocks.length)
    (htstart : (tailBlocks.getD 0 (0, 0, 0, [])).1 = 35265)
    (htend : (tailBlocks.getD (tailBlocks.length - 1) (0, 0, 0, [])).2.1 = N_tr)
    (htlink : ∀ i, i + 1 < tailBlocks.length →
      (tailBlocks.getD i (0, 0, 0, [])).2.1 = (tailBlocks.getD (i + 1) (0, 0, 0, [])).1)
    (htblks : ∀ blk ∈ tailBlocks,
      blk.1 ≤ blk.2.1 ∧ 35265 ≤ blk.2.2.1 ∧
      blk.2.2.1 ≤ blk.1 + 1400 ∧ blk.2.1 ≤ blk.2.2.1 + 1401 ∧
      blk.2.2.2.length = 36 ∧
      ∀ r < 36, (blk.2.2.2.getD r (IBox.ofInt 0)).mem
        (∑ j ∈ Finset.Ico blk.1 blk.2.1, (8 * f j) * (((j : ℝ) - (blk.2.2.1 : ℝ)) / 1400) ^ r)) :
    (evalCapPeMain10TightCore m commonBlocks tailBlocks).length = 13 ∧
    ∀ e < 13, ((evalCapPeMain10TightCore m commonBlocks tailBlocks).getD e (CBox.ofIBox (IBox.ofInt 0))).mem
      (((10 : ℝ) ^ e : ℂ) * shellGenPolyN N_tr (fun j => 8 * f j) e
        (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m)) := by
  have hz_len : (List.replicate 13 (CBox.ofIBox (IBox.ofInt 0))).length = 13 := by simp
  have hz_mem : ∀ e < 13, ((List.replicate 13 (CBox.ofIBox (IBox.ofInt 0))).getD e (CBox.ofIBox (IBox.ofInt 0))).mem (0 : ℂ) := by
    intro e he
    rw [List.getD_eq_getElem _ _ (by simp [he]), List.getElem_replicate]
    simpa using CBox.mem_ofIBox (IBox.mem_ofInt 0)
  have hpc := mem_evalPBlocksFoldTight10_2 (m := m) (Nt := 24) (shift := 0) (A := 0) (B := 35265)
    hm (by decide) hf_nn hcne hcstart hcend hclink hcblks hz_len hz_mem
  have hpt := mem_evalPBlocksFoldTight10_2 (m := m) (Nt := 24) (shift := 35265) (A := 35265) (B := N_tr)
    hm (by decide) hf_nn htne htstart htend htlink htblks hz_len hz_mem
  have heSh' := mem_jExpNegShift35265Box
  unfold evalCapPeMain10TightCore; dsimp only
  set pc := evalPBlocksFoldTight10_2 m 24 0 commonBlocks (List.replicate 13 (CBox.ofIBox (IBox.ofInt 0)))
  set pt := evalPBlocksFoldTight10_2 m 24 35265 tailBlocks (List.replicate 13 (CBox.ofIBox (IBox.ofInt 0)))
  set eSh := jExpNegShift35265Box
  have hlen : (List.zipWith CBox.add pc
      (pt.map (fun z => ⟨z.re.mulFast eSh, z.im.mulFast eSh⟩))).length = 13 := by
    rw [List.length_zipWith, List.length_map, hpc.1, hpt.1, min_self]
  refine ⟨hlen, fun e he => ?_⟩
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact he), List.getElem_zipWith, List.getElem_map]
  have h1 := hpc.2 e he; rw [List.getD_eq_getElem _ _ (by rw [hpc.1]; exact he), zero_add] at h1
  simp only [Nat.cast_zero, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul] at h1
  have h2 := hpt.2 e he; rw [List.getD_eq_getElem _ _ (by rw [hpt.1]; exact he), zero_add] at h2
  have h2_mul : (CBox.mk (pt[e]'(by rw [hpt.1]; exact he) |>.re.mulFast eSh)
      (pt[e]'(by rw [hpt.1]; exact he) |>.im.mulFast eSh)).mem
      (∑ j ∈ Finset.Ico 35265 N_tr, (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ e : ℝ) : ℂ) *
        (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) := by
    have hm2 : (CBox.mk (pt[e]'(by rw [hpt.1]; exact he) |>.re.mulFast eSh)
        (pt[e]'(by rw [hpt.1]; exact he) |>.im.mulFast eSh)).mem
        (((Real.exp ((7 / 20000 : ℝ) * (35265 : ℝ)) : ℂ) *
          ∑ j ∈ Finset.Ico 35265 N_tr, (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ e : ℝ) : ℂ) *
            (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) *
          (Real.exp (-((7 / 20000 : ℝ) * (35265 : ℝ))) : ℂ)) :=
      ⟨by rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; exact IBox.mem_mulFast h2.1 heSh',
       by rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]; exact IBox.mem_mulFast h2.2 heSh'⟩
    have hcancel : (Real.exp ((7 / 20000 : ℝ) * (35265 : ℝ)) : ℂ) *
        (Real.exp (-((7 / 20000 : ℝ) * (35265 : ℝ))) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    have hval : ∑ j ∈ Finset.Ico 35265 N_tr, (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ e : ℝ) : ℂ) *
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j)) =
        ((Real.exp ((7 / 20000 : ℝ) * (35265 : ℝ)) : ℂ) *
          ∑ j ∈ Finset.Ico 35265 N_tr, (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ e : ℝ) : ℂ) *
            (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) *
          (Real.exp (-((7 / 20000 : ℝ) * (35265 : ℝ))) : ℂ) := by
      calc ∑ j ∈ Finset.Ico 35265 N_tr, _
          = 1 * ∑ j ∈ Finset.Ico 35265 N_tr, _ := (one_mul _).symm
        _ = ((Real.exp ((7 / 20000 : ℝ) * (35265 : ℝ)) : ℂ) *
            (Real.exp (-((7 / 20000 : ℝ) * (35265 : ℝ))) : ℂ)) * ∑ j ∈ Finset.Ico 35265 N_tr, _ := by rw [hcancel]
        _ = _ := by ring
    rw [hval]; exact hm2
  have hsum := CBox.mem_add h1 h2_mul
  suffices hval : (((10 : ℝ) ^ e : ℂ) * shellGenPolyN N_tr (fun j => 8 * f j) e
      (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m)) =
      (∑ j ∈ Finset.Ico 0 35265, (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ e : ℝ) : ℂ) *
        (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) +
      (∑ j ∈ Finset.Ico 35265 N_tr, (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ e : ℝ) : ℂ) *
        (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) by
    rw [hval]; exact hsum
  unfold shellGenPolyN genPoly
  rw [Finset.mul_sum, ← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 35265) hN1]
  congr 1 <;> (refine Finset.sum_congr rfl fun j _ => ?_; rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← pow_mul, mul_comm (j : ℂ)]; push_cast; ring)

theorem mem_evalCapPeMain10Tight {N_tr m : ℕ} (hm : m < 140) (hN1 : 35265 ≤ N_tr)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j)
    (hf_lt : ∀ j < 35265, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)
    {tailBlocks : List (ℕ × ℕ × ℕ × List IBox)}
    (htne : 0 < tailBlocks.length)
    (htstart : (tailBlocks.getD 0 (0, 0, 0, [])).1 = 35265)
    (htend : (tailBlocks.getD (tailBlocks.length - 1) (0, 0, 0, [])).2.1 = N_tr)
    (htlink : ∀ i, i + 1 < tailBlocks.length →
      (tailBlocks.getD i (0, 0, 0, [])).2.1 = (tailBlocks.getD (i + 1) (0, 0, 0, [])).1)
    (htblks : ∀ blk ∈ tailBlocks,
      blk.1 ≤ blk.2.1 ∧ 35265 ≤ blk.2.2.1 ∧
      blk.2.2.1 ≤ blk.1 + 1400 ∧ blk.2.1 ≤ blk.2.2.1 + 1401 ∧
      blk.2.2.2.length = 36 ∧
      ∀ r < 36, (blk.2.2.2.getD r (IBox.ofInt 0)).mem
        (∑ j ∈ Finset.Ico blk.1 blk.2.1, (8 * f j) * (((j : ℝ) - (blk.2.2.1 : ℝ)) / 1400) ^ r)) :
    (evalCapPeMain10Tight m tailBlocks).length = 13 ∧
    ∀ e < 13, ((evalCapPeMain10Tight m tailBlocks).getD e (CBox.ofIBox (IBox.ofInt 0))).mem
      (((10 : ℝ) ^ e : ℂ) * shellGenPolyN N_tr (fun j => 8 * f j) e
        (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m)) :=
  mem_evalCapPeMain10TightCore hm hN1 hf_nn
    pCommonBlocks15_chain_scale2.1 pCommonBlocks15_chain_scale2.2.1 pCommonBlocks15_chain_scale2.2.2.1
    (fun i hi => eq_of_beq (List.all_eq_true.mp pCommonBlocks15_chain_scale2.2.2.2 i (List.mem_range.mpr (by omega))))
    (fun blk hblk => let h := mem_pCommonBlocks15 hf_lt blk hblk; ⟨h.1, Nat.zero_le _, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
    htne htstart htend htlink htblks

def evalPBlocksFoldIter2 (m Nt numDegs : ℕ) (blocks : List (ℕ × ℕ × ℕ × List IBox)) (init : List CBox) : List CBox :=
  let uBox := expArgNegBox jM m 1400 jSigmaNum jSigmaDen
  let basis := evalCBasis uBox Nt
  let remBox := jRemBox1400Iter m Nt
  let dBox := IBox.ofRat (1400 * 2742997) 258046918656
  blocks.foldl (fun acc blk =>
    let jc := blk.2.2.1
    let moms := blk.2.2.2
    let z_jc := cbExpNegRootTight2 m jc 0
    let expNeg := toIBox2 (IBox2.expSplit2 (-(7 * (jc : ℤ))) 20000)
    let cBox := IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)
    addCBoxLists acc (evalPBlockDegsAux basis z_jc remBox expNeg cBox dBox numDegs moms)) init

def evalCapPeMidFull140 (m : ℕ) (tailBlocks : List (ℕ × ℕ × ℕ × List IBox)) : List CBox :=
  let zero7 := List.replicate 7 (CBox.ofIBox (IBox.ofInt 0))
  let pCommon := evalPBlocksFoldIter2 m 30 7 pCommonBlocks15 zero7
  evalPBlocksFoldIter2 m 30 7 tailBlocks pCommon

lemma mem_evalPBlockDegsAuxIter2 {a b jc m Nt numDegs : ℕ} (hm : m < 140) (hNtDeg : Nt + numDegs ≤ 37) (hDeg : numDegs ≤ 36)
    (hdist : ∀ j ∈ Finset.Ico a b, |(j : ℝ) - (jc : ℝ)| ≤ (1400 : ℝ))
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j)
    {moms : List IBox} (hmlen : moms.length = 36)
    (hmoms : ∀ r < 36, (moms.getD r (IBox.ofInt 0)).mem
      (∑ j ∈ Finset.Ico a b, (8 * f j) * (((j : ℝ) - (jc : ℝ)) / 1400) ^ r)) :
    let uBox := expArgNegBox jM m 1400 jSigmaNum jSigmaDen
    let basis := evalCBasis uBox Nt
    let z_jc := cbExpNegRootTight2 m jc 0
    let expNeg := toIBox2 (IBox2.expSplit2 (-(7 * (jc : ℤ))) 20000)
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
  set z_jc := cbExpNegRootTight2 m jc 0
  set expNeg := toIBox2 (IBox2.expSplit2 (-(7 * (jc : ℤ))) 20000)
  set cBox := IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)
  set dBox := IBox.ofRat (1400 * 2742997) 258046918656
  have hw_exp : ∀ j : ℕ, Complex.exp (w * (j : ℂ)) =
      Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j) := by
    intro j
    have h := exp_neg_root_pow_eq jM m j (7 / 20000 : ℝ)
    rw [mul_pow, ← Complex.exp_nat_mul, ← pow_mul] at h
    have h1 : Complex.exp (w * (j : ℂ)) =
        Complex.exp ((-((7 / 20000 : ℝ) : ℂ) + (2 * Real.pi * (m : ℝ) / (jM : ℝ) : ℝ) * Complex.I) * (j : ℂ)) := by
      dsimp [w]; congr 1
    rw [h1, ← h, mul_comm (j : ℂ)]
  have hz : z_jc.mem (Complex.exp (w * (jc : ℂ))) := by
    have h := mem_cbExpNegRootTight2 m jc 0
    simp only [Nat.sub_zero, Complex.ofReal_natCast] at h
    rwa [← hw_exp jc] at h
  have hu : uBox.mem (w * (1400 : ℂ)) := by
    have h := mem_expArgNegBox (M := jM) (m := m) (W := 1400) (sigmaNum := jSigmaNum) (sigmaDen := jSigmaDen) (by decide) (by decide)
    convert h using 1; dsimp [w, jSigmaNum, jSigmaDen]; push_cast; ring
  have hbas := mem_evalCBasis hu Nt
  have hexpNeg : expNeg.mem (Real.exp (w.re * (jc : ℝ))) := by
    have h := mem_toIBox2 (IBox2.mem_expSplit2 (-(7 * (jc : ℤ))) (by decide : (0 : ℤ) < 20000))
    convert h using 1; dsimp [w]; push_cast; simp; ring
  have hc_m : cBox.mem (trialCellMidpoint jc : ℝ) := by
    have h := IBox.mem_ofRat ((2 * (jc : ℤ) + 1) * 2742997) (by decide : (0 : ℤ) < 2 * 258046918656)
    convert h using 1; unfold trialCellMidpoint trialMesh; push_cast; ring
  have hd_m : dBox.mem ((1400 : ℝ) * (trialMesh : ℝ)) := by
    have h := IBox.mem_ofRat (1400 * 2742997) (by decide : (0 : ℤ) < 258046918656)
    convert h using 1; unfold trialMesh; push_cast; ring
  have hmid_eq : ∀ j : ℕ, (trialCellMidpoint jc : ℝ) + ((1400 : ℝ) * (trialMesh : ℝ)) * (((j : ℝ) - (jc : ℝ)) / 1400) =
      (trialCellMidpoint j : ℝ) := by
    intro j; unfold trialCellMidpoint trialMesh; push_cast; ring
  rcases mem_jRemBox1400Iter140 (m := m) (Nt := Nt) hm with ⟨Brem, hBrem_le, hBrem_mem⟩
  have hstep : ∀ (rem e0 : ℕ) (ms : List IBox),
      Nt + rem ≤ ms.length + 1 → rem ≤ ms.length →
      (∀ r < ms.length, (ms.getD r (IBox.ofInt 0)).mem
        (∑ j ∈ Finset.Ico a b, ((8 * f j) * (trialCellMidpoint j : ℝ) ^ e0) * (((j : ℝ) - (jc : ℝ)) / 1400) ^ r)) →
      (evalPBlockDegsAux basis z_jc (jRemBox1400Iter m Nt) expNeg cBox dBox rem ms).length = rem ∧
      ∀ k < rem, ((evalPBlockDegsAux basis z_jc (jRemBox1400Iter m Nt) expNeg cBox dBox rem ms).getD k
        (CBox.ofIBox (IBox.ofInt 0))).mem
        (∑ j ∈ Finset.Ico a b, (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ (e0 + k) : ℝ) : ℂ) *
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) := by
    intro rem; induction rem with
    | zero => intro e0 ms _ _ _; exact ⟨rfl, fun k hk => by omega⟩
    | succ r ih =>
      intro e0 ms hlen hrem_le hms
      have hms_pos : 0 < ms.length := by omega
      have hNt_le : Nt ≤ ms.length := by omega
      have hm0 := hms 0 hms_pos
      have hm0_abs : ∑ j ∈ Finset.Ico a b, |(8 * f j) * (trialCellMidpoint j : ℝ) ^ e0| ≤
          ((ms.getD 0 (IBox.ofInt 0)).absHi : ℝ) / (iScale : ℝ) := by
        have hnn : ∀ j ∈ Finset.Ico a b, 0 ≤ (8 * f j) * (trialCellMidpoint j : ℝ) ^ e0 := fun j _ =>
          mul_nonneg (mul_nonneg (by norm_num) (hf_nn j)) (pow_nonneg (by unfold trialCellMidpoint trialMesh; positivity) _)
        have hsum_eq : ∑ j ∈ Finset.Ico a b, |(8 * f j) * (trialCellMidpoint j : ℝ) ^ e0| =
            ∑ j ∈ Finset.Ico a b, ((8 * f j) * (trialCellMidpoint j : ℝ) ^ e0) * (((j : ℝ) - (jc : ℝ)) / 1400) ^ 0 := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [abs_of_nonneg (hnn j hj), pow_zero, mul_one]
        rw [hsum_eq]
        exact (le_abs_self _).trans (IBox.abs_le_absHi hm0)
      have hm0_box : (IBox.mk 0 (ms.getD 0 (IBox.ofInt 0)).absHi).mem
          (∑ j ∈ Finset.Ico a b, |(8 * f j) * (trialCellMidpoint j : ℝ) ^ e0|) :=
        ⟨by simp only [Int.cast_zero, zero_div]; exact Finset.sum_nonneg (fun j _ => abs_nonneg _), hm0_abs⟩
      have herr_mem := IBox.mem_mulFast (IBox.mem_mulFast hBrem_mem hexpNeg) hm0_box
      have herr_le : Real.exp (w.re * (jc : ℝ)) * (∑ j ∈ Finset.Ico a b, |(8 * f j) * (trialCellMidpoint j : ℝ) ^ e0|) *
          ((‖w‖ * (1400 : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (1400 : ℝ))) ≤
          ((((jRemBox1400Iter m Nt).mulFast expNeg).mulFast (IBox.mk 0 (ms.getD 0 (IBox.ofInt 0)).absHi)).hi : ℝ) / (iScale : ℝ) := by
        have hnn_fac : 0 ≤ Real.exp (w.re * (jc : ℝ)) * (∑ j ∈ Finset.Ico a b, |(8 * f j) * (trialCellMidpoint j : ℝ) ^ e0|) :=
          mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg (fun j _ => abs_nonneg _))
        have h1 := mul_le_mul_of_nonneg_left hBrem_le hnn_fac
        have h2 := herr_mem.2
        linarith only [h1, h2]
      have hhead := mem_evalBlockFromBasis (a := a) (b := b) (jc := jc) (W := 1400) (Nt := Nt)
        (by decide) hdist (g := fun j => (8 * f j) * (trialCellMidpoint j : ℝ) ^ e0) (w := w) hz
        hbas.1 hbas.2 hNt_le (fun n hn => hms n (lt_of_lt_of_le hn hNt_le)) herr_le
      have hhead_eq : ∑ j ∈ Finset.Ico a b, ((((8 * f j) * (trialCellMidpoint j : ℝ) ^ e0 : ℝ) : ℂ) * Complex.exp (w * (j : ℂ))) =
          ∑ j ∈ Finset.Ico a b, (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ (e0 + 0) : ℝ) : ℂ) *
            (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j)) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [add_zero]; congr 1; exact hw_exp j
      rw [hhead_eq] at hhead
      have hlen_step := length_stepLinearMoms cBox dBox ms
      have hstep_m := mem_stepLinearMoms hc_m hd_m (fun k hk => by
        rw [← List.getD_eq_getElem _ (IBox.ofInt 0) hk]; exact hms k hk)
      have hnext_hms : ∀ k < (stepLinearMoms cBox dBox ms).length,
          ((stepLinearMoms cBox dBox ms).getD k (IBox.ofInt 0)).mem
            (∑ j ∈ Finset.Ico a b, ((8 * f j) * (trialCellMidpoint j : ℝ) ^ (e0 + 1)) * (((j : ℝ) - (jc : ℝ)) / 1400) ^ k) := by
        intro k hk
        have hm_k := hstep_m k hk
        rw [List.getD_eq_getElem _ _ hk]
        convert hm_k using 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [pow_succ, hmid_eq j]; ring
      have htail := ih (e0 + 1) (stepLinearMoms cBox dBox ms) (by omega) (by omega) hnext_hms
      refine ⟨by simp [evalPBlockDegsAux, htail.1], fun k hk => ?_⟩
      cases k with
      | zero => simpa [evalPBlockDegsAux] using hhead
      | succ k' =>
        have hk'' : k' < r := by omega
        have ht := htail.2 k' hk''
        have heq : e0 + 1 + k' = e0 + (k' + 1) := by omega
        rw [heq] at ht
        simpa [evalPBlockDegsAux] using ht
  have hblen : (evalCBasis uBox Nt).length = Nt := hbas.1
  have hres := hstep numDegs 0 moms (by omega) (by omega) (fun r hr => by simpa [pow_zero, mul_one] using hmoms r (hmlen ▸ hr))
  exact ⟨hres.1, fun e he => by simpa [zero_add] using hres.2 e he⟩

theorem mem_evalPBlocksFoldIter2 {m Nt numDegs A B : ℕ} (hm : m < 140) (hNtDeg : Nt + numDegs ≤ 37) (hDeg : numDegs ≤ 36)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j)
    {blocks : List (ℕ × ℕ × ℕ × List IBox)} (hne : 0 < blocks.length)
    (hstart : (blocks.getD 0 (0, 0, 0, [])).1 = A)
    (hend : (blocks.getD (blocks.length - 1) (0, 0, 0, [])).2.1 = B)
    (hlink : ∀ i, i + 1 < blocks.length →
      (blocks.getD i (0, 0, 0, [])).2.1 = (blocks.getD (i + 1) (0, 0, 0, [])).1)
    (hblks : ∀ blk ∈ blocks,
      blk.1 ≤ blk.2.1 ∧ blk.2.2.1 ≤ blk.1 + 1400 ∧ blk.2.1 ≤ blk.2.2.1 + 1401 ∧
      blk.2.2.2.length = 36 ∧
      ∀ r < 36, (blk.2.2.2.getD r (IBox.ofInt 0)).mem
        (∑ j ∈ Finset.Ico blk.1 blk.2.1, (8 * f j) * (((j : ℝ) - (blk.2.2.1 : ℝ)) / 1400) ^ r))
    {init : List CBox} {g0 : ℕ → ℂ} (hilen : init.length = numDegs)
    (hinit : ∀ e < numDegs, (init.getD e (CBox.ofIBox (IBox.ofInt 0))).mem (g0 e)) :
    (evalPBlocksFoldIter2 m Nt numDegs blocks init).length = numDegs ∧
    ∀ e < numDegs, ((evalPBlocksFoldIter2 m Nt numDegs blocks init).getD e (CBox.ofIBox (IBox.ofInt 0))).mem
      (g0 e + ∑ j ∈ Finset.Ico A B, (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
        (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) := by
  unfold evalPBlocksFoldIter2; dsimp only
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
    have hblk := mem_evalPBlockDegsAuxIter2 hm hNtDeg hDeg hdist hf_nn hhd.2.2.2.1 hhd.2.2.2.2
    have hadd := mem_addCBoxLists hilen hblk.1 hinit hblk.2
    cases tl with
    | nil =>
      have hhd_b : hd.2.1 = B := by simpa using hend
      simpa [List.foldl_cons, List.foldl_nil, hhd_a, hhd_b] using hadd
    | cons hd2 tl2 =>
      have hlink0 : hd.2.1 = hd2.1 := by simpa using hlink 0 (by simp)
      have htl_ne : 0 < (hd2 :: tl2).length := by simp
      have htl_start : ((hd2 :: tl2).getD 0 (0, 0, 0, [])).1 = hd.2.1 := by simp [hlink0]
      have htl_end : ((hd2 :: tl2).getD ((hd2 :: tl2).length - 1) (0, 0, 0, [])).2.1 = B := by simpa using hend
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
      rw [hsum] at hr; simpa only [List.foldl_cons] using hr

theorem mem_evalCapPeMidFull140 {N_tr m : ℕ} (hm : m < 140) (hN1 : 35265 ≤ N_tr)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j)
    (hf_lt : ∀ j < 35265, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)
    {tailBlocks : List (ℕ × ℕ × ℕ × List IBox)}
    (htne : 0 < tailBlocks.length)
    (htstart : (tailBlocks.getD 0 (0, 0, 0, [])).1 = 35265)
    (htend : (tailBlocks.getD (tailBlocks.length - 1) (0, 0, 0, [])).2.1 = N_tr)
    (htlink : ∀ i, i + 1 < tailBlocks.length →
      (tailBlocks.getD i (0, 0, 0, [])).2.1 = (tailBlocks.getD (i + 1) (0, 0, 0, [])).1)
    (htblks : ∀ blk ∈ tailBlocks,
      blk.1 ≤ blk.2.1 ∧ blk.2.2.1 ≤ blk.1 + 1400 ∧ blk.2.1 ≤ blk.2.2.1 + 1401 ∧
      blk.2.2.2.length = 36 ∧
      ∀ r < 36, (blk.2.2.2.getD r (IBox.ofInt 0)).mem
        (∑ j ∈ Finset.Ico blk.1 blk.2.1, (8 * f j) * (((j : ℝ) - (blk.2.2.1 : ℝ)) / 1400) ^ r)) :
    (evalCapPeMidFull140 m tailBlocks).length = 7 ∧
    ∀ e < 7, ((evalCapPeMidFull140 m tailBlocks).getD e (CBox.ofIBox (IBox.ofInt 0))).mem
      (shellGenPolyN N_tr (fun j => 8 * f j) e
        (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m)) := by
  have hz_len : (List.replicate 7 (CBox.ofIBox (IBox.ofInt 0))).length = 7 := by simp
  have hz_mem : ∀ e < 7, ((List.replicate 7 (CBox.ofIBox (IBox.ofInt 0))).getD e (CBox.ofIBox (IBox.ofInt 0))).mem (0 : ℂ) := by
    intro e he
    rw [List.getD_eq_getElem _ _ (by simp [he]), List.getElem_replicate]
    simpa using CBox.mem_ofIBox (IBox.mem_ofInt 0)
  have hpc_meta := pCommonBlocks15_chain_scale2
  have hpc_link : ∀ i, i + 1 < pCommonBlocks15.length →
      (pCommonBlocks15.getD i (0, 0, 0, [])).2.1 = (pCommonBlocks15.getD (i + 1) (0, 0, 0, [])).1 := fun i hi =>
    eq_of_beq (List.all_eq_true.mp hpc_meta.2.2.2 i (List.mem_range.mpr (by omega)))
  have hpc := mem_evalPBlocksFoldIter2 (m := m) (Nt := 30) (numDegs := 7) (A := 0) (B := 35265)
    hm (by decide) (by decide) hf_nn hpc_meta.1 hpc_meta.2.1 hpc_meta.2.2.1 hpc_link
    (fun blk hblk => by
      have h := mem_pCommonBlocks15 hf_lt blk hblk
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
    hz_len hz_mem
  have hpt := mem_evalPBlocksFoldIter2 (m := m) (Nt := 30) (numDegs := 7) (A := 35265) (B := N_tr)
    hm (by decide) (by decide) hf_nn htne htstart htend htlink htblks hpc.1 hpc.2
  unfold evalCapPeMidFull140
  refine ⟨hpt.1, fun e he => ?_⟩
  have h := hpt.2 e he
  rw [zero_add, Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 35265) hN1, Nat.Ico_zero_eq_range] at h
  convert h using 1
  unfold shellGenPolyN genPoly
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, ← Complex.exp_nat_mul, ← pow_mul, mul_comm (j : ℂ)]

def maskOneBox : IBox := IBox.ofInt 1
def maskAlphaPlusBox : IBox := IBox.ofRat 4955584887 5000000000
def maskNegC2Box : IBox := IBox.ofRat (-843183) 1000000000
def maskC1Box : IBox := IBox.ofRat 2479900401 2500000000
def maskC0Box : IBox := IBox.ofRat 44415113 5000000000

lemma mem_maskOneBox : maskOneBox.mem (1 : ℝ) := by
  simpa [maskOneBox] using IBox.mem_ofInt 1

lemma mem_maskAlphaPlusBox : maskAlphaPlusBox.mem jAlphaPlus := by
  unfold maskAlphaPlusBox
  have h := IBox.mem_ofRat 4955584887 (by decide : (0 : ℤ) < 5000000000)
  convert h using 1; unfold jAlphaPlus; norm_num

lemma mem_maskNegC2Box : maskNegC2Box.mem (-jC2) := by
  unfold maskNegC2Box
  have h := IBox.mem_ofRat (-843183) (by decide : (0 : ℤ) < 1000000000)
  convert h using 1; unfold jC2; norm_num

lemma mem_maskC1Box : maskC1Box.mem jC1 := by
  unfold maskC1Box
  have h := IBox.mem_ofRat 2479900401 (by decide : (0 : ℤ) < 2500000000)
  convert h using 1; unfold jC1; norm_num

lemma mem_maskC0Box : maskC0Box.mem jC0 := by
  unfold maskC0Box
  have h := IBox.mem_ofRat 44415113 (by decide : (0 : ℤ) < 5000000000)
  convert h using 1; unfold jC0; norm_num

def evalBlockMChunk10Tight (a b rc W L Nt P : ℕ) (maskBox : IBox)
    (pBox : Fin 11 → List IBox) (err : Fin 11 → ℤ)
    (ms : List (ℕ × List CBox)) : IBox :=
  let sps := shiftedPowSums a b rc P
  ms.foldl (fun acc pair =>
    let m := pair.1
    let Q := pair.2
    let psiMat := evalPsiMat10Tight Q
    let EBox := evalRBlockPowListBoxTight2 a b rc W L Nt m sps
    let term := evalHankelBlockBox a b L maskBox pBox err (psiMatLookup psiMat) EBox
    let coeff := if m == 0 then IBox.ofInt 1 else IBox.ofInt 2
    acc.add (coeff.mulFast term.re)) (IBox.ofInt 0)

def evalDiffBlockMChunk10Tight (a b rc W L Nt P : ℕ) (maskBox : IBox)
    (pABox pBBox : Fin 11 → List IBox) (errA errB : Fin 11 → ℤ)
    (ms : List (ℕ × List CBox)) : IBox :=
  let sps := shiftedPowSums a b rc P
  ms.foldl (fun acc pair =>
    let m := pair.1
    let Q := pair.2
    let psiMat := evalPsiMat10Tight Q
    let EBox := evalRBlockPowListBoxTight2 a b rc W L Nt m sps
    let term := evalHankelDiffBlockBox a b L maskBox pABox pBBox errA errB (psiMatLookup psiMat) EBox
    let coeff := if m == 0 then IBox.ofInt 1 else IBox.ofInt 2
    acc.add (coeff.mulFast term.re)) (IBox.ofInt 0)

theorem mem_evalBlockMChunk10Tight {a b rc W L Nt P N_tr : ℕ}
    (hab : a ≤ b) (hW : 0 < W) (hb : b ≤ 98264) (hW_le : W ≤ 1400)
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
        (((10 : ℝ) ^ e : ℂ) * shellGenPolyN N_tr (fun j => 8 * f j) e
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))) :
    (evalBlockMChunk10Tight a b rc W L Nt P maskBox pBox err ms).mem
      ((ms.map (fun pair =>
        (if pair.1 = 0 then (1 : ℝ) else 2) *
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Ico a b, (((maskVal * K s₁ r * K s₂ r : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) *
          (((pairTuples39 s₁ s₂).map (fun q =>
            (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
              (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum)).re)).sum) := by
  unfold evalBlockMChunk10Tight
  have hfold : ∀ (l : List (ℕ × List CBox)) (init : IBox) (x0 : ℝ),
      (∀ pair ∈ l, pair.1 < 112 ∧ ∀ e < 13,
        (pair.2.getD e (CBox.ofIBox (IBox.ofInt 0))).mem
          (((10 : ℝ) ^ e : ℂ) * shellGenPolyN N_tr (fun j => 8 * f j) e
            (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))) →
      init.mem x0 →
      (l.foldl (fun acc pair =>
        let m := pair.1
        let Q := pair.2
        let psiMat := evalPsiMat10Tight Q
        let EBox := evalRBlockPowListBoxTight2 a b rc W L Nt m (shiftedPowSums a b rc P)
        let term := evalHankelBlockBox a b L maskBox pBox err (psiMatLookup psiMat) EBox
        let coeff := if m == 0 then IBox.ofInt 1 else IBox.ofInt 2
        acc.add (coeff.mulFast term.re)) init).mem
        (x0 + (l.map (fun pair =>
          (if pair.1 = 0 then (1 : ℝ) else 2) *
          (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
            (∑ r ∈ Finset.Ico a b, (((maskVal * K s₁ r * K s₂ r : ℝ) : ℂ) *
              (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) *
            (((pairTuples39 s₁ s₂).map (fun q =>
              (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
                (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum)).re)).sum) := by
    intro l; induction l with
    | nil => intro init x0 _ hinit; simpa using hinit
    | cons pair tl ih =>
      intro init x0 hl hinit
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hp_mem := hl pair (List.mem_cons_self ..)
      have hE := mem_evalRBlockPowListBoxTight2 hab hW hW_le hp_mem.1 hdist hP
      have hPsi : ∀ s₁ s₂ : Fin 11,
          (psiMatLookup (evalPsiMat10Tight pair.2) s₁ s₂).mem
            (((pairTuples39 s₁ s₂).map (fun q =>
              (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
                (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum) :=
        fun s₁ s₂ => mem_psiMatLookup_evalPsiMat10Tight hp_mem.2 s₁ s₂
      have hterm := mem_evalHankelBlockBox hab hW hb hdist hmask hlen hp herr_nn happrox hPsi hE
      have hcoeff : (if pair.1 == 0 then IBox.ofInt 1 else IBox.ofInt 2).mem
          (if pair.1 = 0 then (1 : ℝ) else 2) := by
        by_cases h0 : pair.1 = 0
        · have hb0 : (pair.1 == 0) = true := beq_iff_eq.mpr h0
          simpa [h0, hb0] using IBox.mem_ofInt 1
        · have hb0 : (pair.1 == 0) = false := beq_false_of_ne h0
          simpa [h0, hb0] using IBox.mem_ofInt 2
      have hadd := IBox.mem_add hinit (IBox.mem_mulFast hcoeff hterm.1)
      have hrec := ih _ _ (fun q hq => hl q (List.mem_cons_of_mem _ hq)) hadd
      simpa [add_assoc] using hrec
  have h := hfold ms (IBox.ofInt 0) 0 hms (by simpa using IBox.mem_ofInt 0)
  simpa only [zero_add] using h

theorem mem_evalDiffBlockMChunk10Tight {a b rc W L Nt P N_tr : ℕ}
    (hab : a ≤ b) (hW : 0 < W) (hb : b ≤ 98264) (hW_le : W ≤ 1400)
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
        (((10 : ℝ) ^ e : ℂ) * shellGenPolyN N_tr (fun j => 8 * f j) e
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))) :
    (evalDiffBlockMChunk10Tight a b rc W L Nt P maskBox pABox pBBox errA errB ms).mem
      ((ms.map (fun pair =>
        (if pair.1 = 0 then (1 : ℝ) else 2) *
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Ico a b, (((maskVal * (KA s₁ r * KA s₂ r - KB s₁ r * KB s₂ r) : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) *
          (((pairTuples39 s₁ s₂).map (fun q =>
            (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
              (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum)).re)).sum) := by
  unfold evalDiffBlockMChunk10Tight
  have hfold : ∀ (l : List (ℕ × List CBox)) (init : IBox) (x0 : ℝ),
      (∀ pair ∈ l, pair.1 < 112 ∧ ∀ e < 13,
        (pair.2.getD e (CBox.ofIBox (IBox.ofInt 0))).mem
          (((10 : ℝ) ^ e : ℂ) * shellGenPolyN N_tr (fun j => 8 * f j) e
            (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))) →
      init.mem x0 →
      (l.foldl (fun acc pair =>
        let m := pair.1
        let Q := pair.2
        let psiMat := evalPsiMat10Tight Q
        let EBox := evalRBlockPowListBoxTight2 a b rc W L Nt m (shiftedPowSums a b rc P)
        let term := evalHankelDiffBlockBox a b L maskBox pABox pBBox errA errB (psiMatLookup psiMat) EBox
        let coeff := if m == 0 then IBox.ofInt 1 else IBox.ofInt 2
        acc.add (coeff.mulFast term.re)) init).mem
        (x0 + (l.map (fun pair =>
          (if pair.1 = 0 then (1 : ℝ) else 2) *
          (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
            (∑ r ∈ Finset.Ico a b, (((maskVal * (KA s₁ r * KA s₂ r - KB s₁ r * KB s₂ r) : ℝ) : ℂ) *
              (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) *
            (((pairTuples39 s₁ s₂).map (fun q =>
              (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
                (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum)).re)).sum) := by
    intro l; induction l with
    | nil => intro init x0 _ hinit; simpa using hinit
    | cons pair tl ih =>
      intro init x0 hl hinit
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hp_mem := hl pair (List.mem_cons_self ..)
      have hE := mem_evalRBlockPowListBoxTight2 hab hW hW_le hp_mem.1 hdist hP
      have hPsi : ∀ s₁ s₂ : Fin 11,
          (psiMatLookup (evalPsiMat10Tight pair.2) s₁ s₂).mem
            (((pairTuples39 s₁ s₂).map (fun q =>
              (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
                (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum) :=
        fun s₁ s₂ => mem_psiMatLookup_evalPsiMat10Tight hp_mem.2 s₁ s₂
      have hterm := mem_evalHankelDiffBlockBox hab hW hb hdist hmask hlenA hlenB hpA hpB herrA_nn herrB_nn happroxA happroxB hPsi hE
      have hcoeff : (if pair.1 == 0 then IBox.ofInt 1 else IBox.ofInt 2).mem
          (if pair.1 = 0 then (1 : ℝ) else 2) := by
        by_cases h0 : pair.1 = 0
        · have hb0 : (pair.1 == 0) = true := beq_iff_eq.mpr h0
          simpa [h0, hb0] using IBox.mem_ofInt 1
        · have hb0 : (pair.1 == 0) = false := beq_false_of_ne h0
          simpa [h0, hb0] using IBox.mem_ofInt 2
      have hadd := IBox.mem_add hinit (IBox.mem_mulFast hcoeff hterm.1)
      have hrec := ih _ _ (fun q hq => hl q (List.mem_cons_of_mem _ hq)) hadd
      simpa [add_assoc] using hrec
  have h := hfold ms (IBox.ofInt 0) 0 hms (by simpa using IBox.mem_ofInt 0)
  simpa only [zero_add] using h

def computeMidPowSumBox140 (d : ℕ) : IBox :=
  (p0MidHiInts.drop 28).foldl (fun a r =>
    let rt := r + 19000000000000
    let b : IBox := ⟨16 * rt, 16 * rt⟩
    a.add (b.pow d)) (IBox.ofInt 0)

def jMidPowSum140Ints : List ℤ := [
  49368678165672849347726183,
  77093214843309274260528288,
  120497419514780418314818205,
  188500824069961747378314878,
  295122011257337083231797114,
  462405986048727088611539853,
  725038368819264206176946559
]

private lemma jMidPowSum140_ok_33 : (computeMidPowSumBox140 33).hi ≤ jMidPowSum140Ints.getD 0 0 := by decide +kernel
private lemma jMidPowSum140_ok_34 : (computeMidPowSumBox140 34).hi ≤ jMidPowSum140Ints.getD 1 0 := by decide +kernel
private lemma jMidPowSum140_ok_35 : (computeMidPowSumBox140 35).hi ≤ jMidPowSum140Ints.getD 2 0 := by decide +kernel
private lemma jMidPowSum140_ok_36 : (computeMidPowSumBox140 36).hi ≤ jMidPowSum140Ints.getD 3 0 := by decide +kernel
private lemma jMidPowSum140_ok_37 : (computeMidPowSumBox140 37).hi ≤ jMidPowSum140Ints.getD 4 0 := by decide +kernel
private lemma jMidPowSum140_ok_38 : (computeMidPowSumBox140 38).hi ≤ jMidPowSum140Ints.getD 5 0 := by decide +kernel
private lemma jMidPowSum140_ok_39 : (computeMidPowSumBox140 39).hi ≤ jMidPowSum140Ints.getD 6 0 := by decide +kernel

theorem sum_p0Mid140_pow_le {C N_tr : ℕ} (hC : 35265 ≤ C) (hN1 : 20444 ≤ N_tr) (hN2 : N_tr ≤ 98264)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j) (hf_le : ∀ j, f j ≤ normWeight C j)
    (hf_lt : ∀ j < 35265, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)
    (k : Fin 7) :
    ∑ m ∈ Finset.Ico 140 440,
        ‖shellGenPolyN N_tr f 0 (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m)‖ ^ (33 + k.val) ≤
      ((jMidPowSum140Ints.getD k.val 0 : ℤ) : ℝ) / ((16 : ℝ) ^ (33 + k.val) * (iScale : ℝ)) := by
  set d : ℕ := 33 + k.val
  have hterm : ∀ m ∈ Finset.Ico 140 440,
      (16 : ℝ) ^ d * ‖shellGenPolyN N_tr f 0 (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m)‖ ^ d ≤
      (((16 * (p0MidHiInts.getD (m - 112) 0 + 19000000000000) : ℤ) : ℝ) / (iScale : ℝ)) ^ d := by
    intro m hm; rw [Finset.mem_Ico] at hm
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have h1 := norm_shellGenPolyN_mid_le hC hN1 hN2 (by omega : 112 ≤ m) hm.2 hf_nn hf_le hf_lt
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 16)
    convert h2 using 1; push_cast; ring
  have hfold_mem : (computeMidPowSumBox140 d).mem
      (∑ m ∈ Finset.Ico 140 440, (((16 * (p0MidHiInts.getD (m - 112) 0 + 19000000000000) : ℤ) : ℝ) / (iScale : ℝ)) ^ d) := by
    have hlen : p0MidHiInts.length = 328 := by decide +kernel
    have hlen_drop : (p0MidHiInts.drop 28).length = 300 := by simp [hlen]
    have haux : ∀ (L : List ℤ) (acc : IBox) (accVal : ℝ), acc.mem accVal →
        (L.foldl (fun a r => let rt := r + 19000000000000; let b : IBox := ⟨16 * rt, 16 * rt⟩; a.add (b.pow d)) acc).mem
        (accVal + (L.map (fun r => (((16 * (r + 19000000000000) : ℤ) : ℝ) / (iScale : ℝ)) ^ d)).sum) := by
      intro L; induction L with
      | nil => intro acc accVal ha; simpa using ha
      | cons r rs ih =>
        intro acc accVal ha
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have hb : (⟨16 * (r + 19000000000000), 16 * (r + 19000000000000)⟩ : IBox).mem
            (((16 * (r + 19000000000000) : ℤ) : ℝ) / (iScale : ℝ)) := ⟨le_refl _, le_refl _⟩
        have hres := ih _ _ (IBox.mem_add ha (IBox.mem_pow hb d))
        simpa only [add_assoc] using hres
    have h1 := haux (p0MidHiInts.drop 28) (IBox.ofInt 0) 0 (by simpa using IBox.mem_ofInt 0)
    rw [zero_add] at h1
    have hsum_eq : ((p0MidHiInts.drop 28).map (fun r => (((16 * (r + 19000000000000) : ℤ) : ℝ) / (iScale : ℝ)) ^ d)).sum =
        ∑ m ∈ Finset.Ico 140 440, (((16 * (p0MidHiInts.getD (m - 112) 0 + 19000000000000) : ℤ) : ℝ) / (iScale : ℝ)) ^ d := by
      have hlist_sum : ∀ (L : List ℤ) (g : ℤ → ℝ), (L.map g).sum = ∑ i ∈ Finset.range L.length, g (L.getD i 0) := by
        intro L g; induction L with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]
          rw [ih, add_comm]
      rw [hlist_sum, hlen_drop]
      refine Finset.sum_bij (fun i _ => 140 + i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
      · intro i₁ _ i₂ _ h; omega
      · intro m hm; rw [Finset.mem_Ico] at hm; exact ⟨m - 140, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi; rw [Finset.mem_range] at hi
        have hi' : 28 + i < p0MidHiInts.length := by omega
        have hi_drop : i < (p0MidHiInts.drop 28).length := by omega
        rw [List.getD_eq_getElem _ _ hi_drop, List.getElem_drop,
          show 140 + i - 112 = 28 + i by omega, List.getD_eq_getElem _ _ hi']
    rw [← hsum_eq]; exact h1
  have hhi : (computeMidPowSumBox140 d).hi ≤ jMidPowSum140Ints.getD k.val 0 := by
    fin_cases k
    · exact jMidPowSum140_ok_33
    · exact jMidPowSum140_ok_34
    · exact jMidPowSum140_ok_35
    · exact jMidPowSum140_ok_36
    · exact jMidPowSum140_ok_37
    · exact jMidPowSum140_ok_38
    · exact jMidPowSum140_ok_39
  have hmul_le : (16 : ℝ) ^ d * ∑ m ∈ Finset.Ico 140 440,
      ‖shellGenPolyN N_tr f 0 (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m)‖ ^ d ≤
      ((jMidPowSum140Ints.getD k.val 0 : ℤ) : ℝ) / (iScale : ℝ) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hterm).trans (hfold_mem.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hhi) iScale_pos.le))
  rw [mul_comm ((16 : ℝ) ^ d), div_mul_eq_div_div, le_div_iff₀ (by positivity : (0 : ℝ) < (16 : ℝ) ^ d), mul_comm]
  exact hmul_le

private lemma pairTuples39_ge2_all :
    (List.finRange 11).all (fun s₁ => (List.finRange 11).all (fun s₂ =>
      (pairTuples39 s₁ s₂).all (fun p => p.2.all (fun e => decide (2 ≤ e))))) = true := by
  decide +kernel

private lemma pairTuples39_ge2 (s₁ s₂ : Fin 11) {p : ℕ × List ℕ} (hp : p ∈ pairTuples39 s₁ s₂)
    {e : ℕ} (he : e ∈ p.2) : 2 ≤ e := by
  have h1 := List.all_eq_true.mp pairTuples39_ge2_all s₁ (List.mem_finRange s₁)
  have h2 := List.all_eq_true.mp h1 s₂ (List.mem_finRange s₂)
  have h3 := List.all_eq_true.mp h2 p hp
  exact of_decide_eq_true (List.all_eq_true.mp h3 e he)

private lemma list_sum_set_add_s2 : ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length) (e : ℕ),
    (l.set i (l[i]'hi + e)).sum = l.sum + e
  | _ :: _, 0, _, e => by simp only [List.set_cons_zero, List.sum_cons, List.getElem_cons_zero]; omega
  | _ :: t, i + 1, hi, e => by
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
      rw [list_sum_set_add_s2 t i (by simpa using hi) e]; omega

private lemma expandFrom_mem_le_sum_s2 (d : ℕ) : ∀ (L blocks : List ℕ) (q : ℝ × List ℕ),
    q ∈ expandFrom d blocks L → ∀ x ∈ q.2, x ≤ blocks.sum + L.sum
  | [], blocks, q, hq, x, hx => by
      simp only [expandFrom, List.mem_singleton] at hq
      subst hq; simp only [List.sum_nil, add_zero]
      exact List.le_sum_of_mem hx
  | e :: rest, blocks, q, hq, x, hx => by
      simp only [expandFrom, List.mem_append, List.mem_flatMap] at hq
      rcases hq with h1 | ⟨idx, _, h2⟩
      · split_ifs at h1 with hlt
        · rw [List.mem_map] at h1
          rcases h1 with ⟨p, hp, rfl⟩
          have h := expandFrom_mem_le_sum_s2 d rest (e :: blocks) p hp x hx
          simp only [List.sum_cons] at h ⊢; omega
        · simp at h1
      · have h := expandFrom_mem_le_sum_s2 d rest (blocks.set idx.val (blocks.get idx + e)) q h2 x hx
        have hset : (blocks.set idx.val (blocks.get idx + e)).sum = blocks.sum + e :=
          list_sum_set_add_s2 blocks idx.val idx.isLt e
        simp only [List.sum_cons] at h ⊢; omega

private lemma expandSignature39_lt13 (s₁ s₂ : Fin 11) {p : ℝ × List ℕ}
    (hp : p ∈ expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂))
    {e : ℕ} (he : e ∈ p.2) : e < 13 := by
  have hsum := expandFrom_mem_le_sum_s2 39 (trialAngularList s₁ ++ trialAngularList s₂) [] p hp e he
  have hall : (List.finRange 11).all (fun a => decide ((trialAngularList a).sum ≤ 6)) = true := by decide
  have hs1 := of_decide_eq_true (List.all_eq_true.mp hall s₁ (List.mem_finRange s₁))
  have hs2 := of_decide_eq_true (List.all_eq_true.mp hall s₂ (List.mem_finRange s₂))
  simp only [List.sum_nil, zero_add, List.sum_append] at hsum
  omega

theorem jMidSum140_le_of_R_bd {C N_tr : ℕ} (hC : 35265 ≤ C) (hN1 : 20444 ≤ N_tr) (hN2 : N_tr ≤ 98264)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j) (hf_le : ∀ j, f j ≤ normWeight C j)
    (hf_lt : ∀ j < 35265, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)
    (W : Fin 11 → Fin 11 → ℕ → ℝ) {R_bd : Fin 11 → Fin 11 → ℝ}
    (hR : ∀ s₁ s₂, ∑ r ∈ Finset.range N_tr, |W s₁ s₂ r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤ R_bd s₁ s₂)
    {P_bd : ℕ → ℝ} (hP_nn : ∀ e, 0 ≤ P_bd e)
    (hP : ∀ e < 13, ∑ j ∈ Finset.range N_tr, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-(7 / 20000 : ℝ) * (j : ℝ)) ≤ P_bd e) :
    (1 / ((2 * jH : ℕ) : ℝ)) *
      (2 * ∑ m ∈ Finset.Ico 140 jMHi, ‖jFreqTerm (2 * jH) (7 / 20000) N_tr f W m‖) ≤
    (1 / ((2 * jH : ℕ) : ℝ)) *
      (2 * ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, R_bd s₁ s₂ *
        ((pairTuples39 s₁ s₂).map (fun p =>
          (p.1 : ℝ) * (p.2.map P_bd).prod *
            (((jMidPowSum140Ints.getD (6 - p.2.length) 0 : ℤ) : ℝ) /
              ((16 : ℝ) ^ (39 - p.2.length) * (iScale : ℝ))))).sum) := by
  have h2H_eq : 2 * jH = jM := by decide
  have hMHi_eq : jMHi = 440 := rfl
  have hR_nn : ∀ s₁ s₂, 0 ≤ R_bd s₁ s₂ := fun s₁ s₂ =>
    (Finset.sum_nonneg (fun r _ => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))).trans (hR s₁ s₂)
  have hterm : ∀ m ∈ Finset.Ico 140 440,
      ‖jFreqTerm jM (7 / 20000) N_tr f W m‖ ≤
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, R_bd s₁ s₂ *
        ((pairTuples39 s₁ s₂).map (fun p =>
          (p.1 : ℝ) * (p.2.map P_bd).prod *
            ‖shellGenPolyN N_tr f 0 (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m)‖ ^ (39 - p.2.length))).sum := by
    intro m _
    set z : ℂ := Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m
    set B_e : ℕ → ℝ := fun e => if e = 0 then ‖shellGenPolyN N_tr f 0 z‖ else P_bd e
    have hB : ∀ e < 13, ‖shellGenPolyN N_tr f e z‖ ≤ B_e e := by
      intro e he
      by_cases he0 : e = 0
      · subst he0; simp [B_e]
      · simp only [B_e, if_neg he0]
        unfold shellGenPolyN
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => ?_)).trans (hP e he))
        rw [norm_mul, Complex.norm_real, norm_pow,
          Real.norm_of_nonneg (mul_nonneg (hf_nn j) (pow_nonneg (by unfold trialCellMidpoint trialMesh; positivity) _))]
        have hzn : ‖z‖ = Real.exp (-(7 / 20000 : ℝ)) := by
          dsimp [z]; rw [norm_mul, norm_pow, rootOfUnity_norm, one_pow, mul_one]
          have harg : -((7 / 20000 : ℝ) : ℂ) = ((-(7 / 20000 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
          rw [harg, Complex.norm_exp_ofReal]
        rw [hzn, ← Real.exp_nat_mul]
        have harg2 : (j : ℝ) * -(7 / 20000 : ℝ) = -(7 / 20000 : ℝ) * (j : ℝ) := by ring
        rw [harg2]
    have hB_nn : ∀ e, 0 ≤ B_e e := fun e => by dsimp [B_e]; split_ifs; exact norm_nonneg _; exact hP_nn e
    have hbound := norm_jFreqTerm_le_of_Pe (M := jM) (N_tr := N_tr) (m := m) (σ := 7 / 20000) f W hR hB_nn hB
    refine hbound.trans (Finset.sum_le_sum (fun s₁ _ => Finset.sum_le_sum (fun s₂ _ => ?_)))
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (hR_nn s₁ s₂)
    refine congrArg List.sum (List.map_congr_left (fun p hp => ?_))
    have hprod : p.2.map B_e = p.2.map P_bd := List.map_congr_left fun e he => by
      have hne : e ≠ 0 := by have := pairTuples39_ge2 s₁ s₂ hp he; omega
      simp [B_e, hne]
    simp only [hprod, B_e, ↓reduceIte]
  rw [h2H_eq, hMHi_eq]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)) (by unfold jM; positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun s₁ _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun s₂ _ => ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hR_nn s₁ s₂)
  have hswap : ∀ (L : List (ℕ × List ℕ)),
      (∀ p ∈ L, p.2.length ≤ 6) →
      ∑ m ∈ Finset.Ico 140 440,
        (L.map (fun p => (p.1 : ℝ) * (p.2.map P_bd).prod *
          ‖shellGenPolyN N_tr f 0 (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m)‖ ^ (39 - p.2.length))).sum ≤
      (L.map (fun p => (p.1 : ℝ) * (p.2.map P_bd).prod *
        (((jMidPowSum140Ints.getD (6 - p.2.length) 0 : ℤ) : ℝ) /
          ((16 : ℝ) ^ (39 - p.2.length) * (iScale : ℝ))))).sum := by
    intro L hL; induction L with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      refine add_le_add ?_ (ih (fun q hq => hL q (by simp [hq])))
      rw [← Finset.mul_sum]
      have hplen : p.2.length ≤ 6 := hL p (by simp)
      have hcoef_nn : 0 ≤ (p.1 : ℝ) * (p.2.map P_bd).prod :=
        mul_nonneg (Nat.cast_nonneg _) (List.prod_nonneg (by intro y hy; rw [List.mem_map] at hy; rcases hy with ⟨e, _, rfl⟩; exact hP_nn e))
      refine mul_le_mul_of_nonneg_left ?_ hcoef_nn
      have hk := sum_p0Mid140_pow_le hC hN1 hN2 hf_nn hf_le hf_lt ⟨6 - p.2.length, by omega⟩
      have heq_exp : 33 + (6 - p.2.length) = 39 - p.2.length := by omega
      simpa only [heq_exp] using hk
  exact hswap (pairTuples39 s₁ s₂) (fun p hp => (pairTuples39_deg_sum s₁ s₂ p hp).1)

def evalMid2BoundBox140 (rBd32 : Fin 11 → Fin 11 → ℤ) : IBox :=
  let pm0 : ℕ → IBox := fun e => let v := jPeM0HiInts.getD e 0; ⟨v, v⟩
  let inv16 := IBox.ofRat 1 16
  let baseFac := IBox.ofRat (10 ^ 32) ((jH : ℤ) * 16 ^ 33)
  (List.finRange 11).foldl (fun acc₁ s₁ =>
    (List.finRange 11).foldl (fun acc₂ s₂ =>
      let rB := IBox.mk 0 (rBd32 s₁ s₂)
      let angB := (pairTuples39 s₁ s₂).foldl (fun a p =>
        let prodB := p.2.foldl (fun q e => q.mulFast (pm0 e)) (IBox.ofInt (p.1 : ℤ))
        let midV := jMidPowSum140Ints.getD (6 - p.2.length) 0
        let midScaled := (⟨midV, midV⟩ : IBox).mulFast (baseFac.mulFast (inv16.pow (6 - p.2.length)))
        a.add (prodB.mulFast midScaled)) (IBox.ofInt 0)
      acc₂.add (rB.mulFast angB)) acc₁) (IBox.ofInt 0)

theorem mem_evalMid2BoundBox140 {rBd32 : Fin 11 → Fin 11 → ℤ} (hr_nn : ∀ s₁ s₂, 0 ≤ rBd32 s₁ s₂) :
    (1 / ((2 * jH : ℕ) : ℝ)) *
      (2 * ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, (((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) * (10 : ℝ) ^ 32) *
        ((pairTuples39 s₁ s₂).map (fun p =>
          (p.1 : ℝ) * (p.2.map (fun e => ((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ))).prod *
            (((jMidPowSum140Ints.getD (6 - p.2.length) 0 : ℤ) : ℝ) /
              ((16 : ℝ) ^ (39 - p.2.length) * (iScale : ℝ))))).sum) ≤
    ((evalMid2BoundBox140 rBd32).hi : ℝ) / (iScale : ℝ) := by
  have hbase : (IBox.ofRat (10 ^ 32) ((jH : ℤ) * 16 ^ 33)).mem ((10 : ℝ) ^ 32 / ((jH : ℝ) * (16 : ℝ) ^ 33)) := by
    have h1 := IBox.mem_ofRat (10 ^ 32) (by decide : (0 : ℤ) < (jH : ℤ) * 16 ^ 33)
    convert h1 using 1; push_cast; norm_num
  have hinv16 : (IBox.ofRat 1 16).mem ((1 : ℝ) / 16) := by simpa using IBox.mem_ofRat 1 (by decide : (0 : ℤ) < 16)
  have hpm0 : ∀ e, (⟨jPeM0HiInts.getD e 0, jPeM0HiInts.getD e 0⟩ : IBox).mem (((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ)) :=
    fun _ => ⟨le_rfl, le_rfl⟩
  have hr_mem : ∀ s₁ s₂, (IBox.mk 0 (rBd32 s₁ s₂)).mem ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) := fun s₁ s₂ =>
    ⟨by simpa using div_nonneg (by exact_mod_cast hr_nn s₁ s₂ : (0 : ℝ) ≤ (rBd32 s₁ s₂ : ℝ)) iScale_pos.le, le_rfl⟩
  let angBox : Fin 11 → Fin 11 → IBox := fun s₁ s₂ =>
    (pairTuples39 s₁ s₂).foldl (fun a p =>
      let prodB := p.2.foldl (fun q e => q.mulFast ⟨jPeM0HiInts.getD e 0, jPeM0HiInts.getD e 0⟩) (IBox.ofInt (p.1 : ℤ))
      let midV := jMidPowSum140Ints.getD (6 - p.2.length) 0
      let midScaled := (⟨midV, midV⟩ : IBox).mulFast ((IBox.ofRat (10 ^ 32) ((jH : ℤ) * 16 ^ 33)).mulFast ((IBox.ofRat 1 16).pow (6 - p.2.length)))
      a.add (prodB.mulFast midScaled)) (IBox.ofInt 0)
  have hang : ∀ s₁ s₂ : Fin 11, (angBox s₁ s₂).mem
      (((pairTuples39 s₁ s₂).map (fun p =>
        ((10 : ℝ) ^ 32 / (jH : ℝ)) *
          ((p.1 : ℝ) * (p.2.map (fun e => ((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ))).prod *
            (((jMidPowSum140Ints.getD (6 - p.2.length) 0 : ℤ) : ℝ) /
              ((16 : ℝ) ^ (39 - p.2.length) * (iScale : ℝ)))))).sum) := by
    intro s₁ s₂
    have h0 := foldl_ibox_add_mem (pairTuples39 s₁ s₂)
      (fun p =>
        let prodB := p.2.foldl (fun q e => q.mulFast ⟨jPeM0HiInts.getD e 0, jPeM0HiInts.getD e 0⟩) (IBox.ofInt (p.1 : ℤ))
        let midV := jMidPowSum140Ints.getD (6 - p.2.length) 0
        let midScaled := (⟨midV, midV⟩ : IBox).mulFast ((IBox.ofRat (10 ^ 32) ((jH : ℤ) * 16 ^ 33)).mulFast ((IBox.ofRat 1 16).pow (6 - p.2.length)))
        prodB.mulFast midScaled)
      (fun p =>
        ((10 : ℝ) ^ 32 / (jH : ℝ)) *
          ((p.1 : ℝ) * (p.2.map (fun e => ((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ))).prod *
            (((jMidPowSum140Ints.getD (6 - p.2.length) 0 : ℤ) : ℝ) /
              ((16 : ℝ) ^ (39 - p.2.length) * (iScale : ℝ)))))
      (fun p hp => by
        have hlen := (pairTuples39_deg_sum s₁ s₂ p hp).1
        have hp1 := foldl_ibox_mul_mem p.2 (fun e => ⟨jPeM0HiInts.getD e 0, jPeM0HiInts.getD e 0⟩)
          (fun e => ((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ)) (fun e _ => hpm0 e)
          (IBox.ofInt (p.1 : ℤ)) (p.1 : ℝ) (by simpa using IBox.mem_ofInt (p.1 : ℤ))
        have hm1 : (⟨jMidPowSum140Ints.getD (6 - p.2.length) 0, jMidPowSum140Ints.getD (6 - p.2.length) 0⟩ : IBox).mem
            (((jMidPowSum140Ints.getD (6 - p.2.length) 0 : ℤ) : ℝ) / (iScale : ℝ)) := ⟨le_rfl, le_rfl⟩
        have hm2 := IBox.mem_mulFast hbase (IBox.mem_pow hinv16 (6 - p.2.length))
        have hm3 := IBox.mem_mulFast hp1 (IBox.mem_mulFast hm1 hm2)
        have hval : ((10 : ℝ) ^ 32 / (jH : ℝ)) *
              ((p.1 : ℝ) * (p.2.map (fun e => ((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ))).prod *
                (((jMidPowSum140Ints.getD (6 - p.2.length) 0 : ℤ) : ℝ) /
                  ((16 : ℝ) ^ (39 - p.2.length) * (iScale : ℝ)))) =
            (p.1 : ℝ) * (p.2.map (fun e => ((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ))).prod *
              (((jMidPowSum140Ints.getD (6 - p.2.length) 0 : ℤ) : ℝ) / (iScale : ℝ) *
                ((10 : ℝ) ^ 32 / ((jH : ℝ) * (16 : ℝ) ^ 33) * ((1 : ℝ) / 16) ^ (6 - p.2.length))) := by
          have hexp : 39 - p.2.length = 33 + (6 - p.2.length) := by omega
          rw [hexp, pow_add, one_div_pow]; ring
        rw [hval]; exact hm3)
      (IBox.ofInt 0) 0 (by simpa using IBox.mem_ofInt 0)
    simpa only [zero_add] using h0
  have houter : ∀ (L : List (Fin 11)) (init : IBox) (x0 : ℝ), init.mem x0 →
      (L.foldl (fun acc₁ s₁ =>
        (List.finRange 11).foldl (fun acc₂ s₂ =>
          acc₂.add ((IBox.mk 0 (rBd32 s₁ s₂)).mulFast (angBox s₁ s₂))) acc₁) init).mem
        (x0 + (L.map (fun s₁ => ∑ s₂ : Fin 11, ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) *
          ((pairTuples39 s₁ s₂).map (fun p =>
            ((10 : ℝ) ^ 32 / (jH : ℝ)) *
              ((p.1 : ℝ) * (p.2.map (fun e => ((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ))).prod *
                (((jMidPowSum140Ints.getD (6 - p.2.length) 0 : ℤ) : ℝ) /
                  ((16 : ℝ) ^ (39 - p.2.length) * (iScale : ℝ)))))).sum)).sum) := by
    intro L; induction L with
    | nil => intro init x0 h0; simpa using h0
    | cons a t ih =>
      intro init x0 h0
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have h1 := foldl_ibox_add_mem (List.finRange 11)
        (fun s₂ => (IBox.mk 0 (rBd32 a s₂)).mulFast (angBox a s₂))
        (fun s₂ => ((rBd32 a s₂ : ℝ) / (iScale : ℝ)) *
          ((pairTuples39 a s₂).map (fun p =>
            ((10 : ℝ) ^ 32 / (jH : ℝ)) *
              ((p.1 : ℝ) * (p.2.map (fun e => ((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ))).prod *
                (((jMidPowSum140Ints.getD (6 - p.2.length) 0 : ℤ) : ℝ) /
                  ((16 : ℝ) ^ (39 - p.2.length) * (iScale : ℝ)))))).sum)
        (fun s₂ _ => IBox.mem_mulFast (hr_mem a s₂) (hang a s₂)) init x0 h0
      rw [sum_finRange_11_real] at h1
      have h2 := ih _ _ h1
      rwa [add_assoc] at h2
  have hfull := houter (List.finRange 11) (IBox.ofInt 0) 0 (by simpa using IBox.mem_ofInt 0)
  rw [zero_add, sum_finRange_11_real] at hfull
  have heq : (1 / ((2 * jH : ℕ) : ℝ)) *
      (2 * ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, (((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) * (10 : ℝ) ^ 32) *
        ((pairTuples39 s₁ s₂).map (fun p =>
          (p.1 : ℝ) * (p.2.map (fun e => ((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ))).prod *
            (((jMidPowSum140Ints.getD (6 - p.2.length) 0 : ℤ) : ℝ) /
              ((16 : ℝ) ^ (39 - p.2.length) * (iScale : ℝ))))).sum) =
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) *
        ((pairTuples39 s₁ s₂).map (fun p =>
          ((10 : ℝ) ^ 32 / (jH : ℝ)) *
            ((p.1 : ℝ) * (p.2.map (fun e => ((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ))).prod *
              (((jMidPowSum140Ints.getD (6 - p.2.length) 0 : ℤ) : ℝ) /
                ((16 : ℝ) ^ (39 - p.2.length) * (iScale : ℝ)))))).sum := by
    have h2H : ((2 * jH : ℕ) : ℝ) = 2 * (jH : ℝ) := by push_cast; rfl
    rw [h2H, ← mul_assoc, one_div_mul_eq_div, div_mul_eq_mul_div, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s₁ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s₂ _ => ?_)
    have hmap : ∀ (L : List (ℕ × List ℕ)) (c : ℝ) (g : ℕ × List ℕ → ℝ),
        (L.map (fun p => c * g p)).sum = c * (L.map g).sum := by
      intro L c g; induction L with
      | nil => simp
      | cons a t ih => simp [ih, mul_add]
    rw [hmap]; field_simp [show (jH : ℝ) ≠ 0 by unfold jH; norm_num]; ring
  rw [heq]
  exact hfull.2

theorem certifyCapLower_scale1 {C N_tr K : ℕ}
    (hC : 35265 ≤ C) (hK1 : 1 ≤ K) (hK140 : K ≤ 140)
    (hN1 : 20444 ≤ N_tr) (hN2 : N_tr ≤ 98264)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j) (hf_anti : ∀ j₁ j₂, j₁ ≤ j₂ → f j₂ ≤ f j₁)
    (hw0 : f 0 ≤ (jW0Hi : ℝ)) (hf_le : ∀ j, f j ≤ normWeight C j)
    (hf_lt : ∀ j < 35265, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)
    (W : Fin 11 → Fin 11 → ℕ → ℝ)
    (rBd32 : Fin 11 → Fin 11 → ℤ) (hr_nn : ∀ s₁ s₂, 0 ≤ rBd32 s₁ s₂)
    (hR : ∀ s₁ s₂, ∑ r ∈ Finset.range N_tr, |W s₁ s₂ r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤
      ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) * (10 : ℝ) ^ 32)
    {scaledLo : ℤ} {b : ℕ → ℤ} {target_lo : ℝ}
    (hmain_sc : (scaledLo : ℝ) / (iScale : ℝ) ≤
      ∑ m ∈ Finset.range K, (if m = 0 then (1 : ℝ) else 2) *
        (jFreqTerm (2 * jH) (7 / 20000) N_tr (fun j => 8 * f j)
          (fun s₁ s₂ r => W s₁ s₂ r / (10 : ℝ) ^ 20) m).re)
    (hb : ∀ m ∈ Finset.Ico K 140,
      ‖jFreqTerm (2 * jH) (7 / 20000) N_tr f W m‖ ≤ (b m : ℝ) / (iScale : ℝ))
    (hcheck : target_lo ≤
      (1 / ((2 * jH : ℕ) : ℝ)) * (((10 : ℝ) ^ 20 / (8 : ℝ) ^ 39) * ((scaledLo : ℝ) / (iScale : ℝ))) -
      (1 / ((2 * jH : ℕ) : ℝ)) * (2 * ((∑ m ∈ Finset.Ico K 140, b m : ℤ) : ℝ) / (iScale : ℝ)) -
      ((evalMid2BoundBox140 rBd32).hi : ℝ) / (iScale : ℝ) -
      ((evalHiBoundBox rBd32).hi : ℝ) / (iScale : ℝ) -
      ((evalAliasBoundBox rBd32).hi : ℝ) / (iScale : ℝ)) :
    target_lo ≤ jCapSum N_tr f W := by
  have hmain : (1 / ((2 * jH : ℕ) : ℝ)) * (((10 : ℝ) ^ 20 / (8 : ℝ) ^ 39) * ((scaledLo : ℝ) / (iScale : ℝ))) ≤
      (1 / ((2 * jH : ℕ) : ℝ)) *
        ((jFreqTerm (2 * jH) (7 / 20000) N_tr f W 0).re +
          2 * ∑ m ∈ Finset.Ico 1 K, (jFreqTerm (2 * jH) (7 / 20000) N_tr f W m).re) := by
    have hscale : ∀ m : ℕ,
        (jFreqTerm (2 * jH) (7 / 20000) N_tr (fun j => 8 * f j)
          (fun s₁ s₂ r => W s₁ s₂ r / (10 : ℝ) ^ 20) m).re =
        ((8 : ℝ) ^ 39 / (10 : ℝ) ^ 20) * (jFreqTerm (2 * jH) (7 / 20000) N_tr f W m).re := by
      intro m
      have hs := jFreqTerm_scale (2 * jH) (7 / 20000) N_tr f W (S := (8 : ℝ)) (T := (10 : ℝ) ^ 20) (by norm_num) (by positivity) m
      have hre := congrArg Complex.re hs
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
      have hne : ((10 : ℝ) ^ 20 / (8 : ℝ) ^ 39) ≠ 0 := by positivity
      calc (jFreqTerm (2 * jH) (7 / 20000) N_tr (fun j => 8 * f j) (fun s₁ s₂ r => W s₁ s₂ r / (10 : ℝ) ^ 20) m).re
          = ((8 : ℝ) ^ 39 / (10 : ℝ) ^ 20) * (((10 : ℝ) ^ 20 / (8 : ℝ) ^ 39) *
              (jFreqTerm (2 * jH) (7 / 20000) N_tr (fun j => 8 * f j) (fun s₁ s₂ r => W s₁ s₂ r / (10 : ℝ) ^ 20) m).re) := by ring
        _ = ((8 : ℝ) ^ 39 / (10 : ℝ) ^ 20) * (jFreqTerm (2 * jH) (7 / 20000) N_tr f W m).re := by rw [← hre]
    have hsplit : ∑ m ∈ Finset.range K, (if m = 0 then (1 : ℝ) else 2) *
          (jFreqTerm (2 * jH) (7 / 20000) N_tr (fun j => 8 * f j)
            (fun s₁ s₂ r => W s₁ s₂ r / (10 : ℝ) ^ 20) m).re =
        ((8 : ℝ) ^ 39 / (10 : ℝ) ^ 20) *
          ((jFreqTerm (2 * jH) (7 / 20000) N_tr f W 0).re +
            2 * ∑ m ∈ Finset.Ico 1 K, (jFreqTerm (2 * jH) (7 / 20000) N_tr f W m).re) := by
      have hr0 : Finset.range K = insert 0 (Finset.Ico 1 K) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hr0, Finset.sum_insert (by simp)]
      simp only [↓reduceIte, one_mul, hscale 0]
      have hico : ∑ m ∈ Finset.Ico 1 K, (if m = 0 then (1 : ℝ) else 2) *
          (jFreqTerm (2 * jH) (7 / 20000) N_tr (fun j => 8 * f j)
            (fun s₁ s₂ r => W s₁ s₂ r / (10 : ℝ) ^ 20) m).re =
          ((8 : ℝ) ^ 39 / (10 : ℝ) ^ 20) * (2 * ∑ m ∈ Finset.Ico 1 K,
            (jFreqTerm (2 * jH) (7 / 20000) N_tr f W m).re) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm0 : m ≠ 0 := by have := (Finset.mem_Ico.mp hm).1; omega
        simp only [hm0, ↓reduceIte, hscale m]; ring
      rw [hico]; ring
    rw [hsplit] at hmain_sc
    have hmul := mul_le_mul_of_nonneg_left hmain_sc (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 20 / (8 : ℝ) ^ 39)
    have hcancel : ((10 : ℝ) ^ 20 / (8 : ℝ) ^ 39) * (((8 : ℝ) ^ 39 / (10 : ℝ) ^ 20) *
        ((jFreqTerm (2 * jH) (7 / 20000) N_tr f W 0).re +
          2 * ∑ m ∈ Finset.Ico 1 K, (jFreqTerm (2 * jH) (7 / 20000) N_tr f W m).re)) =
        (jFreqTerm (2 * jH) (7 / 20000) N_tr f W 0).re +
          2 * ∑ m ∈ Finset.Ico 1 K, (jFreqTerm (2 * jH) (7 / 20000) N_tr f W m).re := by ring
    rw [hcancel] at hmul
    exact mul_le_mul_of_nonneg_left hmul (by positivity)
  have hmid1 : (1 / ((2 * jH : ℕ) : ℝ)) *
      (2 * ∑ m ∈ Finset.Ico K 140, ‖jFreqTerm (2 * jH) (7 / 20000) N_tr f W m‖) ≤
      (1 / ((2 * jH : ℕ) : ℝ)) * (2 * ((∑ m ∈ Finset.Ico K 140, b m : ℤ) : ℝ) / (iScale : ℝ)) := by
    have hsum : ∑ m ∈ Finset.Ico K 140, ‖jFreqTerm (2 * jH) (7 / 20000) N_tr f W m‖ ≤
        ((∑ m ∈ Finset.Ico K 140, b m : ℤ) : ℝ) / (iScale : ℝ) := by
      calc ∑ m ∈ Finset.Ico K 140, ‖jFreqTerm (2 * jH) (7 / 20000) N_tr f W m‖
          ≤ ∑ m ∈ Finset.Ico K 140, (b m : ℝ) / (iScale : ℝ) := Finset.sum_le_sum hb
        _ = ((∑ m ∈ Finset.Ico K 140, b m : ℤ) : ℝ) / (iScale : ℝ) := by
            rw [← Finset.sum_div]; push_cast; rfl
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2))
      (by positivity : (0 : ℝ) ≤ 1 / ((2 * jH : ℕ) : ℝ))
    convert h1 using 1; ring
  have hP0_nn : ∀ e, 0 ≤ ((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ) := fun e => by
    have hall : (List.range 13).all (fun k => decide (0 ≤ jPeM0HiInts.getD k 0)) = true := by decide +kernel
    by_cases he : e < 13
    · have h1 := of_decide_eq_true (List.all_eq_true.mp hall e (List.mem_range.mpr he))
      exact div_nonneg (by exact_mod_cast h1) iScale_pos.le
    · have hlen : jPeM0HiInts.length = 13 := by decide
      rw [List.getD_eq_default _ _ (by omega)]; simp
  have hP0_bd : ∀ e < 13,
      ∑ j ∈ Finset.range N_tr, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-(7 / 20000 : ℝ) * (j : ℝ)) ≤
        ((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ) :=
    fun e he => shellGenPolyN_m0_le (C := C) (N_tr := N_tr) hN2 he hf_nn hf_le hf_lt
  have hmid2 : (1 / ((2 * jH : ℕ) : ℝ)) *
      (2 * ∑ m ∈ Finset.Ico 140 jMHi, ‖jFreqTerm (2 * jH) (7 / 20000) N_tr f W m‖) ≤
      ((evalMid2BoundBox140 rBd32).hi : ℝ) / (iScale : ℝ) :=
    (jMidSum140_le_of_R_bd hC hN1 hN2 hf_nn hf_le hf_lt W hR hP0_nn hP0_bd).trans
      (mem_evalMid2BoundBox140 hr_nn)
  have hhi : (1 / ((2 * jH : ℕ) : ℝ)) *
      (2 * (∑ m ∈ Finset.Ico jMHi jH, ‖jFreqTerm (2 * jH) (7 / 20000) N_tr f W m‖) +
        ‖jFreqTerm (2 * jH) (7 / 20000) N_tr f W jH‖) ≤
      ((evalHiBoundBox rBd32).hi : ℝ) / (iScale : ℝ) := by
    let S : ℕ → ℝ := fun e => ∑ j ∈ Finset.range N_tr, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-(7 / 20000 : ℝ) * (j : ℝ))
    let P : ℕ → ℝ := fun e => ((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ)
    let Q : ℕ → ℝ := fun e => if e < 13 then P e else S e
    have hP0_all' : ∀ e, S e ≤ Q e := fun e => by dsimp [Q]; split_ifs with he; exacts [hP0_bd e he, le_rfl]
    have hP0_nn' : ∀ e, 0 ≤ Q e := fun e => by
      dsimp [Q]; split_ifs with he
      · exact hP0_nn e
      · exact Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hf_nn j) (pow_nonneg (by unfold trialCellMidpoint trialMesh; positivity) _)) (Real.exp_nonneg _)
    have h1 := jHiSum_le_of_C_tail (by omega : 0 < N_tr) hf_nn hf_anti hw0 W hR hP0_nn' hP0_all'
    have hinner : ∀ s₁ s₂ : Fin 11,
        ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          |p.1| * (p.2.map Q).prod * (Q 0) ^ (6 - p.2.length))).sum =
        ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          |p.1| * (p.2.map P).prod * (P 0) ^ (6 - p.2.length))).sum := by
      intro s₁ s₂
      refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
      have hpm : p.2.map Q = p.2.map P := List.map_congr_left fun e he => by simp [Q, expandSignature39_lt13 s₁ s₂ hp he]
      simp only [hpm, Q, show (0 : ℕ) < 13 by decide, ↓reduceIte]
    have h2 : ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, (((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) * (10 : ℝ) ^ 32) *
          ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
            |p.1| * (p.2.map Q).prod * (Q 0) ^ (6 - p.2.length))).sum =
        ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, (((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) * (10 : ℝ) ^ 32) *
          ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
            |p.1| * (p.2.map P).prod * (P 0) ^ (6 - p.2.length))).sum :=
      Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => by rw [hinner s₁ s₂]
    rw [h2] at h1
    exact h1.trans (mem_evalHiBoundBox hr_nn)
  have halias := (jAlias_le_of_R_bd hN2 hf_nn hf_le hf_lt W hR).trans (mem_evalAliasBoundBox hr_nn)
  have h4 := jCapSum_lower_of_four_region hK1 hK140 (by decide : 140 ≤ jMHi) (by decide : jMHi ≤ jH)
    (by omega : 0 < N_tr) (by dsimp [jH]; omega : N_tr ≤ 2 * jH) (by norm_num : (1 / 12500 : ℝ) ≤ 7 / 20000)
    hf_nn W hmain hmid1 hmid2 hhi halias
  linarith only [h4, hcheck]

theorem sum_block_re_ge_jFreqTerm20 {N_tr K A0 B0 : ℕ} (hAB : A0 ≤ B0) (hBN : B0 ≤ N_tr)
    {f : ℕ → ℝ} {W : Fin 11 → Fin 11 → ℕ → ℝ}
    (hW0 : ∀ s₁ s₂ r, r < A0 ∨ B0 ≤ r → W s₁ s₂ r = 0)
    (ms : List (ℕ × List CBox)) (hms_idx : ms.map Prod.fst = List.range K)
    (blks : List (ℕ × ℕ × ℤ))
    (hne : 0 < blks.length)
    (hstart : (blks.getD 0 (0, 0, 0)).1 = A0)
    (hend : (blks.getD (blks.length - 1) (0, 0, 0)).2.1 = B0)
    (hle : ∀ b ∈ blks, b.1 ≤ b.2.1)
    (hlink : ∀ i, i + 1 < blks.length → (blks.getD i (0, 0, 0)).2.1 = (blks.getD (i + 1) (0, 0, 0)).1)
    (hblks : ∀ b ∈ blks, (b.2.2 : ℝ) / (iScale : ℝ) ≤
      (ms.map (fun pair =>
        (if pair.1 = 0 then (1 : ℝ) else 2) *
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Ico b.1 b.2.1, ((((W s₁ s₂ r / (10 : ℝ) ^ 20 : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) *
          (((pairTuples39 s₁ s₂).map (fun q =>
            (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
              (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum))).re)).sum) :
    (((blks.map (fun b => b.2.2)).sum : ℤ) : ℝ) / (iScale : ℝ) ≤
      ∑ m ∈ Finset.range K, (if m = 0 then (1 : ℝ) else 2) *
        (jFreqTerm (2 * jH) (7 / 20000) N_tr (fun j => 8 * f j)
          (fun s₁ s₂ r => W s₁ s₂ r / (10 : ℝ) ^ 20) m).re := by
  have hW_eq : (fun s₁ s₂ r => W s₁ s₂ r * (10 : ℝ) ^ 12 / (10 : ℝ) ^ 32) =
      (fun s₁ s₂ r => W s₁ s₂ r / (10 : ℝ) ^ 20) := by
    ext s₁ s₂ r; ring
  have h1 := sum_block_re_ge_jFreqTerm hAB hBN (W := fun s₁ s₂ r => W s₁ s₂ r * (10 : ℝ) ^ 12)
    (fun s₁ s₂ r hr => by rw [hW0 s₁ s₂ r hr, zero_mul]) ms hms_idx blks hne hstart hend hle hlink
    (fun b hb => by
      have h := hblks b hb
      have heq : ∀ s₁ s₂ r, W s₁ s₂ r * (10 : ℝ) ^ 12 / (10 : ℝ) ^ 32 = W s₁ s₂ r / (10 : ℝ) ^ 20 :=
        fun s₁ s₂ r => by ring
      simpa only [heq] using h)
  simpa only [hW_eq] using h1

theorem sum_rBd32_of_l1_blocks {N_tr A0 B0 : ℕ} (hAB : A0 ≤ B0) (hBN : B0 ≤ N_tr)
    {W : Fin 11 → Fin 11 → ℕ → ℝ}
    (hW0 : ∀ s₁ s₂ r, r < A0 ∨ B0 ≤ r → W s₁ s₂ r = 0)
    (blks : List (ℕ × ℕ × (Fin 11 → Fin 11 → ℤ)))
    (hne : 0 < blks.length)
    (hstart : (blks.getD 0 (0, 0, fun _ _ => 0)).1 = A0)
    (hend : (blks.getD (blks.length - 1) (0, 0, fun _ _ => 0)).2.1 = B0)
    (hle : ∀ b ∈ blks, b.1 ≤ b.2.1)
    (hlink : ∀ i, i + 1 < blks.length →
      (blks.getD i (0, 0, fun _ _ => 0)).2.1 = (blks.getD (i + 1) (0, 0, fun _ _ => 0)).1)
    (hblks : ∀ b ∈ blks, ∀ s₁ s₂ : Fin 11,
      ∑ r ∈ Finset.Ico b.1 b.2.1, |W s₁ s₂ r / (10 : ℝ) ^ 20| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤
        (b.2.2 s₁ s₂ : ℝ) / (iScale : ℝ))
    (rBd32 : Fin 11 → Fin 11 → ℤ)
    (hr_sum : ∀ s₁ s₂ : Fin 11, (blks.map (fun b => cdivNat (b.2.2 s₁ s₂) 1000000000000)).sum ≤ rBd32 s₁ s₂) :
    ∀ s₁ s₂ : Fin 11,
      ∑ r ∈ Finset.range N_tr, |W s₁ s₂ r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤
        ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) * (10 : ℝ) ^ 32 := by
  let blks32 := blks.map (fun b => (b.1, b.2.1, fun s₁ s₂ => cdivNat (b.2.2 s₁ s₂) 1000000000000))
  have hlen : blks32.length = blks.length := by simp [blks32]
  have h1 := sum_rBd32_of_blocks hAB hBN hW0 blks32 (by omega)
    (by
      cases blks with
      | nil => simp at hne
      | cons b tl => simpa [blks32] using hstart)
    (by
      rw [hlen, List.getD_eq_getElem _ _ (by omega), List.getElem_map]
      have he := hend; rw [List.getD_eq_getElem _ _ (by omega)] at he; exact he)
    (fun b hb => by rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩; exact hle x hx)
    (fun i hi => by
      have hi' : i + 1 < blks.length := by omega
      have hl := hlink i hi'
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hl
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
        List.getElem_map, List.getElem_map]
      exact hl)
    (fun b hb s₁ s₂ => by
      rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
      have hx20 := hblks x hx s₁ s₂
      have hdiv : ∑ r ∈ Finset.Ico x.1 x.2.1, |W s₁ s₂ r / (10 : ℝ) ^ 32| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) =
          (∑ r ∈ Finset.Ico x.1 x.2.1, |W s₁ s₂ r / (10 : ℝ) ^ 20| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ))) / (10 : ℝ) ^ 12 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (10 : ℝ) ^ 32),
          abs_of_pos (by positivity : (0 : ℝ) < (10 : ℝ) ^ 20)]
        ring
      rw [hdiv]
      have hceil_z : x.2.2 s₁ s₂ ≤ cdivNat (x.2.2 s₁ s₂) 1000000000000 * 1000000000000 := by
        rw [cdivNat_eq_intDivCeil _ (by decide : 0 < 1000000000000)]
        unfold intDivCeil
        have hc := Int.ediv_mul_le (-(x.2.2 s₁ s₂)) (by decide : (1000000000000 : ℤ) ≠ 0)
        push_cast; linarith
      have hceil_r : (x.2.2 s₁ s₂ : ℝ) / (iScale : ℝ) / (10 : ℝ) ^ 12 ≤
          ((cdivNat (x.2.2 s₁ s₂) 1000000000000 : ℤ) : ℝ) / (iScale : ℝ) := by
        rw [div_div, div_le_div_iff₀ (mul_pos iScale_pos (by positivity)) iScale_pos]
        have : (x.2.2 s₁ s₂ : ℝ) ≤ ((cdivNat (x.2.2 s₁ s₂) 1000000000000 : ℤ) : ℝ) * (10 : ℝ) ^ 12 := by
          have : (x.2.2 s₁ s₂ : ℝ) ≤ ((cdivNat (x.2.2 s₁ s₂) 1000000000000 : ℤ) : ℝ) * 1000000000000 := by
            exact_mod_cast hceil_z
          linarith only [this]
        nlinarith [iScale_pos]
      exact (div_le_div_of_nonneg_right hx20 (by positivity)).trans hceil_r)
    rBd32 (fun s₁ s₂ => by dsimp only [blks32]; rw [List.map_map]; exact hr_sum s₁ s₂)
  exact h1

end PrimeGap186PhysicalIntegralBounds
