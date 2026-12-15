import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertPEngine

open scoped BigOperators

namespace PrimeGap186

section TrialJCertCapEngine

/-- Certified upper bound for `jRemBox1400 m` when `m < 112`. -/
lemma mem_jRemBox1400 {m : ℕ} (hm : m < 112) :
    let w : ℂ := (-((7 / 20000 : ℝ)) : ℝ) + ((2 * Real.pi * (m : ℝ) / (jM : ℝ)) : ℝ) * Complex.I
    ((‖w‖ * (1400 : ℝ)) ^ 24 / (Nat.factorial 24 : ℝ) * Real.exp (‖w‖ * (1400 : ℝ))) ≤
      ((jRemBox1400 m).hi : ℝ) / (iScale : ℝ) := by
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
      dsimp [w]; simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
      exact abs_of_nonneg (by positivity)
    have hmul := mul_le_mul_of_nonneg_right (hnorm.trans_eq (by rw [hre, him])) (by norm_num : (0 : ℝ) ≤ 1400)
    convert hmul using 1; dsimp [uRe, uIm]; ring
  have huRe_m : (IBox.ofRat (7 * 1400) 20000).mem uRe := by
    have h := IBox.mem_ofRat (7 * 1400) (by decide : (0 : ℤ) < 20000)
    convert h using 1; dsimp [uRe]; norm_num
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
  have hfac : (IBox.ofRat 1 620448401733239439360000).mem (1 / (Nat.factorial 24 : ℝ)) := by
    have h1 := IBox.mem_ofRat 1 (by decide : (0 : ℤ) < 620448401733239439360000)
    have h2 : (Nat.factorial 24 : ℝ) = 620448401733239439360000 := by norm_num [Nat.factorial]
    simpa [h2] using h1
  have hrem_m := IBox.mem_mulFast (IBox.mem_mulFast (IBox.mem_pow huHi_m 24) hfac) hexp_m
  have hmono : (‖w‖ * 1400) ^ 24 / (Nat.factorial 24 : ℝ) * Real.exp (‖w‖ * 1400) ≤
      (uRe + uIm) ^ 24 * (1 / (Nat.factorial 24 : ℝ)) * Real.exp (uRe + uIm) := by
    rw [mul_one_div]
    exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw_le 24) (by positivity))
      (Real.exp_le_exp.mpr hw_le) (Real.exp_nonneg _) (by positivity)
  exact hmono.trans hrem_m.2

lemma mem_evalPBlockDegsAux {a b jc m : ℕ} (hm : m < 112) (hjc : jc ≤ 98264)
    (hdist : ∀ j ∈ Finset.Ico a b, |(j : ℝ) - (jc : ℝ)| ≤ (1400 : ℝ))
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j)
    {moms : List IBox} (hmlen : moms.length = 36)
    (hmoms : ∀ r < 36, (moms.getD r (IBox.ofInt 0)).mem
      (∑ j ∈ Finset.Ico a b, (8 * f j) * (((j : ℝ) - (jc : ℝ)) / 1400) ^ r)) :
    let uBox := expArgNegBox jM m 1400 jSigmaNum jSigmaDen
    let basis := evalCBasis uBox 24
    let z_jc := CBox.expNegRoot jM m jc 16 8 jSigmaNum jSigmaDen
    let expNeg := (IBox.ofRat (-7 * (jc : ℤ)) 20000).expHalve 16
    let cBox := IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)
    let dBox := IBox.ofRat (1400 * 2742997) 258046918656
    (evalPBlockDegsAux basis z_jc (jRemBox1400 m) expNeg cBox dBox 13 moms).length = 13 ∧
    ∀ e < 13, ((evalPBlockDegsAux basis z_jc (jRemBox1400 m) expNeg cBox dBox 13 moms).getD e
      (CBox.ofIBox (IBox.ofInt 0))).mem
      (∑ j ∈ Finset.Ico a b, (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
        (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) := by
  set w : ℂ := (-((7 / 20000 : ℝ)) : ℝ) + ((2 * Real.pi * (m : ℝ) / (jM : ℝ)) : ℝ) * Complex.I
  set uBox := expArgNegBox jM m 1400 jSigmaNum jSigmaDen
  set basis := evalCBasis uBox 24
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
    have heq : Complex.exp (-(((jSigmaNum : ℝ) / (jSigmaDen : ℝ)) : ℂ) * (jc : ℂ)) * (rootOfUnity jM ^ m) ^ jc =
        Complex.exp (w * (jc : ℂ)) := by
      rw [mul_comm _ (jc : ℂ), Complex.exp_nat_mul, ← mul_pow]
      have h7 : ((jSigmaNum : ℝ) / (jSigmaDen : ℝ) : ℂ) = ((7 / 20000 : ℝ) : ℂ) := by
        dsimp [jSigmaNum, jSigmaDen]; push_cast; rfl
      rw [h7, exp_neg_root_pow_eq jM m jc (7 / 20000 : ℝ)]
      dsimp [w]; congr 1
    rwa [heq] at h1
  have hu : uBox.mem (w * (1400 : ℂ)) := by
    have h1 := mem_expArgNegBox (M := jM) (m := m) (W := 1400) (by decide) (sigmaNum := jSigmaNum) (sigmaDen := jSigmaDen) (by decide)
    convert h1 using 1; dsimp [w, jSigmaNum, jSigmaDen]; push_cast; rfl
  have hbas := mem_evalCBasis hu 24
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
  have hrem_mem_hi : (jRemBox1400 m).mem (((jRemBox1400 m).hi : ℝ) / (iScale : ℝ)) := by
    have h1 : (IBox.ofRat (7 * 1400) 20000).mem ((7 * 1400 : ℝ) / 20000) := by
      have h := IBox.mem_ofRat (7 * 1400) (by decide : (0 : ℤ) < 20000)
      convert h using 1; norm_num
    have h2 : (IBox.pi.mulFast (IBox.ofRat (2 * 1400 * (m : ℤ)) (jM : ℤ))).mem
        (Real.pi * ((2 * 1400 * (m : ℝ)) / (jM : ℝ))) := by
      have hr := IBox.mem_ofRat (2 * 1400 * (m : ℤ)) (by decide : (0 : ℤ) < (jM : ℤ))
      have heq : ((2 * 1400 * (m : ℤ) : ℤ) : ℝ) / ((jM : ℤ) : ℝ) = (2 * 1400 * (m : ℝ)) / (jM : ℝ) := by push_cast; ring
      rw [heq] at hr; exact IBox.mem_mulFast IBox.mem_pi hr
    have h3 := IBox.mem_add h1 h2
    have hsm : |((7 * 1400 : ℝ) / 20000 + Real.pi * ((2 * 1400 * (m : ℝ)) / (jM : ℝ))) / ((2 ^ 13 : ℕ) : ℝ)| ≤ 1 / 1000 := by
      rw [abs_of_nonneg (by positivity)]
      have hpi := Real.pi_lt_four; have hm_r : (m : ℝ) ≤ 112 := by exact_mod_cast (le_of_lt hm)
      dsimp [jM]; norm_num; nlinarith only [hpi, hm_r]
    have h4 := IBox.mem_mulFast (IBox.mem_mulFast (IBox.mem_pow h3 24)
      (by simpa using IBox.mem_ofRat 1 (by decide : (0 : ℤ) < 620448401733239439360000)))
      (IBox.mem_expHalve 13 h3 hsm)
    exact ⟨h4.1.trans h4.2, le_rfl⟩
  have haux : ∀ rem (e0 : ℕ) (L : List IBox),
      (rem = 0 ∨ 24 + (rem - 1) ≤ L.length) →
      (∀ k (hk : k < L.length), (L[k]'hk).mem
        (∑ j ∈ Finset.Ico a b, (8 * f j * (trialCellMidpoint j : ℝ) ^ e0) * (((j : ℝ) - (jc : ℝ)) / 1400) ^ k)) →
      (evalPBlockDegsAux basis z_jc (jRemBox1400 m) expNeg cBox dBox rem L).length = rem ∧
      ∀ d < rem, ((evalPBlockDegsAux basis z_jc (jRemBox1400 m) expNeg cBox dBox rem L).getD d
        (CBox.ofIBox (IBox.ofInt 0))).mem
        (∑ j ∈ Finset.Ico a b, (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ (e0 + d) : ℝ) : ℂ) *
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _; exact ⟨rfl, fun d hd => by omega⟩
    | succ rem' ih =>
        intro e0 L hLlen hL
        have h24 : 24 + rem' ≤ L.length := by
          rcases hLlen with h0 | hle
          · omega
          · simpa using hle
        have hstep := mem_stepLinearMoms hc_m hd_m hL
        have hstep' : ∀ k (hk : k < (stepLinearMoms cBox dBox L).length),
            ((stepLinearMoms cBox dBox L)[k]'hk).mem
              (∑ j ∈ Finset.Ico a b, (8 * f j * (trialCellMidpoint j : ℝ) ^ (e0 + 1)) * (((j : ℝ) - (jc : ℝ)) / 1400) ^ k) := by
          intro k hk
          have h1 := hstep k hk
          have heq : ∑ j ∈ Finset.Ico a b, (8 * f j * (trialCellMidpoint j : ℝ) ^ e0 *
                ((trialCellMidpoint jc : ℝ) + (1400 : ℝ) * (trialMesh : ℝ) * (((j : ℝ) - (jc : ℝ)) / 1400))) *
                (((j : ℝ) - (jc : ℝ)) / 1400) ^ k =
              ∑ j ∈ Finset.Ico a b, (8 * f j * (trialCellMidpoint j : ℝ) ^ (e0 + 1)) * (((j : ℝ) - (jc : ℝ)) / 1400) ^ k :=
            Finset.sum_congr rfl (fun j _ => by rw [hmid_eq, pow_succ]; ring)
          rwa [heq] at h1
        have hrec := ih (e0 + 1) (stepLinearMoms cBox dBox L)
          (if h0 : rem' = 0 then Or.inl h0 else Or.inr (by rw [length_stepLinearMoms]; omega)) hstep'
        refine ⟨by simp [evalPBlockDegsAux, hrec.1], fun d hd => ?_⟩
        cases d with
        | zero =>
            simp only [evalPBlockDegsAux, List.getD_cons_zero, add_zero]
            have hm0 : (L.getD 0 (IBox.ofInt 0)).mem (∑ j ∈ Finset.Ico a b, 8 * f j * (trialCellMidpoint j : ℝ) ^ e0) := by
              rw [List.getD_eq_getElem _ _ (by omega)]; simpa using hL 0 (by omega)
            have hsum_nn : ∀ j, 0 ≤ 8 * f j * (trialCellMidpoint j : ℝ) ^ e0 := fun j =>
              mul_nonneg (mul_nonneg (by norm_num) (hf_nn j)) (pow_nonneg (by unfold trialCellMidpoint trialMesh; positivity) e0)
            have habs_eq : ∑ j ∈ Finset.Ico a b, |8 * f j * (trialCellMidpoint j : ℝ) ^ e0| =
                ∑ j ∈ Finset.Ico a b, 8 * f j * (trialCellMidpoint j : ℝ) ^ e0 :=
              Finset.sum_congr rfl (fun j _ => abs_of_nonneg (hsum_nn j))
            have habs_le : ∑ j ∈ Finset.Ico a b, |8 * f j * (trialCellMidpoint j : ℝ) ^ e0| ≤
                ((L.getD 0 (IBox.ofInt 0)).absHi : ℝ) / (iScale : ℝ) := by
              rw [habs_eq]; exact (le_abs_self _).trans (IBox.abs_le_absHi hm0)
            have habs_nn : (0 : ℤ) ≤ (L.getD 0 (IBox.ofInt 0)).absHi := by
              have h1 := (Finset.sum_nonneg (fun j _ => abs_nonneg (8 * f j * (trialCellMidpoint j : ℝ) ^ e0))).trans habs_le
              rw [le_div_iff₀ iScale_pos, zero_mul] at h1; exact_mod_cast h1
            have hrem_le := mem_jRemBox1400 hm
            have hrem_nn : 0 ≤ ((jRemBox1400 m).hi : ℝ) / (iScale : ℝ) :=
              (by positivity : (0 : ℝ) ≤ (‖w‖ * 1400) ^ 24 / (Nat.factorial 24 : ℝ) * Real.exp (‖w‖ * 1400)).trans hrem_le
            have hprod_m := IBox.mem_mulFast (IBox.mem_mulFast hrem_mem_hi hexpNeg)
              (⟨by simp only [Int.cast_zero, zero_div]; exact div_nonneg (by exact_mod_cast habs_nn) iScale_pos.le, le_rfl⟩ :
                (IBox.mk 0 (L.getD 0 (IBox.ofInt 0)).absHi).mem (((L.getD 0 (IBox.ofInt 0)).absHi : ℝ) / (iScale : ℝ)))
            have herr_bd : Real.exp (w.re * (jc : ℝ)) * (∑ j ∈ Finset.Ico a b, |8 * f j * (trialCellMidpoint j : ℝ) ^ e0|) *
                ((‖w‖ * 1400) ^ 24 / (Nat.factorial 24 : ℝ) * Real.exp (‖w‖ * 1400)) ≤
                ((((jRemBox1400 m).mulFast expNeg).mulFast (IBox.mk 0 (L.getD 0 (IBox.ofInt 0)).absHi)).hi : ℝ) / (iScale : ℝ) := by
              calc Real.exp (w.re * (jc : ℝ)) * (∑ j ∈ Finset.Ico a b, |8 * f j * (trialCellMidpoint j : ℝ) ^ e0|) *
                    ((‖w‖ * 1400) ^ 24 / (Nat.factorial 24 : ℝ) * Real.exp (‖w‖ * 1400))
                  = ((‖w‖ * 1400) ^ 24 / (Nat.factorial 24 : ℝ) * Real.exp (‖w‖ * 1400)) *
                    Real.exp (w.re * (jc : ℝ)) * (∑ j ∈ Finset.Ico a b, |8 * f j * (trialCellMidpoint j : ℝ) ^ e0|) := by ring
                _ ≤ (((jRemBox1400 m).hi : ℝ) / (iScale : ℝ)) * Real.exp (w.re * (jc : ℝ)) *
                    (((L.getD 0 (IBox.ofInt 0)).absHi : ℝ) / (iScale : ℝ)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_right hrem_le (Real.exp_nonneg _)) habs_le
                      (Finset.sum_nonneg (fun j _ => abs_nonneg _)) (mul_nonneg hrem_nn (Real.exp_nonneg _))
                _ ≤ _ := hprod_m.2
            have hblk := mem_evalBlockFromBasis (a := a) (b := b) (jc := jc) (W := 1400) (Nt := 24)
              (by decide) hdist (g := fun j => 8 * f j * (trialCellMidpoint j : ℝ) ^ e0)
              hz hbas.1 hbas.2 (moms := L) (by omega)
              (fun n hn => by rw [List.getD_eq_getElem _ _ (by omega)]; exact hL n (by omega))
              herr_bd
            have hsum_eq : ∑ j ∈ Finset.Ico a b, ((8 * f j * (trialCellMidpoint j : ℝ) ^ e0 : ℝ) : ℂ) * Complex.exp (w * (j : ℂ)) =
                ∑ j ∈ Finset.Ico a b, (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e0 : ℝ) : ℂ) *
                  (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j)) :=
              Finset.sum_congr rfl (fun j _ => by
                congr 1
                symm
                rw [mul_comm _ (j : ℂ), Complex.exp_nat_mul, pow_mul, ← mul_pow,
                  exp_neg_root_pow_eq jM m j (7 / 20000 : ℝ)]
                dsimp [w]; congr 1)
            rwa [hsum_eq] at hblk
        | succ d' =>
            have h1 := hrec.2 d' (by omega)
            have heq : e0 + 1 + d' = e0 + (d' + 1) := by omega
            simpa [evalPBlockDegsAux, heq] using h1
  have h0 := haux 13 0 moms (Or.inr (by omega)) (fun k hk => by
    have hk36 : k < 36 := by omega
    have h1 := hmoms k hk36
    rw [List.getD_eq_getElem _ _ hk] at h1
    simpa using h1)
  simpa using h0

lemma mem_addCBoxLists {xs ys : List CBox} {f g : ℕ → ℂ} {n : ℕ}
    (hx : xs.length = n) (hy : ys.length = n)
    (hxf : ∀ r < n, (xs.getD r (CBox.ofIBox (IBox.ofInt 0))).mem (f r))
    (hyg : ∀ r < n, (ys.getD r (CBox.ofIBox (IBox.ofInt 0))).mem (g r)) :
    (addCBoxLists xs ys).length = n ∧
    ∀ r < n, ((addCBoxLists xs ys).getD r (CBox.ofIBox (IBox.ofInt 0))).mem (f r + g r) := by
  induction n generalizing xs ys f g with
  | zero => cases xs <;> cases ys <;> simp_all [addCBoxLists]
  | succ n' ih =>
      cases xs with
      | nil => simp at hx
      | cons x xt =>
          cases ys with
          | nil => simp at hy
          | cons y yt =>
              have hrec := ih (f := fun r => f (r + 1)) (g := fun r => g (r + 1))
                (by simpa using hx) (by simpa using hy)
                (fun r hr => by simpa using hxf (r + 1) (by omega))
                (fun r hr => by simpa using hyg (r + 1) (by omega))
              refine ⟨by simp [addCBoxLists, hrec.1], fun r hr => ?_⟩
              cases r with
              | zero => simpa [addCBoxLists] using CBox.mem_add (hxf 0 (by omega)) (hyg 0 (by omega))
              | succ r' => simpa [addCBoxLists] using hrec.2 r' (by omega)

/-- Soundness of `evalPBlocksFold` over a contiguous chain of certified `W = 1400` blocks `[A, B)`. -/
theorem mem_evalPBlocksFold {m A B : ℕ} (hm : m < 112)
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
    {init : List CBox} {initVal : ℕ → ℂ} (hilen : init.length = 13)
    (hinit : ∀ e < 13, (init.getD e (CBox.ofIBox (IBox.ofInt 0))).mem (initVal e)) :
    (evalPBlocksFold m blocks init).length = 13 ∧
    ∀ e < 13, ((evalPBlocksFold m blocks init).getD e (CBox.ofIBox (IBox.ofInt 0))).mem
      (initVal e + ∑ j ∈ Finset.Ico A B, (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
        (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) := by
  have hmono : ∀ i j, i ≤ j → j < blocks.length →
      (blocks.getD i (0, 0, 0, [])).1 ≤ (blocks.getD j (0, 0, 0, [])).1 := by
    intro i j hij hj
    induction j with
    | zero =>
        have : i = 0 := by omega
        subst this; exact le_rfl
    | succ j' ih =>
        by_cases hij' : i ≤ j'
        · have h1 := ih hij' (by omega)
          have hmem : blocks.getD j' (0, 0, 0, []) ∈ blocks := by
            rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
          have h2 := (hblks _ hmem).1
          have h3 := hlink j' (by omega)
          omega
        · have : i = j' + 1 := by omega
          subst this; exact le_rfl
  unfold evalPBlocksFold
  set uBox := expArgNegBox jM m 1400 jSigmaNum jSigmaDen
  set basis := evalCBasis uBox 24
  set remBox := jRemBox1400 m
  set dBox := IBox.ofRat (1400 * 2742997) 258046918656
  have hpref : ∀ k (hk : k ≤ blocks.length),
      let acc := (blocks.take k).foldl (fun acc blk =>
        let jc := blk.2.2.1; let moms := blk.2.2.2
        let z_jc := CBox.expNegRoot jM m jc 16 8 jSigmaNum jSigmaDen
        let expNeg := (IBox.ofRat (-7 * (jc : ℤ)) 20000).expHalve 16
        let cBox := IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)
        addCBoxLists acc (evalPBlockDegsAux basis z_jc remBox expNeg cBox dBox 13 moms)) init
      acc.length = 13 ∧
      ∀ e < 13, (acc.getD e (CBox.ofIBox (IBox.ofInt 0))).mem
        (initVal e + ∑ j ∈ Finset.Ico A (if k = 0 then A else (blocks.getD (k - 1) (0, 0, 0, [])).2.1),
          (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
            (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) := by
    intro k
    induction k with
    | zero =>
        intro _; refine ⟨hilen, fun e he => ?_⟩
        simpa using hinit e he
    | succ k' ih =>
        intro hk
        have hrec := ih (by omega)
        have htake : blocks.take (k' + 1) = blocks.take k' ++ [blocks.getD k' (0, 0, 0, [])] := by
          rw [List.take_succ_eq_append_getElem (by omega), List.getD_eq_getElem _ _ (by omega)]
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set blk := blocks.getD k' (0, 0, 0, [])
        have hblk_mem : blk ∈ blocks := by
          rw [show blk = blocks[k']'(by omega) from List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        rcases hblks blk hblk_mem with ⟨hab, hjc, hjlo, hjhi, hmlen, hmoms⟩
        have hdist : ∀ j ∈ Finset.Ico blk.1 blk.2.1, |(j : ℝ) - (blk.2.2.1 : ℝ)| ≤ (1400 : ℝ) := by
          intro j hj; rw [Finset.mem_Ico] at hj; rw [abs_le]
          have h1 : (blk.1 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj.1
          have h2 : (j : ℝ) + 1 ≤ (blk.2.1 : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ blk.2.1)
          have h3 : (blk.2.2.1 : ℝ) ≤ (blk.1 : ℝ) + 1400 := by exact_mod_cast hjlo
          have h4 : (blk.2.1 : ℝ) ≤ (blk.2.2.1 : ℝ) + 1401 := by exact_mod_cast hjhi
          constructor <;> linarith
        have hdeg := mem_evalPBlockDegsAux hm hjc hdist hf_nn hmlen hmoms
        have hadd := mem_addCBoxLists hrec.1 hdeg.1 hrec.2 hdeg.2
        refine ⟨hadd.1, fun e he => ?_⟩
        have hprev_eq : (if k' = 0 then A else (blocks.getD (k' - 1) (0, 0, 0, [])).2.1) = blk.1 := by
          by_cases hk0 : k' = 0
          · subst hk0; exact hstart.symm
          · simp only [hk0, ↓reduceIte]
            have h1 := hlink (k' - 1) (by omega)
            have h2 : k' - 1 + 1 = k' := by omega
            rwa [h2] at h1
        have hA_le : A ≤ blk.1 := by rw [← hstart]; exact hmono 0 k' (Nat.zero_le k') (by omega)
        have hsum_eq : (initVal e + ∑ j ∈ Finset.Ico A (if k' = 0 then A else (blocks.getD (k' - 1) (0, 0, 0, [])).2.1),
              (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
                (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) +
            (∑ j ∈ Finset.Ico blk.1 blk.2.1,
              (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
                (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) =
            initVal e + ∑ j ∈ Finset.Ico A blk.2.1,
              (((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
                (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j)) := by
          rw [add_assoc, hprev_eq, Finset.sum_Ico_consecutive _ hA_le hab]
        have h2 := hadd.2 e he
        rw [hsum_eq] at h2
        simpa only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using h2
  have hfull := hpref blocks.length le_rfl
  rw [List.take_length] at hfull
  have hne0 : blocks.length ≠ 0 := by omega
  simpa only [hne0, ↓reduceIte, hend] using hfull

/-- Evaluate `8 * shellGenPolyN N_tr f e (exp(-7/20000) * ω^m)` for all `e < 13` using
`pCommonBlocks15` (`[0, 35265)`), `tailBlocks` (`[35265, 85000)`), and widening by `40000` (`4 * 10^{-14}`)
for `[85000, N_tr)` via `mainPTail85000_le`. -/
def evalCapPeFull (m : ℕ) (tailBlocks : List (ℕ × ℕ × ℕ × List IBox)) : List CBox :=
  let zero13 := List.replicate 13 (CBox.ofIBox (IBox.ofInt 0))
  let pCommon := evalPBlocksFold m pCommonBlocks15 zero13
  let pAll := evalPBlocksFold m tailBlocks pCommon
  pAll.map (fun b => b.widen 40000)

private lemma pCommonBlocks15_len : pCommonBlocks15.length = 15 := rfl

private lemma pCommonBlocks15_start : (pCommonBlocks15.getD 0 (0, 0, 0, [])).1 = 0 := rfl

private lemma pCommonBlocks15_end :
    (pCommonBlocks15.getD (pCommonBlocks15.length - 1) (0, 0, 0, [])).2.1 = 35265 := rfl

private lemma pCommonBlocks15_link : ∀ i, i + 1 < pCommonBlocks15.length →
    (pCommonBlocks15.getD i (0, 0, 0, [])).2.1 = (pCommonBlocks15.getD (i + 1) (0, 0, 0, [])).1 := by
  intro i hi
  rw [pCommonBlocks15_len] at hi
  have hi' : i < 14 := by omega
  interval_cases i <;> rfl

private lemma pCommonBlocks15_jc_le : ∀ blk ∈ pCommonBlocks15, blk.2.2.1 ≤ 98264 := by
  intro blk hblk
  unfold pCommonBlocks15 at hblk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hblk
  rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only; omega)

theorem mem_evalCapPeFull {C N_tr m : ℕ} (hm : m < 112) (hN1 : 85000 ≤ N_tr) (hN2 : N_tr ≤ 98264)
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
    ∀ e < 13, ((evalCapPeFull m tailBlocks).getD e (CBox.ofIBox (IBox.ofInt 0))).mem
      (shellGenPolyN N_tr (fun j => 8 * f j) e (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m)) := by
  have hpc := mem_evalPBlocksFold (A := 0) (B := 35265) hm hf_nn
    (by rw [pCommonBlocks15_len]; omega)
    pCommonBlocks15_start pCommonBlocks15_end pCommonBlocks15_link
    (fun blk hblk => by
      have hm15 := mem_pCommonBlocks15 hf_lt blk hblk
      have h98 := pCommonBlocks15_jc_le blk hblk
      exact ⟨hm15.1, h98, hm15.2.1, hm15.2.2.1, hm15.2.2.2.1, hm15.2.2.2.2⟩)
    (init := List.replicate 13 (CBox.ofIBox (IBox.ofInt 0))) (initVal := fun _ => 0)
    (by simp) (fun e he => by
      rw [List.getD_eq_getElem _ _ (by simp [he]), List.getElem_replicate]
      simpa using CBox.mem_ofIBox (IBox.mem_ofInt 0))
  have hpt := mem_evalPBlocksFold (A := 35265) (B := 85000) hm hf_nn htne htstart htend htlink htblks hpc.1 hpc.2
  intro e he
  have h1 := hpt.2 e he
  simp only [zero_add] at h1
  rw [Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 35265) (by omega : 35265 ≤ 85000)] at h1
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
    congr 1
    · push_cast; ring
    · congr 1; congr 1; ring
  have htail := mainPTail85000_le (C := C) (N_tr := N_tr) (e := e) (m := m) hN1 hN2 he hf_nn hf_le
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
  unfold evalCapPeFull; dsimp only
  have hlt : e < (evalPBlocksFold m tailBlocks (evalPBlocksFold m pCommonBlocks15 (List.replicate 13 (CBox.ofIBox (IBox.ofInt 0))))).length := by
    rw [hpt.1]; exact he
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlt), List.getElem_map]
  rwa [List.getD_eq_getElem _ _ hlt] at hw


/-- Divide an `IBox` by a positive natural number `d`, rounding outward. -/
def IBox.divNatPos (a : IBox) (d : ℕ) : IBox :=
  ⟨a.lo / (d : ℤ), (a.hi + (d : ℤ) - 1) / (d : ℤ)⟩

lemma IBox.mem_divNatPos {a : IBox} {x : ℝ} {d : ℕ} (ha : a.mem x) (hd : 0 < d) :
    (a.divNatPos d).mem (x / (d : ℝ)) := by
  have hdZ : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  unfold IBox.divNatPos IBox.mem; dsimp only
  constructor
  · have h1 : (a.lo / (d : ℤ)) * (d : ℤ) ≤ a.lo := Int.ediv_mul_le a.lo hdZ.ne'
    have h2 : ((a.lo / (d : ℤ) : ℤ) : ℝ) * (d : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast h1
    rw [div_le_div_iff₀ iScale_pos hdR]
    calc ((a.lo / (d : ℤ) : ℤ) : ℝ) * (d : ℝ) ≤ (a.lo : ℝ) := h2
      _ ≤ x * (iScale : ℝ) := (div_le_iff₀ iScale_pos).mp ha.1
  · have h1 : a.hi ≤ ((a.hi + (d : ℤ) - 1) / (d : ℤ)) * (d : ℤ) := by
      have hm := Int.mul_ediv_add_emod (a.hi + (d : ℤ) - 1) (d : ℤ)
      have hlt := Int.emod_lt_of_pos (a.hi + (d : ℤ) - 1) hdZ
      have hc := mul_comm (d : ℤ) ((a.hi + (d : ℤ) - 1) / (d : ℤ))
      linarith
    have h2 : (a.hi : ℝ) ≤ (((a.hi + (d : ℤ) - 1) / (d : ℤ) : ℤ) : ℝ) * (d : ℝ) := by exact_mod_cast h1
    rw [div_le_div_iff₀ hdR iScale_pos]
    calc x * (iScale : ℝ) ≤ (a.hi : ℝ) := (le_div_iff₀ iScale_pos).mp ha.2
      _ ≤ (((a.hi + (d : ℤ) - 1) / (d : ℤ) : ℤ) : ℝ) * (d : ℝ) := h2
      _ = (((a.hi + (d : ℤ) - 1) / (d : ℤ) : ℤ) : ℝ) * (d : ℝ) := rfl

/-- Degree-20 Taylor enclosure of `Real.exp x` for `x ∈ [0, 1]`. -/
def IBox.expTaylor20 (x : IBox) : IBox :=
  let rec go (k : ℕ) (acc term : IBox) : IBox :=
    match k with
    | 0 => acc
    | k' + 1 =>
      let idx := 19 - k'
      let term' := (term.mulFast x).divNatPos idx
      go k' (acc.add term') term'
  let res := go 19 (IBox.ofInt 1) (IBox.ofInt 1)
  ⟨res.lo, res.hi + 2⟩

lemma IBox.mem_expTaylor20 {x : IBox} {r : ℝ} (hx : x.mem r) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    x.expTaylor20.mem (Real.exp r) := by
  have hgo : ∀ (n : ℕ) (hn : n ≤ 19) (acc term : IBox) (a t : ℝ),
      acc.mem a → term.mem t →
      (IBox.expTaylor20.go x n acc term).mem
        (a + ∑ j ∈ Finset.range n, t * (r ^ (j + 1) / ((Nat.factorial (20 - n + j) : ℝ) / (Nat.factorial (19 - n) : ℝ)))) := by
    intro n
    induction n with
    | zero =>
      intro _ acc term a t ha _
      simpa [IBox.expTaylor20.go] using ha
    | succ k ih =>
      intro hk acc term a t ha ht
      have hidx : 0 < 19 - k := by omega
      have ht' : ((term.mulFast x).divNatPos (19 - k)).mem (t * r / ((19 - k : ℕ) : ℝ)) :=
        IBox.mem_divNatPos (IBox.mem_mulFast ht hx) hidx
      have ha' := IBox.mem_add ha ht'
      have hrec := ih (by omega) _ _ _ _ ha' ht'
      simp only [IBox.expTaylor20.go]
      convert hrec using 1
      rw [Finset.sum_range_succ']
      have hfac0 : (Nat.factorial (20 - (k + 1) + 0) : ℝ) / (Nat.factorial (19 - (k + 1)) : ℝ) = ((19 - k : ℕ) : ℝ) := by
        have h1 : 20 - (k + 1) + 0 = (19 - (k + 1)) + 1 := by omega
        have h2 : 19 - (k + 1) + 1 = 19 - k := by omega
        rw [h1, Nat.factorial_succ, Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), h2]
      have htail : ∀ j ∈ Finset.range k,
          t * (r ^ (j + 1 + 1) / ((Nat.factorial (20 - (k + 1) + (j + 1)) : ℝ) / (Nat.factorial (19 - (k + 1)) : ℝ))) =
          t * r / ((19 - k : ℕ) : ℝ) * (r ^ (j + 1) / ((Nat.factorial (20 - k + j) : ℝ) / (Nat.factorial (19 - k) : ℝ))) := by
        intro j _
        have h1 : 20 - (k + 1) + (j + 1) = 20 - k + j := by omega
        have h2 : 19 - k = (19 - (k + 1)) + 1 := by omega
        have h3 : (Nat.factorial (19 - k) : ℝ) = ((19 - k : ℕ) : ℝ) * (Nat.factorial (19 - (k + 1)) : ℝ) := by
          rw [h2, Nat.factorial_succ, Nat.cast_mul]
        rw [h1, h3, pow_succ]
        have hfne : (Nat.factorial (19 - (k + 1)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hkne : ((19 - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hfne, hkne]
      rw [Finset.sum_congr rfl htail, hfac0, pow_one]
      ring
  have hsum := hgo 19 (le_refl 19) (IBox.ofInt 1) (IBox.ofInt 1) 1 1 (by simpa using IBox.mem_ofInt 1) (by simpa using IBox.mem_ofInt 1)
  have hpart : (1 : ℝ) + ∑ j ∈ Finset.range 19, 1 * (r ^ (j + 1) / ((Nat.factorial (20 - 19 + j) : ℝ) / (Nat.factorial (19 - 19) : ℝ))) =
      ∑ k ∈ Finset.range 20, r ^ k / (Nat.factorial k : ℝ) := by
    symm
    rw [Finset.sum_range_succ', add_comm]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Nat.sub_self]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have : 20 - 19 + j = j + 1 := by omega
    rw [this]
  rw [hpart] at hsum
  have hrem := Real.exp_bound (show |r| ≤ 1 by rw [abs_of_nonneg hr0]; exact hr1) (show 0 < 20 by decide)
  have hnn : ∑ k ∈ Finset.range 20, r ^ k / (Nat.factorial k : ℝ) ≤ Real.exp r :=
    Real.sum_le_exp_of_nonneg hr0 20
  have hup : Real.exp r - ∑ k ∈ Finset.range 20, r ^ k / (Nat.factorial k : ℝ) ≤ 2 / (iScale : ℝ) := by
    have h1 := (le_abs_self _).trans hrem
    have h2 : |r| ^ 20 ≤ 1 := by
      rw [abs_of_nonneg hr0]; exact pow_le_one₀ hr0 hr1
    have h3 : |r| ^ 20 * ((20 : ℕ).succ / ((Nat.factorial 20 : ℝ) * (20 : ℕ))) ≤ 2 / (iScale : ℝ) := by
      have hfac : (Nat.factorial 20 : ℝ) = 2432902008176640000 := by norm_num [Nat.factorial]
      have hsc : (iScale : ℝ) = 1000000000000000000 := by unfold iScale; norm_num
      rw [hfac, hsc]
      nlinarith
    exact h1.trans h3
  unfold IBox.expTaylor20
  dsimp only
  constructor
  · exact hsum.1.trans hnn
  · have : ((IBox.expTaylor20.go x 19 (IBox.ofInt 1) (IBox.ofInt 1)).hi + 2 : ℤ) / (iScale : ℝ) =
        ((IBox.expTaylor20.go x 19 (IBox.ofInt 1) (IBox.ofInt 1)).hi : ℝ) / (iScale : ℝ) + 2 / (iScale : ℝ) := by
      push_cast; ring
    rw [this]; linarith [hsum.2]

theorem IBox.mem_log_of_expTaylor20 {x : ℝ} (hx : 0 < x) {lo hi : ℤ}
    (hlo0 : 0 ≤ lo) (hlo1 : lo ≤ iScale) (hhi0 : 0 ≤ hi) (hhi1 : hi ≤ iScale)
    (hlo_exp : (((⟨lo, lo⟩ : IBox).expTaylor20).hi : ℝ) / (iScale : ℝ) ≤ x)
    (hhi_exp : x ≤ (((⟨hi, hi⟩ : IBox).expTaylor20).lo : ℝ) / (iScale : ℝ)) :
    (⟨lo, hi⟩ : IBox).mem (Real.log x) := by
  have h1 : (⟨lo, lo⟩ : IBox).mem ((lo : ℝ) / (iScale : ℝ)) := ⟨le_rfl, le_rfl⟩
  have h2 : (⟨hi, hi⟩ : IBox).mem ((hi : ℝ) / (iScale : ℝ)) := ⟨le_rfl, le_rfl⟩
  have he1 := IBox.mem_expTaylor20 h1 (div_nonneg (by exact_mod_cast hlo0) iScale_pos.le)
    ((div_le_one iScale_pos).mpr (by exact_mod_cast hlo1))
  have he2 := IBox.mem_expTaylor20 h2 (div_nonneg (by exact_mod_cast hhi0) iScale_pos.le)
    ((div_le_one iScale_pos).mpr (by exact_mod_cast hhi1))
  constructor
  · rw [Real.le_log_iff_exp_le hx]; exact he1.2.trans hlo_exp
  · rw [Real.log_le_iff_le_exp hx]; exact hhi_exp.trans he2.1

/-- Tight enclosure of `Real.exp (-(p : ℝ) / (q : ℝ))` for `0 ≤ p ≤ 32 * q` via
`((expTaylor20 (p / (32 * q)))⁻¹)^32` (5 squarings). -/
def expNegTightBox (p q : ℕ) : IBox :=
  let e := (IBox.ofRat (p : ℤ) (32 * (q : ℤ))).expTaylor20
  let s0 := e.invPos
  let s1 := s0.mulFast s0
  let s2 := s1.mulFast s1
  let s3 := s2.mulFast s2
  let s4 := s3.mulFast s3
  s4.mulFast s4

lemma mem_expNegTightBox {p q : ℕ} (hq : 0 < q) (hpq : p ≤ 32 * q) :
    (expNegTightBox p q).mem (Real.exp (-(p : ℝ) / (q : ℝ))) := by
  have hq32 : (0 : ℤ) < 32 * (q : ℤ) := by positivity
  have hrat := IBox.mem_ofRat (p : ℤ) hq32
  have hr0 : 0 ≤ ((p : ℤ) : ℝ) / ((32 * (q : ℤ) : ℤ) : ℝ) := by positivity
  have hr1 : ((p : ℤ) : ℝ) / ((32 * (q : ℤ) : ℤ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hpq
  have hexp := IBox.mem_expTaylor20 hrat hr0 hr1
  have hlo_pos : 0 < ((IBox.ofRat (p : ℤ) (32 * (q : ℤ))).expTaylor20).lo := by
    have hrat_lo : 0 ≤ (IBox.ofRat (p : ℤ) (32 * (q : ℤ))).lo := by
      unfold IBox.ofRat; dsimp only
      exact Int.ediv_nonneg (mul_nonneg (Int.natCast_nonneg p) (by unfold iScale; decide)) (by positivity)
    have hrat_le : (IBox.ofRat (p : ℤ) (32 * (q : ℤ))).lo ≤ (IBox.ofRat (p : ℤ) (32 * (q : ℤ))).hi := by
      have := hrat.1.trans hrat.2
      exact_mod_cast (div_le_div_iff_of_pos_right iScale_pos).mp this
    have hgo_lo : ∀ (n : ℕ) (hn : n ≤ 19) (acc term : IBox), 0 < acc.lo → 0 ≤ term.lo → term.lo ≤ term.hi →
        0 < (IBox.expTaylor20.go (IBox.ofRat (p : ℤ) (32 * (q : ℤ))) n acc term).lo := by
      intro n
      induction n with
      | zero => intro _ acc _ ha _ _; exact ha
      | succ k ih =>
        intro hk acc term ha ht htle
        simp only [IBox.expTaylor20.go]
        have hmlo : 0 ≤ (term.mulFast (IBox.ofRat (p : ℤ) (32 * (q : ℤ)))).lo := by
          unfold IBox.mulFast; dsimp only
          have h0 : 0 ≤ term.lo * (IBox.ofRat (p : ℤ) (32 * (q : ℤ))).lo := mul_nonneg ht hrat_lo
          have h1 : 0 ≤ term.lo * (IBox.ofRat (p : ℤ) (32 * (q : ℤ))).hi := mul_nonneg ht (hrat_lo.trans hrat_le)
          have h2 : 0 ≤ term.hi * (IBox.ofRat (p : ℤ) (32 * (q : ℤ))).lo := mul_nonneg (ht.trans htle) hrat_lo
          have h3 : 0 ≤ term.hi * (IBox.ofRat (p : ℤ) (32 * (q : ℤ))).hi := mul_nonneg (ht.trans htle) (hrat_lo.trans hrat_le)
          exact Int.ediv_nonneg (le_min (le_min h0 h1) (le_min h2 h3)) (by unfold iScale; decide)
        have hmle : (term.mulFast (IBox.ofRat (p : ℤ) (32 * (q : ℤ)))).lo ≤
            (term.mulFast (IBox.ofRat (p : ℤ) (32 * (q : ℤ)))).hi := by
          have := IBox.mem_mulFast (⟨le_rfl, (div_le_div_iff_of_pos_right iScale_pos).mpr (Int.cast_le.mpr htle)⟩ : term.mem ((term.lo : ℝ) / iScale)) hrat
          exact_mod_cast (div_le_div_iff_of_pos_right iScale_pos).mp (this.1.trans this.2)
        have hdlo : 0 ≤ ((term.mulFast (IBox.ofRat (p : ℤ) (32 * (q : ℤ)))).divNatPos (19 - k)).lo :=
          Int.ediv_nonneg hmlo (by omega)
        have hdle : ((term.mulFast (IBox.ofRat (p : ℤ) (32 * (q : ℤ)))).divNatPos (19 - k)).lo ≤
            ((term.mulFast (IBox.ofRat (p : ℤ) (32 * (q : ℤ)))).divNatPos (19 - k)).hi := by
          have := IBox.mem_divNatPos (⟨le_rfl, (div_le_div_iff_of_pos_right iScale_pos).mpr (Int.cast_le.mpr hmle)⟩ :
            (term.mulFast (IBox.ofRat (p : ℤ) (32 * (q : ℤ)))).mem _) (by omega : 0 < 19 - k)
          exact_mod_cast (div_le_div_iff_of_pos_right iScale_pos).mp (this.1.trans this.2)
        exact ih (by omega) _ _ (by unfold IBox.add; dsimp only; omega) hdlo hdle
    exact hgo_lo 19 (le_refl 19) (IBox.ofInt 1) (IBox.ofInt 1) (by unfold IBox.ofInt iScale; decide) (by unfold IBox.ofInt iScale; decide) (le_refl _)
  have hinv := IBox.mem_invPos hexp hlo_pos
  have hs1 := IBox.mem_mulFast hinv hinv
  have hs2 := IBox.mem_mulFast hs1 hs1
  have hs3 := IBox.mem_mulFast hs2 hs2
  have hs4 := IBox.mem_mulFast hs3 hs3
  have hs5 := IBox.mem_mulFast hs4 hs4
  convert hs5 using 1
  rw [← Real.exp_neg]
  repeat rw [← Real.exp_add]
  congr 1; push_cast; field_simp [show (q : ℝ) ≠ 0 by positivity]; ring

/-- Euler-Maclaurin constant-shifted midpoint bound for `rhoBar C j` on `[a, b) ⊆ [C, 2*C)`. -/
lemma rhoBar_one_two_em_bound {C a b jc W : ℕ} (hC : 0 < C) (hW : 0 < W) (haC : C ≤ a) (hb2C : b ≤ 2 * C)
    (ha10 : 10 ≤ a) (hajc : a ≤ jc) {j : ℕ} (hj : j ∈ Finset.Ico a b)
    (hdist : |(j : ℝ) - (jc : ℝ)| ≤ (W : ℝ)) :
    |rhoBar C j - (1 - Real.log (((j : ℝ) + 1 / 2) / (C : ℝ)) + 1 / (6 * (2 * (jc : ℝ) + 1) ^ 2))| ≤
      (W : ℝ) / (12 * (a : ℝ) ^ 3) + 1 / (30 * (a : ℝ) ^ 3) := by
  rw [Finset.mem_Ico] at hj
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hh_pos : (0 : ℝ) < (trialMesh : ℝ) := trialMesh_pos
  have hc_pos : (0 : ℝ) < (C : ℝ) * (trialMesh : ℝ) := mul_pos hC_pos hh_pos
  have h1 : (C : ℝ) * (trialMesh : ℝ) ≤ (j : ℝ) * (trialMesh : ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (le_trans haC hj.1)) hh_pos.le
  have h2 : ((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ) ≤ 2 * ((C : ℝ) * (trialMesh : ℝ)) := by
    have hle : ((j + 1 : ℕ) : ℝ) ≤ 2 * (C : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ 2 * C)
    nlinarith only [hle, hh_pos]
  have heq := trialCellWeight_eq_on_one_two hc_pos h1 h2
  have hrb : rhoBar C j =
      2 - (((j : ℝ) + 1) * Real.log (((j : ℝ) + 1) / (C : ℝ)) -
        (j : ℝ) * Real.log ((j : ℝ) / (C : ℝ))) := by
    unfold rhoBar; rw [heq]
    have hdiv1 : ((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ) / ((C : ℝ) * (trialMesh : ℝ)) =
        ((j : ℝ) + 1) / (C : ℝ) := by push_cast; field_simp [hh_pos.ne', hC_pos.ne']
    have hdiv0 : (j : ℝ) * (trialMesh : ℝ) / ((C : ℝ) * (trialMesh : ℝ)) =
        (j : ℝ) / (C : ℝ) := by field_simp [hh_pos.ne', hC_pos.ne']
    rw [hdiv1, hdiv0]; field_simp [hh_pos.ne']; ring
  set x : ℝ := 1 / (2 * (j : ℝ) + 1)
  have hx_pos : 0 < x := by positivity
  have hj10r : (10 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 10 ≤ j)
  have hx_le : x ≤ 1 / 21 := by
    dsimp [x]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hx_lt : |x| < 1 := by rw [abs_of_pos hx_pos]; linarith
  have hnx_lt : |-x| < 1 := by rw [abs_neg]; exact hx_lt
  have hjm : (0 : ℝ) < (j : ℝ) + 1 / 2 := by linarith
  have hrat1 : ((j : ℝ) + 1) / (C : ℝ) = (((j : ℝ) + 1 / 2) / (C : ℝ)) * (1 + x) := by
    dsimp [x]; field_simp [hC_pos.ne']; ring
  have hrat0 : (j : ℝ) / (C : ℝ) = (((j : ℝ) + 1 / 2) / (C : ℝ)) * (1 - x) := by
    dsimp [x]; field_simp [hC_pos.ne']; ring
  have hlog1 : Real.log (((j : ℝ) + 1) / (C : ℝ)) =
      Real.log (((j : ℝ) + 1 / 2) / (C : ℝ)) + Real.log (1 + x) := by
    rw [hrat1, Real.log_mul (div_pos hjm hC_pos).ne' (by linarith)]
  have hlog0 : Real.log ((j : ℝ) / (C : ℝ)) =
      Real.log (((j : ℝ) + 1 / 2) / (C : ℝ)) + Real.log (1 + (-x)) := by
    rw [hrat0, show 1 - x = 1 + (-x) by ring, Real.log_mul (div_pos hjm hC_pos).ne' (by linarith)]
  have hb1 := log_one_add_sub_taylor_abs_le hx_lt 2
  have hb2 := log_one_add_sub_taylor_abs_le hnx_lt 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb1 hb2
  have habs_x : |x| = x := abs_of_pos hx_pos
  have habs_nx : |-x| = x := by rw [abs_neg, habs_x]
  rw [habs_x] at hb1; rw [habs_nx] at hb2
  set R1 : ℝ := Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3)
  set R2 : ℝ := Real.log (1 + (-x)) - (-x - x ^ 2 / 2 - x ^ 3 / 3)
  have hR1 : |R1| ≤ x ^ 4 / (4 * (1 - x)) := by
    have heq1 : R1 = Real.log (1 + x) -
        ((-1 : ℝ) ^ 0 * x ^ 1 / ((0 + 1 : ℕ) : ℝ) +
         (-1 : ℝ) ^ 1 * x ^ 2 / ((1 + 1 : ℕ) : ℝ) +
         (-1 : ℝ) ^ 2 * x ^ 3 / ((2 + 1 : ℕ) : ℝ)) := by unfold R1; push_cast; ring
    rw [heq1]; simpa using hb1
  have hR2 : |R2| ≤ x ^ 4 / (4 * (1 - x)) := by
    have heq2 : R2 = Real.log (1 + (-x)) -
        ((-1 : ℝ) ^ 0 * (-x) ^ 1 / ((0 + 1 : ℕ) : ℝ) +
         (-1 : ℝ) ^ 1 * (-x) ^ 2 / ((1 + 1 : ℕ) : ℝ) +
         (-1 : ℝ) ^ 2 * (-x) ^ 3 / ((2 + 1 : ℕ) : ℝ)) := by unfold R2; push_cast; ring
    rw [heq2]; simpa using hb2
  have h2jx : (2 * (j : ℝ) + 1) * x = 1 := by
    dsimp [x]; field_simp [show 2 * (j : ℝ) + 1 ≠ 0 by linarith]
  have hrem_em : |rhoBar C j - (1 - Real.log (((j : ℝ) + 1 / 2) / (C : ℝ)) + x ^ 2 / 6)| ≤ 1 / (30 * (a : ℝ) ^ 3) := by
    have hdec : rhoBar C j - (1 - Real.log (((j : ℝ) + 1 / 2) / (C : ℝ)) + x ^ 2 / 6) =
        -((j : ℝ) + 1) * R1 + (j : ℝ) * R2 := by
      have hL1 : Real.log (1 + x) = (x - x ^ 2 / 2 + x ^ 3 / 3) + R1 := by unfold R1; ring
      have hL2 : Real.log (1 + (-x)) = (-x - x ^ 2 / 2 - x ^ 3 / 3) + R2 := by unfold R2; ring
      rw [hrb, hlog1, hlog0, hL1, hL2]
      have hsq : ((j : ℝ) + 1) * (x - x ^ 2 / 2 + x ^ 3 / 3) - (j : ℝ) * (-x - x ^ 2 / 2 - x ^ 3 / 3) =
          (2 * (j : ℝ) + 1) * x - x ^ 2 / 2 + (2 * (j : ℝ) + 1) * x ^ 3 / 3 := by ring
      have hsq2 : (2 * (j : ℝ) + 1) * x ^ 3 = x ^ 2 := by
        calc (2 * (j : ℝ) + 1) * x ^ 3 = ((2 * (j : ℝ) + 1) * x) * x ^ 2 := by ring
          _ = x ^ 2 := by rw [h2jx, one_mul]
      linarith [hsq, hsq2, h2jx]
    rw [hdec]
    have htri : |-((j : ℝ) + 1) * R1 + (j : ℝ) * R2| ≤ (2 * (j : ℝ) + 1) * (x ^ 4 / (4 * (1 - x))) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_neg, abs_of_pos (by linarith), abs_mul, abs_of_pos hj_pos]
      nlinarith [hR1, hR2]
    have hsimp : (2 * (j : ℝ) + 1) * (x ^ 4 / (4 * (1 - x))) = x ^ 3 / (4 * (1 - x)) := by
      have : (2 * (j : ℝ) + 1) * x ^ 4 = x ^ 3 := by
        calc (2 * (j : ℝ) + 1) * x ^ 4 = ((2 * (j : ℝ) + 1) * x) * x ^ 3 := by ring
          _ = x ^ 3 := by rw [h2jx, one_mul]
      rw [mul_div_assoc', this]
    have hle30 : x ^ 3 / (4 * (1 - x)) ≤ 1 / (30 * (a : ℝ) ^ 3) := by
      have h2j_ge : 2 * (a : ℝ) ≤ 2 * (j : ℝ) + 1 := by
        have : (a : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj.1; linarith
      have hx_le_a : x ≤ 1 / (2 * (a : ℝ)) := by
        dsimp [x]; exact one_div_le_one_div_of_le (by positivity) h2j_ge
      have hx3 : x ^ 3 ≤ 1 / (8 * (a : ℝ) ^ 3) := by
        calc x ^ 3 ≤ (1 / (2 * (a : ℝ))) ^ 3 := pow_le_pow_left₀ hx_pos.le hx_le_a 3
          _ = 1 / (8 * (a : ℝ) ^ 3) := by ring
      have hden : (15 : ℝ) / 4 ≤ 4 * (1 - x) := by linarith [hx_le]
      calc x ^ 3 / (4 * (1 - x)) ≤ (1 / (8 * (a : ℝ) ^ 3)) / ((15 : ℝ) / 4) :=
            div_le_div₀ (by positivity) hx3 (by norm_num) hden
        _ = 1 / (30 * (a : ℝ) ^ 3) := by ring
    exact htri.trans (hsimp.le.trans hle30)
  have hshift : |x ^ 2 / 6 - 1 / (6 * (2 * (jc : ℝ) + 1) ^ 2)| ≤ (W : ℝ) / (12 * (a : ℝ) ^ 3) := by
    have hA : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
    have hB : (0 : ℝ) < 2 * (jc : ℝ) + 1 := by positivity
    have hdiff_sq : x ^ 2 / 6 - 1 / (6 * (2 * (jc : ℝ) + 1) ^ 2) =
        (2 * ((jc : ℝ) - (j : ℝ)) * ((2 * (j : ℝ) + 1) + (2 * (jc : ℝ) + 1))) /
          (6 * (2 * (j : ℝ) + 1) ^ 2 * (2 * (jc : ℝ) + 1) ^ 2) := by
      dsimp [x]; field_simp [hA.ne', hB.ne']; ring
    rw [hdiff_sq, abs_div, abs_of_pos (by positivity)]
    have hnum : |2 * ((jc : ℝ) - (j : ℝ)) * ((2 * (j : ℝ) + 1) + (2 * (jc : ℝ) + 1))| ≤
        2 * (W : ℝ) * ((2 * (j : ℝ) + 1) + (2 * (jc : ℝ) + 1)) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by positivity : (0 : ℝ) < (2 * (j : ℝ) + 1) + (2 * (jc : ℝ) + 1)), abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist (by norm_num)) (by positivity)
    have hja : 2 * (a : ℝ) ≤ 2 * (j : ℝ) + 1 := by have : (a : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj.1; linarith
    have hjca : 2 * (a : ℝ) ≤ 2 * (jc : ℝ) + 1 := by have : (a : ℝ) ≤ (jc : ℝ) := Nat.cast_le.mpr hajc; linarith
    have hdom : 2 * (W : ℝ) * ((2 * (j : ℝ) + 1) + (2 * (jc : ℝ) + 1)) /
        (6 * (2 * (j : ℝ) + 1) ^ 2 * (2 * (jc : ℝ) + 1) ^ 2) ≤ (W : ℝ) / (12 * (a : ℝ) ^ 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (2 * (a : ℝ)) ^ 3 * ((2 * (j : ℝ) + 1) + (2 * (jc : ℝ) + 1)) ≤
          2 * (2 * (j : ℝ) + 1) ^ 2 * (2 * (jc : ℝ) + 1) ^ 2 := by
        have hAB1 : (2 * (a : ℝ)) ^ 3 * (2 * (j : ℝ) + 1) ≤ (2 * (j : ℝ) + 1) ^ 2 * (2 * (jc : ℝ) + 1) ^ 2 := by
          have : (2 * (a : ℝ)) ^ 3 ≤ (2 * (j : ℝ) + 1) * (2 * (jc : ℝ) + 1) ^ 2 := by
            have := mul_le_mul hja (pow_le_pow_left₀ (by positivity) hjca 2) (by positivity) (by positivity)
            linarith [show (2 * (a : ℝ)) * (2 * (a : ℝ)) ^ 2 = (2 * (a : ℝ)) ^ 3 by ring]
          nlinarith
        have hAB2 : (2 * (a : ℝ)) ^ 3 * (2 * (jc : ℝ) + 1) ≤ (2 * (j : ℝ) + 1) ^ 2 * (2 * (jc : ℝ) + 1) ^ 2 := by
          have : (2 * (a : ℝ)) ^ 3 ≤ (2 * (j : ℝ) + 1) ^ 2 * (2 * (jc : ℝ) + 1) := by
            have := mul_le_mul (pow_le_pow_left₀ (by positivity) hja 2) hjca (by positivity) (by positivity)
            linarith [show (2 * (a : ℝ)) ^ 2 * (2 * (a : ℝ)) = (2 * (a : ℝ)) ^ 3 by ring]
          nlinarith
        linarith
      nlinarith [show (0 : ℝ) ≤ (W : ℝ) by positivity]
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans hdom
  have hsplit : rhoBar C j - (1 - Real.log (((j : ℝ) + 1 / 2) / (C : ℝ)) + 1 / (6 * (2 * (jc : ℝ) + 1) ^ 2)) =
      (rhoBar C j - (1 - Real.log (((j : ℝ) + 1 / 2) / (C : ℝ)) + x ^ 2 / 6)) +
      (x ^ 2 / 6 - 1 / (6 * (2 * (jc : ℝ) + 1) ^ 2)) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith [hrem_em, hshift])

def rhoMidErrBoxEM (N₀ W D : ℕ) : IBox :=
  let n3 : ℤ := (N₀ : ℤ) * (N₀ : ℤ) * (N₀ : ℤ)
  let t1 := (IBox.ofRat (W : ℤ) (12 * n3)).add (IBox.ofRat 1 (30 * n3))
  let r := IBox.ofRat (2 * (W : ℤ)) (2 * (N₀ : ℤ) + 1)
  let den := (IBox.ofInt (D : ℤ)).mulFast ((IBox.ofInt 1).sub r)
  let t2 := (r.pow D).mulFast den.invPos
  t1.add t2

lemma mem_rhoMidErrBoxEM {N₀ W D : ℕ} (hN : 0 < N₀) (hD : 0 < D)
    (hrden : 0 < ((IBox.ofInt (D : ℤ)).mulFast ((IBox.ofInt 1).sub (IBox.ofRat (2 * (W : ℤ)) (2 * (N₀ : ℤ) + 1)))).lo) :
    (rhoMidErrBoxEM N₀ W D).mem
      ((W : ℝ) / (12 * (N₀ : ℝ) ^ 3) + 1 / (30 * (N₀ : ℝ) ^ 3) +
        ((W : ℝ) / ((N₀ : ℝ) + 1 / 2)) ^ D / ((D : ℝ) * (1 - (W : ℝ) / ((N₀ : ℝ) + 1 / 2)))) := by
  have hNpos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN
  have h1 : (IBox.ofRat (W : ℤ) (12 * ((N₀ : ℤ) * (N₀ : ℤ) * (N₀ : ℤ)))).mem ((W : ℝ) / (12 * (N₀ : ℝ) ^ 3)) := by
    have hm := IBox.mem_ofRat (W : ℤ) (by positivity : (0 : ℤ) < 12 * ((N₀ : ℤ) * (N₀ : ℤ) * (N₀ : ℤ)))
    convert hm using 1; push_cast; ring
  have h2 : (IBox.ofRat 1 (30 * ((N₀ : ℤ) * (N₀ : ℤ) * (N₀ : ℤ)))).mem (1 / (30 * (N₀ : ℝ) ^ 3)) := by
    have hm := IBox.mem_ofRat (1 : ℤ) (by positivity : (0 : ℤ) < 30 * ((N₀ : ℤ) * (N₀ : ℤ) * (N₀ : ℤ)))
    convert hm using 1; push_cast; ring
  have hr : (IBox.ofRat (2 * (W : ℤ)) (2 * (N₀ : ℤ) + 1)).mem ((W : ℝ) / ((N₀ : ℝ) + 1 / 2)) := by
    have hm := IBox.mem_ofRat (2 * (W : ℤ)) (by positivity : (0 : ℤ) < 2 * (N₀ : ℤ) + 1)
    convert hm using 1; push_cast; field_simp; ring
  have hden := IBox.mem_mulFast (by simpa using IBox.mem_ofInt (D : ℤ)) (IBox.mem_sub (by simpa using IBox.mem_ofInt 1) hr)
  have hinv := IBox.mem_invPos hden hrden
  have hpow := IBox.mem_pow hr D
  have ht2 := IBox.mem_mulFast hpow hinv
  unfold rhoMidErrBoxEM; dsimp only
  have hmul : (((W : ℝ) / ((N₀ : ℝ) + 1 / 2)) ^ D) * (((D : ℝ) * (1 - (W : ℝ) / ((N₀ : ℝ) + 1 / 2)))⁻¹) =
      ((W : ℝ) / ((N₀ : ℝ) + 1 / 2)) ^ D / ((D : ℝ) * (1 - (W : ℝ) / ((N₀ : ℝ) + 1 / 2))) := div_eq_mul_inv _ _
  rw [← hmul]
  exact IBox.mem_add (IBox.mem_add h1 h2) ht2

/-- Checker for a single cap-tail `W = 1400` raw-moment block `(a, b, jc, logLo, logHi, target)` on `[35265, 85000)`. -/
def checkPTailBlock (C mode a b jc : ℕ) (logLo logHi : ℤ) (target : List IBox) : Bool :=
  let W : ℕ := 1400
  let scale8 := IBox.ofRat (8 * 2742997 * 10000000000000000) (258046918656 * 212181325411832)
  let tc := IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)
  let wh := IBox.ofRat ((W : ℤ) * 2742997) 258046918656
  let A1 := (IBox.ofInt 1).add (tc.mulFast (IBox.ofRat 1 100))
  let B1 := wh.mulFast (IBox.ofRat 1 100)
  let A2 := (IBox.ofInt 1).add (tc.mulFast (IBox.ofRat 907 5))
  let B2 := wh.mulFast (IBox.ofRat 907 5)
  let D1 := A1.mulFast ((IBox.ofInt 1).sub (B1.mulFast A1.invPos))
  let D2 := A2.mulFast ((IBox.ofInt 1).sub (B2.mulFast A2.invPos))
  let geomOk := decide (a < b ∧ b ≤ 98264 ∧ jc ≤ 98264 ∧ jc ≤ a + 1400 ∧ b ≤ jc + 1401 ∧
    target.length = 36 ∧ 0 < A1.lo ∧ 0 < A2.lo ∧ 0 < D1.lo ∧ 0 < D2.lo ∧
    0 < (D1.mulFast D1).lo ∧ 0 < (D2.mulFast D2).lo ∧
    0 < ((IBox.ofInt 1).sub (B2.mulFast A2.invPos)).lo)
  let pProf := polyScaleBox (IBox.ofInt 8) (normWeightLtCPolyBox jc W 15)
  let eProf := (scale8.mulFast (profSqPolyErrBox jc W 15)).hi
  if mode == 0 then
    let computed := subBlockRawMoms a b jc W jc pProf eProf
    geomOk && decide (b ≤ C) &&
    (List.range 36).all (fun r =>
      let cb := computed.getD r (IBox.ofInt 0)
      let tb := target.getD r (IBox.ofInt 0)
      decide (tb.lo ≤ cb.lo ∧ cb.hi ≤ tb.hi))
  else if mode == 1 then
    let A := IBox.ofRat (2 * (jc : ℤ) + 1) (2 * (C : ℤ))
    let B := IBox.ofRat (W : ℤ) (C : ℤ)
    let r_a := IBox.ofRat (2 * (W : ℤ)) (2 * (a : ℤ) + 1)
    let rden_a := (IBox.ofInt 15).mulFast ((IBox.ofInt 1).sub r_a)
    let logA : IBox := ⟨logLo, logHi⟩
    let eLo := (⟨logLo, logLo⟩ : IBox).expTaylor20
    let eHi := (⟨logHi, logHi⟩ : IBox).expTaylor20
    let pRho0 := oneSubLogCoeffsBox A B logA 15
    let emShift := IBox.ofRat 1 (6 * (2 * (jc : ℤ) + 1) * (2 * (jc : ℤ) + 1))
    let pRho := match pRho0 with | [] => [] | c0 :: cs => (c0.add emShift) :: cs
    let eRho := (rhoMidErrBoxEM a W 15).hi
    let prod := polyProdTruncBox pRho pProf eRho eProf 15
    let computed := subBlockRawMoms a b jc W jc prod.1 prod.2
    let midOk := decide (C ≤ a ∧ b ≤ 2 * C ∧ a ≤ jc ∧ W < a ∧ 0 < A.lo ∧ 0 < rden_a.lo ∧
      0 ≤ logLo ∧ logLo ≤ logHi ∧ logHi ≤ iScale ∧
      eLo.hi * (2 * (C : ℤ)) ≤ (2 * (jc : ℤ) + 1) * iScale ∧
      (2 * (jc : ℤ) + 1) * iScale ≤ eHi.lo * (2 * (C : ℤ)))
    geomOk && midOk &&
    (List.range 36).all (fun r =>
      let cb := computed.getD r (IBox.ofInt 0)
      let tb := target.getD r (IBox.ofInt 0)
      decide (tb.lo ≤ cb.lo ∧ cb.hi ≤ tb.hi))
  else
    let A := IBox.ofRat ((jc : ℤ) + 1) (C : ℤ)
    let B := IBox.ofRat (W : ℤ) (C : ℤ)
    let r := IBox.ofRat (W : ℤ) ((jc : ℤ) + 1)
    let rden := (IBox.ofInt 15).mulFast ((IBox.ofInt 1).sub r)
    let logA : IBox := ⟨logLo, logHi⟩
    let eLo := (⟨logLo, logLo⟩ : IBox).expTaylor20
    let eHi := (⟨logHi, logHi⟩ : IBox).expTaylor20
    let pRho := oneSubLogCoeffsBox A B logA 15
    let eRho := ((r.pow 15).mulFast rden.invPos).hi
    let prod := polyProdTruncBox pRho pProf eRho eProf 15
    let computed := subBlockRawMoms a b jc W jc prod.1 prod.2
    let e1 := (IBox.ofInt 1).expTaylor20
    let hiOk := decide (2 * C ≤ a ∧ W < jc + 1 ∧ 0 < A.lo ∧ 0 < rden.lo ∧
      (b : ℤ) * iScale ≤ e1.lo * (C : ℤ) ∧
      0 ≤ logLo ∧ logLo ≤ logHi ∧ logHi ≤ iScale ∧
      eLo.hi * (C : ℤ) ≤ ((jc : ℤ) + 1) * iScale ∧
      ((jc : ℤ) + 1) * iScale ≤ eHi.lo * (C : ℤ))
    geomOk && hiOk &&
    (List.range 36).all (fun r =>
      let cb := computed.getD r (IBox.ofInt 0)
      let tb := target.getD r (IBox.ofInt 0)
      decide (tb.lo ≤ cb.lo ∧ cb.hi ≤ tb.hi))

/-- Soundness of `checkPTailBlock` for `f = normWeight C` (modes 0 and 1) or `f = normWeightLo C` (modes 0, 1, 2). -/
theorem mem_pTailBlock_of_check {C mode a b jc : ℕ} {logLo logHi : ℤ} {target : List IBox}
    (hC : 35265 ≤ C) (hok : checkPTailBlock C mode a b jc logLo logHi target = true)
    {f : ℕ → ℝ}
    (hf0 : mode = 0 → ∀ j ∈ Finset.Ico a b, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)
    (hf1 : mode = 1 → ∀ j ∈ Finset.Ico a b, f j = rhoBar C j * (((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2))
    (hf2 : mode ≠ 0 → mode ≠ 1 → ∀ j ∈ Finset.Ico a b, f j = rhoBarLo C j * (((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)) :
    a ≤ b ∧ jc ≤ 98264 ∧ jc ≤ a + 1400 ∧ b ≤ jc + 1401 ∧ target.length = 36 ∧
    ∀ r < 36, (target.getD r (IBox.ofInt 0)).mem
      (∑ j ∈ Finset.Ico a b, (8 * f j) * (((j : ℝ) - (jc : ℝ)) / 1400) ^ r) := by
  unfold checkPTailBlock at hok
  set scale8 := IBox.ofRat (8 * 2742997 * 10000000000000000) (258046918656 * 212181325411832)
  have hsc8 : scale8.mem (8 * ((trialMesh : ℝ) / (cNorm : ℝ))) := by
    have h1 := IBox.mem_ofRat (8 * 2742997 * 10000000000000000) (by decide : (0 : ℤ) < 258046918656 * 212181325411832)
    have heq : ((8 * 2742997 * 10000000000000000 : ℤ) : ℝ) / ((258046918656 * 212181325411832 : ℤ) : ℝ) =
        8 * ((trialMesh : ℝ) / (cNorm : ℝ)) := by unfold trialMesh cNorm; push_cast; ring
    rwa [heq] at h1
  have hB2_of : ∀ (hA2 : 0 < ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).lo)
      (homr2 : 0 < ((IBox.ofInt 1).sub (((IBox.ofRat ((1400 : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 907 5)).mulFast
        ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).invPos)).lo),
      ((907 / 5 : ℝ) * ((1400 : ℝ) * (trialMesh : ℝ))) < 1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ) := by
    intro hA2 homr2
    have hA2_r : (0 : ℝ) < 1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ) := by unfold trialCellMidpoint trialMesh; positivity
    have htc : (IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mem (trialCellMidpoint jc : ℝ) := by
      have h1 := IBox.mem_ofRat ((2 * (jc : ℤ) + 1) * 2742997) (by decide : (0 : ℤ) < 2 * 258046918656)
      have heq : (((2 * (jc : ℤ) + 1) * 2742997 : ℤ) : ℝ) / ((2 * 258046918656 : ℤ) : ℝ) = (trialCellMidpoint jc : ℝ) := by
        unfold trialCellMidpoint trialMesh; push_cast; ring
      rwa [heq] at h1
    have hwh : (IBox.ofRat ((1400 : ℤ) * 2742997) 258046918656).mem ((1400 : ℝ) * (trialMesh : ℝ)) := by
      have h1 := IBox.mem_ofRat ((1400 : ℤ) * 2742997) (by decide : (0 : ℤ) < 258046918656)
      have heq : (((1400 : ℤ) * 2742997 : ℤ) : ℝ) / ((258046918656 : ℤ) : ℝ) = (1400 : ℝ) * (trialMesh : ℝ) := by
        unfold trialMesh; push_cast; ring
      rwa [heq] at h1
    have h907 : (IBox.ofRat 907 5).mem (907 / 5 : ℝ) := by simpa using IBox.mem_ofRat 907 (by decide : (0 : ℤ) < 5)
    have hA2m : ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).mem
        (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ)) := by
      have h := IBox.mem_add (by simpa using IBox.mem_ofInt 1) (IBox.mem_mulFast htc h907); convert h using 1; ring
    have hB2m : ((IBox.ofRat ((1400 : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 907 5)).mem
        ((907 / 5 : ℝ) * ((1400 : ℝ) * (trialMesh : ℝ))) := by
      have h := IBox.mem_mulFast hwh h907; convert h using 1; ring
    have hom := IBox.mem_sub (by simpa using IBox.mem_ofInt 1) (IBox.mem_mulFast hB2m (IBox.mem_invPos hA2m hA2))
    have hpos : (0 : ℝ) < (((IBox.ofInt 1).sub (((IBox.ofRat ((1400 : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 907 5)).mulFast
        ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).invPos)).lo : ℝ) / (iScale : ℝ) :=
      div_pos (Int.cast_pos.mpr homr2) iScale_pos
    have hsub_pos : 0 < 1 - ((907 / 5 : ℝ) * ((1400 : ℝ) * (trialMesh : ℝ))) / (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ)) := by
      convert lt_of_lt_of_le hpos hom.1 using 1; ring
    exact (div_lt_one hA2_r).mp (sub_pos.mp hsub_pos)
  have hdist_of : ∀ (hjlo : jc ≤ a + 1400) (hjhi : b ≤ jc + 1401),
      ∀ j ∈ Finset.Ico a b, |(j : ℝ) - (jc : ℝ)| ≤ (1400 : ℝ) := by
    intro hjlo hjhi j hj; rw [Finset.mem_Ico] at hj; rw [abs_le]
    have h1 : (a : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj.1
    have h2 : (j : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ b)
    have h3 : (jc : ℝ) ≤ (a : ℝ) + 1400 := by exact_mod_cast hjlo
    have h4 : (b : ℝ) ≤ (jc : ℝ) + 1401 := by exact_mod_cast hjhi
    constructor <;> linarith
  by_cases hm0 : mode = 0
  · simp only [hm0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
    rcases hok with ⟨⟨hgeom_b, _⟩, hcmp⟩
    rcases of_decide_eq_true hgeom_b with ⟨hab, _, hjc98, hjlo, hjhi, htlen, hA1, hA2, hD1, hD2, hD1sq, hD2sq, homr2⟩
    refine ⟨le_of_lt hab, hjc98, hjlo, hjhi, htlen, fun r hr => ?_⟩
    have hB2_lt := hB2_of hA2 homr2
    have herr_mem := IBox.mem_mulFast hsc8 (mem_profSqPolyErrBox jc 1400 15 hA1 hA2 hD1 hD2 hD1sq hD2sq)
    have herr_nn : (0 : ℤ) ≤ (scale8.mulFast (profSqPolyErrBox jc 1400 15)).hi := by
      have hpnn : 0 ≤ profSqPolyErr jc 1400 15 :=
        (abs_nonneg _).trans (trialProfileValue_sq_poly_approx (by decide) hB2_lt (j := jc) (by simp))
      have h2 := (mul_nonneg (by have := trialMesh_pos; have := cNorm_pos; positivity) hpnn).trans herr_mem.2
      rw [le_div_iff₀ iScale_pos, zero_mul] at h2; exact_mod_cast h2
    have hrm := mem_subBlockRawMoms (le_of_lt hab) (by decide) (hdist_of hjlo hjhi)
      (PolyMem.scale (by simpa using IBox.mem_ofInt 8) (mem_normWeightLtCPolyBox jc 1400 15 hA1 hA2))
      herr_nn (fun j hj => by
        have hpsq := trialProfileValue_sq_poly_approx (by decide) hB2_lt (hdist_of hjlo hjhi j hj)
        have hfeq : 8 * f j - evalPoly (polyScale 8 (polyScale ((trialMesh : ℝ) / (cNorm : ℝ)) (profSqPoly jc 1400 15)))
              (((j : ℝ) - (jc : ℝ)) / 1400) =
            (8 * ((trialMesh : ℝ) / (cNorm : ℝ))) *
              ((trialProfileValue j : ℝ) ^ 2 - evalPoly (profSqPoly jc 1400 15) (((j : ℝ) - (jc : ℝ)) / 1400)) := by
          rw [hf0 hm0 j hj, evalPoly_polyScale, evalPoly_polyScale]; ring
        rw [hfeq, abs_mul, abs_of_pos (by have := trialMesh_pos; have := cNorm_pos; positivity)]
        exact (mul_le_mul_of_nonneg_left hpsq (by have := trialMesh_pos; have := cNorm_pos; positivity)).trans herr_mem.2) r hr
    have hok_r := of_decide_eq_true (List.all_eq_true.mp hcmp r (List.mem_range.mpr hr))
    exact ⟨(div_le_div_of_nonneg_right (Int.cast_le.mpr hok_r.1) iScale_pos.le).trans hrm.1,
      hrm.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hok_r.2) iScale_pos.le)⟩
  · have hm0b : (mode == 0) = false := beq_false_of_ne hm0
    by_cases hm1 : mode = 1
    · simp only [hm0b, hm1, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
      rcases hok with ⟨⟨hgeom_b, hmid_b⟩, hcmp⟩
      rcases of_decide_eq_true hgeom_b with ⟨hab, _, hjc98, hjlo, hjhi, htlen, hA1, hA2, hD1, hD2, hD1sq, hD2sq, homr2⟩
      rcases of_decide_eq_true hmid_b with ⟨haC, hb2C, hajc, hWa, hApos, hrden_a, hllo_nn, hllo_le, hlhi_sm, heLo_le, heHi_ge⟩
      refine ⟨le_of_lt hab, hjc98, hjlo, hjhi, htlen, fun r hr => ?_⟩
      have hB2_lt := hB2_of hA2 homr2
      have hC_pos : 0 < C := by omega
      have ha_pos : 0 < a := by omega
      have hAr_pos : (0 : ℝ) < ((jc : ℝ) + 1 / 2) / (C : ℝ) := by positivity
      have hA_mem : (IBox.ofRat (2 * (jc : ℤ) + 1) (2 * (C : ℤ))).mem (((jc : ℝ) + 1 / 2) / (C : ℝ)) := by
        have hm := IBox.mem_ofRat (2 * (jc : ℤ) + 1) (by positivity : (0 : ℤ) < 2 * (C : ℤ))
        convert hm using 1; push_cast; field_simp; ring
      have hB_mem : (IBox.ofRat (1400 : ℤ) (C : ℤ)).mem ((1400 : ℝ) / (C : ℝ)) := by
        have hm := IBox.mem_ofRat (1400 : ℤ) (by positivity : (0 : ℤ) < (C : ℤ))
        convert hm using 1
      have hlogA_mem : (⟨logLo, logHi⟩ : IBox).mem (Real.log (((jc : ℝ) + 1 / 2) / (C : ℝ))) := by
        refine IBox.mem_log_of_expTaylor20 hAr_pos hllo_nn (hllo_le.trans hlhi_sm) (hllo_nn.trans hllo_le) hlhi_sm ?_ ?_
        · have h1 : (((⟨logLo, logLo⟩ : IBox).expTaylor20).hi : ℝ) * (2 * (C : ℝ)) ≤ (2 * (jc : ℝ) + 1) * (iScale : ℝ) := by exact_mod_cast heLo_le
          have hC2 : (0 : ℝ) < 2 * (C : ℝ) := by positivity
          rw [div_le_iff₀ iScale_pos]
          have h2 : (2 * (jc : ℝ) + 1) / (2 * (C : ℝ)) = ((jc : ℝ) + 1 / 2) / (C : ℝ) := by field_simp; ring
          rw [← h2, div_mul_eq_mul_div, le_div_iff₀ hC2]; linarith
        · have h1 : (2 * (jc : ℝ) + 1) * (iScale : ℝ) ≤ (((⟨logHi, logHi⟩ : IBox).expTaylor20).lo : ℝ) * (2 * (C : ℝ)) := by exact_mod_cast heHi_ge
          have hC2 : (0 : ℝ) < 2 * (C : ℝ) := by positivity
          rw [le_div_iff₀ iScale_pos]
          have h2 : (2 * (jc : ℝ) + 1) / (2 * (C : ℝ)) = ((jc : ℝ) + 1 / 2) / (C : ℝ) := by field_simp; ring
          rw [← h2, div_mul_eq_mul_div, div_le_iff₀ hC2]; linarith
      have hpRho0_pm := PolyMem_oneSubLogCoeffsBox hA_mem hB_mem hlogA_mem hApos 15
      have hem_mem : (IBox.ofRat 1 (6 * (2 * (jc : ℤ) + 1) * (2 * (jc : ℤ) + 1))).mem
          (1 / (6 * (2 * (jc : ℝ) + 1) ^ 2)) := by
        have hm := IBox.mem_ofRat 1 (by positivity : (0 : ℤ) < 6 * (2 * (jc : ℤ) + 1) * (2 * (jc : ℤ) + 1))
        convert hm using 1; push_cast; ring
      let pRhoReal := match oneSubLogCoeffs (((jc : ℝ) + 1 / 2) / (C : ℝ)) ((1400 : ℝ) / (C : ℝ)) 15 with
        | [] => [] | c0 :: cs => (c0 + 1 / (6 * (2 * (jc : ℝ) + 1) ^ 2)) :: cs
      have hpRho_pm : PolyMem
          (match oneSubLogCoeffsBox (IBox.ofRat (2 * (jc : ℤ) + 1) (2 * (C : ℤ))) (IBox.ofRat 1400 (C : ℤ)) ⟨logLo, logHi⟩ 15 with
            | [] => [] | c0 :: cs => (c0.add (IBox.ofRat 1 (6 * (2 * (jc : ℤ) + 1) * (2 * (jc : ℤ) + 1)))) :: cs)
          pRhoReal := by
        cases hbox : oneSubLogCoeffsBox (IBox.ofRat (2 * (jc : ℤ) + 1) (2 * (C : ℤ))) (IBox.ofRat 1400 (C : ℤ)) ⟨logLo, logHi⟩ 15 with
        | nil =>
          have hlen := hpRho0_pm.1; rw [hbox] at hlen; simp [oneSubLogCoeffs] at hlen
        | cons b0 bs =>
          cases hrl : oneSubLogCoeffs (((jc : ℝ) + 1 / 2) / (C : ℝ)) ((1400 : ℝ) / (C : ℝ)) 15 with
          | nil => simp [oneSubLogCoeffs] at hrl
          | cons r0 rs =>
            dsimp [pRhoReal]; rw [hrl]
            refine ⟨by have := hpRho0_pm.1; rw [hbox, hrl] at this; simpa using this, fun i hi => ?_⟩
            cases i with
            | zero =>
              have h0 := hpRho0_pm.2 0 (by rw [hbox]; simp)
              rw [hbox, hrl] at h0; exact IBox.mem_add h0 hem_mem
            | succ k =>
              have hk := hpRho0_pm.2 (k + 1) (by rw [hbox]; simpa using hi)
              rw [hbox, hrl] at hk; exact hk
      have hpProf_pm := PolyMem.scale (by simpa using IBox.mem_ofInt 8) (mem_normWeightLtCPolyBox jc 1400 15 hA1 hA2)
      have herrProf_mem := IBox.mem_mulFast hsc8 (mem_profSqPolyErrBox jc 1400 15 hA1 hA2 hD1 hD2 hD1sq hD2sq)
      have herrProf_nn : (0 : ℤ) ≤ (scale8.mulFast (profSqPolyErrBox jc 1400 15)).hi := by
        have hpnn : 0 ≤ profSqPolyErr jc 1400 15 :=
          (abs_nonneg _).trans (trialProfileValue_sq_poly_approx (by decide) hB2_lt (j := jc) (by simp))
        have h2 := (mul_nonneg (by have := trialMesh_pos; have := cNorm_pos; positivity) hpnn).trans herrProf_mem.2
        rw [le_div_iff₀ iScale_pos, zero_mul] at h2; exact_mod_cast h2
      have herrRho_mem := mem_rhoMidErrBoxEM ha_pos (by decide : 0 < 15) hrden_a
      have hW_lt_a : (1400 : ℝ) < (a : ℝ) + 1 / 2 := by
        have : (1400 : ℝ) < (a : ℝ) := Nat.cast_lt.mpr hWa; linarith
      have hW_lt_jc : (1400 : ℝ) < (jc : ℝ) + 1 / 2 := by
        have : (a : ℝ) ≤ (jc : ℝ) := Nat.cast_le.mpr hajc; linarith
      have hmono_r : (1400 : ℝ) / ((jc : ℝ) + 1 / 2) ≤ (1400 : ℝ) / ((a : ℝ) + 1 / 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by have : (a : ℝ) ≤ (jc : ℝ) := Nat.cast_le.mpr hajc; linarith)
      have hr_a_lt1 : (1400 : ℝ) / ((a : ℝ) + 1 / 2) < 1 := (div_lt_one (by positivity)).mpr hW_lt_a
      have herrRho_le : ∀ j ∈ Finset.Ico a b,
          |rhoBar C j - evalPoly pRhoReal (((j : ℝ) - (jc : ℝ)) / 1400)| ≤ ((rhoMidErrBoxEM a 1400 15).hi : ℝ) / (iScale : ℝ) := by
        intro j hj
        have hpeq : evalPoly pRhoReal (((j : ℝ) - (jc : ℝ)) / 1400) =
            evalPoly (oneSubLogCoeffs (((jc : ℝ) + 1 / 2) / (C : ℝ)) ((1400 : ℝ) / (C : ℝ)) 15) (((j : ℝ) - (jc : ℝ)) / 1400) +
              1 / (6 * (2 * (jc : ℝ) + 1) ^ 2) := by
          dsimp [pRhoReal]
          cases hrl : oneSubLogCoeffs (((jc : ℝ) + 1 / 2) / (C : ℝ)) ((1400 : ℝ) / (C : ℝ)) 15 with
          | nil => simp [oneSubLogCoeffs] at hrl
          | cons r0 rs => simp [evalPoly_cons]; ring
        rw [hpeq]
        have ha10 : 10 ≤ a := by omega
        have hem := rhoBar_one_two_em_bound hC_pos (by decide : 0 < 1400) haC hb2C ha10 hajc hj (hdist_of hjlo hjhi j hj)
        have hB_lt_A : |(1400 : ℝ) / (C : ℝ)| < ((jc : ℝ) + 1 / 2) / (C : ℝ) := by
          rw [abs_of_pos (by positivity)]; exact div_lt_div_of_pos_right hW_lt_jc (by positivity)
        have hu1 : |((j : ℝ) - (jc : ℝ)) / 1400| ≤ 1 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1400), div_le_one (by norm_num)]; exact hdist_of hjlo hjhi j hj
        have hlog := one_sub_log_taylor_bound hAr_pos hB_lt_A hu1 (by decide : 1 ≤ 15)
        rw [abs_of_pos (by positivity : (0 : ℝ) < (1400 : ℝ) / (C : ℝ)),
          ← evalPoly_oneSubLogCoeffs _ _ _ (by decide : 1 ≤ 15)] at hlog
        have harg : ((jc : ℝ) + 1 / 2) / (C : ℝ) + (1400 : ℝ) / (C : ℝ) * (((j : ℝ) - (jc : ℝ)) / 1400) =
            ((j : ℝ) + 1 / 2) / (C : ℝ) := by field_simp; ring
        have hrat : ((1400 : ℝ) / (C : ℝ)) / (((jc : ℝ) + 1 / 2) / (C : ℝ)) = (1400 : ℝ) / ((jc : ℝ) + 1 / 2) := by
          field_simp
        rw [harg, hrat] at hlog
        have h2 : ((1400 : ℝ) / ((jc : ℝ) + 1 / 2)) ^ 15 / ((15 : ℝ) * (1 - (1400 : ℝ) / ((jc : ℝ) + 1 / 2))) ≤
            ((1400 : ℝ) / ((a : ℝ) + 1 / 2)) ^ 15 / ((15 : ℝ) * (1 - (1400 : ℝ) / ((a : ℝ) + 1 / 2))) := by
          refine div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hmono_r 15) (by nlinarith) (by nlinarith)
        have htri : rhoBar C j - (evalPoly (oneSubLogCoeffs (((jc : ℝ) + 1 / 2) / (C : ℝ)) ((1400 : ℝ) / (C : ℝ)) 15)
              (((j : ℝ) - (jc : ℝ)) / 1400) + 1 / (6 * (2 * (jc : ℝ) + 1) ^ 2)) =
            (rhoBar C j - (1 - Real.log (((j : ℝ) + 1 / 2) / (C : ℝ)) + 1 / (6 * (2 * (jc : ℝ) + 1) ^ 2))) +
            ((1 - Real.log (((j : ℝ) + 1 / 2) / (C : ℝ))) -
              evalPoly (oneSubLogCoeffs (((jc : ℝ) + 1 / 2) / (C : ℝ)) ((1400 : ℝ) / (C : ℝ)) 15) (((j : ℝ) - (jc : ℝ)) / 1400)) := by ring
        rw [htri]
        exact ((abs_add_le _ _).trans (add_le_add hem (hlog.trans h2))).trans herrRho_mem.2
      have herrRho_nn : (0 : ℤ) ≤ (rhoMidErrBoxEM a 1400 15).hi := by
        have h2 := (abs_nonneg _).trans (herrRho_le a (Finset.mem_Ico.mpr ⟨le_rfl, hab⟩))
        rw [le_div_iff₀ iScale_pos, zero_mul] at h2; exact_mod_cast h2
      have hprod_res := fun j (hj : j ∈ Finset.Ico a b) =>
        mem_polyProdTruncBox hpRho_pm hpProf_pm herrRho_nn herrProf_nn
          (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1400), div_le_one (by norm_num)]; exact hdist_of hjlo hjhi j hj)
          (herrRho_le j hj)
          (by
            have hpsq := trialProfileValue_sq_poly_approx (by decide) hB2_lt (hdist_of hjlo hjhi j hj)
            have hfeq : (8 * (((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)) -
                  evalPoly (polyScale 8 (polyScale ((trialMesh : ℝ) / (cNorm : ℝ)) (profSqPoly jc 1400 15)))
                    (((j : ℝ) - (jc : ℝ)) / 1400) =
                (8 * ((trialMesh : ℝ) / (cNorm : ℝ))) *
                  ((trialProfileValue j : ℝ) ^ 2 - evalPoly (profSqPoly jc 1400 15) (((j : ℝ) - (jc : ℝ)) / 1400)) := by
              rw [evalPoly_polyScale, evalPoly_polyScale]; ring
            rw [hfeq, abs_mul, abs_of_pos (by have := trialMesh_pos; have := cNorm_pos; positivity)]
            exact (mul_le_mul_of_nonneg_left hpsq (by have := trialMesh_pos; have := cNorm_pos; positivity)).trans herrProf_mem.2)
          15
      have hprod_pm := (hprod_res a (Finset.mem_Ico.mpr ⟨le_rfl, hab⟩)).1
      have hprod_err_nn : (0 : ℤ) ≤ (polyProdTruncBox
            (match oneSubLogCoeffsBox (IBox.ofRat (2 * (jc : ℤ) + 1) (2 * (C : ℤ))) (IBox.ofRat 1400 (C : ℤ)) ⟨logLo, logHi⟩ 15 with
              | [] => [] | c0 :: cs => (c0.add (IBox.ofRat 1 (6 * (2 * (jc : ℤ) + 1) * (2 * (jc : ℤ) + 1)))) :: cs)
            (polyScaleBox (IBox.ofInt 8) (normWeightLtCPolyBox jc 1400 15))
            (rhoMidErrBoxEM a 1400 15).hi (scale8.mulFast (profSqPolyErrBox jc 1400 15)).hi 15).2 := by
        have h2 := (abs_nonneg _).trans (hprod_res a (Finset.mem_Ico.mpr ⟨le_rfl, hab⟩)).2
        rw [le_div_iff₀ iScale_pos, zero_mul] at h2; exact_mod_cast h2
      have hrm := mem_subBlockRawMoms (le_of_lt hab) (by decide) (hdist_of hjlo hjhi) hprod_pm hprod_err_nn
        (fun j hj => by
          have h := (hprod_res j hj).2
          have hfeq : 8 * f j = rhoBar C j * (8 * (((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)) := by
            rw [hf1 hm1 j hj]; ring
          rwa [← hfeq] at h) r hr
      have hok_r := of_decide_eq_true (List.all_eq_true.mp hcmp r (List.mem_range.mpr hr))
      exact ⟨(div_le_div_of_nonneg_right (Int.cast_le.mpr hok_r.1) iScale_pos.le).trans hrm.1,
        hrm.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hok_r.2) iScale_pos.le)⟩
    · have hm1b : (mode == 1) = false := beq_false_of_ne hm1
      simp only [hm0b, hm1b, ↓reduceIte, Bool.and_eq_true] at hok
      rcases hok with ⟨⟨hgeom_b, hhi_b⟩, hcmp⟩
      rcases of_decide_eq_true hgeom_b with ⟨hab, _, hjc98, hjlo, hjhi, htlen, hA1, hA2, hD1, hD2, hD1sq, hD2sq, homr2⟩
      rcases of_decide_eq_true hhi_b with ⟨ha2C, hWjc, hApos, hrden, hb_le_e, hllo_nn, hllo_le, hlhi_sm, heLo_le, heHi_ge⟩
      refine ⟨le_of_lt hab, hjc98, hjlo, hjhi, htlen, fun r hr => ?_⟩
      have hB2_lt := hB2_of hA2 homr2
      have hC_pos : 0 < C := by omega
      have hAr_pos : (0 : ℝ) < ((jc : ℝ) + 1) / (C : ℝ) := by positivity
      have hA_mem : (IBox.ofRat ((jc : ℤ) + 1) (C : ℤ)).mem (((jc : ℝ) + 1) / (C : ℝ)) := by
        have hm := IBox.mem_ofRat ((jc : ℤ) + 1) (by positivity : (0 : ℤ) < (C : ℤ))
        convert hm using 1; push_cast; rfl
      have hB_mem : (IBox.ofRat (1400 : ℤ) (C : ℤ)).mem ((1400 : ℝ) / (C : ℝ)) := by
        have hm := IBox.mem_ofRat (1400 : ℤ) (by positivity : (0 : ℤ) < (C : ℤ))
        convert hm using 1
      have hlogA_mem : (⟨logLo, logHi⟩ : IBox).mem (Real.log (((jc : ℝ) + 1) / (C : ℝ))) := by
        refine IBox.mem_log_of_expTaylor20 hAr_pos hllo_nn (hllo_le.trans hlhi_sm) (hllo_nn.trans hllo_le) hlhi_sm ?_ ?_
        · have h1 : (((⟨logLo, logLo⟩ : IBox).expTaylor20).hi : ℝ) * (C : ℝ) ≤ ((jc : ℝ) + 1) * (iScale : ℝ) := by exact_mod_cast heLo_le
          rw [div_le_iff₀ iScale_pos, div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < (C : ℝ))]; linarith
        · have h1 : ((jc : ℝ) + 1) * (iScale : ℝ) ≤ (((⟨logHi, logHi⟩ : IBox).expTaylor20).lo : ℝ) * (C : ℝ) := by exact_mod_cast heHi_ge
          rw [le_div_iff₀ iScale_pos, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (C : ℝ))]; linarith
      have hlog_le : Real.log ((b : ℝ) / (C : ℝ)) ≤ 1 := by
        have he1 := IBox.mem_expTaylor20 (by simpa using IBox.mem_ofInt 1) (by norm_num) (by norm_num)
        have h1 : (b : ℝ) * (iScale : ℝ) ≤ (((IBox.ofInt 1).expTaylor20).lo : ℝ) * (C : ℝ) := by exact_mod_cast hb_le_e
        have hbc : (b : ℝ) / (C : ℝ) ≤ Real.exp 1 := by
          calc (b : ℝ) / (C : ℝ) ≤ (((IBox.ofInt 1).expTaylor20).lo : ℝ) / (iScale : ℝ) := by
                rw [div_le_div_iff₀ (by positivity) iScale_pos]; linarith
            _ ≤ Real.exp 1 := he1.1
        have hbp : (0 : ℝ) < (b : ℝ) / (C : ℝ) := by
          have : 0 < b := by omega
          positivity
        calc Real.log ((b : ℝ) / (C : ℝ)) ≤ Real.log (Real.exp 1) := Real.log_le_log hbp hbc
          _ = 1 := Real.log_exp 1
      have hpRho_pm := PolyMem_oneSubLogCoeffsBox hA_mem hB_mem hlogA_mem hApos 15
      have hpProf_pm := PolyMem.scale (by simpa using IBox.mem_ofInt 8) (mem_normWeightLtCPolyBox jc 1400 15 hA1 hA2)
      have herrProf_mem := IBox.mem_mulFast hsc8 (mem_profSqPolyErrBox jc 1400 15 hA1 hA2 hD1 hD2 hD1sq hD2sq)
      have herrProf_nn : (0 : ℤ) ≤ (scale8.mulFast (profSqPolyErrBox jc 1400 15)).hi := by
        have hpnn : 0 ≤ profSqPolyErr jc 1400 15 :=
          (abs_nonneg _).trans (trialProfileValue_sq_poly_approx (by decide) hB2_lt (j := jc) (by simp))
        have h2 := (mul_nonneg (by have := trialMesh_pos; have := cNorm_pos; positivity) hpnn).trans herrProf_mem.2
        rw [le_div_iff₀ iScale_pos, zero_mul] at h2; exact_mod_cast h2
      have hr_mem : (IBox.ofRat (1400 : ℤ) ((jc : ℤ) + 1)).mem ((1400 : ℝ) / ((jc : ℝ) + 1)) := by
        have hm := IBox.mem_ofRat (1400 : ℤ) (by positivity : (0 : ℤ) < (jc : ℤ) + 1)
        convert hm using 1; push_cast; rfl
      have hrden_mem : ((IBox.ofInt 15).mulFast ((IBox.ofInt 1).sub (IBox.ofRat (1400 : ℤ) ((jc : ℤ) + 1)))).mem
          ((15 : ℝ) * (1 - (1400 : ℝ) / ((jc : ℝ) + 1))) :=
        IBox.mem_mulFast (by simpa using IBox.mem_ofInt 15) (IBox.mem_sub (by simpa using IBox.mem_ofInt 1) hr_mem)
      have herrRho_mem : (((IBox.ofRat (1400 : ℤ) ((jc : ℤ) + 1)).pow 15).mulFast
            ((IBox.ofInt 15).mulFast ((IBox.ofInt 1).sub (IBox.ofRat (1400 : ℤ) ((jc : ℤ) + 1)))).invPos).mem
          (((1400 : ℝ) / ((jc : ℝ) + 1)) ^ 15 / ((15 : ℝ) * (1 - (1400 : ℝ) / ((jc : ℝ) + 1)))) := by
        rw [div_eq_mul_inv]
        exact IBox.mem_mulFast (IBox.mem_pow hr_mem 15) (IBox.mem_invPos hrden_mem hrden)
      have hW_lt_jc1 : (1400 : ℝ) < (jc : ℝ) + 1 := by exact_mod_cast hWjc
      have herrRho_le : ∀ j ∈ Finset.Ico a b,
          |rhoBarLo C j - evalPoly (oneSubLogCoeffs (((jc : ℝ) + 1) / (C : ℝ)) ((1400 : ℝ) / (C : ℝ)) 15)
            (((j : ℝ) - (jc : ℝ)) / 1400)| ≤
          ((((IBox.ofRat (1400 : ℤ) ((jc : ℤ) + 1)).pow 15).mulFast
            ((IBox.ofInt 15).mulFast ((IBox.ofInt 1).sub (IBox.ofRat (1400 : ℤ) ((jc : ℤ) + 1)))).invPos).hi : ℝ) / (iScale : ℝ) :=
        fun j hj => (rhoBarLo_ge_2C_poly_approx hC_pos (by decide) (by decide) ha2C hlog_le hW_lt_jc1 hj
          (hdist_of hjlo hjhi j hj)).trans herrRho_mem.2
      have herrRho_nn : (0 : ℤ) ≤ (((IBox.ofRat (1400 : ℤ) ((jc : ℤ) + 1)).pow 15).mulFast
            ((IBox.ofInt 15).mulFast ((IBox.ofInt 1).sub (IBox.ofRat (1400 : ℤ) ((jc : ℤ) + 1)))).invPos).hi := by
        have h2 := (abs_nonneg _).trans (herrRho_le a (Finset.mem_Ico.mpr ⟨le_rfl, hab⟩))
        rw [le_div_iff₀ iScale_pos, zero_mul] at h2; exact_mod_cast h2
      have hprod_res := fun j (hj : j ∈ Finset.Ico a b) =>
        mem_polyProdTruncBox hpRho_pm hpProf_pm herrRho_nn herrProf_nn
          (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1400), div_le_one (by norm_num)]; exact hdist_of hjlo hjhi j hj)
          (herrRho_le j hj)
          (by
            have hpsq := trialProfileValue_sq_poly_approx (by decide) hB2_lt (hdist_of hjlo hjhi j hj)
            have hfeq : (8 * (((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)) -
                  evalPoly (polyScale 8 (polyScale ((trialMesh : ℝ) / (cNorm : ℝ)) (profSqPoly jc 1400 15)))
                    (((j : ℝ) - (jc : ℝ)) / 1400) =
                (8 * ((trialMesh : ℝ) / (cNorm : ℝ))) *
                  ((trialProfileValue j : ℝ) ^ 2 - evalPoly (profSqPoly jc 1400 15) (((j : ℝ) - (jc : ℝ)) / 1400)) := by
              rw [evalPoly_polyScale, evalPoly_polyScale]; ring
            rw [hfeq, abs_mul, abs_of_pos (by have := trialMesh_pos; have := cNorm_pos; positivity)]
            exact (mul_le_mul_of_nonneg_left hpsq (by have := trialMesh_pos; have := cNorm_pos; positivity)).trans herrProf_mem.2)
          15
      have hprod_pm := (hprod_res a (Finset.mem_Ico.mpr ⟨le_rfl, hab⟩)).1
      have hprod_err_nn : (0 : ℤ) ≤ (polyProdTruncBox (oneSubLogCoeffsBox (IBox.ofRat ((jc : ℤ) + 1) (C : ℤ))
            (IBox.ofRat (1400 : ℤ) (C : ℤ)) ⟨logLo, logHi⟩ 15)
            (polyScaleBox (IBox.ofInt 8) (normWeightLtCPolyBox jc 1400 15))
            (((IBox.ofRat (1400 : ℤ) ((jc : ℤ) + 1)).pow 15).mulFast
              ((IBox.ofInt 15).mulFast ((IBox.ofInt 1).sub (IBox.ofRat (1400 : ℤ) ((jc : ℤ) + 1)))).invPos).hi
            (scale8.mulFast (profSqPolyErrBox jc 1400 15)).hi 15).2 := by
        have h2 := (abs_nonneg _).trans (hprod_res a (Finset.mem_Ico.mpr ⟨le_rfl, hab⟩)).2
        rw [le_div_iff₀ iScale_pos, zero_mul] at h2; exact_mod_cast h2
      have hrm := mem_subBlockRawMoms (le_of_lt hab) (by decide) (hdist_of hjlo hjhi) hprod_pm hprod_err_nn
        (fun j hj => by
          have h := (hprod_res j hj).2
          have hfeq : 8 * f j = rhoBarLo C j * (8 * (((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)) := by
            rw [hf2 hm0 hm1 j hj]; ring
          rwa [← hfeq] at h) r hr
      have hok_r := of_decide_eq_true (List.all_eq_true.mp hcmp r (List.mem_range.mpr hr))
      exact ⟨(div_le_div_of_nonneg_right (Int.cast_le.mpr hok_r.1) iScale_pos.le).trans hrm.1,
        hrm.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hok_r.2) iScale_pos.le)⟩

/-! ### Mid1, Mid2, Hi, and Alias `IBox` evaluators -/

lemma foldl_ibox_add_mem {α : Type*} (L : List α) (f : α → IBox) (g : α → ℝ)
    (h : ∀ x ∈ L, (f x).mem (g x)) (init : IBox) (x0 : ℝ) (h0 : init.mem x0) :
    (L.foldl (fun acc x => acc.add (f x)) init).mem (x0 + (L.map g).sum) := by
  induction L generalizing init x0 with
  | nil => simpa using h0
  | cons a t ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have h1 := ih (fun x hx => h x (by simp [hx])) (init.add (f a)) (x0 + g a) (IBox.mem_add h0 (h a (by simp)))
      rwa [add_assoc] at h1

lemma foldl_ibox_mul_mem {α : Type*} (L : List α) (f : α → IBox) (g : α → ℝ)
    (h : ∀ x ∈ L, (f x).mem (g x)) (init : IBox) (x0 : ℝ) (h0 : init.mem x0) :
    (L.foldl (fun acc x => acc.mulFast (f x)) init).mem (x0 * (L.map g).prod) := by
  induction L generalizing init x0 with
  | nil => simpa using h0
  | cons a t ih =>
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      have h1 := ih (fun x hx => h x (by simp [hx])) (init.mulFast (f a)) (x0 * g a) (IBox.mem_mulFast h0 (h a (by simp)))
      rwa [mul_assoc] at h1

lemma sum_finRange_11_real (g : Fin 11 → ℝ) :
    ((List.finRange 11).map g).sum = ∑ s : Fin 11, g s := by
  rw [← Finset.sum_toList]
  have hperm : (Finset.univ : Finset (Fin 11)).toList.Perm (List.finRange 11) := by
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange 11)]
    intro x; simp
  exact (hperm.symm.map g).sum_eq

lemma sum_finRange_11_complex (g : Fin 11 → ℂ) :
    ((List.finRange 11).map g).sum = ∑ s : Fin 11, g s := by
  rw [← Finset.sum_toList]
  have hperm : (Finset.univ : Finset (Fin 11)).toList.Perm (List.finRange 11) := by
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange 11)]
    intro x; simp
  exact (hperm.symm.map g).sum_eq

/-- Upper-bound `IBox` for `‖jFreqTerm (2 * jH) (7 / 20000) N_tr f W m‖` given `rBd32`
(enclosing `R_bd s₁ s₂ / 10^32`) and `pe8` enclosing `shellGenPolyN N_tr (8 * f) e z_m`. -/

private lemma list_sum_set_add : ∀ (L : List ℕ) (i : ℕ) (hi : i < L.length) (e : ℕ),
    (L.set i (L.get ⟨i, hi⟩ + e)).sum = L.sum + e
  | [], _, hi, _ => by simp at hi
  | x :: xs, 0, hi, e => by
      have h : (x :: xs).set 0 ((x :: xs).get ⟨0, hi⟩ + e) = (x + e) :: xs := rfl
      rw [h, List.sum_cons, List.sum_cons]; omega
  | x :: xs, i + 1, hi, e => by
      have hi' : i < xs.length := by simp at hi; omega
      have h : (x :: xs).set (i + 1) ((x :: xs).get ⟨i + 1, hi⟩ + e) =
          x :: xs.set i (xs.get ⟨i, hi'⟩ + e) := rfl
      rw [h, List.sum_cons, List.sum_cons, list_sum_set_add xs i hi' e]; omega

private lemma list_mem_le_sum : ∀ {L : List ℕ} {e : ℕ}, e ∈ L → e ≤ L.sum
  | [], _, h => by cases h
  | x :: xs, e, h => by
      simp only [List.mem_cons] at h
      rw [List.sum_cons]
      rcases h with rfl | h
      · omega
      · have := list_mem_le_sum h; omega

private lemma mem_expandFromNat_bounds (d : ℕ) :
    ∀ (L blocks : List ℕ) (p : ℕ × List ℕ),
      p ∈ expandFromNat d blocks L →
      p.2.length ≤ blocks.length + L.length ∧ p.2.sum = blocks.sum + L.sum
  | [], blocks, p, hp => by
      simp only [expandFromNat, List.mem_singleton] at hp
      rw [hp]; simp
  | e :: rest, blocks, p, hp => by
      simp only [expandFromNat, List.mem_append] at hp
      rcases hp with h1 | h2
      · split_ifs at h1 with hlt
        · rw [List.mem_map] at h1
          rcases h1 with ⟨q, hq, rfl⟩
          have ih := mem_expandFromNat_bounds d rest (e :: blocks) q hq
          simp only [List.length_cons, List.sum_cons] at ih ⊢
          omega
        · simp at h1
      · rw [List.mem_flatMap] at h2
        rcases h2 with ⟨idx, _, hq⟩
        have ih := mem_expandFromNat_bounds d rest (blocks.set idx.val (blocks.get idx + e)) p hq
        have hlen : (blocks.set idx.val (blocks.get idx + e)).length = blocks.length := List.length_set
        have hsum : (blocks.set idx.val (blocks.get idx + e)).sum = blocks.sum + e :=
          list_sum_set_add blocks idx.val idx.isLt e
        simp only [List.length_cons, List.sum_cons]
        omega

private lemma mem_insertNatTuple_snd (c : ℕ) (B : List ℕ) :
    ∀ (L : List (ℕ × List ℕ)) (p : ℕ × List ℕ),
      p ∈ insertNatTuple c B L → p.2 = B ∨ ∃ q ∈ L, p.2 = q.2
  | [], p, hp => by
      simp only [insertNatTuple, List.mem_singleton] at hp
      left; rw [hp]
  | (c', B') :: tail, p, hp => by
      unfold insertNatTuple at hp
      split_ifs at hp with hbeq
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · right; exact ⟨(c', B'), by simp, rfl⟩
        · right; exact ⟨p, List.mem_cons_of_mem _ hp, rfl⟩
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · right; exact ⟨(c', B'), by simp, rfl⟩
        · rcases mem_insertNatTuple_snd c B tail p hp with hB | ⟨q, hq, hqeq⟩
          · left; exact hB
          · right; exact ⟨q, List.mem_cons_of_mem _ hq, hqeq⟩

private lemma mem_mergeNatTuples_perm :
    ∀ (L : List (ℕ × List ℕ)) (p : ℕ × List ℕ),
      p ∈ mergeNatTuples L → ∃ q ∈ L, p.2.Perm q.2
  | [], p, hp => by simp [mergeNatTuples] at hp
  | (c, B) :: rest, p, hp => by
      unfold mergeNatTuples at hp
      rcases mem_insertNatTuple_snd c (sortNatList B) (mergeNatTuples rest) p hp with hB | ⟨r, hr, hreq⟩
      · exact ⟨(c, B), by simp, hB ▸ sortNatList_perm B⟩
      · rcases mem_mergeNatTuples_perm rest r hr with ⟨q, hq, hperm⟩
        exact ⟨q, List.mem_cons_of_mem _ hq, hreq ▸ hperm⟩

private lemma trialAngularList_bounds (s : Fin 11) :
    (trialAngularList s).length ≤ 3 ∧ (trialAngularList s).sum ≤ 6 := by
  fin_cases s <;> decide

private lemma pairTuples39_valid_cap (s₁ s₂ : Fin 11) :
    ∀ p ∈ pairTuples39 s₁ s₂, p.2.length ≤ 6 ∧ ∀ e ∈ p.2, e < 13 := by
  intro p hp
  rcases mem_mergeNatTuples_perm _ p hp with ⟨q, hq, hperm⟩
  have hbd := mem_expandFromNat_bounds 39 (trialAngularList s₁ ++ trialAngularList s₂) [] q hq
  have h1 := trialAngularList_bounds s₁
  have h2 := trialAngularList_bounds s₂
  have hlen_p : p.2.length = q.2.length := hperm.length_eq
  have hsum_p : p.2.sum = q.2.sum := hperm.sum_eq
  simp only [List.length_nil, List.sum_nil, zero_add, List.length_append, List.sum_append] at hbd
  refine ⟨by omega, fun e he => ?_⟩
  have hle := list_mem_le_sum he
  omega

def evalMid1TermBox (rBd32 : Fin 11 → Fin 11 → ℤ) (pe8 : List CBox) : IBox :=
  let peHi : ℕ → IBox := fun e => IBox.mk 0 ((pe8.getD e (CBox.ofIBox (IBox.ofInt 0))).normL1Hi)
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

theorem mem_evalMid1TermBox {N_tr m : ℕ} {f : ℕ → ℝ} (W : Fin 11 → Fin 11 → ℕ → ℝ)
    {rBd32 : Fin 11 → Fin 11 → ℤ} (hr_nn : ∀ s₁ s₂, 0 ≤ rBd32 s₁ s₂)
    (hR : ∀ s₁ s₂, ∑ r ∈ Finset.range N_tr, |W s₁ s₂ r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤
      ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) * (10 : ℝ) ^ 32)
    {pe8 : List CBox}
    (hpe : ∀ e < 13, (pe8.getD e (CBox.ofIBox (IBox.ofInt 0))).mem
      (shellGenPolyN N_tr (fun j => 8 * f j) e (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m))) :
    ‖jFreqTerm (2 * jH) (7 / 20000) N_tr f W m‖ ≤ ((evalMid1TermBox rBd32 pe8).hi : ℝ) / (iScale : ℝ) := by
  set peHiZ : ℕ → ℤ := fun e => (pe8.getD e (CBox.ofIBox (IBox.ofInt 0))).normL1Hi
  have hpe_nn : ∀ e < 13, 0 ≤ peHiZ e := by
    intro e he
    have h1 := (norm_nonneg _).trans (CBox.norm_le_normL1Hi (hpe e he))
    rw [le_div_iff₀ iScale_pos, zero_mul] at h1; exact_mod_cast h1
  have hnorm := norm_jFreqTerm_le_of_Pe8 W hR hpe_nn (fun e he => CBox.norm_le_normL1Hi (hpe e he))
  have hpe_mem : ∀ e < 13, (IBox.mk 0 (peHiZ e)).mem ((peHiZ e : ℝ) / (iScale : ℝ)) := fun e he =>
    ⟨by simp [div_nonneg (by exact_mod_cast (hpe_nn e he)) iScale_pos.le], le_rfl⟩
  have hr_mem : ∀ s₁ s₂, (IBox.mk 0 (rBd32 s₁ s₂)).mem ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) := fun s₁ s₂ =>
    ⟨by simp [div_nonneg (by exact_mod_cast (hr_nn s₁ s₂)) iScale_pos.le], le_rfl⟩
  have hfac_mem : (IBox.ofRat (10 ^ 32) (8 ^ 39)).mem ((10 : ℝ) ^ 32 / (8 : ℝ) ^ 39) := by
    simpa using IBox.mem_ofRat (10 ^ 32) (by decide : (0 : ℤ) < 8 ^ 39)
  have hang_mem : ∀ s₁ s₂ : Fin 11,
      ((pairTuples39 s₁ s₂).foldl (fun a p =>
        let prodB := p.2.foldl (fun q e => q.mulFast (IBox.mk 0 (peHiZ e))) (IBox.ofInt (p.1 : ℤ))
        let remP := (IBox.mk 0 (peHiZ 0)).pow (6 - p.2.length)
        a.add ((prodB.mulFast remP).mulFast ((IBox.mk 0 (peHiZ 0)).pow 33))) (IBox.ofInt 0)).mem
      (((pairTuples39 s₁ s₂).map (fun p =>
        (p.1 : ℝ) * (p.2.map (fun e => (peHiZ e : ℝ) / (iScale : ℝ))).prod *
          ((peHiZ 0 : ℝ) / (iScale : ℝ)) ^ (39 - p.2.length))).sum) := by
    intro s₁ s₂
    have h0 := foldl_ibox_add_mem (pairTuples39 s₁ s₂) _ _
      (fun p hp => by
        have hval := pairTuples39_valid_cap s₁ s₂ p hp
        have hp1 := foldl_ibox_mul_mem p.2 (fun e => IBox.mk 0 (peHiZ e))
          (fun e => (peHiZ e : ℝ) / (iScale : ℝ)) (fun e he => hpe_mem e (hval.2 e he))
          (IBox.ofInt (p.1 : ℤ)) (p.1 : ℝ) (by simpa using IBox.mem_ofInt (p.1 : ℤ))
        have hp2 := IBox.mem_pow (hpe_mem 0 (by decide)) (6 - p.2.length)
        have hp3 := IBox.mem_pow (hpe_mem 0 (by decide)) 33
        have hmul := IBox.mem_mulFast (IBox.mem_mulFast hp1 hp2) hp3
        convert hmul using 1
        rw [mul_assoc, ← pow_add]
        have hlen : 6 - p.2.length + 33 = 39 - p.2.length := by have := hval.1; omega
        rw [hlen])
      (IBox.ofInt 0) 0 (by simpa using IBox.mem_ofInt 0)
    simpa only [zero_add] using h0
  have houter : ∀ (L : List (Fin 11)) (init : IBox) (x0 : ℝ), init.mem x0 →
      (L.foldl (fun acc₁ s₁ =>
        (List.finRange 11).foldl (fun acc₂ s₂ =>
          acc₂.add ((IBox.mk 0 (rBd32 s₁ s₂)).mulFast
            ((pairTuples39 s₁ s₂).foldl (fun a p =>
              let prodB := p.2.foldl (fun q e => q.mulFast (IBox.mk 0 (peHiZ e))) (IBox.ofInt (p.1 : ℤ))
              let remP := (IBox.mk 0 (peHiZ 0)).pow (6 - p.2.length)
              a.add ((prodB.mulFast remP).mulFast ((IBox.mk 0 (peHiZ 0)).pow 33))) (IBox.ofInt 0)))) acc₁) init).mem
        (x0 + (L.map (fun s₁ => ∑ s₂ : Fin 11, ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) *
          ((pairTuples39 s₁ s₂).map (fun p =>
            (p.1 : ℝ) * (p.2.map (fun e => (peHiZ e : ℝ) / (iScale : ℝ))).prod *
              ((peHiZ 0 : ℝ) / (iScale : ℝ)) ^ (39 - p.2.length))).sum)).sum) := by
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
            (p.1 : ℝ) * (p.2.map (fun e => (peHiZ e : ℝ) / (iScale : ℝ))).prod *
              ((peHiZ 0 : ℝ) / (iScale : ℝ)) ^ (39 - p.2.length))).sum =
      ((10 : ℝ) ^ 32 / (8 : ℝ) ^ 39) * ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) *
          ((pairTuples39 s₁ s₂).map (fun p =>
            (p.1 : ℝ) * (p.2.map (fun e => (peHiZ e : ℝ) / (iScale : ℝ))).prod *
              ((peHiZ 0 : ℝ) / (iScale : ℝ)) ^ (39 - p.2.length))).sum := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s₁ _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s₂ _ => by ring)
  rw [heq]
  exact htot.2

/-- `IBox` upper bound for the `mid2` tail sum from `rBd32`. -/
def evalMid2BoundBox (rBd32 : Fin 11 → Fin 11 → ℤ) : IBox :=
  let pm0 : ℕ → IBox := fun e => let v := jPeM0HiInts.getD e 0; ⟨v, v⟩
  let inv16 := IBox.ofRat 1 16
  let baseFac := IBox.ofRat (10 ^ 32) ((jH : ℤ) * 16 ^ 33)
  (List.finRange 11).foldl (fun acc₁ s₁ =>
    (List.finRange 11).foldl (fun acc₂ s₂ =>
      let rB := IBox.mk 0 (rBd32 s₁ s₂)
      let angB := (pairTuples39 s₁ s₂).foldl (fun a p =>
        let prodB := p.2.foldl (fun q e => q.mulFast (pm0 e)) (IBox.ofInt (p.1 : ℤ))
        let midV := jMidPowSumInts.getD (6 - p.2.length) 0
        let midScaled := (⟨midV, midV⟩ : IBox).mulFast (baseFac.mulFast (inv16.pow (6 - p.2.length)))
        a.add (prodB.mulFast midScaled)) (IBox.ofInt 0)
      acc₂.add (rB.mulFast angB)) acc₁) (IBox.ofInt 0)

theorem mem_evalMid2BoundBox {rBd32 : Fin 11 → Fin 11 → ℤ} (hr_nn : ∀ s₁ s₂, 0 ≤ rBd32 s₁ s₂) :
    (1 / ((2 * jH : ℕ) : ℝ)) *
      (2 * ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, (((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) * (10 : ℝ) ^ 32) *
        ((pairTuples39 s₁ s₂).map (fun p =>
          (p.1 : ℝ) * (p.2.map (fun e => ((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ))).prod *
            (((jMidPowSumInts.getD (6 - p.2.length) 0 : ℤ) : ℝ) /
              ((16 : ℝ) ^ (39 - p.2.length) * (iScale : ℝ))))).sum) ≤
    ((evalMid2BoundBox rBd32).hi : ℝ) / (iScale : ℝ) := by
  have hbase : (IBox.ofRat (10 ^ 32) ((jH : ℤ) * 16 ^ 33)).mem ((10 : ℝ) ^ 32 / ((jH : ℝ) * (16 : ℝ) ^ 33)) := by
    have h1 := IBox.mem_ofRat (10 ^ 32) (by decide : (0 : ℤ) < (jH : ℤ) * 16 ^ 33)
    convert h1 using 1; push_cast; rfl
  have hinv16 : (IBox.ofRat 1 16).mem ((1 : ℝ) / 16) := by simpa using IBox.mem_ofRat 1 (by decide : (0 : ℤ) < 16)
  have hpm0 : ∀ e, (⟨jPeM0HiInts.getD e 0, jPeM0HiInts.getD e 0⟩ : IBox).mem (((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ)) :=
    fun _ => ⟨le_rfl, le_rfl⟩
  have hr_mem : ∀ s₁ s₂, (IBox.mk 0 (rBd32 s₁ s₂)).mem ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) := fun s₁ s₂ =>
    ⟨by simp [div_nonneg (by exact_mod_cast (hr_nn s₁ s₂)) iScale_pos.le], le_rfl⟩
  have hang : ∀ s₁ s₂ : Fin 11,
      ((pairTuples39 s₁ s₂).foldl (fun a p =>
        let prodB := p.2.foldl (fun q e => q.mulFast ⟨jPeM0HiInts.getD e 0, jPeM0HiInts.getD e 0⟩) (IBox.ofInt (p.1 : ℤ))
        let midV := jMidPowSumInts.getD (6 - p.2.length) 0
        let midScaled := (⟨midV, midV⟩ : IBox).mulFast ((IBox.ofRat (10 ^ 32) ((jH : ℤ) * 16 ^ 33)).mulFast ((IBox.ofRat 1 16).pow (6 - p.2.length)))
        a.add (prodB.mulFast midScaled)) (IBox.ofInt 0)).mem
      (((pairTuples39 s₁ s₂).map (fun p =>
        ((10 : ℝ) ^ 32 / (jH : ℝ)) *
          ((p.1 : ℝ) * (p.2.map (fun e => ((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ))).prod *
            (((jMidPowSumInts.getD (6 - p.2.length) 0 : ℤ) : ℝ) /
              ((16 : ℝ) ^ (39 - p.2.length) * (iScale : ℝ)))))).sum) := by
    intro s₁ s₂
    have h0 := foldl_ibox_add_mem (pairTuples39 s₁ s₂) _ _ (fun p hp => by
      have hlen := (pairTuples39_valid_cap s₁ s₂ p hp).1
      have hp1 := foldl_ibox_mul_mem p.2 (fun e => ⟨jPeM0HiInts.getD e 0, jPeM0HiInts.getD e 0⟩)
        (fun e => ((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ)) (fun e _ => hpm0 e)
        (IBox.ofInt (p.1 : ℤ)) (p.1 : ℝ) (by simpa using IBox.mem_ofInt (p.1 : ℤ))
      have hm1 : (⟨jMidPowSumInts.getD (6 - p.2.length) 0, jMidPowSumInts.getD (6 - p.2.length) 0⟩ : IBox).mem
          (((jMidPowSumInts.getD (6 - p.2.length) 0 : ℤ) : ℝ) / (iScale : ℝ)) := ⟨le_rfl, le_rfl⟩
      have hm2 := IBox.mem_mulFast hbase (IBox.mem_pow hinv16 (6 - p.2.length))
      have hm3 := IBox.mem_mulFast hp1 (IBox.mem_mulFast hm1 hm2)
      convert hm3 using 1
      have hexp : 39 - p.2.length = 33 + (6 - p.2.length) := by omega
      rw [hexp, pow_add, one_div_pow]; ring)
      (IBox.ofInt 0) 0 (by simpa using IBox.mem_ofInt 0)
    simpa only [zero_add] using h0
  have houter : ∀ (L : List (Fin 11)) (init : IBox) (x0 : ℝ), init.mem x0 →
      (L.foldl (fun acc₁ s₁ =>
        (List.finRange 11).foldl (fun acc₂ s₂ =>
          acc₂.add ((IBox.mk 0 (rBd32 s₁ s₂)).mulFast _)) acc₁) init).mem
        (x0 + (L.map (fun s₁ => ∑ s₂ : Fin 11, ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) *
          ((pairTuples39 s₁ s₂).map (fun p =>
            ((10 : ℝ) ^ 32 / (jH : ℝ)) *
              ((p.1 : ℝ) * (p.2.map (fun e => ((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ))).prod *
                (((jMidPowSumInts.getD (6 - p.2.length) 0 : ℤ) : ℝ) /
                  ((16 : ℝ) ^ (39 - p.2.length) * (iScale : ℝ)))))).sum)).sum) := by
    intro L; induction L with
    | nil => intro init x0 h0; simpa using h0
    | cons a t ih =>
        intro init x0 h0
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have h1 := foldl_ibox_add_mem (List.finRange 11)
          (fun s₂ => (IBox.mk 0 (rBd32 a s₂)).mulFast _)
          (fun s₂ => ((rBd32 a s₂ : ℝ) / (iScale : ℝ)) * _)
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
            (((jMidPowSumInts.getD (6 - p.2.length) 0 : ℤ) : ℝ) /
              ((16 : ℝ) ^ (39 - p.2.length) * (iScale : ℝ))))).sum) =
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) *
        ((pairTuples39 s₁ s₂).map (fun p =>
          ((10 : ℝ) ^ 32 / (jH : ℝ)) *
            ((p.1 : ℝ) * (p.2.map (fun e => ((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ))).prod *
              (((jMidPowSumInts.getD (6 - p.2.length) 0 : ℤ) : ℝ) /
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

private lemma expandSignature_abs6_eq_pairTuples39 (s₁ s₂ : Fin 11) (B : ℕ → ℝ) :
    ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
      |p.1| * (p.2.map B).prod * (B 0) ^ (6 - p.2.length))).sum =
    ((pairTuples39 s₁ s₂).map (fun p =>
      (p.1 : ℝ) * (p.2.map B).prod * (B 0) ^ (6 - p.2.length))).sum := by
  set F : List ℕ → ℂ := fun L => (((L.map B).prod * (B 0) ^ (6 - L.length) : ℝ) : ℂ)
  have hperm : ∀ L₁ L₂ : List ℕ, L₁.Perm L₂ → F L₁ = F L₂ := by
    intro L₁ L₂ h; dsimp [F]; rw [(h.map B).prod_eq, h.length_eq]
  have hc := congrArg Complex.re
    (sum_mergeNatTuples F hperm (expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)))
  have hre_nat : ∀ L : List (ℕ × List ℕ),
      ((L.map (fun p => (p.1 : ℂ) * F p.2)).sum).re =
      (L.map (fun p => (p.1 : ℝ) * ((p.2.map B).prod * (B 0) ^ (6 - p.2.length)))).sum := by
    intro L; induction L with
    | nil => simp
    | cons a t ih => simp [F, ih]
  rw [hre_nat, hre_nat] at hc
  rw [expandSignature_eq_map_nat, List.map_map]
  have hlhs : ((expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)).map
        ((fun p : ℝ × List ℕ => |p.1| * (p.2.map B).prod * (B 0) ^ (6 - p.2.length)) ∘
          fun p : ℕ × List ℕ => ((p.1 : ℝ), p.2))).sum =
      ((expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)).map
        (fun p : ℕ × List ℕ => (p.1 : ℝ) * ((p.2.map B).prod * (B 0) ^ (6 - p.2.length)))).sum := by
    congr 1; refine List.map_congr_left (fun p _ => ?_)
    simp only [Function.comp_apply, abs_of_nonneg (Nat.cast_nonneg p.1), mul_assoc]
  rw [hlhs, ← hc]
  congr 1; refine List.map_congr_left (fun p _ => by ring)

/-- `IBox` upper bound for the `hi` (Abel-33) tail sum from `rBd32`. -/
def evalHiBoundBox (rBd32 : Fin 11 → Fin 11 → ℤ) : IBox :=
  let pm0 : ℕ → IBox := fun e => let v := jPeM0HiInts.getD e 0; ⟨v, v⟩
  let fac := IBox.ofRat 73 (100 * (2 * (jH : ℤ)))
  let sumAll := (List.finRange 11).foldl (fun acc₁ s₁ =>
    (List.finRange 11).foldl (fun acc₂ s₂ =>
      let rB := IBox.mk 0 (rBd32 s₁ s₂)
      let angB := (pairTuples39 s₁ s₂).foldl (fun a p =>
        let prodB := p.2.foldl (fun q e => q.mulFast (pm0 e)) (IBox.ofInt (p.1 : ℤ))
        a.add (prodB.mulFast ((pm0 0).pow (6 - p.2.length)))) (IBox.ofInt 0)
      acc₂.add (rB.mulFast angB)) acc₁) (IBox.ofInt 0)
  fac.mulFast sumAll

theorem mem_evalHiBoundBox {rBd32 : Fin 11 → Fin 11 → ℤ} (hr_nn : ∀ s₁ s₂, 0 ≤ rBd32 s₁ s₂) :
    (1 / ((2 * jH : ℕ) : ℝ)) *
      (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, (((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) * (10 : ℝ) ^ 32) *
        ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          |p.1| * (p.2.map (fun e => ((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ))).prod *
            (((jPeM0HiInts.getD 0 0 : ℤ) : ℝ) / (iScale : ℝ)) ^ (6 - p.2.length))).sum) * (jAbel33Hi : ℝ) ≤
    ((evalHiBoundBox rBd32).hi : ℝ) / (iScale : ℝ) := by
  set Pm0 : ℕ → ℝ := fun e => ((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ)
  have hfac : (IBox.ofRat 73 (100 * (2 * (jH : ℤ)))).mem ((73 : ℝ) / (100 * (2 * (jH : ℝ)))) := by
    have h1 := IBox.mem_ofRat 73 (by decide : (0 : ℤ) < 100 * (2 * (jH : ℤ)))
    convert h1 using 1; push_cast; rfl
  have hr_mem : ∀ s₁ s₂, (IBox.mk 0 (rBd32 s₁ s₂)).mem ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) := fun s₁ s₂ =>
    ⟨by simp [div_nonneg (by exact_mod_cast (hr_nn s₁ s₂)) iScale_pos.le], le_rfl⟩
  have hang : ∀ s₁ s₂ : Fin 11,
      ((pairTuples39 s₁ s₂).foldl (fun a p =>
        let prodB := p.2.foldl (fun q e => q.mulFast ⟨jPeM0HiInts.getD e 0, jPeM0HiInts.getD e 0⟩) (IBox.ofInt (p.1 : ℤ))
        a.add (prodB.mulFast ((⟨jPeM0HiInts.getD 0 0, jPeM0HiInts.getD 0 0⟩ : IBox).pow (6 - p.2.length)))) (IBox.ofInt 0)).mem
      (((pairTuples39 s₁ s₂).map (fun p => (p.1 : ℝ) * (p.2.map Pm0).prod * (Pm0 0) ^ (6 - p.2.length))).sum) := by
    intro s₁ s₂
    have h0 := foldl_ibox_add_mem (pairTuples39 s₁ s₂) _ _ (fun p _ => by
      have hp1 := foldl_ibox_mul_mem p.2 (fun e => ⟨jPeM0HiInts.getD e 0, jPeM0HiInts.getD e 0⟩) Pm0
        (fun _ _ => ⟨le_rfl, le_rfl⟩) (IBox.ofInt (p.1 : ℤ)) (p.1 : ℝ) (by simpa using IBox.mem_ofInt (p.1 : ℤ))
      exact IBox.mem_mulFast hp1 (IBox.mem_pow (⟨le_rfl, le_rfl⟩ : (⟨jPeM0HiInts.getD 0 0, jPeM0HiInts.getD 0 0⟩ : IBox).mem (Pm0 0)) (6 - p.2.length)))
      (IBox.ofInt 0) 0 (by simpa using IBox.mem_ofInt 0)
    simpa only [zero_add] using h0
  have houter : ∀ (L : List (Fin 11)) (init : IBox) (x0 : ℝ), init.mem x0 →
      (L.foldl (fun acc₁ s₁ =>
        (List.finRange 11).foldl (fun acc₂ s₂ =>
          acc₂.add ((IBox.mk 0 (rBd32 s₁ s₂)).mulFast _)) acc₁) init).mem
        (x0 + (L.map (fun s₁ => ∑ s₂ : Fin 11, ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) *
          ((pairTuples39 s₁ s₂).map (fun p => (p.1 : ℝ) * (p.2.map Pm0).prod * (Pm0 0) ^ (6 - p.2.length))).sum)).sum) := by
    intro L; induction L with
    | nil => intro init x0 h0; simpa using h0
    | cons a t ih =>
        intro init x0 h0
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have h1 := foldl_ibox_add_mem (List.finRange 11)
          (fun s₂ => (IBox.mk 0 (rBd32 a s₂)).mulFast _)
          (fun s₂ => ((rBd32 a s₂ : ℝ) / (iScale : ℝ)) * _)
          (fun s₂ _ => IBox.mem_mulFast (hr_mem a s₂) (hang a s₂)) init x0 h0
        rw [sum_finRange_11_real] at h1
        have h2 := ih _ _ h1
        rwa [add_assoc] at h2
  have hsum := houter (List.finRange 11) (IBox.ofInt 0) 0 (by simpa using IBox.mem_ofInt 0)
  rw [zero_add, sum_finRange_11_real] at hsum
  have htot := IBox.mem_mulFast hfac hsum
  have heq : (1 / ((2 * jH : ℕ) : ℝ)) *
      (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, (((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) * (10 : ℝ) ^ 32) *
        ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          |p.1| * (p.2.map Pm0).prod * (Pm0 0) ^ (6 - p.2.length))).sum) * (jAbel33Hi : ℝ) =
      ((73 : ℝ) / (100 * (2 * (jH : ℝ)))) *
        ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) *
          ((pairTuples39 s₁ s₂).map (fun p => (p.1 : ℝ) * (p.2.map Pm0).prod * (Pm0 0) ^ (6 - p.2.length))).sum := by
    simp_rw [expandSignature_abs6_eq_pairTuples39]
    have h2H : ((2 * jH : ℕ) : ℝ) = 2 * (jH : ℝ) := by push_cast; rfl
    have hab : (jAbel33Hi : ℝ) = 73 / (10 : ℝ) ^ 34 := by unfold jAbel33Hi; norm_num
    rw [h2H, hab, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s₁ _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s₂ _ => by ring)
  rw [heq]
  exact htot.2

/-- `IBox` upper bound for the `alias` tail sum from `rBd32`.
Uses factor `2^39` so `2 * Psigp(0) ≈ 0.776` stays well above `1 / iScale`. -/
def evalAliasBoundBox (rBd32 : Fin 11 → Fin 11 → ℤ) : IBox :=
  let ps2 : ℕ → IBox := fun e => let v := 2 * jPeSigpHiInts.getD e 0; ⟨v, v⟩
  let p0_33 := (ps2 0).pow 33
  let fac := IBox.ofRat 183 (10 * 2 ^ 39)
  let sumAll := (List.finRange 11).foldl (fun acc₁ s₁ =>
    (List.finRange 11).foldl (fun acc₂ s₂ =>
      let rB := IBox.mk 0 (rBd32 s₁ s₂)
      let angB := (pairTuples39 s₁ s₂).foldl (fun a p =>
        let prodB := p.2.foldl (fun q e => q.mulFast (ps2 e)) (IBox.ofInt (p.1 : ℤ))
        a.add ((prodB.mulFast ((ps2 0).pow (6 - p.2.length))).mulFast p0_33)) (IBox.ofInt 0)
      acc₂.add (rB.mulFast angB)) acc₁) (IBox.ofInt 0)
  fac.mulFast sumAll

theorem mem_evalAliasBoundBox {rBd32 : Fin 11 → Fin 11 → ℤ} (hr_nn : ∀ s₁ s₂, 0 ≤ rBd32 s₁ s₂) :
    (jAliasExpHi : ℝ) *
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, (((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) * (10 : ℝ) ^ 32) *
        ((pairTuples39 s₁ s₂).map (fun p =>
          (p.1 : ℝ) * (p.2.map (fun e => ((jPeSigpHiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ))).prod *
            (((jPeSigpHiInts.getD 0 0 : ℤ) : ℝ) / (iScale : ℝ)) ^ (39 - p.2.length))).sum ≤
    ((evalAliasBoundBox rBd32).hi : ℝ) / (iScale : ℝ) := by
  set Ps2 : ℕ → ℝ := fun e => 2 * (((jPeSigpHiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ))
  have hps2 : ∀ e, (⟨2 * jPeSigpHiInts.getD e 0, 2 * jPeSigpHiInts.getD e 0⟩ : IBox).mem (Ps2 e) := fun e => by
    dsimp [Ps2]; constructor <;> (push_cast; rw [mul_div_assoc])
  have hfac : (IBox.ofRat 183 (10 * 2 ^ 39)).mem ((183 : ℝ) / (10 * (2 : ℝ) ^ 39)) := by
    have h1 := IBox.mem_ofRat 183 (by decide : (0 : ℤ) < 10 * 2 ^ 39)
    convert h1 using 1; push_cast; rfl
  have hr_mem : ∀ s₁ s₂, (IBox.mk 0 (rBd32 s₁ s₂)).mem ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) := fun s₁ s₂ =>
    ⟨by simp [div_nonneg (by exact_mod_cast (hr_nn s₁ s₂)) iScale_pos.le], le_rfl⟩
  have hang : ∀ s₁ s₂ : Fin 11,
      ((pairTuples39 s₁ s₂).foldl (fun a p =>
        let prodB := p.2.foldl (fun q e => q.mulFast ⟨2 * jPeSigpHiInts.getD e 0, 2 * jPeSigpHiInts.getD e 0⟩) (IBox.ofInt (p.1 : ℤ))
        a.add ((prodB.mulFast ((⟨2 * jPeSigpHiInts.getD 0 0, 2 * jPeSigpHiInts.getD 0 0⟩ : IBox).pow (6 - p.2.length))).mulFast
          ((⟨2 * jPeSigpHiInts.getD 0 0, 2 * jPeSigpHiInts.getD 0 0⟩ : IBox).pow 33))) (IBox.ofInt 0)).mem
      (((pairTuples39 s₁ s₂).map (fun p => (p.1 : ℝ) * (p.2.map Ps2).prod * (Ps2 0) ^ (39 - p.2.length))).sum) := by
    intro s₁ s₂
    have h0 := foldl_ibox_add_mem (pairTuples39 s₁ s₂) _ _ (fun p hp => by
      have hlen := (pairTuples39_valid_cap s₁ s₂ p hp).1
      have hp1 := foldl_ibox_mul_mem p.2 (fun e => ⟨2 * jPeSigpHiInts.getD e 0, 2 * jPeSigpHiInts.getD e 0⟩) Ps2
        (fun e _ => hps2 e) (IBox.ofInt (p.1 : ℤ)) (p.1 : ℝ) (by simpa using IBox.mem_ofInt (p.1 : ℤ))
      have hm := IBox.mem_mulFast (IBox.mem_mulFast hp1 (IBox.mem_pow (hps2 0) (6 - p.2.length))) (IBox.mem_pow (hps2 0) 33)
      convert hm using 1
      rw [mul_assoc, ← pow_add, show 6 - p.2.length + 33 = 39 - p.2.length by omega])
      (IBox.ofInt 0) 0 (by simpa using IBox.mem_ofInt 0)
    simpa only [zero_add] using h0
  have houter : ∀ (L : List (Fin 11)) (init : IBox) (x0 : ℝ), init.mem x0 →
      (L.foldl (fun acc₁ s₁ =>
        (List.finRange 11).foldl (fun acc₂ s₂ =>
          acc₂.add ((IBox.mk 0 (rBd32 s₁ s₂)).mulFast _)) acc₁) init).mem
        (x0 + (L.map (fun s₁ => ∑ s₂ : Fin 11, ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) *
          ((pairTuples39 s₁ s₂).map (fun p => (p.1 : ℝ) * (p.2.map Ps2).prod * (Ps2 0) ^ (39 - p.2.length))).sum)).sum) := by
    intro L; induction L with
    | nil => intro init x0 h0; simpa using h0
    | cons a t ih =>
        intro init x0 h0
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have h1 := foldl_ibox_add_mem (List.finRange 11)
          (fun s₂ => (IBox.mk 0 (rBd32 a s₂)).mulFast _)
          (fun s₂ => ((rBd32 a s₂ : ℝ) / (iScale : ℝ)) * _)
          (fun s₂ _ => IBox.mem_mulFast (hr_mem a s₂) (hang a s₂)) init x0 h0
        rw [sum_finRange_11_real] at h1
        have h2 := ih _ _ h1
        rwa [add_assoc] at h2
  have hsum := houter (List.finRange 11) (IBox.ofInt 0) 0 (by simpa using IBox.mem_ofInt 0)
  rw [zero_add, sum_finRange_11_real] at hsum
  have htot := IBox.mem_mulFast hfac hsum
  have hprod2 : ∀ (B : List ℕ) (g : ℕ → ℝ), (B.map (fun e => 2 * g e)).prod = (2 : ℝ) ^ B.length * (B.map g).prod := by
    intro B g; induction B with
    | nil => simp
    | cons a t ih => simp [ih, pow_succ]; ring
  have heq : (jAliasExpHi : ℝ) *
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, (((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) * (10 : ℝ) ^ 32) *
        ((pairTuples39 s₁ s₂).map (fun p =>
          (p.1 : ℝ) * (p.2.map (fun e => ((jPeSigpHiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ))).prod *
            (((jPeSigpHiInts.getD 0 0 : ℤ) : ℝ) / (iScale : ℝ)) ^ (39 - p.2.length))).sum =
      ((183 : ℝ) / (10 * (2 : ℝ) ^ 39)) *
        ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) *
          ((pairTuples39 s₁ s₂).map (fun p => (p.1 : ℝ) * (p.2.map Ps2).prod * (Ps2 0) ^ (39 - p.2.length))).sum := by
    have hal : (jAliasExpHi : ℝ) = 183 / (10 : ℝ) ^ 33 := by unfold jAliasExpHi; norm_num
    rw [hal, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s₁ _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s₂ _ => ?_)
    have hL : ((pairTuples39 s₁ s₂).map (fun p => (p.1 : ℝ) * (p.2.map Ps2).prod * (Ps2 0) ^ (39 - p.2.length))).sum =
        (2 : ℝ) ^ 39 * ((pairTuples39 s₁ s₂).map (fun p =>
          (p.1 : ℝ) * (p.2.map (fun e => ((jPeSigpHiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ))).prod *
            (((jPeSigpHiInts.getD 0 0 : ℤ) : ℝ) / (iScale : ℝ)) ^ (39 - p.2.length))).sum := by
      have haux : ∀ L : List (ℕ × List ℕ), (∀ p ∈ L, p.2.length ≤ 6) →
          (L.map (fun p => (p.1 : ℝ) * (p.2.map Ps2).prod * (Ps2 0) ^ (39 - p.2.length))).sum =
          (2 : ℝ) ^ 39 * (L.map (fun p =>
            (p.1 : ℝ) * (p.2.map (fun e => ((jPeSigpHiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ))).prod *
              (((jPeSigpHiInts.getD 0 0 : ℤ) : ℝ) / (iScale : ℝ)) ^ (39 - p.2.length))).sum := by
        intro L hL; induction L with
        | nil => simp
        | cons a t ih =>
            simp only [List.map_cons, List.sum_cons, ih (fun q hq => hL q (by simp [hq])), mul_add]
            congr 1
            have hle := hL a (by simp)
            dsimp [Ps2]
            rw [hprod2, mul_pow]
            have h39 : a.2.length + (39 - a.2.length) = 39 := by omega
            calc (a.1 : ℝ) * ((2 : ℝ) ^ a.2.length * (a.2.map (fun e => ((jPeSigpHiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ))).prod) *
                  ((2 : ℝ) ^ (39 - a.2.length) * (((jPeSigpHiInts.getD 0 0 : ℤ) : ℝ) / (iScale : ℝ)) ^ (39 - a.2.length))
                = ((2 : ℝ) ^ a.2.length * (2 : ℝ) ^ (39 - a.2.length)) *
                  ((a.1 : ℝ) * (a.2.map (fun e => ((jPeSigpHiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ))).prod *
                    (((jPeSigpHiInts.getD 0 0 : ℤ) : ℝ) / (iScale : ℝ)) ^ (39 - a.2.length)) := by ring
              _ = _ := by rw [← pow_add, h39]
      exact haux (pairTuples39 s₁ s₂) (fun p hp => (pairTuples39_valid_cap s₁ s₂ p hp).1)
    rw [hL]; ring
  rw [heq]
  exact htot.2

end TrialJCertCapEngine

end PrimeGap186
