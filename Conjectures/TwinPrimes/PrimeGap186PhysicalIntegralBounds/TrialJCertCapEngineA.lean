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

/-- Square an `IBox` via `mulFast`. -/
def IBox.sq (a : IBox) : IBox := a.mulFast a

lemma IBox.mem_sq {a : IBox} {x : ℝ} (ha : a.mem x) : a.sq.mem (x ^ 2) := by
  unfold IBox.sq; rw [sq]; exact IBox.mem_mulFast ha ha

/-- Tight enclosure of `Real.exp (-(p : ℝ) / (q : ℝ))` for `0 ≤ p ≤ 32 * q` via
`((expTaylor20 (p / (32 * q)))⁻¹)^32` (5 squarings). -/
def expNegTightBox (p q : ℕ) : IBox :=
  let e := (IBox.ofRat (p : ℤ) (32 * (q : ℤ))).expTaylor20
  e.invPos.sq.sq.sq.sq.sq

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
    unfold IBox.expTaylor20; dsimp only
    exact hgo_lo 19 (le_refl 19) (IBox.ofInt 1) (IBox.ofInt 1) (by unfold IBox.ofInt iScale; decide) (by unfold IBox.ofInt iScale; decide) (le_refl _)
  have hinv := IBox.mem_invPos hexp hlo_pos
  have hs5 := IBox.mem_sq (IBox.mem_sq (IBox.mem_sq (IBox.mem_sq (IBox.mem_sq hinv))))
  have heq : ((((((Real.exp (((p : ℤ) : ℝ) / ((32 * (q : ℤ) : ℤ) : ℝ)))⁻¹) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 =
      Real.exp (-(p : ℝ) / (q : ℝ)) := by
    rw [← Real.exp_neg]
    simp only [← Real.exp_nat_mul]
    congr 1; push_cast; field_simp [show (q : ℝ) ≠ 0 by positivity]; ring
  unfold expNegTightBox; dsimp only
  rwa [heq] at hs5


end TrialJCertCapEngine

end PrimeGap186
