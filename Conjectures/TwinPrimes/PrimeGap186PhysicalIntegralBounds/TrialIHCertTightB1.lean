import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHMomentsEngine

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertTightB1

/-- Tight profile square upper bound on `[a, ∞)`: `trialProfileValue j ^ 2 ≤ trialProfileValue a ^ 2`. -/
lemma profSq_le_at_start {a j : ℕ} (haj : a ≤ j) :
    4 * ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2 ≤
      4 * ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue a : ℝ) ^ 2 := by
  have hta : 0 ≤ (trialCellMidpoint a : ℝ) := by
    unfold trialCellMidpoint; push_cast; exact mul_nonneg (by positivity) trialMesh_pos.le
  have htj : 0 ≤ (trialCellMidpoint j : ℝ) := by
    unfold trialCellMidpoint; push_cast; exact mul_nonneg (by positivity) trialMesh_pos.le
  have hle : (trialCellMidpoint a : ℝ) ≤ (trialCellMidpoint j : ℝ) := by
    unfold trialCellMidpoint; push_cast
    have : (a : ℝ) ≤ (j : ℝ) := by exact_mod_cast haj
    nlinarith [trialMesh_pos]
  have hpj_nn : 0 ≤ (trialProfileValue j : ℝ) := by
    rw [← trialProfile_midpoint j]; exact (trialProfile_pos _ htj).le
  have hple : (trialProfileValue j : ℝ) ≤ (trialProfileValue a : ℝ) := by
    rw [← trialProfile_midpoint j, ← trialProfile_midpoint a]
    unfold trialProfile
    have h1 : (21 / 200 : ℝ) / (1 + (trialCellMidpoint j : ℝ) / 100) ≤
        (21 / 200 : ℝ) / (1 + (trialCellMidpoint a : ℝ) / 100) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    have h2 : (179 / 200 : ℝ) / (1 + (907 / 5 : ℝ) * (trialCellMidpoint j : ℝ)) ≤
        (179 / 200 : ℝ) / (1 + (907 / 5 : ℝ) * (trialCellMidpoint a : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    linarith
  have hsq : (trialProfileValue j : ℝ) ^ 2 ≤ (trialProfileValue a : ℝ) ^ 2 := by nlinarith
  have hsc : 0 ≤ 4 * ((trialMesh : ℝ) / (cNorm : ℝ)) :=
    mul_nonneg (by norm_num) (div_nonneg trialMesh_pos.le cNorm_pos.le)
  exact mul_le_mul_of_nonneg_left hsq hsc

/-- Tight midpoint error bound `≤ 1 / (20 * j^2)` for `rhoBar C j` on `[C, 2*C)` when `10 ≤ j`. -/
lemma rhoBar_one_two_midpoint_bound_tight {C j : ℕ} (hC : 0 < C) (hlo : C ≤ j)
    (hhi : j + 1 ≤ 2 * C) (hj10 : 10 ≤ j) :
    |rhoBar C j - (1 - Real.log (((j : ℝ) + 1 / 2) / (C : ℝ)))| ≤ 1 / (20 * (j : ℝ) ^ 2) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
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
  set x : ℝ := 1 / (2 * (j : ℝ) + 1)
  have hx_pos : 0 < x := by positivity
  have hj10r : (10 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj10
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
  have hdiff : rhoBar C j - (1 - Real.log (((j : ℝ) + 1 / 2) / (C : ℝ))) =
      1 - ((j : ℝ) + 1) * Real.log (1 + x) + (j : ℝ) * Real.log (1 + (-x)) := by
    rw [hrb, hlog1, hlog0]; ring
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
  have hdecomp : 1 - ((j : ℝ) + 1) * Real.log (1 + x) + (j : ℝ) * Real.log (1 + (-x)) =
      x ^ 2 / 6 - ((j : ℝ) + 1) * R1 + (j : ℝ) * R2 := by
    have hL1 : Real.log (1 + x) = (x - x ^ 2 / 2 + x ^ 3 / 3) + R1 := by unfold R1; ring
    have hL2 : Real.log (1 + (-x)) = (-x - x ^ 2 / 2 - x ^ 3 / 3) + R2 := by unfold R2; ring
    rw [hL1, hL2]
    nlinarith [h2jx]
  rw [hdiff, hdecomp]
  have htri : |x ^ 2 / 6 - ((j : ℝ) + 1) * R1 + (j : ℝ) * R2| ≤
      x ^ 2 / 6 + ((j : ℝ) + 1) * |R1| + (j : ℝ) * |R2| := by
    have t1 := abs_add_le (x ^ 2 / 6 - ((j : ℝ) + 1) * R1) ((j : ℝ) * R2)
    have t2 := abs_sub (x ^ 2 / 6) (((j : ℝ) + 1) * R1)
    rw [abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 6), abs_mul, abs_mul,
      abs_of_pos (by linarith : 0 < (j : ℝ) + 1), abs_of_pos hj_pos] at t1 t2
    linarith
  have hrem_sum : ((j : ℝ) + 1) * |R1| + (j : ℝ) * |R2| ≤ x ^ 3 / (4 * (1 - x)) := by
    have h1' := mul_le_mul_of_nonneg_left hR1 (by linarith : 0 ≤ (j : ℝ) + 1)
    have h2' := mul_le_mul_of_nonneg_left hR2 hj_pos.le
    have hcomb : ((j : ℝ) + 1) * (x ^ 4 / (4 * (1 - x))) + (j : ℝ) * (x ^ 4 / (4 * (1 - x))) =
        x ^ 3 / (4 * (1 - x)) := by
      have : ((j : ℝ) + 1) * x ^ 4 + (j : ℝ) * x ^ 4 = ((2 * (j : ℝ) + 1) * x) * x ^ 3 := by ring
      rw [← add_div, this, h2jx, one_mul]
    linarith
  have hrem_x2 : x ^ 3 / (4 * (1 - x)) ≤ x ^ 2 / 30 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [hx_pos, hx_le]
  have hx2_le : x ^ 2 * (1 / 5 : ℝ) ≤ 1 / (20 * (j : ℝ) ^ 2) := by
    dsimp [x]
    rw [div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hj_pos]
  linarith

/-- Tight Regime 1 certification theorem using `trialProfileValue a ^ 2` and `1 / (20 * a^2)`. -/
theorem certify_regime1_block_tight {C a b jc W P Dp Dr : ℕ} {errTot : ℤ} {boxes : List IBox2}
    (hC : 0 < C) (hW : 0 < W) (hDr : 0 < Dr) (hajc : a ≤ jc) (hjcb : jc < b) (hab : a ≤ b)
    (hCa : C ≤ a) (hb2C : b ≤ 2 * C) (ha10 : 10 ≤ a)
    (hlo : jc ≤ a + W) (hhi : b ≤ jc + W + 1)
    (hr2 : (907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) /
      (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ)) < 1)
    (hrLog : 2 * W < 2 * jc + 1)
    (herr : ((b - a : ℕ) : ℝ) *
      (profSqErrBound jc W Dp +
        (4 * ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue a : ℝ) ^ 2 + profSqErrBound jc W Dp) *
          (1 / (20 * (a : ℝ) ^ 2) +
            ((2 * (W : ℝ)) / (2 * (jc : ℝ) + 1)) ^ (Dr + 1) /
              (((Dr + 1 : ℕ) : ℝ) * (1 - (2 * (W : ℝ)) / (2 * (jc : ℝ) + 1))))) ≤
      (errTot : ℝ) / (iScale2 : ℝ))
    (hchk : checkBoxListSub
      (momsFromPoly2 (polyMul2 (profSqPoly2 jc W Dp) (rhoOneTwoPoly2 C jc W Dr))
        (powSumShifted2 (P + Dp + Dr) (b - a) (jc - a) W) P errTot) boxes = true) :
    boxes.length = P ∧
    ∀ p (hp : p < P),
      (boxes[p]'(by
        have hlen := (checkBoxListSub_sound hchk).1
        rw [momsFromPoly2_length] at hlen; omega)).mem
        (∑ j ∈ Finset.Ico a b, (4 * normWeight C j) * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ p) := by
  have hsub := checkBoxListSub_sound hchk
  have hlen : boxes.length = P := by
    have := hsub.1; rw [momsFromPoly2_length] at this; exact this.symm
  refine ⟨hlen, fun p hp => ?_⟩
  have hdist := dist_le_of_nat_bounds hlo hhi
  set Dtot : ℕ := Dp + Dr + 1
  have hmul_len : (polyMul2 (profSqPoly2 jc W Dp) (rhoOneTwoPoly2 C jc W Dr)).length = Dtot := by
    rw [polyMul2_length (by rw [profSqPoly2_length]; omega) (by rw [rhoOneTwoPoly2_length]; omega),
      profSqPoly2_length, rhoOneTwoPoly2_length]
    omega
  have hpows : ∀ q (hq : q < P + Dtot),
      ((powSumShifted2 (P + Dp + Dr) (b - a) (jc - a) W)[q]'(by
        rw [powSumShifted2_length]; omega)).mem
        (∑ j ∈ Finset.Ico a b, (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ q) := by
    intro q hq
    rw [sum_Ico_eq_sum_range_shift hajc hab q]
    exact mem_powSumShifted2 (P := P + Dp + Dr) (L := b - a) (jc_rel := jc - a) (W := W) hW q (by omega)
  have hpoly := mem_polyMul2 (Nat.succ_pos Dp) (Nat.succ_pos Dr)
    (profSqPoly2_length jc W Dp) (rhoOneTwoPoly2_length C jc W Dr)
    (mem_profSqPoly2 jc W Dp) (mem_rhoOneTwoPoly2 hC (by omega) (by omega))
  have hm := mem_momsFromPoly2 (a := a) (b := b) (jc := jc) (W := W) (P := P) (D := Dtot)
    hW hdist hmul_len (by rw [powSumShifted2_length]; omega)
    (fun k hk => hpoly k (by omega)) hpows
    (g := fun j => 4 * normWeight C j)
    (errPt := profSqErrBound jc W Dp +
        (4 * ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue a : ℝ) ^ 2 + profSqErrBound jc W Dp) *
          (1 / (20 * (a : ℝ) ^ 2) +
            ((2 * (W : ℝ)) / (2 * (jc : ℝ) + 1)) ^ (Dr + 1) /
              (((Dr + 1 : ℕ) : ℝ) * (1 - (2 * (W : ℝ)) / (2 * (jc : ℝ) + 1)))))
    (fun j hj => by
      have hjIco := Finset.mem_Ico.mp hj
      set s : ℝ := ((j : ℝ) - (jc : ℝ)) / (W : ℝ)
      have hs : |s| ≤ 1 := by
        unfold s; rw [abs_div, abs_of_pos (Nat.cast_pos.mpr hW), div_le_one (Nat.cast_pos.mpr hW)]
        exact hdist j hj
      have hprod_eval :
          ∑ k ∈ Finset.range Dtot,
            (∑ i ∈ Finset.range (k + 1),
              if i < Dp + 1 ∧ k - i < Dr + 1 then profSqCoeff jc W i * rhoOneTwoCoeff C jc W (k - i)
              else 0) * s ^ k =
          (∑ i ∈ Finset.range (Dp + 1), profSqCoeff jc W i * s ^ i) *
          (∑ m ∈ Finset.range (Dr + 1), rhoOneTwoCoeff C jc W m * s ^ m) := by
        have hcm := poly_cauchy_mul_eval (p := profSqCoeff jc W) (q := rhoOneTwoCoeff C jc W)
          (Nat.succ_pos Dp) (Nat.succ_pos Dr) s
        have hlen_eq : Dp + 1 + (Dr + 1) - 1 = Dtot := by omega
        rw [hlen_eq] at hcm; exact hcm.symm
      rw [hprod_eval]
      set f : ℝ := 4 * ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2
      set g : ℝ := rhoBar C j
      set Pf : ℝ := ∑ i ∈ Finset.range (Dp + 1), profSqCoeff jc W i * s ^ i
      set Pg : ℝ := ∑ m ∈ Finset.range (Dr + 1), rhoOneTwoCoeff C jc W m * s ^ m
      have hnw : 4 * normWeight C j = f * g := by unfold normWeight f g; ring
      rw [hnw]
      have hef : |f - Pf| ≤ profSqErrBound jc W Dp := profSq_taylor_abs_le hW hs hr2
      have hmid := rhoBar_one_two_midpoint_bound_tight hC (le_trans hCa hjIco.1) (by omega) (by omega)
      have htl := rhoOneTwo_taylor_abs_le hC hW hDr hs hrLog
      have haj : (a : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjIco.1
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le hC hCa)
      have hinvj : 1 / (20 * (j : ℝ) ^ 2) ≤ 1 / (20 * (a : ℝ) ^ 2) := by
        refine one_div_le_one_div_of_le (by positivity) ?_; nlinarith
      have heg : |g - Pg| ≤ 1 / (20 * (a : ℝ) ^ 2) +
          ((2 * (W : ℝ)) / (2 * (jc : ℝ) + 1)) ^ (Dr + 1) /
            (((Dr + 1 : ℕ) : ℝ) * (1 - (2 * (W : ℝ)) / (2 * (jc : ℝ) + 1))) := by
        have htri := abs_sub_le g (1 - Real.log (((j : ℝ) + 1 / 2) / (C : ℝ))) Pg
        linarith
      have hg_abs : |g| ≤ 1 := by
        rw [abs_of_nonneg (rhoBar_nonneg C j)]; exact rhoBar_le_one C j
      have hf_nn : 0 ≤ f := by
        unfold f; exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg trialMesh_pos.le cNorm_pos.le)) (sq_nonneg _)
      have hPf_abs : |Pf| ≤ 4 * ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue a : ℝ) ^ 2 + profSqErrBound jc W Dp := by
        have h1 : |Pf| ≤ |f| + |f - Pf| := by
          have := abs_sub_le Pf f 0
          rw [sub_zero, sub_zero, abs_sub_comm Pf f] at this; linarith
        rw [abs_of_nonneg hf_nn] at h1
        have hfle := profSq_le_at_start hjIco.1
        linarith
      have hsplit_fg : f * g - Pf * Pg = (f - Pf) * g + Pf * (g - Pg) := by ring
      rw [hsplit_fg]
      calc |(f - Pf) * g + Pf * (g - Pg)|
          ≤ |(f - Pf) * g| + |Pf * (g - Pg)| := abs_add_le _ _
        _ = |f - Pf| * |g| + |Pf| * |g - Pg| := by rw [abs_mul, abs_mul]
        _ ≤ profSqErrBound jc W Dp * 1 +
              (4 * ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue a : ℝ) ^ 2 + profSqErrBound jc W Dp) *
                (1 / (20 * (a : ℝ) ^ 2) +
                  ((2 * (W : ℝ)) / (2 * (jc : ℝ) + 1)) ^ (Dr + 1) /
                    (((Dr + 1 : ℕ) : ℝ) * (1 - (2 * (W : ℝ)) / (2 * (jc : ℝ) + 1)))) := by
            have ht1 := mul_le_mul hef hg_abs (abs_nonneg g) (profSqErrBound_nonneg hr2)
            have hfa_nn : 0 ≤ 4 * ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue a : ℝ) ^ 2 :=
              mul_nonneg (mul_nonneg (by norm_num) (div_nonneg trialMesh_pos.le cNorm_pos.le)) (sq_nonneg _)
            have ht2 := mul_le_mul hPf_abs heg (abs_nonneg (g - Pg))
              (add_nonneg hfa_nn (profSqErrBound_nonneg hr2))
            linarith
        _ = _ := by ring)
    herr p hp
  exact hsub.2 p (by rw [momsFromPoly2_length]; exact hp) _ hm

/-- Tight Regime 2 certification theorem using `trialProfileValue a ^ 2`. -/
theorem certify_regime2_block_tight {C a b jc W P Dp : ℕ} {errTot : ℤ} {boxes : List IBox2}
    (hC : 0 < C) (hW : 0 < W) (hajc : a ≤ jc) (hab : a ≤ b)
    (h2Ca : 2 * C ≤ a) (hb211 : 100 * b ≤ 211 * C)
    (hlo : jc ≤ a + W) (hhi : b ≤ jc + W + 1)
    (hr2 : (907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) /
      (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ)) < 1)
    (herr : ((b - a : ℕ) : ℝ) *
      (profSqErrBound jc W Dp +
        (4 * ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue a : ℝ) ^ 2 + profSqErrBound jc W Dp) *
          ((4 : ℝ) / (10 : ℝ) ^ 12 + 1 / (24 * (C : ℝ) ^ 2))) ≤
      (errTot : ℝ) / (iScale2 : ℝ))
    (hchk : checkBoxListSub
      (momsFromPoly2 (polyMul2 (profSqPoly2 jc W Dp) (rhoTwoThreePoly2 C jc W))
        (powSumShifted2 (P + Dp + 10) (b - a) (jc - a) W) P errTot) boxes = true) :
    boxes.length = P ∧
    ∀ p (hp : p < P),
      (boxes[p]'(by
        have hlen := (checkBoxListSub_sound hchk).1
        rw [momsFromPoly2_length] at hlen; omega)).mem
        (∑ j ∈ Finset.Ico a b, (4 * normWeight C j) * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ p) := by
  have hsub := checkBoxListSub_sound hchk
  have hlen : boxes.length = P := by
    have := hsub.1; rw [momsFromPoly2_length] at this; exact this.symm
  refine ⟨hlen, fun p hp => ?_⟩
  have hdist := dist_le_of_nat_bounds hlo hhi
  set Dtot : ℕ := Dp + 11
  have hmul_len : (polyMul2 (profSqPoly2 jc W Dp) (rhoTwoThreePoly2 C jc W)).length = Dtot := by
    rw [polyMul2_length (by rw [profSqPoly2_length]; omega) (by rw [rhoTwoThreePoly2_length]; omega),
      profSqPoly2_length, rhoTwoThreePoly2_length]
    omega
  have hpows : ∀ q (hq : q < P + Dtot),
      ((powSumShifted2 (P + Dp + 10) (b - a) (jc - a) W)[q]'(by
        rw [powSumShifted2_length]; omega)).mem
        (∑ j ∈ Finset.Ico a b, (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ q) := by
    intro q hq
    rw [sum_Ico_eq_sum_range_shift hajc hab q]
    exact mem_powSumShifted2 (P := P + Dp + 10) (L := b - a) (jc_rel := jc - a) (W := W) hW q (by omega)
  have hpoly := mem_polyMul2 (Nat.succ_pos Dp) (by norm_num : 0 < 11)
    (profSqPoly2_length jc W Dp) (rhoTwoThreePoly2_length C jc W)
    (mem_profSqPoly2 jc W Dp) (mem_rhoTwoThreePoly2 hC)
  have hm := mem_momsFromPoly2 (a := a) (b := b) (jc := jc) (W := W) (P := P) (D := Dtot)
    hW hdist hmul_len (by rw [powSumShifted2_length]; omega)
    (fun k hk => hpoly k (by omega)) hpows
    (g := fun j => 4 * normWeight C j)
    (errPt := profSqErrBound jc W Dp +
        (4 * ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue a : ℝ) ^ 2 + profSqErrBound jc W Dp) *
          ((4 : ℝ) / (10 : ℝ) ^ 12 + 1 / (24 * (C : ℝ) ^ 2)))
    (fun j hj => by
      have hjIco := Finset.mem_Ico.mp hj
      set s : ℝ := ((j : ℝ) - (jc : ℝ)) / (W : ℝ)
      have hs : |s| ≤ 1 := by
        unfold s; rw [abs_div, abs_of_pos (Nat.cast_pos.mpr hW), div_le_one (Nat.cast_pos.mpr hW)]
        exact hdist j hj
      have hprod_eval :
          ∑ k ∈ Finset.range Dtot,
            (∑ i ∈ Finset.range (k + 1),
              if i < Dp + 1 ∧ k - i < 11 then profSqCoeff jc W i * rhoTwoThreeCoeff C jc W (k - i)
              else 0) * s ^ k =
          (∑ i ∈ Finset.range (Dp + 1), profSqCoeff jc W i * s ^ i) *
          (∑ m ∈ Finset.range 11, rhoTwoThreeCoeff C jc W m * s ^ m) := by
        have hcm := poly_cauchy_mul_eval (p := profSqCoeff jc W) (q := rhoTwoThreeCoeff C jc W)
          (Nat.succ_pos Dp) (by norm_num : 0 < 11) s
        have hlen_eq : Dp + 1 + 11 - 1 = Dtot := by omega
        rw [hlen_eq] at hcm; exact hcm.symm
      rw [hprod_eval]
      set f : ℝ := 4 * ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2
      set g : ℝ := rhoBar C j
      set Pf : ℝ := ∑ i ∈ Finset.range (Dp + 1), profSqCoeff jc W i * s ^ i
      set Pg : ℝ := ∑ m ∈ Finset.range 11, rhoTwoThreeCoeff C jc W m * s ^ m
      have hnw : 4 * normWeight C j = f * g := by unfold normWeight f g; ring
      rw [hnw]
      have hef : |f - Pf| ≤ profSqErrBound jc W Dp := profSq_taylor_abs_le hW hs hr2
      have heg : |g - Pg| ≤ (4 : ℝ) / (10 : ℝ) ^ 12 + 1 / (24 * (C : ℝ) ^ 2) := by
        have hPg : Pg = 1 - Real.log 2 - dickmanRhoPoly (((j : ℝ) + 1 / 2) / (C : ℝ) - 2) :=
          rhoTwoThree_eval_eq hC hW
        rw [hPg]
        exact rhoBar_two_three_midpoint_bound hC (le_trans h2Ca hjIco.1) (by omega)
      have hg_abs : |g| ≤ 1 := by
        rw [abs_of_nonneg (rhoBar_nonneg C j)]; exact rhoBar_le_one C j
      have hf_nn : 0 ≤ f := by
        unfold f; exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg trialMesh_pos.le cNorm_pos.le)) (sq_nonneg _)
      have hPf_abs : |Pf| ≤ 4 * ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue a : ℝ) ^ 2 + profSqErrBound jc W Dp := by
        have h1 : |Pf| ≤ |f| + |f - Pf| := by
          have := abs_sub_le Pf f 0
          rw [sub_zero, sub_zero, abs_sub_comm Pf f] at this; linarith
        rw [abs_of_nonneg hf_nn] at h1
        have hfle := profSq_le_at_start hjIco.1
        linarith
      have hsplit_fg : f * g - Pf * Pg = (f - Pf) * g + Pf * (g - Pg) := by ring
      rw [hsplit_fg]
      calc |(f - Pf) * g + Pf * (g - Pg)|
          ≤ |(f - Pf) * g| + |Pf * (g - Pg)| := abs_add_le _ _
        _ = |f - Pf| * |g| + |Pf| * |g - Pg| := by rw [abs_mul, abs_mul]
        _ ≤ profSqErrBound jc W Dp * 1 +
              (4 * ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue a : ℝ) ^ 2 + profSqErrBound jc W Dp) *
                ((4 : ℝ) / (10 : ℝ) ^ 12 + 1 / (24 * (C : ℝ) ^ 2)) := by
            have ht1 := mul_le_mul hef hg_abs (abs_nonneg g) (profSqErrBound_nonneg hr2)
            have hfa_nn : 0 ≤ 4 * ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue a : ℝ) ^ 2 :=
              mul_nonneg (mul_nonneg (by norm_num) (div_nonneg trialMesh_pos.le cNorm_pos.le)) (sq_nonneg _)
            have ht2 := mul_le_mul hPf_abs heg (abs_nonneg (g - Pg))
              (add_nonneg hfa_nn (profSqErrBound_nonneg hr2))
            linarith
        _ = _ := by ring)
    herr p hp
  exact hsub.2 p (by rw [momsFromPoly2_length]; exact hp) _ hm


def pMomsT_46580_12 : List IBox2 :=
[
    ⟨6524192600439941968, 6524192600750498189⟩, ⟨-45757135020929457, -45757134710378833⟩, ⟨857651982669056004, 857651982979606180⟩,
    ⟨-11076994998531998, -11076994687982612⟩, ⟨202920850665518505, 202920850976067780⟩, ⟨-3190595411063884, -3190595100514802⟩,
    ⟨57154355589981068, 57154355900530117⟩, ⟨-1000199542942271, -1000199232393277⟩, ⟨17528689706035652, 17528690016584636⟩,
    ⟨-329677192264185, -329676881715218⟩, ⟨5655104791974552, 5655105102523515⟩, ⟨-112329418044724, -112329107495766⟩,
    ⟨1886815783076584, 1886816093625541⟩, ⟨-39184364029038, -39184053480083⟩, ⟨644792417401851, 644792727950805⟩,
    ⟨-13910522484881, -13910211935928⟩, ⟨224336395125175, 224336705674129⟩, ⟨-5005632725812, -5005322176859⟩,
    ⟨79146499717516, 79146810266469⟩, ⟨-1820797736421, -1820487187468⟩, ⟨28235884080818, 28236194629771⟩,
    ⟨-668192480089, -667881931136⟩, ⟨10165419965533, 10165730514486⟩, ⟨-247053921671, -246743372718⟩,
    ⟨3687551683394, 3687862232347⟩, ⟨-91962441105, -91651892152⟩, ⟨1346229574548, 1346540123501⟩,
    ⟨-34470017468, -34159468515⟩, ⟨494123027528, 494433576481⟩, ⟨-13038283384, -12727734431⟩,
    ⟨182168978162, 182479527115⟩, ⟨-5010752347, -4700203394⟩, ⟨67379715685, 67690264638⟩,
    ⟨-1991457728, -1680908775⟩, ⟨24952687029, 25263235982⟩, ⟨-851734269, -541185316⟩,
    ⟨9209872131, 9520421084⟩, ⟨-420140681, -109591728⟩
  ]

theorem mem_pMomsT_46580_12 :
    pMomsT_46580_12.length = 38 ∧
    ∀ p (hp : p < 38), (pMomsT_46580_12[p]'(by omega)).mem
      (∑ j ∈ Finset.Ico 46580 49152, (4 * normWeight 46580 j) * (((j : ℝ) - (47866 : ℝ)) / (2048 : ℝ)) ^ p) := by
  exact certify_regime1_block_tight (C := 46580) (a := 46580) (b := 49152) (jc := 47866) (W := 2048) (P := 38) (Dp := 12) (Dr := 10) (errTot := 155274426) (boxes := pMomsT_46580_12)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num [trialCellMidpoint, trialMesh])
    (by omega)
    (by norm_num [profSqErrBound, trialProfileValue, trialProfile, trialCellMidpoint, trialMesh, cNorm, iScale2])
    (by decide)

def pMomsT_49152_13 : List IBox2 :=
[
    ⟨10130029517836583892, 10130029518276605553⟩, ⟨-165823342982556824, -165823342542545264⟩, ⟨3377992475446090925, 3377992475886099883⟩,
    ⟨-100495610679411723, -100495610239406592⟩, ⟨2027161808024964802, 2027161808464968347⟩, ⟨-72494397052344436, -72494396612343252⟩,
    ⟨1448133722530096757, 1448133722970096854⟩, ⟨-56936893946283693, -56936893506285277⟩, ⟨1126415956454898612, 1126415956894896233⟩,
    ⟨-47036106888060855, -47036106448064520⟩, ⟨921670895614505632, 921670896054501362⟩, ⟨-40181435008040577, -40181434568045877⟩,
    ⟨779916457106456810, 779916457546451037⟩, ⟨-35154519953702172, -35154519513708796⟩, ⟨675958833053501630, 675958833493494628⟩,
    ⟨-31310315896171543, -31310315456179264⟩, ⟨596459218413568358, 596459218853560330⟩, ⟨-28275359977415149, -28275359537423795⟩,
    ⟨533694722090528833, 533694722530519934⟩, ⟨-25818453093155654, -25818452653165093⟩, ⟨482884289368702358, 482884289808692709⟩,
    ⟨-23788808939285336, -23788808499295462⟩, ⟨440909721994617928, 440909722434607626⟩, ⟨-22083890349827807, -22083889909838534⟩,
    ⟨405650576166382298, 405650576606371422⟩, ⟨-20631540037239393, -20631539597250652⟩, ⟨375614645872614405, 375614646312603019⟩,
    ⟨-19379505223927571, -19379504783939303⟩, ⟨349721341740448631, 349721342180436791⟩, ⟨-18289017101488033, -18289016661500189⟩,
    ⟨327168918957505336, 327168919397493087⟩, ⟨-17330704945440594, -17330704505453133⟩, ⟨307349983539708791, 307349983979696173⟩,
    ⟨-16481911054155334, -16481910614168220⟩, ⟨289795966466249312, 289795966906236359⟩, ⟨-15724876487617514, -15724876047630715⟩,
    ⟨274139605346682467, 274139605786669207⟩, ⟨-15045485021187592, -15045484581201082⟩
  ]

theorem mem_pMomsT_49152_13 :
    pMomsT_49152_13.length = 38 ∧
    ∀ p (hp : p < 38), (pMomsT_49152_13[p]'(by omega)).mem
      (∑ j ∈ Finset.Ico 49152 53248, (4 * normWeight 49152 j) * (((j : ℝ) - (51200 : ℝ)) / (2048 : ℝ)) ^ p) := by
  exact certify_regime1_block_tight (C := 49152) (a := 49152) (b := 53248) (jc := 51200) (W := 2048) (P := 38) (Dp := 12) (Dr := 10) (errTot := 219989881) (boxes := pMomsT_49152_13)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num [trialCellMidpoint, trialMesh])
    (by omega)
    (by norm_num [profSqErrBound, trialProfileValue, trialProfile, trialCellMidpoint, trialMesh, cNorm, iScale2])
    (by decide)

def pMomsT_46580_13 : List IBox2 :=
[
    ⟨9562617167715207958, 9562617168155225067⟩, ⟨-164422886787961579, -164422886347950021⟩, ⟨3188841286689031992, 3188841287129039213⟩,
    ⟨-99599777445544819, -99599777005539690⟩, ⟨1913667323349094499, 1913667323789096911⟩, ⟨-71814874648073716, -71814874208072534⟩,
    ⟨1367064596166097449, 1367064596606096687⟩, ⟨-56377559694281993, -56377559254283579⟩, ⟨1063361286214457676, 1063361286654454600⟩,
    ⟨-46553262796924709, -46553262356928376⟩, ⟨870080128631705785, 870080129071700927⟩, ⟨-39751549073542251, -39751548633547553⟩,
    ⟨736262316215485990, 736262316655479707⟩, ⟨-34763471910240566, -34763471470247192⟩, ⟨638124926076639716, 638124926516632263⟩,
    ⟨-30948968558174062, -30948968118181785⟩, ⟨563076101896856261, 563076102336847828⟩, ⟨-27937461285470041, -27937460845478689⟩,
    ⟨503825401083672595, 503825401523663329⟩, ⟨-25499537112996304, -25499536673005745⟩, ⟨455859477442389708, 455859477882379722⟩,
    ⟨-23485574652735143, -23485574212745271⟩, ⟨416234726495772128, 416234726935761516⟩, ⟨-21793828911697202, -21793828471707931⟩,
    ⟨382949428941174917, 382949429381163752⟩, ⟨-20352700075632153, -20352699635643414⟩, ⟨354594926080794205, 354594926520782550⟩,
    ⟨-19110339066002151, -19110338626013885⟩, ⟨330151128600444829, 330151129040432737⟩, ⟨-18028276600553159, -18028276160565318⟩,
    ⟨308861179010554210, 308861179450541724⟩, ⟨-17077368873585788, -17077368433598328⟩, ⟨290151688997088122, 290151689437075280⟩,
    ⟨-16235133238562371, -16235132798575259⟩, ⟨273580322568958082, 273580323008944916⟩, ⟨-15483947963245562, -15483947523258766⟩,
    ⟨258800378418285824, 258800378858272362⟩, ⟨-14809805887334717, -14809805447348209⟩
  ]

theorem mem_pMomsT_46580_13 :
    pMomsT_46580_13.length = 38 ∧
    ∀ p (hp : p < 38), (pMomsT_46580_13[p]'(by omega)).mem
      (∑ j ∈ Finset.Ico 49152 53248, (4 * normWeight 46580 j) * (((j : ℝ) - (51200 : ℝ)) / (2048 : ℝ)) ^ p) := by
  exact certify_regime1_block_tight (C := 46580) (a := 49152) (b := 53248) (jc := 51200) (W := 2048) (P := 38) (Dp := 12) (Dr := 10) (errTot := 219989881) (boxes := pMomsT_46580_13)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num [trialCellMidpoint, trialMesh])
    (by omega)
    (by norm_num [profSqErrBound, trialProfileValue, trialProfile, trialCellMidpoint, trialMesh, cNorm, iScale2])
    (by decide)

def pMomsT_49152_14 : List IBox2 :=
[
    ⟨9201505720909546401, 9201505721279509503⟩, ⟨-148863833684828070, -148863833314874873⟩, ⟨3068246198237717315, 3068246198607668130⟩,
    ⟨-90226117208180499, -90226116838233602⟩, ⟨1841249870730322250, 1841249871100267804⟩, ⟨-65092985443461918, -65092985073518884⟩,
    ⟨1315312412478925259, 1315312412848867437⟩, ⟨-51129190364448141, -51129189994507818⟩, ⟨1023096067920390700, 1023096068290330443⟩,
    ⟨-42242725885553673, -42242725515615390⟩, ⟨837127553906517555, 837127554276455431⟩, ⟨-36090350585020586, -36090350215083905⟩,
    ⟨708373738885680853, 708373739255617243⟩, ⟨-31578493921779054, -31578493551843671⟩, ⟨613950729599881491, 613950729969816664⟩,
    ⟨-28128182592345767, -28128182222411460⟩, ⟨541742785872283783, 541742786242217938⟩, ⟨-25404210186239131, -25404209816305733⟩,
    ⟨484735185961701157, 484735186331634448⟩, ⟨-23199062173478191, -23199061803545571⟩, ⟨438585306198674185, 438585306568606730⟩,
    ⟨-21377399813566896, -21377399443634951⟩, ⟨400460903807102593, 400460904177034489⟩, ⟨-19847190922268251, -19847190552336897⟩,
    ⟨368435997562929449, 368435997932860774⟩, ⟨-18543670993965211, -18543670624034380⟩, ⟨341155233289153881, 341155233659084700⟩,
    ⟨-17419940889209894, -17419940519279529⟩, ⟨317637126135860688, 317637126505791054⟩, ⟨-16441204013025621, -16441203643095672⟩,
    ⟨297153463660165704, 297153464030095662⟩, ⟨-15581099000439610, -15581098630510038⟩, ⟨279152560370768162, 279152560740697753⟩,
    ⟨-14819289729290145, -14819289359360913⟩, ⟨263208823850767834, 263208824220697090⟩, ⟨-14139836927648905, -14139836557719985⟩,
    ⟨248988677116676057, 248988677486605008⟩, ⟨-13530070810835142, -13530070440906505⟩
  ]

theorem mem_pMomsT_49152_14 :
    pMomsT_49152_14.length = 38 ∧
    ∀ p (hp : p < 38), (pMomsT_49152_14[p]'(by omega)).mem
      (∑ j ∈ Finset.Ico 53248 57344, (4 * normWeight 49152 j) * (((j : ℝ) - (55296 : ℝ)) / (2048 : ℝ)) ^ p) := by
  exact certify_regime1_block_tight (C := 49152) (a := 53248) (b := 57344) (jc := 55296) (W := 2048) (P := 38) (Dp := 12) (Dr := 10) (errTot := 184960992) (boxes := pMomsT_49152_14)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num [trialCellMidpoint, trialMesh])
    (by omega)
    (by norm_num [profSqErrBound, trialProfileValue, trialProfile, trialCellMidpoint, trialMesh, cNorm, iScale2])
    (by decide)

def pMomsT_46580_14 : List IBox2 :=
[
    ⟨8641124084307700337, 8641124084677664801⟩, ⟨-147639855873924090, -147639855503972084⟩, ⟨2881441431683380161, 2881441432053331794⟩,
    ⟨-89436897139926662, -89436896769980663⟩, ⟨1729164002581805919, 1729164002951752056⟩, ⟨-64490122081787836, -64490121711845529⟩,
    ⟨1235249760314203461, 1235249760684146091⟩, ⟨-50629869776624991, -50629869406685281⟩, ⟨960824379746633311, 960824380116573423⟩,
    ⟨-41809301098130187, -41809300728192434⟩, ⟨786177511634980466, 786177512004918655⟩, ⟨-35702548461678298, -35702548091742084⟩,
    ⟨665261819060102910, 665261819430039572⟩, ⟨-31224149805628816, -31224149435693851⟩, ⟨576586797732646009, 576586798102581421⟩,
    ⟨-27799424838818623, -27799424468884695⟩, ⟨508774391571479722, 508774391941414091⟩, ⟨-25095652713905873, -25095652343972821⟩,
    ⟨455236962655664720, 455236963025598204⟩, ⟨-22906857651874107, -22906857281941806⟩, ⟨411896274355611796, 411896274725544517⟩,
    ⟨-21098704483279633, -21098704113347984⟩, ⟨376092511221501268, 376092511591433326⟩, ⟨-19579843474107162, -19579843104176083⟩,
    ⟨346016943188091690, 346016943558023165⟩, ⟨-18285990374778243, -18285990004847669⟩, ⟨320396726503125241, 320396726873056198⟩,
    ⟨-17170593825841632, -17170593455911508⟩, ⟨298310125465720110, 298310125835650606⟩, ⟨-16199115268106420, -16199114898176699⟩,
    ⟨279073257790742128, 279073258160672209⟩, ⟨-15345388821923325, -15345388451993969⟩, ⟨262168021536326403, 262168021906256109⟩,
    ⟨-14589229170618006, -14589228800688980⟩, ⟨247194731661600631, 247194732031529996⟩, ⟨-13914815242932763, -13914814873004037⟩,
    ⟨233840117011038895, 233840117380967949⟩, ⟨-13309571209839422, -13309570839910972⟩
  ]

theorem mem_pMomsT_46580_14 :
    pMomsT_46580_14.length = 38 ∧
    ∀ p (hp : p < 38), (pMomsT_46580_14[p]'(by omega)).mem
      (∑ j ∈ Finset.Ico 53248 57344, (4 * normWeight 46580 j) * (((j : ℝ) - (55296 : ℝ)) / (2048 : ℝ)) ^ p) := by
  exact certify_regime1_block_tight (C := 46580) (a := 53248) (b := 57344) (jc := 55296) (W := 2048) (P := 38) (Dp := 12) (Dr := 10) (errTot := 184960992) (boxes := pMomsT_46580_14)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num [trialCellMidpoint, trialMesh])
    (by omega)
    (by norm_num [profSqErrBound, trialProfileValue, trialProfile, trialCellMidpoint, trialMesh, cNorm, iScale2])
    (by decide)

def pMomsT_49152_15 : List IBox2 :=
[
    ⟨8364040743210767131, 8364040743526075373⟩, ⟨-134924950890636495, -134924950575335296⟩, ⟨2788911594210401044, 2788911594525699315⟩,
    ⟨-81778844010561430, -81778843695266448⟩, ⟨1673600560279320218, 1673600560594613623⟩, ⟨-58999903047646751, -58999902732355575⟩,
    ⟨1195542321812522498, 1195542322127812687⟩, ⟨-46344219041081115, -46344218725792608⟩, ⟨929930520135590758, 929930520450878601⟩,
    ⟨-38290288766156878, -38290288450870378⟩, ⟨760894357100276491, 760894357415562526⟩, ⟨-32714333817616491, -32714333502331569⟩,
    ⟨643864045510877275, 643864045826161865⟩, ⟨-28625213592336580, -28625213277052935⟩, ⟨558038889596387040, 558038889911670443⟩,
    ⟨-25498188196533664, -25498187881251079⟩, ⟨492406145294303459, 492406145609585868⟩, ⟨-23029452226168523, -23029451910886832⟩,
    ⟨440589727025258010, 440589727340539573⟩, ⟨-21030931258962631, -21030930943681706⟩, ⟨398642387728645137, 398642388043925971⟩,
    ⟨-19379965646782240, -19379965331501979⟩, ⟨363989755601767829, 363989755917048026⟩, ⟨-17993145429202366, -17993145113922688⟩,
    ⟨334881211335844227, 334881211651123865⟩, ⟨-16811773858991713, -16811773543712549⟩, ⟨310084809439795848, 310084809755074989⟩,
    ⟨-15793345859465777, -15793345544187072⟩, ⟨288708433668293092, 288708433983571788⟩, ⟨-14906325056769848, -14906324741491553⟩,
    ⟨270090179726068576, 270090180041346873⟩, ⟨-14126820024257886, -14126819708979961⟩, ⟨253728597183335169, 253728597498613105⟩,
    ⟨-13436400071570284, -13436399756292695⟩, ⟨239236847497092801, 239236847812370408⟩, ⟨-12820619409065616, -12820619093788334⟩,
    ⟨226311729124103765, 226311729439381072⟩, ⟨-12267995404646881, -12267995089369879⟩
  ]

theorem mem_pMomsT_49152_15 :
    pMomsT_49152_15.length = 38 ∧
    ∀ p (hp : p < 38), (pMomsT_49152_15[p]'(by omega)).mem
      (∑ j ∈ Finset.Ico 57344 61440, (4 * normWeight 49152 j) * (((j : ℝ) - (59392 : ℝ)) / (2048 : ℝ)) ^ p) := by
  exact certify_regime1_block_tight (C := 49152) (a := 57344) (b := 61440) (jc := 59392) (W := 2048) (P := 38) (Dp := 12) (Dr := 10) (errTot := 157635221) (boxes := pMomsT_49152_15)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num [trialCellMidpoint, trialMesh])
    (by omega)
    (by norm_num [profSqErrBound, trialProfileValue, trialProfile, trialCellMidpoint, trialMesh, cNorm, iScale2])
    (by decide)

def pMomsT_46580_15 : List IBox2 :=
[
    ⟨7809752749999901853, 7809752750315214191⟩, ⟨-133841505526838702, -133841505211537419⟩, ⟨2604140149197037295, 2604140149512336931⟩,
    ⟨-81074565626872515, -81074565311577474⟩, ⟨1562735250752953674, 1562735251068247898⟩, ⟨-58458148635511378, -58458148320220159⟩,
    ⟨1116351734985780897, 1116351735301071672⟩, ⟨-45892764125906321, -45892763810617781⟩, ⟨868337231156826151, 868337231472114449⟩,
    ⟨-37896300850249951, -37896300534963425⟩, ⟨710499446077787859, 710499446393074267⟩, ⟨-32360132603502115, -32360132288217170⟩,
    ⟨601221904487896445, 601221904803181349⟩, ⟨-28300190323223108, -28300190007939445⟩, ⟨521082137413442934, 521082137728726611⟩,
    ⟨-25195478087283210, -25195477772000609⟩, ⟨459797056359472558, 459797056674755209⟩, ⟨-22744358154870589, -22744357839588885⟩,
    ⟨411413010770226031, 411413011085507810⟩, ⟨-20760098041963079, -20760097726682143⟩, ⟨372244262439740857, 372244262755021885⟩,
    ⟨-19120913305763878, -19120912990483607⟩, ⟨339886989617727006, 339886989933007381⟩, ⟨-17743989141820940, -17743988826541253⟩,
    ⟨312706547494116728, 312706547809396530⟩, ⟨-16571047626280792, -16571047311001620⟩, ⟨289552602543049397, 289552602858328689⟩,
    ⟨-15559886974607157, -15559886659328444⟩, ⟨269592137016032288, 269592137331311126⟩, ⟨-14679195840229848, -14679195524951547⟩,
    ⟨252207094005182604, 252207094320461034⟩, ⟨-13905253274454646, -13905252959176716⟩, ⟨236929240875957347, 236929241191235407⟩,
    ⟨-13219760100367485, -13219759785089891⟩, ⟨223397364295031638, 223397364610309363⟩, ⟨-12608373607757233, -12608373292479945⟩,
    ⟨211328347380490475, 211328347695767893⟩, ⟨-12059693100408657, -12059692785131649⟩
  ]

theorem mem_pMomsT_46580_15 :
    pMomsT_46580_15.length = 38 ∧
    ∀ p (hp : p < 38), (pMomsT_46580_15[p]'(by omega)).mem
      (∑ j ∈ Finset.Ico 57344 61440, (4 * normWeight 46580 j) * (((j : ℝ) - (59392 : ℝ)) / (2048 : ℝ)) ^ p) := by
  exact certify_regime1_block_tight (C := 46580) (a := 57344) (b := 61440) (jc := 59392) (W := 2048) (P := 38) (Dp := 12) (Dr := 10) (errTot := 157635221) (boxes := pMomsT_46580_15)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num [trialCellMidpoint, trialMesh])
    (by omega)
    (by norm_num [profSqErrBound, trialProfileValue, trialProfile, trialCellMidpoint, trialMesh, cNorm, iScale2])
    (by decide)

def pMomsT_49152_16 : List IBox2 :=
[
    ⟨7601911908434038493, 7601911908705910372⟩, ⟨-123281219439712527, -123281219167852910⟩, ⟨2534730241681597710, 2534730241953456944⟩,
    ⟨-74716636875494981, -74716636603640987⟩, ⟨1521054188981159383, 1521054189253013246⟩, ⟨-53901663560998347, -53901663289147900⟩,
    ⟨1086564622340811552, 1086564622612661998⟩, ⟨-42337234052124671, -42337233780276748⟩, ⟨845161458329799844, 845161458601647841⟩,
    ⟨-34977809331227740, -34977809059381731⟩, ⟨691532470193578870, 691532470465424996⟩, ⟨-29882701739534858, -29882701467690362⟩,
    ⟨585169512722403132, 585169512994247771⟩, ⟨-26146222870117153, -26146222598273888⟩, ⟨507167556149471721, 507167556421315146⟩,
    ⟨-23288876343828029, -23288876071985788⟩, ⟨447517541730112213, 447517542001954624⟩, ⟨-21033052299988061, -21033052028146686⟩,
    ⟨400424510529221037, 400424510801062587⟩, ⟨-19206893591963235, -19206893320122603⟩, ⟨362300983909969862, 362300984181810671⟩,
    ⟨-17698317596437324, -17698317324597338⟩, ⟨330807234447980620, 330807234719820785⟩, ⟨-16431107043094148, -16431106771254729⟩,
    ⟨304352208425512731, 304352208697352329⟩, ⟨-15351626897405538, -15351626625566620⟩, ⟨281816251746742071, 281816252018581166⟩,
    ⟨-14421037580713672, -14421037308875200⟩, ⟨262388565461965359, 262388565733804005⟩, ⟨-13610522360371101, -13610522088533031⟩,
    ⟨245467579312835574, 245467579584673816⟩, ⟨-12898250196424216, -12898249924586507⟩, ⟨230597551714596520, 230597551986434398⟩,
    ⟨-12267379875761242, -12267379603923862⟩, ⟨217426906087368443, 217426906359205989⟩, ⟨-11704711440615463, -11704711168778382⟩,
    ⟨205680079243585798, 205680079515423042⟩, ⟨-11199752553716860, -11199752281880053⟩
  ]

theorem mem_pMomsT_49152_16 :
    pMomsT_49152_16.length = 38 ∧
    ∀ p (hp : p < 38), (pMomsT_49152_16[p]'(by omega)).mem
      (∑ j ∈ Finset.Ico 61440 65536, (4 * normWeight 49152 j) * (((j : ℝ) - (63488 : ℝ)) / (2048 : ℝ)) ^ p) := by
  exact certify_regime1_block_tight (C := 49152) (a := 61440) (b := 65536) (jc := 63488) (W := 2048) (P := 38) (Dp := 12) (Dr := 10) (errTot := 135915178) (boxes := pMomsT_49152_16)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num [trialCellMidpoint, trialMesh])
    (by omega)
    (by norm_num [profSqErrBound, trialProfileValue, trialProfile, trialCellMidpoint, trialMesh, cNorm, iScale2])
    (by decide)

def pMomsT_46580_16 : List IBox2 :=
[
    ⟨7052966130323324780, 7052966130595191289⟩, ⟨-122311513655399131, -122311513383539751⟩, ⟨2351741126199245422, 2351741126471102334⟩,
    ⟨-74081143066720260, -74081142794866399⟩, ⟨1411258705608195922, 1411258705880048196⟩, ⟨-53409421591807556, -53409421319957194⟩,
    ⟨1008138377798142670, 1008138378069991886⟩, ⟨-41924582826911093, -41924582555063230⟩, ⟨784162754120948173, 784162754392795158⟩,
    ⟨-34615809559506568, -34615809287660604⟩, ⟨641624096966759753, 641624097238605017⟩, ⟨-29555769767216374, -29555769495371913⟩,
    ⟨542939097885711251, 542939098157555139⟩, ⟨-25845008064590546, -25845007792747309⟩, ⟨470567662796954524, 470567663068797282⟩,
    ⟨-23007328070889316, -23007327799047098⟩, ⟨415223350925488754, 415223351197330566⟩, ⟨-20767030527464330, -20767030255622974⟩,
    ⟨371529563432694328, 371529563704535333⟩, ⟨-18953441080514320, -18953440808673705⟩, ⟨336157807692220768, 336157807964061078⟩,
    ⟨-17455248514826251, -17455248242986280⟩, ⟨306937260850889395, 306937261122729098⟩, ⟨-16196760130033315, -16196759858193909⟩,
    ⟨282391724676681027, 282391724948520195⟩, ⟨-15124710040970068, -15124709769131162⟩, ⟨261482369533364883, 261482369805203577⟩,
    ⟨-14200525988794239, -14200525716955778⟩, ⟨243456924672558645, 243456924944396915⟩, ⟨-13395589578018596, -13395589306180536⟩,
    ⟨227757244079418611, 227757244351256499⟩, ⟨-12688220026196453, -12688219754358754⟩, ⟨213960483386524989, 213960483658362532⟩,
    ⟨-12061692034582826, -12061691762745454⟩, ⟨201740443910834255, 201740444182671484⟩, ⟨-11502896498219906, -11502896226382833⟩,
    ⟨190841453279359882, 190841453551196824⟩, ⟨-11001413296895977, -11001413025059178⟩
  ]

theorem mem_pMomsT_46580_16 :
    pMomsT_46580_16.length = 38 ∧
    ∀ p (hp : p < 38), (pMomsT_46580_16[p]'(by omega)).mem
      (∑ j ∈ Finset.Ico 61440 65536, (4 * normWeight 46580 j) * (((j : ℝ) - (63488 : ℝ)) / (2048 : ℝ)) ^ p) := by
  exact certify_regime1_block_tight (C := 46580) (a := 61440) (b := 65536) (jc := 63488) (W := 2048) (P := 38) (Dp := 12) (Dr := 10) (errTot := 135915178) (boxes := pMomsT_46580_16)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num [trialCellMidpoint, trialMesh])
    (by omega)
    (by norm_num [profSqErrBound, trialProfileValue, trialProfile, trialCellMidpoint, trialMesh, cNorm, iScale2])
    (by decide)

def pMomsT_49152_17 : List IBox2 :=
[
    ⟨4607091984490774708, 4607091984646201421⟩, ⟨-32048203624017394, -32048203468596586⟩, ⟨661936368010729794, 661936368166150079⟩,
    ⟨-8287582021019376, -8287581865600008⟩, ⟨171178827201038595, 171178827356457820⟩, ⟨-2551335629806394, -2551335474387415⟩,
    ⟨52698124282266857, 52698124437685790⟩, ⟨-855241100469896, -855240945051039⟩, ⟨17665238859679219, 17665239015098060⟩,
    ⟨-301580016731569, -301579861312754⟩, ⟨6229250553139630, 6229250708558439⟩, ⟨-109980419016361, -109980263597561⟩,
    ⟨2271695604062441, 2271695759481239⟩, ⟨-41080025134518, -41079869715724⟩, ⟨848528149487165, 848528304905959⟩,
    ⟨-15622002122331, -15621846703539⟩, ⟨322679881800000, 322680037218792⟩, ⟨-6024173291238, -6024017872446⟩,
    ⟨124431372551879, 124431527970670⟩, ⟨-2349104169424, -2348948750632⟩, ⟨48520606632148, 48520762050939⟩,
    ⟨-924437200206, -924281781415⟩, ⟨19093200527051, 19093355945842⟩, ⟨-366591303113, -366435884322⟩,
    ⟨7570520268505, 7570675687296⟩, ⟨-146338368191, -146182949400⟩, ⟨3021042836855, 3021198255646⟩,
    ⟨-58766389160, -58610970369⟩, ⟨1212180810733, 1212336229524⟩, ⟨-23739715324, -23584296533⟩,
    ⟨488679070118, 488834488909⟩, ⟨-9657590151, -9502171360⟩, ⟨197802167554, 197957586345⟩,
    ⟨-3970550453, -3815131662⟩, ⟨80331994245, 80487413036⟩, ⟨-1664770157, -1509351366⟩,
    ⟨32704300558, 32859719349⟩, ⟨-726629346, -571210555⟩
  ]

theorem mem_pMomsT_49152_17 :
    pMomsT_49152_17.length = 38 ∧
    ∀ p (hp : p < 38), (pMomsT_49152_17[p]'(by omega)).mem
      (∑ j ∈ Finset.Ico 65536 68225, (4 * normWeight 49152 j) * (((j : ℝ) - (66880 : ℝ)) / (2048 : ℝ)) ^ p) := by
  exact certify_regime1_block_tight (C := 49152) (a := 65536) (b := 68225) (jc := 66880) (W := 2048) (P := 38) (Dp := 12) (Dr := 10) (errTot := 77709345) (boxes := pMomsT_49152_17)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num [trialCellMidpoint, trialMesh])
    (by omega)
    (by norm_num [profSqErrBound, trialProfileValue, trialProfile, trialCellMidpoint, trialMesh, cNorm, iScale2])
    (by decide)

def pMomsT_46580_17 : List IBox2 :=
[
    ⟨4249317786494698135, 4249317786650124373⟩, ⟨-31833774802747752, -31833774647326967⟩, ⟨610537288074998875, 610537288230419034⟩,
    ⟨-8232130299112225, -8232130143692865⟩, ⟨157887427837601508, 157887427993020694⟩, ⟨-2534264625253702, -2534264469834726⟩,
    ⟨48606407426937273, 48606407582356193⟩, ⟨-849518640602654, -849518485183799⟩, ⟨16293651698447962, 16293651853866799⟩,
    ⟨-299562121689636, -299561966270821⟩, ⟨5745596105036375, 5745596260455182⟩, ⟨-109244529568657, -109244374149857⟩,
    ⟨2095316868948682, 2095317024367479⟩, ⟨-40805154431702, -40804999012908⟩, ⟨782647202353929, 782647357772722⟩,
    ⟨-15517473808695, -15517318389902⟩, ⟨297626662765039, 297626818183831⟩, ⟨-5983865226793, -5983709808001⟩,
    ⟨114770416939339, 114770572358130⟩, ⟨-2333386485195, -2333231066404⟩, ⟨44753434150571, 44753589569362⟩,
    ⟨-918252167135, -918096748344⟩, ⟨17610791789195, 17610947207986⟩, ⟨-364138901408, -363983482617⟩,
    ⟨6982737712620, 6982893131411⟩, ⟨-145359713700, -145204294909⟩, ⟨2786482952578, 2786638371369⟩,
    ⟨-58373693132, -58218274341⟩, ⟨1118061180700, 1118216599491⟩, ⟨-23581388685, -23425969894⟩,
    ⟨450732097862, 450887516653⟩, ⟨-9593489451, -9438070660⟩, ⟨182438835825, 182594254616⟩,
    ⟨-3944502743, -3789083952⟩, ⟨74089017180, 74244435971⟩, ⟨-1654150839, -1498732048⟩,
    ⟨30159121106, 30314539897⟩, ⟨-722287300, -566868509⟩
  ]

theorem mem_pMomsT_46580_17 :
    pMomsT_46580_17.length = 38 ∧
    ∀ p (hp : p < 38), (pMomsT_46580_17[p]'(by omega)).mem
      (∑ j ∈ Finset.Ico 65536 68225, (4 * normWeight 46580 j) * (((j : ℝ) - (66880 : ℝ)) / (2048 : ℝ)) ^ p) := by
  exact certify_regime1_block_tight (C := 46580) (a := 65536) (b := 68225) (jc := 66880) (W := 2048) (P := 38) (Dp := 12) (Dr := 10) (errTot := 77709345) (boxes := pMomsT_46580_17)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num [trialCellMidpoint, trialMesh])
    (by omega)
    (by norm_num [profSqErrBound, trialProfileValue, trialProfile, trialCellMidpoint, trialMesh, cNorm, iScale2])
    (by decide)

def pMomsT_68225_18 : List IBox2 :=
[
    ⟨9776943248149087207, 9776943248366381820⟩, ⟨-112753131010262086, -112753130792977786⟩, ⟨3259605237528588052, 3259605237745870020⟩,
    ⟨-68610736326323526, -68610736109045525⟩, ⟨1955942588905140544, 1955942589122417141⟩, ⟨-49691416130642478, -49691415913368341⟩,
    ⟨1397183725953459145, 1397183726170732326⟩, ⟨-39180278889979203, -39180278672707777⟩, ⟨1086745859343897920, 1086745859561168650⟩,
    ⟨-32491197667143783, -32491197449874397⟩, ⟨889187383725694018, 889187383942962878⟩, ⟨-27860207690363013, -27860207473095229⟩,
    ⟨752412571334673752, 752412571551941126⟩, ⟨-24464100489510046, -24464100272243560⟩, ⟨652109082309246238, 652109082526512398⟩,
    ⟨-21867049403596287, -21867049186330878⟩, ⟨575405259814354167, 575405260031619313⟩, ⟨-19816728853984777, -19816728636720276⟩,
    ⟨514848896042559306, 514848896259823591⟩, ⟨-18156934796204065, -18156934578940342⟩, ⟨465826619280106724, 465826619497370268⟩,
    ⟨-16785793660015159, -16785793442752112⟩, ⟨425329653942097001, 425329654159359900⟩, ⟨-15634030625589532, -15634030408327075⟩,
    ⟨391312000827186877, 391312001044449209⟩, ⟨-14652896265123866, -14652896047861932⟩, ⟨362333863425649229, 362333863642911058⟩,
    ⟨-13807088965758052, -13807088748496583⟩, ⟨337352618302772241, 337352618520033621⟩, ⟨-13070417010664075, -13070416793403023⟩,
    ⟨315594698201571326, 315594698418832302⟩, ⟨-12423038057525536, -12423037840264861⟩, ⟨296474061997200090, 296474062214460701⟩,
    ⟨-11849645065321794, -11849644848061460⟩, ⟨279538617158702853, 279538617375963133⟩, ⟨-11338240559348442, -11338240342088418⟩,
    ⟨264434018314809717, 264434018532069695⟩, ⟨-10879288039318366, -10879287822058626⟩
  ]

theorem mem_pMomsT_68225_18 :
    pMomsT_68225_18.length = 38 ∧
    ∀ p (hp : p < 38), (pMomsT_68225_18[p]'(by omega)).mem
      (∑ j ∈ Finset.Ico 68225 72321, (4 * normWeight 68225 j) * (((j : ℝ) - (70273 : ℝ)) / (2048 : ℝ)) ^ p) := by
  exact certify_regime1_block_tight (C := 68225) (a := 68225) (b := 72321) (jc := 70273) (W := 2048) (P := 38) (Dp := 12) (Dr := 10) (errTot := 108626544) (boxes := pMomsT_68225_18)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num [trialCellMidpoint, trialMesh])
    (by omega)
    (by norm_num [profSqErrBound, trialProfileValue, trialProfile, trialCellMidpoint, trialMesh, cNorm, iScale2])
    (by decide)

def pMomsT_49152_18 : List IBox2 :=
[
    ⟨6474049159133458392, 6474049159350749779⟩, ⟨-107726948885955070, -107726948668671731⟩, ⟨2158608138016534490, 2158608138233814224⟩,
    ⟨-65272225332100419, -65272225114823193⟩, ⟨1295335138543327751, 1295335138760602619⟩, ⟨-47076265774799843, -47076265557526356⟩,
    ⟨925317087956629107, 925317088173900870⟩, ⟨-36967021249357157, -36967021032086291⟩, ⟨719736041936028105, 719736042153297631⟩,
    ⟨-30533701172686826, -30533700955417933⟩, ⟨588904970470350464, 588904970687618277⟩, ⟨-26079782248014453, -26079782030747108⟩,
    ⟨498326207964786120, 498326208182052567⟩, ⟨-22813530269527215, -22813530052261126⟩, ⟨431899896597594842, 431899896814860169⟩,
    ⟨-20315782080800049, -20315781863535003⟩, ⟨381102186308207952, 381102186525472343⟩, ⟨-18343859704071904, -18343859486807737⟩,
    ⟨340998030968624549, 340998031185888143⟩, ⟨-16747531577128790, -16747531359865376⟩, ⟨308532307122604654, 308532307339867561⟩,
    ⟨-15428819313365550, -15428819096102790⟩, ⟨281712490959655319, 281712491176917627⟩, ⟨-14321096867938303, -14321096650676116⟩,
    ⟨259183636171220828, 259183636388482608⟩, ⟨-13377478796212906, -13377478578951225⟩, ⟨239992243750638218, 239992243967899530⟩,
    ⟨-12564013285420209, -12564013068158979⟩, ⟨223447837376133350, 223447837593394244⟩, ⟨-11855510095818610, -11855509878557784⟩,
    ⟨209038120650040615, 209038120867301133⟩, ⟨-11232885588243693, -11232885370983232⟩, ⟨196374985198982930, 196374985416243107⟩,
    ⟨-10681418012735907, -10681417795475777⟩, ⟨185159029665938094, 185159029883197961⟩, ⟨-10189568640293706, -10189568423033877⟩,
    ⟨175155585682315443, 175155585899575027⟩, ⟨-9748165617562867, -9748165400303314⟩
  ]

theorem mem_pMomsT_49152_18 :
    pMomsT_49152_18.length = 38 ∧
    ∀ p (hp : p < 38), (pMomsT_49152_18[p]'(by omega)).mem
      (∑ j ∈ Finset.Ico 68225 72321, (4 * normWeight 49152 j) * (((j : ℝ) - (70273 : ℝ)) / (2048 : ℝ)) ^ p) := by
  exact certify_regime1_block_tight (C := 49152) (a := 68225) (b := 72321) (jc := 70273) (W := 2048) (P := 38) (Dp := 12) (Dr := 10) (errTot := 108626544) (boxes := pMomsT_49152_18)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num [trialCellMidpoint, trialMesh])
    (by omega)
    (by norm_num [profSqErrBound, trialProfileValue, trialProfile, trialCellMidpoint, trialMesh, cNorm, iScale2])
    (by decide)

def pMomsT_46580_18 : List IBox2 :=
[
    ⟨5932659250859914704, 5932659251077207364⟩, ⟨-106903088294028287, -106903088076746395⟩, ⟨1978139523931509987, 1978139524148790678⟩,
    ⟨-64724997321688109, -64724997104411758⟩, ⟨1187052463617231829, 1187052463834507467⟩, ⟨-46647606552579816, -46647606335306954⟩,
    ⟨847971636065803452, 847971636283075860⟩, ⟨-36604237787717217, -36604237570446837⟩, ⟨659578069555764541, 659578069773034623⟩,
    ⟨-30212840491411823, -30212840274143325⟩, ⟨539684540209166659, 539684540426434959⟩, ⟨-25787945955071431, -25787945737804421⟩,
    ⟨456677947605526409, 456677947822793290⟩, ⟨-22542979039026651, -22542978821760851⟩, ⟨395804573029725043, 395804573246990763⟩,
    ⟨-20061507965141896, -20061507747877102⟩, ⟨349253231934344815, 349253232151609563⟩, ⟨-18102436130539020, -18102435913275079⟩,
    ⟨312501475717679225, 312501475934943148⟩, ⟨-16516510945243045, -16516510727979835⟩, ⟨282749599310656400, 282749599527919611⟩,
    ⟨-15206392496984776, -15206392279722201⟩, ⟨258171656588927944, 258171656806190534⟩, ⟨-14105888911683101, -14105888694421084⟩,
    ⟨237525974346906429, 237525974564168474⟩, ⟨-13168420277261017, -13168420059999493⟩, ⟨219938764447694028, 219938764664955589⟩,
    ⟨-12360256031806273, -12360255814545189⟩, ⟨204777272339586724, 204777272556847852⟩, ⟨-11656370091488215, -11656369874227525⟩,
    ⟨191572027523282305, 191572027740543043⟩, ⟨-11037803179056189, -11037802961795855⟩, ⟨179967365534071142, 179967365751331529⟩,
    ⟨-10489929481830294, -10489929264570283⟩, ⟨169688913204882675, 169688913422142742⟩, ⟨-10001285465558589, -10001285248298873⟩,
    ⟨160521618878942231, 160521619096202005⟩, ⟨-9562759047549861, -9562758830290415⟩
  ]

theorem mem_pMomsT_46580_18 :
    pMomsT_46580_18.length = 38 ∧
    ∀ p (hp : p < 38), (pMomsT_46580_18[p]'(by omega)).mem
      (∑ j ∈ Finset.Ico 68225 72321, (4 * normWeight 46580 j) * (((j : ℝ) - (70273 : ℝ)) / (2048 : ℝ)) ^ p) := by
  exact certify_regime1_block_tight (C := 46580) (a := 68225) (b := 72321) (jc := 70273) (W := 2048) (P := 38) (Dp := 12) (Dr := 10) (errTot := 108626544) (boxes := pMomsT_46580_18)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num [trialCellMidpoint, trialMesh])
    (by omega)
    (by norm_num [profSqErrBound, trialProfileValue, trialProfile, trialCellMidpoint, trialMesh, cNorm, iScale2])
    (by decide)

def pMomsT_68225_19 : List IBox2 :=
[
    ⟨9139069269337518993, 9139069269529420156⟩, ⟨-104642948459902291, -104642948268007346⟩, ⟨3046899982686449272, 3046899982878340651⟩,
    ⟨-63681580741489305, -63681580549600530⟩, ⟨1828297344086279717, 1828297344278166354⟩, ⟨-46125778403683304, -46125778211798309⟩,
    ⟨1305999016956382286, 1305999017148265798⟩, ⟨-36372228854670456, -36372228662788116⟩, ⟨1015819205999264185, 1015819206191145417⟩,
    ⟨-30165282998460051, -30165282806579707⟩, ⟨831153186526381343, 831153186718260821⟩, ⟨-25868096246407893, -25868096054529120⟩,
    ⟨703304408156489935, 703304408348368009⟩, ⟨-22716787635016153, -22716787443138652⟩, ⟨609546948410041017, 609546948601917940⟩,
    ⟨-20306941170684738, -20306940978808293⟩, ⟨537849074743005319, 537849074934881277⟩, ⟨-18404417329533742, -18404417137658189⟩,
    ⟨481244877678497042, 481244877870372179⟩, ⟨-16864270577401223, -16864270385526434⟩, ⟨435422040814184572, 435422041006059000⟩,
    ⟨-15591970111780929, -15591969919906803⟩, ⟨397568136375136514, 397568136567010324⟩, ⟨-14523234346103589, -14523234154230044⟩,
    ⟨365770685951476406, 365770686143349673⟩, ⟨-13612827701033399, -13612827509160368⟩, ⟨338683854705936635, 338683854897809418⟩,
    ⟨-12827993132526011, -12827992940653437⟩, ⟨315333062052894200, 315333062244766552⟩, ⟨-12144426867373188, -12144426675501023⟩,
    ⟨294995225207553225, 294995225399425189⟩, ⟨-11543716848890247, -11543716657018453⟩, ⟨277122549573999506, 277122549765871120⟩,
    ⟨-11011659416675339, -11011659224803879⟩, ⟨261292447579560180, 261292447771431474⟩, ⟨-10537121920111937, -10537121728240783⟩,
    ⟨247173699707668381, 247173699899539384⟩, ⟨-10111255291976456, -10111255100105582⟩
  ]

theorem mem_pMomsT_68225_19 :
    pMomsT_68225_19.length = 38 ∧
    ∀ p (hp : p < 38), (pMomsT_68225_19[p]'(by omega)).mem
      (∑ j ∈ Finset.Ico 72321 76417, (4 * normWeight 68225 j) * (((j : ℝ) - (74369 : ℝ)) / (2048 : ℝ)) ^ p) := by
  exact certify_regime1_block_tight (C := 68225) (a := 72321) (b := 76417) (jc := 74369) (W := 2048) (P := 38) (Dp := 12) (Dr := 10) (errTot := 95932160) (boxes := pMomsT_68225_19)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num [trialCellMidpoint, trialMesh])
    (by omega)
    (by norm_num [profSqErrBound, trialProfileValue, trialProfile, trialCellMidpoint, trialMesh, cNorm, iScale2])
    (by decide)

def pMomsT_49152_19 : List IBox2 :=
[
    ⟨5860217680384762818, 5860217680576665436⟩, ⟨-100038486537390478, -100038486345496726⟩, ⟨1953922060852609768, 1953922061044500733⟩,
    ⟨-60598500996829049, -60598500804941176⟩, ⟨1172502760066190614, 1172502760258076713⟩, ⟨-43694777503688157, -43694777311803893⟩,
    ⟨837570719993884687, 837570720185767681⟩, ⟨-34303514345938892, -34303514154057166⟩, ⟨651483966111914065, 651483966303794823⟩,
    ⟨-28327123272461404, -28327123080581594⟩, ⟨533059258666346684, 533059258858225727⟩, ⟨-24189555831641549, -24189555639763246⟩,
    ⟨451069974111345325, 451069974303223003⟩, ⟨-21155303841302825, -21155303649425745⟩, ⟨390942867080435036, 390942867272311594⟩,
    ⟨-18834972714856809, -18834972522980746⟩, ⟨344962346845209824, 344962347037085446⟩, ⟨-17003119777512438, -17003119585637234⟩,
    ⟨308661331610399279, 308661331802274104⟩, ⟨-15520183384141220, -15520183192266752⟩, ⟨279274402767972187, 279274402959846325⟩,
    ⟨-14295144032867522, -14295143840993694⟩, ⟨254997981378160557, 254997981570034096⟩, ⟨-13266107861319964, -13266107669446697⟩,
    ⟨234605607656838730, 234605607848711742⟩, ⟨-12389519564650628, -12389519372777857⟩, ⟨217234201474640934, 217234201666513477⟩,
    ⟨-11633838864523408, -11633838672651078⟩, ⟨202258763783837259, 202258763975709384⟩, ⟨-10975664759306395, -10975664567434462⟩,
    ⟨189215579100834001, 189215579292705749⟩, ⟨-10397269116833433, -10397268924961857⟩, ⟨177753343446775588, 177753343638646996⟩,
    ⟨-9884975880197743, -9884975688326492⟩, ⟨167601047888321175, 167601048080192273⟩, ⟨-9428065929068678, -9428065737197722⟩,
    ⟨158546277903258615, 158546278095129430⟩, ⟨-9018018902094601, -9018018710223916⟩
  ]

theorem mem_pMomsT_49152_19 :
    pMomsT_49152_19.length = 38 ∧
    ∀ p (hp : p < 38), (pMomsT_49152_19[p]'(by omega)).mem
      (∑ j ∈ Finset.Ico 72321 76417, (4 * normWeight 49152 j) * (((j : ℝ) - (74369 : ℝ)) / (2048 : ℝ)) ^ p) := by
  exact certify_regime1_block_tight (C := 49152) (a := 72321) (b := 76417) (jc := 74369) (W := 2048) (P := 38) (Dp := 12) (Dr := 10) (errTot := 95932160) (boxes := pMomsT_49152_19)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num [trialCellMidpoint, trialMesh])
    (by omega)
    (by norm_num [profSqErrBound, trialProfileValue, trialProfile, trialCellMidpoint, trialMesh, cNorm, iScale2])
    (by decide)

def pMomsT_46580_19 : List IBox2 :=
[
    ⟨5322768669564455682, 5322768669756356024⟩, ⟨-99283751704637230, -99283751512742659⟩, ⟨1774767900622487442, 1774767900814378235⟩,
    ⟨-60093141692178411, -60093141500289952⟩, ⟨1065008980332328061, 1065008980524214242⟩, ⟨-43296302917828229, -43296302725943508⟩,
    ⟨760788859634311132, 760788859826194270⟩, ⟨-33964423497749197, -33964423305867098⟩, ⟨591764393886024624, 591764394077905541⟩,
    ⟨-28025823533920282, -28025823342040155⟩, ⟨484197551354035395, 484197551545914598⟩, ⟨-23914419900336631, -23914419708458054⟩,
    ⟨409725270517828416, 409725270709706248⟩, ⟨-20899355105114260, -20899354913236939⟩, ⟨355110642264976282, 355110642456852988⟩,
    ⟨-18593696777510914, -18593696585634634⟩, ⟨313345551056612702, 313345551248488463⟩, ⟨-16773427776283855, -16773427584408455⟩,
    ⟨280372507428580834, 280372507620455791⟩, ⟨-15299868949993890, -15299868758119244⟩, ⟨253679650662504485, 253679650854378749⟩,
    ⟨-14082576347381027, -14082576155507034⟩, ⟨231628766060886529, 231628766252760186⟩, ⟨-13060047487011219, -13060047295137799⟩,
    ⟨213105841756748978, 213105841948622102⟩, ⟨-12189002484206363, -12189002292333449⟩, ⟨197326927777487307, 197326927969359958⟩,
    ⟨-11438100505316561, -11438100313444099⟩, ⟨183724326312296969, 183724326504169196⟩, ⟨-10784088525426003, -10784088333553944⟩,
    ⟨171876835756510619, 171876835948382466⟩, ⟨-10209350517032612, -10209350325160918⟩, ⟨161465359654214390, 161465359846085892⟩,
    ⟨-9700296904721328, -9700296712849965⟩, ⟨152243734902249245, 152243735094120433⟩, ⟨-9246276351480467, -9246276159609405⟩,
    ⟨144019020756024322, 144019020947895224⟩, ⟨-8838822375385666, -8838822183514880⟩
  ]

theorem mem_pMomsT_46580_19 :
    pMomsT_46580_19.length = 38 ∧
    ∀ p (hp : p < 38), (pMomsT_46580_19[p]'(by omega)).mem
      (∑ j ∈ Finset.Ico 72321 76417, (4 * normWeight 46580 j) * (((j : ℝ) - (74369 : ℝ)) / (2048 : ℝ)) ^ p) := by
  exact certify_regime1_block_tight (C := 46580) (a := 72321) (b := 76417) (jc := 74369) (W := 2048) (P := 38) (Dp := 12) (Dr := 10) (errTot := 95932160) (boxes := pMomsT_46580_19)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num [trialCellMidpoint, trialMesh])
    (by omega)
    (by norm_num [profSqErrBound, trialProfileValue, trialProfile, trialCellMidpoint, trialMesh, cNorm, iScale2])
    (by decide)

def pMomsT_68225_20 : List IBox2 :=
[
    ⟨8545719383095778689, 8545719383266475346⟩, ⟨-97582711469574013, -97582711298887669⟩, ⟨2849050848294813869, 2849050848465497882⟩,
    ⟨-59386914861124739, -59386914690444694⟩, ⟨1709569743850371567, 1709569744021050209⟩, ⟨-43016525968404591, -43016525797728410⟩,
    ⟨1221185729365284714, 1221185729535959939⟩, ⟨-33921598890542073, -33921598719868604⟩, ⟨949848995091849712, 949848995262522486⟩,
    ⟨-28133802479548115, -28133802308876685⟩, ⟨777174809993006781, 777174810163677685⟩, ⟨-24126809240106123, -24126809069436295⟩,
    ⟨657628466772506763, 657628466943176180⟩, ⟨-21188316489258231, -21188316318589701⟩, ⟨569959679318561601, 569959679489229804⟩,
    ⟨-18941215902186332, -18941215731518879⟩, ⟨502917980151476325, 502917980322143514⟩, ⟨-17167178370553896, -17167178199887351⟩,
    ⟨449989792619549915, 449989792790216244⟩, ⟨-15731046124719780, -15731045954054013⟩, ⟨407142826860304126, 407142827030969714⟩,
    ⟨-14544671886517643, -14544671715852551⟩, ⟨371747287119345055, 371747287290009998⟩, ⟨-13548114981585999, -13548114810921498⟩,
    ⟨342014888245942978, 342014888416607353⟩, ⟨-12699194616752438, -12699194446088460⟩, ⟨316687192773622833, 316687192944286705⟩,
    ⟨-11967365878759844, -11967365708096331⟩, ⟨294852909201607582, 294852909372271006⟩, ⟨-11329966281581546, -11329966110918451⟩,
    ⟨275835912032423875, 275835912203086896⟩, ⟨-10769827187275415, -10769827016612696⟩, ⟨259123980956147442, 259123981126810097⟩,
    ⟨-10273704157506290, -10273703986843912⟩, ⟨244321971822185719, 244321971992848043⟩, ⟨-9831216373729760, -9831216203067692⟩,
    ⟨231120175105562546, 231120175276224568⟩, ⟨-9434112385553180, -9434112214891396⟩
  ]

theorem mem_pMomsT_68225_20 :
    pMomsT_68225_20.length = 38 ∧
    ∀ p (hp : p < 38), (pMomsT_68225_20[p]'(by omega)).mem
      (∑ j ∈ Finset.Ico 76417 80513, (4 * normWeight 68225 j) * (((j : ℝ) - (78465 : ℝ)) / (2048 : ℝ)) ^ p) := by
  exact certify_regime1_block_tight (C := 68225) (a := 76417) (b := 80513) (jc := 78465) (W := 2048) (P := 38) (Dp := 12) (Dr := 10) (errTot := 85327566) (boxes := pMomsT_68225_20)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num [trialCellMidpoint, trialMesh])
    (by omega)
    (by norm_num [profSqErrBound, trialProfileValue, trialProfile, trialCellMidpoint, trialMesh, cNorm, iScale2])
    (by decide)

def pMomsT_49152_20 : List IBox2 :=
[
    ⟨5288614583368868174, 5288614583539559366⟩, ⟨-93334880394550632, -93334880223867515⟩, ⟨1763325866940383546, 1763325867111065370⟩,
    ⟨-56519976163951247, -56519975993273437⟩, ⟨1058128015600906151, 1058128015771583384⟩, ⟨-40741444804916584, -40741444634242133⟩,
    ⟨755867081876225131, 755867082046899311⟩, ⟨-31975343814705740, -31975343644033688⟩, ⟨587932624095704147, 587932624266376089⟩,
    ⟨-26396807501820164, -26396807331149937⟩, ⟨481060114873364943, 481060115044035155⟩, ⟨-22534690209059452, -22534690038390671⟩,
    ⟨407068877455399210, 407068877626068035⟩, ⟨-19702441783072230, -19702441612404627⟩, ⟨352807211169115552, 352807211339783238⟩,
    ⟨-17536588011324846, -17536587840658224⟩, ⟨311312150765631745, 311312150936298474⟩, ⟨-15826693415827780, -15826693245161990⟩,
    ⟨278552365142577992, 278552365313243906⟩, ⟨-14442486860718746, -14442486690053670⟩, ⟨252032196427164637, 252032196597829848⟩,
    ⟨-13299008058076745, -13299007887412290⟩, ⟨230124002240330845, 230124002410995441⟩, ⟨-12338483518867276, -12338483348203366⟩,
    ⟨211720962930151053, 211720963100815109⟩, ⟨-11520257525648098, -11520257354984671⟩, ⟨196044191555768897, 196044191726432472⟩,
    ⟨-10814889542574983, -10814889371911986⟩, ⟨182529657802384125, 182529657973047271⟩, ⟨-10200536468384999, -10200536297722390⟩,
    ⟨170758881868845544, 170758882039508304⟩, ⟨-9660650416519483, -9660650245857222⟩, ⟨160414829780294656, 160414829950957067⟩,
    ⟨-9182465817677497, -9182465647015553⟩, ⟨151252929840394776, 151252930011056868⟩, ⟨-8755977185687643, -8755977015025988⟩,
    ⟨143081488869616783, 143081489040278586⟩, ⟨-8373231413131781, -8373231242470390⟩
  ]

theorem mem_pMomsT_49152_20 :
    pMomsT_49152_20.length = 38 ∧
    ∀ p (hp : p < 38), (pMomsT_49152_20[p]'(by omega)).mem
      (∑ j ∈ Finset.Ico 76417 80513, (4 * normWeight 49152 j) * (((j : ℝ) - (78465 : ℝ)) / (2048 : ℝ)) ^ p) := by
  exact certify_regime1_block_tight (C := 49152) (a := 76417) (b := 80513) (jc := 78465) (W := 2048) (P := 38) (Dp := 12) (Dr := 10) (errTot := 85327566) (boxes := pMomsT_49152_20)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num [trialCellMidpoint, trialMesh])
    (by omega)
    (by norm_num [profSqErrBound, trialProfileValue, trialProfile, trialCellMidpoint, trialMesh, cNorm, iScale2])
    (by decide)

end TrialIHCertTightB1

end PrimeGap186
