import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHMomentsEngine

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertTightEngine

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

/-- Algebraic tail bound helper for `rhoBar_one_two_midpoint_bound_tight`. -/
private lemma rhoBar_one_two_taylor_tail {j : ℕ} {x R1 R2 : ℝ}
    (hj_pos : (0 : ℝ) < (j : ℝ)) (hx_pos : 0 < x) (hx_le : x ≤ 1 / 21)
    (h2jx : (2 * (j : ℝ) + 1) * x = 1)
    (hR1 : |R1| ≤ x ^ 4 / (4 * (1 - x))) (hR2 : |R2| ≤ x ^ 4 / (4 * (1 - x))) :
    |x ^ 2 / 6 - ((j : ℝ) + 1) * R1 + (j : ℝ) * R2| ≤ 1 / (20 * (j : ℝ) ^ 2) := by
  have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by linarith only [hj_pos]
  have htri : |x ^ 2 / 6 - ((j : ℝ) + 1) * R1 + (j : ℝ) * R2| ≤
      x ^ 2 / 6 + ((j : ℝ) + 1) * |R1| + (j : ℝ) * |R2| := by
    calc |x ^ 2 / 6 - ((j : ℝ) + 1) * R1 + (j : ℝ) * R2|
        ≤ |x ^ 2 / 6 - ((j : ℝ) + 1) * R1| + |(j : ℝ) * R2| := abs_add_le _ _
      _ ≤ (|x ^ 2 / 6| + |((j : ℝ) + 1) * R1|) + |(j : ℝ) * R2| :=
            add_le_add (abs_sub _ _) le_rfl
      _ = x ^ 2 / 6 + ((j : ℝ) + 1) * |R1| + (j : ℝ) * |R2| := by
            rw [abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 6), abs_mul, abs_mul,
              abs_of_pos hj1_pos, abs_of_pos hj_pos]
  have hrem_sum : ((j : ℝ) + 1) * |R1| + (j : ℝ) * |R2| ≤ x ^ 3 / (4 * (1 - x)) := by
    have h1' := mul_le_mul_of_nonneg_left hR1 hj1_pos.le
    have h2' := mul_le_mul_of_nonneg_left hR2 hj_pos.le
    have hcomb : ((j : ℝ) + 1) * (x ^ 4 / (4 * (1 - x))) + (j : ℝ) * (x ^ 4 / (4 * (1 - x))) =
        x ^ 3 / (4 * (1 - x)) := by
      have : ((j : ℝ) + 1) * x ^ 4 + (j : ℝ) * x ^ 4 = ((2 * (j : ℝ) + 1) * x) * x ^ 3 := by ring
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, this, h2jx, one_mul]
    exact (add_le_add h1' h2').trans_eq hcomb
  have hrem_x2 : x ^ 3 / (4 * (1 - x)) ≤ x ^ 2 / 30 := by
    rw [div_le_div_iff₀ (by linarith only [hx_le]) (by norm_num)]
    have hx3 : x ^ 3 = x ^ 2 * x := by ring
    rw [hx3]
    have h1 : 30 * x ≤ 4 * (1 - x) := by linarith only [hx_le]
    have h2 : 0 ≤ x ^ 2 := sq_nonneg x
    nlinarith only [h1, h2]
  have hx2_le : x ^ 2 * (1 / 5 : ℝ) ≤ 1 / (20 * (j : ℝ) ^ 2) := by
    have h1mx : (0 : ℝ) < (2 * (j : ℝ) + 1) ^ 2 := by positivity
    have hx_eq : x = 1 / (2 * (j : ℝ) + 1) := by
      rw [eq_div_iff (by linarith only [hj_pos])]
      rw [mul_comm]; exact h2jx
    rw [hx_eq, div_pow, one_pow, mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hj_pos]
  calc |x ^ 2 / 6 - ((j : ℝ) + 1) * R1 + (j : ℝ) * R2|
      ≤ x ^ 2 / 6 + ((j : ℝ) + 1) * |R1| + (j : ℝ) * |R2| := htri
    _ = x ^ 2 / 6 + (((j : ℝ) + 1) * |R1| + (j : ℝ) * |R2|) := by ring
    _ ≤ x ^ 2 / 6 + x ^ 3 / (4 * (1 - x)) := add_le_add le_rfl hrem_sum
    _ ≤ x ^ 2 / 6 + x ^ 2 / 30 := add_le_add le_rfl hrem_x2
    _ = x ^ 2 * (1 / 5 : ℝ) := by ring
    _ ≤ 1 / (20 * (j : ℝ) ^ 2) := hx2_le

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
  exact rhoBar_one_two_taylor_tail hj_pos hx_pos hx_le h2jx hR1 hR2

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
        unfold s; rw [abs_div, abs_of_pos (Nat.cast_pos.mpr hW : (0 : ℝ) < (W : ℝ)), div_le_one (Nat.cast_pos.mpr hW : (0 : ℝ) < (W : ℝ))]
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
        unfold s; rw [abs_div, abs_of_pos (Nat.cast_pos.mpr hW : (0 : ℝ) < (W : ℝ)), div_le_one (Nat.cast_pos.mpr hW : (0 : ℝ) < (W : ℝ))]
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

end TrialIHCertTightEngine

end PrimeGap186
