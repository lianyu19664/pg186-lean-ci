import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCapEngineA

open scoped BigOperators

namespace PrimeGap186

section TrialJCertCapEngineB

/-- Euler-Maclaurin constant-shifted midpoint bound for `rhoBar C j` on `[a, b) ⊆ [C, 2*C)`. -/
private lemma rhoBar_em_shift_bound {a j jc W : ℕ} (ha : 0 < a) (haj : a ≤ j) (hajc : a ≤ jc)
    (hdist : |(j : ℝ) - (jc : ℝ)| ≤ (W : ℝ)) :
    |(1 / (2 * (j : ℝ) + 1)) ^ 2 / 6 - 1 / (6 * (2 * (jc : ℝ) + 1) ^ 2)| ≤ (W : ℝ) / (12 * (a : ℝ) ^ 3) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hA : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
  have hB : (0 : ℝ) < 2 * (jc : ℝ) + 1 := by positivity
  have hdiff_sq : (1 / (2 * (j : ℝ) + 1)) ^ 2 / 6 - 1 / (6 * (2 * (jc : ℝ) + 1) ^ 2) =
      (2 * ((jc : ℝ) - (j : ℝ)) * ((2 * (j : ℝ) + 1) + (2 * (jc : ℝ) + 1))) /
        (6 * (2 * (j : ℝ) + 1) ^ 2 * (2 * (jc : ℝ) + 1) ^ 2) := by
    field_simp [hA.ne', hB.ne']; ring
  have hden_pos : (0 : ℝ) < 6 * (2 * (j : ℝ) + 1) ^ 2 * (2 * (jc : ℝ) + 1) ^ 2 := by positivity
  rw [hdiff_sq, abs_div, abs_of_pos hden_pos]
  have hnum : |2 * ((jc : ℝ) - (j : ℝ)) * ((2 * (j : ℝ) + 1) + (2 * (jc : ℝ) + 1))| ≤
      2 * (W : ℝ) * ((2 * (j : ℝ) + 1) + (2 * (jc : ℝ) + 1)) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : (0 : ℝ) < (2 * (j : ℝ) + 1) + (2 * (jc : ℝ) + 1)), abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist (by norm_num)) (by positivity)
  have hja : 2 * (a : ℝ) ≤ 2 * (j : ℝ) + 1 := by have : (a : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr haj; linarith
  have hjca : 2 * (a : ℝ) ≤ 2 * (jc : ℝ) + 1 := by have : (a : ℝ) ≤ (jc : ℝ) := Nat.cast_le.mpr hajc; linarith
  have hdom : 2 * (W : ℝ) * ((2 * (j : ℝ) + 1) + (2 * (jc : ℝ) + 1)) /
      (6 * (2 * (j : ℝ) + 1) ^ 2 * (2 * (jc : ℝ) + 1) ^ 2) ≤ (W : ℝ) / (12 * (a : ℝ) ^ 3) := by
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    have h1 : (2 * (a : ℝ)) ^ 3 * ((2 * (j : ℝ) + 1) + (2 * (jc : ℝ) + 1)) ≤
        2 * (2 * (j : ℝ) + 1) ^ 2 * (2 * (jc : ℝ) + 1) ^ 2 := by
      have hAB1 : (2 * (a : ℝ)) ^ 3 * (2 * (j : ℝ) + 1) ≤ (2 * (j : ℝ) + 1) ^ 2 * (2 * (jc : ℝ) + 1) ^ 2 := by
        have hsq : (2 * (a : ℝ)) ^ 3 ≤ (2 * (j : ℝ) + 1) * (2 * (jc : ℝ) + 1) ^ 2 := by
          have hm := mul_le_mul hja (pow_le_pow_left₀ (by positivity) hjca 2) (by positivity) (by positivity)
          have heq : (2 * (a : ℝ)) * (2 * (a : ℝ)) ^ 2 = (2 * (a : ℝ)) ^ 3 := by ring
          linarith only [hm, heq]
        have hm2 := mul_le_mul_of_nonneg_right hsq hA.le
        have heq : ((2 * (j : ℝ) + 1) * (2 * (jc : ℝ) + 1) ^ 2) * (2 * (j : ℝ) + 1) = (2 * (j : ℝ) + 1) ^ 2 * (2 * (jc : ℝ) + 1) ^ 2 := by ring
        linarith only [hm2, heq]
      have hAB2 : (2 * (a : ℝ)) ^ 3 * (2 * (jc : ℝ) + 1) ≤ (2 * (j : ℝ) + 1) ^ 2 * (2 * (jc : ℝ) + 1) ^ 2 := by
        have hsq : (2 * (a : ℝ)) ^ 3 ≤ (2 * (j : ℝ) + 1) ^ 2 * (2 * (jc : ℝ) + 1) := by
          have hm := mul_le_mul (pow_le_pow_left₀ (by positivity) hja 2) hjca (by positivity) (by positivity)
          have heq : (2 * (a : ℝ)) ^ 2 * (2 * (a : ℝ)) = (2 * (a : ℝ)) ^ 3 := by ring
          linarith only [hm, heq]
        have hm2 := mul_le_mul_of_nonneg_right hsq hB.le
        have heq : ((2 * (j : ℝ) + 1) ^ 2 * (2 * (jc : ℝ) + 1)) * (2 * (jc : ℝ) + 1) = (2 * (j : ℝ) + 1) ^ 2 * (2 * (jc : ℝ) + 1) ^ 2 := by ring
        linarith only [hm2, heq]
      have h1_lhs : (2 * (a : ℝ)) ^ 3 * ((2 * (j : ℝ) + 1) + (2 * (jc : ℝ) + 1)) =
          (2 * (a : ℝ)) ^ 3 * (2 * (j : ℝ) + 1) + (2 * (a : ℝ)) ^ 3 * (2 * (jc : ℝ) + 1) := by ring
      linarith only [h1_lhs, hAB1, hAB2]
    have hW3 : (0 : ℝ) ≤ 3 * (W : ℝ) := by positivity
    have hmW := mul_le_mul_of_nonneg_left h1 hW3
    have hL : 2 * (W : ℝ) * ((2 * (j : ℝ) + 1) + (2 * (jc : ℝ) + 1)) * (12 * (a : ℝ) ^ 3) =
        3 * (W : ℝ) * ((2 * (a : ℝ)) ^ 3 * ((2 * (j : ℝ) + 1) + (2 * (jc : ℝ) + 1))) := by ring
    have hR : (W : ℝ) * (6 * (2 * (j : ℝ) + 1) ^ 2 * (2 * (jc : ℝ) + 1) ^ 2) =
        3 * (W : ℝ) * (2 * (2 * (j : ℝ) + 1) ^ 2 * (2 * (jc : ℝ) + 1) ^ 2) := by ring
    linarith only [hmW, hL, hR]
  exact (div_le_div_of_nonneg_right hnum hden_pos.le).trans hdom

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
  have hshift : |x ^ 2 / 6 - 1 / (6 * (2 * (jc : ℝ) + 1) ^ 2)| ≤ (W : ℝ) / (12 * (a : ℝ) ^ 3) :=
    rhoBar_em_shift_bound (by omega) hj.1 hajc hdist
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
    convert hm using 1; push_cast; field_simp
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
private lemma one_sub_log_AB_bound {A B u : ℝ} (hA : 0 < A) (hB : |B| < A) (hu : |u| ≤ 1)
    {D : ℕ} (hD : 1 ≤ D) :
    |(1 - Real.log (A + B * u)) -
      ((1 - Real.log A) + ∑ k ∈ Finset.Ico 1 D, ((-1 : ℝ) ^ k * (B / A) ^ k / (k : ℝ)) * u ^ k)| ≤
      (|B| / A) ^ D / ((D : ℝ) * (1 - |B| / A)) := by
  set x : ℝ := (B / A) * u
  set r : ℝ := |B| / A
  have hr0 : 0 ≤ r := div_nonneg (abs_nonneg B) hA.le
  have hr1 : r < 1 := (div_lt_one hA).mpr hB
  have hx : |x| ≤ r := by
    dsimp [x, r]; rw [abs_mul, abs_div, abs_of_pos hA]
    exact (mul_le_mul_of_nonneg_left hu hr0).trans_eq (mul_one _)
  have hx1 : |x| < 1 := lt_of_le_of_lt hx hr1
  have h1x : 0 < 1 + x := by linarith only [(abs_le.mp hx).1, hr1]
  have harg : A + B * u = A * (1 + x) := by dsimp [x]; field_simp [hA.ne']
  have hlog : Real.log (A + B * u) = Real.log A + Real.log (1 + x) := by
    rw [harg, Real.log_mul hA.ne' h1x.ne']
  have hsum : ∑ k ∈ Finset.Ico 1 D, ((-1 : ℝ) ^ k * (B / A) ^ k / (k : ℝ)) * u ^ k =
      -∑ j ∈ Finset.range (D - 1), (-1 : ℝ) ^ j * x ^ (j + 1) / ((j + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [Finset.mem_Ico] at hk
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1]; dsimp [x]
      have hpow : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
        conv_lhs => rw [← hk1, pow_succ]
        ring
      rw [hpow, mul_pow]; ring
  have hdiff : (1 - Real.log (A + B * u)) -
      ((1 - Real.log A) + ∑ k ∈ Finset.Ico 1 D, ((-1 : ℝ) ^ k * (B / A) ^ k / (k : ℝ)) * u ^ k) =
      -(Real.log (1 + x) - ∑ j ∈ Finset.range (D - 1), (-1 : ℝ) ^ j * x ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) := by
    rw [hlog, hsum]; ring
  rw [hdiff, abs_neg]
  have h1r : 0 < 1 - r := by linarith only [hr1]
  cases hD_eq : D - 1 with
  | zero =>
      have hD1 : D = 1 := by omega
      subst hD1
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_one, Nat.cast_one, one_mul]
      rw [abs_le]
      constructor
      · have hlog_neg : -Real.log (1 + x) ≤ -x / (1 + x) := by
          have h := Real.log_le_sub_one_of_pos (div_pos one_pos h1x)
          rw [Real.log_div one_ne_zero h1x.ne', Real.log_one, zero_sub] at h
          have heq : 1 / (1 + x) - 1 = -x / (1 + x) := by field_simp [h1x.ne']; ring
          linarith only [h, heq]
        have hbd2 : -x / (1 + x) ≤ r / (1 - r) := by
          rw [div_le_div_iff₀ h1x h1r]
          have h1 : -x ≤ r := by linarith only [(abs_le.mp hx).1]
          have h2 : 1 - r ≤ 1 + x := by linarith only [(abs_le.mp hx).1]
          nlinarith only [h1, h2, hr0, h1r]
        linarith only [hlog_neg, hbd2]
      · have hlog_pos : Real.log (1 + x) ≤ x := by linarith only [Real.log_le_sub_one_of_pos h1x]
        have hxr : x ≤ r := (abs_le.mp hx).2
        have hrr : r ≤ r / (1 - r) := by rw [le_div_iff₀ h1r]; nlinarith only [hr0, hr1]
        linarith only [hlog_pos, hxr, hrr]
  | succ P =>
      have hD_P : D = P + 2 := by omega
      have hbd := log_one_add_sub_taylor_abs_le hx1 P
      rw [hD_P]
      refine hbd.trans ?_
      have hnum : |x| ^ (P + 2) ≤ r ^ (P + 2) := pow_le_pow_left₀ (abs_nonneg _) hx (P + 2)
      have hP2_pos : (0 : ℝ) < ((P + 2 : ℕ) : ℝ) := by positivity
      have hden : ((P + 2 : ℕ) : ℝ) * (1 - r) ≤ ((P + 2 : ℕ) : ℝ) * (1 - |x|) :=
        mul_le_mul_of_nonneg_left (by linarith only [hx]) hP2_pos.le
      exact div_le_div₀ (pow_nonneg hr0 (P + 2)) hnum (mul_pos hP2_pos h1r) hden


private def pTailScale8 : IBox :=
  IBox.ofRat (8 * 2742997 * 10000000000000000) (258046918656 * 212181325411832)

private lemma pTailScale8_mem : pTailScale8.mem (8 * ((trialMesh : ℝ) / (cNorm : ℝ))) := by
  have h1 := IBox.mem_ofRat (8 * 2742997 * 10000000000000000) (by decide : (0 : ℤ) < 258046918656 * 212181325411832)
  have heq : ((8 * 2742997 * 10000000000000000 : ℤ) : ℝ) / ((258046918656 * 212181325411832 : ℤ) : ℝ) =
      8 * ((trialMesh : ℝ) / (cNorm : ℝ)) := by unfold trialMesh cNorm; push_cast; ring
  rwa [heq] at h1

private lemma pTailB2_of {jc : ℕ}
    (hA2 : 0 < ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).lo)
    (homr2 : 0 < ((IBox.ofInt 1).sub (((IBox.ofRat ((1400 : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 907 5)).mulFast
      ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).invPos)).lo) :
    ((907 / 5 : ℝ) * ((1400 : ℝ) * (trialMesh : ℝ))) < 1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ) := by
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

private lemma pTailDist_of {a b jc : ℕ} (hjlo : jc ≤ a + 1400) (hjhi : b ≤ jc + 1401) :
    ∀ j ∈ Finset.Ico a b, |(j : ℝ) - (jc : ℝ)| ≤ (1400 : ℝ) := by
  intro j hj; rw [Finset.mem_Ico] at hj; rw [abs_le]
  have h1 : (a : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj.1
  have h2 : (j : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ b)
  have h3 : (jc : ℝ) ≤ (a : ℝ) + 1400 := by exact_mod_cast hjlo
  have h4 : (b : ℝ) ≤ (jc : ℝ) + 1401 := by exact_mod_cast hjhi
  constructor <;> linarith

private lemma mem_pTailBlock_mode0 {C mode a b jc : ℕ} {logLo logHi : ℤ} {target : List IBox}
    (hok : checkPTailBlock C mode a b jc logLo logHi target = true)
    (hm0 : mode = 0)
    {f : ℕ → ℝ}
    (hf0 : mode = 0 → ∀ j ∈ Finset.Ico a b, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2) :
    a ≤ b ∧ jc ≤ 98264 ∧ jc ≤ a + 1400 ∧ b ≤ jc + 1401 ∧ target.length = 36 ∧
    ∀ r < 36, (target.getD r (IBox.ofInt 0)).mem
      (∑ j ∈ Finset.Ico a b, (8 * f j) * (((j : ℝ) - (jc : ℝ)) / 1400) ^ r) := by
  unfold checkPTailBlock at hok
  simp only [hm0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
  rcases hok with ⟨⟨hgeom_b, _⟩, hcmp⟩
  rcases of_decide_eq_true hgeom_b with ⟨hab, _, hjc98, hjlo, hjhi, htlen, hA1, hA2, hD1, hD2, hD1sq, hD2sq, homr2⟩
  refine ⟨le_of_lt hab, hjc98, hjlo, hjhi, htlen, fun r hr => ?_⟩
  have hB2_lt := pTailB2_of hA2 homr2
  have herr_mem := IBox.mem_mulFast pTailScale8_mem (mem_profSqPolyErrBox jc 1400 15 hA1 hA2 hD1 hD2 hD1sq hD2sq)
  have herr_nn : (0 : ℤ) ≤ (pTailScale8.mulFast (profSqPolyErrBox jc 1400 15)).hi := by
    have hpnn : 0 ≤ profSqPolyErr jc 1400 15 :=
      (abs_nonneg _).trans (trialProfileValue_sq_poly_approx (by decide) hB2_lt (j := jc) (by simp))
    have h2 := (mul_nonneg (by have := trialMesh_pos; have := cNorm_pos; positivity) hpnn).trans herr_mem.2
    rw [le_div_iff₀ iScale_pos, zero_mul] at h2; exact_mod_cast h2
  have hrm := mem_subBlockRawMoms (jc_sub := jc) (W_sub := 1400) (jc_sup := jc) (f := f) (le_of_lt hab) (by decide) (pTailDist_of hjlo hjhi)
    (PolyMem.scale (by simpa using IBox.mem_ofInt 8) (mem_normWeightLtCPolyBox jc 1400 15 hA1 hA2))
    herr_nn (fun j hj => by
      have hpsq := trialProfileValue_sq_poly_approx (D := 15) (by decide) hB2_lt (pTailDist_of hjlo hjhi j hj)
      have hfeq : 8 * f j - evalPoly (polyScale 8 (polyScale ((trialMesh : ℝ) / (cNorm : ℝ)) (profSqPoly jc 1400 15)))
            (((j : ℝ) - (jc : ℝ)) / 1400) =
          (8 * ((trialMesh : ℝ) / (cNorm : ℝ))) *
            ((trialProfileValue j : ℝ) ^ 2 - evalPoly (profSqPoly jc 1400 15) (((j : ℝ) - (jc : ℝ)) / 1400)) := by
        rw [hf0 hm0 j hj, evalPoly_polyScale, evalPoly_polyScale]; ring
      simp only [Nat.cast_ofNat]
      rw [hfeq, abs_mul, abs_of_pos (by have := trialMesh_pos; have := cNorm_pos; positivity)]
      exact (mul_le_mul_of_nonneg_left hpsq (by have := trialMesh_pos; have := cNorm_pos; positivity)).trans herr_mem.2) r hr
  have hok_r := of_decide_eq_true (List.all_eq_true.mp hcmp r (List.mem_range.mpr hr))
  exact ⟨(div_le_div_of_nonneg_right (Int.cast_le.mpr hok_r.1) iScale_pos.le).trans hrm.1,
    hrm.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hok_r.2) iScale_pos.le)⟩

private lemma mem_pTailBlock_mode1 {C mode a b jc : ℕ} {logLo logHi : ℤ} {target : List IBox}
    (hC : 35265 ≤ C) (hok : checkPTailBlock C mode a b jc logLo logHi target = true)
    (hm0 : mode ≠ 0) (hm1 : mode = 1)
    {f : ℕ → ℝ}
    (hf1 : mode = 1 → ∀ j ∈ Finset.Ico a b, f j = rhoBar C j * (((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)) :
    a ≤ b ∧ jc ≤ 98264 ∧ jc ≤ a + 1400 ∧ b ≤ jc + 1401 ∧ target.length = 36 ∧
    ∀ r < 36, (target.getD r (IBox.ofInt 0)).mem
      (∑ j ∈ Finset.Ico a b, (8 * f j) * (((j : ℝ) - (jc : ℝ)) / 1400) ^ r) := by
  unfold checkPTailBlock at hok
  have hm0b : (mode == 0) = false := beq_false_of_ne hm0
  have hm1b : (mode == 1) = true := beq_iff_eq.mpr hm1
  simp only [hm0b, hm1b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
  rcases hok with ⟨⟨hgeom_b, hmid_b⟩, hcmp⟩
  rcases of_decide_eq_true hgeom_b with ⟨hab, _, hjc98, hjlo, hjhi, htlen, hA1, hA2, hD1, hD2, hD1sq, hD2sq, homr2⟩
  rcases of_decide_eq_true hmid_b with ⟨haC, hb2C, hajc, hWa, hApos, hrden_a, hllo_nn, hllo_le, hlhi_sm, heLo_le, heHi_ge⟩
  refine ⟨le_of_lt hab, hjc98, hjlo, hjhi, htlen, fun r hr => ?_⟩
  have hB2_lt := pTailB2_of hA2 homr2
  have hC_pos : 0 < C := by omega
  have ha_pos : 0 < a := by omega
  have hAr_pos : (0 : ℝ) < ((jc : ℝ) + 1 / 2) / (C : ℝ) := by positivity
  have hA_mem : (IBox.ofRat (2 * (jc : ℤ) + 1) (2 * (C : ℤ))).mem (((jc : ℝ) + 1 / 2) / (C : ℝ)) := by
    have hm := IBox.mem_ofRat (2 * (jc : ℤ) + 1) (by positivity : (0 : ℤ) < 2 * (C : ℤ))
    convert hm using 1; push_cast; field_simp
  have hB_mem : (IBox.ofRat (1400 : ℤ) (C : ℤ)).mem ((1400 : ℝ) / (C : ℝ)) := by
    have hm := IBox.mem_ofRat (1400 : ℤ) (by positivity : (0 : ℤ) < (C : ℤ))
    convert hm using 1
  have hlogA_mem : (⟨logLo, logHi⟩ : IBox).mem (Real.log (((jc : ℝ) + 1 / 2) / (C : ℝ))) := by
    refine IBox.mem_log_of_expTaylor20 hAr_pos hllo_nn (hllo_le.trans hlhi_sm) (hllo_nn.trans hllo_le) hlhi_sm ?_ ?_
    · have h1 : (((⟨logLo, logLo⟩ : IBox).expTaylor20).hi : ℝ) * (2 * (C : ℝ)) ≤ (2 * (jc : ℝ) + 1) * (iScale : ℝ) := by exact_mod_cast heLo_le
      have hC2 : (0 : ℝ) < 2 * (C : ℝ) := by positivity
      rw [div_le_iff₀ iScale_pos]
      have h2 : (2 * (jc : ℝ) + 1) / (2 * (C : ℝ)) = ((jc : ℝ) + 1 / 2) / (C : ℝ) := by field_simp
      rw [← h2, div_mul_eq_mul_div, le_div_iff₀ hC2]; linarith
    · have h1 : (2 * (jc : ℝ) + 1) * (iScale : ℝ) ≤ (((⟨logHi, logHi⟩ : IBox).expTaylor20).lo : ℝ) * (2 * (C : ℝ)) := by exact_mod_cast heHi_ge
      have hC2 : (0 : ℝ) < 2 * (C : ℝ) := by positivity
      rw [le_div_iff₀ iScale_pos]
      have h2 : (2 * (jc : ℝ) + 1) / (2 * (C : ℝ)) = ((jc : ℝ) + 1 / 2) / (C : ℝ) := by field_simp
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
    | nil => simp [oneSubLogCoeffsBox] at hbox
    | cons b0 bs =>
      cases hrl : oneSubLogCoeffs (((jc : ℝ) + 1 / 2) / (C : ℝ)) ((1400 : ℝ) / (C : ℝ)) 15 with
      | nil => simp [oneSubLogCoeffs] at hrl
      | cons r0 rs =>
        dsimp [pRhoReal]; rw [hrl]
        rw [hbox, hrl] at hpRho0_pm
        exact ⟨IBox.mem_add hpRho0_pm.1 hem_mem, hpRho0_pm.2⟩
  have hpProf_pm := PolyMem.scale (by simpa using IBox.mem_ofInt 8) (mem_normWeightLtCPolyBox jc 1400 15 hA1 hA2)
  have herrProf_mem := IBox.mem_mulFast pTailScale8_mem (mem_profSqPolyErrBox jc 1400 15 hA1 hA2 hD1 hD2 hD1sq hD2sq)
  have herrProf_nn : (0 : ℤ) ≤ (pTailScale8.mulFast (profSqPolyErrBox jc 1400 15)).hi := by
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
      | cons r0 rs => simp [evalPoly]; ring
    rw [hpeq]
    have ha10 : 10 ≤ a := by omega
    have hem := rhoBar_one_two_em_bound hC_pos (by decide : 0 < 1400) haC hb2C ha10 hajc hj (pTailDist_of hjlo hjhi j hj)
    have hB_lt_A : |(1400 : ℝ) / (C : ℝ)| < ((jc : ℝ) + 1 / 2) / (C : ℝ) := by
      rw [abs_of_pos (by positivity)]; exact div_lt_div_of_pos_right hW_lt_jc (by positivity)
    have hu1 : |((j : ℝ) - (jc : ℝ)) / 1400| ≤ 1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1400), div_le_one (by norm_num)]; exact pTailDist_of hjlo hjhi j hj
    have hlog := one_sub_log_AB_bound hAr_pos hB_lt_A hu1 (by decide : 1 ≤ 15)
    rw [abs_of_pos (by positivity : (0 : ℝ) < (1400 : ℝ) / (C : ℝ)),
      ← evalPoly_oneSubLogCoeffs _ _ _ (by decide : 1 ≤ 15)] at hlog
    have harg : ((jc : ℝ) + 1 / 2) / (C : ℝ) + (1400 : ℝ) / (C : ℝ) * (((j : ℝ) - (jc : ℝ)) / 1400) =
        ((j : ℝ) + 1 / 2) / (C : ℝ) := by field_simp; ring
    have hrat : ((1400 : ℝ) / (C : ℝ)) / (((jc : ℝ) + 1 / 2) / (C : ℝ)) = (1400 : ℝ) / ((jc : ℝ) + 1 / 2) := by
      field_simp
    rw [harg, hrat] at hlog
    have h2 : ((1400 : ℝ) / ((jc : ℝ) + 1 / 2)) ^ 15 / ((15 : ℝ) * (1 - (1400 : ℝ) / ((jc : ℝ) + 1 / 2))) ≤
        ((1400 : ℝ) / ((a : ℝ) + 1 / 2)) ^ 15 / ((15 : ℝ) * (1 - (1400 : ℝ) / ((a : ℝ) + 1 / 2))) := by
      refine div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hmono_r 15) (by linarith only [hr_a_lt1]) (by linarith only [hmono_r])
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
      (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1400), div_le_one (by norm_num)]; exact pTailDist_of hjlo hjhi j hj)
      (herrRho_le j hj)
      (show |8 * (((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2) - _| ≤ _ by
        have hpsq := trialProfileValue_sq_poly_approx (D := 15) (by decide) hB2_lt (pTailDist_of hjlo hjhi j hj)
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
        (rhoMidErrBoxEM a 1400 15).hi (pTailScale8.mulFast (profSqPolyErrBox jc 1400 15)).hi 15).2 := by
    have h2 := (abs_nonneg _).trans (hprod_res a (Finset.mem_Ico.mpr ⟨le_rfl, hab⟩)).2
    rw [le_div_iff₀ iScale_pos, zero_mul] at h2; exact_mod_cast h2
  have hrm := mem_subBlockRawMoms (jc_sub := jc) (W_sub := 1400) (jc_sup := jc) (f := f) (le_of_lt hab) (by decide) (pTailDist_of hjlo hjhi) hprod_pm hprod_err_nn
    (fun j hj => by
      have h := (hprod_res j hj).2
      have hfeq : 8 * f j = rhoBar C j * (8 * (((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)) := by
        rw [hf1 hm1 j hj]; ring
      rwa [← hfeq] at h) r hr
  have hok_r := of_decide_eq_true (List.all_eq_true.mp hcmp r (List.mem_range.mpr hr))
  exact ⟨(div_le_div_of_nonneg_right (Int.cast_le.mpr hok_r.1) iScale_pos.le).trans hrm.1,
    hrm.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hok_r.2) iScale_pos.le)⟩

private lemma mem_pTailBlock_mode2 {C mode a b jc : ℕ} {logLo logHi : ℤ} {target : List IBox}
    (hC : 35265 ≤ C) (hok : checkPTailBlock C mode a b jc logLo logHi target = true)
    (hm0 : mode ≠ 0) (hm1 : mode ≠ 1)
    {f : ℕ → ℝ}
    (hf2 : mode ≠ 0 → mode ≠ 1 → ∀ j ∈ Finset.Ico a b, f j = rhoBarLo C j * (((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)) :
    a ≤ b ∧ jc ≤ 98264 ∧ jc ≤ a + 1400 ∧ b ≤ jc + 1401 ∧ target.length = 36 ∧
    ∀ r < 36, (target.getD r (IBox.ofInt 0)).mem
      (∑ j ∈ Finset.Ico a b, (8 * f j) * (((j : ℝ) - (jc : ℝ)) / 1400) ^ r) := by
  unfold checkPTailBlock at hok
  have hm0b : (mode == 0) = false := beq_false_of_ne hm0
  have hm1b : (mode == 1) = false := beq_false_of_ne hm1
  simp only [hm0b, hm1b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
  rcases hok with ⟨⟨hgeom_b, hhi_b⟩, hcmp⟩
  rcases of_decide_eq_true hgeom_b with ⟨hab, _, hjc98, hjlo, hjhi, htlen, hA1, hA2, hD1, hD2, hD1sq, hD2sq, homr2⟩
  rcases of_decide_eq_true hhi_b with ⟨ha2C, hWjc, hApos, hrden, hb_le_e, hllo_nn, hllo_le, hlhi_sm, heLo_le, heHi_ge⟩
  refine ⟨le_of_lt hab, hjc98, hjlo, hjhi, htlen, fun r hr => ?_⟩
  have hB2_lt := pTailB2_of hA2 homr2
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
  have herrProf_mem := IBox.mem_mulFast pTailScale8_mem (mem_profSqPolyErrBox jc 1400 15 hA1 hA2 hD1 hD2 hD1sq hD2sq)
  have herrProf_nn : (0 : ℤ) ≤ (pTailScale8.mulFast (profSqPolyErrBox jc 1400 15)).hi := by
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
      (pTailDist_of hjlo hjhi j hj)).trans herrRho_mem.2
  have herrRho_nn : (0 : ℤ) ≤ (((IBox.ofRat (1400 : ℤ) ((jc : ℤ) + 1)).pow 15).mulFast
        ((IBox.ofInt 15).mulFast ((IBox.ofInt 1).sub (IBox.ofRat (1400 : ℤ) ((jc : ℤ) + 1)))).invPos).hi := by
    have h2 := (abs_nonneg _).trans (herrRho_le a (Finset.mem_Ico.mpr ⟨le_rfl, hab⟩))
    rw [le_div_iff₀ iScale_pos, zero_mul] at h2; exact_mod_cast h2
  have hprod_res := fun j (hj : j ∈ Finset.Ico a b) =>
    mem_polyProdTruncBox hpRho_pm hpProf_pm herrRho_nn herrProf_nn
      (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1400), div_le_one (by norm_num)]; exact pTailDist_of hjlo hjhi j hj)
      (herrRho_le j hj)
      (show |8 * (((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2) - _| ≤ _ by
        have hpsq := trialProfileValue_sq_poly_approx (D := 15) (by decide) hB2_lt (pTailDist_of hjlo hjhi j hj)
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
        (pTailScale8.mulFast (profSqPolyErrBox jc 1400 15)).hi 15).2 := by
    have h2 := (abs_nonneg _).trans (hprod_res a (Finset.mem_Ico.mpr ⟨le_rfl, hab⟩)).2
    rw [le_div_iff₀ iScale_pos, zero_mul] at h2; exact_mod_cast h2
  have hrm := mem_subBlockRawMoms (jc_sub := jc) (W_sub := 1400) (jc_sup := jc) (f := f) (le_of_lt hab) (by decide) (pTailDist_of hjlo hjhi) hprod_pm hprod_err_nn
    (fun j hj => by
      have h := (hprod_res j hj).2
      have hfeq : 8 * f j = rhoBarLo C j * (8 * (((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)) := by
        rw [hf2 hm0 hm1 j hj]; ring
      rwa [← hfeq] at h) r hr
  have hok_r := of_decide_eq_true (List.all_eq_true.mp hcmp r (List.mem_range.mpr hr))
  exact ⟨(div_le_div_of_nonneg_right (Int.cast_le.mpr hok_r.1) iScale_pos.le).trans hrm.1,
    hrm.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hok_r.2) iScale_pos.le)⟩

theorem mem_pTailBlock_of_check {C mode a b jc : ℕ} {logLo logHi : ℤ} {target : List IBox}
    (hC : 35265 ≤ C) (hok : checkPTailBlock C mode a b jc logLo logHi target = true)
    {f : ℕ → ℝ}
    (hf0 : mode = 0 → ∀ j ∈ Finset.Ico a b, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)
    (hf1 : mode = 1 → ∀ j ∈ Finset.Ico a b, f j = rhoBar C j * (((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2))
    (hf2 : mode ≠ 0 → mode ≠ 1 → ∀ j ∈ Finset.Ico a b, f j = rhoBarLo C j * (((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)) :
    a ≤ b ∧ jc ≤ 98264 ∧ jc ≤ a + 1400 ∧ b ≤ jc + 1401 ∧ target.length = 36 ∧
    ∀ r < 36, (target.getD r (IBox.ofInt 0)).mem
      (∑ j ∈ Finset.Ico a b, (8 * f j) * (((j : ℝ) - (jc : ℝ)) / 1400) ^ r) := by
  by_cases hm0 : mode = 0
  · exact mem_pTailBlock_mode0 hok hm0 hf0
  · by_cases hm1 : mode = 1
    · exact mem_pTailBlock_mode1 hC hok hm0 hm1 hf1
    · exact mem_pTailBlock_mode2 hC hok hm0 hm1 hf2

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
    ((List.finRange 11).map g).sum = ∑ s : Fin 11, g s :=
  (Fin.sum_univ_def g).symm

lemma sum_finRange_11_complex (g : Fin 11 → ℂ) :
    ((List.finRange 11).map g).sum = ∑ s : Fin 11, g s :=
  (Fin.sum_univ_def g).symm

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
    ⟨by simp only [Int.cast_zero, zero_div]; exact div_nonneg ((by exact_mod_cast (hpe_nn e he) : (0 : ℝ) ≤ _)) iScale_pos.le, le_rfl⟩
  have hr_mem : ∀ s₁ s₂, (IBox.mk 0 (rBd32 s₁ s₂)).mem ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) := fun s₁ s₂ =>
    ⟨by simp only [Int.cast_zero, zero_div]; exact div_nonneg ((by exact_mod_cast (hr_nn s₁ s₂) : (0 : ℝ) ≤ _)) iScale_pos.le, le_rfl⟩
  have hfac_mem : (IBox.ofRat (10 ^ 32) (8 ^ 39)).mem ((10 : ℝ) ^ 32 / (8 : ℝ) ^ 39) := by
    have h1 := IBox.mem_ofRat (10 ^ 32) (by decide : (0 : ℤ) < 8 ^ 39)
    convert h1 using 1; norm_num
  have hang_mem : ∀ s₁ s₂ : Fin 11,
      ((pairTuples39 s₁ s₂).foldl (fun a p =>
        let prodB := p.2.foldl (fun q e => q.mulFast (IBox.mk 0 (peHiZ e))) (IBox.ofInt (p.1 : ℤ))
        let remP := (IBox.mk 0 (peHiZ 0)).pow (6 - p.2.length)
        a.add ((prodB.mulFast remP).mulFast ((IBox.mk 0 (peHiZ 0)).pow 33))) (IBox.ofInt 0)).mem
      (((pairTuples39 s₁ s₂).map (fun p =>
        (p.1 : ℝ) * (p.2.map (fun e => (peHiZ e : ℝ) / (iScale : ℝ))).prod *
          ((peHiZ 0 : ℝ) / (iScale : ℝ)) ^ (39 - p.2.length))).sum) := by
    intro s₁ s₂
    have h0 := foldl_ibox_add_mem (pairTuples39 s₁ s₂) _
      (fun p => (p.1 : ℝ) * (p.2.map (fun e => (peHiZ e : ℝ) / (iScale : ℝ))).prod *
        ((peHiZ 0 : ℝ) / (iScale : ℝ)) ^ (39 - p.2.length))
      (fun p hp => by
        have hval := pairTuples39_valid_cap s₁ s₂ p hp
        have hp1 := foldl_ibox_mul_mem p.2 (fun e => IBox.mk 0 (peHiZ e))
          (fun e => (peHiZ e : ℝ) / (iScale : ℝ)) (fun e he => hpe_mem e (hval.2 e he))
          (IBox.ofInt (p.1 : ℤ)) (p.1 : ℝ) (by simpa using IBox.mem_ofInt (p.1 : ℤ))
        have hp2 := IBox.mem_pow (hpe_mem 0 (by decide)) (6 - p.2.length)
        have hp3 := IBox.mem_pow (hpe_mem 0 (by decide)) 33
        have hmul := IBox.mem_mulFast (IBox.mem_mulFast hp1 hp2) hp3
        convert hmul using 1
        rw [show 39 - p.2.length = (6 - p.2.length) + 33 by have := hval.1; omega, pow_add]; ring)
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
    convert h1 using 1; push_cast; norm_num
  have hinv16 : (IBox.ofRat 1 16).mem ((1 : ℝ) / 16) := by simpa using IBox.mem_ofRat 1 (by decide : (0 : ℤ) < 16)
  have hpm0 : ∀ e, (⟨jPeM0HiInts.getD e 0, jPeM0HiInts.getD e 0⟩ : IBox).mem (((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ)) :=
    fun _ => ⟨le_rfl, le_rfl⟩
  have hr_mem : ∀ s₁ s₂, (IBox.mk 0 (rBd32 s₁ s₂)).mem ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) := fun s₁ s₂ =>
    ⟨by simp only [Int.cast_zero, zero_div]; exact div_nonneg ((by exact_mod_cast (hr_nn s₁ s₂) : (0 : ℝ) ≤ _)) iScale_pos.le, le_rfl⟩
  let angBox : Fin 11 → Fin 11 → IBox := fun s₁ s₂ =>
    (pairTuples39 s₁ s₂).foldl (fun a p =>
      let prodB := p.2.foldl (fun q e => q.mulFast ⟨jPeM0HiInts.getD e 0, jPeM0HiInts.getD e 0⟩) (IBox.ofInt (p.1 : ℤ))
      let midV := jMidPowSumInts.getD (6 - p.2.length) 0
      let midScaled := (⟨midV, midV⟩ : IBox).mulFast ((IBox.ofRat (10 ^ 32) ((jH : ℤ) * 16 ^ 33)).mulFast ((IBox.ofRat 1 16).pow (6 - p.2.length)))
      a.add (prodB.mulFast midScaled)) (IBox.ofInt 0)
  have hang : ∀ s₁ s₂ : Fin 11, (angBox s₁ s₂).mem
      (((pairTuples39 s₁ s₂).map (fun p =>
        ((10 : ℝ) ^ 32 / (jH : ℝ)) *
          ((p.1 : ℝ) * (p.2.map (fun e => ((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ))).prod *
            (((jMidPowSumInts.getD (6 - p.2.length) 0 : ℤ) : ℝ) /
              ((16 : ℝ) ^ (39 - p.2.length) * (iScale : ℝ)))))).sum) := by
    intro s₁ s₂
    have h0 := foldl_ibox_add_mem (pairTuples39 s₁ s₂) _ (fun p =>
        ((10 : ℝ) ^ 32 / (jH : ℝ)) *
          ((p.1 : ℝ) * (p.2.map (fun e => ((jPeM0HiInts.getD e 0 : ℤ) : ℝ) / (iScale : ℝ))).prod *
            (((jMidPowSumInts.getD (6 - p.2.length) 0 : ℤ) : ℝ) /
              ((16 : ℝ) ^ (39 - p.2.length) * (iScale : ℝ))))) (fun p hp => by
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
          acc₂.add ((IBox.mk 0 (rBd32 s₁ s₂)).mulFast (angBox s₁ s₂))) acc₁) init).mem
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
          (fun s₂ => (IBox.mk 0 (rBd32 a s₂)).mulFast (angBox a s₂))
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
    have hsimp : (1 / ((2 * jH : ℕ) : ℝ)) * 2 = 1 / (jH : ℝ) := by push_cast; ring
    rw [← mul_assoc, hsimp, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s₁ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s₂ _ => ?_)
    have hmap : ∀ (L : List (ℕ × List ℕ)) (c : ℝ) (g : ℕ × List ℕ → ℝ),
        (L.map (fun p => c * g p)).sum = c * (L.map g).sum := by
      intro L c g; induction L with
      | nil => simp
      | cons a t ih => simp [ih, mul_add]
    rw [hmap]; field_simp [show (jH : ℝ) ≠ 0 by unfold jH; norm_num]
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
    | cons a t ih => simp only [List.map_cons, List.sum_cons, Complex.add_re, ih]; dsimp only [F]; simp only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre_nat, hre_nat] at hc
  rw [expandSignature_eq_map_nat, List.map_map]
  have hlhs : ((expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)).map
        ((fun p : ℝ × List ℕ => |p.1| * (p.2.map B).prod * (B 0) ^ (6 - p.2.length)) ∘
          fun p : ℕ × List ℕ => ((p.1 : ℝ), p.2))).sum =
      ((expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)).map
        (fun p : ℕ × List ℕ => (p.1 : ℝ) * ((p.2.map B).prod * (B 0) ^ (6 - p.2.length)))).sum := by
    congr 1; refine List.map_congr_left (fun p _ => ?_)
    simp only [Function.comp_apply, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p.1), mul_assoc]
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
    ⟨by simp only [Int.cast_zero, zero_div]; exact div_nonneg ((by exact_mod_cast (hr_nn s₁ s₂) : (0 : ℝ) ≤ _)) iScale_pos.le, le_rfl⟩
  let angBox : Fin 11 → Fin 11 → IBox := fun s₁ s₂ =>
    (pairTuples39 s₁ s₂).foldl (fun a p =>
      let prodB := p.2.foldl (fun q e => q.mulFast ⟨jPeM0HiInts.getD e 0, jPeM0HiInts.getD e 0⟩) (IBox.ofInt (p.1 : ℤ))
      a.add (prodB.mulFast ((⟨jPeM0HiInts.getD 0 0, jPeM0HiInts.getD 0 0⟩ : IBox).pow (6 - p.2.length)))) (IBox.ofInt 0)
  have hang : ∀ s₁ s₂ : Fin 11, (angBox s₁ s₂).mem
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
          acc₂.add ((IBox.mk 0 (rBd32 s₁ s₂)).mulFast (angBox s₁ s₂))) acc₁) init).mem
        (x0 + (L.map (fun s₁ => ∑ s₂ : Fin 11, ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) *
          ((pairTuples39 s₁ s₂).map (fun p => (p.1 : ℝ) * (p.2.map Pm0).prod * (Pm0 0) ^ (6 - p.2.length))).sum)).sum) := by
    intro L; induction L with
    | nil => intro init x0 h0; simpa using h0
    | cons a t ih =>
        intro init x0 h0
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have h1 := foldl_ibox_add_mem (List.finRange 11)
          (fun s₂ => (IBox.mk 0 (rBd32 a s₂)).mulFast (angBox a s₂))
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
    convert h1 using 1; push_cast; norm_num
  have hr_mem : ∀ s₁ s₂, (IBox.mk 0 (rBd32 s₁ s₂)).mem ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) := fun s₁ s₂ =>
    ⟨by simp only [Int.cast_zero, zero_div]; exact div_nonneg ((by exact_mod_cast (hr_nn s₁ s₂) : (0 : ℝ) ≤ _)) iScale_pos.le, le_rfl⟩
  let angBox : Fin 11 → Fin 11 → IBox := fun s₁ s₂ =>
    (pairTuples39 s₁ s₂).foldl (fun a p =>
      let prodB := p.2.foldl (fun q e => q.mulFast ⟨2 * jPeSigpHiInts.getD e 0, 2 * jPeSigpHiInts.getD e 0⟩) (IBox.ofInt (p.1 : ℤ))
      a.add ((prodB.mulFast ((⟨2 * jPeSigpHiInts.getD 0 0, 2 * jPeSigpHiInts.getD 0 0⟩ : IBox).pow (6 - p.2.length))).mulFast
        ((⟨2 * jPeSigpHiInts.getD 0 0, 2 * jPeSigpHiInts.getD 0 0⟩ : IBox).pow 33))) (IBox.ofInt 0)
  have hang : ∀ s₁ s₂ : Fin 11, (angBox s₁ s₂).mem
      (((pairTuples39 s₁ s₂).map (fun p => (p.1 : ℝ) * (p.2.map Ps2).prod * (Ps2 0) ^ (39 - p.2.length))).sum) := by
    intro s₁ s₂
    have h0 := foldl_ibox_add_mem (pairTuples39 s₁ s₂) _ (fun p => (p.1 : ℝ) * (p.2.map Ps2).prod * (Ps2 0) ^ (39 - p.2.length)) (fun p hp => by
      have hlen := (pairTuples39_valid_cap s₁ s₂ p hp).1
      have hp1 := foldl_ibox_mul_mem p.2 (fun e => ⟨2 * jPeSigpHiInts.getD e 0, 2 * jPeSigpHiInts.getD e 0⟩) Ps2
        (fun e _ => hps2 e) (IBox.ofInt (p.1 : ℤ)) (p.1 : ℝ) (by simpa using IBox.mem_ofInt (p.1 : ℤ))
      have hm := IBox.mem_mulFast (IBox.mem_mulFast hp1 (IBox.mem_pow (hps2 0) (6 - p.2.length))) (IBox.mem_pow (hps2 0) 33)
      convert hm using 1
      rw [show 39 - p.2.length = (6 - p.2.length) + 33 by omega, pow_add]; ring)
      (IBox.ofInt 0) 0 (by simpa using IBox.mem_ofInt 0)
    simpa only [zero_add] using h0
  have houter : ∀ (L : List (Fin 11)) (init : IBox) (x0 : ℝ), init.mem x0 →
      (L.foldl (fun acc₁ s₁ =>
        (List.finRange 11).foldl (fun acc₂ s₂ =>
          acc₂.add ((IBox.mk 0 (rBd32 s₁ s₂)).mulFast (angBox s₁ s₂))) acc₁) init).mem
        (x0 + (L.map (fun s₁ => ∑ s₂ : Fin 11, ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) *
          ((pairTuples39 s₁ s₂).map (fun p => (p.1 : ℝ) * (p.2.map Ps2).prod * (Ps2 0) ^ (39 - p.2.length))).sum)).sum) := by
    intro L; induction L with
    | nil => intro init x0 h0; simpa using h0
    | cons a t ih =>
        intro init x0 h0
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have h1 := foldl_ibox_add_mem (List.finRange 11)
          (fun s₂ => (IBox.mk 0 (rBd32 a s₂)).mulFast (angBox a s₂))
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

end TrialJCertCapEngineB

end PrimeGap186
