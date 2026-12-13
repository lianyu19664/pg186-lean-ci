import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.CellReduction
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.NormalizerBounds

set_option maxHeartbeats 4000000

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators

namespace PrimeGap186

section DickmanAnalytic

lemma dickmanRho_step_eq_integral {n : ℕ} {u : ℝ}
    (h1 : (n + 1 : ℝ) ≤ u) (h2 : u ≤ (n + 2 : ℝ)) :
    dickmanRho u = dickmanRho (n + 1 : ℝ) -
      ∫ t in ((n + 1 : ℝ))..u, dickmanRho (t - 1) / t := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · rw [intervalIntegral.integral_same, sub_zero]
  · have hu_le : u ≤ ((n + 1 : ℕ) + 1 : ℝ) := by push_cast; linarith
    rw [dickmanRho_eq_aux (n := n + 1) hu_le,
      dickmanRhoAux_succ_of_Ioc n hlt h2,
      dickmanRho_eq_aux (n := n) (le_refl _)]
    congr 1
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le h1] at ht
    have ht_le : t - 1 ≤ (n + 1 : ℝ) := by linarith [ht.2]
    rw [dickmanRho_eq_aux (n := n) ht_le]

lemma intervalIntegrable_dickmanRho_sub_one_div {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => dickmanRho (t - 1) / t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hmeas : AEStronglyMeasurable (fun t : ℝ => dickmanRho (t - 1) / t)
      (volume.restrict (Set.Ioc a b)) :=
    ((dickmanRho_measurable.comp (measurable_id.sub_const 1)).div measurable_id).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioc a b)), ‖dickmanRho (t - 1) / t‖ ≤ (1 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht1 : (1 : ℝ) ≤ t := ha.trans ht.1.le
    have htpos : (0 : ℝ) < t := by linarith
    rw [Real.norm_of_nonneg (div_nonneg (dickmanRho_nonneg _) htpos.le)]
    exact (div_le_one htpos).mpr ((dickmanRho_le_one _).trans ht1)
  have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  exact Integrable.of_bound hmeas 1 hbound

private lemma dickmanRho_sub_eq_integral_aux : ∀ (n : ℕ) {a b : ℝ},
    1 ≤ a → a ≤ b → b ≤ (n + 1 : ℝ) →
    dickmanRho b = dickmanRho a - ∫ t in a..b, dickmanRho (t - 1) / t
  | 0, a, b, ha, hab, hb => by
      norm_num at hb
      have ha1 : a = 1 := by linarith
      have hb1 : b = 1 := by linarith
      subst ha1; subst hb1
      rw [intervalIntegral.integral_same, sub_zero]
  | n + 1, a, b, ha, hab, hb => by
      have hb' : b ≤ (n + 2 : ℝ) := by push_cast at hb; linarith
      by_cases hbn : b ≤ (n + 1 : ℝ)
      · exact dickmanRho_sub_eq_integral_aux n ha hab hbn
      · push Not at hbn
        by_cases han : (n + 1 : ℝ) ≤ a
        · have hA := dickmanRho_step_eq_integral (n := n) han (hab.trans hb')
          have hB := dickmanRho_step_eq_integral (n := n) hbn.le hb'
          have hint1 : IntervalIntegrable (fun t : ℝ => dickmanRho (t - 1) / t) volume (n + 1 : ℝ) a :=
            intervalIntegrable_dickmanRho_sub_one_div (by linarith) han
          have hint2 : IntervalIntegrable (fun t : ℝ => dickmanRho (t - 1) / t) volume a b :=
            intervalIntegrable_dickmanRho_sub_one_div ha hab
          have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
          linarith
        · push Not at han
          have hA := dickmanRho_sub_eq_integral_aux n ha han.le (le_refl _)
          have hB := dickmanRho_step_eq_integral (n := n) hbn.le hb'
          have hint1 : IntervalIntegrable (fun t : ℝ => dickmanRho (t - 1) / t) volume a (n + 1 : ℝ) :=
            intervalIntegrable_dickmanRho_sub_one_div ha han.le
          have hint2 : IntervalIntegrable (fun t : ℝ => dickmanRho (t - 1) / t) volume (n + 1 : ℝ) b :=
            intervalIntegrable_dickmanRho_sub_one_div (by linarith) hbn.le
          have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
          linarith

lemma dickmanRho_sub_eq_integral {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    dickmanRho b = dickmanRho a - ∫ t in a..b, dickmanRho (t - 1) / t :=
  dickmanRho_sub_eq_integral_aux ⌊b⌋₊ ha hab (Nat.lt_floor_add_one b).le

lemma dickmanRho_antitoneOn_Ioi : AntitoneOn dickmanRho (Set.Ioi (0 : ℝ)) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := hb
  by_cases hb1 : b ≤ 1
  · rw [dickmanRho_of_Ioc_zero_one ha0 (hab.trans hb1),
      dickmanRho_of_Ioc_zero_one hb0 hb1]
  · push Not at hb1
    by_cases ha1 : 1 ≤ a
    · rw [dickmanRho_sub_eq_integral ha1 hab]
      have hnn : 0 ≤ ∫ t in a..b, dickmanRho (t - 1) / t :=
        intervalIntegral.integral_nonneg hab (fun t ht =>
          div_nonneg (dickmanRho_nonneg _) (by linarith [ht.1]))
      linarith
    · push Not at ha1
      rw [dickmanRho_of_Ioc_zero_one ha0 ha1.le]
      exact dickmanRho_le_one b

lemma dickmanRho_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    dickmanRho b ≤ dickmanRho a :=
  dickmanRho_antitoneOn_Ioi ha (lt_of_lt_of_le ha hab) hab

lemma dickmanRho_eq_one_sub_log {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    dickmanRho u = 1 - Real.log u := by
  rw [dickmanRho_sub_eq_integral (le_refl 1) hu1,
    dickmanRho_of_Ioc_zero_one zero_lt_one (le_refl 1)]
  congr 1
  have hcongr : ∫ t in (1 : ℝ)..u, dickmanRho (t - 1) / t = ∫ t in (1 : ℝ)..u, t⁻¹ := by
    rw [intervalIntegral.integral_of_le hu1, intervalIntegral.integral_of_le hu1]
    refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    have ht1 : 0 < t - 1 := by linarith [ht.1]
    have ht2 : t - 1 ≤ 1 := by linarith [ht.2]
    rw [dickmanRho_of_Ioc_zero_one ht1 ht2, one_div]
  rw [hcongr, integral_inv_of_pos zero_lt_one (by linarith), div_one]

lemma dickmanRho_two : dickmanRho 2 = 1 - Real.log 2 :=
  dickmanRho_eq_one_sub_log (by norm_num) (le_refl 2)

lemma dickmanRho_eq_on_two_three {u : ℝ} (hu2 : 2 ≤ u) (hu3 : u ≤ 3) :
    dickmanRho u = (1 - Real.log 2) - ∫ t in (2 : ℝ)..u, (1 - Real.log (t - 1)) / t := by
  rw [dickmanRho_sub_eq_integral (by norm_num : (1 : ℝ) ≤ 2) hu2, dickmanRho_two]
  congr 1
  refine intervalIntegral.integral_congr (fun t ht => ?_)
  rw [Set.uIcc_of_le hu2] at ht
  rw [dickmanRho_eq_one_sub_log (by linarith [ht.1]) (by linarith [ht.2])]

lemma dickmanRho_le_div_prev {u : ℝ} (hu : 1 < u) :
    dickmanRho u ≤ dickmanRho (u - 1) / u := by
  have hu0 : 0 < u := by linarith
  rw [le_div_iff₀ hu0, mul_comm, dickmanRho_mul_eq_integral hu0]
  have hint_rho : IntervalIntegrable dickmanRho volume (u - 1) u := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith : u - 1 ≤ u)]
    exact dickmanRho_continuousOn_Ioi.mono (fun t ht => by
      simp only [Set.mem_Ioi]; linarith [ht.1])
  have hle : ∫ t in (u - 1)..u, dickmanRho t ≤ ∫ _t in (u - 1)..u, dickmanRho (u - 1) := by
    refine intervalIntegral.integral_mono_on (by linarith) hint_rho intervalIntegrable_const ?_
    intro t ht
    exact dickmanRho_anti (by linarith) ht.1
  simpa using hle

lemma dickmanRho_le_inv_factorial (n : ℕ) :
    ∀ {u : ℝ}, (n : ℝ) ≤ u → 0 < u → dickmanRho u ≤ (Nat.factorial n : ℝ)⁻¹ := by
  induction n with
  | zero =>
      intro u _ _
      simpa using dickmanRho_le_one u
  | succ k ih =>
      intro u hu hu0
      cases k with
      | zero =>
          simpa using dickmanRho_le_one u
      | succ m =>
          have hu1 : (1 : ℝ) < u := by
            have : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by norm_cast; omega
            linarith
          have hstep := dickmanRho_le_div_prev hu1
          have hm_le : ((m + 1 : ℕ) : ℝ) ≤ u - 1 := by
            push_cast at hu ⊢; linarith
          have hm_pos : 0 < u - 1 := by linarith
          have ihu := ih hm_le hm_pos
          have hnum_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
          calc dickmanRho u ≤ dickmanRho (u - 1) / u := hstep
            _ ≤ (Nat.factorial (m + 1) : ℝ)⁻¹ / ((m + 2 : ℕ) : ℝ) := by
                exact div_le_div₀ (by positivity) ihu hnum_pos hu
            _ = (Nat.factorial (m + 2) : ℝ)⁻¹ := by
                rw [Nat.factorial_succ (m + 1)]
                push_cast
                field_simp
                ring

lemma dickmanRho_step_lower {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    dickmanRho a - dickmanRho (a - 1) * Real.log (b / a) ≤ dickmanRho b := by
  rw [dickmanRho_sub_eq_integral ha.le hab]
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hint1 : IntervalIntegrable (fun t : ℝ => dickmanRho (t - 1) / t) volume a b :=
    intervalIntegrable_dickmanRho_sub_one_div ha.le hab
  have hint2 : IntervalIntegrable (fun t : ℝ => dickmanRho (a - 1) * t⁻¹) volume a b :=
    (ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hab]
      exact continuousOn_const.mul (continuousOn_inv₀.mono (fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1]))))
  have hmono : ∫ t in a..b, dickmanRho (t - 1) / t ≤
      ∫ t in a..b, dickmanRho (a - 1) * t⁻¹ := by
    refine intervalIntegral.integral_mono_on hab hint1 hint2 (fun t ht => ?_)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (dickmanRho_anti (by linarith) (by linarith [ht.1]))
      (inv_nonneg.mpr (by linarith [ht.1]))
  have hlog : ∫ t in a..b, dickmanRho (a - 1) * t⁻¹ = dickmanRho (a - 1) * Real.log (b / a) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha0 hb0]
  linarith

lemma dickmanRho_step_upper {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    dickmanRho b ≤ dickmanRho a - dickmanRho (b - 1) * Real.log (b / a) := by
  rw [dickmanRho_sub_eq_integral ha hab]
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hint1 : IntervalIntegrable (fun t : ℝ => dickmanRho (t - 1) / t) volume a b :=
    intervalIntegrable_dickmanRho_sub_one_div ha hab
  have hint2 : IntervalIntegrable (fun t : ℝ => dickmanRho (b - 1) * t⁻¹) volume a b :=
    (ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hab]
      exact continuousOn_const.mul (continuousOn_inv₀.mono (fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1]))))
  have hmono : ∫ t in a..b, dickmanRho (b - 1) * t⁻¹ ≤
      ∫ t in a..b, dickmanRho (t - 1) / t := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    refine setIntegral_mono_on hint2.1 hint1.1 measurableSet_Ioc (fun t ht => ?_)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (dickmanRho_anti (by linarith [ht.1]) (by linarith [ht.2]))
      (inv_nonneg.mpr (by linarith [ht.1]))
  have hlog : ∫ t in a..b, dickmanRho (b - 1) * t⁻¹ = dickmanRho (b - 1) * Real.log (b / a) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha0 hb0]
  linarith

end DickmanAnalytic

section CellWeightBounds

private lemma integrableOn_dickmanRho_cell_Ioc (c : ℝ) (j : ℕ) :
    IntegrableOn (fun t : ℝ => dickmanRho (t / c))
      (Set.Ioc ((j : ℝ) * (trialMesh : ℝ)) (((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ))) volume := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ => dickmanRho (t / c))
      (volume.restrict (Set.Ioc ((j : ℝ) * (trialMesh : ℝ)) (((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ)))) :=
    (dickmanRho_measurable.comp (measurable_id.div_const c)).aestronglyMeasurable
  have : IsFiniteMeasure (volume.restrict
      (Set.Ioc ((j : ℝ) * (trialMesh : ℝ)) (((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  exact Integrable.of_bound hmeas 1 (Filter.Eventually.of_forall (fun t => by
    rw [Real.norm_of_nonneg (dickmanRho_nonneg _)]; exact dickmanRho_le_one _))

lemma trialCellWeight_eq_intervalIntegral (c : ℝ) (j : ℕ) :
    trialCellWeight c j =
      ∫ t in ((j : ℝ) * (trialMesh : ℝ))..(((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ)),
        dickmanRho (t / c) := by
  unfold trialCellWeight
  have hh : (0 : ℝ) < (trialMesh : ℝ) := trialMesh_pos
  have hle : (j : ℝ) * (trialMesh : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ) := by
    push_cast; nlinarith
  rw [intervalIntegral.integral_of_le hle, integral_Ico_eq_integral_Ioc]

lemma trialCellWeight_eq_scale {c : ℝ} (hc : 0 < c) (j : ℕ) :
    trialCellWeight c j =
      c * ∫ u in ((j : ℝ) * (trialMesh : ℝ) / c)..(((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ) / c),
        dickmanRho u := by
  rw [trialCellWeight_eq_intervalIntegral]
  have hcomp := intervalIntegral.integral_comp_div (f := dickmanRho)
    (a := (j : ℝ) * (trialMesh : ℝ)) (b := ((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ)) hc.ne'
  rw [smul_eq_mul] at hcomp
  exact hcomp

lemma trialCellWeight_cap_eq {C : ℕ} (hC : 0 < C) (j : ℕ) :
    trialCellWeight ((C : ℝ) * (trialMesh : ℝ)) j =
      (trialMesh : ℝ) * ((C : ℝ) *
        ∫ u in ((j : ℝ) / (C : ℝ))..(((j + 1 : ℕ) : ℝ) / (C : ℝ)), dickmanRho u) := by
  have hh : (0 : ℝ) < (trialMesh : ℝ) := trialMesh_pos
  have hCr : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  rw [trialCellWeight_eq_scale (mul_pos hCr hh)]
  have h1 : (j : ℝ) * (trialMesh : ℝ) / ((C : ℝ) * (trialMesh : ℝ)) = (j : ℝ) / (C : ℝ) := by
    field_simp [hh.ne', hCr.ne']
  have h2 : ((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ) / ((C : ℝ) * (trialMesh : ℝ)) =
      ((j + 1 : ℕ) : ℝ) / (C : ℝ) := by
    field_simp [hh.ne', hCr.ne']
  rw [h1, h2]
  ring

lemma trialCellWeight_le_mesh (c : ℝ) (j : ℕ) :
    trialCellWeight c j ≤ (trialMesh : ℝ) := by
  have hh : (0 : ℝ) < (trialMesh : ℝ) := trialMesh_pos
  have hle : (j : ℝ) * (trialMesh : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ) := by
    push_cast; nlinarith
  rw [trialCellWeight_eq_intervalIntegral]
  have hint : IntervalIntegrable (fun t : ℝ => dickmanRho (t / c)) volume
      ((j : ℝ) * (trialMesh : ℝ)) (((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact integrableOn_dickmanRho_cell_Ioc c j
  calc ∫ t in ((j : ℝ) * (trialMesh : ℝ))..(((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ)),
        dickmanRho (t / c)
      ≤ ∫ _t in ((j : ℝ) * (trialMesh : ℝ))..(((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ)), (1 : ℝ) :=
        intervalIntegral.integral_mono_on hle hint intervalIntegrable_const
          (fun t _ => dickmanRho_le_one _)
    _ = (trialMesh : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
        push_cast; ring

lemma trialCellWeight_eq_mesh {c : ℝ} (hc : 0 < c) {j : ℕ}
    (hj : ((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ) ≤ c) :
    trialCellWeight c j = (trialMesh : ℝ) := by
  have hh : (0 : ℝ) < (trialMesh : ℝ) := trialMesh_pos
  have hle : (j : ℝ) * (trialMesh : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ) := by
    push_cast; nlinarith
  rw [trialCellWeight_eq_intervalIntegral, intervalIntegral.integral_of_le hle]
  have hcongr : ∫ t in Set.Ioc ((j : ℝ) * (trialMesh : ℝ)) (((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ)),
      dickmanRho (t / c) =
      ∫ _t in Set.Ioc ((j : ℝ) * (trialMesh : ℝ)) (((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ)), (1 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    have ht0 : 0 < t := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg j) hh.le) ht.1
    exact dickmanRho_of_Ioc_zero_one (div_pos ht0 hc) ((div_le_one hc).mpr (ht.2.trans hj))
  rw [hcongr, ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const,
    smul_eq_mul, mul_one]
  push_cast; ring

lemma trialCellWeight_ge_mul_right {c : ℝ} (hc : 0 < c) (j : ℕ) :
    (trialMesh : ℝ) * dickmanRho (((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ) / c) ≤
      trialCellWeight c j := by
  have hh : (0 : ℝ) < (trialMesh : ℝ) := trialMesh_pos
  have hle : (j : ℝ) * (trialMesh : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ) := by
    push_cast; nlinarith
  rw [trialCellWeight_eq_intervalIntegral, intervalIntegral.integral_of_le hle]
  have hint := integrableOn_dickmanRho_cell_Ioc c j
  have hmono : ∫ _t in Set.Ioc ((j : ℝ) * (trialMesh : ℝ)) (((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ)),
      dickmanRho (((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ) / c) ≤
      ∫ t in Set.Ioc ((j : ℝ) * (trialMesh : ℝ)) (((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ)),
        dickmanRho (t / c) := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hint measurableSet_Ioc (fun t ht => ?_)
    have ht0 : 0 < t := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg j) hh.le) ht.1
    exact dickmanRho_anti (div_pos ht0 hc) (div_le_div_of_nonneg_right ht.2 hc.le)
  have hconst : ∫ _t in Set.Ioc ((j : ℝ) * (trialMesh : ℝ)) (((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ)),
      dickmanRho (((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ) / c) =
      (trialMesh : ℝ) * dickmanRho (((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ) / c) := by
    rw [← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const, smul_eq_mul]
    congr 1; push_cast; ring
  linarith

lemma trialCellWeight_le_mul_left {c : ℝ} (hc : 0 < c) {j : ℕ} (hj : 0 < j) :
    trialCellWeight c j ≤
      (trialMesh : ℝ) * dickmanRho ((j : ℝ) * (trialMesh : ℝ) / c) := by
  have hh : (0 : ℝ) < (trialMesh : ℝ) := trialMesh_pos
  have hle : (j : ℝ) * (trialMesh : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ) := by
    push_cast; nlinarith
  have hj0 : (0 : ℝ) < (j : ℝ) * (trialMesh : ℝ) := mul_pos (by exact_mod_cast hj) hh
  rw [trialCellWeight_eq_intervalIntegral, intervalIntegral.integral_of_le hle]
  have hint := integrableOn_dickmanRho_cell_Ioc c j
  have hmono : ∫ t in Set.Ioc ((j : ℝ) * (trialMesh : ℝ)) (((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ)),
        dickmanRho (t / c) ≤
      ∫ _t in Set.Ioc ((j : ℝ) * (trialMesh : ℝ)) (((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ)),
        dickmanRho ((j : ℝ) * (trialMesh : ℝ) / c) := by
    refine setIntegral_mono_on hint (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc (fun t ht => ?_)
    exact dickmanRho_anti (div_pos hj0 hc) (div_le_div_of_nonneg_right ht.1.le hc.le)
  have hconst : ∫ _t in Set.Ioc ((j : ℝ) * (trialMesh : ℝ)) (((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ)),
      dickmanRho ((j : ℝ) * (trialMesh : ℝ) / c) =
      (trialMesh : ℝ) * dickmanRho ((j : ℝ) * (trialMesh : ℝ) / c) := by
    rw [← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const, smul_eq_mul]
    congr 1; push_cast; ring
  linarith

lemma trialCellWeight_mono_c {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) (j : ℕ) :
    trialCellWeight c₁ j ≤ trialCellWeight c₂ j := by
  have hh : (0 : ℝ) < (trialMesh : ℝ) := trialMesh_pos
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc
  have hle : (j : ℝ) * (trialMesh : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ) := by
    push_cast; nlinarith
  rw [trialCellWeight_eq_intervalIntegral, trialCellWeight_eq_intervalIntegral,
    intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  refine setIntegral_mono_on (integrableOn_dickmanRho_cell_Ioc c₁ j)
    (integrableOn_dickmanRho_cell_Ioc c₂ j) measurableSet_Ioc (fun t ht => ?_)
  have ht0 : 0 < t := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg j) hh.le) ht.1
  exact dickmanRho_anti (div_pos ht0 hc₂) (div_le_div_of_nonneg_left ht0.le hc₁ hc)

lemma trialCellWeight_antitone_j {c : ℝ} (hc : 0 < c) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    trialCellWeight c j₂ ≤ trialCellWeight c j₁ := by
  have hh : (0 : ℝ) < (trialMesh : ℝ) := trialMesh_pos
  have hle1 : (j₁ : ℝ) * (trialMesh : ℝ) ≤ ((j₁ + 1 : ℕ) : ℝ) * (trialMesh : ℝ) := by
    push_cast; nlinarith
  let δ : ℝ := ((j₂ : ℝ) - (j₁ : ℝ)) * (trialMesh : ℝ)
  have hδ : 0 ≤ δ := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hj)) hh.le
  rw [trialCellWeight_eq_intervalIntegral, trialCellWeight_eq_intervalIntegral]
  have hshift : ∫ t in ((j₂ : ℝ) * (trialMesh : ℝ))..(((j₂ + 1 : ℕ) : ℝ) * (trialMesh : ℝ)),
      dickmanRho (t / c) =
      ∫ t in ((j₁ : ℝ) * (trialMesh : ℝ))..(((j₁ + 1 : ℕ) : ℝ) * (trialMesh : ℝ)),
        dickmanRho ((t + δ) / c) := by
    have hcomp := intervalIntegral.integral_comp_add_right (f := fun t => dickmanRho (t / c))
      (a := (j₁ : ℝ) * (trialMesh : ℝ)) (b := ((j₁ + 1 : ℕ) : ℝ) * (trialMesh : ℝ)) δ
    have hA : (j₁ : ℝ) * (trialMesh : ℝ) + δ = (j₂ : ℝ) * (trialMesh : ℝ) := by
      dsimp [δ]; ring
    have hB : ((j₁ + 1 : ℕ) : ℝ) * (trialMesh : ℝ) + δ = ((j₂ + 1 : ℕ) : ℝ) * (trialMesh : ℝ) := by
      dsimp [δ]; push_cast; ring
    rw [hA, hB] at hcomp
    exact hcomp.symm
  rw [hshift, intervalIntegral.integral_of_le hle1, intervalIntegral.integral_of_le hle1]
  have hint1 := integrableOn_dickmanRho_cell_Ioc c j₁
  have hint2 : IntegrableOn (fun t : ℝ => dickmanRho ((t + δ) / c))
      (Set.Ioc ((j₁ : ℝ) * (trialMesh : ℝ)) (((j₁ + 1 : ℕ) : ℝ) * (trialMesh : ℝ))) volume := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ => dickmanRho ((t + δ) / c))
        (volume.restrict (Set.Ioc ((j₁ : ℝ) * (trialMesh : ℝ)) (((j₁ + 1 : ℕ) : ℝ) * (trialMesh : ℝ)))) :=
      (dickmanRho_measurable.comp ((measurable_id.add_const δ).div_const c)).aestronglyMeasurable
    have : IsFiniteMeasure (volume.restrict
        (Set.Ioc ((j₁ : ℝ) * (trialMesh : ℝ)) (((j₁ + 1 : ℕ) : ℝ) * (trialMesh : ℝ)))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    exact Integrable.of_bound hmeas 1 (Filter.Eventually.of_forall (fun t => by
      rw [Real.norm_of_nonneg (dickmanRho_nonneg _)]; exact dickmanRho_le_one _))
  refine setIntegral_mono_on hint2 hint1 measurableSet_Ioc (fun t ht => ?_)
  have ht0 : 0 < t := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg j₁) hh.le) ht.1
  exact dickmanRho_anti (div_pos ht0 hc) (div_le_div_of_nonneg_right (by linarith) hc.le)

lemma integral_one_sub_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in a..b, (1 - Real.log u) = 2 * (b - a) - (b * Real.log b - a * Real.log a) := by
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => 2 * x - x * Real.log x) (1 - Real.log u) u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log u + u * u⁻¹) u :=
      (hasDerivAt_id u).mul (Real.hasDerivAt_log hu0)
    have hsub := h1.sub h2
    convert hsub using 1
    field_simp [hu0]
    ring
  have hcont : ContinuousOn (fun u : ℝ => 1 - Real.log u) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.sub (Real.continuousOn_log.mono (fun u hu => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hu.1]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  ring

lemma trialCellWeight_eq_on_one_two {c : ℝ} (hc : 0 < c) {j : ℕ}
    (h1 : c ≤ (j : ℝ) * (trialMesh : ℝ))
    (h2 : ((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ) ≤ 2 * c) :
    trialCellWeight c j =
      c * (2 * ((((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ) / c) - ((j : ℝ) * (trialMesh : ℝ) / c)) -
        ((((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ) / c) *
            Real.log (((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ) / c) -
          ((j : ℝ) * (trialMesh : ℝ) / c) *
            Real.log ((j : ℝ) * (trialMesh : ℝ) / c))) := by
  rw [trialCellWeight_eq_scale hc]
  congr 1
  set a : ℝ := (j : ℝ) * (trialMesh : ℝ) / c
  set b : ℝ := ((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ) / c
  have ha1 : 1 ≤ a := (one_le_div hc).mpr h1
  have hb2 : b ≤ 2 := (div_le_iff₀ hc).mpr h2
  have hab : a ≤ b := div_le_div_of_nonneg_right (by
    have hh := trialMesh_pos; push_cast; nlinarith) hc.le
  have hcongr : ∫ u in a..b, dickmanRho u = ∫ u in a..b, (1 - Real.log u) := by
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [Set.uIcc_of_le hab] at hu
    exact dickmanRho_eq_one_sub_log (ha1.trans hu.1) (hu.2.trans hb2)
  rw [hcongr, integral_one_sub_log (by linarith) hab]

end CellWeightBounds

section PiecewiseBounds

/-- Lower bound for `dickmanRho` on a grid `x : Fin (n + 1) → ℝ` with `1 < x 0` and monotone `x`,
obtained by telescoping `dickmanRho_step_lower`. -/
lemma dickmanRho_grid_lower {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx0 : 1 < x 0) (hmono : Monotone x) :
    dickmanRho (x 0) - ∑ i : Fin n,
      dickmanRho (x i.castSucc - 1) * Real.log (x i.succ / x i.castSucc) ≤
      dickmanRho (x (Fin.last n)) := by
  induction n with
  | zero =>
      simp
  | succ m ih =>
      have hlast : (Fin.last (m + 1) : Fin (m + 2)) = (Fin.last m).succ := rfl
      have hmono' : Monotone (fun k : Fin (m + 1) => x k.castSucc) :=
        fun a b hab => hmono (Fin.castSucc_le_castSucc_iff.mpr hab)
      have ihm := ih (fun k => x k.castSucc) hx0 hmono'
      have hstep := dickmanRho_step_lower
        (lt_of_lt_of_le hx0 (hmono (Fin.zero_le (Fin.last m).castSucc)))
        (hmono (Fin.castSucc_le_succ (Fin.last m)))
      rw [Fin.sum_univ_castSucc, hlast]
      simp only [Fin.succ_castSucc, Fin.castSucc_zero] at ihm ⊢
      linarith

/-- Upper bound for `dickmanRho` on a grid `x : Fin (n + 1) → ℝ` with `1 ≤ x 0` and monotone `x`,
obtained by telescoping `dickmanRho_step_upper`. -/
lemma dickmanRho_grid_upper {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx0 : 1 ≤ x 0) (hmono : Monotone x) :
    dickmanRho (x (Fin.last n)) ≤
      dickmanRho (x 0) - ∑ i : Fin n,
        dickmanRho (x i.succ - 1) * Real.log (x i.succ / x i.castSucc) := by
  induction n with
  | zero =>
      simp
  | succ m ih =>
      have hlast : (Fin.last (m + 1) : Fin (m + 2)) = (Fin.last m).succ := rfl
      have hmono' : Monotone (fun k : Fin (m + 1) => x k.castSucc) :=
        fun a b hab => hmono (Fin.castSucc_le_castSucc_iff.mpr hab)
      have ihm := ih (fun k => x k.castSucc) hx0 hmono'
      have hstep := dickmanRho_step_upper
        (le_trans hx0 (hmono (Fin.zero_le (Fin.last m).castSucc)))
        (hmono (Fin.castSucc_le_succ (Fin.last m)))
      rw [Fin.sum_univ_castSucc, hlast]
      simp only [Fin.succ_castSucc, Fin.castSucc_zero] at ihm ⊢
      linarith

/-- Explicit upper bound on `dickmanRho u` for `2 ≤ u ≤ 3` using `1 - log (t - 1)` on `[2, u]`:
a 1-step elementary bound directly from `dickmanRho_step_upper`. -/
lemma dickmanRho_upper_on_two_three {u : ℝ} (hu2 : 2 ≤ u) (hu3 : u ≤ 3) :
    dickmanRho u ≤ (1 - Real.log 2) - (1 - Real.log (u - 1)) * Real.log (u / 2) := by
  have h := dickmanRho_step_upper (a := 2) (b := u) (by norm_num) hu2
  rw [dickmanRho_two, dickmanRho_eq_one_sub_log (u := u - 1) (by linarith) (by linarith)] at h
  exact h

/-- Explicit lower bound on `dickmanRho u` for `2 ≤ u ≤ 3` directly from `dickmanRho_step_lower`. -/
lemma dickmanRho_lower_on_two_three {u : ℝ} (hu2 : 2 ≤ u) :
    (1 - Real.log 2) - Real.log (u / 2) ≤ dickmanRho u := by
  have h := dickmanRho_step_lower (a := 2) (b := u) (by norm_num) hu2
  rw [dickmanRho_two, dickmanRho_of_Ioc_zero_one (by norm_num) (by norm_num), one_mul] at h
  exact h

/-- Upper bound for `∫ u in a..b, dickmanRho u` on any subinterval `[a, b]` with `0 < a ≤ b`,
via uniform Riemann upper sum on `n` subintervals. -/
lemma integral_dickmanRho_le_riemann_upper {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {n : ℕ} (hn : 0 < n) :
    ∫ u in a..b, dickmanRho u ≤
      ((b - a) / (n : ℝ)) * ∑ k : Fin n,
        dickmanRho (a + (k : ℝ) * ((b - a) / (n : ℝ))) := by
  set δ : ℝ := (b - a) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hδ_nn : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hab) hn_pos.le
  let x : ℕ → ℝ := fun k => a + (k : ℝ) * δ
  have hx0 : x 0 = a := by simp [x]
  have hxn : x n = b := by
    dsimp [x, δ]
    field_simp [hn_pos.ne']
    ring
  have hgoal : ∫ u in a..b, dickmanRho u = ∫ u in x 0..x n, dickmanRho u := by
    rw [hx0, hxn]
  have hsplit : ∫ u in x 0..x n, dickmanRho u =
      ∑ k ∈ Finset.range n, ∫ u in x k..x (k + 1), dickmanRho u := by
    refine (intervalIntegral.sum_integral_adjacent_intervals (fun k _ => ?_)).symm
    refine ContinuousOn.intervalIntegrable ?_
    have hle : x k ≤ x (k + 1) := by dsimp [x]; push_cast; nlinarith
    rw [Set.uIcc_of_le hle]
    exact dickmanRho_continuousOn_Ioi.mono (fun u hu => by
      simp only [Set.mem_Ioi]
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      dsimp [x] at hu; nlinarith [hu.1])
  rw [hgoal, hsplit, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_le_sum (fun k _ => ?_)
  have hle : x k ≤ x (k + 1) := by dsimp [x]; push_cast; nlinarith
  have hk_nn : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg (k : ℕ)
  have hxk_pos : 0 < x k := by dsimp [x]; nlinarith
  have hint : IntervalIntegrable dickmanRho volume (x k) (x (k + 1)) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle]
    exact dickmanRho_continuousOn_Ioi.mono (fun u hu => by
      simp only [Set.mem_Ioi]; linarith [hu.1])
  calc ∫ u in x k..x (k + 1), dickmanRho u
      ≤ ∫ _u in x k..x (k + 1), dickmanRho (x k) :=
        intervalIntegral.integral_mono_on hle hint intervalIntegrable_const
          (fun u hu => dickmanRho_anti hxk_pos hu.1)
    _ = δ * dickmanRho (a + ((k : ℕ) : ℝ) * δ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        dsimp [x]; push_cast; ring

/-- Lower bound for `∫ u in a..b, dickmanRho u` on any subinterval `[a, b]` with `0 < a ≤ b`,
via uniform Riemann lower sum on `n` subintervals. -/
lemma riemann_lower_le_integral_dickmanRho {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {n : ℕ} (hn : 0 < n) :
    ((b - a) / (n : ℝ)) * ∑ k : Fin n,
        dickmanRho (a + ((k : ℕ) + 1 : ℝ) * ((b - a) / (n : ℝ))) ≤
      ∫ u in a..b, dickmanRho u := by
  set δ : ℝ := (b - a) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hδ_nn : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hab) hn_pos.le
  let x : ℕ → ℝ := fun k => a + (k : ℝ) * δ
  have hx0 : x 0 = a := by simp [x]
  have hxn : x n = b := by
    dsimp [x, δ]
    field_simp [hn_pos.ne']
    ring
  have hgoal : ∫ u in a..b, dickmanRho u = ∫ u in x 0..x n, dickmanRho u := by
    rw [hx0, hxn]
  have hsplit : ∫ u in x 0..x n, dickmanRho u =
      ∑ k ∈ Finset.range n, ∫ u in x k..x (k + 1), dickmanRho u := by
    refine (intervalIntegral.sum_integral_adjacent_intervals (fun k _ => ?_)).symm
    refine ContinuousOn.intervalIntegrable ?_
    have hle : x k ≤ x (k + 1) := by dsimp [x]; push_cast; nlinarith
    rw [Set.uIcc_of_le hle]
    exact dickmanRho_continuousOn_Ioi.mono (fun u hu => by
      simp only [Set.mem_Ioi]
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      dsimp [x] at hu; nlinarith [hu.1])
  rw [hgoal, hsplit, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_le_sum (fun k _ => ?_)
  have hle : x k ≤ x (k + 1) := by dsimp [x]; push_cast; nlinarith
  have hk_nn : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg (k : ℕ)
  have hxk_pos : 0 < x k := by dsimp [x]; nlinarith
  have hint : IntervalIntegrable dickmanRho volume (x k) (x (k + 1)) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle]
    exact dickmanRho_continuousOn_Ioi.mono (fun u hu => by
      simp only [Set.mem_Ioi]; linarith [hu.1])
  calc δ * dickmanRho (a + ((k : ℕ) + 1 : ℝ) * δ)
      = ∫ _u in x k..x (k + 1), dickmanRho (x (k + 1)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        dsimp [x]; push_cast; ring
    _ ≤ ∫ u in x k..x (k + 1), dickmanRho u :=
        intervalIntegral.integral_mono_on hle intervalIntegrable_const hint
          (fun u hu => dickmanRho_anti (lt_of_lt_of_le hxk_pos hu.1) hu.2)

end PiecewiseBounds

end PrimeGap186
