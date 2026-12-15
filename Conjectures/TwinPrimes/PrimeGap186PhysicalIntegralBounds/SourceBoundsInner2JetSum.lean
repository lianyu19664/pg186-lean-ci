import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2CellPoly

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set PrimeGap186PhysicalIntegralBounds

namespace PrimeGap186

section Jet11AndJet3PolyExtraction

/-- Bivariate `(1, 1)` jet polynomial approximation on `[-1, 1]^2` whose mixed `(1, 1)`
coefficient `c11` is uniquely determined by the finite difference `F t t - F t 0 - F 0 t + F 0 0`. -/
def isJet11Poly (F : ℝ → ℝ → ℝ) (c00 c10 c01 c11 : ℝ) : Prop :=
  ∃ (R1 R2 : ℝ → ℝ) (M : ℝ), 0 ≤ M ∧
    (∀ u ∈ Set.Icc (-1 : ℝ) 1, |R1 u| ≤ M * u ^ 2) ∧
    (∀ v ∈ Set.Icc (-1 : ℝ) 1, |R2 v| ≤ M * v ^ 2) ∧
    ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      |F u v - (c00 + c10 * u + c01 * v + c11 * u * v + R1 u + R2 v)| ≤
        M * (u ^ 2 * |v| + |u| * v ^ 2)

lemma isJet11Poly_unique_c11 {F : ℝ → ℝ → ℝ} {c00 c10 c01 c11 d00 d10 d01 d11 : ℝ}
    (h1 : isJet11Poly F c00 c10 c01 c11) (h2 : isJet11Poly F d00 d10 d01 d11) :
    c11 = d11 := by
  rcases h1 with ⟨R1, R2, M1, hM1, _, _, hE1⟩
  rcases h2 with ⟨S1, S2, M2, hM2, _, _, hE2⟩
  by_contra hne
  set Δ : ℝ := |c11 - d11|
  have hΔ_pos : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hne)
  set K : ℝ := 8 * (M1 + M2) + 1
  have hK_pos : 0 < K := by positivity
  set t : ℝ := min 1 (Δ / (2 * K))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hΔ_pos (by positivity))
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have ht_le2 : t ≤ Δ / (2 * K) := min_le_right _ _
  have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, ht_le1⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hdiff1 : |(F t t - F t 0 - F 0 t + F 0 0) - c11 * t ^ 2| ≤ 4 * M1 * t ^ 3 := by
    have e_tt := hE1 t ht_mem t ht_mem
    have e_t0 := hE1 t ht_mem 0 h0_mem
    have e_0t := hE1 0 h0_mem t ht_mem
    have e_00 := hE1 0 h0_mem 0 h0_mem
    simp only [abs_zero, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul] at e_t0 e_0t e_00
    rw [abs_of_pos ht_pos] at e_tt
    have hid : (F t t - F t 0 - F 0 t + F 0 0) - c11 * t ^ 2 =
        (F t t - (c00 + c10 * t + c01 * t + c11 * t * t + R1 t + R2 t)) -
        (F t 0 - (c00 + c10 * t + R1 t + R2 0)) -
        (F 0 t - (c00 + c01 * t + R1 0 + R2 t)) +
        (F 0 0 - (c00 + R1 0 + R2 0)) := by ring
    rw [hid]
    have h1 := abs_add_le
      ((F t t - (c00 + c10 * t + c01 * t + c11 * t * t + R1 t + R2 t)) -
        (F t 0 - (c00 + c10 * t + R1 t + R2 0)) -
        (F 0 t - (c00 + c01 * t + R1 0 + R2 t)))
      (F 0 0 - (c00 + R1 0 + R2 0))
    have h2 := abs_sub
      ((F t t - (c00 + c10 * t + c01 * t + c11 * t * t + R1 t + R2 t)) -
        (F t 0 - (c00 + c10 * t + R1 t + R2 0)))
      (F 0 t - (c00 + c01 * t + R1 0 + R2 t))
    have h3 := abs_sub
      (F t t - (c00 + c10 * t + c01 * t + c11 * t * t + R1 t + R2 t))
      (F t 0 - (c00 + c10 * t + R1 t + R2 0))
    have ht3 : M1 * (t ^ 2 * t + t * t ^ 2) = 2 * M1 * t ^ 3 := by ring
    nlinarith [e_tt, e_t0, e_0t, e_00, ht3, pow_nonneg ht_pos.le 3]
  have hdiff2 : |(F t t - F t 0 - F 0 t + F 0 0) - d11 * t ^ 2| ≤ 4 * M2 * t ^ 3 := by
    have e_tt := hE2 t ht_mem t ht_mem
    have e_t0 := hE2 t ht_mem 0 h0_mem
    have e_0t := hE2 0 h0_mem t ht_mem
    have e_00 := hE2 0 h0_mem 0 h0_mem
    simp only [abs_zero, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul] at e_t0 e_0t e_00
    rw [abs_of_pos ht_pos] at e_tt
    have hid : (F t t - F t 0 - F 0 t + F 0 0) - d11 * t ^ 2 =
        (F t t - (d00 + d10 * t + d01 * t + d11 * t * t + S1 t + S2 t)) -
        (F t 0 - (d00 + d10 * t + S1 t + S2 0)) -
        (F 0 t - (d00 + d01 * t + S1 0 + S2 t)) +
        (F 0 0 - (d00 + S1 0 + S2 0)) := by ring
    rw [hid]
    have h1 := abs_add_le
      ((F t t - (d00 + d10 * t + d01 * t + d11 * t * t + S1 t + S2 t)) -
        (F t 0 - (d00 + d10 * t + S1 t + S2 0)) -
        (F 0 t - (d00 + d01 * t + S1 0 + S2 t)))
      (F 0 0 - (d00 + S1 0 + S2 0))
    have h2 := abs_sub
      ((F t t - (d00 + d10 * t + d01 * t + d11 * t * t + S1 t + S2 t)) -
        (F t 0 - (d00 + d10 * t + S1 t + S2 0)))
      (F 0 t - (d00 + d01 * t + S1 0 + S2 t))
    have h3 := abs_sub
      (F t t - (d00 + d10 * t + d01 * t + d11 * t * t + S1 t + S2 t))
      (F t 0 - (d00 + d10 * t + S1 t + S2 0))
    have ht3 : M2 * (t ^ 2 * t + t * t ^ 2) = 2 * M2 * t ^ 3 := by ring
    nlinarith [e_tt, e_t0, e_0t, e_00, ht3, pow_nonneg ht_pos.le 3]
  have hcomb : Δ * t ^ 2 ≤ 4 * (M1 + M2) * t ^ 3 := by
    have htri := abs_sub ((F t t - F t 0 - F 0 t + F 0 0) - d11 * t ^ 2)
      ((F t t - F t 0 - F 0 t + F 0 0) - c11 * t ^ 2)
    have hsub : ((F t t - F t 0 - F 0 t + F 0 0) - d11 * t ^ 2) -
        ((F t t - F t 0 - F 0 t + F 0 0) - c11 * t ^ 2) = (c11 - d11) * t ^ 2 := by ring
    rw [hsub, abs_mul, abs_of_pos (sq_pos_of_pos ht_pos)] at htri
    linarith
  have hdiv : Δ ≤ 4 * (M1 + M2) * t := by nlinarith [sq_pos_of_pos ht_pos]
  have hlt : 4 * (M1 + M2) * t < Δ := by
    have h1 : 4 * (M1 + M2) * t ≤ 4 * (M1 + M2) * (Δ / (2 * K)) :=
      mul_le_mul_of_nonneg_left ht_le2 (by positivity)
    have h2 : 4 * (M1 + M2) * (Δ / (2 * K)) < Δ := by
      have : 4 * (M1 + M2) / (2 * K) < 1 := by rw [div_lt_one (by positivity)]; linarith
      calc 4 * (M1 + M2) * (Δ / (2 * K)) = (4 * (M1 + M2) / (2 * K)) * Δ := by ring
        _ < 1 * Δ := mul_lt_mul_of_pos_right this hΔ_pos
        _ = Δ := one_mul Δ
    linarith
  linarith

lemma isJet11Poly_exact (c00 c10 c01 c11 : ℝ) :
    isJet11Poly (fun u v => c00 + c10 * u + c01 * v + c11 * u * v) c00 c10 c01 c11 :=
  ⟨fun _ => 0, fun _ => 0, 0, le_rfl, fun _ _ => by simp, fun _ _ => by simp,
   fun _ _ _ _ => by simp⟩

lemma isJet11Poly_zero : isJet11Poly (fun _ _ => 0) 0 0 0 0 := by
  simpa using isJet11Poly_exact 0 0 0 0

lemma isJet11Poly_const (c : ℝ) : isJet11Poly (fun _ _ => c) c 0 0 0 := by
  simpa using isJet11Poly_exact c 0 0 0

lemma isJet11Poly_const_mul (k : ℝ) {F : ℝ → ℝ → ℝ} {c00 c10 c01 c11 : ℝ}
    (h : isJet11Poly F c00 c10 c01 c11) :
    isJet11Poly (fun u v => k * F u v) (k * c00) (k * c10) (k * c01) (k * c11) := by
  rcases h with ⟨R1, R2, M, hM, hR1, hR2, hE⟩
  refine ⟨fun u => k * R1 u, fun v => k * R2 v, |k| * M, mul_nonneg (abs_nonneg k) hM,
    fun u hu => by rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hR1 u hu) (abs_nonneg k),
    fun v hv => by rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hR2 v hv) (abs_nonneg k),
    fun u hu v hv => ?_⟩
  have hid : k * F u v - (k * c00 + k * c10 * u + k * c01 * v + k * c11 * u * v + k * R1 u + k * R2 v) =
      k * (F u v - (c00 + c10 * u + c01 * v + c11 * u * v + R1 u + R2 v)) := by ring
  rw [hid, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hE u hu v hv) (abs_nonneg k)

lemma isJet11Poly_add {F G : ℝ → ℝ → ℝ} {a00 a10 a01 a11 b00 b10 b01 b11 : ℝ}
    (hF : isJet11Poly F a00 a10 a01 a11) (hG : isJet11Poly G b00 b10 b01 b11) :
    isJet11Poly (fun u v => F u v + G u v) (a00 + b00) (a10 + b10) (a01 + b01) (a11 + b11) := by
  rcases hF with ⟨R1, R2, M1, hM1, hR1, hR2, hE1⟩
  rcases hG with ⟨S1, S2, M2, hM2, hS1, hS2, hE2⟩
  refine ⟨fun u => R1 u + S1 u, fun v => R2 v + S2 v, M1 + M2, add_nonneg hM1 hM2,
    fun u hu => by linarith [abs_add_le (R1 u) (S1 u), hR1 u hu, hS1 u hu],
    fun v hv => by linarith [abs_add_le (R2 v) (S2 v), hR2 v hv, hS2 v hv],
    fun u hu v hv => ?_⟩
  have hid : (F u v + G u v) - ((a00 + b00) + (a10 + b10) * u + (a01 + b01) * v + (a11 + b11) * u * v +
      (R1 u + S1 u) + (R2 v + S2 v)) =
      (F u v - (a00 + a10 * u + a01 * v + a11 * u * v + R1 u + R2 v)) +
      (G u v - (b00 + b10 * u + b01 * v + b11 * u * v + S1 u + S2 v)) := by ring
  rw [hid]
  linarith [abs_add_le (F u v - (a00 + a10 * u + a01 * v + a11 * u * v + R1 u + R2 v))
    (G u v - (b00 + b10 * u + b01 * v + b11 * u * v + S1 u + S2 v)), hE1 u hu v hv, hE2 u hu v hv]

lemma isJet11Poly_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → ℝ → ℝ → ℝ) (c00 c10 c01 c11 : ι → ℝ)
    (h : ∀ i ∈ s, isJet11Poly (F i) (c00 i) (c10 i) (c01 i) (c11 i)) :
    isJet11Poly (fun u v => ∑ i ∈ s, F i u v)
      (∑ i ∈ s, c00 i) (∑ i ∈ s, c10 i) (∑ i ∈ s, c01 i) (∑ i ∈ s, c11 i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isJet11Poly_zero
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact isJet11Poly_add (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma isJet11Poly_mul {F G : ℝ → ℝ → ℝ} {a00 a10 a01 a11 b00 b10 b01 b11 : ℝ}
    (hF : isJet11Poly F a00 a10 a01 a11) (hG : isJet11Poly G b00 b10 b01 b11) :
    isJet11Poly (fun u v => F u v * G u v)
      (a00 * b00) (a00 * b10 + a10 * b00) (a00 * b01 + a01 * b00)
      (a00 * b11 + a10 * b01 + a01 * b10 + a11 * b00) := by
  rcases hF with ⟨R1, R2, M1, hM1, hR1, hR2, hE1⟩
  rcases hG with ⟨S1, S2, M2, hM2, hS1, hS2, hE2⟩
  set P1 : ℝ → ℝ := fun u => a10 * b10 * u ^ 2 + (a00 + a10 * u) * S1 u + (b00 + b10 * u) * R1 u + R1 u * S1 u
  set P2 : ℝ → ℝ := fun v => a01 * b01 * v ^ 2 + (a00 + a01 * v) * S2 v + (b00 + b01 * v) * R2 v + R2 v * S2 v
  set C1 : ℝ := |a00| + |a10| + |a01| + |a11| + 2 * M1
  set C2 : ℝ := |b00| + |b10| + |b01| + |b11| + 2 * M2
  set M : ℝ := (|a10| * |b10| + |a01| * |b01| + C1 * M2 + C2 * M1 + M1 * M2 +
    (|a10| * |b11| + |a11| * |b10| + |a01| * |b11| + |a11| * |b01| + |a11| * |b11|) +
    (|a01| + |a11| + M1) * M2 + (|b01| + |b11| + M2) * M1 +
    (|a10| + |a11| + M1) * M2 + (|b10| + |b11| + M2) * M1 +
    (C1 + 2 * M1) * M2 + (C2 + 2 * M2) * M1) + 1
  have hC1_nn : 0 ≤ C1 := by positivity
  have hC2_nn : 0 ≤ C2 := by positivity
  have hM_nn : 0 ≤ M := by positivity
  refine ⟨P1, P2, M, hM_nn, ?_, ?_, ?_⟩
  · intro u hu
    have hu_abs : |u| ≤ 1 := abs_le.mpr hu
    have hu2_le : u ^ 2 ≤ 1 := by nlinarith [sq_abs u]
    have hr1 := hR1 u hu; have hs1 := hS1 u hu
    have h1 : |a10 * b10 * u ^ 2| ≤ |a10| * |b10| * u ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg u)]
    have h2 : |(a00 + a10 * u) * S1 u| ≤ C1 * M2 * u ^ 2 := by
      rw [abs_mul]
      have ha : |a00 + a10 * u| ≤ C1 := by
        have := abs_add_le a00 (a10 * u); rw [abs_mul] at this
        nlinarith [abs_nonneg a10, abs_nonneg a01, abs_nonneg a11, hu_abs]
      calc |a00 + a10 * u| * |S1 u| ≤ C1 * (M2 * u ^ 2) := mul_le_mul ha hs1 (abs_nonneg _) hC1_nn
        _ = C1 * M2 * u ^ 2 := by ring
    have h3 : |(b00 + b10 * u) * R1 u| ≤ C2 * M1 * u ^ 2 := by
      rw [abs_mul]
      have hb : |b00 + b10 * u| ≤ C2 := by
        have := abs_add_le b00 (b10 * u); rw [abs_mul] at this
        nlinarith [abs_nonneg b10, abs_nonneg b01, abs_nonneg b11, hu_abs]
      calc |b00 + b10 * u| * |R1 u| ≤ C2 * (M1 * u ^ 2) := mul_le_mul hb hr1 (abs_nonneg _) hC2_nn
        _ = C2 * M1 * u ^ 2 := by ring
    have h4 : |R1 u * S1 u| ≤ M1 * M2 * u ^ 2 := by
      rw [abs_mul]
      calc |R1 u| * |S1 u| ≤ (M1 * u ^ 2) * (M2 * u ^ 2) := mul_le_mul hr1 hs1 (abs_nonneg _) (by positivity)
        _ = (M1 * M2 * u ^ 2) * u ^ 2 := by ring
        _ ≤ (M1 * M2 * u ^ 2) * 1 := mul_le_mul_of_nonneg_left hu2_le (by positivity)
        _ = M1 * M2 * u ^ 2 := mul_one _
    have htri := abs_add_le (a10 * b10 * u ^ 2 + (a00 + a10 * u) * S1 u + (b00 + b10 * u) * R1 u) (R1 u * S1 u)
    have htri2 := abs_add_le (a10 * b10 * u ^ 2 + (a00 + a10 * u) * S1 u) ((b00 + b10 * u) * R1 u)
    have htri3 := abs_add_le (a10 * b10 * u ^ 2) ((a00 + a10 * u) * S1 u)
    have hleM : |a10| * |b10| + C1 * M2 + C2 * M1 + M1 * M2 ≤ M := by
      dsimp only [M]; nlinarith [abs_nonneg a01, abs_nonneg b01, abs_nonneg a10, abs_nonneg b10,
        abs_nonneg a11, abs_nonneg b11, hM1, hM2, hC1_nn, hC2_nn]
    nlinarith [sq_nonneg u]
  · intro v hv
    have hv_abs : |v| ≤ 1 := abs_le.mpr hv
    have hv2_le : v ^ 2 ≤ 1 := by nlinarith [sq_abs v]
    have hr2 := hR2 v hv; have hs2 := hS2 v hv
    have h1 : |a01 * b01 * v ^ 2| ≤ |a01| * |b01| * v ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg v)]
    have h2 : |(a00 + a01 * v) * S2 v| ≤ C1 * M2 * v ^ 2 := by
      rw [abs_mul]
      have ha : |a00 + a01 * v| ≤ C1 := by
        have := abs_add_le a00 (a01 * v); rw [abs_mul] at this
        nlinarith [abs_nonneg a10, abs_nonneg a01, abs_nonneg a11, hv_abs]
      calc |a00 + a01 * v| * |S2 v| ≤ C1 * (M2 * v ^ 2) := mul_le_mul ha hs2 (abs_nonneg _) hC1_nn
        _ = C1 * M2 * v ^ 2 := by ring
    have h3 : |(b00 + b01 * v) * R2 v| ≤ C2 * M1 * v ^ 2 := by
      rw [abs_mul]
      have hb : |b00 + b01 * v| ≤ C2 := by
        have := abs_add_le b00 (b01 * v); rw [abs_mul] at this
        nlinarith [abs_nonneg b10, abs_nonneg b01, abs_nonneg b11, hv_abs]
      calc |b00 + b01 * v| * |R2 v| ≤ C2 * (M1 * v ^ 2) := mul_le_mul hb hr2 (abs_nonneg _) hC2_nn
        _ = C2 * M1 * v ^ 2 := by ring
    have h4 : |R2 v * S2 v| ≤ M1 * M2 * v ^ 2 := by
      rw [abs_mul]
      calc |R2 v| * |S2 v| ≤ (M1 * v ^ 2) * (M2 * v ^ 2) := mul_le_mul hr2 hs2 (abs_nonneg _) (by positivity)
        _ = (M1 * M2 * v ^ 2) * v ^ 2 := by ring
        _ ≤ (M1 * M2 * v ^ 2) * 1 := mul_le_mul_of_nonneg_left hv2_le (by positivity)
        _ = M1 * M2 * v ^ 2 := mul_one _
    have htri := abs_add_le (a01 * b01 * v ^ 2 + (a00 + a01 * v) * S2 v + (b00 + b01 * v) * R2 v) (R2 v * S2 v)
    have htri2 := abs_add_le (a01 * b01 * v ^ 2 + (a00 + a01 * v) * S2 v) ((b00 + b01 * v) * R2 v)
    have htri3 := abs_add_le (a01 * b01 * v ^ 2) ((a00 + a01 * v) * S2 v)
    have hleM : |a01| * |b01| + C1 * M2 + C2 * M1 + M1 * M2 ≤ M := by
      dsimp only [M]; nlinarith [abs_nonneg a01, abs_nonneg b01, abs_nonneg a10, abs_nonneg b10,
        abs_nonneg a11, abs_nonneg b11, hM1, hM2, hC1_nn, hC2_nn]
    nlinarith [sq_nonneg v]
  · intro u hu v hv
    have hu_abs : |u| ≤ 1 := abs_le.mpr hu
    have hv_abs : |v| ≤ 1 := abs_le.mpr hv
    have hu2_le1 : u ^ 2 ≤ 1 := by nlinarith [sq_abs u]
    have hv2_le1 : v ^ 2 ≤ 1 := by nlinarith [sq_abs v]
    set eF : ℝ := F u v - (a00 + a10 * u + a01 * v + a11 * u * v + R1 u + R2 v)
    set eG : ℝ := G u v - (b00 + b10 * u + b01 * v + b11 * u * v + S1 u + S2 v)
    have heF : |eF| ≤ M1 * (u ^ 2 * |v| + |u| * v ^ 2) := hE1 u hu v hv
    have heG : |eG| ≤ M2 * (u ^ 2 * |v| + |u| * v ^ 2) := hE2 u hu v hv
    have hr1 := hR1 u hu; have hr2 := hR2 v hv
    have hs1 := hS1 u hu; have hs2 := hS2 v hv
    have hF_bd : |F u v| ≤ C1 + 2 * M1 := by
      have hlin : |a00 + a10 * u + a01 * v + a11 * u * v + R1 u + R2 v| ≤ C1 := by
        have h1 := abs_add_le (a00 + a10 * u + a01 * v + a11 * u * v + R1 u) (R2 v)
        have h2 := abs_add_le (a00 + a10 * u + a01 * v + a11 * u * v) (R1 u)
        have h3 := abs_add_le (a00 + a10 * u + a01 * v) (a11 * u * v)
        have h4 := abs_add_le (a00 + a10 * u) (a01 * v)
        have h5 := abs_add_le a00 (a10 * u)
        have h10 : |a10 * u| ≤ |a10| := by rw [abs_mul]; nlinarith [abs_nonneg a10]
        have h01 : |a01 * v| ≤ |a01| := by rw [abs_mul]; nlinarith [abs_nonneg a01]
        have h11 : |a11 * u * v| ≤ |a11| := by
          rw [abs_mul, abs_mul]; have : |u| * |v| ≤ 1 := by nlinarith [abs_nonneg u, abs_nonneg v]
          nlinarith [abs_nonneg a11]
        nlinarith [hr1, hr2, hu2_le1, hv2_le1]
      have he1 : |eF| ≤ 2 * M1 := by
        have : u ^ 2 * |v| + |u| * v ^ 2 ≤ 2 := by nlinarith [abs_nonneg u, abs_nonneg v]
        nlinarith
      have hsum : F u v = (a00 + a10 * u + a01 * v + a11 * u * v + R1 u + R2 v) + eF := by simp [eF]
      rw [hsum]
      linarith [abs_add_le (a00 + a10 * u + a01 * v + a11 * u * v + R1 u + R2 v) eF]
    have hG_bd : |b00 + b10 * u + b01 * v + b11 * u * v + S1 u + S2 v| ≤ C2 := by
      have h1 := abs_add_le (b00 + b10 * u + b01 * v + b11 * u * v + S1 u) (S2 v)
      have h2 := abs_add_le (b00 + b10 * u + b01 * v + b11 * u * v) (S1 u)
      have h3 := abs_add_le (b00 + b10 * u + b01 * v) (b11 * u * v)
      have h4 := abs_add_le (b00 + b10 * u) (b01 * v)
      have h5 := abs_add_le b00 (b10 * u)
      have h10 : |b10 * u| ≤ |b10| := by rw [abs_mul]; nlinarith [abs_nonneg b10]
      have h01 : |b01 * v| ≤ |b01| := by rw [abs_mul]; nlinarith [abs_nonneg b01]
      have h11 : |b11 * u * v| ≤ |b11| := by
        rw [abs_mul, abs_mul]; have : |u| * |v| ≤ 1 := by nlinarith [abs_nonneg u, abs_nonneg v]
        nlinarith [abs_nonneg b11]
      nlinarith [hs1, hs2, hu2_le1, hv2_le1]
    set W : ℝ := u ^ 2 * |v| + |u| * v ^ 2
    have hW_nn : 0 ≤ W := by positivity
    have hid : F u v * G u v - (a00 * b00 + (a00 * b10 + a10 * b00) * u +
        (a00 * b01 + a01 * b00) * v + (a00 * b11 + a10 * b01 + a01 * b10 + a11 * b00) * u * v +
        P1 u + P2 v) =
        F u v * eG + eF * (b00 + b10 * u + b01 * v + b11 * u * v + S1 u + S2 v) +
        ((a10 * b11 + a11 * b10) * u ^ 2 * v + (a01 * b11 + a11 * b01) * u * v ^ 2 +
          a11 * b11 * u ^ 2 * v ^ 2) +
        ((a01 * v + a11 * u * v + R2 v) * S1 u + (b01 * v + b11 * u * v + S2 v) * R1 u) +
        ((a10 * u + a11 * u * v + R1 u) * S2 v + (b10 * u + b11 * u * v + S1 u) * R2 v) := by
      simp only [eF, eG, P1, P2]; ring
    rw [hid]
    have ht1 : |F u v * eG| ≤ (C1 + 2 * M1) * M2 * W := by
      rw [abs_mul]
      calc |F u v| * |eG| ≤ (C1 + 2 * M1) * (M2 * W) := mul_le_mul hF_bd heG (abs_nonneg _) (by positivity)
        _ = (C1 + 2 * M1) * M2 * W := by ring
    have ht2 : |eF * (b00 + b10 * u + b01 * v + b11 * u * v + S1 u + S2 v)| ≤ C2 * M1 * W := by
      rw [abs_mul]
      calc |eF| * |b00 + b10 * u + b01 * v + b11 * u * v + S1 u + S2 v| ≤ (M1 * W) * C2 :=
            mul_le_mul heF hG_bd (abs_nonneg _) (by positivity)
        _ = C2 * M1 * W := by ring
    have ht3 : |(a10 * b11 + a11 * b10) * u ^ 2 * v + (a01 * b11 + a11 * b01) * u * v ^ 2 +
        a11 * b11 * u ^ 2 * v ^ 2| ≤
        (|a10| * |b11| + |a11| * |b10| + |a01| * |b11| + |a11| * |b01| + |a11| * |b11|) * W := by
      have hA : |(a10 * b11 + a11 * b10) * u ^ 2 * v| ≤ (|a10| * |b11| + |a11| * |b10|) * (u ^ 2 * |v|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg u), mul_assoc]
        exact mul_le_mul_of_nonneg_right (by simpa [abs_mul] using abs_add_le (a10 * b11) (a11 * b10)) (by positivity)
      have hB : |(a01 * b11 + a11 * b01) * u * v ^ 2| ≤ (|a01| * |b11| + |a11| * |b01|) * (|u| * v ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg v), mul_assoc]
        exact mul_le_mul_of_nonneg_right (by simpa [abs_mul] using abs_add_le (a01 * b11) (a11 * b01)) (by positivity)
      have hC : |a11 * b11 * u ^ 2 * v ^ 2| ≤ |a11| * |b11| * (u ^ 2 * |v|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg u), abs_of_nonneg (sq_nonneg v)]
        have hv_sq : v ^ 2 ≤ |v| := by rw [← sq_abs v]; nlinarith [abs_nonneg v]
        nlinarith [abs_nonneg a11, abs_nonneg b11, sq_nonneg u]
      have t1 := abs_add_le ((a10 * b11 + a11 * b10) * u ^ 2 * v + (a01 * b11 + a11 * b01) * u * v ^ 2) (a11 * b11 * u ^ 2 * v ^ 2)
      have t2 := abs_add_le ((a10 * b11 + a11 * b10) * u ^ 2 * v) ((a01 * b11 + a11 * b01) * u * v ^ 2)
      dsimp only [W]
      nlinarith [abs_nonneg a10, abs_nonneg b10, abs_nonneg a01, abs_nonneg b01, abs_nonneg a11, abs_nonneg b11,
        mul_nonneg (sq_nonneg u) (abs_nonneg v), mul_nonneg (abs_nonneg u) (sq_nonneg v)]
    have ht4 : |(a01 * v + a11 * u * v + R2 v) * S1 u + (b01 * v + b11 * u * v + S2 v) * R1 u| ≤
        ((|a01| + |a11| + M1) * M2 + (|b01| + |b11| + M2) * M1) * (u ^ 2 * |v|) := by
      have hA : |a01 * v + a11 * u * v + R2 v| ≤ (|a01| + |a11| + M1) * |v| := by
        have t1 := abs_add_le (a01 * v + a11 * u * v) (R2 v)
        have t2 := abs_add_le (a01 * v) (a11 * u * v)
        have h1 : |a01 * v| = |a01| * |v| := abs_mul a01 v
        have h2 : |a11 * u * v| ≤ |a11| * |v| := by rw [abs_mul, abs_mul]; nlinarith [abs_nonneg a11, abs_nonneg v]
        have h3 : |R2 v| ≤ M1 * |v| := by have : v ^ 2 ≤ |v| := by rw [← sq_abs v]; nlinarith [abs_nonneg v]; nlinarith [hr2]
        nlinarith
      have hB : |b01 * v + b11 * u * v + S2 v| ≤ (|b01| + |b11| + M2) * |v| := by
        have t1 := abs_add_le (b01 * v + b11 * u * v) (S2 v)
        have t2 := abs_add_le (b01 * v) (b11 * u * v)
        have h1 : |b01 * v| = |b01| * |v| := abs_mul b01 v
        have h2 : |b11 * u * v| ≤ |b11| * |v| := by rw [abs_mul, abs_mul]; nlinarith [abs_nonneg b11, abs_nonneg v]
        have h3 : |S2 v| ≤ M2 * |v| := by have : v ^ 2 ≤ |v| := by rw [← sq_abs v]; nlinarith [abs_nonneg v]; nlinarith [hs2]
        nlinarith
      have hAB := abs_add_le ((a01 * v + a11 * u * v + R2 v) * S1 u) ((b01 * v + b11 * u * v + S2 v) * R1 u)
      rw [abs_mul, abs_mul] at hAB
      have pA : |a01 * v + a11 * u * v + R2 v| * |S1 u| ≤ (|a01| + |a11| + M1) * M2 * (u ^ 2 * |v|) := by
        calc _ ≤ ((|a01| + |a11| + M1) * |v|) * (M2 * u ^ 2) := mul_le_mul hA hs1 (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have pB : |b01 * v + b11 * u * v + S2 v| * |R1 u| ≤ (|b01| + |b11| + M2) * M1 * (u ^ 2 * |v|) := by
        calc _ ≤ ((|b01| + |b11| + M2) * |v|) * (M1 * u ^ 2) := mul_le_mul hB hr1 (abs_nonneg _) (by positivity)
          _ = _ := by ring
      linarith
    have ht5 : |(a10 * u + a11 * u * v + R1 u) * S2 v + (b10 * u + b11 * u * v + S1 u) * R2 v| ≤
        ((|a10| + |a11| + M1) * M2 + (|b10| + |b11| + M2) * M1) * (|u| * v ^ 2) := by
      have hA : |a10 * u + a11 * u * v + R1 u| ≤ (|a10| + |a11| + M1) * |u| := by
        have t1 := abs_add_le (a10 * u + a11 * u * v) (R1 u)
        have t2 := abs_add_le (a10 * u) (a11 * u * v)
        have h1 : |a10 * u| = |a10| * |u| := abs_mul a10 u
        have h2 : |a11 * u * v| ≤ |a11| * |u| := by rw [abs_mul, abs_mul]; nlinarith [abs_nonneg a11, abs_nonneg u]
        have h3 : |R1 u| ≤ M1 * |u| := by have : u ^ 2 ≤ |u| := by rw [← sq_abs u]; nlinarith [abs_nonneg u]; nlinarith [hr1]
        nlinarith
      have hB : |b10 * u + b11 * u * v + S1 u| ≤ (|b10| + |b11| + M2) * |u| := by
        have t1 := abs_add_le (b10 * u + b11 * u * v) (S1 u)
        have t2 := abs_add_le (b10 * u) (b11 * u * v)
        have h1 : |b10 * u| = |b10| * |u| := abs_mul b10 u
        have h2 : |b11 * u * v| ≤ |b11| * |u| := by rw [abs_mul, abs_mul]; nlinarith [abs_nonneg b11, abs_nonneg u]
        have h3 : |S1 u| ≤ M2 * |u| := by have : u ^ 2 ≤ |u| := by rw [← sq_abs u]; nlinarith [abs_nonneg u]; nlinarith [hs1]
        nlinarith
      have hAB := abs_add_le ((a10 * u + a11 * u * v + R1 u) * S2 v) ((b10 * u + b11 * u * v + S1 u) * R2 v)
      rw [abs_mul, abs_mul] at hAB
      have pA : |a10 * u + a11 * u * v + R1 u| * |S2 v| ≤ (|a10| + |a11| + M1) * M2 * (|u| * v ^ 2) := by
        calc _ ≤ ((|a10| + |a11| + M1) * |u|) * (M2 * v ^ 2) := mul_le_mul hA hs2 (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have pB : |b10 * u + b11 * u * v + S1 u| * |R2 v| ≤ (|b10| + |b11| + M2) * M1 * (|u| * v ^ 2) := by
        calc _ ≤ ((|b10| + |b11| + M2) * |u|) * (M1 * v ^ 2) := mul_le_mul hB hr2 (abs_nonneg _) (by positivity)
          _ = _ := by ring
      linarith
    have ha1 := abs_add_le
      (F u v * eG + eF * (b00 + b10 * u + b01 * v + b11 * u * v + S1 u + S2 v) +
        ((a10 * b11 + a11 * b10) * u ^ 2 * v + (a01 * b11 + a11 * b01) * u * v ^ 2 +
          a11 * b11 * u ^ 2 * v ^ 2) +
        ((a01 * v + a11 * u * v + R2 v) * S1 u + (b01 * v + b11 * u * v + S2 v) * R1 u))
      ((a10 * u + a11 * u * v + R1 u) * S2 v + (b10 * u + b11 * u * v + S1 u) * R2 v)
    have ha2 := abs_add_le
      (F u v * eG + eF * (b00 + b10 * u + b01 * v + b11 * u * v + S1 u + S2 v) +
        ((a10 * b11 + a11 * b10) * u ^ 2 * v + (a01 * b11 + a11 * b01) * u * v ^ 2 +
          a11 * b11 * u ^ 2 * v ^ 2))
      ((a01 * v + a11 * u * v + R2 v) * S1 u + (b01 * v + b11 * u * v + S2 v) * R1 u)
    have ha3 := abs_add_le
      (F u v * eG + eF * (b00 + b10 * u + b01 * v + b11 * u * v + S1 u + S2 v))
      ((a10 * b11 + a11 * b10) * u ^ 2 * v + (a01 * b11 + a11 * b01) * u * v ^ 2 +
        a11 * b11 * u ^ 2 * v ^ 2)
    have ha4 := abs_add_le (F u v * eG) (eF * (b00 + b10 * u + b01 * v + b11 * u * v + S1 u + S2 v))
    have h4W : u ^ 2 * |v| ≤ W := by dsimp only [W]; linarith [mul_nonneg (abs_nonneg u) (sq_nonneg v)]
    have h5W : |u| * v ^ 2 ≤ W := by dsimp only [W]; linarith [mul_nonneg (sq_nonneg u) (abs_nonneg v)]
    have h4' : |(a01 * v + a11 * u * v + R2 v) * S1 u + (b01 * v + b11 * u * v + S2 v) * R1 u| ≤
        ((|a01| + |a11| + M1) * M2 + (|b01| + |b11| + M2) * M1) * W :=
      ht4.trans (mul_le_mul_of_nonneg_left h4W (by positivity))
    have h5' : |(a10 * u + a11 * u * v + R1 u) * S2 v + (b10 * u + b11 * u * v + S1 u) * R2 v| ≤
        ((|a10| + |a11| + M1) * M2 + (|b10| + |b11| + M2) * M1) * W :=
      ht5.trans (mul_le_mul_of_nonneg_left h5W (by positivity))
    have hsum_le : (C1 + 2 * M1) * M2 + C2 * M1 +
        (|a10| * |b11| + |a11| * |b10| + |a01| * |b11| + |a11| * |b01| + |a11| * |b11|) +
        ((|a01| + |a11| + M1) * M2 + (|b01| + |b11| + M2) * M1) +
        ((|a10| + |a11| + M1) * M2 + (|b10| + |b11| + M2) * M1) ≤ M := by
      dsimp only [M]
      nlinarith [abs_nonneg a10, abs_nonneg b10, abs_nonneg a01, abs_nonneg b01, hC1_nn, hC2_nn, hM1, hM2]
    nlinarith

lemma isJet11Poly_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a00 a10 a01 a11 : ι → ℝ) :
    isJet11Poly (fun u v => ∏ l ∈ s, (a00 l + a10 l * u + a01 l * v + a11 l * u * v))
      (∏ l ∈ s, a00 l)
      (∑ i ∈ s, ∏ l ∈ s, if l = i then a10 l else a00 l)
      (∑ k ∈ s, ∏ l ∈ s, if l = k then a01 l else a00 l)
      (∑ k ∈ s, ∑ i ∈ s, ∏ l ∈ s,
        if l = k then (if l = i then a11 l else a01 l) else (if l = i then a10 l else a00 l)) := by
  induction s using Finset.induction_on with
  | empty => simpa using isJet11Poly_const 1
  | insert j s hj ih =>
      have hmul := isJet11Poly_mul (isJet11Poly_exact (a00 j) (a10 j) (a01 j) (a11 j)) ih
      have hfun : (fun u v => ∏ l ∈ insert j s, (a00 l + a10 l * u + a01 l * v + a11 l * u * v)) =
          (fun u v => (a00 j + a10 j * u + a01 j * v + a11 j * u * v) *
            ∏ l ∈ s, (a00 l + a10 l * u + a01 l * v + a11 l * u * v)) := by
        funext u v; exact Finset.prod_insert hj
      rw [hfun]
      have hc00 : ∏ l ∈ insert j s, a00 l = a00 j * ∏ l ∈ s, a00 l := Finset.prod_insert hj
      have hc10 : (∑ i ∈ insert j s, ∏ l ∈ insert j s, if l = i then a10 l else a00 l) =
          a00 j * (∑ i ∈ s, ∏ l ∈ s, if l = i then a10 l else a00 l) + a10 j * (∏ l ∈ s, a00 l) := by
        rw [Finset.sum_insert hj, Finset.prod_insert hj, if_pos rfl, add_comm]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i hi => ?_)
          rw [Finset.prod_insert hj, if_neg (fun h => hj (h ▸ hi))]
        · congr 1; refine Finset.prod_congr rfl (fun l hl => if_neg (fun h => hj (h ▸ hl)))
      have hc01 : (∑ k ∈ insert j s, ∏ l ∈ insert j s, if l = k then a01 l else a00 l) =
          a00 j * (∑ k ∈ s, ∏ l ∈ s, if l = k then a01 l else a00 l) + a01 j * (∏ l ∈ s, a00 l) := by
        rw [Finset.sum_insert hj, Finset.prod_insert hj, if_pos rfl, add_comm]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k hk => ?_)
          rw [Finset.prod_insert hj, if_neg (fun h => hj (h ▸ hk))]
        · congr 1; refine Finset.prod_congr rfl (fun l hl => if_neg (fun h => hj (h ▸ hl)))
      have hc11 : (∑ k ∈ insert j s, ∑ i ∈ insert j s, ∏ l ∈ insert j s,
            if l = k then (if l = i then a11 l else a01 l) else (if l = i then a10 l else a00 l)) =
          a00 j * (∑ k ∈ s, ∑ i ∈ s, ∏ l ∈ s,
            if l = k then (if l = i then a11 l else a01 l) else (if l = i then a10 l else a00 l)) +
          a10 j * (∑ k ∈ s, ∏ l ∈ s, if l = k then a01 l else a00 l) +
          a01 j * (∑ i ∈ s, ∏ l ∈ s, if l = i then a10 l else a00 l) +
          a11 j * (∏ l ∈ s, a00 l) := by
        rw [Finset.sum_insert hj]
        have hk_j : (∑ i ∈ insert j s, ∏ l ∈ insert j s,
            if l = j then (if l = i then a11 l else a01 l) else (if l = i then a10 l else a00 l)) =
            a11 j * (∏ l ∈ s, a00 l) + a01 j * (∑ i ∈ s, ∏ l ∈ s, if l = i then a10 l else a00 l) := by
          rw [Finset.sum_insert hj, Finset.prod_insert hj, if_pos rfl, if_pos rfl]
          congr 1
          · congr 1; refine Finset.prod_congr rfl (fun l hl => by simp [show l ≠ j from fun h => hj (h ▸ hl)])
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i hi => ?_)
            rw [Finset.prod_insert hj, if_pos rfl, if_neg (fun h => hj (h ▸ hi))]
            congr 1; refine Finset.prod_congr rfl (fun l hl => by simp [show l ≠ j from fun h => hj (h ▸ hl)])
        have hk_s : (∑ k ∈ s, ∑ i ∈ insert j s, ∏ l ∈ insert j s,
            if l = k then (if l = i then a11 l else a01 l) else (if l = i then a10 l else a00 l)) =
            a10 j * (∑ k ∈ s, ∏ l ∈ s, if l = k then a01 l else a00 l) +
            a00 j * (∑ k ∈ s, ∑ i ∈ s, ∏ l ∈ s,
              if l = k then (if l = i then a11 l else a01 l) else (if l = i then a10 l else a00 l)) := by
          simp_rw [Finset.sum_insert hj]
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl (fun k hk => ?_)
            rw [Finset.prod_insert hj, if_neg (fun h => hj (h ▸ hk)), if_pos rfl]
            congr 1; refine Finset.prod_congr rfl (fun l hl => by simp [show l ≠ j from fun h => hj (h ▸ hl)])
          · refine Finset.sum_congr rfl (fun k hk => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i hi => ?_)
            rw [Finset.prod_insert hj, if_neg (fun h => hj (h ▸ hk)), if_neg (fun h => hj (h ▸ hi))]
        rw [hk_j, hk_s]; ring
      rw [hc00, hc10, hc01, hc11]
      exact hmul

/-- Univariate cubic jet polynomial approximation on `[-1, 1]` whose `(c0, c1, c2, c3)`
coefficients are uniquely determined. -/
def isJet3Poly (F : ℝ → ℝ) (c0 c1 c2 c3 : ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    |F u - (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3)| ≤ M * |u| ^ 4

lemma isJet3Poly_unique {F : ℝ → ℝ} {c0 c1 c2 c3 d0 d1 d2 d3 : ℝ}
    (h1 : isJet3Poly F c0 c1 c2 c3) (h2 : isJet3Poly F d0 d1 d2 d3) :
    c0 = d0 ∧ c1 = d1 ∧ c2 = d2 ∧ c3 = d3 := by
  rcases h1 with ⟨M1, hM1, hE1⟩
  rcases h2 with ⟨M2, hM2, hE2⟩
  have hdiff : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      |(c0 - d0) + (c1 - d1) * u + (c2 - d2) * u ^ 2 + (c3 - d3) * u ^ 3| ≤ (M1 + M2) * |u| ^ 4 := by
    intro u hu
    have htri := abs_sub (F u - (d0 + d1 * u + d2 * u ^ 2 + d3 * u ^ 3))
      (F u - (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3))
    have hid : (F u - (d0 + d1 * u + d2 * u ^ 2 + d3 * u ^ 3)) -
        (F u - (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3)) =
        (c0 - d0) + (c1 - d1) * u + (c2 - d2) * u ^ 2 + (c3 - d3) * u ^ 3 := by ring
    rw [hid] at htri
    linarith [hE1 u hu, hE2 u hu]
  have h0 : c0 = d0 := by
    have := hdiff 0 ⟨by norm_num, by norm_num⟩
    simp at this
    linarith
  subst h0
  have hlin : ∀ {a b c C : ℝ}, 0 ≤ C →
      (∀ t : ℝ, 0 < t → t ≤ 1 → |a + b * t + c * t ^ 2| ≤ C * t) → a = 0 := by
    intro a b c C hC hbd
    by_contra ha
    set K : ℝ := |b| + |c| + C + 1
    have hK_pos : 0 < K := by positivity
    set t : ℝ := min 1 (|a| / (2 * K))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (abs_pos.mpr ha) (by positivity))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_le2 : t ≤ |a| / (2 * K) := min_le_right _ _
    have h1 := hbd t ht_pos ht_le1
    have htri := abs_add_le (a + b * t + c * t ^ 2) (-(b * t + c * t ^ 2))
    have hid : (a + b * t + c * t ^ 2) + (-(b * t + c * t ^ 2)) = a := by ring
    rw [hid, abs_neg] at htri
    have hbc : |b * t + c * t ^ 2| ≤ (|b| + |c|) * t := by
      have := abs_add_le (b * t) (c * t ^ 2)
      rw [abs_mul, abs_mul, abs_of_pos ht_pos, abs_of_pos (sq_pos_of_pos ht_pos)] at this
      nlinarith [abs_nonneg c]
    have hlt : K * t < |a| := by
      have h1' : K * t ≤ K * (|a| / (2 * K)) := mul_le_mul_of_nonneg_left ht_le2 hK_pos.le
      have h2' : K * (|a| / (2 * K)) = |a| / 2 := by field_simp [hK_pos.ne']
      linarith [abs_pos.mpr ha]
    nlinarith
  have h1 : c1 = d1 := by
    have hsub : c1 - d1 = 0 := hlin (b := c2 - d2) (c := c3 - d3) (C := M1 + M2) (add_nonneg hM1 hM2)
      (fun t ht1 ht2 => by
        have h := hdiff t ⟨by linarith, ht2⟩
        simp only [sub_self, zero_add, abs_of_pos ht1] at h
        have hfac : (c1 - d1) * t + (c2 - d2) * t ^ 2 + (c3 - d3) * t ^ 3 =
            t * ((c1 - d1) + (c2 - d2) * t + (c3 - d3) * t ^ 2) := by ring
        rw [hfac, abs_mul, abs_of_pos ht1] at h
        have ht3 : t ^ 3 ≤ t := by nlinarith [sq_nonneg t]
        nlinarith)
    linarith
  subst h1
  have h2 : c2 = d2 := by
    have hsub : c2 - d2 = 0 := hlin (b := c3 - d3) (c := 0) (C := M1 + M2) (add_nonneg hM1 hM2)
      (fun t ht1 ht2 => by
        have h := hdiff t ⟨by linarith, ht2⟩
        simp only [sub_self, zero_mul, zero_add, abs_of_pos ht1] at h
        have hfac : (c2 - d2) * t ^ 2 + (c3 - d3) * t ^ 3 =
            t ^ 2 * ((c2 - d2) + (c3 - d3) * t + 0 * t ^ 2) := by ring
        rw [hfac, abs_mul, abs_of_pos (sq_pos_of_pos ht1)] at h
        have ht2_le : t ^ 2 ≤ t := by nlinarith
        nlinarith [sq_pos_of_pos ht1])
    linarith
  subst h2
  have h3 : c3 = d3 := by
    have hsub : c3 - d3 = 0 := hlin (b := 0) (c := 0) (C := M1 + M2) (add_nonneg hM1 hM2)
      (fun t ht1 ht2 => by
        have h := hdiff t ⟨by linarith, ht2⟩
        simp only [sub_self, zero_mul, zero_add, abs_of_pos ht1] at h
        rw [abs_mul, abs_of_pos (pow_pos ht1 3)] at h
        have hdiv : |c3 - d3| ≤ (M1 + M2) * t := by nlinarith [pow_pos ht1 3]
        simpa using hdiv)
    linarith
  exact ⟨rfl, rfl, rfl, h3⟩

lemma isJet3Poly_exact (c0 c1 c2 c3 : ℝ) :
    isJet3Poly (fun u => c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3) c0 c1 c2 c3 :=
  ⟨0, le_rfl, fun _ _ => by simp⟩

lemma isJet3Poly_zero : isJet3Poly (fun _ => 0) 0 0 0 0 := by
  simpa using isJet3Poly_exact 0 0 0 0

lemma isJet3Poly_const (c : ℝ) : isJet3Poly (fun _ => c) c 0 0 0 := by
  simpa using isJet3Poly_exact c 0 0 0

lemma isJet3Poly_const_mul (k : ℝ) {F : ℝ → ℝ} {c0 c1 c2 c3 : ℝ}
    (h : isJet3Poly F c0 c1 c2 c3) :
    isJet3Poly (fun u => k * F u) (k * c0) (k * c1) (k * c2) (k * c3) := by
  rcases h with ⟨M, hM, hE⟩
  refine ⟨|k| * M, mul_nonneg (abs_nonneg k) hM, fun u hu => ?_⟩
  have hid : k * F u - (k * c0 + k * c1 * u + k * c2 * u ^ 2 + k * c3 * u ^ 3) =
      k * (F u - (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3)) := by ring
  rw [hid, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hE u hu) (abs_nonneg k)

lemma isJet3Poly_add {F G : ℝ → ℝ} {a0 a1 a2 a3 b0 b1 b2 b3 : ℝ}
    (hF : isJet3Poly F a0 a1 a2 a3) (hG : isJet3Poly G b0 b1 b2 b3) :
    isJet3Poly (fun u => F u + G u) (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) := by
  rcases hF with ⟨M1, hM1, hE1⟩
  rcases hG with ⟨M2, hM2, hE2⟩
  refine ⟨M1 + M2, add_nonneg hM1 hM2, fun u hu => ?_⟩
  have hid : (F u + G u) - ((a0 + b0) + (a1 + b1) * u + (a2 + b2) * u ^ 2 + (a3 + b3) * u ^ 3) =
      (F u - (a0 + a1 * u + a2 * u ^ 2 + a3 * u ^ 3)) +
      (G u - (b0 + b1 * u + b2 * u ^ 2 + b3 * u ^ 3)) := by ring
  rw [hid]
  linarith [abs_add_le (F u - (a0 + a1 * u + a2 * u ^ 2 + a3 * u ^ 3))
    (G u - (b0 + b1 * u + b2 * u ^ 2 + b3 * u ^ 3)), hE1 u hu, hE2 u hu]

lemma isJet3Poly_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → ℝ → ℝ) (c0 c1 c2 c3 : ι → ℝ)
    (h : ∀ i ∈ s, isJet3Poly (F i) (c0 i) (c1 i) (c2 i) (c3 i)) :
    isJet3Poly (fun u => ∑ i ∈ s, F i u)
      (∑ i ∈ s, c0 i) (∑ i ∈ s, c1 i) (∑ i ∈ s, c2 i) (∑ i ∈ s, c3 i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isJet3Poly_zero
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact isJet3Poly_add (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma isJet3Poly_mul {F G : ℝ → ℝ} {a0 a1 a2 a3 b0 b1 b2 b3 : ℝ}
    (hF : isJet3Poly F a0 a1 a2 a3) (hG : isJet3Poly G b0 b1 b2 b3) :
    isJet3Poly (fun u => F u * G u)
      (a0 * b0) (a0 * b1 + a1 * b0) (a0 * b2 + a1 * b1 + a2 * b0)
      (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) := by
  rcases hF with ⟨M1, hM1, hE1⟩
  rcases hG with ⟨M2, hM2, hE2⟩
  set C1 : ℝ := |a0| + |a1| + |a2| + |a3| + M1
  set C2 : ℝ := |b0| + |b1| + |b2| + |b3|
  set M : ℝ := C1 * M2 + C2 * M1 +
    (|a1| * |b3| + |a2| * |b2| + |a3| * |b1| + |a2| * |b3| + |a3| * |b2| + |a3| * |b3|)
  refine ⟨M, by positivity, fun u hu => ?_⟩
  have hu_abs : |u| ≤ 1 := abs_le.mpr hu
  have hu_p1 : |u| ^ 1 ≤ 1 := by simpa using hu_abs
  have hu_p2 : |u| ^ 2 ≤ 1 := by nlinarith [abs_nonneg u]
  have hu_p3 : |u| ^ 3 ≤ 1 := by nlinarith [abs_nonneg u]
  have hu_p4 : |u| ^ 4 ≤ 1 := by nlinarith [abs_nonneg u]
  set PA : ℝ := a0 + a1 * u + a2 * u ^ 2 + a3 * u ^ 3
  set PB : ℝ := b0 + b1 * u + b2 * u ^ 2 + b3 * u ^ 3
  set eF : ℝ := F u - PA
  set eG : ℝ := G u - PB
  have heF : |eF| ≤ M1 * |u| ^ 4 := hE1 u hu
  have heG : |eG| ≤ M2 * |u| ^ 4 := hE2 u hu
  have hPA : |PA| ≤ |a0| + |a1| + |a2| + |a3| := by
    have t1 := abs_add_le (a0 + a1 * u + a2 * u ^ 2) (a3 * u ^ 3)
    have t2 := abs_add_le (a0 + a1 * u) (a2 * u ^ 2)
    have t3 := abs_add_le a0 (a1 * u)
    have h1 : |a1 * u| ≤ |a1| := by rw [abs_mul]; nlinarith [abs_nonneg a1]
    have h2 : |a2 * u ^ 2| ≤ |a2| := by rw [abs_mul, abs_pow]; nlinarith [abs_nonneg a2]
    have h3 : |a3 * u ^ 3| ≤ |a3| := by rw [abs_mul, abs_pow]; nlinarith [abs_nonneg a3]
    linarith
  have hF_bd : |F u| ≤ C1 := by
    have : F u = PA + eF := by simp [eF]
    rw [this]
    have := abs_add_le PA eF
    nlinarith
  have hPB : |PB| ≤ C2 := by
    have t1 := abs_add_le (b0 + b1 * u + b2 * u ^ 2) (b3 * u ^ 3)
    have t2 := abs_add_le (b0 + b1 * u) (b2 * u ^ 2)
    have t3 := abs_add_le b0 (b1 * u)
    have h1 : |b1 * u| ≤ |b1| := by rw [abs_mul]; nlinarith [abs_nonneg b1]
    have h2 : |b2 * u ^ 2| ≤ |b2| := by rw [abs_mul, abs_pow]; nlinarith [abs_nonneg b2]
    have h3 : |b3 * u ^ 3| ≤ |b3| := by rw [abs_mul, abs_pow]; nlinarith [abs_nonneg b3]
    linarith
  have hid : F u * G u - (a0 * b0 + (a0 * b1 + a1 * b0) * u + (a0 * b2 + a1 * b1 + a2 * b0) * u ^ 2 +
      (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) * u ^ 3) =
      F u * eG + eF * PB +
      ((a1 * b3 + a2 * b2 + a3 * b1) * u ^ 4 + (a2 * b3 + a3 * b2) * u ^ 5 + a3 * b3 * u ^ 6) := by
    simp only [eF, eG, PA, PB]; ring
  rw [hid]
  have ht1 : |F u * eG| ≤ C1 * M2 * |u| ^ 4 := by
    rw [abs_mul]; calc _ ≤ C1 * (M2 * |u| ^ 4) := mul_le_mul hF_bd heG (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have ht2 : |eF * PB| ≤ C2 * M1 * |u| ^ 4 := by
    rw [abs_mul]; calc _ ≤ (M1 * |u| ^ 4) * C2 := mul_le_mul heF hPB (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have ht3 : |(a1 * b3 + a2 * b2 + a3 * b1) * u ^ 4 + (a2 * b3 + a3 * b2) * u ^ 5 + a3 * b3 * u ^ 6| ≤
      (|a1| * |b3| + |a2| * |b2| + |a3| * |b1| + |a2| * |b3| + |a3| * |b2| + |a3| * |b3|) * |u| ^ 4 := by
    have hp5 : |u| ^ 5 ≤ |u| ^ 4 := by
      rw [show (5 : ℕ) = 4 + 1 by rfl, pow_succ]; nlinarith [pow_nonneg (abs_nonneg u) 4]
    have hp6 : |u| ^ 6 ≤ |u| ^ 4 := by
      rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add]; nlinarith [pow_nonneg (abs_nonneg u) 4]
    have hA : |(a1 * b3 + a2 * b2 + a3 * b1) * u ^ 4| ≤ (|a1| * |b3| + |a2| * |b2| + |a3| * |b1|) * |u| ^ 4 := by
      rw [abs_mul, abs_pow]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg u) 4)
      have t1 := abs_add_le (a1 * b3 + a2 * b2) (a3 * b1)
      have t2 := abs_add_le (a1 * b3) (a2 * b2)
      simp only [abs_mul] at t1 t2; linarith
    have hB : |(a2 * b3 + a3 * b2) * u ^ 5| ≤ (|a2| * |b3| + |a3| * |b2|) * |u| ^ 4 := by
      rw [abs_mul, abs_pow]
      have h1 : |a2 * b3 + a3 * b2| ≤ |a2| * |b3| + |a3| * |b2| := by
        simpa [abs_mul] using abs_add_le (a2 * b3) (a3 * b2)
      calc _ ≤ (|a2| * |b3| + |a3| * |b2|) * |u| ^ 5 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (abs_nonneg u) 5)
        _ ≤ (|a2| * |b3| + |a3| * |b2|) * |u| ^ 4 := mul_le_mul_of_nonneg_left hp5 (by positivity)
    have hC : |a3 * b3 * u ^ 6| ≤ |a3| * |b3| * |u| ^ 4 := by
      rw [abs_mul, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left hp6 (by positivity)
    have t1 := abs_add_le ((a1 * b3 + a2 * b2 + a3 * b1) * u ^ 4 + (a2 * b3 + a3 * b2) * u ^ 5) (a3 * b3 * u ^ 6)
    have t2 := abs_add_le ((a1 * b3 + a2 * b2 + a3 * b1) * u ^ 4) ((a2 * b3 + a3 * b2) * u ^ 5)
    linarith
  have t1 := abs_add_le (F u * eG + eF * PB)
    ((a1 * b3 + a2 * b2 + a3 * b1) * u ^ 4 + (a2 * b3 + a3 * b2) * u ^ 5 + a3 * b3 * u ^ 6)
  have t2 := abs_add_le (F u * eG) (eF * PB)
  dsimp only [M]; linarith

lemma isJet3Poly_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (w : ι → Fin 4 → ℝ) :
    isJet3Poly (fun u => ∏ l ∈ s, (w l 0 + w l 1 * u + w l 2 * u ^ 2 + w l 3 * u ^ 3))
      (∑ v ∈ (Finset.univ : Finset (s → Fin 4)).filter (fun v => ∑ l : s, (v l).val = 0), ∏ l : s, w l.1 (v l))
      (∑ v ∈ (Finset.univ : Finset (s → Fin 4)).filter (fun v => ∑ l : s, (v l).val = 1), ∏ l : s, w l.1 (v l))
      (∑ v ∈ (Finset.univ : Finset (s → Fin 4)).filter (fun v => ∑ l : s, (v l).val = 2), ∏ l : s, w l.1 (v l))
      (∑ v ∈ (Finset.univ : Finset (s → Fin 4)).filter (fun v => ∑ l : s, (v l).val = 3), ∏ l : s, w l.1 (v l)) := by
  have hexpand : ∀ u : ℝ,
      (∏ l ∈ s, (w l 0 + w l 1 * u + w l 2 * u ^ 2 + w l 3 * u ^ 3)) =
      ∑ v : s → Fin 4, (∏ l : s, w l.1 (v l)) * u ^ (∑ l : s, (v l).val) := by
    intro u
    have h1 : (∏ l ∈ s, (w l 0 + w l 1 * u + w l 2 * u ^ 2 + w l 3 * u ^ 3)) =
        ∏ l : s, ∑ k : Fin 4, w l.1 k * u ^ k.val := by
      rw [← Finset.prod_attach s]
      refine Finset.prod_congr rfl (fun l _ => ?_)
      rw [Fin.sum_univ_four]; simp; ring
    rw [h1, Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hsplit : ∀ u : ℝ,
      (∑ v : s → Fin 4, (∏ l : s, w l.1 (v l)) * u ^ (∑ l : s, (v l).val)) =
      (∑ v ∈ (Finset.univ : Finset (s → Fin 4)).filter (fun v => ∑ l : s, (v l).val = 0), ∏ l : s, w l.1 (v l)) +
      (∑ v ∈ (Finset.univ : Finset (s → Fin 4)).filter (fun v => ∑ l : s, (v l).val = 1), ∏ l : s, w l.1 (v l)) * u +
      (∑ v ∈ (Finset.univ : Finset (s → Fin 4)).filter (fun v => ∑ l : s, (v l).val = 2), ∏ l : s, w l.1 (v l)) * u ^ 2 +
      (∑ v ∈ (Finset.univ : Finset (s → Fin 4)).filter (fun v => ∑ l : s, (v l).val = 3), ∏ l : s, w l.1 (v l)) * u ^ 3 +
      (∑ v ∈ (Finset.univ : Finset (s → Fin 4)).filter (fun v => 4 ≤ ∑ l : s, (v l).val),
        (∏ l : s, w l.1 (v l)) * u ^ (∑ l : s, (v l).val)) := by
    intro u
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_union, ← Finset.sum_union, ← Finset.sum_union, ← Finset.sum_union]
    · refine Finset.sum_congr ?_ (fun v hv => ?_)
      · ext v; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]; omega
      · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases hv with (((h0 | h1) | h2) | h3) | h4
        · rw [h0]; simp
        · rw [h1]; simp
        · rw [h2]
        · rw [h3]
        · rfl
    all_goals
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      omega
  refine ⟨∑ v : s → Fin 4, |∏ l : s, w l.1 (v l)|, Finset.sum_nonneg (fun _ _ => abs_nonneg _), fun u hu => ?_⟩
  rw [hexpand u, hsplit u]
  have hsub : ∀ a b : ℝ, a + b - a = b := fun a b => by ring
  rw [hsub]
  have hu_abs : |u| ≤ 1 := abs_le.mpr hu
  calc |∑ v ∈ (Finset.univ : Finset (s → Fin 4)).filter (fun v => 4 ≤ ∑ l : s, (v l).val),
          (∏ l : s, w l.1 (v l)) * u ^ (∑ l : s, (v l).val)|
      ≤ ∑ v ∈ (Finset.univ : Finset (s → Fin 4)).filter (fun v => 4 ≤ ∑ l : s, (v l).val),
          |(∏ l : s, w l.1 (v l)) * u ^ (∑ l : s, (v l).val)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ (Finset.univ : Finset (s → Fin 4)).filter (fun v => 4 ≤ ∑ l : s, (v l).val),
          |∏ l : s, w l.1 (v l)| * |u| ^ 4 := by
        refine Finset.sum_le_sum (fun v hv => ?_)
        rw [abs_mul, abs_pow]
        have hge : 4 ≤ ∑ l : s, (v l).val := (Finset.mem_filter.mp hv).2
        have hpow : |u| ^ (∑ l : s, (v l).val) ≤ |u| ^ 4 :=
          pow_le_pow_of_le_one (abs_nonneg u) hu_abs hge
        exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    _ ≤ ∑ v : s → Fin 4, |∏ l : s, w l.1 (v l)| * |u| ^ 4 :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg u) 4))
    _ = (∑ v : s → Fin 4, |∏ l : s, w l.1 (v l)|) * |u| ^ 4 := (Finset.sum_mul _ _ _).symm

end Jet11AndJet3PolyExtraction

section SeqJetBlockIdentities

lemma isJet11Poly_discreteConv {f g : ℕ → ℝ → ℝ → ℝ} {a b : SeqJet11}
    (hf : ∀ k, isJet11Poly (f k) (a.1 k) (a.2.1 k) (a.2.2.1 k) (a.2.2.2 k))
    (hg : ∀ k, isJet11Poly (g k) (b.1 k) (b.2.1 k) (b.2.2.1 k) (b.2.2.2 k)) (r : ℕ) :
    isJet11Poly (fun u v => discreteConv (fun k => f k u v) (fun k => g k u v) r)
      ((seqJet11Mul a b).1 r) ((seqJet11Mul a b).2.1 r)
      ((seqJet11Mul a b).2.2.1 r) ((seqJet11Mul a b).2.2.2 r) := by
  unfold discreteConv seqJet11Mul
  dsimp only
  have h := isJet11Poly_finset_sum (Finset.range (r + 1))
    (fun k u v => f k u v * g (r - k) u v)
    (fun k => a.1 k * b.1 (r - k))
    (fun k => a.1 k * b.2.1 (r - k) + a.2.1 k * b.1 (r - k))
    (fun k => a.1 k * b.2.2.1 (r - k) + a.2.2.1 k * b.1 (r - k))
    (fun k => a.1 k * b.2.2.2 (r - k) + a.2.1 k * b.2.2.1 (r - k) +
      a.2.2.1 k * b.2.1 (r - k) + a.2.2.2 k * b.1 (r - k))
    (fun k _ => isJet11Poly_mul (hf k) (hg (r - k)))
  simpa [Finset.sum_add_distrib] using h

lemma isJet11Poly_discreteConvPow {f : ℕ → ℝ → ℝ → ℝ} {a : SeqJet11}
    (hf : ∀ k, isJet11Poly (f k) (a.1 k) (a.2.1 k) (a.2.2.1 k) (a.2.2.2 k)) :
    ∀ (d r : ℕ), isJet11Poly (fun u v => discreteConvPow (fun k => f k u v) d r)
      ((seqJet11Pow a d).1 r) ((seqJet11Pow a d).2.1 r)
      ((seqJet11Pow a d).2.2.1 r) ((seqJet11Pow a d).2.2.2 r)
  | 0, r => by
      unfold discreteConvPow seqJet11Pow seqJet11One
      dsimp only; split_ifs <;> [exact isJet11Poly_const 1; exact isJet11Poly_zero]
  | d + 1, r => by
      have h1 := isJet11Poly_discreteConv (isJet11Poly_discreteConvPow hf d) hf r
      have hcomm : (fun u v => discreteConvPow (fun k => f k u v) (d + 1) r) =
          (fun u v => discreteConv (fun k => discreteConvPow (fun j => f j u v) d k) (fun k => f k u v) r) := by
        funext u v
        unfold discreteConvPow discreteConv
        refine Finset.sum_nbij (fun j => r - j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
        · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_range] at hj1 hj2; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨r - k, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j hj; simp only [Finset.mem_range] at hj
          have : r - (r - j) = j := by omega
          rw [this, mul_comm]
      rw [hcomm]; exact h1

lemma isJet11Poly_blockConv (d N : ℕ) (w00 w10 w01 w11 : ℕ → ℝ) (B : List ℕ) (hB : B.length ≤ d) (r : ℕ) :
    isJet11Poly
      (fun u v => blockConv d (fun j => truncSeq N w00 j + truncSeq N w10 j * u +
        truncSeq N w01 j * v + truncSeq N w11 j * u * v) B r)
      ((seqJet11Block d N w00 w10 w01 w11 B).1 r)
      ((seqJet11Block d N w00 w10 w01 w11 B).2.1 r)
      ((seqJet11Block d N w00 w10 w01 w11 B).2.2.1 r)
      ((seqJet11Block d N w00 w10 w01 w11 B).2.2.2 r) := by
  set F : ℕ → ℝ → ℝ → ℝ := fun j u v =>
    truncSeq N w00 j + truncSeq N w10 j * u + truncSeq N w01 j * v + truncSeq N w11 j * u * v
  have hshell : ∀ e k, isJet11Poly (fun u v => F k u v * (trialCellMidpoint k : ℝ) ^ e)
      ((seqJet11Shell N w00 w10 w01 w11 e).1 k) ((seqJet11Shell N w00 w10 w01 w11 e).2.1 k)
      ((seqJet11Shell N w00 w10 w01 w11 e).2.2.1 k) ((seqJet11Shell N w00 w10 w01 w11 e).2.2.2 k) := by
    intro e k
    have h := isJet11Poly_const_mul ((trialCellMidpoint k : ℝ) ^ e)
      (isJet11Poly_exact (truncSeq N w00 k) (truncSeq N w10 k) (truncSeq N w01 k) (truncSeq N w11 k))
    have hfun : (fun u v => (trialCellMidpoint k : ℝ) ^ e * F k u v) =
        (fun u v => F k u v * (trialCellMidpoint k : ℝ) ^ e) := by funext u v; ring
    rw [hfun] at h
    simpa [seqJet11Shell, mul_comm] using h
  have hfold : ∀ (L : List ℕ) (k : ℕ) (accF : ℕ → ℝ → ℝ → ℝ) (accJ : SeqJet11),
      (∀ n, isJet11Poly (accF n) (accJ.1 n) (accJ.2.1 n) (accJ.2.2.1 n) (accJ.2.2.2 n)) →
      ∀ n, isJet11Poly
        (fun u v => L.foldl (fun a e => discreteConv a (fun j => F j u v * (trialCellMidpoint j : ℝ) ^ e))
          (fun j => accF j u v) n)
        ((L.foldl (fun a e => seqJet11Mul a (seqJet11Shell N w00 w10 w01 w11 e)) accJ).1 n)
        ((L.foldl (fun a e => seqJet11Mul a (seqJet11Shell N w00 w10 w01 w11 e)) accJ).2.1 n)
        ((L.foldl (fun a e => seqJet11Mul a (seqJet11Shell N w00 w10 w01 w11 e)) accJ).2.2.1 n)
        ((L.foldl (fun a e => seqJet11Mul a (seqJet11Shell N w00 w10 w01 w11 e)) accJ).2.2.2 n) := by
    intro L
    induction L with
    | nil => intro _ _ _ hacc n; exact hacc n
    | cons e rest ih =>
        intro k accF accJ hacc n
        simp only [List.foldl_cons]
        exact ih (k + 1)
          (fun m u v => discreteConv (fun j => accF j u v) (fun j => F j u v * (trialCellMidpoint j : ℝ) ^ e) m)
          (seqJet11Mul accJ (seqJet11Shell N w00 w10 w01 w11 e))
          (fun m => isJet11Poly_discreteConv hacc (hshell e) m) n
  have hbase : ∀ n, isJet11Poly (fun u v => discreteConvPow (fun j => F j u v) (d - B.length) n)
      ((seqJet11Pow (seqJet11Shell N w00 w10 w01 w11 0) (d - B.length)).1 n)
      ((seqJet11Pow (seqJet11Shell N w00 w10 w01 w11 0) (d - B.length)).2.1 n)
      ((seqJet11Pow (seqJet11Shell N w00 w10 w01 w11 0) (d - B.length)).2.2.1 n)
      ((seqJet11Pow (seqJet11Shell N w00 w10 w01 w11 0) (d - B.length)).2.2.2 n) := by
    intro n
    have h0 := isJet11Poly_discreteConvPow (hshell 0) (d - B.length) n
    simpa [pow_zero, mul_one] using h0
  have hmain := hfold B (d - B.length) _ _ hbase r
  have heq : ∀ u v, blockConv d (fun j => F j u v) B r =
      B.foldl (fun a e => discreteConv a (fun j => F j u v * (trialCellMidpoint j : ℝ) ^ e))
        (discreteConvPow (fun j => F j u v) (d - B.length)) r := by
    intro u v
    -- Prove for any `L` with `L.length ≤ d` and any `f : ℕ → ℝ`
    have hgen : ∀ (f : ℕ → ℝ) (L : List ℕ) (m : ℕ), L.length ≤ m → ∀ t,
        blockConv m f L t =
          L.foldl (fun a e => discreteConv a (fun j => f j * (trialCellMidpoint j : ℝ) ^ e))
            (discreteConvPow f (m - L.length)) t := by
      intro f L
      induction L with
      | nil => intro m _ t; simp [blockConv]
      | cons e rest ih =>
          intro m hm t
          have hm0 : m ≠ 0 := by simp at hm; omega
          have hsub : m - (e :: rest).length = (m - 1) - rest.length := by simp; omega
          simp only [blockConv, hm0, ↓reduceIte, List.foldl_cons, hsub]
          have hcomm_step : ∀ (a b : ℕ → ℝ) (L' : List ℕ) (t' : ℕ),
              discreteConv b (L'.foldl (fun acc x => discreteConv acc (fun j => f j * (trialCellMidpoint j : ℝ) ^ x)) a) t' =
              L'.foldl (fun acc x => discreteConv acc (fun j => f j * (trialCellMidpoint j : ℝ) ^ x)) (discreteConv a b) t' := by
            intro a b L'
            induction L' generalizing a with
            | nil =>
                intro t'
                unfold discreteConv
                refine Finset.sum_nbij (fun j => t' - j) ?_ ?_ ?_ ?_
                · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
                · intro j1 hj1 j2 hj2 heq'; simp only [Finset.mem_range] at hj1 hj2; omega
                · intro k hk; simp only [Finset.mem_range] at hk
                  exact ⟨t' - k, Finset.mem_range.mpr (by omega), by omega⟩
                · intro j hj; simp only [Finset.mem_range] at hj
                  have : t' - (t' - j) = j := by omega
                  rw [this, mul_comm]
            | cons x xs ihx =>
                intro t'
                simp only [List.foldl_cons]
                rw [ihx (discreteConv a (fun j => f j * (trialCellMidpoint j : ℝ) ^ x)) t']
                congr 1
                funext s
                -- `discreteConv (discreteConv a fx) b s = discreteConv (discreteConv a b) fx s`
                have hA : ∀ (p q w : ℕ → ℝ) (n : ℕ),
                    discreteConv (discreteConv p q) w n = discreteConv (discreteConv p w) q n := by
                  intro p q w n
                  unfold discreteConv
                  have h1 : ∀ (u1 u2 u3 : ℕ → ℝ),
                      ∑ j ∈ Finset.range (n + 1), (∑ k ∈ Finset.range (j + 1), u1 k * u2 (j - k)) * u3 (n - j) =
                      ∑ p1 ∈ (Finset.range (n + 1)).sigma (fun a1 => Finset.range (n - a1 + 1)),
                        u1 p1.1 * u2 p1.2 * u3 (n - p1.1 - p1.2) := by
                    intro u1 u2 u3
                    have hs1 : (∑ j ∈ Finset.range (n + 1), (∑ k ∈ Finset.range (j + 1), u1 k * u2 (j - k)) * u3 (n - j)) =
                        ∑ p1 ∈ (Finset.range (n + 1)).sigma (fun j => Finset.range (j + 1)),
                          u1 p1.2 * u2 (p1.1 - p1.2) * u3 (n - p1.1) := by
                      rw [Finset.sum_sigma]
                      refine Finset.sum_congr rfl (fun j _ => by rw [Finset.sum_mul])
                    rw [hs1]
                    refine Finset.sum_nbij (fun p1 => ⟨p1.2, p1.1 - p1.2⟩) ?_ ?_ ?_ ?_
                    · intro p1 hp1; simp only [Finset.mem_sigma, Finset.mem_range] at hp1 ⊢; omega
                    · intro a1 ha1 a2 ha2 heq'
                      simp only [Finset.mem_sigma, Finset.mem_range] at ha1 ha2
                      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq'
                      rcases a1 with ⟨x1, y1⟩; rcases a2 with ⟨x2, y2⟩
                      dsimp only at ha1 ha2 heq'
                      ext <;> [omega; exact heq'.1]
                    · intro q1 hq1; simp only [Finset.mem_sigma, Finset.mem_range] at hq1
                      refine ⟨⟨q1.1 + q1.2, q1.1⟩, ?_, ?_⟩
                      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
                      · ext <;> [rfl; simp only [heq_eq_eq]; omega]
                    · intro p1 hp1; simp only [Finset.mem_sigma, Finset.mem_range] at hp1
                      have : n - p1.2 - (p1.1 - p1.2) = n - p1.1 := by omega
                      rw [this]
                  rw [h1 p q w, h1 p w q]
                  refine Finset.sum_nbij (fun p1 => ⟨p1.1, n - p1.1 - p1.2⟩) ?_ ?_ ?_ ?_
                  · intro p1 hp1; simp only [Finset.mem_sigma, Finset.mem_range] at hp1 ⊢; omega
                  · intro a1 ha1 a2 ha2 heq'
                    simp only [Finset.mem_sigma, Finset.mem_range] at ha1 ha2
                    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq'
                    rcases a1 with ⟨x1, y1⟩; rcases a2 with ⟨x2, y2⟩
                    dsimp only at ha1 ha2 heq'
                    ext <;> [exact heq'.1; simp only [heq_eq_eq]; omega]
                  · intro q1 hq1; simp only [Finset.mem_sigma, Finset.mem_range] at hq1
                    refine ⟨⟨q1.1, n - q1.1 - q1.2⟩, ?_, ?_⟩
                    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
                    · ext <;> [rfl; simp only [heq_eq_eq]; omega]
                  · intro p1 hp1; simp only [Finset.mem_sigma, Finset.mem_range] at hp1
                    have : n - p1.1 - (n - p1.1 - p1.2) = p1.2 := by omega
                    rw [this]; ring
                exact hA a (fun j => f j * (trialCellMidpoint j : ℝ) ^ x) b s
          have hih : blockConv (m - 1) f rest =
              rest.foldl (fun a x => discreteConv a (fun j => f j * (trialCellMidpoint j : ℝ) ^ x))
                (discreteConvPow f (m - 1 - rest.length)) := by
            funext t'; exact ih (m - 1) (by simp at hm; omega) t'
          rw [hih]
          exact hcomm_step _ _ rest t
    exact hgen (fun j => F j u v) B d hB r
  have hfun : (fun u v => blockConv d (fun j => F j u v) B r) =
      (fun u v => B.foldl (fun a e => discreteConv a (fun j => F j u v * (trialCellMidpoint j : ℝ) ^ e))
        (discreteConvPow (fun j => F j u v) (d - B.length)) r) := by
    funext u v; exact heq u v
  rw [hfun]
  exact hmain

lemma isJet3Poly_discreteConv {f g : ℕ → ℝ → ℝ} {a b : SeqJet3}
    (hf : ∀ k, isJet3Poly (f k) (a.1 k) (a.2.1 k) (a.2.2.1 k) (a.2.2.2 k))
    (hg : ∀ k, isJet3Poly (g k) (b.1 k) (b.2.1 k) (b.2.2.1 k) (b.2.2.2 k)) (r : ℕ) :
    isJet3Poly (fun u => discreteConv (fun k => f k u) (fun k => g k u) r)
      ((seqJet3Mul a b).1 r) ((seqJet3Mul a b).2.1 r)
      ((seqJet3Mul a b).2.2.1 r) ((seqJet3Mul a b).2.2.2 r) := by
  unfold discreteConv seqJet3Mul
  dsimp only
  have h := isJet3Poly_finset_sum (Finset.range (r + 1))
    (fun k u => f k u * g (r - k) u)
    (fun k => a.1 k * b.1 (r - k))
    (fun k => a.1 k * b.2.1 (r - k) + a.2.1 k * b.1 (r - k))
    (fun k => a.1 k * b.2.2.1 (r - k) + a.2.1 k * b.2.1 (r - k) + a.2.2.1 k * b.1 (r - k))
    (fun k => a.1 k * b.2.2.2 (r - k) + a.2.1 k * b.2.2.1 (r - k) +
      a.2.2.1 k * b.2.1 (r - k) + a.2.2.2 k * b.1 (r - k))
    (fun k _ => isJet3Poly_mul (hf k) (hg (r - k)))
  simpa [Finset.sum_add_distrib] using h

lemma isJet3Poly_discreteConvPow {f : ℕ → ℝ → ℝ} {a : SeqJet3}
    (hf : ∀ k, isJet3Poly (f k) (a.1 k) (a.2.1 k) (a.2.2.1 k) (a.2.2.2 k)) :
    ∀ (d r : ℕ), isJet3Poly (fun u => discreteConvPow (fun k => f k u) d r)
      ((seqJet3Pow a d).1 r) ((seqJet3Pow a d).2.1 r)
      ((seqJet3Pow a d).2.2.1 r) ((seqJet3Pow a d).2.2.2 r)
  | 0, r => by
      unfold discreteConvPow seqJet3Pow seqJet3One
      dsimp only; split_ifs <;> [exact isJet3Poly_const 1; exact isJet3Poly_zero]
  | d + 1, r => by
      have h1 := isJet3Poly_discreteConv (isJet3Poly_discreteConvPow hf d) hf r
      have hcomm : (fun u => discreteConvPow (fun k => f k u) (d + 1) r) =
          (fun u => discreteConv (fun k => discreteConvPow (fun j => f j u) d k) (fun k => f k u) r) := by
        funext u
        unfold discreteConvPow discreteConv
        refine Finset.sum_nbij (fun j => r - j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
        · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_range] at hj1 hj2; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨r - k, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j hj; simp only [Finset.mem_range] at hj
          have : r - (r - j) = j := by omega
          rw [this, mul_comm]
      rw [hcomm]; exact h1

lemma isJet3Poly_blockConv (d N : ℕ) (w0 w1 w2 w3 : ℕ → ℝ) (B : List ℕ) (hB : B.length ≤ d) (r : ℕ) :
    isJet3Poly
      (fun u => blockConv d (fun j => truncSeq N w0 j + truncSeq N w1 j * u +
        truncSeq N w2 j * u ^ 2 + truncSeq N w3 j * u ^ 3) B r)
      ((seqJet3Block d N w0 w1 w2 w3 B).1 r)
      ((seqJet3Block d N w0 w1 w2 w3 B).2.1 r)
      ((seqJet3Block d N w0 w1 w2 w3 B).2.2.1 r)
      ((seqJet3Block d N w0 w1 w2 w3 B).2.2.2 r) := by
  set F : ℕ → ℝ → ℝ := fun j u =>
    truncSeq N w0 j + truncSeq N w1 j * u + truncSeq N w2 j * u ^ 2 + truncSeq N w3 j * u ^ 3
  have hshell : ∀ e k, isJet3Poly (fun u => F k u * (trialCellMidpoint k : ℝ) ^ e)
      ((seqJet3Shell N w0 w1 w2 w3 e).1 k) ((seqJet3Shell N w0 w1 w2 w3 e).2.1 k)
      ((seqJet3Shell N w0 w1 w2 w3 e).2.2.1 k) ((seqJet3Shell N w0 w1 w2 w3 e).2.2.2 k) := by
    intro e k
    have h := isJet3Poly_const_mul ((trialCellMidpoint k : ℝ) ^ e)
      (isJet3Poly_exact (truncSeq N w0 k) (truncSeq N w1 k) (truncSeq N w2 k) (truncSeq N w3 k))
    have hfun : (fun u => (trialCellMidpoint k : ℝ) ^ e * F k u) =
        (fun u => F k u * (trialCellMidpoint k : ℝ) ^ e) := by funext u; ring
    rw [hfun] at h
    simpa [seqJet3Shell, mul_comm] using h
  have hfold : ∀ (L : List ℕ) (accF : ℕ → ℝ → ℝ) (accJ : SeqJet3),
      (∀ n, isJet3Poly (accF n) (accJ.1 n) (accJ.2.1 n) (accJ.2.2.1 n) (accJ.2.2.2 n)) →
      ∀ n, isJet3Poly
        (fun u => L.foldl (fun a e => discreteConv a (fun j => F j u * (trialCellMidpoint j : ℝ) ^ e))
          (fun j => accF j u) n)
        ((L.foldl (fun a e => seqJet3Mul a (seqJet3Shell N w0 w1 w2 w3 e)) accJ).1 n)
        ((L.foldl (fun a e => seqJet3Mul a (seqJet3Shell N w0 w1 w2 w3 e)) accJ).2.1 n)
        ((L.foldl (fun a e => seqJet3Mul a (seqJet3Shell N w0 w1 w2 w3 e)) accJ).2.2.1 n)
        ((L.foldl (fun a e => seqJet3Mul a (seqJet3Shell N w0 w1 w2 w3 e)) accJ).2.2.2 n) := by
    intro L
    induction L with
    | nil => intro _ _ hacc n; exact hacc n
    | cons e rest ih =>
        intro accF accJ hacc n
        simp only [List.foldl_cons]
        exact ih
          (fun m u => discreteConv (fun j => accF j u) (fun j => F j u * (trialCellMidpoint j : ℝ) ^ e) m)
          (seqJet3Mul accJ (seqJet3Shell N w0 w1 w2 w3 e))
          (fun m => isJet3Poly_discreteConv hacc (hshell e) m) n
  have hbase : ∀ n, isJet3Poly (fun u => discreteConvPow (fun j => F j u) (d - B.length) n)
      ((seqJet3Pow (seqJet3Shell N w0 w1 w2 w3 0) (d - B.length)).1 n)
      ((seqJet3Pow (seqJet3Shell N w0 w1 w2 w3 0) (d - B.length)).2.1 n)
      ((seqJet3Pow (seqJet3Shell N w0 w1 w2 w3 0) (d - B.length)).2.2.1 n)
      ((seqJet3Pow (seqJet3Shell N w0 w1 w2 w3 0) (d - B.length)).2.2.2 n) := by
    intro n
    have h0 := isJet3Poly_discreteConvPow (hshell 0) (d - B.length) n
    simpa [pow_zero, mul_one] using h0
  have hmain := hfold B _ _ hbase r
  have heq : ∀ u, blockConv d (fun j => F j u) B r =
      B.foldl (fun a e => discreteConv a (fun j => F j u * (trialCellMidpoint j : ℝ) ^ e))
        (discreteConvPow (fun j => F j u) (d - B.length)) r := by
    intro u
    -- Reuse the exact `blockConv` fold equality directly:
    have hgen : ∀ (f : ℕ → ℝ) (L : List ℕ) (m : ℕ), L.length ≤ m → ∀ t,
        blockConv m f L t =
          L.foldl (fun a e => discreteConv a (fun j => f j * (trialCellMidpoint j : ℝ) ^ e))
            (discreteConvPow f (m - L.length)) t := by
      intro f L
      induction L with
      | nil => intro m _ t; simp [blockConv]
      | cons e rest ih =>
          intro m hm t
          have hm0 : m ≠ 0 := by simp at hm; omega
          have hsub : m - (e :: rest).length = (m - 1) - rest.length := by simp; omega
          simp only [blockConv, hm0, ↓reduceIte, List.foldl_cons, hsub]
          have hcomm_step : ∀ (a b : ℕ → ℝ) (L' : List ℕ) (t' : ℕ),
              discreteConv b (L'.foldl (fun acc x => discreteConv acc (fun j => f j * (trialCellMidpoint j : ℝ) ^ x)) a) t' =
              L'.foldl (fun acc x => discreteConv acc (fun j => f j * (trialCellMidpoint j : ℝ) ^ x)) (discreteConv a b) t' := by
            intro a b L'
            induction L' generalizing a with
            | nil =>
                intro t'; unfold discreteConv
                refine Finset.sum_nbij (fun j => t' - j) ?_ ?_ ?_ ?_
                · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
                · intro j1 hj1 j2 hj2 heq'; simp only [Finset.mem_range] at hj1 hj2; omega
                · intro k hk; simp only [Finset.mem_range] at hk
                  exact ⟨t' - k, Finset.mem_range.mpr (by omega), by omega⟩
                · intro j hj; simp only [Finset.mem_range] at hj
                  have : t' - (t' - j) = j := by omega
                  rw [this, mul_comm]
            | cons x xs ihx =>
                intro t'; simp only [List.foldl_cons]
                rw [ihx (discreteConv a (fun j => f j * (trialCellMidpoint j : ℝ) ^ x)) t']
                congr 1; funext s
                have hA : ∀ (p q w : ℕ → ℝ) (n : ℕ),
                    discreteConv (discreteConv p q) w n = discreteConv (discreteConv p w) q n := by
                  intro p q w n; unfold discreteConv
                  have h1 : ∀ (u1 u2 u3 : ℕ → ℝ),
                      ∑ j ∈ Finset.range (n + 1), (∑ k ∈ Finset.range (j + 1), u1 k * u2 (j - k)) * u3 (n - j) =
                      ∑ p1 ∈ (Finset.range (n + 1)).sigma (fun a1 => Finset.range (n - a1 + 1)),
                        u1 p1.1 * u2 p1.2 * u3 (n - p1.1 - p1.2) := by
                    intro u1 u2 u3
                    have hs1 : (∑ j ∈ Finset.range (n + 1), (∑ k ∈ Finset.range (j + 1), u1 k * u2 (j - k)) * u3 (n - j)) =
                        ∑ p1 ∈ (Finset.range (n + 1)).sigma (fun j => Finset.range (j + 1)),
                          u1 p1.2 * u2 (p1.1 - p1.2) * u3 (n - p1.1) := by
                      rw [Finset.sum_sigma]; refine Finset.sum_congr rfl (fun j _ => by rw [Finset.sum_mul])
                    rw [hs1]
                    refine Finset.sum_nbij (fun p1 => ⟨p1.2, p1.1 - p1.2⟩) ?_ ?_ ?_ ?_
                    · intro p1 hp1; simp only [Finset.mem_sigma, Finset.mem_range] at hp1 ⊢; omega
                    · intro a1 ha1 a2 ha2 heq'
                      simp only [Finset.mem_sigma, Finset.mem_range] at ha1 ha2
                      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq'
                      rcases a1 with ⟨x1, y1⟩; rcases a2 with ⟨x2, y2⟩
                      dsimp only at ha1 ha2 heq'
                      ext <;> [omega; exact heq'.1]
                    · intro q1 hq1; simp only [Finset.mem_sigma, Finset.mem_range] at hq1
                      refine ⟨⟨q1.1 + q1.2, q1.1⟩, ?_, ?_⟩
                      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
                      · ext <;> [rfl; simp only [heq_eq_eq]; omega]
                    · intro p1 hp1; simp only [Finset.mem_sigma, Finset.mem_range] at hp1
                      have : n - p1.2 - (p1.1 - p1.2) = n - p1.1 := by omega
                      rw [this]
                  rw [h1 p q w, h1 p w q]
                  refine Finset.sum_nbij (fun p1 => ⟨p1.1, n - p1.1 - p1.2⟩) ?_ ?_ ?_ ?_
                  · intro p1 hp1; simp only [Finset.mem_sigma, Finset.mem_range] at hp1 ⊢; omega
                  · intro a1 ha1 a2 ha2 heq'
                    simp only [Finset.mem_sigma, Finset.mem_range] at ha1 ha2
                    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq'
                    rcases a1 with ⟨x1, y1⟩; rcases a2 with ⟨x2, y2⟩
                    dsimp only at ha1 ha2 heq'
                    ext <;> [exact heq'.1; simp only [heq_eq_eq]; omega]
                  · intro q1 hq1; simp only [Finset.mem_sigma, Finset.mem_range] at hq1
                    refine ⟨⟨q1.1, n - q1.1 - q1.2⟩, ?_, ?_⟩
                    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
                    · ext <;> [rfl; simp only [heq_eq_eq]; omega]
                  · intro p1 hp1; simp only [Finset.mem_sigma, Finset.mem_range] at hp1
                    have : n - p1.1 - (n - p1.1 - p1.2) = p1.2 := by omega
                    rw [this]; ring
                exact hA a (fun j => f j * (trialCellMidpoint j : ℝ) ^ x) b s
          have hih : blockConv (m - 1) f rest =
              rest.foldl (fun a x => discreteConv a (fun j => f j * (trialCellMidpoint j : ℝ) ^ x))
                (discreteConvPow f (m - 1 - rest.length)) := by
            funext t'; exact ih (m - 1) (by simp at hm; omega) t'
          rw [hih]; exact hcomm_step _ _ rest t
    exact hgen (fun j => F j u) B d hB r
  have hfun : (fun u => blockConv d (fun j => F j u) B r) =
      (fun u => B.foldl (fun a e => discreteConv a (fun j => F j u * (trialCellMidpoint j : ℝ) ^ e))
        (discreteConvPow (fun j => F j u) (d - B.length)) r) := by
    funext u; exact heq u
  rw [hfun]; exact hmain

/-- Exact `SeqJet11` cell-moment identity via `cellMoment_eq_sum_blockConv` + `isJet11Poly_unique_c11`. -/
theorem seqJet11Block_eq_cellSum (d N : ℕ) (w00 w10 w01 w11 : ℕ → ℝ) (L : List ℕ) (r : ℕ) :
    (∑ idx : Fin d → Fin (r + 1),
      if (∑ l : Fin d, (idx l).val) = r then
        (∑ k : Fin d, ∑ i : Fin d, ∏ l : Fin d,
          if l = k then
            (if l = i then truncSeq N w11 (idx l).val else truncSeq N w01 (idx l).val)
          else (if l = i then truncSeq N w10 (idx l).val else truncSeq N w00 (idx l).val)) *
          trialAngularCell (L : Multiset ℕ) (fun l => (idx l).val)
      else 0) =
    ((expandSignature d L).map (fun p => p.1 * (seqJet11Block d N w00 w10 w01 w11 p.2).2.2.2 r)).sum := by
  set F : ℝ → ℝ → ℝ := fun u v => cellMoment d
    (fun j => truncSeq N w00 j + truncSeq N w10 j * u + truncSeq N w01 j * v + truncSeq N w11 j * u * v)
    (L : Multiset ℕ) r
  have hLHS : isJet11Poly F
      (∑ idx : Fin d → Fin (r + 1), if (∑ l : Fin d, (idx l).val) = r then
        (∏ l : Fin d, truncSeq N w00 (idx l).val) * trialAngularCell (L : Multiset ℕ) (fun l => (idx l).val) else 0)
      (∑ idx : Fin d → Fin (r + 1), if (∑ l : Fin d, (idx l).val) = r then
        (∑ i : Fin d, ∏ l : Fin d, if l = i then truncSeq N w10 (idx l).val else truncSeq N w00 (idx l).val) *
          trialAngularCell (L : Multiset ℕ) (fun l => (idx l).val) else 0)
      (∑ idx : Fin d → Fin (r + 1), if (∑ l : Fin d, (idx l).val) = r then
        (∑ k : Fin d, ∏ l : Fin d, if l = k then truncSeq N w01 (idx l).val else truncSeq N w00 (idx l).val) *
          trialAngularCell (L : Multiset ℕ) (fun l => (idx l).val) else 0)
      (∑ idx : Fin d → Fin (r + 1), if (∑ l : Fin d, (idx l).val) = r then
        (∑ k : Fin d, ∑ i : Fin d, ∏ l : Fin d,
          if l = k then (if l = i then truncSeq N w11 (idx l).val else truncSeq N w01 (idx l).val)
          else (if l = i then truncSeq N w10 (idx l).val else truncSeq N w00 (idx l).val)) *
          trialAngularCell (L : Multiset ℕ) (fun l => (idx l).val) else 0) := by
    unfold F cellMoment
    refine isJet11Poly_finset_sum Finset.univ _ _ _ _ _ (fun idx _ => ?_)
    split_ifs
    · have hp := isJet11Poly_finset_prod Finset.univ
        (fun l => truncSeq N w00 (idx l).val) (fun l => truncSeq N w10 (idx l).val)
        (fun l => truncSeq N w01 (idx l).val) (fun l => truncSeq N w11 (idx l).val)
      have hm := isJet11Poly_const_mul (trialAngularCell (L : Multiset ℕ) (fun l => (idx l).val)) hp
      have hcomm : (fun u v => trialAngularCell (L : Multiset ℕ) (fun l => (idx l).val) *
          ∏ l : Fin d, (truncSeq N w00 (idx l).val + truncSeq N w10 (idx l).val * u +
            truncSeq N w01 (idx l).val * v + truncSeq N w11 (idx l).val * u * v)) =
          (fun u v => (∏ l : Fin d, (truncSeq N w00 (idx l).val + truncSeq N w10 (idx l).val * u +
            truncSeq N w01 (idx l).val * v + truncSeq N w11 (idx l).val * u * v)) *
            trialAngularCell (L : Multiset ℕ) (fun l => (idx l).val)) := by funext u v; ring
      rw [hcomm] at hm
      simpa [mul_comm] using hm
    · exact isJet11Poly_zero
  have hlen : ∀ p ∈ expandSignature d L, p.2.length ≤ d := by
    have haux : ∀ (M : List ℕ) (blocks : List ℕ), blocks.length ≤ d →
        ∀ p ∈ expandFrom d blocks M, p.2.length ≤ d := by
      intro M; induction M with
      | nil => intro blocks hbl p hp; simp only [expandFrom, List.mem_singleton] at hp; subst hp; exact hbl
      | cons e rest ih =>
          intro blocks hbl p hp
          simp only [expandFrom, List.mem_append, List.mem_flatMap] at hp
          rcases hp with h1 | ⟨idx, _, h2⟩
          · split_ifs at h1 with hlt
            · rw [List.mem_map] at h1; rcases h1 with ⟨q, hq, rfl⟩; exact ih (e :: blocks) (by simp; omega) q hq
            · simp at h1
          · exact ih (blocks.set idx.val (blocks.get idx + e)) (by simpa [List.length_set] using hbl) p h2
    exact haux L [] (Nat.zero_le d)
  have hRHS_list : ∀ (P : List (ℝ × List ℕ)), (∀ p ∈ P, p.2.length ≤ d) →
      isJet11Poly
        (fun u v => (P.map (fun p => p.1 * blockConv d (fun j => truncSeq N w00 j +
          truncSeq N w10 j * u + truncSeq N w01 j * v + truncSeq N w11 j * u * v) p.2 r)).sum)
        ((P.map (fun p => p.1 * (seqJet11Block d N w00 w10 w01 w11 p.2).1 r)).sum)
        ((P.map (fun p => p.1 * (seqJet11Block d N w00 w10 w01 w11 p.2).2.1 r)).sum)
        ((P.map (fun p => p.1 * (seqJet11Block d N w00 w10 w01 w11 p.2).2.2.1 r)).sum)
        ((P.map (fun p => p.1 * (seqJet11Block d N w00 w10 w01 w11 p.2).2.2.2 r)).sum) := by
    intro P; induction P with
    | nil => intro _; simpa using isJet11Poly_zero
    | cons p ps ih =>
        intro hP
        simp only [List.map_cons, List.sum_cons]
        exact isJet11Poly_add
          (isJet11Poly_const_mul p.1 (isJet11Poly_blockConv d N w00 w10 w01 w11 p.2 (hP p (List.mem_cons_self _ _)) r))
          (ih (fun q hq => hP q (List.mem_cons_of_mem _ hq)))
  have hRHS := hRHS_list (expandSignature d L) hlen
  have hFeq : F = (fun u v => ((expandSignature d L).map (fun p => p.1 * blockConv d (fun j =>
      truncSeq N w00 j + truncSeq N w10 j * u + truncSeq N w01 j * v + truncSeq N w11 j * u * v) p.2 r)).sum) := by
    funext u v; exact cellMoment_eq_sum_blockConv d _ L r
  rw [← hFeq] at hRHS
  exact isJet11Poly_unique_c11 hLHS hRHS

/-- Exact `SeqJet3` cell-moment identity via `cellMoment_eq_sum_blockConv` + `isJet3Poly_unique`. -/
theorem seqJet3Block_eq_cellSum (d N : ℕ) (w0 w1 w2 w3 : ℕ → ℝ) (L : List ℕ) (r : ℕ) :
    (∑ idx : Fin d → Fin (r + 1),
      if (∑ l : Fin d, (idx l).val) = r then
        (∑ v ∈ (Finset.univ : Finset (Fin d → Fin 4)).filter (fun v => ∑ l : Fin d, (v l).val = 3),
          ∏ l : Fin d,
            match (v l).val with
            | 0 => truncSeq N w0 (idx l).val
            | 1 => truncSeq N w1 (idx l).val
            | 2 => truncSeq N w2 (idx l).val
            | _ => truncSeq N w3 (idx l).val) *
          trialAngularCell (L : Multiset ℕ) (fun l => (idx l).val)
      else 0) =
    ((expandSignature d L).map (fun p => p.1 * (seqJet3Block d N w0 w1 w2 w3 p.2).2.2.2 r)).sum := by
  set F : ℝ → ℝ := fun u => cellMoment d
    (fun j => truncSeq N w0 j + truncSeq N w1 j * u + truncSeq N w2 j * u ^ 2 + truncSeq N w3 j * u ^ 3)
    (L : Multiset ℕ) r
  set wFun : (Fin d → Fin (r + 1)) → Fin d → Fin 4 → ℝ := fun idx l k =>
    match k.val with
    | 0 => truncSeq N w0 (idx l).val
    | 1 => truncSeq N w1 (idx l).val
    | 2 => truncSeq N w2 (idx l).val
    | _ => truncSeq N w3 (idx l).val
  have hsub_equiv : ∀ (idx : Fin d → Fin (r + 1)) (m : ℕ),
      (∑ v ∈ (Finset.univ : Finset ((Finset.univ : Finset (Fin d)) → Fin 4)).filter
          (fun v => ∑ l : (Finset.univ : Finset (Fin d)), (v l).val = m),
        ∏ l : (Finset.univ : Finset (Fin d)), wFun idx l.1 (v l)) =
      (∑ v ∈ (Finset.univ : Finset (Fin d → Fin 4)).filter (fun v => ∑ l : Fin d, (v l).val = m),
        ∏ l : Fin d, wFun idx l (v l)) := by
    intro idx m
    refine Finset.sum_nbij (fun v l => v ⟨l, Finset.mem_univ l⟩) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rwa [← Finset.sum_attach (Finset.univ : Finset (Fin d)) (fun l => (v ⟨l, Finset.mem_univ l⟩).val)]
    · intro v1 _ v2 _ heq
      funext ⟨l, _⟩; exact congrFun heq l
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨fun l => v l.1, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [Finset.sum_attach (Finset.univ : Finset (Fin d)) (fun l => (v l).val)]
    · intro v _
      exact (Finset.prod_attach (Finset.univ : Finset (Fin d)) (fun l => wFun idx l (v ⟨l, Finset.mem_univ l⟩))).symm
  have hLHS : isJet3Poly F
      (∑ idx : Fin d → Fin (r + 1), if (∑ l : Fin d, (idx l).val) = r then
        (∑ v ∈ (Finset.univ : Finset (Fin d → Fin 4)).filter (fun v => ∑ l : Fin d, (v l).val = 0),
          ∏ l : Fin d, wFun idx l (v l)) * trialAngularCell (L : Multiset ℕ) (fun l => (idx l).val) else 0)
      (∑ idx : Fin d → Fin (r + 1), if (∑ l : Fin d, (idx l).val) = r then
        (∑ v ∈ (Finset.univ : Finset (Fin d → Fin 4)).filter (fun v => ∑ l : Fin d, (v l).val = 1),
          ∏ l : Fin d, wFun idx l (v l)) * trialAngularCell (L : Multiset ℕ) (fun l => (idx l).val) else 0)
      (∑ idx : Fin d → Fin (r + 1), if (∑ l : Fin d, (idx l).val) = r then
        (∑ v ∈ (Finset.univ : Finset (Fin d → Fin 4)).filter (fun v => ∑ l : Fin d, (v l).val = 2),
          ∏ l : Fin d, wFun idx l (v l)) * trialAngularCell (L : Multiset ℕ) (fun l => (idx l).val) else 0)
      (∑ idx : Fin d → Fin (r + 1), if (∑ l : Fin d, (idx l).val) = r then
        (∑ v ∈ (Finset.univ : Finset (Fin d → Fin 4)).filter (fun v => ∑ l : Fin d, (v l).val = 3),
          ∏ l : Fin d, wFun idx l (v l)) * trialAngularCell (L : Multiset ℕ) (fun l => (idx l).val) else 0) := by
    unfold F cellMoment
    refine isJet3Poly_finset_sum Finset.univ _ _ _ _ _ (fun idx _ => ?_)
    split_ifs
    · have hp := isJet3Poly_finset_prod (Finset.univ : Finset (Fin d)) (wFun idx)
      rw [hsub_equiv idx 0, hsub_equiv idx 1, hsub_equiv idx 2, hsub_equiv idx 3] at hp
      have hm := isJet3Poly_const_mul (trialAngularCell (L : Multiset ℕ) (fun l => (idx l).val)) hp
      have hcomm : (fun u => trialAngularCell (L : Multiset ℕ) (fun l => (idx l).val) *
          ∏ l : Fin d, (wFun idx l 0 + wFun idx l 1 * u + wFun idx l 2 * u ^ 2 + wFun idx l 3 * u ^ 3)) =
          (fun u => (∏ l : Fin d, (truncSeq N w0 (idx l).val + truncSeq N w1 (idx l).val * u +
            truncSeq N w2 (idx l).val * u ^ 2 + truncSeq N w3 (idx l).val * u ^ 3)) *
            trialAngularCell (L : Multiset ℕ) (fun l => (idx l).val)) := by
        funext u; simp only [wFun]; ring
      rw [hcomm] at hm
      simpa [mul_comm] using hm
    · exact isJet3Poly_zero
  have hlen : ∀ p ∈ expandSignature d L, p.2.length ≤ d := by
    have haux : ∀ (M : List ℕ) (blocks : List ℕ), blocks.length ≤ d →
        ∀ p ∈ expandFrom d blocks M, p.2.length ≤ d := by
      intro M; induction M with
      | nil => intro blocks hbl p hp; simp only [expandFrom, List.mem_singleton] at hp; subst hp; exact hbl
      | cons e rest ih =>
          intro blocks hbl p hp
          simp only [expandFrom, List.mem_append, List.mem_flatMap] at hp
          rcases hp with h1 | ⟨idx, _, h2⟩
          · split_ifs at h1 with hlt
            · rw [List.mem_map] at h1; rcases h1 with ⟨q, hq, rfl⟩; exact ih (e :: blocks) (by simp; omega) q hq
            · simp at h1
          · exact ih (blocks.set idx.val (blocks.get idx + e)) (by simpa [List.length_set] using hbl) p h2
    exact haux L [] (Nat.zero_le d)
  have hRHS_list : ∀ (P : List (ℝ × List ℕ)), (∀ p ∈ P, p.2.length ≤ d) →
      isJet3Poly
        (fun u => (P.map (fun p => p.1 * blockConv d (fun j => truncSeq N w0 j +
          truncSeq N w1 j * u + truncSeq N w2 j * u ^ 2 + truncSeq N w3 j * u ^ 3) p.2 r)).sum)
        ((P.map (fun p => p.1 * (seqJet3Block d N w0 w1 w2 w3 p.2).1 r)).sum)
        ((P.map (fun p => p.1 * (seqJet3Block d N w0 w1 w2 w3 p.2).2.1 r)).sum)
        ((P.map (fun p => p.1 * (seqJet3Block d N w0 w1 w2 w3 p.2).2.2.1 r)).sum)
        ((P.map (fun p => p.1 * (seqJet3Block d N w0 w1 w2 w3 p.2).2.2.2 r)).sum) := by
    intro P; induction P with
    | nil => intro _; simpa using isJet3Poly_zero
    | cons p ps ih =>
        intro hP; simp only [List.map_cons, List.sum_cons]
        exact isJet3Poly_add
          (isJet3Poly_const_mul p.1 (isJet3Poly_blockConv d N w0 w1 w2 w3 p.2 (hP p (List.mem_cons_self _ _)) r))
          (ih (fun q hq => hP q (List.mem_cons_of_mem _ hq)))
  have hRHS := hRHS_list (expandSignature d L) hlen
  have hFeq : F = (fun u => ((expandSignature d L).map (fun p => p.1 * blockConv d (fun j =>
      truncSeq N w0 j + truncSeq N w1 j * u + truncSeq N w2 j * u ^ 2 + truncSeq N w3 j * u ^ 3) p.2 r)).sum) := by
    funext u; exact cellMoment_eq_sum_blockConv d _ L r
  rw [← hFeq] at hRHS
  exact (isJet3Poly_unique hLHS hRHS).2.2.2

end SeqJetBlockIdentities

section Inner2Kind1And2GMatAndPSD

/-- Sequence-level `11 × 11` matrix `S` for a single `kind = 1` bin from `(w00, w10, w01, w11)`. -/
noncomputable def inner2Kind1BinSeq (w00 w10 w01 w11 : ℕ → ℝ) (s₁ s₂ : Fin 11) (n : ℕ) : ℝ :=
  ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
    p.1 * (seqJet11Block 39 87234 w00 w10 w01 w11 p.2).2.2.2 n)).sum

/-- Sequence-level `11 × 11` matrix `S` for `kind = 2` (`j = 6`) from `(w0, w1, w2, w3)`. -/
noncomputable def inner2Kind2Seq (w0 w1 w2 w3 : ℕ → ℝ) (s₁ s₂ : Fin 11) (n : ℕ) : ℝ :=
  ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
    p.1 * (seqJet3Block 39 87234 w0 w1 w2 w3 p.2).2.2.2 n)).sum

/-- Exact cell-sum expansion for `inner2Kind1BinSeq` (helper shared with `inner2_kind1_hS_bound`). -/
lemma inner2Kind1BinSeq_quad_eq (w00 w10 w01 w11 : ℕ → ℝ) (r n : ℕ) :
    (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
      (trialKernel012 s₁ r / (10000000000 : ℝ)) * (trialKernel012 s₂ r / (10000000000 : ℝ)) *
        inner2Kind1BinSeq w00 w10 w01 w11 s₁ s₂ n) =
    ∑ idx : Fin 39 → Fin (n + 1),
      if (∑ l : Fin 39, (idx l).val) = n then
        (∑ s : Fin 11, (trialKernel012 s r / (10000000000 : ℝ)) *
          trialAngularCell (trialAngularSignature s) (fun l => (idx l).val)) ^ 2 *
        (∑ k : Fin 39, ∑ i : Fin 39, ∏ l : Fin 39,
          if l = k then
            (if l = i then truncSeq 87234 w11 (idx l).val else truncSeq 87234 w01 (idx l).val)
          else (if l = i then truncSeq 87234 w10 (idx l).val else truncSeq 87234 w00 (idx l).val))
      else 0 := by
  simp_rw [inner2Kind1BinSeq, ← seqJet11Block_eq_cellSum]
  simp_rw [Finset.mul_sum]
  have hswap : ∀ s₁ : Fin 11,
      (∑ s₂ : Fin 11, ∑ idx : Fin 39 → Fin (n + 1),
        (trialKernel012 s₁ r / (10000000000 : ℝ)) * (trialKernel012 s₂ r / (10000000000 : ℝ)) *
          if (∑ l : Fin 39, (idx l).val) = n then
            (∑ k : Fin 39, ∑ i : Fin 39, ∏ l : Fin 39,
              if l = k then (if l = i then truncSeq 87234 w11 (idx l).val else truncSeq 87234 w01 (idx l).val)
              else (if l = i then truncSeq 87234 w10 (idx l).val else truncSeq 87234 w00 (idx l).val)) *
              trialAngularCell ((trialAngularList s₁ ++ trialAngularList s₂ : List ℕ) : Multiset ℕ)
                (fun l => (idx l).val)
          else 0) =
      ∑ idx : Fin 39 → Fin (n + 1), ∑ s₂ : Fin 11,
        (trialKernel012 s₁ r / (10000000000 : ℝ)) * (trialKernel012 s₂ r / (10000000000 : ℝ)) *
          if (∑ l : Fin 39, (idx l).val) = n then
            (∑ k : Fin 39, ∑ i : Fin 39, ∏ l : Fin 39,
              if l = k then (if l = i then truncSeq 87234 w11 (idx l).val else truncSeq 87234 w01 (idx l).val)
              else (if l = i then truncSeq 87234 w10 (idx l).val else truncSeq 87234 w00 (idx l).val)) *
              trialAngularCell ((trialAngularList s₁ ++ trialAngularList s₂ : List ℕ) : Multiset ℕ)
                (fun l => (idx l).val)
          else 0 := fun _ => Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun idx _ => ?_)
  split_ifs
  · rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun s₁ _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun s₂ _ => ?_)
    have hang : trialAngularCell (trialAngularSignature s₁) (fun l => (idx l).val) *
        trialAngularCell (trialAngularSignature s₂) (fun l => (idx l).val) =
        trialAngularCell ((trialAngularList s₁ ++ trialAngularList s₂ : List ℕ) : Multiset ℕ)
          (fun l => (idx l).val) := by
      unfold trialAngularCell angularMonomial
      rw [trialAngularSignature_eq_coe s₁, trialAngularSignature_eq_coe s₂,
        ← Multiset.coe_add, Multiset.map_add, Multiset.prod_add]
    rw [← hang]; ring
  · simp

/-- Exact cell-sum expansion for `inner2Kind2Seq` (helper shared with `inner2_kind2_hS_bound`). -/
lemma inner2Kind2Seq_quad_eq (w0 w1 w2 w3 : ℕ → ℝ) (r n : ℕ) :
    (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
      (trialKernel012 s₁ r / (10000000000 : ℝ)) * (trialKernel012 s₂ r / (10000000000 : ℝ)) *
        inner2Kind2Seq w0 w1 w2 w3 s₁ s₂ n) =
    ∑ idx : Fin 39 → Fin (n + 1),
      if (∑ l : Fin 39, (idx l).val) = n then
        (∑ s : Fin 11, (trialKernel012 s r / (10000000000 : ℝ)) *
          trialAngularCell (trialAngularSignature s) (fun l => (idx l).val)) ^ 2 *
        (∑ v ∈ (Finset.univ : Finset (Fin 39 → Fin 4)).filter (fun v => ∑ l : Fin 39, (v l).val = 3),
          ∏ l : Fin 39,
            match (v l).val with
            | 0 => truncSeq 87234 w0 (idx l).val
            | 1 => truncSeq 87234 w1 (idx l).val
            | 2 => truncSeq 87234 w2 (idx l).val
            | _ => truncSeq 87234 w3 (idx l).val)
      else 0 := by
  simp_rw [inner2Kind2Seq, ← seqJet3Block_eq_cellSum]
  simp_rw [Finset.mul_sum]
  have hswap : ∀ s₁ : Fin 11,
      (∑ s₂ : Fin 11, ∑ idx : Fin 39 → Fin (n + 1),
        (trialKernel012 s₁ r / (10000000000 : ℝ)) * (trialKernel012 s₂ r / (10000000000 : ℝ)) *
          if (∑ l : Fin 39, (idx l).val) = n then
            (∑ v ∈ (Finset.univ : Finset (Fin 39 → Fin 4)).filter (fun v => ∑ l : Fin 39, (v l).val = 3),
              ∏ l : Fin 39,
                match (v l).val with
                | 0 => truncSeq 87234 w0 (idx l).val
                | 1 => truncSeq 87234 w1 (idx l).val
                | 2 => truncSeq 87234 w2 (idx l).val
                | _ => truncSeq 87234 w3 (idx l).val) *
              trialAngularCell ((trialAngularList s₁ ++ trialAngularList s₂ : List ℕ) : Multiset ℕ)
                (fun l => (idx l).val)
          else 0) =
      ∑ idx : Fin 39 → Fin (n + 1), ∑ s₂ : Fin 11,
        (trialKernel012 s₁ r / (10000000000 : ℝ)) * (trialKernel012 s₂ r / (10000000000 : ℝ)) *
          if (∑ l : Fin 39, (idx l).val) = n then
            (∑ v ∈ (Finset.univ : Finset (Fin 39 → Fin 4)).filter (fun v => ∑ l : Fin 39, (v l).val = 3),
              ∏ l : Fin 39,
                match (v l).val with
                | 0 => truncSeq 87234 w0 (idx l).val
                | 1 => truncSeq 87234 w1 (idx l).val
                | 2 => truncSeq 87234 w2 (idx l).val
                | _ => truncSeq 87234 w3 (idx l).val) *
              trialAngularCell ((trialAngularList s₁ ++ trialAngularList s₂ : List ℕ) : Multiset ℕ)
                (fun l => (idx l).val)
          else 0 := fun _ => Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun idx _ => ?_)
  split_ifs
  · rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun s₁ _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun s₂ _ => ?_)
    have hang : trialAngularCell (trialAngularSignature s₁) (fun l => (idx l).val) *
        trialAngularCell (trialAngularSignature s₂) (fun l => (idx l).val) =
        trialAngularCell ((trialAngularList s₁ ++ trialAngularList s₂ : List ℕ) : Multiset ℕ)
          (fun l => (idx l).val) := by
      unfold trialAngularCell angularMonomial
      rw [trialAngularSignature_eq_coe s₁, trialAngularSignature_eq_coe s₂,
        ← Multiset.coe_add, Multiset.map_add, Multiset.prod_add]
    rw [← hang]; ring
  · simp

/-- `hPSD` for any nonnegative `(w00, w10, w01, w11)` in `inner2Kind1BinSeq`. -/
theorem inner2Kind1BinSeq_psd (w00 w10 w01 w11 : ℕ → ℝ)
    (h00 : ∀ j, 0 ≤ w00 j) (h10 : ∀ j, 0 ≤ w10 j) (h01 : ∀ j, 0 ≤ w01 j) (h11 : ∀ j, 0 ≤ w11 j)
    (r n : ℕ) :
    0 ≤ ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
      (trialKernel012 s₁ r / (10000000000 : ℝ)) * (trialKernel012 s₂ r / (10000000000 : ℝ)) *
        inner2Kind1BinSeq w00 w10 w01 w11 s₁ s₂ n := by
  have htr : ∀ (f : ℕ → ℝ), (∀ j, 0 ≤ f j) → ∀ j, 0 ≤ truncSeq 87234 f j := fun f hf j => by
    unfold truncSeq; split_ifs; exact hf j; exact le_rfl
  rw [inner2Kind1BinSeq_quad_eq]
  refine Finset.sum_nonneg (fun idx _ => ?_)
  split_ifs
  · refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun i _ =>
      Finset.prod_nonneg (fun l _ => ?_))))
    split_ifs
    · exact htr w11 h11 _
    · exact htr w01 h01 _
    · exact htr w10 h10 _
    · exact htr w00 h00 _
  · exact le_rfl

/-- `hPSD` for any nonnegative `(w0, w1, w2, w3)` in `inner2Kind2Seq`. -/
theorem inner2Kind2Seq_psd (w0 w1 w2 w3 : ℕ → ℝ)
    (h0 : ∀ j, 0 ≤ w0 j) (h1 : ∀ j, 0 ≤ w1 j) (h2 : ∀ j, 0 ≤ w2 j) (h3 : ∀ j, 0 ≤ w3 j)
    (r n : ℕ) :
    0 ≤ ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
      (trialKernel012 s₁ r / (10000000000 : ℝ)) * (trialKernel012 s₂ r / (10000000000 : ℝ)) *
        inner2Kind2Seq w0 w1 w2 w3 s₁ s₂ n := by
  have htr : ∀ (f : ℕ → ℝ), (∀ j, 0 ≤ f j) → ∀ j, 0 ≤ truncSeq 87234 f j := fun f hf j => by
    unfold truncSeq; split_ifs; exact hf j; exact le_rfl
  rw [inner2Kind2Seq_quad_eq]
  refine Finset.sum_nonneg (fun idx _ => ?_)
  split_ifs
  · refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun v _ => Finset.prod_nonneg (fun l _ => ?_)))
    match (v l).val with
    | 0 => exact htr w0 h0 _
    | 1 => exact htr w1 h1 _
    | 2 => exact htr w2 h2 _
    | _ => exact htr w3 h3 _
  · exact le_rfl

/-- Soundness of `evalInner2Kind1BinGMat2` against `genPoly (39 * 87234 + 1) (inner2Kind1BinSeq ...) z`. -/
theorem mem_evalInner2Kind1BinGMat2_seq (jets : List Jet11Box2) (w00 w10 w01 w11 : ℕ → ℝ) (z : ℂ)
    (hlen : 13 ≤ jets.length)
    (hjets : ∀ e (he : e < 13), (jets[e]'(by omega)).mem
      (seqJet11Gen 87234 (seqJet11Shell 87234 w00 w10 w01 w11 e) z))
    (s₁ s₂ : Fin 11) :
    (cmatGet2 (evalInner2Kind1BinGMat2 jets) s₁ s₂).mem
      (genPoly (39 * 87234 + 1) (inner2Kind1BinSeq w00 w10 w01 w11 s₁ s₂) z) := by
  have hget : cmatGet2 (evalInner2Kind1BinGMat2 jets) s₁ s₂ = evalInner2Kind1BinGEntry2 jets s₁ s₂ := by
    unfold cmatGet2 evalInner2Kind1BinGMat2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
  rw [hget]
  unfold evalInner2Kind1BinGEntry2 inner2Kind1BinSeq
  have hdeg : ∀ p ∈ expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂),
      p.2.length ≤ 39 ∧ ∀ e ∈ p.2, e < 13 := by
    intro p hp
    have hcheck : (List.finRange 11).all (fun a => (List.finRange 11).all (fun b =>
        (expandSignatureNat 39 (trialAngularList a ++ trialAngularList b)).all (fun q =>
          decide (q.2.length ≤ 39) && q.2.all (fun e => decide (e < 13))))) = true := by decide
    have h3 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hcheck s₁
      (List.mem_finRange s₁)) s₂ (List.mem_finRange s₂)) p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h3
    exact ⟨h3.1, h3.2⟩
  have hjget : ∀ e, e < 13 → (jets.getD e Jet11Box2.zero).mem
      (seqJet11Gen 87234 (seqJet11Shell 87234 w00 w10 w01 w11 e) z) := by
    intro e he
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact hjets e he
  have hblock : ∀ B : List ℕ, B.length ≤ 39 → (∀ e ∈ B, e < 13) →
      (evalJet11Block2 39 jets B).mem
        (genPoly (39 * 87234 + 1) (seqJet11Block 39 87234 w00 w10 w01 w11 B).2.2.2 z) := by
    intro B hBl hBe
    rw [← evalCJet11Block_eq_genPoly w00 w10 w01 w11 B hBl z]
    unfold evalJet11Block2 evalCJet11Block
    have hfold_mem : ∀ (L : List ℕ) (accB : Jet11Box2) (accC : CJet11),
        accB.mem accC → (∀ e ∈ L, e < 13) →
        (L.foldl (fun a e => a.mul (jets.getD e Jet11Box2.zero)) accB).mem
          (L.foldl (fun a e => a.mul (seqJet11Gen 87234 (seqJet11Shell 87234 w00 w10 w01 w11 e) z)) accC) := by
      intro L; induction L with
      | nil => intro _ _ h _; exact h
      | cons e rest ih =>
          intro accB accC hacc hL
          simp only [List.foldl_cons]
          exact ih _ _ (Jet11Box2.mem_mul hacc (hjget e (hL e (List.mem_cons_self _ _))))
            (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    exact (hfold_mem B _ _ (Jet11Box2.mem_pow (hjget 0 (by omega)) (39 - B.length)) hBe).2.2.2
  have hgen_list : ∀ (ps : List (ℕ × List ℕ)) (initB : CBox2) (initC : ℂ),
      initB.mem initC → (∀ p ∈ ps, p.2.length ≤ 39 ∧ ∀ e ∈ p.2, e < 13) →
      (ps.foldl (fun acc p => acc.add ((evalJet11Block2 39 jets p.2).scaleInt (p.1 : ℤ))) initB).mem
        (initC + genPoly (39 * 87234 + 1) (fun r =>
          (ps.map (fun p => (p.1 : ℝ) * (seqJet11Block 39 87234 w00 w10 w01 w11 p.2).2.2.2 r)).sum) z) := by
    intro ps; induction ps with
    | nil => intro initB initC hinit _; simp [genPoly]; exact hinit
    | cons p ps' ih =>
        intro initB initC hinit hps
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have hp := hps p (List.mem_cons_self _ _)
        have hsc := CBox2.mem_scaleInt (p.1 : ℤ) (hblock p.2 hp.1 hp.2)
        have hstep := ih _ _ (CBox2.mem_add hinit hsc) (fun q hq => hps q (List.mem_cons_of_mem _ hq))
        have hsplit : genPoly (39 * 87234 + 1) (fun r =>
            (p.1 : ℝ) * (seqJet11Block 39 87234 w00 w10 w01 w11 p.2).2.2.2 r +
              (ps'.map (fun q => (q.1 : ℝ) * (seqJet11Block 39 87234 w00 w10 w01 w11 q.2).2.2.2 r)).sum) z =
            ((p.1 : ℤ) : ℂ) * genPoly (39 * 87234 + 1) (seqJet11Block 39 87234 w00 w10 w01 w11 p.2).2.2.2 z +
            genPoly (39 * 87234 + 1) (fun r =>
              (ps'.map (fun q => (q.1 : ℝ) * (seqJet11Block 39 87234 w00 w10 w01 w11 q.2).2.2.2 r)).sum) z := by
          unfold genPoly; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun r _ => by push_cast; ring)
        rw [hsplit]; simpa [add_assoc] using hstep
  have h0 := hgen_list (expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂))
    (CBox2.ofIBox (IBox2.ofInt 0)) 0 (CBox2.mem_ofIBox (IBox2.mem_ofInt 0)) hdeg
  rw [expandSignature_eq_map_nat]
  simpa [zero_add, List.map_map] using h0

/-- Soundness of `evalInner2Kind2GMat2` against `genPoly (39 * 87234 + 1) (inner2Kind2Seq ...) z`. -/
theorem mem_evalInner2Kind2GMat2_seq (jets : List Jet3Box2) (w0 w1 w2 w3 : ℕ → ℝ) (z : ℂ)
    (hlen : 13 ≤ jets.length)
    (hjets : ∀ e (he : e < 13), (jets[e]'(by omega)).mem
      (seqJet3Gen 87234 (seqJet3Shell 87234 w0 w1 w2 w3 e) z))
    (s₁ s₂ : Fin 11) :
    (cmatGet2 (evalInner2Kind2GMat2 jets) s₁ s₂).mem
      (genPoly (39 * 87234 + 1) (inner2Kind2Seq w0 w1 w2 w3 s₁ s₂) z) := by
  have hget : cmatGet2 (evalInner2Kind2GMat2 jets) s₁ s₂ = evalInner2Kind2GEntry2 jets s₁ s₂ := by
    unfold cmatGet2 evalInner2Kind2GMat2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
  rw [hget]
  unfold evalInner2Kind2GEntry2 inner2Kind2Seq
  have hdeg : ∀ p ∈ expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂),
      p.2.length ≤ 39 ∧ ∀ e ∈ p.2, e < 13 := by
    intro p hp
    have hcheck : (List.finRange 11).all (fun a => (List.finRange 11).all (fun b =>
        (expandSignatureNat 39 (trialAngularList a ++ trialAngularList b)).all (fun q =>
          decide (q.2.length ≤ 39) && q.2.all (fun e => decide (e < 13))))) = true := by decide
    have h3 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hcheck s₁
      (List.mem_finRange s₁)) s₂ (List.mem_finRange s₂)) p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h3
    exact ⟨h3.1, h3.2⟩
  have hjget : ∀ e, e < 13 → (jets.getD e Jet3Box2.zero).mem
      (seqJet3Gen 87234 (seqJet3Shell 87234 w0 w1 w2 w3 e) z) := by
    intro e he
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact hjets e he
  have hblock : ∀ B : List ℕ, B.length ≤ 39 → (∀ e ∈ B, e < 13) →
      (evalJet3Block2 39 jets B).mem
        (genPoly (39 * 87234 + 1) (seqJet3Block 39 87234 w0 w1 w2 w3 B).2.2.2 z) := by
    intro B hBl hBe
    rw [← evalCJet3Block_eq_genPoly w0 w1 w2 w3 B hBl z]
    unfold evalJet3Block2 evalCJet3Block
    have hfold_mem : ∀ (L : List ℕ) (accB : Jet3Box2) (accC : CJet3),
        accB.mem accC → (∀ e ∈ L, e < 13) →
        (L.foldl (fun a e => a.mul (jets.getD e Jet3Box2.zero)) accB).mem
          (L.foldl (fun a e => a.mul (seqJet3Gen 87234 (seqJet3Shell 87234 w0 w1 w2 w3 e) z)) accC) := by
      intro L; induction L with
      | nil => intro _ _ h _; exact h
      | cons e rest ih =>
          intro accB accC hacc hL
          simp only [List.foldl_cons]
          exact ih _ _ (Jet3Box2.mem_mul hacc (hjget e (hL e (List.mem_cons_self _ _))))
            (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    exact (hfold_mem B _ _ (Jet3Box2.mem_pow (hjget 0 (by omega)) (39 - B.length)) hBe).2.2.2
  have hgen_list : ∀ (ps : List (ℕ × List ℕ)) (initB : CBox2) (initC : ℂ),
      initB.mem initC → (∀ p ∈ ps, p.2.length ≤ 39 ∧ ∀ e ∈ p.2, e < 13) →
      (ps.foldl (fun acc p => acc.add ((evalJet3Block2 39 jets p.2).scaleInt (p.1 : ℤ))) initB).mem
        (initC + genPoly (39 * 87234 + 1) (fun r =>
          (ps.map (fun p => (p.1 : ℝ) * (seqJet3Block 39 87234 w0 w1 w2 w3 p.2).2.2.2 r)).sum) z) := by
    intro ps; induction ps with
    | nil => intro initB initC hinit _; simp [genPoly]; exact hinit
    | cons p ps' ih =>
        intro initB initC hinit hps
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have hp := hps p (List.mem_cons_self _ _)
        have hsc := CBox2.mem_scaleInt (p.1 : ℤ) (hblock p.2 hp.1 hp.2)
        have hstep := ih _ _ (CBox2.mem_add hinit hsc) (fun q hq => hps q (List.mem_cons_of_mem _ hq))
        have hsplit : genPoly (39 * 87234 + 1) (fun r =>
            (p.1 : ℝ) * (seqJet3Block 39 87234 w0 w1 w2 w3 p.2).2.2.2 r +
              (ps'.map (fun q => (q.1 : ℝ) * (seqJet3Block 39 87234 w0 w1 w2 w3 q.2).2.2.2 r)).sum) z =
            ((p.1 : ℤ) : ℂ) * genPoly (39 * 87234 + 1) (seqJet3Block 39 87234 w0 w1 w2 w3 p.2).2.2.2 z +
            genPoly (39 * 87234 + 1) (fun r =>
              (ps'.map (fun q => (q.1 : ℝ) * (seqJet3Block 39 87234 w0 w1 w2 w3 q.2).2.2.2 r)).sum) z := by
          unfold genPoly; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun r _ => by push_cast; ring)
        rw [hsplit]; simpa [add_assoc] using hstep
  have h0 := hgen_list (expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂))
    (CBox2.ofIBox (IBox2.ofInt 0)) 0 (CBox2.mem_ofIBox (IBox2.mem_ofInt 0)) hdeg
  rw [expandSignature_eq_map_nat]
  simpa [zero_add, List.map_map] using h0


end Inner2Kind1And2GMatAndPSD

end PrimeGap186
