import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJPolyEngine

open scoped BigOperators
open Real Complex

namespace PrimeGap186

section TrialJKernelEngine

/-- Pointwise polynomial addition on coefficient lists. -/
noncomputable def polyAdd : List ℝ → List ℝ → List ℝ
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: polyAdd ps qs

lemma evalPoly_polyAdd : ∀ (p q : List ℝ) (x : ℝ),
    evalPoly (polyAdd p q) x = evalPoly p x + evalPoly q x
  | [], q, _ => by simp only [polyAdd, evalPoly, zero_add]
  | a :: ps, [], _ => by simp only [polyAdd, evalPoly, add_zero]
  | a :: ps, b :: qs, x => by
      simp only [polyAdd, evalPoly, evalPoly_polyAdd ps qs x]
      ring

/-- Scalar multiplication of a polynomial coefficient list. -/
noncomputable def polyScale (c : ℝ) (p : List ℝ) : List ℝ :=
  p.map (fun a => c * a)

lemma evalPoly_polyScale (c : ℝ) : ∀ (p : List ℝ) (x : ℝ),
    evalPoly (polyScale c p) x = c * evalPoly p x
  | [], _ => by simp only [polyScale, List.map_nil, evalPoly, mul_zero]
  | a :: ps, x => by
      simp only [polyScale, List.map_cons, evalPoly]
      have ih := evalPoly_polyScale c ps x
      unfold polyScale at ih
      rw [ih]
      ring

/-- Polynomial multiplication on coefficient lists. -/
noncomputable def polyMul : List ℝ → List ℝ → List ℝ
  | [], _ => []
  | a :: ps, q => polyAdd (polyScale a q) (0 :: polyMul ps q)

lemma evalPoly_polyMul : ∀ (p q : List ℝ) (x : ℝ),
    evalPoly (polyMul p q) x = evalPoly p x * evalPoly q x
  | [], _, _ => by simp only [polyMul, evalPoly, zero_mul]
  | a :: ps, q, x => by
      simp only [polyMul, evalPoly_polyAdd, evalPoly_polyScale, evalPoly,
        evalPoly_polyMul ps q x]
      ring

/-- `IBox` polynomial addition. -/
def polyAddBox : List IBox → List IBox → List IBox
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => a.add b :: polyAddBox ps qs

/-- `IBox` polynomial scalar multiplication. -/
def polyScaleBox (c : IBox) (p : List IBox) : List IBox :=
  p.map (fun a => c.mulFast a)

/-- `IBox` polynomial multiplication. -/
def polyMulBox : List IBox → List IBox → List IBox
  | [], _ => []
  | a :: ps, q => polyAddBox (polyScaleBox a q) (IBox.ofInt 0 :: polyMulBox ps q)

/-- Pointwise membership of an `IBox` coefficient list in a real coefficient list. -/
def PolyMem : List IBox → List ℝ → Prop
  | [], [] => True
  | aB :: psB, a :: ps => aB.mem a ∧ PolyMem psB ps
  | _, _ => False

lemma PolyMem.length_eq : ∀ {psB : List IBox} {ps : List ℝ},
    PolyMem psB ps → psB.length = ps.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp only [List.length_cons, h.2.length_eq]
  | _ :: _, [], h => False.elim h
  | [], _ :: _, h => False.elim h

lemma PolyMem.getElem : ∀ {psB : List IBox} {ps : List ℝ} (h : PolyMem psB ps)
    (i : ℕ) (hi : i < psB.length),
    (psB[i]'hi).mem (ps[i]'(by rw [← h.length_eq]; exact hi))
  | [], [], _, _, hi => by simp at hi
  | aB :: psB, a :: ps, h, 0, _ => h.1
  | aB :: psB, a :: ps, h, i + 1, hi =>
      h.2.getElem i (by simp only [List.length_cons] at hi; omega)
  | _ :: _, [], h, _, _ => False.elim h
  | [], _ :: _, h, _, _ => False.elim h

lemma PolyMem.add : ∀ {psB qsB : List IBox} {ps qs : List ℝ},
    PolyMem psB ps → PolyMem qsB qs → PolyMem (polyAddBox psB qsB) (polyAdd ps qs)
  | [], qsB, [], qs, _, hq => hq
  | aB :: psB, [], a :: ps, [], hp, _ => hp
  | aB :: psB, bB :: qsB, a :: ps, b :: qs, hp, hq =>
      ⟨IBox.mem_add hp.1 hq.1, hp.2.add hq.2⟩
  | _ :: _, _, [], _, hp, _ => False.elim hp
  | [], _, _ :: _, _, hp, _ => False.elim hp
  | _, _ :: _, _, [], _, hq => False.elim hq
  | _, [], _, _ :: _, _, hq => False.elim hq

lemma PolyMem.scale {cB : IBox} {c : ℝ} (hc : cB.mem c) :
    ∀ {psB : List IBox} {ps : List ℝ},
      PolyMem psB ps → PolyMem (polyScaleBox cB psB) (polyScale c ps)
  | [], [], _ => trivial
  | aB :: psB, a :: ps, hp => ⟨IBox.mem_mulFast hc hp.1, hp.2.scale hc⟩
  | _ :: _, [], hp => False.elim hp
  | [], _ :: _, hp => False.elim hp

lemma PolyMem.mul : ∀ {psB qsB : List IBox} {ps qs : List ℝ},
    PolyMem psB ps → PolyMem qsB qs → PolyMem (polyMulBox psB qsB) (polyMul ps qs)
  | [], _, [], _, _, _ => trivial
  | aB :: psB, qsB, a :: ps, qs, hp, hq =>
      (hq.scale hp.1).add
        ⟨by simpa only [Int.cast_zero] using IBox.mem_ofInt 0, hp.2.mul hq⟩
  | _ :: _, _, [], _, hp, _ => False.elim hp
  | [], _, _ :: _, _, hp, _ => False.elim hp

/-- Product approximation error bound: `|a*b - a'*b'| ≤ Ma*eb + ea*Mb`. -/
lemma abs_mul_sub_mul_le {a a' b b' ea eb Ma Mb : ℝ}
    (ha : |a - a'| ≤ ea) (hb : |b - b'| ≤ eb)
    (hMa : |a| ≤ Ma) (hMb : |b'| ≤ Mb) :
    |a * b - a' * b'| ≤ Ma * eb + ea * Mb := by
  have hrew : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
  rw [hrew]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add
    (mul_le_mul hMa hb (abs_nonneg _) ((abs_nonneg a).trans hMa))
    (mul_le_mul ha hMb (abs_nonneg _) ((abs_nonneg (a - a')).trans ha))

/-- Exact split-fraction decomposition of `(trialProfile t)^2`. -/
lemma trialProfile_sq_eq (t : ℝ) (ht : 0 ≤ t) :
    (trialProfile t) ^ 2 =
      (441 / 40000 : ℝ) / (1 + t / 100) ^ 2 +
      (32041 / 40000 : ℝ) / (1 + (907 / 5) * t) ^ 2 +
      (-(3759 / 362780000 : ℝ)) / (1 + t / 100) +
      (3409413 / 18139000 : ℝ) / (1 + (907 / 5) * t) := by
  unfold trialProfile
  have h1 : (0 : ℝ) < 1 + t / 100 := by linarith only [ht]
  have h2 : (0 : ℝ) < 1 + (907 / 5) * t := by linarith only [ht]
  field_simp [h1.ne', h2.ne']
  ring

/-- Taylor coefficients for `1 / (A + B * u)` up to degree `D - 1`. -/
noncomputable def invLinCoeffs (A B : ℝ) (D : ℕ) : List ℝ :=
  (List.range D).map (fun k => ((-B / A) ^ k) / A)

/-- Taylor coefficients for `1 / (A + B * u)^2` up to degree `D - 1`. -/
noncomputable def invLinSqCoeffs (A B : ℝ) (D : ℕ) : List ℝ :=
  (List.range D).map (fun k => ((k + 1 : ℕ) : ℝ) * ((-B / A) ^ k) / A ^ 2)

/-- Taylor coefficients for `1 - log(A + B * u)` up to degree `D - 1`. -/
noncomputable def oneSubLogCoeffs (A B : ℝ) (D : ℕ) : List ℝ :=
  (List.range D).map (fun k =>
    if k = 0 then 1 - Real.log A
    else (-1 : ℝ) ^ k * (B / A) ^ k / (k : ℝ))

lemma evalPoly_invLinCoeffs (A B u : ℝ) (D : ℕ) :
    evalPoly (invLinCoeffs A B D) u =
      ∑ k ∈ Finset.range D, ((-B / A) ^ k / A) * u ^ k := by
  rw [evalPoly_eq_sum]
  have hlen : (invLinCoeffs A B D).length = D := by simp [invLinCoeffs]
  have h1 : ∑ i : Fin (invLinCoeffs A B D).length,
      ((invLinCoeffs A B D)[i.val]'i.isLt) * u ^ i.val =
      ∑ i : Fin D, ((-B / A) ^ i.val / A) * u ^ i.val := by
    refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h; ext; simpa using congrArg Fin.val h
    · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro i _; simp [invLinCoeffs]
  rw [h1]
  exact Fin.sum_univ_eq_sum_range (fun k => ((-B / A) ^ k / A) * u ^ k) D

lemma evalPoly_invLinSqCoeffs (A B u : ℝ) (D : ℕ) :
    evalPoly (invLinSqCoeffs A B D) u =
      ∑ k ∈ Finset.range D, (((k + 1 : ℕ) : ℝ) * (-B / A) ^ k / A ^ 2) * u ^ k := by
  rw [evalPoly_eq_sum]
  have hlen : (invLinSqCoeffs A B D).length = D := by simp [invLinSqCoeffs]
  have h1 : ∑ i : Fin (invLinSqCoeffs A B D).length,
      ((invLinSqCoeffs A B D)[i.val]'i.isLt) * u ^ i.val =
      ∑ i : Fin D, (((i.val + 1 : ℕ) : ℝ) * (-B / A) ^ i.val / A ^ 2) * u ^ i.val := by
    refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h; ext; simpa using congrArg Fin.val h
    · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro i _; simp [invLinSqCoeffs]
  rw [h1]
  exact Fin.sum_univ_eq_sum_range (fun k => (((k + 1 : ℕ) : ℝ) * (-B / A) ^ k / A ^ 2) * u ^ k) D

lemma evalPoly_oneSubLogCoeffs (A B u : ℝ) {D : ℕ} (hD : 1 ≤ D) :
    evalPoly (oneSubLogCoeffs A B D) u =
      (1 - Real.log A) +
      ∑ k ∈ Finset.Ico 1 D, ((-1 : ℝ) ^ k * (B / A) ^ k / (k : ℝ)) * u ^ k := by
  rw [evalPoly_eq_sum]
  have hlen : (oneSubLogCoeffs A B D).length = D := by simp [oneSubLogCoeffs]
  have h1 : ∑ i : Fin (oneSubLogCoeffs A B D).length,
      ((oneSubLogCoeffs A B D)[i.val]'i.isLt) * u ^ i.val =
      ∑ k ∈ Finset.range D,
        (if k = 0 then 1 - Real.log A else (-1 : ℝ) ^ k * (B / A) ^ k / (k : ℝ)) * u ^ k := by
    have hfin : ∑ i : Fin (oneSubLogCoeffs A B D).length,
        ((oneSubLogCoeffs A B D)[i.val]'i.isLt) * u ^ i.val =
        ∑ i : Fin D,
          (if i.val = 0 then 1 - Real.log A else (-1 : ℝ) ^ i.val * (B / A) ^ i.val / (i.val : ℝ)) *
            u ^ i.val := by
      refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; ext; simpa using congrArg Fin.val h
      · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩
      · intro i _; simp [oneSubLogCoeffs]
    rw [hfin]
    exact Fin.sum_univ_eq_sum_range (fun k =>
      (if k = 0 then 1 - Real.log A else (-1 : ℝ) ^ k * (B / A) ^ k / (k : ℝ)) * u ^ k) D
  rw [h1, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hD]
  have h0 : ∑ k ∈ Finset.Ico (0 : ℕ) 1,
      (if k = 0 then 1 - Real.log A else (-1 : ℝ) ^ k * (B / A) ^ k / (k : ℝ)) * u ^ k =
      1 - Real.log A := by
    have hsing : Finset.Ico (0 : ℕ) 1 = {0} := by decide
    rw [hsing, Finset.sum_singleton]; simp
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_Ico] at hk
  have hne : k ≠ 0 := by omega
  simp [hne]

/-- Exact affine rewrite of `trialCellMidpoint j` around center `jc` with half-width `W`. -/
lemma trialCellMidpoint_affine {jc W : ℕ} (hW : 0 < W) (j : ℕ) :
    (trialCellMidpoint j : ℝ) =
      (trialCellMidpoint jc : ℝ) +
      ((W : ℝ) * (trialMesh : ℝ)) * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) := by
  have hWr : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
  unfold trialCellMidpoint
  push_cast
  field_simp [hWr]
  ring

/-- Degree-`D` Taylor polynomial for `trialProfileValue j` on a block around `jc` with half-width `W`. -/
noncomputable def profPoly (jc W D : ℕ) : List ℝ :=
  let tc : ℝ := (trialCellMidpoint jc : ℝ)
  let wh : ℝ := (W : ℝ) * (trialMesh : ℝ)
  polyAdd
    (polyScale (21 / 200) (invLinCoeffs (1 + tc / 100) (wh / 100) D))
    (polyScale (179 / 200) (invLinCoeffs (1 + (907 / 5) * tc) ((907 / 5) * wh) D))

/-- Analytic error bound for `profPoly jc W D`. -/
noncomputable def profPolyErr (jc W D : ℕ) : ℝ :=
  let tc : ℝ := (trialCellMidpoint jc : ℝ)
  let wh : ℝ := (W : ℝ) * (trialMesh : ℝ)
  let A1 : ℝ := 1 + tc / 100
  let B1 : ℝ := wh / 100
  let A2 : ℝ := 1 + (907 / 5) * tc
  let B2 : ℝ := (907 / 5) * wh
  (21 / 200) * ((B1 / A1) ^ D / (A1 * (1 - B1 / A1))) +
  (179 / 200) * ((B2 / A2) ^ D / (A2 * (1 - B2 / A2)))

private lemma inv_lin_AB_bound {A B u : ℝ} (hA : 0 < A) (hB : |B| < A) (hu : |u| ≤ 1) (D : ℕ) :
    |1 / (A + B * u) - ∑ k ∈ Finset.range D, ((-B / A) ^ k / A) * u ^ k| ≤
      (|B| / A) ^ D / (A * (1 - |B| / A)) := by
  set x : ℝ := (B / A) * u
  have hr0 : 0 ≤ |B| / A := div_nonneg (abs_nonneg B) hA.le
  have hr1 : |B| / A < 1 := (div_lt_one hA).mpr hB
  have hx : |x| ≤ |B| / A := by
    dsimp [x]; rw [abs_mul, abs_div, abs_of_pos hA]
    exact (mul_le_mul_of_nonneg_left hu hr0).trans_eq (mul_one _)
  have h1x : 0 < 1 + x := by linarith only [(abs_le.mp hx).1, hr1]
  have hident : 1 / (A + B * u) = (1 / A) * (1 / (1 + x)) := by
    dsimp [x]; field_simp [hA.ne', h1x.ne']
  have hsum : ∑ k ∈ Finset.range D, ((-B / A) ^ k / A) * u ^ k =
      (1 / A) * ∑ k ∈ Finset.range D, (-x) ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => ?_)
    dsimp [x]; have : (-B / A) ^ k * u ^ k = (-x) ^ k := by rw [← mul_pow]; congr 1; ring
    rw [show ((-B / A) ^ k / A) * u ^ k = (1 / A) * ((-B / A) ^ k * u ^ k) by ring, this]
  rw [hident, hsum, ← mul_sub, abs_mul, abs_of_pos (div_pos one_pos hA)]
  have hsub : 1 / (1 + x) - ∑ k ∈ Finset.range D, (-x) ^ k = (-x) ^ D / (1 + x) := by
    have hmul := geom_sum_mul_neg (-x) D
    rw [show 1 - (-x) = 1 + x by ring] at hmul
    rw [eq_div_iff h1x.ne', sub_mul, one_div_mul_cancel h1x.ne', hmul]; ring
  rw [hsub, abs_div, abs_pow, abs_neg, abs_of_pos h1x]
  have hle : |x| ^ D / (1 + x) ≤ (|B| / A) ^ D / (1 - |B| / A) :=
    div_le_div₀ (pow_nonneg hr0 D) (pow_le_pow_left₀ (abs_nonneg _) hx D)
      (by linarith only [hr1]) (by linarith only [(abs_le.mp hx).1])
  calc (1 / A) * (|x| ^ D / (1 + x))
      ≤ (1 / A) * ((|B| / A) ^ D / (1 - |B| / A)) := mul_le_mul_of_nonneg_left hle (div_pos one_pos hA).le
    _ = (|B| / A) ^ D / (A * (1 - |B| / A)) := by rw [div_mul_div_comm, one_mul]

private lemma inv_lin_sq_AB_bound {A B u : ℝ} (hA : 0 < A) (hB : |B| < A) (hu : |u| ≤ 1) (D : ℕ) :
    |1 / (A + B * u) ^ 2 - ∑ k ∈ Finset.range D, (((k + 1 : ℕ) : ℝ) * (-B / A) ^ k / A ^ 2) * u ^ k| ≤
      ((((D + 1 : ℕ) : ℝ) - (D : ℝ) * (|B| / A)) * (|B| / A) ^ D) / (A ^ 2 * (1 - |B| / A) ^ 2) := by
  set x : ℝ := (B / A) * u
  set r : ℝ := |B| / A
  have hr0 : 0 ≤ r := div_nonneg (abs_nonneg B) hA.le
  have hr1 : r < 1 := (div_lt_one hA).mpr hB
  have hx : |x| ≤ r := by
    dsimp [x, r]; rw [abs_mul, abs_div, abs_of_pos hA]
    exact (mul_le_mul_of_nonneg_left hu hr0).trans_eq (mul_one _)
  have h1x : 0 < 1 + x := by linarith only [(abs_le.mp hx).1, hr1]
  have hident : 1 / (A + B * u) ^ 2 = (1 / A ^ 2) * (1 / (1 + x) ^ 2) := by
    dsimp [x]; field_simp [hA.ne', h1x.ne']
  have hsum : ∑ k ∈ Finset.range D, (((k + 1 : ℕ) : ℝ) * (-B / A) ^ k / A ^ 2) * u ^ k =
      (1 / A ^ 2) * ∑ k ∈ Finset.range D, ((k + 1 : ℕ) : ℝ) * (-x) ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => ?_)
    dsimp [x]; have : (-B / A) ^ k * u ^ k = (-x) ^ k := by rw [← mul_pow]; congr 1; ring
    rw [show (((k + 1 : ℕ) : ℝ) * (-B / A) ^ k / A ^ 2) * u ^ k =
        (1 / A ^ 2) * (((k + 1 : ℕ) : ℝ) * ((-B / A) ^ k * u ^ k)) by ring, this]
  rw [hident, hsum, ← mul_sub, abs_mul, abs_of_pos (div_pos one_pos (sq_pos_of_pos hA))]
  have hmul_sq : ∀ n : ℕ, (1 + x) ^ 2 * (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * (-x) ^ k) =
      1 - (-x) ^ n * (((n + 1 : ℕ) : ℝ) + (n : ℝ) * x) := by
    intro n; induction n with
    | zero => simp
    | succ n ihn => rw [Finset.sum_range_succ, mul_add, ihn]; push_cast; rw [pow_succ]; ring
  have hrem : 1 / (1 + x) ^ 2 - ∑ k ∈ Finset.range D, ((k + 1 : ℕ) : ℝ) * (-x) ^ k =
      (-x) ^ D * (((D + 1 : ℕ) : ℝ) + (D : ℝ) * x) / (1 + x) ^ 2 := by
    have h2 := (sq_pos_of_pos h1x).ne'
    rw [eq_div_iff h2, sub_mul, one_div_mul_cancel h2, mul_comm _ ((1 + x) ^ 2), hmul_sq D]; ring
  rw [hrem, abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos (sq_pos_of_pos h1x)]
  have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hlin_nn : 0 ≤ ((D + 1 : ℕ) : ℝ) + (D : ℝ) * x := by
    have : ((D + 1 : ℕ) : ℝ) = (D : ℝ) + 1 := by push_cast; ring
    rw [this]; nlinarith only [hD_nn, (abs_le.mp hx).1, hr1]
  rw [abs_of_nonneg hlin_nn]
  have h1r_pos : 0 < 1 - r := by linarith only [hr1]
  have hfrac : (((D + 1 : ℕ) : ℝ) + (D : ℝ) * x) / (1 + x) ^ 2 ≤
      (((D + 1 : ℕ) : ℝ) - (D : ℝ) * r) / (1 - r) ^ 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos h1x) (sq_pos_of_pos h1r_pos)]
    have hD1 : ((D + 1 : ℕ) : ℝ) = (D : ℝ) + 1 := by push_cast; ring
    rw [hD1]
    have h1 : 0 ≤ x + r := by linarith only [(abs_le.mp hx).1]
    have hclean : (((D : ℝ) + 1) - (D : ℝ) * r) * (1 + x) ^ 2 -
        (((D : ℝ) + 1) + (D : ℝ) * x) * (1 - r) ^ 2 =
        (x + r) * ((2 + x - r) + (D : ℝ) * (1 + x) * (1 - r)) := by ring
    have hpos2 : 0 ≤ (2 + x - r) + (D : ℝ) * (1 + x) * (1 - r) := by
      have ha : 0 ≤ 2 + x - r := by linarith only [h1x, h1r_pos]
      have hb : 0 ≤ (D : ℝ) * (1 + x) * (1 - r) := mul_nonneg (mul_nonneg hD_nn h1x.le) h1r_pos.le
      linarith only [ha, hb]
    have := mul_nonneg h1 hpos2
    linarith only [hclean, this]
  have hpow : |x| ^ D ≤ r ^ D := pow_le_pow_left₀ (abs_nonneg _) hx D
  have h1 : |x| ^ D * (((D + 1 : ℕ) : ℝ) + (D : ℝ) * x) / (1 + x) ^ 2 ≤
      (((D + 1 : ℕ) : ℝ) - (D : ℝ) * r) * r ^ D / (1 - r) ^ 2 := by
    calc |x| ^ D * (((D + 1 : ℕ) : ℝ) + (D : ℝ) * x) / (1 + x) ^ 2
        = |x| ^ D * ((((D + 1 : ℕ) : ℝ) + (D : ℝ) * x) / (1 + x) ^ 2) := by ring
      _ ≤ r ^ D * ((((D + 1 : ℕ) : ℝ) - (D : ℝ) * r) / (1 - r) ^ 2) :=
          mul_le_mul hpow hfrac (div_nonneg hlin_nn (sq_pos_of_pos h1x).le) (pow_nonneg hr0 D)
      _ = (((D + 1 : ℕ) : ℝ) - (D : ℝ) * r) * r ^ D / (1 - r) ^ 2 := by ring
  calc (1 / A ^ 2) * (|x| ^ D * (((D + 1 : ℕ) : ℝ) + (D : ℝ) * x) / (1 + x) ^ 2)
      ≤ (1 / A ^ 2) * ((((D + 1 : ℕ) : ℝ) - (D : ℝ) * r) * r ^ D / (1 - r) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (div_pos one_pos (sq_pos_of_pos hA)).le
    _ = (((D + 1 : ℕ) : ℝ) - (D : ℝ) * r) * r ^ D / (A ^ 2 * (1 - r) ^ 2) := by rw [div_mul_div_comm, one_mul]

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

theorem trialProfileValue_poly_approx {jc W D : ℕ} (hW : 0 < W)
    (hB2 : ((907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ))) < 1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ))
    {j : ℕ} (hdist : |(j : ℝ) - (jc : ℝ)| ≤ (W : ℝ)) :
    |(trialProfileValue j : ℝ) - evalPoly (profPoly jc W D) (((j : ℝ) - (jc : ℝ)) / (W : ℝ))| ≤
      profPolyErr jc W D := by
  set tc : ℝ := (trialCellMidpoint jc : ℝ)
  set wh : ℝ := (W : ℝ) * (trialMesh : ℝ)
  set u : ℝ := ((j : ℝ) - (jc : ℝ)) / (W : ℝ)
  set A1 : ℝ := 1 + tc / 100
  set B1 : ℝ := wh / 100
  set A2 : ℝ := 1 + (907 / 5) * tc
  set B2 : ℝ := (907 / 5) * wh
  have hWr : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  have htc_nn : 0 ≤ tc := by dsimp [tc, trialCellMidpoint]; have := trialMesh_pos; push_cast; positivity
  have hwh_pos : 0 < wh := mul_pos hWr trialMesh_pos
  have hu : |u| ≤ 1 := by
    dsimp [u]; rw [abs_div, abs_of_pos hWr, div_le_one hWr]; exact hdist
  have hA1 : 0 < A1 := by dsimp [A1]; linarith only [htc_nn]
  have hB1_nn : 0 ≤ B1 := by dsimp [B1]; positivity
  have hB1_lt : |B1| < A1 := by
    rw [abs_of_nonneg hB1_nn]
    dsimp [A1, B1, A2, B2] at hB2 ⊢
    nlinarith only [hB2, htc_nn, hwh_pos]
  have hA2 : 0 < A2 := by dsimp [A2]; linarith only [htc_nn]
  have hB2_nn : 0 ≤ B2 := by dsimp [B2]; positivity
  have hB2_lt : |B2| < A2 := by rw [abs_of_nonneg hB2_nn]; exact hB2
  have he1 := inv_lin_AB_bound hA1 hB1_lt hu D
  have he2 := inv_lin_AB_bound hA2 hB2_lt hu D
  rw [abs_of_nonneg hB1_nn, ← evalPoly_invLinCoeffs] at he1
  rw [abs_of_nonneg hB2_nn, ← evalPoly_invLinCoeffs] at he2
  have hprof : (trialProfileValue j : ℝ) = (21 / 200) / (A1 + B1 * u) + (179 / 200) / (A2 + B2 * u) := by
    have h1 : A1 + B1 * u = 1 + (tc + wh * u) / 100 := by dsimp [A1, B1]; ring
    have h2 : A2 + B2 * u = 1 + (907 / 5) * (tc + wh * u) := by dsimp [A2, B2]; ring
    rw [h1, h2, ← trialProfile_midpoint j]
    unfold trialProfile
    rw [trialCellMidpoint_affine (jc := jc) hW j]
  have hpoly : evalPoly (profPoly jc W D) u =
      (21 / 200) * evalPoly (invLinCoeffs A1 B1 D) u +
      (179 / 200) * evalPoly (invLinCoeffs A2 B2 D) u := by
    unfold profPoly
    dsimp only
    rw [evalPoly_polyAdd, evalPoly_polyScale, evalPoly_polyScale]
  rw [hprof, hpoly]
  have hdiff : ((21 / 200) / (A1 + B1 * u) + (179 / 200) / (A2 + B2 * u)) -
      ((21 / 200) * evalPoly (invLinCoeffs A1 B1 D) u +
       (179 / 200) * evalPoly (invLinCoeffs A2 B2 D) u) =
      (21 / 200) * (1 / (A1 + B1 * u) - evalPoly (invLinCoeffs A1 B1 D) u) +
      (179 / 200) * (1 / (A2 + B2 * u) - evalPoly (invLinCoeffs A2 B2 D) u) := by ring
  rw [hdiff]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 21 / 200),
    abs_of_pos (by norm_num : (0 : ℝ) < 179 / 200)]
  unfold profPolyErr
  dsimp only
  exact add_le_add
    (mul_le_mul_of_nonneg_left he1 (by norm_num))
    (mul_le_mul_of_nonneg_left he2 (by norm_num))

/-- Degree-`D` Taylor polynomial for `(trialProfileValue j)^2` via exact split fractions. -/
noncomputable def profSqPoly (jc W D : ℕ) : List ℝ :=
  let tc : ℝ := (trialCellMidpoint jc : ℝ)
  let wh : ℝ := (W : ℝ) * (trialMesh : ℝ)
  let A1 : ℝ := 1 + tc / 100
  let B1 : ℝ := wh / 100
  let A2 : ℝ := 1 + (907 / 5) * tc
  let B2 : ℝ := (907 / 5) * wh
  polyAdd
    (polyAdd
      (polyScale (441 / 40000) (invLinSqCoeffs A1 B1 D))
      (polyScale (32041 / 40000) (invLinSqCoeffs A2 B2 D)))
    (polyAdd
      (polyScale (-(3759 / 362780000)) (invLinCoeffs A1 B1 D))
      (polyScale (3409413 / 18139000) (invLinCoeffs A2 B2 D)))

/-- Analytic error bound for `profSqPoly jc W D`. -/
noncomputable def profSqPolyErr (jc W D : ℕ) : ℝ :=
  let tc : ℝ := (trialCellMidpoint jc : ℝ)
  let wh : ℝ := (W : ℝ) * (trialMesh : ℝ)
  let A1 : ℝ := 1 + tc / 100
  let B1 : ℝ := wh / 100
  let A2 : ℝ := 1 + (907 / 5) * tc
  let B2 : ℝ := (907 / 5) * wh
  (441 / 40000) * ((((D + 1 : ℕ) : ℝ) - (D : ℝ) * (B1 / A1)) * (B1 / A1) ^ D / (A1 ^ 2 * (1 - B1 / A1) ^ 2)) +
  (32041 / 40000) * ((((D + 1 : ℕ) : ℝ) - (D : ℝ) * (B2 / A2)) * (B2 / A2) ^ D / (A2 ^ 2 * (1 - B2 / A2) ^ 2)) +
  (3759 / 362780000) * ((B1 / A1) ^ D / (A1 * (1 - B1 / A1))) +
  (3409413 / 18139000) * ((B2 / A2) ^ D / (A2 * (1 - B2 / A2)))

theorem trialProfileValue_sq_poly_approx {jc W D : ℕ} (hW : 0 < W)
    (hB2 : ((907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ))) < 1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ))
    {j : ℕ} (hdist : |(j : ℝ) - (jc : ℝ)| ≤ (W : ℝ)) :
    |(trialProfileValue j : ℝ) ^ 2 - evalPoly (profSqPoly jc W D) (((j : ℝ) - (jc : ℝ)) / (W : ℝ))| ≤
      profSqPolyErr jc W D := by
  set tc : ℝ := (trialCellMidpoint jc : ℝ)
  set wh : ℝ := (W : ℝ) * (trialMesh : ℝ)
  set u : ℝ := ((j : ℝ) - (jc : ℝ)) / (W : ℝ)
  set A1 : ℝ := 1 + tc / 100
  set B1 : ℝ := wh / 100
  set A2 : ℝ := 1 + (907 / 5) * tc
  set B2 : ℝ := (907 / 5) * wh
  have hWr : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  have htc_nn : 0 ≤ tc := by dsimp [tc, trialCellMidpoint]; have := trialMesh_pos; push_cast; positivity
  have htj_nn : 0 ≤ (trialCellMidpoint j : ℝ) := by unfold trialCellMidpoint; have := trialMesh_pos; push_cast; positivity
  have hwh_pos : 0 < wh := mul_pos hWr trialMesh_pos
  have hu : |u| ≤ 1 := by
    dsimp [u]; rw [abs_div, abs_of_pos hWr, div_le_one hWr]; exact hdist
  have hA1 : 0 < A1 := by dsimp [A1]; linarith only [htc_nn]
  have hB1_nn : 0 ≤ B1 := by dsimp [B1]; positivity
  have hB1_lt : |B1| < A1 := by
    rw [abs_of_nonneg hB1_nn]
    dsimp [A1, B1, A2, B2] at hB2 ⊢
    nlinarith only [hB2, htc_nn, hwh_pos]
  have hA2 : 0 < A2 := by dsimp [A2]; linarith only [htc_nn]
  have hB2_nn : 0 ≤ B2 := by dsimp [B2]; positivity
  have hB2_lt : |B2| < A2 := by rw [abs_of_nonneg hB2_nn]; exact hB2
  have hs1 := inv_lin_sq_AB_bound hA1 hB1_lt hu D
  have hs2 := inv_lin_sq_AB_bound hA2 hB2_lt hu D
  have hl1 := inv_lin_AB_bound hA1 hB1_lt hu D
  have hl2 := inv_lin_AB_bound hA2 hB2_lt hu D
  rw [abs_of_nonneg hB1_nn, ← evalPoly_invLinSqCoeffs] at hs1
  rw [abs_of_nonneg hB2_nn, ← evalPoly_invLinSqCoeffs] at hs2
  rw [abs_of_nonneg hB1_nn, ← evalPoly_invLinCoeffs] at hl1
  rw [abs_of_nonneg hB2_nn, ← evalPoly_invLinCoeffs] at hl2
  have hsq : (trialProfileValue j : ℝ) ^ 2 =
      (441 / 40000) / (A1 + B1 * u) ^ 2 +
      (32041 / 40000) / (A2 + B2 * u) ^ 2 +
      (-(3759 / 362780000)) / (A1 + B1 * u) +
      (3409413 / 18139000) / (A2 + B2 * u) := by
    have h1 : A1 + B1 * u = 1 + (tc + wh * u) / 100 := by dsimp [A1, B1]; ring
    have h2 : A2 + B2 * u = 1 + (907 / 5) * (tc + wh * u) := by dsimp [A2, B2]; ring
    rw [h1, h2, ← trialProfile_midpoint j, trialProfile_sq_eq _ htj_nn,
      trialCellMidpoint_affine (jc := jc) hW j]
    ring
  have hpoly : evalPoly (profSqPoly jc W D) u =
      (441 / 40000) * evalPoly (invLinSqCoeffs A1 B1 D) u +
      (32041 / 40000) * evalPoly (invLinSqCoeffs A2 B2 D) u +
      (-(3759 / 362780000)) * evalPoly (invLinCoeffs A1 B1 D) u +
      (3409413 / 18139000) * evalPoly (invLinCoeffs A2 B2 D) u := by
    unfold profSqPoly
    dsimp only
    simp only [evalPoly_polyAdd, evalPoly_polyScale]
    ring
  rw [hsq, hpoly]
  have hdiff : ((441 / 40000) / (A1 + B1 * u) ^ 2 + (32041 / 40000) / (A2 + B2 * u) ^ 2 +
      (-(3759 / 362780000)) / (A1 + B1 * u) + (3409413 / 18139000) / (A2 + B2 * u)) -
      ((441 / 40000) * evalPoly (invLinSqCoeffs A1 B1 D) u +
       (32041 / 40000) * evalPoly (invLinSqCoeffs A2 B2 D) u +
       (-(3759 / 362780000)) * evalPoly (invLinCoeffs A1 B1 D) u +
       (3409413 / 18139000) * evalPoly (invLinCoeffs A2 B2 D) u) =
      ((441 / 40000) * (1 / (A1 + B1 * u) ^ 2 - evalPoly (invLinSqCoeffs A1 B1 D) u) +
       (32041 / 40000) * (1 / (A2 + B2 * u) ^ 2 - evalPoly (invLinSqCoeffs A2 B2 D) u)) +
      ((-(3759 / 362780000)) * (1 / (A1 + B1 * u) - evalPoly (invLinCoeffs A1 B1 D) u) +
       (3409413 / 18139000) * (1 / (A2 + B2 * u) - evalPoly (invLinCoeffs A2 B2 D) u)) := by ring
  rw [hdiff]
  have ht1 : |(441 / 40000) * (1 / (A1 + B1 * u) ^ 2 - evalPoly (invLinSqCoeffs A1 B1 D) u)| ≤
      (441 / 40000) * ((((D + 1 : ℕ) : ℝ) - (D : ℝ) * (B1 / A1)) * (B1 / A1) ^ D / (A1 ^ 2 * (1 - B1 / A1) ^ 2)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 441 / 40000)]
    exact mul_le_mul_of_nonneg_left hs1 (by norm_num)
  have ht2 : |(32041 / 40000) * (1 / (A2 + B2 * u) ^ 2 - evalPoly (invLinSqCoeffs A2 B2 D) u)| ≤
      (32041 / 40000) * ((((D + 1 : ℕ) : ℝ) - (D : ℝ) * (B2 / A2)) * (B2 / A2) ^ D / (A2 ^ 2 * (1 - B2 / A2) ^ 2)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32041 / 40000)]
    exact mul_le_mul_of_nonneg_left hs2 (by norm_num)
  have ht3 : |(-(3759 / 362780000)) * (1 / (A1 + B1 * u) - evalPoly (invLinCoeffs A1 B1 D) u)| ≤
      (3759 / 362780000) * ((B1 / A1) ^ D / (A1 * (1 - B1 / A1))) := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3759 / 362780000)]
    exact mul_le_mul_of_nonneg_left hl1 (by norm_num)
  have ht4 : |(3409413 / 18139000) * (1 / (A2 + B2 * u) - evalPoly (invLinCoeffs A2 B2 D) u)| ≤
      (3409413 / 18139000) * ((B2 / A2) ^ D / (A2 * (1 - B2 / A2))) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3409413 / 18139000)]
    exact mul_le_mul_of_nonneg_left hl2 (by norm_num)
  have htri : |((441 / 40000) * (1 / (A1 + B1 * u) ^ 2 - evalPoly (invLinSqCoeffs A1 B1 D) u) +
      (32041 / 40000) * (1 / (A2 + B2 * u) ^ 2 - evalPoly (invLinSqCoeffs A2 B2 D) u)) +
      ((-(3759 / 362780000)) * (1 / (A1 + B1 * u) - evalPoly (invLinCoeffs A1 B1 D) u) +
       (3409413 / 18139000) * (1 / (A2 + B2 * u) - evalPoly (invLinCoeffs A2 B2 D) u))| ≤
      |(441 / 40000) * (1 / (A1 + B1 * u) ^ 2 - evalPoly (invLinSqCoeffs A1 B1 D) u)| +
      |(32041 / 40000) * (1 / (A2 + B2 * u) ^ 2 - evalPoly (invLinSqCoeffs A2 B2 D) u)| +
      |(-(3759 / 362780000)) * (1 / (A1 + B1 * u) - evalPoly (invLinCoeffs A1 B1 D) u)| +
      |(3409413 / 18139000) * (1 / (A2 + B2 * u) - evalPoly (invLinCoeffs A2 B2 D) u)| := by
    have hA := abs_add_le
      ((441 / 40000) * (1 / (A1 + B1 * u) ^ 2 - evalPoly (invLinSqCoeffs A1 B1 D) u) +
       (32041 / 40000) * (1 / (A2 + B2 * u) ^ 2 - evalPoly (invLinSqCoeffs A2 B2 D) u))
      ((-(3759 / 362780000)) * (1 / (A1 + B1 * u) - evalPoly (invLinCoeffs A1 B1 D) u) +
       (3409413 / 18139000) * (1 / (A2 + B2 * u) - evalPoly (invLinCoeffs A2 B2 D) u))
    have hB := abs_add_le
      ((441 / 40000) * (1 / (A1 + B1 * u) ^ 2 - evalPoly (invLinSqCoeffs A1 B1 D) u))
      ((32041 / 40000) * (1 / (A2 + B2 * u) ^ 2 - evalPoly (invLinSqCoeffs A2 B2 D) u))
    have hC := abs_add_le
      ((-(3759 / 362780000)) * (1 / (A1 + B1 * u) - evalPoly (invLinCoeffs A1 B1 D) u))
      ((3409413 / 18139000) * (1 / (A2 + B2 * u) - evalPoly (invLinCoeffs A2 B2 D) u))
    linarith only [hA, hB, hC]
  unfold profSqPolyErr
  dsimp only
  linarith only [htri, ht1, ht2, ht3, ht4]

/-- Polynomial approximation of `rhoBar C j` on `[C, 2*C)` via `rhoBar_one_two_midpoint_bound` +
`one_sub_log_taylor_bound`. -/
theorem rhoBar_one_two_poly_approx {C a b jc W D : ℕ} (hC : 0 < C) (hW : 0 < W) (hD : 1 ≤ D)
    (haC : C ≤ a) (hb2C : b ≤ 2 * C) (hWjc : (W : ℝ) < (jc : ℝ) + 1 / 2)
    {j : ℕ} (hj : j ∈ Finset.Ico a b) (hdist : |(j : ℝ) - (jc : ℝ)| ≤ (W : ℝ)) :
    |rhoBar C j - evalPoly (oneSubLogCoeffs (((jc : ℝ) + 1 / 2) / (C : ℝ)) ((W : ℝ) / (C : ℝ)) D)
        (((j : ℝ) - (jc : ℝ)) / (W : ℝ))| ≤
      1 / (4 * (a : ℝ) ^ 2) +
      ((W : ℝ) / ((jc : ℝ) + 1 / 2)) ^ D / ((D : ℝ) * (1 - (W : ℝ) / ((jc : ℝ) + 1 / 2))) := by
  rw [Finset.mem_Ico] at hj
  have hWr : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  have hCr : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast lt_of_lt_of_le hC haC
  have hj_ge_a : (a : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj.1
  set A : ℝ := ((jc : ℝ) + 1 / 2) / (C : ℝ)
  set B : ℝ := (W : ℝ) / (C : ℝ)
  set u : ℝ := ((j : ℝ) - (jc : ℝ)) / (W : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hB_lt : |B| < A := by
    rw [abs_of_nonneg hB_nn]
    exact div_lt_div_of_pos_right hWjc hCr
  have hu : |u| ≤ 1 := by
    dsimp [u]; rw [abs_div, abs_of_pos hWr, div_le_one hWr]; exact hdist
  have hmid := rhoBar_one_two_midpoint_bound hC (le_trans haC hj.1) (by omega)
  have hmid_a : 1 / (4 * (j : ℝ) ^ 2) ≤ 1 / (4 * (a : ℝ) ^ 2) := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    nlinarith only [ha_pos, hj_ge_a]
  have hlog := one_sub_log_AB_bound hA hB_lt hu hD
  rw [abs_of_nonneg hB_nn, ← evalPoly_oneSubLogCoeffs A B u hD] at hlog
  have harg : A + B * u = ((j : ℝ) + 1 / 2) / (C : ℝ) := by
    dsimp [A, B, u]; field_simp [hCr.ne', hWr.ne']; ring
  have hrat : B / A = (W : ℝ) / ((jc : ℝ) + 1 / 2) := by
    dsimp [A, B]
    have hjc_pos : (0 : ℝ) < (jc : ℝ) + 1 / 2 := by positivity
    field_simp [hCr.ne', hjc_pos.ne']
  rw [harg, hrat] at hlog
  have htri : rhoBar C j - evalPoly (oneSubLogCoeffs A B D) u =
      (rhoBar C j - (1 - Real.log (((j : ℝ) + 1 / 2) / (C : ℝ)))) +
      ((1 - Real.log (((j : ℝ) + 1 / 2) / (C : ℝ))) - evalPoly (oneSubLogCoeffs A B D) u) := by ring
  rw [htri]
  exact (abs_add_le _ _).trans (add_le_add (hmid.trans hmid_a) hlog)

/-- Polynomial approximation of `rhoBarLo C j` on `[2*C, b)` when `Real.log (b / C) ≤ 1`. -/
theorem rhoBarLo_ge_2C_poly_approx {C a b jc W D : ℕ} (hC : 0 < C) (hW : 0 < W) (hD : 1 ≤ D)
    (ha2C : 2 * C ≤ a) (hlog_le : Real.log ((b : ℝ) / (C : ℝ)) ≤ 1)
    (hWjc : (W : ℝ) < (jc : ℝ) + 1)
    {j : ℕ} (hj : j ∈ Finset.Ico a b) (hdist : |(j : ℝ) - (jc : ℝ)| ≤ (W : ℝ)) :
    |rhoBarLo C j - evalPoly (oneSubLogCoeffs (((jc : ℝ) + 1) / (C : ℝ)) ((W : ℝ) / (C : ℝ)) D)
        (((j : ℝ) - (jc : ℝ)) / (W : ℝ))| ≤
      ((W : ℝ) / ((jc : ℝ) + 1)) ^ D / ((D : ℝ) * (1 - (W : ℝ) / ((jc : ℝ) + 1))) := by
  rw [Finset.mem_Ico] at hj
  have hWr : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  have hCr : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  have hnotlt : ¬ (j < 2 * C) := by omega
  have hj1_le : (((j + 1 : ℕ) : ℝ) / (C : ℝ)) ≤ (b : ℝ) / (C : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hCr.le
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) / (C : ℝ) := by positivity
  have hpos : 0 ≤ 1 - Real.log (((j + 1 : ℕ) : ℝ) / (C : ℝ)) := by
    have := (Real.log_le_log hj1_pos hj1_le).trans hlog_le
    linarith only [this]
  have hrb : rhoBarLo C j = 1 - Real.log (((j + 1 : ℕ) : ℝ) / (C : ℝ)) := by
    unfold rhoBarLo
    simp only [hnotlt, ↓reduceIte, max_eq_right hpos]
  rw [hrb]
  set A : ℝ := ((jc : ℝ) + 1) / (C : ℝ)
  set B : ℝ := (W : ℝ) / (C : ℝ)
  set u : ℝ := ((j : ℝ) - (jc : ℝ)) / (W : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hB_lt : |B| < A := by
    rw [abs_of_nonneg hB_nn]
    exact div_lt_div_of_pos_right hWjc hCr
  have hu : |u| ≤ 1 := by
    dsimp [u]; rw [abs_div, abs_of_pos hWr, div_le_one hWr]; exact hdist
  have hlog := one_sub_log_AB_bound hA hB_lt hu hD
  rw [abs_of_nonneg hB_nn, ← evalPoly_oneSubLogCoeffs A B u hD] at hlog
  have harg : A + B * u = ((j + 1 : ℕ) : ℝ) / (C : ℝ) := by
    dsimp [A, B, u]; push_cast; field_simp [hCr.ne', hWr.ne']; ring
  have hrat : B / A = (W : ℝ) / ((jc : ℝ) + 1) := by
    dsimp [A, B]
    have hjc_pos : (0 : ℝ) < (jc : ℝ) + 1 := by positivity
    field_simp [hCr.ne', hjc_pos.ne']
  rwa [harg, hrat] at hlog

/-- Lift `e = 0` block moments `∑ f j * u^k` to `∑ f j * (trialCellMidpoint j)^e * u^n`
via exact binomial expansion of `(t_c + (W * h) * u)^e`. -/
def liftMidpointMomentBox (jc W e n : ℕ) (moms0 : List IBox) : IBox :=
  let tcBox := IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)
  let whBox := IBox.ofRat ((W : ℤ) * 2742997) 258046918656
  (List.range (e + 1)).foldl (fun acc k =>
    let binom := IBox.ofInt (Nat.choose e k : ℤ)
    let tcPow := (List.range (e - k)).foldl (fun p _ => p.mulFast tcBox) (IBox.ofInt 1)
    let whPow := (List.range k).foldl (fun p _ => p.mulFast whBox) (IBox.ofInt 1)
    let mk := moms0.getD (n + k) (IBox.ofInt 0)
    acc.add (((binom.mulFast tcPow).mulFast whPow).mulFast mk)) (IBox.ofInt 0)

private lemma mem_powFold {x : ℝ} {b : IBox} (hb : b.mem x) :
    ∀ k : ℕ, ((List.range k).foldl (fun p _ => p.mulFast b) (IBox.ofInt 1)).mem (x ^ k)
  | 0 => by simpa only [List.range_zero, List.foldl_nil, pow_zero, Int.cast_one] using IBox.mem_ofInt 1
  | k + 1 => by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pow_succ]
      exact IBox.mem_mulFast (mem_powFold hb k) hb

theorem mem_liftMidpointMomentBox {a b jc W e n : ℕ} (hW : 0 < W)
    (f : ℕ → ℝ) (moms0 : List IBox) (hlen : n + e < moms0.length)
    (hmoms0 : ∀ k (hk : k < moms0.length),
      (moms0[k]'hk).mem (∑ j ∈ Finset.Ico a b, f j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ k)) :
    (liftMidpointMomentBox jc W e n moms0).mem
      (∑ j ∈ Finset.Ico a b,
        f j * (trialCellMidpoint j : ℝ) ^ e * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n) := by
  set tc : ℝ := (trialCellMidpoint jc : ℝ)
  set wh : ℝ := (W : ℝ) * (trialMesh : ℝ)
  have htc_mem : (IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mem tc := by
    have h1 := IBox.mem_ofRat ((2 * (jc : ℤ) + 1) * 2742997) (by decide : (0 : ℤ) < 2 * 258046918656)
    have heq : (((2 * (jc : ℤ) + 1) * 2742997 : ℤ) : ℝ) / ((2 * 258046918656 : ℤ) : ℝ) = tc := by
      dsimp [tc, trialCellMidpoint, trialMesh]; push_cast; ring
    rwa [heq] at h1
  have hwh_mem : (IBox.ofRat ((W : ℤ) * 2742997) 258046918656).mem wh := by
    have h1 := IBox.mem_ofRat ((W : ℤ) * 2742997) (by decide : (0 : ℤ) < 258046918656)
    have heq : (((W : ℤ) * 2742997 : ℤ) : ℝ) / ((258046918656 : ℤ) : ℝ) = wh := by
      dsimp [wh, trialMesh]; push_cast; ring
    rwa [heq] at h1
  have hsum_eq :
      ∑ j ∈ Finset.Ico a b, f j * (trialCellMidpoint j : ℝ) ^ e * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n =
      ∑ k ∈ Finset.range (e + 1),
        (Nat.choose e k : ℝ) * tc ^ (e - k) * wh ^ k *
          (∑ j ∈ Finset.Ico a b, f j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ (n + k)) := by
    have hterm : ∀ j ∈ Finset.Ico a b,
        f j * (trialCellMidpoint j : ℝ) ^ e * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n =
        ∑ k ∈ Finset.range (e + 1),
          (Nat.choose e k : ℝ) * tc ^ (e - k) * wh ^ k *
            (f j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ (n + k)) := by
      intro j _
      rw [trialCellMidpoint_affine (jc := jc) hW j]
      dsimp [tc, wh]
      rw [add_comm, add_pow]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [mul_pow]
      conv_rhs => rw [pow_add]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.mul_sum]
  rw [hsum_eq]
  unfold liftMidpointMomentBox
  dsimp only
  have hfold : ∀ m : ℕ, m ≤ e + 1 →
      ((List.range m).foldl (fun acc k =>
        let binom := IBox.ofInt (Nat.choose e k : ℤ)
        let tcPow := (List.range (e - k)).foldl (fun p _ => p.mulFast (IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656))) (IBox.ofInt 1)
        let whPow := (List.range k).foldl (fun p _ => p.mulFast (IBox.ofRat ((W : ℤ) * 2742997) 258046918656)) (IBox.ofInt 1)
        let mk := moms0.getD (n + k) (IBox.ofInt 0)
        acc.add (((binom.mulFast tcPow).mulFast whPow).mulFast mk)) (IBox.ofInt 0)).mem
      (∑ k ∈ Finset.range m,
        (Nat.choose e k : ℝ) * tc ^ (e - k) * wh ^ k *
          (∑ j ∈ Finset.Ico a b, f j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ (n + k))) := by
    intro m
    induction m with
    | zero =>
        intro _
        simpa only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty, Int.cast_zero] using
          IBox.mem_ofInt 0
    | succ m ihm =>
        intro hm
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
        refine IBox.mem_add (ihm (by omega)) ?_
        have hbn : (IBox.ofInt (Nat.choose e m : ℤ)).mem (Nat.choose e m : ℝ) := by
          simpa only [Int.cast_natCast] using IBox.mem_ofInt (Nat.choose e m : ℤ)
        have htp := mem_powFold htc_mem (e - m)
        have hwp := mem_powFold hwh_mem m
        have hlt : n + m < moms0.length := by omega
        have hmk : (moms0.getD (n + m) (IBox.ofInt 0)).mem
            (∑ j ∈ Finset.Ico a b, f j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ (n + m)) := by
          rw [List.getD_eq_getElem _ _ hlt]
          exact hmoms0 (n + m) hlt
        exact IBox.mem_mulFast (IBox.mem_mulFast (IBox.mem_mulFast hbn htp) hwp) hmk
  exact hfold (e + 1) le_rfl

/-- Exact integer kernel coefficient `shellKernelCoeff s a q` appearing in `trialShellKernel_eq_prefix`. -/
def shellKernelCoeff (s : Fin 11) (a q : ℕ) : ℤ :=
  ∑ s' : Fin 11, ∑ d : Fin 7,
    if a ≤ d.val then
      trialCoefficientInteger s' d * (Nat.choose d.val a : ℤ) *
        ((fiberSplit (trialAngularList s')).map (fun p =>
          if sigIndex p.2 = s ∧ d.val - a + p.1 = q then (1 : ℤ) else 0)).sum
    else 0

/-- Marginal prefix sum `∑_{jX < N} margWeight C_sh jX * (trialCellMidpoint jX)^q`. -/
noncomputable def margPref (C_sh q N : ℕ) : ℝ :=
  ∑ jX ∈ Finset.range N, margWeight C_sh jX * (trialCellMidpoint jX : ℝ) ^ q

private lemma fiberSplit_trial_fst_le_6 (s' : Fin 11) :
    ∀ p ∈ fiberSplit (trialAngularList s'), p.1 ≤ 6 := by
  fin_cases s' <;> decide

/-- Exact algebraic identity rewriting `trialShellKernel` in terms of `radialU r - h/2`
and the 13 marginal prefix sums `margPref C_sh q (B_sh - r) - margPref C_sh q (A_sh - r)`. -/
theorem trialShellKernel_eq_prefix {C_sh A_sh B_sh : ℕ} (hAB : A_sh ≤ B_sh) (hB : B_sh ≤ 98264)
    (s : Fin 11) (r : ℕ) :
    trialShellKernel C_sh A_sh B_sh s r =
      ∑ a ∈ Finset.range 7, (radialU r - (trialMesh : ℝ) / 2) ^ a *
        ∑ q ∈ Finset.range 13, (shellKernelCoeff s a q : ℝ) *
          (margPref C_sh q (B_sh - r) - margPref C_sh q (A_sh - r)) := by
  have hIco_pref : ∀ q : ℕ,
      margPref C_sh q (B_sh - r) - margPref C_sh q (A_sh - r) =
      ∑ jX ∈ Finset.Ico (A_sh - r) (B_sh - r),
        margWeight C_sh jX * (trialCellMidpoint jX : ℝ) ^ q := by
    intro q
    unfold margPref
    have hle : A_sh - r ≤ B_sh - r := Nat.sub_le_sub_right hAB r
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le (A_sh - r)) hle]
    ring
  have hdom : trialShellKernel C_sh A_sh B_sh s r =
      ∑ jX ∈ Finset.Ico (A_sh - r) (B_sh - r),
        margWeight C_sh jX *
          ∑ s' : Fin 11,
            trialRadialIntVal s' (r + jX) *
              ((fiberSplit (trialAngularList s')).map (fun p =>
                if sigIndex p.2 = s then (trialCellMidpoint jX : ℝ) ^ p.1 else 0)).sum := by
    unfold trialShellKernel
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext jX
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hdom]
  have hrad_shift : ∀ jX : ℕ,
      radialU (r + jX) = (radialU r - (trialMesh : ℝ) / 2) + (trialCellMidpoint jX : ℝ) := by
    intro jX
    unfold radialU trialCellMidpoint
    push_cast; ring
  have hinner : ∀ jX : ℕ,
      (∑ s' : Fin 11,
        trialRadialIntVal s' (r + jX) *
          ((fiberSplit (trialAngularList s')).map (fun p =>
            if sigIndex p.2 = s then (trialCellMidpoint jX : ℝ) ^ p.1 else 0)).sum) =
      ∑ a ∈ Finset.range 7, (radialU r - (trialMesh : ℝ) / 2) ^ a *
        ∑ q ∈ Finset.range 13, (shellKernelCoeff s a q : ℝ) * (trialCellMidpoint jX : ℝ) ^ q := by
    intro jX
    set x : ℝ := radialU r - (trialMesh : ℝ) / 2
    set t : ℝ := (trialCellMidpoint jX : ℝ)
    have hcoeff_expand : ∀ a ∈ Finset.range 7,
        ∑ q ∈ Finset.range 13, (shellKernelCoeff s a q : ℝ) * t ^ q =
        ∑ s' : Fin 11, ∑ d : Fin 7,
          if a ≤ d.val then
            (trialCoefficientInteger s' d : ℝ) * (Nat.choose d.val a : ℝ) *
              ((fiberSplit (trialAngularList s')).map (fun p =>
                if sigIndex p.2 = s then t ^ (d.val - a + p.1) else 0)).sum
          else 0 := by
      intro a ha
      rw [Finset.mem_range] at ha
      have h1 : ∀ q ∈ Finset.range 13,
          (shellKernelCoeff s a q : ℝ) * t ^ q =
          ∑ s' : Fin 11, ∑ d : Fin 7,
            if a ≤ d.val then
              (trialCoefficientInteger s' d : ℝ) * (Nat.choose d.val a : ℝ) *
                ((fiberSplit (trialAngularList s')).map (fun p =>
                  if sigIndex p.2 = s ∧ d.val - a + p.1 = q then t ^ q else 0)).sum
            else 0 := by
        intro q _
        unfold shellKernelCoeff
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun s' _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun d _ => ?_)
        split_ifs
        · rw [mul_assoc]
          congr 1
          induction (fiberSplit (trialAngularList s')) with
          | nil => simp
          | cons p ps ih =>
              simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, ih]
              congr 1
              split_ifs <;> simp
        · simp
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun s' _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      split_ifs with had
      · rw [← Finset.mul_sum]
        congr 1
        have hlist_q : ∀ L : List (ℕ × List ℕ),
            (∀ p ∈ L, p.1 ≤ 6) →
            ∑ q ∈ Finset.range 13, (L.map (fun p =>
              if sigIndex p.2 = s ∧ d.val - a + p.1 = q then t ^ q else 0)).sum =
            (L.map (fun p => if sigIndex p.2 = s then t ^ (d.val - a + p.1) else 0)).sum := by
          intro L hL
          induction L with
          | nil => simp
          | cons p ps ih =>
              simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
              rw [ih (fun x hx => hL x (by simp [hx]))]
              congr 1
              by_cases hs : sigIndex p.2 = s
              · have hp6 : p.1 ≤ 6 := hL p (by simp)
                have hqmem : d.val - a + p.1 ∈ Finset.range 13 := by
                  rw [Finset.mem_range]; omega
                rw [Finset.sum_eq_single (d.val - a + p.1)]
                · simp [hs]
                · intro q _ hne; simp [hs, hne.symm]
                · intro hnot; exact absurd hqmem hnot
              · simp [hs]
        exact hlist_q _ (fiberSplit_trial_fst_le_6 s')
      · simp
    symm
    rw [Finset.sum_congr rfl (fun a ha => by rw [hcoeff_expand a ha])]
    have hmul_in : ∀ a ∈ Finset.range 7,
        x ^ a * (∑ s' : Fin 11, ∑ d : Fin 7,
          if a ≤ d.val then
            (trialCoefficientInteger s' d : ℝ) * (Nat.choose d.val a : ℝ) *
              ((fiberSplit (trialAngularList s')).map (fun p =>
                if sigIndex p.2 = s then t ^ (d.val - a + p.1) else 0)).sum
          else 0) =
        ∑ s' : Fin 11, ∑ d : Fin 7,
          if a ≤ d.val then
            (trialCoefficientInteger s' d : ℝ) *
              ((Nat.choose d.val a : ℝ) * x ^ a * t ^ (d.val - a)) *
              ((fiberSplit (trialAngularList s')).map (fun p =>
                if sigIndex p.2 = s then t ^ p.1 else 0)).sum
          else 0 := by
      intro a _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s' _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      split_ifs
      · have hpull : ((fiberSplit (trialAngularList s')).map (fun p =>
            if sigIndex p.2 = s then t ^ (d.val - a + p.1) else 0)).sum =
            t ^ (d.val - a) * ((fiberSplit (trialAngularList s')).map (fun p =>
              if sigIndex p.2 = s then t ^ p.1 else 0)).sum := by
          induction (fiberSplit (trialAngularList s')) with
          | nil => simp
          | cons p ps ih =>
              simp only [List.map_cons, List.sum_cons, ih, mul_add]
              congr 1
              split_ifs
              · rw [pow_add]
              · simp
        rw [hpull]; ring
      · simp
    rw [Finset.sum_congr rfl hmul_in, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s' _ => ?_)
    rw [Finset.sum_comm]
    unfold trialRadialIntVal
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [hrad_shift jX]
    dsimp [x, t]
    have hbin : (x + t) ^ d.val =
        ∑ a ∈ Finset.range 7,
          if a ≤ d.val then (Nat.choose d.val a : ℝ) * x ^ a * t ^ (d.val - a) else 0 := by
      rw [add_pow]
      have hsub : Finset.range (d.val + 1) ⊆ Finset.range 7 :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [Finset.mem_range] at ha
        have hle : a ≤ d.val := by omega
        simp only [hle, ↓reduceIte]; ring
      · intro a _ ha
        rw [Finset.mem_range] at ha
        have hnot : ¬ (a ≤ d.val) := by omega
        simp [hnot]
    rw [hbin, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    split_ifs <;> ring
  have hfinal :
      ∑ jX ∈ Finset.Ico (A_sh - r) (B_sh - r),
        margWeight C_sh jX *
          (∑ a ∈ Finset.range 7, (radialU r - (trialMesh : ℝ) / 2) ^ a *
            ∑ q ∈ Finset.range 13, (shellKernelCoeff s a q : ℝ) * (trialCellMidpoint jX : ℝ) ^ q) =
      ∑ a ∈ Finset.range 7, (radialU r - (trialMesh : ℝ) / 2) ^ a *
        ∑ q ∈ Finset.range 13, (shellKernelCoeff s a q : ℝ) *
          (∑ jX ∈ Finset.Ico (A_sh - r) (B_sh - r),
            margWeight C_sh jX * (trialCellMidpoint jX : ℝ) ^ q) := by
    have h1 : ∀ jX ∈ Finset.Ico (A_sh - r) (B_sh - r),
        margWeight C_sh jX *
          (∑ a ∈ Finset.range 7, (radialU r - (trialMesh : ℝ) / 2) ^ a *
            ∑ q ∈ Finset.range 13, (shellKernelCoeff s a q : ℝ) * (trialCellMidpoint jX : ℝ) ^ q) =
        ∑ a ∈ Finset.range 7, (radialU r - (trialMesh : ℝ) / 2) ^ a *
          ∑ q ∈ Finset.range 13, (shellKernelCoeff s a q : ℝ) *
            (margWeight C_sh jX * (trialCellMidpoint jX : ℝ) ^ q) := by
      intro jX _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← mul_assoc, mul_comm (margWeight C_sh jX), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun q _ => by ring)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun jX _ => by rw [hinner jX]), hfinal]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  congr 1
  refine Finset.sum_congr rfl (fun q _ => by rw [hIco_pref q])

/-- Explicit Faulhaber polynomial coefficients for `∑_{t < m} t^k` (`k = 0..10`). -/
noncomputable def faulhaberPoly : ℕ → List ℝ
  | 0 => [0, 1]
  | 1 => [0, -1/2, 1/2]
  | 2 => [0, 1/6, -1/2, 1/3]
  | 3 => [0, 0, 1/4, -1/2, 1/4]
  | 4 => [0, -1/30, 0, 1/3, -1/2, 1/5]
  | 5 => [0, 0, -1/12, 0, 5/12, -1/2, 1/6]
  | 6 => [0, 1/42, 0, -1/6, 0, 1/2, -1/2, 1/7]
  | 7 => [0, 0, 1/12, 0, -7/24, 0, 7/12, -1/2, 1/8]
  | 8 => [0, -1/30, 0, 2/9, 0, -7/15, 0, 2/3, -1/2, 1/9]
  | 9 => [0, 0, -3/20, 0, 1/2, 0, -7/10, 0, 3/4, -1/2, 1/10]
  | 10 => [0, 5/66, 0, -1/2, 0, 1, 0, -1, 0, 5/6, -1/2, 1/11]
  | _ => []

theorem sum_range_pow_eq_faulhaber {k : ℕ} (hk : k ≤ 10) (m : ℕ) :
    ∑ t ∈ Finset.range m, (t : ℝ) ^ k = evalPoly (faulhaberPoly k) (m : ℝ) := by
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · induction m with
    | zero => simp [evalPoly, faulhaberPoly]
    | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        simp [evalPoly, faulhaberPoly]
        try ring

/-- Prefix-sum polynomial approximation from a degree-`≤ 10` summand approximation on `[N₀, N₁)`. -/
theorem prefix_sum_poly_approx {N₀ N₁ W : ℕ} (hW : 0 < W)
    (g : ℕ → ℝ) (cs : List ℝ) (hlen : cs.length ≤ 11) {err : ℝ}
    (happrox : ∀ t ∈ Finset.range (N₁ - N₀),
      |g (N₀ + t) - evalPoly cs ((t : ℝ) / (W : ℝ))| ≤ err)
    {N : ℕ} (hN0 : N₀ ≤ N) (hN1 : N ≤ N₁) :
    |(∑ j ∈ Finset.range N, g j) -
      ((∑ j ∈ Finset.range N₀, g j) +
        ∑ k : Fin cs.length,
          ((cs[k.val]'k.isLt) / (W : ℝ) ^ k.val) *
            evalPoly (faulhaberPoly k.val) ((N - N₀ : ℕ) : ℝ))| ≤
      ((N - N₀ : ℕ) : ℝ) * err := by
  have hsplit : (∑ j ∈ Finset.range N, g j) - (∑ j ∈ Finset.range N₀, g j) =
      ∑ t ∈ Finset.range (N - N₀), g (N₀ + t) := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le N₀) hN0, add_sub_cancel_left]
    refine Finset.sum_bij (fun j _ => j - N₀) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Ico] at hj₁ hj₂; omega
    · intro t ht; rw [Finset.mem_range] at ht
      exact ⟨N₀ + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Ico] at hj; congr 1; omega
  have hpoly_sum : ∑ t ∈ Finset.range (N - N₀), evalPoly cs ((t : ℝ) / (W : ℝ)) =
      ∑ k : Fin cs.length,
        ((cs[k.val]'k.isLt) / (W : ℝ) ^ k.val) *
          evalPoly (faulhaberPoly k.val) ((N - N₀ : ℕ) : ℝ) := by
    have h1 : ∀ t ∈ Finset.range (N - N₀),
        evalPoly cs ((t : ℝ) / (W : ℝ)) =
        ∑ k : Fin cs.length, ((cs[k.val]'k.isLt) / (W : ℝ) ^ k.val) * (t : ℝ) ^ k.val := by
      intro t _
      rw [evalPoly_eq_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [div_pow]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.mul_sum, sum_range_pow_eq_faulhaber (by omega : k.val ≤ 10) (N - N₀)]
  have hrew : (∑ j ∈ Finset.range N, g j) -
      ((∑ j ∈ Finset.range N₀, g j) +
        ∑ k : Fin cs.length,
          ((cs[k.val]'k.isLt) / (W : ℝ) ^ k.val) *
            evalPoly (faulhaberPoly k.val) ((N - N₀ : ℕ) : ℝ)) =
      ∑ t ∈ Finset.range (N - N₀), (g (N₀ + t) - evalPoly cs ((t : ℝ) / (W : ℝ))) := by
    rw [← sub_sub, hsplit, ← hpoly_sum, Finset.sum_sub_distrib]
  rw [hrew]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ t ∈ Finset.range (N - N₀), |g (N₀ + t) - evalPoly cs ((t : ℝ) / (W : ℝ))|
      ≤ ∑ _t ∈ Finset.range (N - N₀), err :=
        Finset.sum_le_sum (fun t ht => happrox t (Finset.mem_range.mpr (by
          have := Finset.mem_range.mp ht; omega)))
    _ = ((N - N₀ : ℕ) : ℝ) * err := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Split `shellGenPolyN N_tr f e z` into a prefix `[0, N₀)` and tail `[N₀, N_tr)`. -/
lemma shellGenPolyN_split {N₀ N_tr : ℕ} (hle : N₀ ≤ N_tr) (f : ℕ → ℝ) (e : ℕ) (z : ℂ) :
    shellGenPolyN N_tr f e z =
      shellGenPolyN N₀ f e z +
      ∑ j ∈ Finset.Ico N₀ N_tr, ((f j * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) * z ^ j := by
  unfold shellGenPolyN genPoly
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le N₀) hle]

/-- Norm bound on the tail `[N₀, N_tr)` of `shellGenPolyN N_tr f e z` when `‖z‖ = exp(-σ)`. -/
lemma norm_shellGenPolyN_tail_le {N₀ N_tr : ℕ} (hle : N₀ ≤ N_tr)
    (f : ℕ → ℝ) (hf_nn : ∀ j, 0 ≤ f j) (e : ℕ) (σ : ℝ) (z : ℂ) (hz : ‖z‖ = Real.exp (-σ)) :
    ‖shellGenPolyN N_tr f e z - shellGenPolyN N₀ f e z‖ ≤
      ∑ j ∈ Finset.Ico N₀ N_tr, f j * (trialCellMidpoint j : ℝ) ^ e * Real.exp (-σ * (j : ℝ)) := by
  rw [shellGenPolyN_split hle, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hz, ← Real.exp_nat_mul]
  have hmid : 0 ≤ (trialCellMidpoint j : ℝ) := by unfold trialCellMidpoint; have := trialMesh_pos; push_cast; positivity
  rw [abs_of_nonneg (mul_nonneg (hf_nn j) (pow_nonneg hmid e))]
  have hmul : (j : ℝ) * -σ = -σ * (j : ℝ) := by ring
  rw [hmul]

/-- Insert `(c, B)` into an association list of sorted block tuples, summing multiplicities on collision. -/
def insertNatTuple (c : ℕ) (B : List ℕ) : List (ℕ × List ℕ) → List (ℕ × List ℕ)
  | [] => [(c, B)]
  | (c', B') :: tail =>
      if B' == B then (c' + c, B') :: tail else (c', B') :: insertNatTuple c B tail

/-- Merge duplicate sorted block tuples within a single `(ℕ × List ℕ)` list. -/
def mergeNatTuples : List (ℕ × List ℕ) → List (ℕ × List ℕ)
  | [] => []
  | (c, B) :: rest => insertNatTuple c (sortNatList B) (mergeNatTuples rest)

/-- Merged 39-dimensional tuple table for a signature pair `(s₁, s₂)`. -/
def pairTuples39 (s₁ s₂ : Fin 11) : List (ℕ × List ℕ) :=
  mergeNatTuples (expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂))

private lemma sum_insertNatTuple (Bval : List ℕ → ℂ) (c : ℕ) (B : List ℕ) :
    ∀ L : List (ℕ × List ℕ),
      ((insertNatTuple c B L).map (fun p => (p.1 : ℂ) * Bval p.2)).sum =
        (L.map (fun p => (p.1 : ℂ) * Bval p.2)).sum + (c : ℂ) * Bval B
  | [] => by simp [insertNatTuple]
  | (c', B') :: tail => by
      unfold insertNatTuple
      split_ifs with hbeq
      · have hB : B' = B := beq_iff_eq.mp hbeq
        subst hB
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        ring
      · simp only [List.map_cons, List.sum_cons]
        rw [sum_insertNatTuple Bval c B tail]
        ring

lemma sum_mergeNatTuples (Bval : List ℕ → ℂ)
    (hperm : ∀ A B : List ℕ, A.Perm B → Bval A = Bval B) :
    ∀ L : List (ℕ × List ℕ),
      ((mergeNatTuples L).map (fun p => (p.1 : ℂ) * Bval p.2)).sum =
        (L.map (fun p => (p.1 : ℂ) * Bval p.2)).sum
  | [] => rfl
  | (c, B) :: rest => by
      simp only [mergeNatTuples, List.map_cons, List.sum_cons]
      rw [sum_insertNatTuple, sum_mergeNatTuples Bval hperm rest,
        hperm _ _ (sortNatList_perm B)]
      ring

/-- Exact rewrite of the inner angular block sum for `(s₁, s₂)` using `pairTuples39 s₁ s₂`. -/
theorem expandSignature39_eq_pairTuples39 (N_tr : ℕ) (f : ℕ → ℝ) (s₁ s₂ : Fin 11) (z : ℂ) :
    ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
        (p.1 : ℂ) * blockGenPoly39 N_tr f p.2 z)).sum =
      ((pairTuples39 s₁ s₂).map (fun p =>
        (p.1 : ℂ) * blockGenPoly39 N_tr f p.2 z)).sum := by
  rw [expandSignature_eq_map_nat, List.map_map]
  have hfn : (fun p : ℕ × List ℕ => ((p.1 : ℝ) : ℂ) * blockGenPoly39 N_tr f p.2 z) =
      (fun p : ℕ × List ℕ => (p.1 : ℂ) * blockGenPoly39 N_tr f p.2 z) := by
    ext p; simp
  change ((expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)).map
      (fun p => ((p.1 : ℝ) : ℂ) * blockGenPoly39 N_tr f p.2 z)).sum = _
  rw [hfn]
  exact (sum_mergeNatTuples (fun B => blockGenPoly39 N_tr f B z)
    (fun _ _ h => blockGenPoly39_perm N_tr f h z) _).symm

/-- Symmetry of `jFreqTerm` for symmetric weight matrices `W s₁ s₂ r = W s₂ s₁ r`:
reduces the 121-pair sum to the 66 upper-triangular pairs `s₁ ≤ s₂`. -/
theorem jFreqTerm_eq_sym_sum (M : ℕ) (σ : ℝ) (N_tr : ℕ) (f : ℕ → ℝ)
    (W : Fin 11 → Fin 11 → ℕ → ℝ) (hW_sym : ∀ s₁ s₂ r, W s₁ s₂ r = W s₂ s₁ r) (m : ℕ) :
    jFreqTerm M σ N_tr f W m =
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        if s₁.val ≤ s₂.val then
          (if s₁ = s₂ then (1 : ℂ) else (2 : ℂ)) *
            jRadialDFT M σ N_tr W s₁ s₂ m *
            ((pairTuples39 s₁ s₂).map (fun p =>
              (p.1 : ℂ) * blockGenPoly39 N_tr f p.2
                (Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m))).sum
        else 0 := by
  set z : ℂ := Complex.exp (-(σ : ℂ)) * rootOfUnity M ^ m
  set T : Fin 11 → Fin 11 → ℂ := fun s₁ s₂ =>
    ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
      (p.1 : ℂ) * blockGenPoly39 N_tr f p.2 z)).sum
  have hT_sym : ∀ s₁ s₂ : Fin 11, T s₁ s₂ = T s₂ s₁ := by
    intro s₁ s₂
    dsimp [T]
    have hperm : (trialAngularList s₁ ++ trialAngularList s₂).Perm
        (trialAngularList s₂ ++ trialAngularList s₁) := List.perm_append_comm
    have hgen : ∀ r : ℕ,
        ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          p.1 * blockConv 39 (truncSeq N_tr f) p.2 r)).sum =
        ((expandSignature 39 (trialAngularList s₂ ++ trialAngularList s₁)).map (fun p =>
          p.1 * blockConv 39 (truncSeq N_tr f) p.2 r)).sum := by
      intro r
      have h1 := cellMoment_eq_sum_blockConv 39 (truncSeq N_tr f) (trialAngularList s₁ ++ trialAngularList s₂) r
      have h2 := cellMoment_eq_sum_blockConv 39 (truncSeq N_tr f) (trialAngularList s₂ ++ trialAngularList s₁) r
      have hms : ((trialAngularList s₁ ++ trialAngularList s₂ : List ℕ) : Multiset ℕ) =
          ((trialAngularList s₂ ++ trialAngularList s₁ : List ℕ) : Multiset ℕ) :=
        Multiset.coe_eq_coe.mpr hperm
      rw [← h1, ← h2, hms]
    have hL1 := blockGenPoly39_eq_genPoly_blockConv N_tr f
    have hsum1 : ∀ (L : List (ℝ × List ℕ)), (∀ p ∈ L, p.2.length ≤ 39) →
        (L.map (fun p => (p.1 : ℂ) * blockGenPoly39 N_tr f p.2 z)).sum =
        ∑ r ∈ Finset.range (39 * N_tr + 1),
          ((L.map (fun p => p.1 * blockConv 39 (truncSeq N_tr f) p.2 r)).sum : ℂ) * z ^ r := by
      intro L hL
      induction L with
      | nil => simp
      | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih (fun q hq => hL q (by simp [hq])), hL1 p.2 (hL p (by simp))]
          unfold genPoly
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          push_cast; ring
    rw [hsum1 _ (expandSignature_length_le 39 _), hsum1 _ (expandSignature_length_le 39 _)]
    refine Finset.sum_congr rfl (fun r _ => by rw [hgen r])
  have hR_sym : ∀ s₁ s₂ : Fin 11, jRadialDFT M σ N_tr W s₁ s₂ m = jRadialDFT M σ N_tr W s₂ s₁ m := by
    intro s₁ s₂
    unfold jRadialDFT
    refine Finset.sum_congr rfl (fun r _ => by rw [hW_sym s₁ s₂ r])
  set F : Fin 11 → Fin 11 → ℂ := fun s₁ s₂ => jRadialDFT M σ N_tr W s₁ s₂ m * T s₁ s₂
  have hF_sym : ∀ s₁ s₂ : Fin 11, F s₁ s₂ = F s₂ s₁ := fun s₁ s₂ => by
    dsimp [F]; rw [hR_sym s₁ s₂, hT_sym s₁ s₂]
  have hsplit : ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, F s₁ s₂ =
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        if s₁.val ≤ s₂.val then (if s₁ = s₂ then (1 : ℂ) else (2 : ℂ)) * F s₁ s₂ else 0 := by
    have hpart : ∀ s₁ s₂ : Fin 11,
        F s₁ s₂ = (if s₁.val < s₂.val then F s₁ s₂ else 0) +
          (if s₁ = s₂ then F s₁ s₂ else 0) +
          (if s₂.val < s₁.val then F s₁ s₂ else 0) := by
      intro s₁ s₂
      rcases lt_trichotomy s₁.val s₂.val with hlt | heq | hgt
      · have hne : s₁ ≠ s₂ := fun h => by subst h; omega
        have hng : ¬ s₂.val < s₁.val := by omega
        simp [hlt, hne, hng]
      · have heq' : s₁ = s₂ := Fin.ext heq
        subst heq'
        simp
      · have hne : s₁ ≠ s₂ := fun h => by subst h; omega
        have hnl : ¬ s₁.val < s₂.val := by omega
        simp [hnl, hne, hgt]
    have hlow : (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, if s₂.val < s₁.val then F s₁ s₂ else 0) =
        ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, if s₁.val < s₂.val then F s₁ s₂ else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₂ _ => ?_))
      split_ifs <;> simp [hF_sym]
    calc ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, F s₁ s₂
        = (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, if s₁.val < s₂.val then F s₁ s₂ else 0) +
          (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, if s₁ = s₂ then F s₁ s₂ else 0) +
          (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, if s₂.val < s₁.val then F s₁ s₂ else 0) := by
            conv_lhs => arg 2; ext s₁; arg 2; ext s₂; rw [hpart s₁ s₂]
            simp only [Finset.sum_add_distrib]
      _ = ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
            ((if s₁.val < s₂.val then (2 : ℂ) * F s₁ s₂ else 0) +
             (if s₁ = s₂ then F s₁ s₂ else 0)) := by
            rw [hlow]
            simp_rw [Finset.sum_add_distrib]
            have h2 : (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, if s₁.val < s₂.val then (2 : ℂ) * F s₁ s₂ else 0) =
                2 * (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, if s₁.val < s₂.val then F s₁ s₂ else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun s₁ _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun s₂ _ => by split_ifs <;> ring)
            rw [h2]; ring
      _ = ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
            if s₁.val ≤ s₂.val then (if s₁ = s₂ then (1 : ℂ) else (2 : ℂ)) * F s₁ s₂ else 0 := by
            refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₂ _ => ?_))
            rcases lt_trichotomy s₁.val s₂.val with hlt | heq | hgt
            · have hle : s₁.val ≤ s₂.val := hlt.le
              have hne : s₁ ≠ s₂ := fun h => by subst h; omega
              simp [hlt, hle, hne]
            · have heq' : s₁ = s₂ := Fin.ext heq
              subst heq'
              simp
            · have hnl : ¬ s₁.val < s₂.val := by omega
              have hnle : ¬ s₁.val ≤ s₂.val := by omega
              have hne : s₁ ≠ s₂ := fun h => by subst h; omega
              simp [hnl, hnle, hne]
  change ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, F s₁ s₂ = _
  rw [hsplit]
  refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₂ _ => ?_))
  split_ifs
  · dsimp [F, T]
    rw [expandSignature39_eq_pairTuples39 N_tr f s₁ s₂ z]
    ring
  · dsimp [F, T]
    rw [expandSignature39_eq_pairTuples39 N_tr f s₁ s₂ z]
    ring
  · rfl

end TrialJKernelEngine

end PrimeGap186
