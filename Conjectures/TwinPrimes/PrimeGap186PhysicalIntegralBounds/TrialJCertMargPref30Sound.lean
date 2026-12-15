import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertMargPref30Tail
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCapEngine

open scoped BigOperators
open Real

namespace PrimeGap186

section TrialJCertMargPref30Sound

/-! ### `PolyMem30` Structural Preservation Lemmas -/

lemma PolyMem30.nil : PolyMem30 [] [] :=
  ⟨rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩

lemma PolyMem30.cons {aB : IBox30} {a : ℝ} {psB : List IBox30} {ps : List ℝ}
    (ha : aB.mem a) (hps : PolyMem30 psB ps) :
    PolyMem30 (aB :: psB) (a :: ps) := by
  refine ⟨by simp [hps.1], fun i hi => ?_⟩
  cases i with
  | zero => exact ha
  | succ j => exact hps.2 j (by simpa using hi)

lemma PolyMem30.head {aB : IBox30} {a : ℝ} {psB : List IBox30} {ps : List ℝ}
    (h : PolyMem30 (aB :: psB) (a :: ps)) : aB.mem a :=
  h.2 0 (by simp)

lemma PolyMem30.tail {aB : IBox30} {a : ℝ} {psB : List IBox30} {ps : List ℝ}
    (h : PolyMem30 (aB :: psB) (a :: ps)) : PolyMem30 psB ps :=
  ⟨by simpa using h.1, fun i hi => h.2 (i + 1) (by simpa using hi)⟩

lemma PolyMem30.add : ∀ {psB qsB : List IBox30} {ps qs : List ℝ},
    PolyMem30 psB ps → PolyMem30 qsB qs → PolyMem30 (p30Add psB qsB) (polyAdd ps qs)
  | [], qsB, [], qs, _, hq => hq
  | aB :: psB, [], a :: ps, [], hp, _ => hp
  | aB :: psB, bB :: qsB, a :: ps, b :: qs, hp, hq =>
      PolyMem30.cons (IBox30.mem_add hp.head hq.head) (hp.tail.add hq.tail)
  | _ :: _, _, [], _, hp, _ => by exfalso; simpa using hp.1
  | [], _, _ :: _, _, hp, _ => by exfalso; simpa using hp.1
  | _, _ :: _, _, [], _, hq => by exfalso; simpa using hq.1
  | _, [], _, _ :: _, _, hq => by exfalso; simpa using hq.1

lemma PolyMem30.neg : ∀ {psB : List IBox30} {ps : List ℝ},
    PolyMem30 psB ps → PolyMem30 (psB.map IBox30.neg) (polyScale (-1) ps)
  | [], [], _ => PolyMem30.nil
  | aB :: psB, a :: ps, hp => by
      have ha : aB.neg.mem ((-1 : ℝ) * a) := by simpa using IBox30.mem_neg hp.head
      exact PolyMem30.cons ha hp.tail.neg
  | _ :: _, [], hp => by exfalso; simpa using hp.1
  | [], _ :: _, hp => by exfalso; simpa using hp.1

lemma PolyMem30.sub : ∀ {psB qsB : List IBox30} {ps qs : List ℝ},
    PolyMem30 psB ps → PolyMem30 qsB qs → PolyMem30 (p30Sub psB qsB) (polyAdd ps (polyScale (-1) qs))
  | [], qsB, [], qs, _, hq => by simpa [p30Sub, polyAdd] using hq.neg
  | aB :: psB, [], a :: ps, [], hp, _ => by simpa [p30Sub, polyAdd, polyScale] using hp
  | aB :: psB, bB :: qsB, a :: ps, b :: qs, hp, hq => by
      have hhd : (aB.sub bB).mem (a + (-1 : ℝ) * b) := by
        simpa [sub_eq_add_neg] using IBox30.mem_sub hp.head hq.head
      exact PolyMem30.cons hhd (hp.tail.sub hq.tail)
  | _ :: _, _, [], _, hp, _ => by exfalso; simpa using hp.1
  | [], _, _ :: _, _, hp, _ => by exfalso; simpa using hp.1
  | _, _ :: _, _, [], _, hq => by exfalso; simpa using hq.1
  | _, [], _, _ :: _, _, hq => by exfalso; simpa using hq.1

lemma PolyMem30.scale {cB : IBox30} {c : ℝ} (hc : cB.mem c) :
    ∀ {psB : List IBox30} {ps : List ℝ},
      PolyMem30 psB ps → PolyMem30 (p30Scale cB psB) (polyScale c ps)
  | [], [], _ => PolyMem30.nil
  | aB :: psB, a :: ps, hp =>
      PolyMem30.cons (IBox30.mem_mulFast hc hp.head) (hp.tail.scale hc)
  | _ :: _, [], hp => by exfalso; simpa using hp.1
  | [], _ :: _, hp => by exfalso; simpa using hp.1

lemma PolyMem30.mul : ∀ {psB qsB : List IBox30} {ps qs : List ℝ},
    PolyMem30 psB ps → PolyMem30 qsB qs → PolyMem30 (p30Mul psB qsB) (polyMul ps qs)
  | [], _, [], _, _, _ => PolyMem30.nil
  | aB :: psB, qsB, a :: ps, qs, hp, hq =>
      (hq.scale hp.head).add
        (PolyMem30.cons (by simpa only [Int.cast_zero] using IBox30.mem_ofInt 0) (hp.tail.mul hq))
  | _ :: _, _, [], _, hp, _ => by exfalso; simpa using hp.1
  | [], _, _ :: _, _, hp, _ => by exfalso; simpa using hp.1

lemma PolyMem30.take {psB : List IBox30} {ps : List ℝ} (hp : PolyMem30 psB ps) (D : ℕ) :
    PolyMem30 (psB.take D) (ps.take D) := by
  refine ⟨by simp [hp.1], fun i hi => ?_⟩
  have hiB : i < psB.length := lt_of_lt_of_le (by simpa using hi) (Nat.min_le_right _ _)
  simpa using hp.2 i hiB

lemma PolyMem30.toIBox : ∀ {psB : List IBox30} {ps : List ℝ},
    PolyMem30 psB ps → PolyMem (psB.map IBox30.toIBox) ps
  | [], [], _ => trivial
  | aB :: psB, a :: ps, hp => ⟨IBox30.mem_toIBox hp.head, hp.tail.toIBox⟩
  | _ :: _, [], hp => by exfalso; simpa using hp.1
  | [], _ :: _, hp => by exfalso; simpa using hp.1

lemma PolyMem30.abs_evalPoly_le {psB : List IBox30} {ps : List ℝ} (hp : PolyMem30 psB ps)
    {u : ℝ} (hu : |u| ≤ 1) :
    |evalPoly ps u| ≤ ((psB.map IBox30.absHi).sum : ℝ) / (iScale30 : ℝ) := by
  induction psB generalizing ps with
  | nil =>
      cases ps with
      | nil => simp [evalPoly]
      | cons _ _ => exfalso; simpa using hp.1
  | cons aB asB ih =>
      cases ps with
      | nil => exfalso; simpa using hp.1
      | cons a as =>
          simp only [evalPoly, List.map_cons, List.sum_cons]
          have h1 := IBox30.abs_le_absHi hp.head
          have h2 := ih hp.tail
          calc |a + u * evalPoly as u|
              ≤ |a| + |u * evalPoly as u| := abs_add_le _ _
            _ = |a| + |u| * |evalPoly as u| := by rw [abs_mul]
            _ ≤ (aB.absHi : ℝ) / (iScale30 : ℝ) + 1 * (((asB.map IBox30.absHi).sum : ℝ) / (iScale30 : ℝ)) := by
                exact add_le_add h1 (mul_le_mul hu h2 (abs_nonneg _) zero_le_one)
            _ = ((aB.absHi + (asB.map IBox30.absHi).sum : ℤ) : ℝ) / (iScale30 : ℝ) := by
                push_cast; ring

private lemma IBox30.mem_mk_zero {z : ℤ} (hz : 0 ≤ z) :
    (IBox30.mk 0 z).mem ((z : ℝ) / (iScale30 : ℝ)) :=
  ⟨by simp only [Int.cast_zero, zero_div]
      exact div_nonneg (by exact_mod_cast hz) (by exact_mod_cast iScale30_pos.le), le_rfl⟩

private lemma evalPoly_sub_take_eq (u : ℝ) : ∀ (D : ℕ) (ps : List ℝ),
    evalPoly ps u - evalPoly (ps.take D) u = u ^ D * evalPoly (ps.drop D) u
  | 0, ps => by simp [evalPoly]
  | d + 1, [] => by simp [evalPoly]
  | d + 1, a :: as => by
      simp only [List.take_succ_cons, List.drop_succ_cons, evalPoly, pow_succ']
      have h1 := evalPoly_sub_take_eq u d as
      linear_combination u * h1

lemma PolyMem30.abs_evalPoly_sub_take_le {psB : List IBox30} {ps : List ℝ} (hp : PolyMem30 psB ps)
    (D : ℕ) {u : ℝ} (hu : |u| ≤ 1) :
    |evalPoly ps u - evalPoly (ps.take D) u| ≤ (p30TruncErrHi psB D : ℝ) / (iScale30 : ℝ) := by
  have hdrop : PolyMem30 (psB.drop D) (ps.drop D) := by
    refine ⟨by simp [hp.1], fun i hi => ?_⟩
    have hi' : D + i < psB.length := by simp at hi; omega
    simpa using hp.2 (D + i) hi'
  rw [evalPoly_sub_take_eq u D ps, abs_mul, abs_pow]
  have huD : |u| ^ D ≤ 1 := pow_le_one₀ (abs_nonneg u) hu
  have h2 := hdrop.abs_evalPoly_le hu
  have h3 := mul_le_mul huD h2 (abs_nonneg _) zero_le_one
  simpa [one_mul, p30TruncErrHi] using h3

lemma PolyMem30.sum_absHi_nonneg {psB : List IBox30} {ps : List ℝ} (hp : PolyMem30 psB ps) :
    0 ≤ (psB.map IBox30.absHi).sum := by
  induction psB generalizing ps with
  | nil => simp
  | cons aB asB ih =>
      cases ps with
      | nil => exfalso; simpa using hp.1
      | cons a as =>
          simp only [List.map_cons, List.sum_cons]
          have hle : aB.lo ≤ aB.hi := by
            have h1 := hp.head
            have hs : (0 : ℝ) < (iScale30 : ℝ) := by exact_mod_cast iScale30_pos
            have h2 : (aB.lo : ℝ) / (iScale30 : ℝ) ≤ (aB.hi : ℝ) / (iScale30 : ℝ) := h1.1.trans h1.2
            exact_mod_cast (div_le_div_iff_of_pos_right hs).mp h2
          exact add_nonneg (IBox30.absHi_nonneg hle) (ih hp.tail)

lemma PolyMem30.p30TruncErrHi_nonneg {psB : List IBox30} {ps : List ℝ} (hp : PolyMem30 psB ps) (D : ℕ) :
    0 ≤ p30TruncErrHi psB D := by
  unfold p30TruncErrHi
  have hdrop : PolyMem30 (psB.drop D) (ps.drop D) := by
    refine ⟨by simp [hp.1], fun i hi => ?_⟩
    have hi' : D + i < psB.length := by simp at hi; omega
    simpa using hp.2 (D + i) hi'
  exact hdrop.sum_absHi_nonneg

lemma mem_p30EvalAt1 {psB : List IBox30} {ps : List ℝ} (hp : PolyMem30 psB ps) :
    (p30EvalAt1 psB).mem (evalPoly ps 1) := by
  unfold p30EvalAt1
  have haux : ∀ (xsB : List IBox30) (xs : List ℝ) (accB : IBox30) (acc : ℝ),
      PolyMem30 xsB xs → accB.mem acc →
      (xsB.foldl IBox30.add accB).mem (acc + evalPoly xs 1) := by
    intro xsB
    induction xsB with
    | nil =>
        intro xs accB acc hxs hacc
        cases xs with
        | nil => simpa [evalPoly] using hacc
        | cons _ _ => exfalso; simpa using hxs.1
    | cons aB asB ih =>
        intro xs accB acc hxs hacc
        cases xs with
        | nil => exfalso; simpa using hxs.1
        | cons a as =>
            simp only [List.foldl_cons, evalPoly, one_mul]
            have h1 := ih as (accB.add aB) (acc + a) hxs.tail (IBox30.mem_add hacc hxs.head)
            convert h1 using 1; ring
  simpa using haux psB ps (IBox30.ofInt 0) 0 hp (by simpa using IBox30.mem_ofInt 0)

noncomputable def polyComposeAffineReal (p : List ℝ) (c0 c1 : ℝ) : List ℝ :=
  p.foldr (fun coeff acc => polyAdd [coeff] (polyMul acc [c0, c1])) []

lemma evalPoly_polyComposeAffineReal (p : List ℝ) (c0 c1 x : ℝ) :
    evalPoly (polyComposeAffineReal p c0 c1) x = evalPoly p (c0 + c1 * x) := by
  induction p with
  | nil => simp [polyComposeAffineReal, evalPoly]
  | cons a as ih =>
      change evalPoly (polyAdd [a] (polyMul (polyComposeAffineReal as c0 c1) [c0, c1])) x = _
      rw [evalPoly_polyAdd, evalPoly_polyMul, ih]
      simp [evalPoly]; ring

lemma PolyMem30.composeAffine {psB : List IBox30} {ps : List ℝ} {c0B c1B : IBox30} {c0 c1 : ℝ}
    (hp : PolyMem30 psB ps) (h0 : c0B.mem c0) (h1 : c1B.mem c1) :
    PolyMem30 (p30ComposeAffine psB c0B c1B) (polyComposeAffineReal ps c0 c1) := by
  induction psB generalizing ps with
  | nil =>
      cases ps with
      | nil => exact PolyMem30.nil
      | cons _ _ => exfalso; simpa using hp.1
  | cons aB asB ih =>
      cases ps with
      | nil => exfalso; simpa using hp.1
      | cons a as =>
          simp only [p30ComposeAffine, polyComposeAffineReal, List.foldr_cons]
          exact (PolyMem30.cons hp.head PolyMem30.nil).add
            ((ih hp.tail).mul (PolyMem30.cons h0 (PolyMem30.cons h1 PolyMem30.nil)))

lemma mem_p30ProdTrunc {p1B p2B : List IBox30} {p1 p2 : List ℝ} {e1 e2 : ℤ} {D : ℕ}
    (hp1 : PolyMem30 p1B p1) (hp2 : PolyMem30 p2B p2) (he1 : 0 ≤ e1) (he2 : 0 ≤ e2) :
    let res := p30ProdTrunc p1B p2B e1 e2 D
    PolyMem30 res.1 ((polyMul p1 p2).take D) ∧
    0 ≤ res.2 ∧
    ∀ {f1 f2 u : ℝ}, |u| ≤ 1 →
      |f1 - evalPoly p1 u| ≤ (e1 : ℝ) / (iScale30 : ℝ) →
      |f2 - evalPoly p2 u| ≤ (e2 : ℝ) / (iScale30 : ℝ) →
      |f1 * f2 - evalPoly ((polyMul p1 p2).take D) u| ≤ (res.2 : ℝ) / (iScale30 : ℝ) := by
  dsimp only [p30ProdTrunc]
  have hmul : PolyMem30 (p30Mul p1B p2B) (polyMul p1 p2) := hp1.mul hp2
  have hm1_nn : 0 ≤ (p1B.map IBox30.absHi).sum := hp1.sum_absHi_nonneg
  have hm2_nn : 0 ≤ (p2B.map IBox30.absHi).sum := hp2.sum_absHi_nonneg
  have ht_nn : 0 ≤ p30TruncErrHi (p30Mul p1B p2B) D := hmul.p30TruncErrHi_nonneg D
  set m1 : ℤ := (p1B.map IBox30.absHi).sum
  set m2 : ℤ := (p2B.map IBox30.absHi).sum
  set tErr : ℤ := p30TruncErrHi (p30Mul p1B p2B) D
  have hs : (0 : ℝ) < (iScale30 : ℝ) := by exact_mod_cast iScale30_pos
  have hbox_mem : ((((IBox30.mk 0 e1).mulFast (IBox30.mk 0 m2)).add
      ((IBox30.mk 0 m1).mulFast (IBox30.mk 0 e2))).add
      (((IBox30.mk 0 e1).mulFast (IBox30.mk 0 e2)).add (IBox30.mk 0 tErr))).mem
      (((e1 : ℝ) / (iScale30 : ℝ)) * ((m2 : ℝ) / (iScale30 : ℝ)) +
       ((m1 : ℝ) / (iScale30 : ℝ)) * ((e2 : ℝ) / (iScale30 : ℝ)) +
       (((e1 : ℝ) / (iScale30 : ℝ)) * ((e2 : ℝ) / (iScale30 : ℝ)) +
        (tErr : ℝ) / (iScale30 : ℝ))) := by
    have he1m := IBox30.mem_mk_zero he1
    have he2m := IBox30.mem_mk_zero he2
    have hm1m := IBox30.mem_mk_zero hm1_nn
    have hm2m := IBox30.mem_mk_zero hm2_nn
    have htm := IBox30.mem_mk_zero ht_nn
    exact IBox30.mem_add
      (IBox30.mem_add (IBox30.mem_mulFast he1m hm2m) (IBox30.mem_mulFast hm1m he2m))
      (IBox30.mem_add (IBox30.mem_mulFast he1m he2m) htm)
  have herr_nn : 0 ≤ ((((IBox30.mk 0 e1).mulFast (IBox30.mk 0 m2)).add
      ((IBox30.mk 0 m1).mulFast (IBox30.mk 0 e2))).add
      (((IBox30.mk 0 e1).mulFast (IBox30.mk 0 e2)).add (IBox30.mk 0 tErr))).hi := by
    have hval_nn : (0 : ℝ) ≤ ((e1 : ℝ) / (iScale30 : ℝ)) * ((m2 : ℝ) / (iScale30 : ℝ)) +
        ((m1 : ℝ) / (iScale30 : ℝ)) * ((e2 : ℝ) / (iScale30 : ℝ)) +
        (((e1 : ℝ) / (iScale30 : ℝ)) * ((e2 : ℝ) / (iScale30 : ℝ)) + (tErr : ℝ) / (iScale30 : ℝ)) := by
      have : (0 : ℝ) ≤ (e1 : ℝ) := by exact_mod_cast he1
      have : (0 : ℝ) ≤ (e2 : ℝ) := by exact_mod_cast he2
      have : (0 : ℝ) ≤ (m1 : ℝ) := by exact_mod_cast hm1_nn
      have : (0 : ℝ) ≤ (m2 : ℝ) := by exact_mod_cast hm2_nn
      have : (0 : ℝ) ≤ (tErr : ℝ) := by exact_mod_cast ht_nn
      positivity
    have hle := hval_nn.trans hbox_mem.2
    have hhi : (0 : ℝ) ≤ (((((IBox30.mk 0 e1).mulFast (IBox30.mk 0 m2)).add
        ((IBox30.mk 0 m1).mulFast (IBox30.mk 0 e2))).add
        (((IBox30.mk 0 e1).mulFast (IBox30.mk 0 e2)).add (IBox30.mk 0 tErr))).hi : ℝ) := by
      by_contra hlt; push_neg at hlt
      have := div_neg_of_neg_of_pos hlt hs; linarith
    exact_mod_cast hhi
  refine ⟨hmul.take D, herr_nn, fun {f1 f2 u} hu hf1 hf2 => ?_⟩
  have hM1 := hp1.abs_evalPoly_le hu
  have hM2 := hp2.abs_evalPoly_le hu
  have htr := hmul.abs_evalPoly_sub_take_le D hu
  have hsplit : f1 * f2 - evalPoly ((polyMul p1 p2).take D) u =
      (f1 - evalPoly p1 u) * evalPoly p2 u +
      evalPoly p1 u * (f2 - evalPoly p2 u) +
      (f1 - evalPoly p1 u) * (f2 - evalPoly p2 u) +
      (evalPoly (polyMul p1 p2) u - evalPoly ((polyMul p1 p2).take D) u) := by
    rw [evalPoly_polyMul]; ring
  rw [hsplit]
  have h1 : |(f1 - evalPoly p1 u) * evalPoly p2 u| ≤
      ((e1 : ℝ) / (iScale30 : ℝ)) * ((m2 : ℝ) / (iScale30 : ℝ)) := by
    rw [abs_mul]; exact mul_le_mul hf1 hM2 (abs_nonneg _) (div_nonneg (by exact_mod_cast he1) hs.le)
  have h2 : |evalPoly p1 u * (f2 - evalPoly p2 u)| ≤
      ((m1 : ℝ) / (iScale30 : ℝ)) * ((e2 : ℝ) / (iScale30 : ℝ)) := by
    rw [abs_mul]; exact mul_le_mul hM1 hf2 (abs_nonneg _) (div_nonneg (by exact_mod_cast hm1_nn) hs.le)
  have h3 : |(f1 - evalPoly p1 u) * (f2 - evalPoly p2 u)| ≤
      ((e1 : ℝ) / (iScale30 : ℝ)) * ((e2 : ℝ) / (iScale30 : ℝ)) := by
    rw [abs_mul]; exact mul_le_mul hf1 hf2 (abs_nonneg _) (div_nonneg (by exact_mod_cast he1) hs.le)
  have htri1 := abs_add_le
    ((f1 - evalPoly p1 u) * evalPoly p2 u + evalPoly p1 u * (f2 - evalPoly p2 u) +
      (f1 - evalPoly p1 u) * (f2 - evalPoly p2 u))
    (evalPoly (polyMul p1 p2) u - evalPoly ((polyMul p1 p2).take D) u)
  have htri2 := abs_add_le
    ((f1 - evalPoly p1 u) * evalPoly p2 u + evalPoly p1 u * (f2 - evalPoly p2 u))
    ((f1 - evalPoly p1 u) * (f2 - evalPoly p2 u))
  have htri3 := abs_add_le
    ((f1 - evalPoly p1 u) * evalPoly p2 u)
    (evalPoly p1 u * (f2 - evalPoly p2 u))
  linarith [htri1, htri2, htri3, h1, h2, h3, htr, hbox_mem.2]

/-! ### Degree-26 Exact Rational Faulhaber Verification -/

def polyAddRat : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAddRat p q

def polyScaleRat (c : ℚ) (p : List ℚ) : List ℚ := p.map (fun x => c * x)

def polyMulRat : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => polyAddRat (polyScaleRat a q) (0 :: polyMulRat p q)

def polySubRat : List ℚ → List ℚ → List ℚ
  | [], q => q.map (fun x => -x)
  | p, [] => p
  | a :: p, b :: q => (a - b) :: polySubRat p q

def polyShift1Rat (p : List ℚ) : List ℚ :=
  p.foldr (fun c acc => polyAddRat [c] (polyMulRat acc [1, 1])) []

def faulhaberRat (k : ℕ) : List ℚ :=
  (List.range (k + 2)).map (fun deg =>
    if deg == 0 then 0
    else
      let r := k + 1 - deg
      let br := bernoulliRatTable.getD r (0, 1)
      ((Nat.choose (k + 1) r : ℤ) * br.1 : ℚ) / (((k + 1 : ℕ) : ℚ) * (br.2 : ℚ)))

private lemma faulhaberRat_shift_check :
    (List.range 26).all (fun k =>
      polySubRat (polyShift1Rat (faulhaberRat k)) (faulhaberRat k) ==
        List.replicate k (0 : ℚ) ++ [1, 0]) = true := by decide +kernel

private lemma evalPoly_map_addRat : ∀ (p q : List ℚ) (x : ℝ),
    evalPoly ((polyAddRat p q).map (Rat.cast : ℚ → ℝ)) x =
      evalPoly (p.map (Rat.cast : ℚ → ℝ)) x + evalPoly (q.map (Rat.cast : ℚ → ℝ)) x
  | [], q, x => by simp [polyAddRat, evalPoly]
  | a :: p, [], x => by simp [polyAddRat, evalPoly]
  | a :: p, b :: q, x => by
      simp only [polyAddRat, List.map_cons, evalPoly, Rat.cast_add]
      rw [evalPoly_map_addRat p q x]; ring

private lemma evalPoly_map_subRat : ∀ (p q : List ℚ) (x : ℝ),
    evalPoly ((polySubRat p q).map (Rat.cast : ℚ → ℝ)) x =
      evalPoly (p.map (Rat.cast : ℚ → ℝ)) x - evalPoly (q.map (Rat.cast : ℚ → ℝ)) x
  | [], q, x => by
      induction q with
      | nil => simp [polySubRat, evalPoly]
      | cons b qs ih =>
          simp only [polySubRat, List.map_cons, List.map_nil, evalPoly, Rat.cast_neg] at ih ⊢
          rw [ih]; ring
  | a :: p, [], x => by simp [polySubRat, evalPoly]
  | a :: p, b :: q, x => by
      simp only [polySubRat, List.map_cons, evalPoly, Rat.cast_sub]
      rw [evalPoly_map_subRat p q x]; ring

private lemma evalPoly_map_scaleRat (c : ℚ) : ∀ (p : List ℚ) (x : ℝ),
    evalPoly ((polyScaleRat c p).map (Rat.cast : ℚ → ℝ)) x =
      (c : ℝ) * evalPoly (p.map (Rat.cast : ℚ → ℝ)) x
  | [], x => by simp [polyScaleRat, evalPoly]
  | a :: p, x => by
      change evalPoly ((c * a : ℚ) :: (polyScaleRat c p).map (Rat.cast : ℚ → ℝ)) x = _
      simp only [List.map_cons, evalPoly, Rat.cast_mul]
      rw [evalPoly_map_scaleRat c p x]; ring

private lemma evalPoly_map_mulRat : ∀ (p q : List ℚ) (x : ℝ),
    evalPoly ((polyMulRat p q).map (Rat.cast : ℚ → ℝ)) x =
      evalPoly (p.map (Rat.cast : ℚ → ℝ)) x * evalPoly (q.map (Rat.cast : ℚ → ℝ)) x
  | [], q, x => by simp [polyMulRat, evalPoly]
  | a :: p, q, x => by
      simp only [polyMulRat]
      rw [evalPoly_map_addRat, evalPoly_map_scaleRat]
      simp only [List.map_cons, evalPoly, Rat.cast_zero, zero_add]
      rw [evalPoly_map_mulRat p q x]; ring

private lemma evalPoly_map_shift1Rat (p : List ℚ) (x : ℝ) :
    evalPoly ((polyShift1Rat p).map (Rat.cast : ℚ → ℝ)) x =
      evalPoly (p.map (Rat.cast : ℚ → ℝ)) (x + 1) := by
  induction p with
  | nil => simp [polyShift1Rat, evalPoly]
  | cons a as ih =>
      change evalPoly ((polyAddRat [a] (polyMulRat (polyShift1Rat as) [1, 1])).map (Rat.cast : ℚ → ℝ)) x = _
      rw [evalPoly_map_addRat, evalPoly_map_mulRat, ih]
      simp [evalPoly]; ring

private lemma evalPoly_replicate_zero_one (k : ℕ) (x : ℝ) :
    evalPoly ((List.replicate k (0 : ℚ) ++ [1, 0]).map (Rat.cast : ℚ → ℝ)) x = x ^ k := by
  induction k with
  | zero => simp [evalPoly]
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, List.map_cons, evalPoly,
        Rat.cast_zero, zero_add]
      rw [ih, pow_succ']

theorem sum_range_pow_eq_faulhaber26 {k : ℕ} (hk : k < 26) (m : ℕ) :
    ∑ t ∈ Finset.range m, (t : ℝ) ^ k =
      evalPoly ((faulhaberRat k).map (Rat.cast : ℚ → ℝ)) (m : ℝ) := by
  have hchk := List.all_eq_true.mp faulhaberRat_shift_check k (List.mem_range.mpr hk)
  have heq_list : polySubRat (polyShift1Rat (faulhaberRat k)) (faulhaberRat k) =
      List.replicate k (0 : ℚ) ++ [1, 0] := by simpa using hchk
  induction m with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
      have h0 : ∃ tl, faulhaberRat k = 0 :: tl := by
        unfold faulhaberRat
        rw [List.range_eq_range', List.range'_succ, List.map_cons]
        simp only [beq_self_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
      rcases h0 with ⟨tl, htl⟩
      rw [htl]; simp [evalPoly]
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hstep : evalPoly ((faulhaberRat k).map (Rat.cast : ℚ → ℝ)) ((m : ℝ) + 1) -
          evalPoly ((faulhaberRat k).map (Rat.cast : ℚ → ℝ)) (m : ℝ) = (m : ℝ) ^ k := by
        rw [← evalPoly_map_shift1Rat, ← evalPoly_map_subRat, heq_list, evalPoly_replicate_zero_one]
      push_cast; linarith

theorem prefix_sum_poly_approx26 {N₀ N₁ W : ℕ} (hW : 0 < W)
    (g : ℕ → ℝ) (cs : List ℝ) (hlen : cs.length ≤ 26) {err : ℝ}
    (happrox : ∀ t ∈ Finset.range (N₁ - N₀),
      |g (N₀ + t) - evalPoly cs ((t : ℝ) / (W : ℝ))| ≤ err)
    {N : ℕ} (hN0 : N₀ ≤ N) (hN1 : N ≤ N₁) :
    |(∑ j ∈ Finset.range N, g j) -
      ((∑ j ∈ Finset.range N₀, g j) +
        ∑ k : Fin cs.length,
          ((cs[k.val]'k.isLt) / (W : ℝ) ^ k.val) *
            evalPoly ((faulhaberRat k.val).map (Rat.cast : ℚ → ℝ)) ((N - N₀ : ℕ) : ℝ))| ≤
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
          evalPoly ((faulhaberRat k.val).map (Rat.cast : ℚ → ℝ)) ((N - N₀ : ℕ) : ℝ) := by
    have h1 : ∀ t ∈ Finset.range (N - N₀),
        evalPoly cs ((t : ℝ) / (W : ℝ)) =
        ∑ k : Fin cs.length, ((cs[k.val]'k.isLt) / (W : ℝ) ^ k.val) * (t : ℝ) ^ k.val := by
      intro t _
      rw [evalPoly_eq_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [div_pow]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.mul_sum, sum_range_pow_eq_faulhaber26 (by omega : k.val < 26) (N - N₀)]
  have hrew : (∑ j ∈ Finset.range N, g j) -
      ((∑ j ∈ Finset.range N₀, g j) +
        ∑ k : Fin cs.length,
          ((cs[k.val]'k.isLt) / (W : ℝ) ^ k.val) *
            evalPoly ((faulhaberRat k.val).map (Rat.cast : ℚ → ℝ)) ((N - N₀ : ℕ) : ℝ)) =
      ∑ t ∈ Finset.range (N - N₀), (g (N₀ + t) - evalPoly cs ((t : ℝ) / (W : ℝ))) := by
    rw [← sub_sub, hsplit, ← hpoly_sum, Finset.sum_sub_distrib]
  rw [hrew]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ t ∈ Finset.range (N - N₀), |g (N₀ + t) - evalPoly cs ((t : ℝ) / (W : ℝ))|
      ≤ ∑ _t ∈ Finset.range (N - N₀), err :=
        Finset.sum_le_sum (fun t ht => happrox t (Finset.mem_range.mpr (by
          have := Finset.mem_range.mp ht; omega)))
    _ = ((N - N₀ : ℕ) : ℝ) * err := by simp

noncomputable def faulhaberScaledReal (k W : ℕ) : List ℝ :=
  (List.range (k + 2)).map (fun deg =>
    if deg = 0 then 0
    else
      let r := k + 1 - deg
      let br := bernoulliRatTable.getD r (0, 1)
      ((Nat.choose (k + 1) r : ℤ) * br.1 : ℝ) / (((k + 1 : ℕ) : ℝ) * (br.2 : ℝ) * ((W : ℝ) ^ r)))

lemma evalPoly_faulhaberScaledReal {k W : ℕ} (hW : 0 < W) (m : ℝ) :
    (W : ℝ) * evalPoly (faulhaberScaledReal k W) (m / (W : ℝ)) =
      (1 / (W : ℝ) ^ k) * evalPoly ((faulhaberRat k).map (Rat.cast : ℚ → ℝ)) m := by
  have hWr : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
  rw [evalPoly_eq_sum, evalPoly_eq_sum, Finset.mul_sum, Finset.mul_sum]
  have hlen1 : (faulhaberScaledReal k W).length = k + 2 := by simp [faulhaberScaledReal]
  have hlen2 : ((faulhaberRat k).map (Rat.cast : ℚ → ℝ)).length = k + 2 := by simp [faulhaberRat]
  refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro i₁ _ i₂ _ h; ext; simpa using congrArg Fin.val h
  · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩
  · intro i _
    have hi : i.val < k + 2 := by omega
    simp only [faulhaberScaledReal, faulhaberRat, List.getElem_map, List.getElem_range]
    by_cases h0 : i.val = 0
    · simp [h0]
    · have h0b : (i.val == 0) = false := beq_false_of_ne h0
      simp only [h0, h0b, Bool.false_eq_true, ↓reduceIte, Rat.cast_div, Rat.cast_mul,
        Rat.cast_intCast, Rat.cast_natCast]
      have hexp : i.val + (k + 1 - i.val) = k + 1 := by omega
      have hpow : (W : ℝ) ^ (k + 1 - i.val) * (W : ℝ) ^ i.val = (W : ℝ) ^ k * (W : ℝ) := by
        rw [← pow_add, Nat.add_comm, hexp, pow_succ]
      rw [div_pow]
      push_cast
      set num : ℝ := ((Nat.choose (k + 1) (k + 1 - i.val) : ℕ) : ℝ) *
        ((bernoulliRatTable.getD (k + 1 - i.val) (0, 1)).1 : ℝ)
      set den : ℝ := ((k : ℝ) + 1) *
        ((bernoulliRatTable.getD (k + 1 - i.val) (0, 1)).2 : ℝ)
      calc (W : ℝ) * (num / (den * (W : ℝ) ^ (k + 1 - i.val)) * (m ^ i.val / (W : ℝ) ^ i.val))
          = (num / den) * m ^ i.val * ((W : ℝ) / ((W : ℝ) ^ (k + 1 - i.val) * (W : ℝ) ^ i.val)) := by ring
        _ = (num / den) * m ^ i.val * ((W : ℝ) / ((W : ℝ) ^ k * (W : ℝ))) := by rw [hpow]
        _ = 1 / (W : ℝ) ^ k * (num / den * m ^ i.val) := by field_simp [hWr]

private lemma bernoulliRatTable_den_pos :
    (List.range 27).all (fun r => decide (0 < (bernoulliRatTable.getD r (0, 1)).2)) = true := by
  decide +kernel

lemma mem_faulhaberScaled30 {k W : ℕ} (hk : k < 26) (hW : 0 < W) :
    PolyMem30 (faulhaberScaled30 k W) (faulhaberScaledReal k W) := by
  refine ⟨by simp [faulhaberScaled30, faulhaberScaledReal], fun i hi => ?_⟩
  have hi2 : i < k + 2 := by simpa [faulhaberScaled30] using hi
  simp only [faulhaberScaled30, faulhaberScaledReal, List.getElem_map, List.getElem_range]
  by_cases h0 : i = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    simpa using IBox30.mem_ofInt 0
  · have h0b : (i == 0) = false := beq_false_of_ne h0
    simp only [h0, h0b, Bool.false_eq_true, ↓reduceIte]
    set r := k + 1 - i
    set br := bernoulliRatTable.getD r (0, 1)
    have hr : r < 27 := by omega
    have hbr_pos : 0 < br.2 :=
      of_decide_eq_true (List.all_eq_true.mp bernoulliRatTable_den_pos r (List.mem_range.mpr hr))
    have hden_pos : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) * br.2 * ((W : ℤ) ^ r) := by positivity
    by_cases hnum : (Nat.choose (k + 1) r : ℤ) * br.1 = 0
    · have hnb : ((Nat.choose (k + 1) r : ℤ) * br.1 == 0) = true := beq_iff_eq.mpr hnum
      simp only [hnb, ↓reduceIte]
      have hnumR : (((Nat.choose (k + 1) r : ℤ) * br.1 : ℤ) : ℝ) = 0 := by exact_mod_cast hnum
      simp only [Int.cast_mul] at hnumR
      rw [hnumR, zero_div]
      simpa using IBox30.mem_ofInt 0
    · have hnb : ((Nat.choose (k + 1) r : ℤ) * br.1 == 0) = false := beq_false_of_ne hnum
      simp only [hnb, Bool.false_eq_true, ↓reduceIte]
      have hrat := IBox30.mem_ofRat ((Nat.choose (k + 1) r : ℤ) * br.1) hden_pos
      convert hrat using 1; push_cast; ring

noncomputable def prefixIntegratePolyReal (mp0 : ℝ) (W : ℕ) (cs : List ℝ) : List ℝ :=
  (List.range cs.length).foldl (fun acc k =>
    let ck := cs.getD k 0
    polyAdd acc (polyScale ((W : ℝ) * ck) (faulhaberScaledReal k W))) [mp0]

lemma evalPoly_prefixIntegratePolyReal {mp0 : ℝ} {W : ℕ} (hW : 0 < W) (cs : List ℝ) (m : ℝ) :
    evalPoly (prefixIntegratePolyReal mp0 W cs) (m / (W : ℝ)) =
      mp0 + ∑ k : Fin cs.length,
        ((cs[k.val]'k.isLt) / (W : ℝ) ^ k.val) *
          evalPoly ((faulhaberRat k.val).map (Rat.cast : ℚ → ℝ)) m := by
  unfold prefixIntegratePolyReal
  have haux : ∀ (n : ℕ) (hn : n ≤ cs.length),
      evalPoly ((List.range n).foldl (fun acc k =>
        polyAdd acc (polyScale ((W : ℝ) * cs.getD k 0) (faulhaberScaledReal k W))) [mp0]) (m / (W : ℝ)) =
      mp0 + ∑ k ∈ Finset.range n,
        (cs.getD k 0 / (W : ℝ) ^ k) *
          evalPoly ((faulhaberRat k).map (Rat.cast : ℚ → ℝ)) m := by
    intro n
    induction n with
    | zero => intro _; simp [evalPoly]
    | succ n ih =>
        intro hn
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          evalPoly_polyAdd, evalPoly_polyScale, ih (by omega), Finset.sum_range_succ]
        have hf := evalPoly_faulhaberScaledReal (k := n) hW m
        calc mp0 + (∑ k ∈ Finset.range n, (cs.getD k 0 / (W : ℝ) ^ k) *
                evalPoly ((faulhaberRat k).map (Rat.cast : ℚ → ℝ)) m) +
              (W : ℝ) * cs.getD n 0 * evalPoly (faulhaberScaledReal n W) (m / (W : ℝ))
            = mp0 + (∑ k ∈ Finset.range n, (cs.getD k 0 / (W : ℝ) ^ k) *
                evalPoly ((faulhaberRat k).map (Rat.cast : ℚ → ℝ)) m) +
              cs.getD n 0 * ((W : ℝ) * evalPoly (faulhaberScaledReal n W) (m / (W : ℝ))) := by ring
          _ = mp0 + (∑ k ∈ Finset.range n, (cs.getD k 0 / (W : ℝ) ^ k) *
                evalPoly ((faulhaberRat k).map (Rat.cast : ℚ → ℝ)) m) +
              cs.getD n 0 * ((1 / (W : ℝ) ^ n) * evalPoly ((faulhaberRat n).map (Rat.cast : ℚ → ℝ)) m) := by rw [hf]
          _ = _ := by ring
  rw [haux cs.length le_rfl, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [List.getD_eq_getElem _ _ k.isLt]

lemma mem_prefixIntegratePoly30 {mp0B : IBox30} {mp0 : ℝ} {W : ℕ} (hW : 0 < W)
    {csB : List IBox30} {cs : List ℝ} (hcs : PolyMem30 csB cs) (hlen : csB.length ≤ 26)
    (hmp0 : mp0B.mem mp0) :
    PolyMem30 (prefixIntegratePoly30 mp0B W csB) (prefixIntegratePolyReal mp0 W cs) := by
  unfold prefixIntegratePoly30 prefixIntegratePolyReal
  rw [hcs.1]
  have haux : ∀ (n : ℕ) (hn : n ≤ cs.length),
      PolyMem30
        ((List.range n).foldl (fun acc k =>
          p30Add acc (p30Scale ((IBox30.ofInt (W : ℤ)).mulFast (csB.getD k (IBox30.ofInt 0)))
            (faulhaberScaled30 k W))) [mp0B])
        ((List.range n).foldl (fun acc k =>
          polyAdd acc (polyScale ((W : ℝ) * cs.getD k 0) (faulhaberScaledReal k W))) [mp0]) := by
    intro n
    induction n with
    | zero => intro _; exact PolyMem30.cons hmp0 PolyMem30.nil
    | succ n ih =>
        intro hn
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hlen_eq : csB.length = cs.length := hcs.1
        have hck : (csB.getD n (IBox30.ofInt 0)).mem (cs.getD n 0) := by
          have hnB : n < csB.length := by omega
          rw [List.getD_eq_getElem _ _ hnB, List.getD_eq_getElem _ _ (by omega)]
          exact hcs.2 n hnB
        have hsc : ((IBox30.ofInt (W : ℤ)).mulFast (csB.getD n (IBox30.ofInt 0))).mem
            ((W : ℝ) * cs.getD n 0) :=
          IBox30.mem_mulFast (by simpa using IBox30.mem_ofInt (W : ℤ)) hck
        exact (ih (by omega)).add ((mem_faulhaberScaled30 (by omega) hW).scale hsc)
  exact haux cs.length le_rfl

/-! ### Exact Closed-Form Inverse-Square Taylor Bound and 4th-Order Euler-Maclaurin Bound -/

private lemma one_sub_sq_mul_sum_k1 (x : ℝ) (D : ℕ) :
    (1 - x) ^ 2 * ∑ k ∈ Finset.range D, ((k + 1 : ℕ) : ℝ) * x ^ k =
      1 - ((D + 1 : ℕ) : ℝ) * x ^ D + (D : ℝ) * x ^ (D + 1) := by
  induction D with
  | zero => simp
  | succ D ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast; ring

lemma inv_linear_sq_exact_taylor_bound {A B u : ℝ} (hA : 0 < A) (hB0 : 0 ≤ B) (hBA : B < A)
    (hu : |u| ≤ 1) (D : ℕ) :
    |1 / (A + B * u) ^ 2 - evalPoly (invLinSqCoeffs A B D) u| ≤
      (((D + 1 : ℕ) : ℝ) - (D : ℝ) * (B / A)) * (B / A) ^ D / (A * (1 - B / A)) ^ 2 := by
  set r : ℝ := B / A
  set x : ℝ := -r * u
  have hr0 : 0 ≤ r := div_nonneg hB0 hA.le
  have hr1 : r < 1 := (div_lt_one hA).mpr hBA
  have hx_abs : |x| ≤ r := by
    dsimp [x]; rw [abs_mul, abs_neg, abs_of_nonneg hr0]
    exact mul_le_of_le_one_right hr0 hu
  have hx_le : x ≤ r := (abs_le.mp hx_abs).2
  have hx_lt1 : x < 1 := lt_of_le_of_lt hx_le hr1
  have h1x_pos : 0 < 1 - x := by linarith
  have h1r_pos : 0 < 1 - r := by linarith
  have hABu : A + B * u = A * (1 - x) := by dsimp [x, r]; field_simp [hA.ne']; ring
  have hsum_eq : evalPoly (invLinSqCoeffs A B D) u =
      (1 / A ^ 2) * ∑ k ∈ Finset.range D, ((k + 1 : ℕ) : ℝ) * x ^ k := by
    rw [evalPoly_invLinSqCoeffs, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hpow : (-B / A) ^ k * u ^ k = x ^ k := by
      rw [← mul_pow]; congr 1; dsimp [x, r]; ring
    calc (((k + 1 : ℕ) : ℝ) * (-B / A) ^ k / A ^ 2) * u ^ k
        = (1 / A ^ 2) * (((k + 1 : ℕ) : ℝ) * ((-B / A) ^ k * u ^ k)) := by ring
      _ = (1 / A ^ 2) * (((k + 1 : ℕ) : ℝ) * x ^ k) := by rw [hpow]
  have hid := one_sub_sq_mul_sum_k1 x D
  have hdiff : 1 / (A + B * u) ^ 2 - evalPoly (invLinSqCoeffs A B D) u =
      (1 / A ^ 2) * ((((D + 1 : ℕ) : ℝ) - (D : ℝ) * x) * x ^ D / (1 - x) ^ 2) := by
    rw [hABu, hsum_eq, mul_pow]
    have h1 : 1 / (1 - x) ^ 2 - ∑ k ∈ Finset.range D, ((k + 1 : ℕ) : ℝ) * x ^ k =
        (((D + 1 : ℕ) : ℝ) - (D : ℝ) * x) * x ^ D / (1 - x) ^ 2 := by
      field_simp [h1x_pos.ne']
      linarith [hid, show (D : ℝ) * x ^ (D + 1) = (D : ℝ) * x * x ^ D by rw [pow_succ]; ring]
    calc 1 / (A ^ 2 * (1 - x) ^ 2) - (1 / A ^ 2) * ∑ k ∈ Finset.range D, ((k + 1 : ℕ) : ℝ) * x ^ k
        = (1 / A ^ 2) * (1 / (1 - x) ^ 2 - ∑ k ∈ Finset.range D, ((k + 1 : ℕ) : ℝ) * x ^ k) := by
          field_simp [hA.ne', h1x_pos.ne']
      _ = _ := by rw [h1]
  rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / A ^ 2),
    abs_div, abs_mul, abs_pow, abs_of_pos (sq_pos_of_pos h1x_pos)]
  have hnum_pos : 0 < ((D + 1 : ℕ) : ℝ) - (D : ℝ) * x := by
    have : (D : ℝ) * x ≤ (D : ℝ) * 1 := mul_le_mul_of_nonneg_left hx_lt1.le (Nat.cast_nonneg D)
    push_cast; linarith
  rw [abs_of_pos hnum_pos]
  have hfrac : (((D + 1 : ℕ) : ℝ) - (D : ℝ) * x) / (1 - x) ^ 2 ≤
      (((D + 1 : ℕ) : ℝ) - (D : ℝ) * r) / (1 - r) ^ 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos h1x_pos) (sq_pos_of_pos h1r_pos)]
    have hident : (((D + 1 : ℕ) : ℝ) - (D : ℝ) * r) * (1 - x) ^ 2 -
        (((D + 1 : ℕ) : ℝ) - (D : ℝ) * x) * (1 - r) ^ 2 =
        (r - x) * ((D : ℝ) * (1 - r) * (1 - x) + (2 - r - x)) := by push_cast; ring
    have hnn : 0 ≤ (r - x) * ((D : ℝ) * (1 - r) * (1 - x) + (2 - r - x)) := by
      have h1 : 0 ≤ r - x := by linarith
      have h2 : 0 ≤ (D : ℝ) * (1 - r) * (1 - x) := by positivity
      have h3 : 0 ≤ 2 - r - x := by linarith
      nlinarith
    linarith
  have hpow_le : |x| ^ D ≤ r ^ D := pow_le_pow_left₀ (abs_nonneg x) hx_abs D
  have hcomb : (((D + 1 : ℕ) : ℝ) - (D : ℝ) * x) * |x| ^ D / (1 - x) ^ 2 ≤
      (((D + 1 : ℕ) : ℝ) - (D : ℝ) * r) * r ^ D / (1 - r) ^ 2 := by
    calc (((D + 1 : ℕ) : ℝ) - (D : ℝ) * x) * |x| ^ D / (1 - x) ^ 2
        = ((((D + 1 : ℕ) : ℝ) - (D : ℝ) * x) / (1 - x) ^ 2) * |x| ^ D := by ring
      _ ≤ ((((D + 1 : ℕ) : ℝ) - (D : ℝ) * r) / (1 - r) ^ 2) * r ^ D :=
          mul_le_mul hfrac hpow_le (pow_nonneg (abs_nonneg x) D)
            (div_nonneg (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) D]) (sq_nonneg _))
      _ = _ := by ring
  calc (1 / A ^ 2) * ((((D + 1 : ℕ) : ℝ) - (D : ℝ) * x) * |x| ^ D / (1 - x) ^ 2)
      ≤ (1 / A ^ 2) * ((((D + 1 : ℕ) : ℝ) - (D : ℝ) * r) * r ^ D / (1 - r) ^ 2) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = (((D + 1 : ℕ) : ℝ) - (D : ℝ) * r) * r ^ D / (A * (1 - r)) ^ 2 := by
          field_simp [hA.ne', h1r_pos.ne']

lemma rhoBar_one_two_em4_bound {C j : ℕ} (hC : 0 < C) (hjC : C ≤ j) (hj2C : j + 1 ≤ 2 * C)
    (hj10 : 10 ≤ j) :
    |rhoBar C j - (1 - Real.log (((j : ℝ) + 1 / 2) / (C : ℝ)) +
      1 / (6 * (2 * (j : ℝ) + 1) ^ 2))| ≤ 1 / (15 * (2 * (j : ℝ) + 1) ^ 4) := by
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hh_pos : (0 : ℝ) < (trialMesh : ℝ) := trialMesh_pos
  have hc_pos : (0 : ℝ) < (C : ℝ) * (trialMesh : ℝ) := mul_pos hC_pos hh_pos
  have h1 : (C : ℝ) * (trialMesh : ℝ) ≤ (j : ℝ) * (trialMesh : ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hjC) hh_pos.le
  have h2 : ((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ) ≤ 2 * ((C : ℝ) * (trialMesh : ℝ)) := by
    have hle : ((j + 1 : ℕ) : ℝ) ≤ 2 * (C : ℝ) := by exact_mod_cast hj2C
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
  have hb1 := log_one_add_sub_taylor_abs_le hx_lt 4
  have hb2 := log_one_add_sub_taylor_abs_le hnx_lt 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb1 hb2
  have habs_x : |x| = x := abs_of_pos hx_pos
  have habs_nx : |-x| = x := by rw [abs_neg, habs_x]
  rw [habs_x] at hb1; rw [habs_nx] at hb2
  set R1 : ℝ := Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5)
  set R2 : ℝ := Real.log (1 + (-x)) - (-x - x ^ 2 / 2 - x ^ 3 / 3 - x ^ 4 / 4 - x ^ 5 / 5)
  have hR1 : |R1| ≤ x ^ 6 / (6 * (1 - x)) := by
    have heq1 : R1 = Real.log (1 + x) -
        ((-1 : ℝ) ^ 0 * x ^ 1 / ((0 + 1 : ℕ) : ℝ) +
         (-1 : ℝ) ^ 1 * x ^ 2 / ((1 + 1 : ℕ) : ℝ) +
         (-1 : ℝ) ^ 2 * x ^ 3 / ((2 + 1 : ℕ) : ℝ) +
         (-1 : ℝ) ^ 3 * x ^ 4 / ((3 + 1 : ℕ) : ℝ) +
         (-1 : ℝ) ^ 4 * x ^ 5 / ((4 + 1 : ℕ) : ℝ)) := by unfold R1; push_cast; ring
    rw [heq1]; simpa using hb1
  have hR2 : |R2| ≤ x ^ 6 / (6 * (1 - x)) := by
    have heq2 : R2 = Real.log (1 + (-x)) -
        ((-1 : ℝ) ^ 0 * (-x) ^ 1 / ((0 + 1 : ℕ) : ℝ) +
         (-1 : ℝ) ^ 1 * (-x) ^ 2 / ((1 + 1 : ℕ) : ℝ) +
         (-1 : ℝ) ^ 2 * (-x) ^ 3 / ((2 + 1 : ℕ) : ℝ) +
         (-1 : ℝ) ^ 3 * (-x) ^ 4 / ((3 + 1 : ℕ) : ℝ) +
         (-1 : ℝ) ^ 4 * (-x) ^ 5 / ((4 + 1 : ℕ) : ℝ)) := by unfold R2; push_cast; ring
    rw [heq2]; simpa using hb2
  have h2jx : (2 * (j : ℝ) + 1) * x = 1 := by
    dsimp [x]; field_simp [show 2 * (j : ℝ) + 1 ≠ 0 by linarith]
  have hdec : rhoBar C j - (1 - Real.log (((j : ℝ) + 1 / 2) / (C : ℝ)) + x ^ 2 / 6) =
      x ^ 4 / 20 - ((j : ℝ) + 1) * R1 + (j : ℝ) * R2 := by
    have hL1 : Real.log (1 + x) = (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5) + R1 := by
      unfold R1; ring
    have hL2 : Real.log (1 + (-x)) = (-x - x ^ 2 / 2 - x ^ 3 / 3 - x ^ 4 / 4 - x ^ 5 / 5) + R2 := by
      unfold R2; ring
    rw [hrb, hlog1, hlog0, hL1, hL2]
    have hlin : (2 * (j : ℝ) + 1) * x ^ 3 = x ^ 2 := by
      calc (2 * (j : ℝ) + 1) * x ^ 3 = ((2 * (j : ℝ) + 1) * x) * x ^ 2 := by ring
        _ = x ^ 2 := by rw [h2jx, one_mul]
    have hlin5 : (2 * (j : ℝ) + 1) * x ^ 5 = x ^ 4 := by
      calc (2 * (j : ℝ) + 1) * x ^ 5 = ((2 * (j : ℝ) + 1) * x) * x ^ 4 := by ring
        _ = x ^ 4 := by rw [h2jx, one_mul]
    linear_combination -1 * h2jx - (1 / 3 : ℝ) * hlin - (1 / 5 : ℝ) * hlin5
  have h2j1_ne : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  have hx2eq : 1 / (6 * (2 * (j : ℝ) + 1) ^ 2) = x ^ 2 / 6 := by dsimp [x]; field_simp [h2j1_ne]
  have hx4eq : 1 / (15 * (2 * (j : ℝ) + 1) ^ 4) = x ^ 4 / 15 := by dsimp [x]; field_simp [h2j1_ne]
  rw [hx2eq, hx4eq, hdec]
  have hrem : |-((j : ℝ) + 1) * R1 + (j : ℝ) * R2| ≤ x ^ 5 / (6 * (1 - x)) := by
    calc |-((j : ℝ) + 1) * R1 + (j : ℝ) * R2|
        ≤ |-((j : ℝ) + 1) * R1| + |(j : ℝ) * R2| := abs_add_le _ _
      _ = ((j : ℝ) + 1) * |R1| + (j : ℝ) * |R2| := by
          rw [abs_mul, abs_neg, abs_of_pos (by linarith), abs_mul, abs_of_pos hj_pos]
      _ ≤ ((j : ℝ) + 1) * (x ^ 6 / (6 * (1 - x))) + (j : ℝ) * (x ^ 6 / (6 * (1 - x))) :=
          add_le_add (mul_le_mul_of_nonneg_left hR1 (by linarith))
            (mul_le_mul_of_nonneg_left hR2 hj_pos.le)
      _ = ((2 * (j : ℝ) + 1) * x) * (x ^ 5 / (6 * (1 - x))) := by ring
      _ = x ^ 5 / (6 * (1 - x)) := by rw [h2jx, one_mul]
  have hx_ratio : x / (6 * (1 - x)) ≤ 1 / 120 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h5_le : x ^ 5 / (6 * (1 - x)) ≤ x ^ 4 / 120 := by
    calc x ^ 5 / (6 * (1 - x)) = x ^ 4 * (x / (6 * (1 - x))) := by ring
      _ ≤ x ^ 4 * (1 / 120) := mul_le_mul_of_nonneg_left hx_ratio (pow_nonneg hx_pos.le 4)
      _ = x ^ 4 / 120 := by ring
  have htri : |x ^ 4 / 20 - ((j : ℝ) + 1) * R1 + (j : ℝ) * R2| ≤
      x ^ 4 / 20 + |-((j : ℝ) + 1) * R1 + (j : ℝ) * R2| := by
    have heq' : x ^ 4 / 20 - ((j : ℝ) + 1) * R1 + (j : ℝ) * R2 =
        x ^ 4 / 20 + (-((j : ℝ) + 1) * R1 + (j : ℝ) * R2) := by ring
    rw [heq']
    have hx4_abs : |x ^ 4 / 20| = x ^ 4 / 20 := abs_of_nonneg (by positivity)
    have h := abs_add_le (x ^ 4 / 20) (-((j : ℝ) + 1) * R1 + (j : ℝ) * R2)
    linarith only [h, hx4_abs]
  linarith only [htri, hrem, h5_le, pow_pos hx_pos 4]

/-! ### `IBox30` Coefficient and Error Enclosures -/

lemma mem_invLinCoeffs30 {AB BB : IBox30} {A B : ℝ} (hA : AB.mem A) (hB : BB.mem B)
    (hApos : 0 < AB.lo) (D : ℕ) :
    PolyMem30 (invLinCoeffs30 AB BB D) (invLinCoeffs A B D) := by
  unfold invLinCoeffs30 invLinCoeffs
  have hinvA : AB.invPos.mem A⁻¹ := IBox30.mem_invPos hA hApos
  have hr : ((BB.mulFast AB.invPos).neg).mem (-B / A) := by
    have h := IBox30.mem_neg (IBox30.mem_mulFast hB hinvA)
    convert h using 1; ring
  have haux : ∀ (n : ℕ) (k : ℕ) (curB : IBox30),
      curB.mem ((-B / A) ^ k / A) →
      PolyMem30 (invLinCoeffs30Aux ((BB.mulFast AB.invPos).neg) n curB)
        ((List.range' k n).map (fun j => (-B / A) ^ j / A)) := by
    intro n
    induction n with
    | zero => intro _ _ _; exact PolyMem30.nil
    | succ n ih =>
        intro k curB hcur
        simp only [invLinCoeffs30Aux, List.range'_succ, List.map_cons]
        refine PolyMem30.cons hcur (ih (k + 1) (curB.mulFast ((BB.mulFast AB.invPos).neg)) ?_)
        have hmul := IBox30.mem_mulFast hcur hr
        convert hmul using 1; rw [pow_succ]; ring
  have h0 : AB.invPos.mem ((-B / A) ^ 0 / A) := by simpa [one_div] using hinvA
  simpa [List.range_eq_range'] using haux D 0 AB.invPos h0

lemma mem_invLinErr30 {AB BB : IBox30} {A B : ℝ} (hA : AB.mem A) (hB : BB.mem B)
    (hApos : 0 < AB.lo) (hom : 0 < (AB.mulFast ((IBox30.ofInt 1).sub (BB.divPos AB))).lo) (D : ℕ) :
    (invLinErr30 AB BB D).mem ((B / A) ^ D / (A * (1 - B / A))) := by
  unfold invLinErr30
  have hr : (BB.divPos AB).mem (B / A) := IBox30.mem_divPos hB hA hApos
  have h1r : ((IBox30.ofInt 1).sub (BB.divPos AB)).mem (1 - B / A) :=
    IBox30.mem_sub (by simpa using IBox30.mem_ofInt 1) hr
  exact IBox30.mem_divPos (IBox30.mem_pow hr D) (IBox30.mem_mulFast hA h1r) hom

lemma mem_invLinSqCoeffs30 {AB BB : IBox30} {A B : ℝ} (hA : AB.mem A) (hB : BB.mem B)
    (hApos : 0 < AB.lo) (D : ℕ) :
    PolyMem30 (invLinSqCoeffs30 AB BB D) (invLinSqCoeffs A B D) := by
  unfold invLinSqCoeffs30 invLinSqCoeffs
  have hinvA : AB.invPos.mem A⁻¹ := IBox30.mem_invPos hA hApos
  have hinvA2 : (AB.invPos.mulFast AB.invPos).mem (1 / A ^ 2) := by
    have h := IBox30.mem_mulFast hinvA hinvA
    convert h using 1; ring
  have hr : ((BB.mulFast AB.invPos).neg).mem (-B / A) := by
    have h := IBox30.mem_neg (IBox30.mem_mulFast hB hinvA)
    convert h using 1; ring
  have haux : ∀ (n : ℕ) (k : ℕ) (curB : IBox30),
      curB.mem ((-B / A) ^ k / A ^ 2) →
      PolyMem30 (invLinSqCoeffs30Aux ((BB.mulFast AB.invPos).neg) n (k + 1) curB)
        ((List.range' k n).map (fun j => ((j + 1 : ℕ) : ℝ) * (-B / A) ^ j / A ^ 2)) := by
    intro n
    induction n with
    | zero => intro _ _ _; exact PolyMem30.nil
    | succ n ih =>
        intro k curB hcur
        simp only [invLinSqCoeffs30Aux, List.range'_succ, List.map_cons]
        have hhd : ((IBox30.ofInt ((k + 1 : ℕ) : ℤ)).mulFast curB).mem
            (((k + 1 : ℕ) : ℝ) * (-B / A) ^ k / A ^ 2) := by
          have h := IBox30.mem_mulFast (IBox30.mem_ofInt ((k + 1 : ℕ) : ℤ)) hcur
          convert h using 1; push_cast; ring
        refine PolyMem30.cons hhd (ih (k + 1) (curB.mulFast ((BB.mulFast AB.invPos).neg)) ?_)
        have hmul := IBox30.mem_mulFast hcur hr
        convert hmul using 1; rw [pow_succ]; ring
  have h0 : (AB.invPos.mulFast AB.invPos).mem ((-B / A) ^ 0 / A ^ 2) := by simpa using hinvA2
  simpa [List.range_eq_range'] using haux D 0 (AB.invPos.mulFast AB.invPos) h0

lemma mem_invLinSqErr30 {AB BB : IBox30} {A B : ℝ} (hA : AB.mem A) (hB : BB.mem B)
    (hApos : 0 < AB.lo)
    (hd1 : 0 < ((AB.mulFast ((IBox30.ofInt 1).sub (BB.divPos AB))).mulFast
      (AB.mulFast ((IBox30.ofInt 1).sub (BB.divPos AB)))).lo) (D : ℕ) :
    (invLinSqErr30 AB BB D).mem
      ((((D + 1 : ℕ) : ℝ) - (D : ℝ) * (B / A)) * (B / A) ^ D / (A * (1 - B / A)) ^ 2) := by
  unfold invLinSqErr30
  have hr : (BB.divPos AB).mem (B / A) := IBox30.mem_divPos hB hA hApos
  have h1r : ((IBox30.ofInt 1).sub (BB.divPos AB)).mem (1 - B / A) :=
    IBox30.mem_sub (by simpa using IBox30.mem_ofInt 1) hr
  have hd : (AB.mulFast ((IBox30.ofInt 1).sub (BB.divPos AB))).mem (A * (1 - B / A)) :=
    IBox30.mem_mulFast hA h1r
  have hd2 : ((AB.mulFast ((IBox30.ofInt 1).sub (BB.divPos AB))).mulFast
      (AB.mulFast ((IBox30.ofInt 1).sub (BB.divPos AB)))).mem ((A * (1 - B / A)) ^ 2) := by
    rw [sq]; exact IBox30.mem_mulFast hd hd
  have hnum : ((IBox30.ofInt ((D + 1 : ℕ) : ℤ)).sub
      ((IBox30.ofInt (D : ℤ)).mulFast (BB.divPos AB))).mem
      (((D + 1 : ℕ) : ℝ) - (D : ℝ) * (B / A)) :=
    IBox30.mem_sub (by simpa using IBox30.mem_ofInt ((D + 1 : ℕ) : ℤ))
      (IBox30.mem_mulFast (by simpa using IBox30.mem_ofInt (D : ℤ)) hr)
  exact IBox30.mem_divPos (IBox30.mem_mulFast hnum (IBox30.mem_pow hr D)) hd2 hd1

lemma mem_oneSubLogCoeffs30 {AB BB logAB : IBox30} {A B : ℝ}
    (hA : AB.mem A) (hB : BB.mem B) (hlogA : logAB.mem (Real.log A))
    (hApos : 0 < AB.lo) {D : ℕ} (hD : 1 ≤ D) :
    PolyMem30 (oneSubLogCoeffs30 AB BB logAB D) (oneSubLogCoeffs A B D) := by
  cases D with
  | zero => omega
  | succ d =>
      unfold oneSubLogCoeffs30 oneSubLogCoeffs
      rw [List.range_eq_range', List.range'_succ, List.map_cons]
      simp only [↓reduceIte]
      have h0 : ((IBox30.ofInt 1).sub logAB).mem (1 - Real.log A) :=
        IBox30.mem_sub (by simpa using IBox30.mem_ofInt 1) hlogA
      have hr : (BB.divPos AB).mem (B / A) := IBox30.mem_divPos hB hA hApos
      have haux : ∀ (rem k : ℕ) (hk : 1 ≤ k) (rPowB : IBox30),
          rPowB.mem ((B / A) ^ k) →
          PolyMem30 (oneSubLogCoeffs30Aux (BB.divPos AB) rem k rPowB)
            ((List.range' k rem).map (fun (j : ℕ) =>
              if j = 0 then 1 - Real.log A else (-1 : ℝ) ^ j * (B / A) ^ j / (j : ℝ))) := by
        intro rem
        induction rem with
        | zero => intro _ _ _ _; exact PolyMem30.nil
        | succ rem ih =>
            intro k hk rPowB hrPow
            simp only [oneSubLogCoeffs30Aux, List.range'_succ, List.map_cons]
            have hkne : k ≠ 0 := by omega
            simp only [hkne, ↓reduceIte]
            have hkpos : (0 : ℤ) < (IBox30.ofInt (k : ℤ)).lo := by
              unfold IBox30.ofInt; have := iScale30_pos; positivity
            have hterm : (rPowB.divPos (IBox30.ofInt (k : ℤ))).mem ((B / A) ^ k / (k : ℝ)) :=
              IBox30.mem_divPos hrPow (by simpa using IBox30.mem_ofInt (k : ℤ)) hkpos
            have hhd : (if k % 2 == 1 then (rPowB.divPos (IBox30.ofInt (k : ℤ))).neg
                else rPowB.divPos (IBox30.ofInt (k : ℤ))).mem
                ((-1 : ℝ) ^ k * (B / A) ^ k / (k : ℝ)) := by
              by_cases hodd : k % 2 = 1
              · have hob : (k % 2 == 1) = true := beq_iff_eq.mpr hodd
                simp only [hob, ↓reduceIte]
                have hm1 : (-1 : ℝ) ^ k = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hodd)
                rw [hm1]; convert IBox30.mem_neg hterm using 1; ring
              · have hob : (k % 2 == 1) = false := beq_false_of_ne hodd
                simp only [hob, ↓reduceIte]
                have heven : k % 2 = 0 := by omega
                have hm1 : (-1 : ℝ) ^ k = 1 := Even.neg_one_pow (Nat.even_iff.mpr heven)
                rw [hm1]; simpa using hterm
            refine PolyMem30.cons hhd (ih (k + 1) (by omega) (rPowB.mulFast (BB.divPos AB)) ?_)
            rw [pow_succ]; exact IBox30.mem_mulFast hrPow hr
      exact PolyMem30.cons h0 (haux d 1 le_rfl (BB.divPos AB) (by simpa using hr))

lemma mem_midPowPoly30 (N₀ W q : ℕ) :
    PolyMem30 (midPowPoly30 N₀ W q) (midPowPolyReal N₀ W q) := by
  unfold midPowPoly30
  have ht0 : (IBox30.ofRat ((2 * (N₀ : ℤ) + 1) * 2742997) (2 * 258046918656)).mem
      (trialCellMidpoint N₀ : ℝ) := by
    have h1 := IBox30.mem_ofRat ((2 * (N₀ : ℤ) + 1) * 2742997) (by decide : (0 : ℤ) < 2 * 258046918656)
    convert h1 using 1; unfold trialCellMidpoint trialMesh; push_cast; ring
  have hwh : (IBox30.ofRat ((W : ℤ) * 2742997) 258046918656).mem ((W : ℝ) * (trialMesh : ℝ)) := by
    have h1 := IBox30.mem_ofRat ((W : ℤ) * 2742997) (by decide : (0 : ℤ) < 258046918656)
    convert h1 using 1; unfold trialMesh; push_cast; ring
  have hlin : PolyMem30
      [IBox30.ofRat ((2 * (N₀ : ℤ) + 1) * 2742997) (2 * 258046918656),
       IBox30.ofRat ((W : ℤ) * 2742997) 258046918656]
      [(trialCellMidpoint N₀ : ℝ), (W : ℝ) * (trialMesh : ℝ)] :=
    PolyMem30.cons ht0 (PolyMem30.cons hwh PolyMem30.nil)
  have haux : ∀ (n : ℕ) (accB : List IBox30) (acc : List ℝ),
      PolyMem30 accB acc →
      PolyMem30 (midPowPoly30Aux
        [IBox30.ofRat ((2 * (N₀ : ℤ) + 1) * 2742997) (2 * 258046918656),
         IBox30.ofRat ((W : ℤ) * 2742997) 258046918656] n accB)
        (Nat.iterate (fun p => polyMul p [(trialCellMidpoint N₀ : ℝ), (W : ℝ) * (trialMesh : ℝ)]) n acc) := by
    intro n
    induction n with
    | zero => intro _ _ h; exact h
    | succ n ih =>
        intro accB acc hacc
        rw [midPowPoly30Aux, Function.iterate_succ_apply]
        exact ih _ _ (hacc.mul hlin)
  have h1 : PolyMem30 [IBox30.ofInt 1] [1] :=
    PolyMem30.cons (by simpa using IBox30.mem_ofInt 1) PolyMem30.nil
  have hpow : ∀ n : ℕ, midPowPolyReal N₀ W n =
      Nat.iterate (fun p => polyMul p [(trialCellMidpoint N₀ : ℝ), (W : ℝ) * (trialMesh : ℝ)]) n [1] := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
        unfold midPowPolyReal at ih ⊢
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Function.iterate_succ_apply', ih]
  rw [hpow q]
  exact haux q [IBox30.ofInt 1] [1] h1

/-! ### Block Polynomial Soundness for `margLtCBlockPoly30` and `margMidBlockPoly30` -/

def checkBlock30SideConds (N₀ W : ℕ) : Bool :=
  let tc := IBox30.ofRat ((2 * (N₀ : ℤ) + 1) * 2742997) (2 * 258046918656)
  let wh := IBox30.ofRat ((W : ℤ) * 2742997) 258046918656
  let A1 := (IBox30.ofInt 1).add (tc.mulFast (IBox30.ofRat 1 100))
  let B1 := wh.mulFast (IBox30.ofRat 1 100)
  let A2 := (IBox30.ofInt 1).add (tc.mulFast (IBox30.ofRat 907 5))
  let B2 := wh.mulFast (IBox30.ofRat 907 5)
  decide (0 < W ∧ 0 < A1.lo ∧ 0 < A2.lo ∧
    0 < (A1.mulFast ((IBox30.ofInt 1).sub (B1.divPos A1))).lo ∧
    0 < (A2.mulFast ((IBox30.ofInt 1).sub (B2.divPos A2))).lo ∧
    0 < ((IBox30.ofInt 1).sub (B2.divPos A2)).lo)

def checkMidBlock30SideConds (C_sh N₀ W : ℕ) : Bool :=
  let m : ℤ := 2 * (N₀ : ℤ) + 1
  let A := IBox30.ofRat m (2 * (C_sh : ℤ))
  let B := IBox30.ofRat (W : ℤ) (C_sh : ℤ)
  let r := IBox30.ofRat (2 * (W : ℤ)) m
  let den := (IBox30.ofInt 26).mulFast ((IBox30.ofInt 1).sub r)
  let Aem := IBox30.ofInt m
  let Bem := IBox30.ofInt (2 * (W : ℤ))
  let d1 := Aem.mulFast ((IBox30.ofInt 1).sub (Bem.divPos Aem))
  checkBlock30SideConds N₀ W &&
  decide (0 < C_sh ∧ C_sh ≤ N₀ ∧ N₀ + W ≤ 2 * C_sh ∧ 10 ≤ N₀ ∧
    0 < A.lo ∧ 0 < ((IBox30.ofInt 1).sub (B.divPos A)).lo ∧
    0 < den.lo ∧ 0 < Aem.lo ∧ 0 < (d1.mulFast d1).lo ∧ 2 * W < 2 * N₀ + 1)

lemma mem_profPoly30_and_err {N₀ W : ℕ} (hok : checkBlock30SideConds N₀ W = true) :
    let tc : ℝ := (trialCellMidpoint N₀ : ℝ)
    let wh : ℝ := (W : ℝ) * (trialMesh : ℝ)
    let pProfR := polyAdd
      (polyScale (21 / 200) (invLinCoeffs (1 + tc / 100) (wh / 100) 26))
      (polyScale (179 / 200) (invLinCoeffs (1 + (907 / 5) * tc) ((907 / 5) * wh) 26))
    PolyMem30 (profPoly30 N₀ W 26) pProfR ∧
    (profPolyErr30 N₀ W 26).mem (profPolyErr N₀ W 26) ∧
    (907 / 5 : ℝ) * wh < 1 + (907 / 5 : ℝ) * tc := by
  unfold checkBlock30SideConds at hok
  have hc := of_decide_eq_true hok
  rcases hc with ⟨hW, hA1, hA2, hd1, hd2, hom2⟩
  set tc : ℝ := (trialCellMidpoint N₀ : ℝ)
  set wh : ℝ := (W : ℝ) * (trialMesh : ℝ)
  have htc : (IBox30.ofRat ((2 * (N₀ : ℤ) + 1) * 2742997) (2 * 258046918656)).mem tc := by
    have h1 := IBox30.mem_ofRat ((2 * (N₀ : ℤ) + 1) * 2742997) (by decide : (0 : ℤ) < 2 * 258046918656)
    convert h1 using 1; dsimp [tc]; unfold trialCellMidpoint trialMesh; push_cast; ring
  have hwh : (IBox30.ofRat ((W : ℤ) * 2742997) 258046918656).mem wh := by
    have h1 := IBox30.mem_ofRat ((W : ℤ) * 2742997) (by decide : (0 : ℤ) < 258046918656)
    convert h1 using 1; dsimp [wh]; unfold trialMesh; push_cast; ring
  have h100 : (IBox30.ofRat 1 100).mem (1 / 100 : ℝ) := by
    simpa using IBox30.mem_ofRat 1 (by decide : (0 : ℤ) < 100)
  have h907 : (IBox30.ofRat 907 5).mem (907 / 5 : ℝ) := by
    simpa using IBox30.mem_ofRat 907 (by decide : (0 : ℤ) < 5)
  have h21 : (IBox30.ofRat 21 200).mem (21 / 200 : ℝ) := by
    simpa using IBox30.mem_ofRat 21 (by decide : (0 : ℤ) < 200)
  have h179 : (IBox30.ofRat 179 200).mem (179 / 200 : ℝ) := by
    simpa using IBox30.mem_ofRat 179 (by decide : (0 : ℤ) < 200)
  have hA1m : ((IBox30.ofInt 1).add ((IBox30.ofRat ((2 * (N₀ : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast
      (IBox30.ofRat 1 100))).mem (1 + tc / 100) := by
    have h := IBox30.mem_add (by simpa using IBox30.mem_ofInt 1) (IBox30.mem_mulFast htc h100)
    convert h using 1; ring
  have hB1m : ((IBox30.ofRat ((W : ℤ) * 2742997) 258046918656).mulFast (IBox30.ofRat 1 100)).mem (wh / 100) := by
    have h := IBox30.mem_mulFast hwh h100; convert h using 1; ring
  have hA2m : ((IBox30.ofInt 1).add ((IBox30.ofRat ((2 * (N₀ : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast
      (IBox30.ofRat 907 5))).mem (1 + (907 / 5) * tc) := by
    have h := IBox30.mem_add (by simpa using IBox30.mem_ofInt 1) (IBox30.mem_mulFast htc h907)
    convert h using 1; ring
  have hB2m : ((IBox30.ofRat ((W : ℤ) * 2742997) 258046918656).mulFast (IBox30.ofRat 907 5)).mem ((907 / 5) * wh) := by
    have h := IBox30.mem_mulFast hwh h907; convert h using 1; ring
  have hpoly : PolyMem30 (profPoly30 N₀ W 26) (polyAdd
      (polyScale (21 / 200) (invLinCoeffs (1 + tc / 100) (wh / 100) 26))
      (polyScale (179 / 200) (invLinCoeffs (1 + (907 / 5) * tc) ((907 / 5) * wh) 26))) :=
    ((mem_invLinCoeffs30 hA1m hB1m hA1 26).scale h21).add
      ((mem_invLinCoeffs30 hA2m hB2m hA2 26).scale h179)
  have herr : (profPolyErr30 N₀ W 26).mem (profPolyErr N₀ W 26) := by
    unfold profPolyErr30 profPolyErr
    have he1 := mem_invLinErr30 hA1m hB1m hA1 hd1 26
    have he2 := mem_invLinErr30 hA2m hB2m hA2 hd2 26
    have hsum := IBox30.mem_add (IBox30.mem_mulFast h21 he1) (IBox30.mem_mulFast h179 he2)
    convert hsum using 1
  have hB2lt : (907 / 5 : ℝ) * wh < 1 + (907 / 5 : ℝ) * tc := by
    have h1r := IBox30.mem_sub (by simpa using IBox30.mem_ofInt 1) (IBox30.mem_divPos hB2m hA2m hA2)
    have hpos : (0 : ℝ) < 1 - ((907 / 5 : ℝ) * wh) / (1 + (907 / 5 : ℝ) * tc) :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast hom2) (by exact_mod_cast iScale30_pos)) h1r.1
    have hA2_pos : (0 : ℝ) < 1 + (907 / 5 : ℝ) * tc := by
      dsimp [tc]; unfold trialCellMidpoint trialMesh; positivity
    have hlt1 : ((907 / 5 : ℝ) * wh) / (1 + (907 / 5 : ℝ) * tc) < 1 := by linarith
    exact (div_lt_one hA2_pos).mp hlt1
  exact ⟨hpoly, herr, hB2lt⟩

lemma mem_margLtCBlockPoly30 {C_sh N₀ W q : ℕ} (hC : N₀ + W ≤ C_sh)
    (hok : checkBlock30SideConds N₀ W = true) :
    let res := margLtCBlockPoly30 N₀ W q
    ∃ cs : List ℝ,
      PolyMem30 res.1 cs ∧ res.1.length ≤ 26 ∧ 0 ≤ res.2 ∧
      ∀ t ∈ Finset.range W,
        |margWeight C_sh (N₀ + t) * (trialCellMidpoint (N₀ + t) : ℝ) ^ q - evalPoly cs ((t : ℝ) / (W : ℝ))| ≤
          (res.2 : ℝ) / ((W : ℝ) * (iScale30 : ℝ)) := by
  have hW : 0 < W := by unfold checkBlock30SideConds at hok; exact (of_decide_eq_true hok).1
  have hWr : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  have hs : (0 : ℝ) < (iScale30 : ℝ) := by exact_mod_cast iScale30_pos
  have hp := mem_profPoly30_and_err hok
  set tc : ℝ := (trialCellMidpoint N₀ : ℝ)
  set wh : ℝ := (W : ℝ) * (trialMesh : ℝ)
  set pProfR := polyAdd
    (polyScale (21 / 200) (invLinCoeffs (1 + tc / 100) (wh / 100) 26))
    (polyScale (179 / 200) (invLinCoeffs (1 + (907 / 5) * tc) ((907 / 5) * wh) 26))
  have htm : (IBox30.ofRat 2742997 258046918656).mem (trialMesh : ℝ) := by
    have h1 := IBox30.mem_ofRat 2742997 (by decide : (0 : ℤ) < 258046918656)
    convert h1 using 1; unfold trialMesh; push_cast; ring
  have hpProf : PolyMem30 (p30Scale (IBox30.ofRat 2742997 258046918656) (profPoly30 N₀ W 26))
      (polyScale (trialMesh : ℝ) pProfR) := hp.1.scale htm
  have hfull : PolyMem30
      (p30Mul (p30Scale (IBox30.ofRat 2742997 258046918656) (profPoly30 N₀ W 26)) (midPowPoly30 N₀ W q))
      (polyMul (polyScale (trialMesh : ℝ) pProfR) (midPowPolyReal N₀ W q)) :=
    hpProf.mul (mem_midPowPoly30 N₀ W q)
  set csR := (polyMul (polyScale (trialMesh : ℝ) pProfR) (midPowPolyReal N₀ W q)).take 26
  have hcs_mem : PolyMem30 (margLtCBlockPoly30 N₀ W q).1 csR := hfull.take 26
  have hcs_len : (margLtCBlockPoly30 N₀ W q).1.length ≤ 26 := List.length_take_le _ _
  have heProf_mem : ((IBox30.ofRat 2742997 258046918656).mulFast (profPolyErr30 N₀ W 26)).mem
      ((trialMesh : ℝ) * profPolyErr N₀ W 26) := IBox30.mem_mulFast htm hp.2.1
  have hprofErr_nn : 0 ≤ profPolyErr N₀ W 26 := by
    unfold profPolyErr
    have hA1 : (0 : ℝ) < 1 + (trialCellMidpoint N₀ : ℝ) / 100 := by
      unfold trialCellMidpoint trialMesh; positivity
    have hA2 : (0 : ℝ) < 1 + (907 / 5 : ℝ) * (trialCellMidpoint N₀ : ℝ) := by
      unfold trialCellMidpoint trialMesh; positivity
    have htm_pos := trialMesh_pos
    have hB1 : (0 : ℝ) ≤ (W : ℝ) * (trialMesh : ℝ) / 100 := by positivity
    have hB2 : (0 : ℝ) ≤ (907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) := by positivity
    have hr2 : ((907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ))) / (1 + (907 / 5 : ℝ) * (trialCellMidpoint N₀ : ℝ)) < 1 :=
      (div_lt_one hA2).mpr hp.2.2
    have hr1 : ((W : ℝ) * (trialMesh : ℝ) / 100) / (1 + (trialCellMidpoint N₀ : ℝ) / 100) < 1 := by
      rw [div_lt_one hA1]
      have htc_nn : 0 ≤ (trialCellMidpoint N₀ : ℝ) := by unfold trialCellMidpoint trialMesh; positivity
      have hwh_nn : 0 ≤ (W : ℝ) * (trialMesh : ℝ) := by positivity
      nlinarith [hp.2.2]
    have h1 : (0 : ℝ) < 1 - ((W : ℝ) * (trialMesh : ℝ) / 100) / (1 + (trialCellMidpoint N₀ : ℝ) / 100) := by linarith
    have h2 : (0 : ℝ) < 1 - ((907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ))) / (1 + (907 / 5 : ℝ) * (trialCellMidpoint N₀ : ℝ)) := by linarith
    positivity
  have heProf_nn : 0 ≤ ((IBox30.ofRat 2742997 258046918656).mulFast (profPolyErr30 N₀ W 26)).hi := by
    have h0 : (0 : ℝ) ≤ (trialMesh : ℝ) * profPolyErr N₀ W 26 := mul_nonneg trialMesh_pos.le hprofErr_nn
    have hle := h0.trans heProf_mem.2
    have : (0 : ℝ) ≤ (((IBox30.ofRat 2742997 258046918656).mulFast (profPolyErr30 N₀ W 26)).hi : ℝ) := by
      by_contra hlt; push_neg at hlt; have := div_neg_of_neg_of_pos hlt hs; linarith
    exact_mod_cast this
  have htrunc_nn : 0 ≤ p30TruncErrHi
      (p30Mul (p30Scale (IBox30.ofRat 2742997 258046918656) (profPoly30 N₀ W 26)) (midPowPoly30 N₀ W q)) 26 :=
    hfull.p30TruncErrHi_nonneg 26
  have hmidEnd : (IBox30.ofRat ((2 * ((N₀ + W : ℕ) : ℤ) + 1) * 2742997) (2 * 258046918656)).mem
      (trialCellMidpoint (N₀ + W) : ℝ) := by
    have h1 := IBox30.mem_ofRat ((2 * ((N₀ + W : ℕ) : ℤ) + 1) * 2742997) (by decide : (0 : ℤ) < 2 * 258046918656)
    convert h1 using 1; unfold trialCellMidpoint trialMesh; push_cast; ring
  set eProf : ℤ := ((IBox30.ofRat 2742997 258046918656).mulFast (profPolyErr30 N₀ W 26)).hi
  set truncHi : ℤ := p30TruncErrHi
    (p30Mul (p30Scale (IBox30.ofRat 2742997 258046918656) (profPoly30 N₀ W 26)) (midPowPoly30 N₀ W q)) 26
  have heBox_mem : (((IBox30.mk 0 eProf).mulFast
      ((IBox30.ofRat ((2 * ((N₀ + W : ℕ) : ℤ) + 1) * 2742997) (2 * 258046918656)).pow q)).add
      (IBox30.mk 0 truncHi)).mem
      (((eProf : ℝ) / (iScale30 : ℝ)) * (trialCellMidpoint (N₀ + W) : ℝ) ^ q +
        (truncHi : ℝ) / (iScale30 : ℝ)) :=
    IBox30.mem_add
      (IBox30.mem_mulFast (IBox30.mem_mk_zero heProf_nn)
        (IBox30.mem_pow hmidEnd q))
      (IBox30.mem_mk_zero htrunc_nn)
  have herr_mem := IBox30.mem_mulFast (by simpa using IBox30.mem_ofInt (W : ℤ)) heBox_mem
  have herr_nn : 0 ≤ (margLtCBlockPoly30 N₀ W q).2 := by
    have hval_nn : (0 : ℝ) ≤ (W : ℝ) * (((eProf : ℝ) / (iScale30 : ℝ)) *
        (trialCellMidpoint (N₀ + W) : ℝ) ^ q + (truncHi : ℝ) / (iScale30 : ℝ)) := by
      have : (0 : ℝ) ≤ (eProf : ℝ) := by exact_mod_cast heProf_nn
      have : (0 : ℝ) ≤ (truncHi : ℝ) := by exact_mod_cast htrunc_nn
      have : (0 : ℝ) ≤ (trialCellMidpoint (N₀ + W) : ℝ) := by unfold trialCellMidpoint trialMesh; positivity
      positivity
    have hle := hval_nn.trans herr_mem.2
    have : (0 : ℝ) ≤ ((margLtCBlockPoly30 N₀ W q).2 : ℝ) := by
      unfold margLtCBlockPoly30
      by_contra hlt; push Not at hlt; have := div_neg_of_neg_of_pos hlt hs; linarith
    exact_mod_cast this
  refine ⟨csR, hcs_mem, hcs_len, herr_nn, fun t ht => ?_⟩
  rw [Finset.mem_range] at ht
  set u : ℝ := (t : ℝ) / (W : ℝ)
  have hu : |u| ≤ 1 := by
    dsimp [u]; rw [abs_div, abs_of_nonneg (Nat.cast_nonneg t), abs_of_pos hWr, div_le_one hWr]
    exact_mod_cast ht.le
  have hdist : |(((N₀ + t : ℕ) : ℝ) - (N₀ : ℝ))| ≤ (W : ℝ) := by
    push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg t)]; exact_mod_cast ht.le
  have hprof := trialProfileValue_poly_approx (D := 26) hW hp.2.2 hdist
  have hu_eq : (((N₀ + t : ℕ) : ℝ) - (N₀ : ℝ)) / (W : ℝ) = u := by push_cast; ring
  rw [hu_eq] at hprof
  have hrho : rhoBar C_sh (N₀ + t) = 1 :=
    rhoBar_eq_one_of_lt (by omega : 0 < C_sh) (by omega : N₀ + t < C_sh)
  have hmw : margWeight C_sh (N₀ + t) * (trialCellMidpoint (N₀ + t) : ℝ) ^ q =
      ((trialMesh : ℝ) * (trialProfileValue (N₀ + t) : ℝ)) * (trialCellMidpoint (N₀ + t) : ℝ) ^ q := by
    unfold margWeight; rw [hrho]; ring
  have hmid_eq : evalPoly (midPowPolyReal N₀ W q) u = (trialCellMidpoint (N₀ + t) : ℝ) ^ q :=
    evalPoly_midPowPolyReal hW t
  have hmid_nn : (0 : ℝ) ≤ (trialCellMidpoint (N₀ + t) : ℝ) := by
    unfold trialCellMidpoint; push_cast; exact mul_nonneg (by positivity) trialMesh_pos.le
  have hmid_le : (trialCellMidpoint (N₀ + t) : ℝ) ^ q ≤ (trialCellMidpoint (N₀ + W) : ℝ) ^ q := by
    apply pow_le_pow_left₀ hmid_nn
    unfold trialCellMidpoint; push_cast
    have hle : ((N₀ + t : ℕ) : ℝ) ≤ ((N₀ + W : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ + t ≤ N₀ + W)
    push_cast at hle
    exact mul_le_mul_of_nonneg_right (by linarith) trialMesh_pos.le
  have htr := hfull.abs_evalPoly_sub_take_le 26 hu
  have hsplit : margWeight C_sh (N₀ + t) * (trialCellMidpoint (N₀ + t) : ℝ) ^ q - evalPoly csR u =
      ((trialMesh : ℝ) * ((trialProfileValue (N₀ + t) : ℝ) - evalPoly pProfR u)) *
        (trialCellMidpoint (N₀ + t) : ℝ) ^ q +
      (evalPoly (polyMul (polyScale (trialMesh : ℝ) pProfR) (midPowPolyReal N₀ W q)) u -
        evalPoly csR u) := by
    rw [hmw, evalPoly_polyMul, evalPoly_polyScale, hmid_eq]; ring
  have h1 : |((trialMesh : ℝ) * ((trialProfileValue (N₀ + t) : ℝ) - evalPoly pProfR u)) *
      (trialCellMidpoint (N₀ + t) : ℝ) ^ q| ≤
      ((eProf : ℝ) / (iScale30 : ℝ)) * (trialCellMidpoint (N₀ + W) : ℝ) ^ q := by
    rw [abs_mul, abs_mul, abs_of_pos trialMesh_pos,
      abs_of_nonneg (pow_nonneg hmid_nn q)]
    have h1a : (trialMesh : ℝ) * |(trialProfileValue (N₀ + t) : ℝ) - evalPoly pProfR u| ≤
        (eProf : ℝ) / (iScale30 : ℝ) :=
      (mul_le_mul_of_nonneg_left hprof trialMesh_pos.le).trans heProf_mem.2
    exact mul_le_mul h1a hmid_le (pow_nonneg hmid_nn q)
      (div_nonneg (by exact_mod_cast heProf_nn) hs.le)
  have htot : |margWeight C_sh (N₀ + t) * (trialCellMidpoint (N₀ + t) : ℝ) ^ q - evalPoly csR u| ≤
      ((eProf : ℝ) / (iScale30 : ℝ)) * (trialCellMidpoint (N₀ + W) : ℝ) ^ q +
        (truncHi : ℝ) / (iScale30 : ℝ) := by
    rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add h1 htr)
  have hfin : (W : ℝ) * |margWeight C_sh (N₀ + t) * (trialCellMidpoint (N₀ + t) : ℝ) ^ q - evalPoly csR u| ≤
      ((margLtCBlockPoly30 N₀ W q).2 : ℝ) / (iScale30 : ℝ) := by
    dsimp only [margLtCBlockPoly30]
    exact (mul_le_mul_of_nonneg_left htot hWr.le).trans herr_mem.2
  rw [le_div_iff₀ (mul_pos hWr hs)]
  have hfin2 := (le_div_iff₀ hs).mp hfin
  linarith

lemma mem_margMidBlockPoly30 {C_sh N₀ W q : ℕ} {logA : IBox30}
    (hlogA : logA.mem (Real.log ((2 * (N₀ : ℝ) + 1) / (2 * (C_sh : ℝ)))))
    (hok : checkMidBlock30SideConds C_sh N₀ W = true) :
    let res := margMidBlockPoly30 C_sh N₀ W logA q
    ∃ cs : List ℝ,
      PolyMem30 res.1 cs ∧ res.1.length ≤ 26 ∧ 0 ≤ res.2 ∧
      ∀ t ∈ Finset.range W,
        |margWeight C_sh (N₀ + t) * (trialCellMidpoint (N₀ + t) : ℝ) ^ q - evalPoly cs ((t : ℝ) / (W : ℝ))| ≤
          (res.2 : ℝ) / ((W : ℝ) * (iScale30 : ℝ)) := by
  unfold checkMidBlock30SideConds at hok
  rw [Bool.and_eq_true] at hok
  have hblk := hok.1
  have hc := of_decide_eq_true hok.2
  rcases hc with ⟨hC, hCN0, hN12C, hN010, hA_lo, homA, hden_lo, hAem_lo, hd1sq_lo, h2Wlt⟩
  have hW : 0 < W := by unfold checkBlock30SideConds at hblk; exact (of_decide_eq_true hblk).1
  have hWr : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  have hCr : (0 : ℝ) < (C_sh : ℝ) := Nat.cast_pos.mpr hC
  have hs : (0 : ℝ) < (iScale30 : ℝ) := by exact_mod_cast iScale30_pos
  have hp := mem_profPoly30_and_err hblk
  set tc : ℝ := (trialCellMidpoint N₀ : ℝ)
  set wh : ℝ := (W : ℝ) * (trialMesh : ℝ)
  set pProfR := polyAdd
    (polyScale (21 / 200) (invLinCoeffs (1 + tc / 100) (wh / 100) 26))
    (polyScale (179 / 200) (invLinCoeffs (1 + (907 / 5) * tc) ((907 / 5) * wh) 26))
  have htm : (IBox30.ofRat 2742997 258046918656).mem (trialMesh : ℝ) := by
    have h1 := IBox30.mem_ofRat 2742997 (by decide : (0 : ℤ) < 258046918656)
    convert h1 using 1; unfold trialMesh; push_cast; ring
  have hpProf : PolyMem30 (p30Scale (IBox30.ofRat 2742997 258046918656) (profPoly30 N₀ W 26))
      (polyScale (trialMesh : ℝ) pProfR) := hp.1.scale htm
  have heProf_mem : ((IBox30.ofRat 2742997 258046918656).mulFast (profPolyErr30 N₀ W 26)).mem
      ((trialMesh : ℝ) * profPolyErr N₀ W 26) := IBox30.mem_mulFast htm hp.2.1
  have hprofErr_nn : 0 ≤ profPolyErr N₀ W 26 := by
    unfold profPolyErr
    have htm_pos := trialMesh_pos
    have hA1 : (0 : ℝ) < 1 + (trialCellMidpoint N₀ : ℝ) / 100 := by unfold trialCellMidpoint trialMesh; positivity
    have hA2 : (0 : ℝ) < 1 + (907 / 5 : ℝ) * (trialCellMidpoint N₀ : ℝ) := by unfold trialCellMidpoint trialMesh; positivity
    have hr2 : ((907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ))) / (1 + (907 / 5 : ℝ) * (trialCellMidpoint N₀ : ℝ)) < 1 :=
      (div_lt_one hA2).mpr hp.2.2
    have hr1 : ((W : ℝ) * (trialMesh : ℝ) / 100) / (1 + (trialCellMidpoint N₀ : ℝ) / 100) < 1 := by
      rw [div_lt_one hA1]
      have htc_nn : 0 ≤ (trialCellMidpoint N₀ : ℝ) := by unfold trialCellMidpoint trialMesh; positivity
      have hwh_nn : 0 ≤ (W : ℝ) * (trialMesh : ℝ) := by positivity
      nlinarith [hp.2.2]
    have h1 : (0 : ℝ) < 1 - ((W : ℝ) * (trialMesh : ℝ) / 100) / (1 + (trialCellMidpoint N₀ : ℝ) / 100) := by linarith
    have h2 : (0 : ℝ) < 1 - ((907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ))) / (1 + (907 / 5 : ℝ) * (trialCellMidpoint N₀ : ℝ)) := by linarith
    positivity
  have heProf_nn : 0 ≤ ((IBox30.ofRat 2742997 258046918656).mulFast (profPolyErr30 N₀ W 26)).hi := by
    have h0 : (0 : ℝ) ≤ (trialMesh : ℝ) * profPolyErr N₀ W 26 := mul_nonneg trialMesh_pos.le hprofErr_nn
    have hle := h0.trans heProf_mem.2
    have : (0 : ℝ) ≤ (((IBox30.ofRat 2742997 258046918656).mulFast (profPolyErr30 N₀ W 26)).hi : ℝ) := by
      by_contra hlt; push_neg at hlt; have := div_neg_of_neg_of_pos hlt hs; linarith
    exact_mod_cast this
  set Ar : ℝ := (2 * (N₀ : ℝ) + 1) / (2 * (C_sh : ℝ))
  set Br : ℝ := (W : ℝ) / (C_sh : ℝ)
  set mr : ℝ := 2 * (N₀ : ℝ) + 1
  set r0 : ℝ := 2 * (W : ℝ) / mr
  have hmr_pos : 0 < mr := by dsimp [mr]; positivity
  have hr0_nn : 0 ≤ r0 := by dsimp [r0]; positivity
  have hr0_lt1 : r0 < 1 := by
    dsimp [r0, mr]; rw [div_lt_one hmr_pos]
    have hlt : ((2 * W : ℕ) : ℝ) < ((2 * N₀ + 1 : ℕ) : ℝ) := by exact_mod_cast h2Wlt
    push_cast at hlt; linarith
  have hAr_mem : (IBox30.ofRat (2 * (N₀ : ℤ) + 1) (2 * (C_sh : ℤ))).mem Ar := by
    have h1 := IBox30.mem_ofRat (2 * (N₀ : ℤ) + 1) (by omega : (0 : ℤ) < 2 * (C_sh : ℤ))
    convert h1 using 1; dsimp [Ar]; push_cast; ring
  have hBr_mem : (IBox30.ofRat (W : ℤ) (C_sh : ℤ)).mem Br := by
    have h1 := IBox30.mem_ofRat (W : ℤ) (by omega : (0 : ℤ) < (C_sh : ℤ))
    convert h1 using 1
  have hpRho0 : PolyMem30
      (oneSubLogCoeffs30 (IBox30.ofRat (2 * (N₀ : ℤ) + 1) (2 * (C_sh : ℤ)))
        (IBox30.ofRat (W : ℤ) (C_sh : ℤ)) logA 26)
      (oneSubLogCoeffs Ar Br 26) :=
    mem_oneSubLogCoeffs30 hAr_mem hBr_mem hlogA hA_lo (by decide)
  have hAem_mem : (IBox30.ofInt (2 * (N₀ : ℤ) + 1)).mem mr := by
    have h1 := IBox30.mem_ofInt (2 * (N₀ : ℤ) + 1); convert h1 using 1; dsimp [mr]; push_cast; ring
  have hBem_mem : (IBox30.ofInt (2 * (W : ℤ))).mem (2 * (W : ℝ)) := by
    have h1 := IBox30.mem_ofInt (2 * (W : ℤ)); convert h1 using 1; push_cast; ring
  have hpEm : PolyMem30
      (p30Scale (IBox30.ofRat 1 6) (invLinSqCoeffs30 (IBox30.ofInt (2 * (N₀ : ℤ) + 1)) (IBox30.ofInt (2 * (W : ℤ))) 26))
      (polyScale (1 / 6) (invLinSqCoeffs mr (2 * (W : ℝ)) 26)) :=
    (mem_invLinSqCoeffs30 hAem_mem hBem_mem hAem_lo 26).scale
      (by simpa using IBox30.mem_ofRat 1 (by decide : (0 : ℤ) < 6))
  set pRhoR := polyAdd (oneSubLogCoeffs Ar Br 26) (polyScale (1 / 6) (invLinSqCoeffs mr (2 * (W : ℝ)) 26))
  have hpRho : PolyMem30
      (p30Add (oneSubLogCoeffs30 (IBox30.ofRat (2 * (N₀ : ℤ) + 1) (2 * (C_sh : ℤ)))
        (IBox30.ofRat (W : ℤ) (C_sh : ℤ)) logA 26)
        (p30Scale (IBox30.ofRat 1 6) (invLinSqCoeffs30 (IBox30.ofInt (2 * (N₀ : ℤ) + 1)) (IBox30.ofInt (2 * (W : ℤ))) 26)))
      pRhoR := hpRho0.add hpEm
  have hr0_mem : (IBox30.ofRat (2 * (W : ℤ)) (2 * (N₀ : ℤ) + 1)).mem r0 := by
    have h1 := IBox30.mem_ofRat (2 * (W : ℤ)) (by omega : (0 : ℤ) < 2 * (N₀ : ℤ) + 1)
    convert h1 using 1; dsimp [r0, mr]; push_cast; ring
  have ht1_mem : (IBox30.ofRat 1 (15 * ((2 * (N₀ : ℤ) + 1) * (2 * (N₀ : ℤ) + 1) *
      (2 * (N₀ : ℤ) + 1) * (2 * (N₀ : ℤ) + 1)))).mem (1 / (15 * mr ^ 4)) := by
    have hpos : (0 : ℤ) < 15 * ((2 * (N₀ : ℤ) + 1) * (2 * (N₀ : ℤ) + 1) *
        (2 * (N₀ : ℤ) + 1) * (2 * (N₀ : ℤ) + 1)) := by positivity
    have h1 := IBox30.mem_ofRat 1 hpos
    convert h1 using 1; dsimp [mr]; push_cast; ring
  have ht2_mem : (((IBox30.ofRat (2 * (W : ℤ)) (2 * (N₀ : ℤ) + 1)).pow 26).divPos
      ((IBox30.ofInt 26).mulFast ((IBox30.ofInt 1).sub (IBox30.ofRat (2 * (W : ℤ)) (2 * (N₀ : ℤ) + 1))))).mem
      (r0 ^ 26 / (26 * (1 - r0))) :=
    IBox30.mem_divPos (IBox30.mem_pow hr0_mem 26)
      (IBox30.mem_mulFast (by simpa using IBox30.mem_ofInt 26)
        (IBox30.mem_sub (by simpa using IBox30.mem_ofInt 1) hr0_mem)) hden_lo
  have ht3_mem : ((IBox30.ofRat 1 6).mulFast
      (invLinSqErr30 (IBox30.ofInt (2 * (N₀ : ℤ) + 1)) (IBox30.ofInt (2 * (W : ℤ))) 26)).mem
      ((1 / 6 : ℝ) * ((((26 + 1 : ℕ) : ℝ) - (26 : ℝ) * r0) * r0 ^ 26 / (mr * (1 - r0)) ^ 2)) :=
    IBox30.mem_mulFast (by simpa using IBox30.mem_ofRat 1 (by decide : (0 : ℤ) < 6))
      (mem_invLinSqErr30 hAem_mem hBem_mem hAem_lo hd1sq_lo 26)
  have heRho_mem := IBox30.mem_add (IBox30.mem_add ht1_mem ht2_mem) ht3_mem
  have heRho_nn : 0 ≤ rhoMidErr30 N₀ W 26 := by
    have hval_nn : (0 : ℝ) ≤ 1 / (15 * mr ^ 4) + r0 ^ 26 / (26 * (1 - r0)) +
        (1 / 6 : ℝ) * ((((26 + 1 : ℕ) : ℝ) - (26 : ℝ) * r0) * r0 ^ 26 / (mr * (1 - r0)) ^ 2) := by
      have h1r : 0 < 1 - r0 := by linarith
      have h27 : 0 < ((26 + 1 : ℕ) : ℝ) - (26 : ℝ) * r0 := by push_cast; linarith
      positivity
    have hle := hval_nn.trans heRho_mem.2
    have : (0 : ℝ) ≤ (rhoMidErr30 N₀ W 26 : ℝ) := by
      unfold rhoMidErr30
      by_contra hlt; push Not at hlt; have := div_neg_of_neg_of_pos hlt hs; linarith
    exact_mod_cast this
  have hrp := mem_p30ProdTrunc (D := 26) hpRho hpProf heRho_nn heProf_nn
  have htot := mem_p30ProdTrunc (D := 26) hrp.1 (mem_midPowPoly30 N₀ W q) hrp.2.1 le_rfl
  set totB := p30ProdTrunc
    (p30ProdTrunc
      (p30Add (oneSubLogCoeffs30 (IBox30.ofRat (2 * (N₀ : ℤ) + 1) (2 * (C_sh : ℤ)))
          (IBox30.ofRat (W : ℤ) (C_sh : ℤ)) logA 26)
        (p30Scale (IBox30.ofRat 1 6) (invLinSqCoeffs30 (IBox30.ofInt (2 * (N₀ : ℤ) + 1)) (IBox30.ofInt (2 * (W : ℤ))) 26)))
      (p30Scale (IBox30.ofRat 2742997 258046918656) (profPoly30 N₀ W 26))
      (rhoMidErr30 N₀ W 26)
      ((IBox30.ofRat 2742997 258046918656).mulFast (profPolyErr30 N₀ W 26)).hi 26).1
    (midPowPoly30 N₀ W q)
    (p30ProdTrunc
      (p30Add (oneSubLogCoeffs30 (IBox30.ofRat (2 * (N₀ : ℤ) + 1) (2 * (C_sh : ℤ)))
          (IBox30.ofRat (W : ℤ) (C_sh : ℤ)) logA 26)
        (p30Scale (IBox30.ofRat 1 6) (invLinSqCoeffs30 (IBox30.ofInt (2 * (N₀ : ℤ) + 1)) (IBox30.ofInt (2 * (W : ℤ))) 26)))
      (p30Scale (IBox30.ofRat 2742997 258046918656) (profPoly30 N₀ W 26))
      (rhoMidErr30 N₀ W 26)
      ((IBox30.ofRat 2742997 258046918656).mulFast (profPolyErr30 N₀ W 26)).hi 26).2
    0 26
  have herr_mem := IBox30.mem_mulFast (by simpa using IBox30.mem_ofInt (W : ℤ))
    (IBox30.mem_mk_zero htot.2.1)
  have herr_nn : 0 ≤ (margMidBlockPoly30 C_sh N₀ W logA q).2 := by
    have hval_nn : (0 : ℝ) ≤ (W : ℝ) * ((totB.2 : ℝ) / (iScale30 : ℝ)) :=
      mul_nonneg hWr.le (div_nonneg (by exact_mod_cast htot.2.1) hs.le)
    have hle := hval_nn.trans herr_mem.2
    have : (0 : ℝ) ≤ ((margMidBlockPoly30 C_sh N₀ W logA q).2 : ℝ) := by
      unfold margMidBlockPoly30
      by_contra hlt; push Not at hlt; have := div_neg_of_neg_of_pos hlt hs; linarith
    exact_mod_cast this
  refine ⟨(polyMul ((polyMul pRhoR (polyScale (trialMesh : ℝ) pProfR)).take 26) (midPowPolyReal N₀ W q)).take 26,
    htot.1, List.length_take_le _ _, herr_nn, fun t ht => ?_⟩
  rw [Finset.mem_range] at ht
  set u : ℝ := (t : ℝ) / (W : ℝ)
  have hu : |u| ≤ 1 := by
    dsimp [u]; rw [abs_div, abs_of_nonneg (Nat.cast_nonneg t), abs_of_pos hWr, div_le_one hWr]
    exact_mod_cast ht.le
  have hdist : |(((N₀ + t : ℕ) : ℝ) - (N₀ : ℝ))| ≤ (W : ℝ) := by
    push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg t)]; exact_mod_cast ht.le
  have hu_eq : (((N₀ + t : ℕ) : ℝ) - (N₀ : ℝ)) / (W : ℝ) = u := by push_cast; ring
  have hprof := trialProfileValue_poly_approx (D := 26) hW hp.2.2 hdist
  rw [hu_eq] at hprof
  have hf2 : |(trialMesh : ℝ) * (trialProfileValue (N₀ + t) : ℝ) -
      evalPoly (polyScale (trialMesh : ℝ) pProfR) u| ≤
      (((IBox30.ofRat 2742997 258046918656).mulFast (profPolyErr30 N₀ W 26)).hi : ℝ) / (iScale30 : ℝ) := by
    rw [evalPoly_polyScale, ← mul_sub, abs_mul, abs_of_pos trialMesh_pos]
    exact (mul_le_mul_of_nonneg_left hprof trialMesh_pos.le).trans heProf_mem.2
  have hf1 : |rhoBar C_sh (N₀ + t) - evalPoly pRhoR u| ≤ (rhoMidErr30 N₀ W 26 : ℝ) / (iScale30 : ℝ) := by
    have hem := rhoBar_one_two_em4_bound hC (by omega : C_sh ≤ N₀ + t) (by omega : N₀ + t + 1 ≤ 2 * C_sh) (by omega : 10 ≤ N₀ + t)
    have hm_le : 1 / (15 * (2 * ((N₀ + t : ℕ) : ℝ) + 1) ^ 4) ≤ 1 / (15 * mr ^ 4) := by
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      have hle : mr ≤ 2 * ((N₀ + t : ℕ) : ℝ) + 1 := by dsimp [mr]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) t]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmr_pos.le hle 4) (by norm_num)
    have hlog_err : |(1 - Real.log ((((N₀ + t : ℕ) : ℝ) + 1 / 2) / (C_sh : ℝ))) -
        evalPoly (oneSubLogCoeffs Ar Br 26) u| ≤ r0 ^ 26 / (26 * (1 - r0)) := by
      have harg : (((N₀ + t : ℕ) : ℝ) + 1 / 2) / (C_sh : ℝ) = Ar * (1 + r0 * u) := by
        dsimp [Ar, r0, mr, u]; push_cast; field_simp [hCr.ne', hWr.ne', hmr_pos.ne']; ring
      have hAr_pos : 0 < Ar := by dsimp [Ar]; positivity
      have hr0u_abs : |r0 * u| ≤ r0 := by
        rw [abs_mul, abs_of_nonneg hr0_nn]; exact mul_le_of_le_one_right hr0_nn hu
      have hr0u_lt1 : |r0 * u| < 1 := lt_of_le_of_lt hr0u_abs hr0_lt1
      have hlog_split : Real.log ((((N₀ + t : ℕ) : ℝ) + 1 / 2) / (C_sh : ℝ)) =
          Real.log Ar + Real.log (1 + r0 * u) := by
        rw [harg, Real.log_mul hAr_pos.ne' (by linarith [(abs_lt.mp hr0u_lt1).1])]
      have htay := log_one_add_sub_taylor_abs_le hr0u_lt1 24
      have hBrAr : Br / Ar = r0 := by dsimp [Br, Ar, r0, mr]; field_simp [hCr.ne', hmr_pos.ne']
      have hpoly_eq : evalPoly (oneSubLogCoeffs Ar Br 26) u =
          1 - Real.log Ar - ∑ k ∈ Finset.range 25, (-1 : ℝ) ^ k * (r0 * u) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
        rw [evalPoly_oneSubLogCoeffs Ar Br u (by decide), hBrAr]
        have hshift : ∑ k ∈ Finset.Ico (1 : ℕ) 26, ((-1 : ℝ) ^ k * r0 ^ k / (k : ℝ)) * u ^ k =
            -(∑ k ∈ Finset.range 25, (-1 : ℝ) ^ k * (r0 * u) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
          · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ico] at hk₁ hk₂; omega
          · intro j hj; rw [Finset.mem_range] at hj
            exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk
            rw [Finset.mem_Ico] at hk
            have hk1 : k - 1 + 1 = k := by omega
            rw [hk1, mul_pow]
            have hpow : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
              nth_rw 1 [← hk1]; rw [pow_succ]; ring
            rw [hpow]; ring
        rw [hshift]; ring
      rw [hlog_split, hpoly_eq]
      have hrew : (1 - (Real.log Ar + Real.log (1 + r0 * u))) -
          (1 - Real.log Ar - ∑ k ∈ Finset.range 25, (-1 : ℝ) ^ k * (r0 * u) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) =
          -(Real.log (1 + r0 * u) - ∑ k ∈ Finset.range 25, (-1 : ℝ) ^ k * (r0 * u) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by ring
      rw [hrew, abs_neg]
      calc |Real.log (1 + r0 * u) - _|
          ≤ |r0 * u| ^ 26 / (26 * (1 - |r0 * u|)) := by simpa using htay
        _ ≤ r0 ^ 26 / (26 * (1 - r0)) := by
            apply div_le_div₀ (pow_nonneg hr0_nn 26) (pow_le_pow_left₀ (abs_nonneg _) hr0u_abs 26)
              (by linarith) (by linarith)
    have hsq_err := inv_linear_sq_exact_taylor_bound hmr_pos (by positivity : (0 : ℝ) ≤ 2 * (W : ℝ))
      (by dsimp [mr]; exact_mod_cast h2Wlt) hu 26
    have hsq_arg : mr + 2 * (W : ℝ) * u = 2 * ((N₀ + t : ℕ) : ℝ) + 1 := by
      dsimp [mr, u]; push_cast; field_simp [hWr.ne']; ring
    rw [hsq_arg] at hsq_err
    have hsplit_rho : rhoBar C_sh (N₀ + t) - evalPoly pRhoR u =
        (rhoBar C_sh (N₀ + t) - (1 - Real.log ((((N₀ + t : ℕ) : ℝ) + 1 / 2) / (C_sh : ℝ)) +
          1 / (6 * (2 * ((N₀ + t : ℕ) : ℝ) + 1) ^ 2))) +
        ((1 - Real.log ((((N₀ + t : ℕ) : ℝ) + 1 / 2) / (C_sh : ℝ))) -
          evalPoly (oneSubLogCoeffs Ar Br 26) u) +
        (1 / 6 : ℝ) * (1 / (2 * ((N₀ + t : ℕ) : ℝ) + 1) ^ 2 -
          evalPoly (invLinSqCoeffs mr (2 * (W : ℝ)) 26) u) := by
      dsimp [pRhoR]; rw [evalPoly_polyAdd, evalPoly_polyScale]
      have hdiv6 : (1 : ℝ) / (6 * (2 * ((N₀ + t : ℕ) : ℝ) + 1) ^ 2) =
          (1 / 6 : ℝ) * (1 / (2 * ((N₀ + t : ℕ) : ℝ) + 1) ^ 2) := by
        have hne : (2 * ((N₀ + t : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hne]
      rw [hdiv6]; ring
    rw [hsplit_rho]
    have htri1 := abs_add_le
      ((rhoBar C_sh (N₀ + t) - (1 - Real.log ((((N₀ + t : ℕ) : ℝ) + 1 / 2) / (C_sh : ℝ)) +
        1 / (6 * (2 * ((N₀ + t : ℕ) : ℝ) + 1) ^ 2))) +
       ((1 - Real.log ((((N₀ + t : ℕ) : ℝ) + 1 / 2) / (C_sh : ℝ))) -
        evalPoly (oneSubLogCoeffs Ar Br 26) u))
      ((1 / 6 : ℝ) * (1 / (2 * ((N₀ + t : ℕ) : ℝ) + 1) ^ 2 -
        evalPoly (invLinSqCoeffs mr (2 * (W : ℝ)) 26) u))
    have htri2 := abs_add_le
      (rhoBar C_sh (N₀ + t) - (1 - Real.log ((((N₀ + t : ℕ) : ℝ) + 1 / 2) / (C_sh : ℝ)) +
        1 / (6 * (2 * ((N₀ + t : ℕ) : ℝ) + 1) ^ 2)))
      ((1 - Real.log ((((N₀ + t : ℕ) : ℝ) + 1 / 2) / (C_sh : ℝ))) -
        evalPoly (oneSubLogCoeffs Ar Br 26) u)
    have h3 : |(1 / 6 : ℝ) * (1 / (2 * ((N₀ + t : ℕ) : ℝ) + 1) ^ 2 -
        evalPoly (invLinSqCoeffs mr (2 * (W : ℝ)) 26) u)| ≤
        (1 / 6 : ℝ) * ((((26 + 1 : ℕ) : ℝ) - (26 : ℝ) * r0) * r0 ^ 26 / (mr * (1 - r0)) ^ 2) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
      exact mul_le_mul_of_nonneg_left hsq_err (by norm_num)
    exact (htri1.trans (add_le_add (htri2.trans (add_le_add (hem.trans hm_le) hlog_err)) h3)).trans
      heRho_mem.2
  have hrp_ap := hrp.2.2 hu hf1 hf2
  have hmid_eq : evalPoly (midPowPolyReal N₀ W q) u = (trialCellMidpoint (N₀ + t) : ℝ) ^ q :=
    evalPoly_midPowPolyReal hW t
  have htot_ap := htot.2.2 hu hrp_ap (by rw [hmid_eq, sub_self, abs_zero]; simp)
  have hmw : margWeight C_sh (N₀ + t) * (trialCellMidpoint (N₀ + t) : ℝ) ^ q =
      (rhoBar C_sh (N₀ + t) * ((trialMesh : ℝ) * (trialProfileValue (N₀ + t) : ℝ))) *
        (trialCellMidpoint (N₀ + t) : ℝ) ^ q := by unfold margWeight; ring
  rw [hmw]
  have hfin : (W : ℝ) * |(rhoBar C_sh (N₀ + t) * ((trialMesh : ℝ) * (trialProfileValue (N₀ + t) : ℝ))) *
      (trialCellMidpoint (N₀ + t) : ℝ) ^ q - _| ≤
      ((margMidBlockPoly30 C_sh N₀ W logA q).2 : ℝ) / (iScale30 : ℝ) :=
    (mul_le_mul_of_nonneg_left htot_ap hWr.le).trans herr_mem.2
  rw [le_div_iff₀ (mul_pos hWr hs)]
  have hfin2 := (le_div_iff₀ hs).mp hfin
  linarith

/-! ### Endpoint Table Soundness (`mpCommonEnds30` and `shellTailEnds30`) -/

private lemma mpCommon30_side_ok :
    (List.range 44).all (fun i =>
      let blk := margPrefCommonBlocks.getD i (0, 0)
      checkBlock30SideConds blk.1 (blk.2 - blk.1) &&
      decide (blk.1 = (if i = 0 then 0 else (margPrefCommonBlocks.getD (i - 1) (0, 0)).2) ∧
        blk.1 < blk.2 ∧ blk.2 ≤ 46580)) = true := by decide +kernel

private lemma mpTail30_side_ok (shId : ℕ) (hsh : shId < 3) :
    let C_sh := if shId == 0 then 68225 else if shId == 1 then 49152 else 46580
    let n := if shId == 0 then 13 else if shId == 1 then 15 else 14
    let blks := shellTailBlocks30 shId
    (List.range n).all (fun i =>
      let blk := blks.getD i (0, 0, 0, 0)
      let W := blk.2.1 - blk.1
      decide (blk.1 = (if i = 0 then 46580 else (blks.getD (i - 1) (0, 0, 0, 0)).2.1) ∧
        blk.1 < blk.2.1) &&
      (if blk.2.1 ≤ C_sh then checkBlock30SideConds blk.1 W
       else checkMidBlock30SideConds C_sh blk.1 W)) = true := by
  have h0 : (List.range 13).all (fun i =>
      let blk := mpTailBlocks30_0.getD i (0, 0, 0, 0)
      let W := blk.2.1 - blk.1
      decide (blk.1 = (if i = 0 then 46580 else (mpTailBlocks30_0.getD (i - 1) (0, 0, 0, 0)).2.1) ∧
        blk.1 < blk.2.1) &&
      (if blk.2.1 ≤ 68225 then checkBlock30SideConds blk.1 W
       else checkMidBlock30SideConds 68225 blk.1 W)) = true := by decide +kernel
  have h1 : (List.range 15).all (fun i =>
      let blk := mpTailBlocks30_1.getD i (0, 0, 0, 0)
      let W := blk.2.1 - blk.1
      decide (blk.1 = (if i = 0 then 46580 else (mpTailBlocks30_1.getD (i - 1) (0, 0, 0, 0)).2.1) ∧
        blk.1 < blk.2.1) &&
      (if blk.2.1 ≤ 49152 then checkBlock30SideConds blk.1 W
       else checkMidBlock30SideConds 49152 blk.1 W)) = true := by decide +kernel
  have h2 : (List.range 14).all (fun i =>
      let blk := mpTailBlocks30_2.getD i (0, 0, 0, 0)
      let W := blk.2.1 - blk.1
      decide (blk.1 = (if i = 0 then 46580 else (mpTailBlocks30_2.getD (i - 1) (0, 0, 0, 0)).2.1) ∧
        blk.1 < blk.2.1) &&
      (if blk.2.1 ≤ 46580 then checkBlock30SideConds blk.1 W
       else checkMidBlock30SideConds 46580 blk.1 W)) = true := by decide +kernel
  interval_cases shId
  · exact h0
  · exact h1
  · exact h2

lemma mem_margStep30_of_block {C_sh N₀ N₁ q : ℕ} {mp0B : IBox30} {csB : List IBox30} {errHi : ℤ}
    {cs : List ℝ} (hN : N₀ < N₁)
    (hmp0 : mp0B.mem (margPref C_sh q N₀))
    (hcs : PolyMem30 csB cs) (hlen : csB.length ≤ 26)
    (hap : ∀ t ∈ Finset.range (N₁ - N₀),
      |margWeight C_sh (N₀ + t) * (trialCellMidpoint (N₀ + t) : ℝ) ^ q - evalPoly cs ((t : ℝ) / ((N₁ - N₀ : ℕ) : ℝ))| ≤
        (errHi : ℝ) / (((N₁ - N₀ : ℕ) : ℝ) * (iScale30 : ℝ))) :
    ((p30EvalAt1 (prefixIntegratePoly30 mp0B (N₁ - N₀) csB)).widen errHi).mem
      (margPref C_sh q N₁) := by
  have hW : 0 < N₁ - N₀ := by omega
  have hWr : (0 : ℝ) < ((N₁ - N₀ : ℕ) : ℝ) := Nat.cast_pos.mpr hW
  have hp_int := mem_prefixIntegratePoly30 hW hcs hlen hmp0
  have hev := mem_p30EvalAt1 hp_int
  have h1 : (((N₁ - N₀ : ℕ) : ℝ) / ((N₁ - N₀ : ℕ) : ℝ)) = 1 := div_self hWr.ne'
  have hev' : (p30EvalAt1 (prefixIntegratePoly30 mp0B (N₁ - N₀) csB)).mem
      (margPref C_sh q N₀ + ∑ k : Fin cs.length,
        ((cs[k.val]'k.isLt) / ((N₁ - N₀ : ℕ) : ℝ) ^ k.val) *
          evalPoly ((faulhaberRat k.val).map (Rat.cast : ℚ → ℝ)) ((N₁ - N₀ : ℕ) : ℝ)) := by
    have h2 := evalPoly_prefixIntegratePolyReal (mp0 := margPref C_sh q N₀) hW cs ((N₁ - N₀ : ℕ) : ℝ)
    rw [h1] at h2; rwa [h2] at hev
  have hps := prefix_sum_poly_approx26 hW (fun j => margWeight C_sh j * (trialCellMidpoint j : ℝ) ^ q)
    cs (by rw [← hcs.1]; exact hlen) hap (Nat.le_of_lt hN) le_rfl
  have hbd : ((N₁ - N₀ : ℕ) : ℝ) * ((errHi : ℝ) / (((N₁ - N₀ : ℕ) : ℝ) * (iScale30 : ℝ))) =
      (errHi : ℝ) / (iScale30 : ℝ) := by field_simp [hWr.ne']
  rw [hbd] at hps
  exact IBox30.mem_widen hev' hps

lemma mem_mpCommonEnds30 {C_sh : ℕ} (hC : 46580 ≤ C_sh) (i : ℕ) (hi : i ≤ 44) :
    ∀ q < 13, ((mpCommonEnds30.getD i []).getD q (IBox30.ofInt 0)).mem
      (margPref C_sh q (if i = 0 then 0 else (margPrefCommonBlocks.getD (i - 1) (0, 0)).2)) := by
  induction i with
  | zero =>
      intro q hq
      rw [mpCommonEnds30_zero]
      have h0 : margPref C_sh q 0 = 0 := by simp [margPref]
      rw [if_pos rfl, h0]
      have hget : (List.replicate 13 (IBox30.ofInt 0)).getD q (IBox30.ofInt 0) = IBox30.ofInt 0 := by
        rw [List.getD_eq_getElem _ _ (by simpa using hq), List.getElem_replicate]
      rw [hget]; simpa using IBox30.mem_ofInt 0
  | succ i ih =>
      intro q hq
      have hi44 : i < 44 := by omega
      have hstep := checkMpCommon30Step_all hi44
      unfold checkMpCommon30Step at hstep
      rw [Bool.and_eq_true] at hstep
      have hside := List.all_eq_true.mp mpCommon30_side_ok i (List.mem_range.mpr hi44)
      rw [Bool.and_eq_true] at hside
      have hside2 := of_decide_eq_true hside.2
      have hprev := ih (by omega) q hq
      rw [← hside2.1] at hprev
      set blk := margPrefCommonBlocks.getD i (0, 0)
      have hlt := mem_margLtCBlockPoly30 (C_sh := C_sh) (N₀ := blk.1) (W := blk.2 - blk.1) (q := q)
        (by omega) hside.1
      rcases hlt with ⟨cs, hcs, hlen, _, hap⟩
      have hsm := mem_margStep30_of_block hside2.2.1 hprev hcs hlen hap
      have hqchk := of_decide_eq_true (List.all_eq_true.mp hstep.2 q (List.mem_range.mpr hq))
      have hsub : (mpCommonEnds30.getD (i + 1) []).getD q (IBox30.ofInt 0) |>.mem (margPref C_sh q blk.2) := by
        unfold IBox30.mem at hsm ⊢
        have hs : (0 : ℝ) < (iScale30 : ℝ) := by exact_mod_cast iScale30_pos
        constructor
        · exact (div_le_div_of_nonneg_right (by exact_mod_cast hqchk.1) hs.le).trans hsm.1
        · exact hsm.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hqchk.2) hs.le)
      simpa [blk] using hsub

lemma checkMpTail30Step_all (shId i : ℕ) (hsh : shId < 3)
    (hi : i < (if shId == 0 then 13 else if shId == 1 then 15 else 14)) :
    checkMpTail30Step shId (if shId == 0 then 68225 else if shId == 1 then 49152 else 46580) i = true := by
  have h3 : ∀ k < 3, ∀ shId C_sh base,
      (List.range 3).all (fun j => checkMpTail30Step shId C_sh (base + j)) = true →
      checkMpTail30Step shId C_sh (base + k) = true := by
    intro k hk shId C_sh base hall
    exact List.all_eq_true.mp hall k (List.mem_range.mpr hk)
  interval_cases shId
  · simp only [beq_self_eq_true, ↓reduceIte] at hi ⊢
    interval_cases i
    · exact h3 0 (by omega) 0 68225 0 mpTail30_0_ok_0_3
    · exact h3 1 (by omega) 0 68225 0 mpTail30_0_ok_0_3
    · exact h3 2 (by omega) 0 68225 0 mpTail30_0_ok_0_3
    · exact h3 0 (by omega) 0 68225 3 mpTail30_0_ok_3_6
    · exact h3 1 (by omega) 0 68225 3 mpTail30_0_ok_3_6
    · exact h3 2 (by omega) 0 68225 3 mpTail30_0_ok_3_6
    · exact h3 0 (by omega) 0 68225 6 mpTail30_0_ok_6_9
    · exact h3 1 (by omega) 0 68225 6 mpTail30_0_ok_6_9
    · exact h3 2 (by omega) 0 68225 6 mpTail30_0_ok_6_9
    · exact h3 0 (by omega) 0 68225 9 mpTail30_0_ok_9_12
    · exact h3 1 (by omega) 0 68225 9 mpTail30_0_ok_9_12
    · exact h3 2 (by omega) 0 68225 9 mpTail30_0_ok_9_12
    · exact List.all_eq_true.mp mpTail30_0_ok_12_13 0 (List.mem_range.mpr (by omega))
  · simp only [show (1 == 0) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte] at hi ⊢
    interval_cases i
    · exact h3 0 (by omega) 1 49152 0 mpTail30_1_ok_0_3
    · exact h3 1 (by omega) 1 49152 0 mpTail30_1_ok_0_3
    · exact h3 2 (by omega) 1 49152 0 mpTail30_1_ok_0_3
    · exact h3 0 (by omega) 1 49152 3 mpTail30_1_ok_3_6
    · exact h3 1 (by omega) 1 49152 3 mpTail30_1_ok_3_6
    · exact h3 2 (by omega) 1 49152 3 mpTail30_1_ok_3_6
    · exact h3 0 (by omega) 1 49152 6 mpTail30_1_ok_6_9
    · exact h3 1 (by omega) 1 49152 6 mpTail30_1_ok_6_9
    · exact h3 2 (by omega) 1 49152 6 mpTail30_1_ok_6_9
    · exact h3 0 (by omega) 1 49152 9 mpTail30_1_ok_9_12
    · exact h3 1 (by omega) 1 49152 9 mpTail30_1_ok_9_12
    · exact h3 2 (by omega) 1 49152 9 mpTail30_1_ok_9_12
    · exact h3 0 (by omega) 1 49152 12 mpTail30_1_ok_12_15
    · exact h3 1 (by omega) 1 49152 12 mpTail30_1_ok_12_15
    · exact h3 2 (by omega) 1 49152 12 mpTail30_1_ok_12_15
  · simp only [show (2 == 0) = false by decide, show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hi ⊢
    interval_cases i
    · exact h3 0 (by omega) 2 46580 0 mpTail30_2_ok_0_3
    · exact h3 1 (by omega) 2 46580 0 mpTail30_2_ok_0_3
    · exact h3 2 (by omega) 2 46580 0 mpTail30_2_ok_0_3
    · exact h3 0 (by omega) 2 46580 3 mpTail30_2_ok_3_6
    · exact h3 1 (by omega) 2 46580 3 mpTail30_2_ok_3_6
    · exact h3 2 (by omega) 2 46580 3 mpTail30_2_ok_3_6
    · exact h3 0 (by omega) 2 46580 6 mpTail30_2_ok_6_9
    · exact h3 1 (by omega) 2 46580 6 mpTail30_2_ok_6_9
    · exact h3 2 (by omega) 2 46580 6 mpTail30_2_ok_6_9
    · exact h3 0 (by omega) 2 46580 9 mpTail30_2_ok_9_12
    · exact h3 1 (by omega) 2 46580 9 mpTail30_2_ok_9_12
    · exact h3 2 (by omega) 2 46580 9 mpTail30_2_ok_9_12
    · exact List.all_eq_true.mp mpTail30_2_ok_12_14 0 (List.mem_range.mpr (by omega))
    · exact List.all_eq_true.mp mpTail30_2_ok_12_14 1 (List.mem_range.mpr (by omega))

lemma log_mem_of_expTaylor32_check {C_sh N₀ : ℕ} {logLo logHi : ℤ}
    (hC : 0 < C_sh) (hlo0 : 0 ≤ logLo) (hlohi : logLo ≤ logHi) (hhi1 : logHi ≤ iScale30)
    (heLo : (IBox30.mk logLo logLo).expTaylor32.hi ≤ (IBox30.ofRat (2 * (N₀ : ℤ) + 1) (2 * (C_sh : ℤ))).lo)
    (heHi : (IBox30.ofRat (2 * (N₀ : ℤ) + 1) (2 * (C_sh : ℤ))).hi ≤ (IBox30.mk logHi logHi).expTaylor32.lo) :
    (IBox30.mk logLo logHi).mem (Real.log ((2 * (N₀ : ℝ) + 1) / (2 * (C_sh : ℝ)))) := by
  have hs : (0 : ℝ) < (iScale30 : ℝ) := by exact_mod_cast iScale30_pos
  have htarget : (IBox30.ofRat (2 * (N₀ : ℤ) + 1) (2 * (C_sh : ℤ))).mem
      ((2 * (N₀ : ℝ) + 1) / (2 * (C_sh : ℝ))) := by
    have h1 := IBox30.mem_ofRat (2 * (N₀ : ℤ) + 1) (by omega : (0 : ℤ) < 2 * (C_sh : ℤ))
    convert h1 using 1; push_cast; ring
  have huLo0 : (0 : ℝ) ≤ (logLo : ℝ) / (iScale30 : ℝ) := div_nonneg (by exact_mod_cast hlo0) hs.le
  have huLo1 : (logLo : ℝ) / (iScale30 : ℝ) ≤ 1 := (div_le_one hs).mpr (by exact_mod_cast (hlohi.trans hhi1))
  have huHi0 : (0 : ℝ) ≤ (logHi : ℝ) / (iScale30 : ℝ) := div_nonneg (by exact_mod_cast (hlo0.trans hlohi)) hs.le
  have huHi1 : (logHi : ℝ) / (iScale30 : ℝ) ≤ 1 := (div_le_one hs).mpr (by exact_mod_cast hhi1)
  have hmLo := IBox30.mem_expTaylor32 huLo0 huLo1 (⟨le_rfl, le_rfl⟩ : (IBox30.mk logLo logLo).mem ((logLo : ℝ) / (iScale30 : ℝ)))
  have hmHi := IBox30.mem_expTaylor32 huHi0 huHi1 (⟨le_rfl, le_rfl⟩ : (IBox30.mk logHi logHi).mem ((logHi : ℝ) / (iScale30 : ℝ)))
  have h1 : Real.exp ((logLo : ℝ) / (iScale30 : ℝ)) ≤ (2 * (N₀ : ℝ) + 1) / (2 * (C_sh : ℝ)) :=
    hmLo.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast heLo) hs.le).trans htarget.1)
  have h2 : (2 * (N₀ : ℝ) + 1) / (2 * (C_sh : ℝ)) ≤ Real.exp ((logHi : ℝ) / (iScale30 : ℝ)) :=
    htarget.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast heHi) hs.le).trans hmHi.1)
  have hpos : (0 : ℝ) < (2 * (N₀ : ℝ) + 1) / (2 * (C_sh : ℝ)) := by positivity
  constructor
  · rw [← Real.log_exp ((logLo : ℝ) / (iScale30 : ℝ))]
    exact Real.log_le_log (Real.exp_pos _) h1
  · rw [← Real.log_exp ((logHi : ℝ) / (iScale30 : ℝ))]
    exact Real.log_le_log hpos h2

lemma mem_shellTailEnds30 (shId i : ℕ) (hsh : shId < 3)
    (hi : i ≤ (if shId == 0 then 13 else if shId == 1 then 15 else 14)) :
    let C_sh := if shId == 0 then 68225 else if shId == 1 then 49152 else 46580
    ∀ q < 13, (((shellTailEnds30 shId).getD i []).getD q (IBox30.ofInt 0)).mem
      (margPref C_sh q (if i = 0 then 46580 else ((shellTailBlocks30 shId).getD (i - 1) (0, 0, 0, 0)).2.1)) := by
  dsimp only
  set C_sh := if shId == 0 then 68225 else if shId == 1 then 49152 else 46580
  have hC46 : 46580 ≤ C_sh := by dsimp [C_sh]; split_ifs <;> omega
  induction i with
  | zero =>
      intro q hq
      have hinit : (shellTailEnds30 shId).getD 0 [] = mpCommonEnds30.getD 44 [] := by
        interval_cases shId
        · exact mpTailEnds30_0_init
        · exact mpTailEnds30_1_init
        · exact mpTailEnds30_2_init
      rw [hinit, if_pos rfl]
      have hlast : (margPrefCommonBlocks.getD 43 (0, 0)).2 = 46580 := by decide
      have hm := mem_mpCommonEnds30 hC46 44 le_rfl q hq
      simp only [show (44 = 0) = False by decide, ↓reduceIte, show 44 - 1 = 43 by rfl] at hm
      rwa [hlast] at hm
  | succ i ih =>
      intro q hq
      have hilt : i < (if shId == 0 then 13 else if shId == 1 then 15 else 14) := by omega
      have hstep := checkMpTail30Step_all shId i hsh hilt
      have hside := List.all_eq_true.mp (mpTail30_side_ok shId hsh) i (List.mem_range.mpr hilt)
      rw [Bool.and_eq_true] at hside
      have hside1 := of_decide_eq_true hside.1
      have hprev := ih (by omega) q hq
      rw [← hside1.1] at hprev
      set blk := (shellTailBlocks30 shId).getD i (0, 0, 0, 0)
      unfold checkMpTail30Step at hstep
      dsimp only at hstep
      by_cases hleC : blk.2.1 ≤ C_sh
      · have hleC_step : ((shellTailBlocks30 shId).getD i (0, 0, 0, 0)).2.1 ≤
            (if shId == 0 then 68225 else if shId == 1 then 49152 else 46580) := hleC
        have hleC_side : blk.2.1 ≤ (if shId == 0 then 68225 else if shId == 1 then 49152 else 46580) := hleC
        simp only [hleC_step, ↓reduceIte] at hstep
        simp only [hleC_side, ↓reduceIte] at hside
        rw [Bool.and_eq_true] at hstep
        have hlt := mem_margLtCBlockPoly30 (C_sh := C_sh) (N₀ := blk.1) (W := blk.2.1 - blk.1) (q := q)
          (by omega) hside.2
        rcases hlt with ⟨cs, hcs, hlen, _, hap⟩
        have hsm := mem_margStep30_of_block hside1.2 hprev hcs hlen hap
        have hqchk := of_decide_eq_true (List.all_eq_true.mp hstep.2 q (List.mem_range.mpr hq))
        have hsub : (((shellTailEnds30 shId).getD (i + 1) []).getD q (IBox30.ofInt 0)).mem
            (margPref C_sh q blk.2.1) := by
          unfold IBox30.mem at hsm ⊢
          have hs : (0 : ℝ) < (iScale30 : ℝ) := by exact_mod_cast iScale30_pos
          constructor
          · exact (div_le_div_of_nonneg_right (by exact_mod_cast hqchk.1) hs.le).trans hsm.1
          · exact hsm.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hqchk.2) hs.le)
        simpa [blk] using hsub
      · have hleC_step : ¬ ((shellTailBlocks30 shId).getD i (0, 0, 0, 0)).2.1 ≤
            (if shId == 0 then 68225 else if shId == 1 then 49152 else 46580) := hleC
        have hleC_side : ¬ blk.2.1 ≤ (if shId == 0 then 68225 else if shId == 1 then 49152 else 46580) := hleC
        simp only [hleC_step, ↓reduceIte] at hstep
        simp only [hleC_side, ↓reduceIte] at hside
        rw [Bool.and_eq_true, Bool.and_eq_true] at hstep
        have hlogOk := of_decide_eq_true hstep.1.2
        rcases hlogOk with ⟨_, hlo0, hlohi, hhi1, heLo, heHi⟩
        have hlogM := log_mem_of_expTaylor32_check (by omega : 0 < C_sh) hlo0 hlohi hhi1 heLo heHi
        have hmid := mem_margMidBlockPoly30 (C_sh := C_sh) (N₀ := blk.1) (W := blk.2.1 - blk.1) (q := q)
          hlogM hside.2
        rcases hmid with ⟨cs, hcs, hlen, _, hap⟩
        have hsm := mem_margStep30_of_block hside1.2 hprev hcs hlen hap
        have hqchk := of_decide_eq_true (List.all_eq_true.mp hstep.2 q (List.mem_range.mpr hq))
        have hsub : (((shellTailEnds30 shId).getD (i + 1) []).getD q (IBox30.ofInt 0)).mem
            (margPref C_sh q blk.2.1) := by
          unfold IBox30.mem at hsm ⊢
          have hs : (0 : ℝ) < (iScale30 : ℝ) := by exact_mod_cast iScale30_pos
          constructor
          · exact (div_le_div_of_nonneg_right (by exact_mod_cast hqchk.1) hs.le).trans hsm.1
          · exact hsm.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hqchk.2) hs.le)
        simpa [blk] using hsub

lemma mpCommon30_side_at {i : ℕ} (hi : i < 44) :
    let blk := margPrefCommonBlocks.getD i (0, 0)
    checkBlock30SideConds blk.1 (blk.2 - blk.1) = true ∧
    blk.1 = (if i = 0 then 0 else (margPrefCommonBlocks.getD (i - 1) (0, 0)).2) ∧
    blk.1 < blk.2 ∧ blk.2 ≤ 46580 := by
  have h := List.all_eq_true.mp mpCommon30_side_ok i (List.mem_range.mpr hi)
  rw [Bool.and_eq_true] at h
  exact ⟨h.1, of_decide_eq_true h.2⟩

lemma mpTail30_side_at {shId i : ℕ} (hsh : shId < 3)
    (hi : i < (if shId == 0 then 13 else if shId == 1 then 15 else 14)) :
    let C_sh := if shId == 0 then 68225 else if shId == 1 then 49152 else 46580
    let blks := shellTailBlocks30 shId
    let blk := blks.getD i (0, 0, 0, 0)
    let W := blk.2.1 - blk.1
    blk.1 = (if i = 0 then 46580 else (blks.getD (i - 1) (0, 0, 0, 0)).2.1) ∧
    blk.1 < blk.2.1 ∧
    (if blk.2.1 ≤ C_sh then checkBlock30SideConds blk.1 W = true
     else checkMidBlock30SideConds C_sh blk.1 W = true ∧
       (IBox30.mk blk.2.2.1 blk.2.2.2).mem (Real.log ((2 * (blk.1 : ℝ) + 1) / (2 * (C_sh : ℝ))))) := by
  have hside := List.all_eq_true.mp (mpTail30_side_ok shId hsh) i (List.mem_range.mpr hi)
  rw [Bool.and_eq_true] at hside
  have h1 := of_decide_eq_true hside.1
  refine ⟨h1.1, h1.2, ?_⟩
  set C_sh := if shId == 0 then 68225 else if shId == 1 then 49152 else 46580
  set blk := (shellTailBlocks30 shId).getD i (0, 0, 0, 0)
  by_cases hleC : blk.2.1 ≤ C_sh
  · simp only [hleC, ↓reduceIte] at hside ⊢; exact hside.2
  · simp only [hleC, ↓reduceIte] at hside ⊢
    refine ⟨hside.2, ?_⟩
    have hstep := checkMpTail30Step_all shId i hsh hi
    unfold checkMpTail30Step at hstep
    dsimp only [blk, C_sh] at hleC
    simp only [hleC, ↓reduceIte] at hstep
    rw [Bool.and_eq_true, Bool.and_eq_true] at hstep
    have hlogOk := of_decide_eq_true hstep.1.2
    rcases hlogOk with ⟨_, hlo0, hlohi, hhi1, heLo, heHi⟩
    exact log_mem_of_expTaylor32_check (by dsimp [C_sh]; split_ifs <;> omega) hlo0 hlohi hhi1 heLo heHi

end TrialJCertMargPref30Sound

end PrimeGap186
