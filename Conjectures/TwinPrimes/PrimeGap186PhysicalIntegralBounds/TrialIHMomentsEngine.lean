import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHAnalytic

open scoped BigOperators

namespace PrimeGap186

section MomentCertificationEngine

/-- Exact `IBox2` enclosure of `Real.log (p / q)` for `0 < q ≤ p ≤ 2 * q` via
`log((1+u)/(1-u)) = 2 * ∑_{k<19} u^{2k+1} / (2k+1)` where `u = (p - q) / (p + q) ∈ [0, 1/3]`. -/
def logRat2Aux (u2 : IBox2) : ℕ → ℕ → IBox2 → IBox2 → IBox2
  | 0, _, _, acc => acc
  | rem + 1, k, cur, acc =>
      let term := cur.divNat (2 * k + 1)
      logRat2Aux u2 rem (k + 1) (cur.mulFast u2) (acc.add term)

def IBox2.logRat2 (p q : ℤ) : IBox2 :=
  let u := IBox2.ofRat (p - q) (p + q)
  let u2 := u.mulFast u
  let s := logRat2Aux u2 20 0 u (IBox2.ofInt 0)
  (s.add s).widen 1

private lemma mem_logRat2Aux {u : ℝ} {u2 : IBox2} (hu2 : u2.mem (u ^ 2)) :
    ∀ (rem k : ℕ) (cur acc : IBox2) (accVal : ℝ),
      cur.mem (u ^ (2 * k + 1)) → acc.mem accVal →
      (logRat2Aux u2 rem k cur acc).mem
        (accVal + ∑ i ∈ Finset.range rem, u ^ (2 * (k + i) + 1) / ((2 * (k + i) + 1 : ℕ) : ℝ))
  | 0, _, _, _, _, _, hacc => by
      simp only [logRat2Aux, Finset.range_zero, Finset.sum_empty, add_zero]; exact hacc
  | rem + 1, k, cur, acc, accVal, hcur, hacc => by
      simp only [logRat2Aux]
      have hterm : (cur.divNat (2 * k + 1)).mem (u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) :=
        IBox2.mem_divNat (by omega) hcur
      have hnext : (cur.mulFast u2).mem (u ^ (2 * (k + 1) + 1)) := by
        have h1 := IBox2.mem_mulFast hcur hu2
        have hp : u ^ (2 * k + 1) * u ^ 2 = u ^ (2 * (k + 1) + 1) := by
          rw [← pow_add]; exact congrArg (u ^ ·) (by omega)
        rwa [hp] at h1
      have ih := mem_logRat2Aux hu2 rem (k + 1) (cur.mulFast u2) (acc.add (cur.divNat (2 * k + 1)))
        (accVal + u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) hnext (IBox2.mem_add hacc hterm)
      have hsum : accVal + ∑ i ∈ Finset.range (rem + 1),
          u ^ (2 * (k + i) + 1) / ((2 * (k + i) + 1 : ℕ) : ℝ) =
          (accVal + u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) +
          ∑ i ∈ Finset.range rem, u ^ (2 * (k + 1 + i) + 1) / ((2 * (k + 1 + i) + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_range_succ']
        simp only [add_zero]
        have hc : ∑ i ∈ Finset.range rem,
            u ^ (2 * (k + (i + 1)) + 1) / ((2 * (k + (i + 1)) + 1 : ℕ) : ℝ) =
            ∑ i ∈ Finset.range rem,
              u ^ (2 * (k + 1 + i) + 1) / ((2 * (k + 1 + i) + 1 : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hi : k + (i + 1) = k + 1 + i := by omega
          rw [hi]
        rw [hc]; ring
      rwa [hsum]

lemma IBox2.mem_logRat2 {p q : ℤ} (hq : 0 < q) (hpq : q ≤ p) (hp2q : p ≤ 2 * q) :
    (IBox2.logRat2 p q).mem (Real.log ((p : ℝ) / (q : ℝ))) := by
  unfold IBox2.logRat2
  have hden : 0 < p + q := by omega
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpr : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le hq hpq)
  have hpqr : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by linarith
  set u : ℝ := ((p : ℝ) - (q : ℝ)) / ((p : ℝ) + (q : ℝ))
  have hu0 : 0 ≤ u := by
    dsimp [u]; apply div_nonneg _ hpqr.le
    have : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpq
    linarith
  have hu13 : u ≤ 1 / 3 := by
    dsimp [u]; rw [div_le_div_iff₀ hpqr (by norm_num)]
    have : (p : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hp2q
    linarith
  have hu_box : (IBox2.ofRat (p - q) (p + q)).mem u := by
    have h1 := IBox2.mem_ofRat (p - q) hden
    have heq : ((p - q : ℤ) : ℝ) / ((p + q : ℤ) : ℝ) = u := by dsimp [u]; push_cast; rfl
    rwa [heq] at h1
  have hu2_box : ((IBox2.ofRat (p - q) (p + q)).mulFast (IBox2.ofRat (p - q) (p + q))).mem (u ^ 2) := by
    rw [sq]; exact IBox2.mem_mulFast hu_box hu_box
  have haux := mem_logRat2Aux hu2_box 20 0 (IBox2.ofRat (p - q) (p + q)) (IBox2.ofInt 0) 0
    (by simpa only [mul_zero, zero_add, pow_one] using hu_box)
    (by simpa only [Int.cast_zero] using IBox2.mem_ofInt 0)
  simp only [zero_add] at haux
  have h2s := IBox2.mem_add haux haux
  have hlog_eq : Real.log ((p : ℝ) / (q : ℝ)) = Real.log (1 + u) - Real.log (1 - u) := by
    have h1u : 0 < 1 + u := by linarith
    have hmu : 0 < 1 - u := by linarith
    rw [← Real.log_div h1u.ne' hmu.ne']
    congr 1
    dsimp [u]; field_simp [hpqr.ne', hqr.ne']; ring
  have hb1 := log_one_add_sub_taylor_abs_le (x := u) (by rw [abs_of_nonneg hu0]; linarith) 39
  have hb2 := log_one_add_sub_taylor_abs_le (x := -u) (by rw [abs_neg, abs_of_nonneg hu0]; linarith) 39
  have hsum_pair :
      (∑ k ∈ Finset.range 40, (-1 : ℝ) ^ k * u ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) -
      (∑ k ∈ Finset.range 40, (-1 : ℝ) ^ k * (-u) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) =
      (∑ i ∈ Finset.range 20, u ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) +
      (∑ i ∈ Finset.range 20, u ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) := by
    rw [← Finset.sum_sub_distrib, ← two_mul]
    have heven_odd : ∀ n : ℕ,
        ∑ k ∈ Finset.range (2 * n),
          ((-1 : ℝ) ^ k * u ^ (k + 1) / ((k + 1 : ℕ) : ℝ) -
            (-1 : ℝ) ^ k * (-u) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) =
        2 * ∑ i ∈ Finset.range n, u ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
          have h1 : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
          have h2 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, h1]; ring
          have h3 : (-u) ^ (2 * m + 1) = -(u ^ (2 * m + 1)) := by
            rw [neg_eq_neg_one_mul, mul_pow, h2]; ring
          have h4 : (-u) ^ (2 * m + 1 + 1) = u ^ (2 * m + 1 + 1) := by
            rw [neg_eq_neg_one_mul, mul_pow, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
              pow_mul]; norm_num
          rw [h1, h2, h3, h4]; ring
    exact heven_odd 20
  have herr_tot : |Real.log ((p : ℝ) / (q : ℝ)) -
      ((∑ i ∈ Finset.range 20, u ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) +
       (∑ i ∈ Finset.range 20, u ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)))| ≤
      ((1 : ℤ) : ℝ) / (iScale2 : ℝ) := by
    rw [hlog_eq, ← hsum_pair]
    have hsplit : (Real.log (1 + u) - Real.log (1 - u)) -
        ((∑ k ∈ Finset.range 40, (-1 : ℝ) ^ k * u ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) -
         (∑ k ∈ Finset.range 40, (-1 : ℝ) ^ k * (-u) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) =
        (Real.log (1 + u) - ∑ k ∈ Finset.range 40, (-1 : ℝ) ^ k * u ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) -
        (Real.log (1 + -u) - ∑ k ∈ Finset.range 40, (-1 : ℝ) ^ k * (-u) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
      rw [← sub_eq_add_neg]; ring
    rw [hsplit]
    have habs_u : |u| = u := abs_of_nonneg hu0
    have habs_nu : |-u| = u := by rw [abs_neg, habs_u]
    rw [habs_u] at hb1; rw [habs_nu] at hb2
    have hbound : u ^ 41 / (41 * (1 - u)) + u ^ 41 / (41 * (1 - u)) ≤ ((1 : ℤ) : ℝ) / (iScale2 : ℝ) := by
      have hp := pow_le_pow_left₀ hu0 hu13 41
      have hden_ge : 41 * (2 / 3 : ℝ) ≤ 41 * (1 - u) := by linarith
      have hdiv : u ^ 41 / (41 * (1 - u)) ≤ (1 / 3 : ℝ) ^ 41 / (41 * (2 / 3 : ℝ)) :=
        div_le_div₀ (by positivity) hp (by norm_num) hden_ge
      have hnum : (1 / 3 : ℝ) ^ 41 / (41 * (2 / 3 : ℝ)) + (1 / 3 : ℝ) ^ 41 / (41 * (2 / 3 : ℝ)) ≤
          ((1 : ℤ) : ℝ) / (iScale2 : ℝ) := by
        unfold iScale2; push_cast; norm_num
      linarith
    have h41 : ((39 + 2 : ℕ) : ℝ) = 41 := by norm_num
    rw [h41] at hb1 hb2
    exact (abs_sub _ _).trans (by linarith)
  exact IBox2.mem_widen h2s herr_tot

/-- Check whether `computed` is contained inside `target` elementwise (`target.lo ≤ computed.lo` and `computed.hi ≤ target.hi`). -/
def checkBoxSub (computed target : IBox2) : Bool :=
  intLeB target.lo computed.lo && intLeB computed.hi target.hi

def checkBoxListSub : List IBox2 → List IBox2 → Bool
  | [], [] => true
  | a :: as, b :: bs => checkBoxSub a b && checkBoxListSub as bs
  | _, _ => false

lemma mem_of_checkBoxSub {x : ℝ} {computed target : IBox2}
    (hc : computed.mem x) (hsub : checkBoxSub computed target = true) :
    target.mem x := by
  unfold checkBoxSub at hsub
  rw [Bool.and_eq_true, intLeB_eq_true_iff, intLeB_eq_true_iff] at hsub
  have hs : (0 : ℝ) < (iScale2 : ℝ) := iScale2_pos
  exact ⟨(div_le_div_of_nonneg_right (Int.cast_le.mpr hsub.1) hs.le).trans hc.1,
    hc.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hsub.2) hs.le)⟩

lemma checkBoxListSub_length :
    ∀ (a b : List IBox2), checkBoxListSub a b = true → a.length = b.length
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
      unfold checkBoxListSub at h
      rw [Bool.and_eq_true] at h
      simp [checkBoxListSub_length as bs h.2]
  | [], _ :: _, h => by simp [checkBoxListSub] at h
  | _ :: _, [], h => by simp [checkBoxListSub] at h

lemma mem_of_checkBoxListSub {f : ℕ → ℝ} :
    ∀ (computed target : List IBox2) (off : ℕ),
      checkBoxListSub computed target = true →
      (∀ i (hi : i < computed.length), (computed[i]'hi).mem (f (off + i))) →
      ∀ i (hi : i < target.length), (target[i]'hi).mem (f (off + i))
  | [], [], _, _, _, i, hi => by simp at hi
  | a :: as, b :: bs, off, hsub, hcomp, 0, _ => by
      unfold checkBoxListSub at hsub
      rw [Bool.and_eq_true] at hsub
      exact mem_of_checkBoxSub (hcomp 0 (Nat.succ_pos _)) hsub.1
  | a :: as, b :: bs, off, hsub, hcomp, i + 1, hi => by
      unfold checkBoxListSub at hsub
      rw [Bool.and_eq_true] at hsub
      have hcomp' : ∀ j (hj : j < as.length), (as[j]'hj).mem (f ((off + 1) + j)) := by
        intro j hj
        have h := hcomp (j + 1) (Nat.succ_lt_succ hj)
        have hidx : off + (j + 1) = (off + 1) + j := by omega
        rwa [hidx] at h
      have ih := mem_of_checkBoxListSub as bs (off + 1) hsub.2 hcomp' i (by simp at hi; omega)
      have hidx : (off + 1) + i = off + (i + 1) := by omega
      rwa [hidx] at ih
  | [], _ :: _, _, hsub, _, _, _ => by simp [checkBoxListSub] at hsub
  | _ :: _, [], _, hsub, _, _, _ => by simp [checkBoxListSub] at hsub

lemma checkBoxListSub_sound {computed target : List IBox2}
    (h : checkBoxListSub computed target = true) :
    computed.length = target.length ∧
    ∀ p (hp : p < computed.length) (x : ℝ),
      (computed[p]'hp).mem x → (target[p]'(by rw [← checkBoxListSub_length _ _ h]; exact hp)).mem x := by
  refine ⟨checkBoxListSub_length _ _ h, ?_⟩
  intro p hp x hx
  have hgo : ∀ (a b : List IBox2), checkBoxListSub a b = true →
      ∀ i (hi : i < a.length) (hi' : i < b.length), (a[i]'hi).mem x → (b[i]'hi').mem x := by
    intro a
    induction a with
    | nil => intro b _ i hi; simp at hi
    | cons a as ih =>
        intro b hsub i hi hi' hmem
        cases b with
        | nil => simp [checkBoxListSub] at hsub
        | cons b bs =>
            unfold checkBoxListSub at hsub
            rw [Bool.and_eq_true] at hsub
            cases i with
            | zero => exact mem_of_checkBoxSub hmem hsub.1
            | succ i => exact ih bs hsub.2 i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi') hmem
  exact hgo computed target h p hp _ hx

private lemma fdivNat_le_div_real2 (a : ℤ) {d : ℕ} (hd : 0 < d) :
    ((fdivNat a d : ℤ) : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_z : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr hd
  rw [le_div_iff₀ hd_r, fdivNat_eq_ediv a hd]
  have h : (a / (d : ℤ)) * (d : ℤ) ≤ a := Int.ediv_mul_le a hd_z.ne'
  exact_mod_cast h

private lemma div_real_le_cdivNat2 (a : ℤ) {d : ℕ} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ ((cdivNat a d : ℤ) : ℝ) := by
  have h := fdivNat_le_div_real2 (-a) hd
  have hc : ((cdivNat a d : ℤ) : ℝ) = -((fdivNat (-a) d : ℤ) : ℝ) := by
    unfold cdivNat; push_cast; rfl
  rw [hc]
  push_cast at h
  linarith [neg_div (d : ℝ) (a : ℝ)]

private lemma mul_mem_quad_bounds2 {x y a₁ a₂ b₁ b₂ : ℝ}
    (hx₁ : a₁ ≤ x) (hx₂ : x ≤ a₂) (hy₁ : b₁ ≤ y) (hy₂ : y ≤ b₂) :
    min (min (a₁ * b₁) (a₁ * b₂)) (min (a₂ * b₁) (a₂ * b₂)) ≤ x * y ∧
    x * y ≤ max (max (a₁ * b₁) (a₁ * b₂)) (max (a₂ * b₁) (a₂ * b₂)) := by
  constructor
  · by_cases hy : 0 ≤ y
    · have h1 : a₁ * y ≤ x * y := mul_le_mul_of_nonneg_right hx₁ hy
      have h2 : min (a₁ * b₁) (a₁ * b₂) ≤ a₁ * y := by
        by_cases ha : 0 ≤ a₁
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy₁ ha)
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy₂ (le_of_not_ge ha))
      exact ((min_le_left _ _).trans h2).trans h1
    · have h1 : a₂ * y ≤ x * y := mul_le_mul_of_nonpos_right hx₂ (le_of_not_ge hy)
      have h2 : min (a₂ * b₁) (a₂ * b₂) ≤ a₂ * y := by
        by_cases ha : 0 ≤ a₂
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy₁ ha)
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy₂ (le_of_not_ge ha))
      exact ((min_le_right _ _).trans h2).trans h1
  · by_cases hy : 0 ≤ y
    · have h1 : x * y ≤ a₂ * y := mul_le_mul_of_nonneg_right hx₂ hy
      have h2 : a₂ * y ≤ max (a₂ * b₁) (a₂ * b₂) := by
        by_cases ha : 0 ≤ a₂
        · exact (mul_le_mul_of_nonneg_left hy₂ ha).trans (le_max_right _ _)
        · exact (mul_le_mul_of_nonpos_left hy₁ (le_of_not_ge ha)).trans (le_max_left _ _)
      exact h1.trans (h2.trans (le_max_right _ _))
    · have h1 : x * y ≤ a₁ * y := mul_le_mul_of_nonpos_right hx₁ (le_of_not_ge hy)
      have h2 : a₁ * y ≤ max (a₁ * b₁) (a₁ * b₂) := by
        by_cases ha : 0 ≤ a₁
        · exact (mul_le_mul_of_nonneg_left hy₂ ha).trans (le_max_right _ _)
        · exact (mul_le_mul_of_nonpos_left hy₁ (le_of_not_ge ha)).trans (le_max_left _ _)
      exact h1.trans (h2.trans (le_max_left _ _))

/-- Real-real unscaled interval dot product `∑ a_i * b_i` with ONE division by `iScale2`. -/
def dotIBoxIBox2Aux : List IBox2 → List IBox2 → ℤ → ℤ → IBox2
  | a :: as, b :: bs, lo, hi =>
      let p1 := a.lo * b.lo; let p2 := a.lo * b.hi
      let p3 := a.hi * b.lo; let p4 := a.hi * b.hi
      dotIBoxIBox2Aux as bs
        (lo + intMinFast (intMinFast p1 p2) (intMinFast p3 p4))
        (hi + intMaxFast (intMaxFast p1 p2) (intMaxFast p3 p4))
  | _, _, lo, hi => ⟨fdivNat lo iScale2Nat, cdivNat hi iScale2Nat⟩

def dotIBoxIBox2 (a b : List IBox2) : IBox2 :=
  dotIBoxIBox2Aux a b 0 0

private lemma mem_dotIBoxIBox2Aux :
    ∀ (as bs : List IBox2) (xs ys : List ℝ) (lo hi : ℤ) (acc : ℝ)
      (_hlen : as.length = bs.length) (hxlen : xs.length = as.length) (hylen : ys.length = bs.length),
      (∀ i (h : i < as.length), (as[i]'h).mem (xs[i]'(by omega))) →
      (∀ i (h : i < bs.length), (bs[i]'h).mem (ys[i]'(by omega))) →
      (lo : ℝ) / ((iScale2 : ℝ) * (iScale2 : ℝ)) ≤ acc →
      acc ≤ (hi : ℝ) / ((iScale2 : ℝ) * (iScale2 : ℝ)) →
      (dotIBoxIBox2Aux as bs lo hi).mem
        (acc + ∑ i ∈ Finset.range as.length, xs.getD i 0 * ys.getD i 0)
  | [], [], [], [], lo, hi, acc, _, _, _, _, _, hlo, hhi => by
      simp only [dotIBoxIBox2Aux, List.length_nil, Finset.range_zero, Finset.sum_empty, add_zero]
      have hs : (0 : ℝ) < (iScale2 : ℝ) := iScale2_pos
      have hs_nat : ((iScale2Nat : ℕ) : ℝ) = (iScale2 : ℝ) := by unfold iScale2Nat iScale2; norm_num
      constructor
      · have h := fdivNat_le_div_real2 lo iScale2Nat_pos
        rw [hs_nat] at h
        have hd := div_le_div_of_nonneg_right h hs.le
        rw [div_div] at hd; exact hd.trans hlo
      · have h := div_real_le_cdivNat2 hi iScale2Nat_pos
        rw [hs_nat] at h
        have hd := div_le_div_of_nonneg_right h hs.le
        rw [div_div] at hd; exact hhi.trans hd
  | a :: as, b :: bs, x :: xs, y :: ys, lo, hi, acc, hlen, hxlen, hylen, has, hbs, hlo, hhi => by
      simp only [dotIBoxIBox2Aux, intMinFast_eq, intMaxFast_eq]
      have hs : (0 : ℝ) < (iScale2 : ℝ) := iScale2_pos
      have hs2 : (0 : ℝ) ≤ (iScale2 : ℝ) * (iScale2 : ℝ) := (mul_pos hs hs).le
      have ha0 : a.mem x := by simpa using has 0 (Nat.succ_pos _)
      have hb0 : b.mem y := by simpa using hbs 0 (Nat.succ_pos _)
      have hq := mul_mem_quad_bounds2 ha0.1 ha0.2 hb0.1 hb0.2
      set dlo : ℤ := min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))
      set dhi : ℤ := max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))
      have hd1 : (dlo : ℝ) / ((iScale2 : ℝ) * (iScale2 : ℝ)) ≤ x * y := by
        refine le_trans ?_ hq.1
        dsimp [dlo]
        refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;>
          (rw [div_mul_div_comm]; apply div_le_div_of_nonneg_right _ hs2; push_cast)
        · exact (min_le_left _ _).trans (min_le_left _ _)
        · exact (min_le_left _ _).trans (min_le_right _ _)
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact (min_le_right _ _).trans (min_le_right _ _)
      have hd2 : x * y ≤ (dhi : ℝ) / ((iScale2 : ℝ) * (iScale2 : ℝ)) := by
        refine le_trans hq.2 ?_
        dsimp [dhi]
        refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
          (rw [div_mul_div_comm]; apply div_le_div_of_nonneg_right _ hs2; push_cast)
        · exact (le_max_left _ _).trans (le_max_left _ _)
        · exact (le_max_right _ _).trans (le_max_left _ _)
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _)
      have ih := mem_dotIBoxIBox2Aux as bs xs ys (lo + dlo) (hi + dhi) (acc + x * y)
        (by simp at hlen; exact hlen) (by simp at hxlen; exact hxlen) (by simp at hylen; exact hylen)
        (fun i h => by simpa using has (i + 1) (Nat.succ_lt_succ h))
        (fun i h => by simpa using hbs (i + 1) (Nat.succ_lt_succ h))
        (by push_cast; rw [add_div]; exact add_le_add hlo hd1)
        (by push_cast; rw [add_div]; exact add_le_add hhi hd2)
      have hsum : acc + ∑ i ∈ Finset.range (a :: as).length,
          (x :: xs).getD i 0 * (y :: ys).getD i 0 =
          (acc + x * y) + ∑ i ∈ Finset.range as.length, xs.getD i 0 * ys.getD i 0 := by
        simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]
        ring
      rwa [hsum]
  | [], _ :: _, _, _, _, _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, _ :: _, [], _, _, _, _, _, hxlen, _, _, _, _, _ => by simp at hxlen
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, hylen, _, _, _, _ => by simp at hylen

lemma mem_dotIBoxIBox2 {as bs : List IBox2} {f g : ℕ → ℝ} {n : ℕ}
    (ha_len : as.length = n) (hb_len : bs.length = n)
    (has : ∀ i (hi : i < n), (as[i]'(by omega)).mem (f i))
    (hbs : ∀ i (hi : i < n), (bs[i]'(by omega)).mem (g i)) :
    (dotIBoxIBox2 as bs).mem (∑ i ∈ Finset.range n, f i * g i) := by
  unfold dotIBoxIBox2
  set xs := (List.range n).map f
  set ys := (List.range n).map g
  have h := mem_dotIBoxIBox2Aux as bs xs ys 0 0 0
    (by omega) (by simp [xs, ha_len]) (by simp [ys, hb_len])
    (fun i hi => by
      have hi' : i < n := by omega
      have hget : xs[i]'(by simp [xs]; omega) = f i := by simp [xs]
      rw [hget]; exact has i hi')
    (fun i hi => by
      have hi' : i < n := by omega
      have hget : ys[i]'(by simp [ys]; omega) = g i := by simp [ys]
      rw [hget]; exact hbs i hi')
    (by simp) (by simp)
  have hsum : (0 : ℝ) + ∑ i ∈ Finset.range as.length, xs.getD i 0 * ys.getD i 0 =
      ∑ i ∈ Finset.range n, f i * g i := by
    rw [zero_add, ha_len]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    have hx : xs.getD i 0 = f i := by
      rw [List.getD_eq_getElem _ _ (by simp [xs]; exact hi)]; simp [xs]
    have hy : ys.getD i 0 = g i := by
      rw [List.getD_eq_getElem _ _ (by simp [ys]; exact hi)]; simp [ys]
    rw [hx, hy]
  rwa [hsum] at h

/-- Elementwise addition of two `List IBox2` of the same length. -/
def addBoxLists : List IBox2 → List IBox2 → List IBox2
  | a :: as, b :: bs => a.add b :: addBoxLists as bs
  | _, _ => []

lemma addBoxLists_length : ∀ (a b : List IBox2), a.length = b.length → (addBoxLists a b).length = a.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by simp [addBoxLists, addBoxLists_length as bs (by simp at h; exact h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

lemma mem_addBoxLists {f g : ℕ → ℝ} :
    ∀ (a b : List IBox2) (off : ℕ), a.length = b.length →
      (∀ i (hi : i < a.length), (a[i]'hi).mem (f (off + i))) →
      (∀ i (hi : i < b.length), (b[i]'hi).mem (g (off + i))) →
      ∀ i (hi : i < (addBoxLists a b).length),
        ((addBoxLists a b)[i]'hi).mem (f (off + i) + g (off + i))
  | [], [], _, _, _, _, _, hi => by simp [addBoxLists] at hi
  | x :: xs, y :: ys, off, hlen, hx, hy, 0, _ => by
      simp only [addBoxLists, List.getElem_cons_zero, add_zero]
      exact IBox2.mem_add (hx 0 (Nat.succ_pos _)) (hy 0 (Nat.succ_pos _))
  | x :: xs, y :: ys, off, hlen, hx, hy, i + 1, hi => by
      simp only [addBoxLists, List.getElem_cons_succ] at hi ⊢
      have ih := mem_addBoxLists xs ys (off + 1) (by simp at hlen; exact hlen)
        (fun j hj => by
          have h := hx (j + 1) (Nat.succ_lt_succ hj)
          have hidx : off + (j + 1) = (off + 1) + j := by omega
          rwa [hidx] at h)
        (fun j hj => by
          have h := hy (j + 1) (Nat.succ_lt_succ hj)
          have hidx : off + (j + 1) = (off + 1) + j := by omega
          rwa [hidx] at h)
        i (by simp only [List.length_cons] at hi; omega)
      have hidx : (off + 1) + i = off + (i + 1) := by omega
      rwa [hidx] at ih
  | [], _ :: _, _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _, _, _ => by simp at hlen

/-- Compute moment list `∑_{j ∈ [a, b)} g(j) * ((j - jc) / W)^p` for `p = 0..P-1` from a polynomial
approximation `poly` of `g(j)` in `s = (j - jc) / W` and shifted power sums `pows`. -/
def momsFromPoly2 (poly pows : List IBox2) (P : ℕ) (errTot : ℤ) : List IBox2 :=
  (List.range P).map (fun p =>
    (dotIBoxIBox2 poly ((pows.drop p).take poly.length)).widen errTot)

lemma momsFromPoly2_length (poly pows : List IBox2) (P : ℕ) (errTot : ℤ) :
    (momsFromPoly2 poly pows P errTot).length = P := by
  simp [momsFromPoly2]

theorem mem_momsFromPoly2 {a b jc W P D : ℕ} (hW : 0 < W)
    (hdist : ∀ j ∈ Finset.Ico a b, |(j : ℝ) - (jc : ℝ)| ≤ (W : ℝ))
    {g : ℕ → ℝ} {c : ℕ → ℝ} {poly pows : List IBox2}
    (hpoly_len : poly.length = D) (hpows_len : P + D ≤ pows.length)
    (hpoly : ∀ k (hk : k < D), (poly[k]'(by omega)).mem (c k))
    (hpows : ∀ q (hq : q < P + D),
      (pows[q]'(by omega)).mem
        (∑ j ∈ Finset.Ico a b, (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ q))
    {errPt : ℝ} (herrPt : ∀ j ∈ Finset.Ico a b,
      |g j - ∑ k ∈ Finset.range D, c k * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ k| ≤ errPt)
    {errTot : ℤ} (herrTot : ((b - a : ℕ) : ℝ) * errPt ≤ (errTot : ℝ) / (iScale2 : ℝ)) :
    ∀ p (hp : p < P),
      ((momsFromPoly2 poly pows P errTot)[p]'(by rw [momsFromPoly2_length]; exact hp)).mem
        (∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ p) := by
  intro p hp
  unfold momsFromPoly2
  simp only [List.getElem_map, List.getElem_range]
  have hslice_len : ((pows.drop p).take poly.length).length = D := by
    rw [List.length_take, List.length_drop, hpoly_len]; omega
  have hslice : ∀ k (hk : k < D),
      (((pows.drop p).take poly.length)[k]'(by omega)).mem
        (∑ j ∈ Finset.Ico a b, (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ (p + k)) := by
    intro k hk
    rw [List.getElem_take, List.getElem_drop]
    exact hpows (p + k) (by omega)
  have hdot := mem_dotIBoxIBox2 hpoly_len hslice_len hpoly hslice
  have hswap : ∑ k ∈ Finset.range D,
      c k * (∑ j ∈ Finset.Ico a b, (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ (p + k)) =
      ∑ j ∈ Finset.Ico a b,
        (∑ k ∈ Finset.range D, c k * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ k) *
          (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ p := by
    have h1 : ∀ k ∈ Finset.range D,
        c k * (∑ j ∈ Finset.Ico a b, (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ (p + k)) =
        ∑ j ∈ Finset.Ico a b, c k * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ (p + k) :=
      fun k _ => Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [pow_add]; ring
  rw [hswap] at hdot
  have hdiff : |(∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ p) -
      (∑ j ∈ Finset.Ico a b,
        (∑ k ∈ Finset.range D, c k * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ k) *
          (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ p)| ≤ (errTot : ℝ) / (iScale2 : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.Ico a b,
            (g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ p -
              (∑ k ∈ Finset.range D, c k * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ k) *
                (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ p)|
        ≤ ∑ j ∈ Finset.Ico a b,
            |(g j - ∑ k ∈ Finset.range D, c k * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ k) *
              (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ p| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl (fun j _ => by ring_nf)
      _ ≤ ∑ _j ∈ Finset.Ico a b, errPt := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          rw [abs_mul, abs_pow]
          have hs_le : |((j : ℝ) - (jc : ℝ)) / (W : ℝ)| ≤ 1 := by
            rw [abs_div, abs_of_pos (Nat.cast_pos.mpr hW : (0 : ℝ) < (W : ℝ)), div_le_one (Nat.cast_pos.mpr hW)]
            exact hdist j hj
          have hp_le : |((j : ℝ) - (jc : ℝ)) / (W : ℝ)| ^ p ≤ 1 :=
            (pow_le_pow_left₀ (abs_nonneg _) hs_le p).trans (by simp)
          calc |g j - ∑ k ∈ Finset.range D, c k * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ k| *
                |((j : ℝ) - (jc : ℝ)) / (W : ℝ)| ^ p
              ≤ errPt * 1 := mul_le_mul (herrPt j hj) hp_le (pow_nonneg (abs_nonneg _) p)
                ((abs_nonneg _).trans (herrPt j hj))
            _ = errPt := mul_one _
      _ = ((b - a : ℕ) : ℝ) * errPt := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (errTot : ℝ) / (iScale2 : ℝ) := herrTot
  exact IBox2.mem_widen hdot hdiff

/-- Shifted index conversion `∑_{j ∈ Ico a b} ((j - jc)/W)^q = ∑_{i < b - a} ((i - (jc - a))/W)^q`
when `a ≤ jc`. -/
lemma sum_Ico_eq_sum_range_shift {a b jc W : ℕ} (hajc : a ≤ jc) (hab : a ≤ b) (q : ℕ) :
    ∑ j ∈ Finset.Ico a b, (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ q =
      ∑ i ∈ Finset.range (b - a), (((i : ℝ) - ((jc - a : ℕ) : ℝ)) / (W : ℝ)) ^ q := by
  have hb : b = a + (b - a) := by omega
  rw [hb, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hc : ((jc - a : ℕ) : ℝ) = (jc : ℝ) - (a : ℝ) := Nat.cast_sub hajc
  rw [hc]; push_cast; ring_nf

/-- Polynomial multiplication of two `IBox2` coefficient lists. -/
def polyMul2 (p q : List IBox2) : List IBox2 :=
  if p.isEmpty || q.isEmpty then []
  else
    (List.range (p.length + q.length - 1)).map (fun k =>
      (List.range (k + 1)).foldl (fun acc i =>
        if i < p.length && k - i < q.length then
          acc.add ((p.getD i (IBox2.ofInt 0)).mulFast (q.getD (k - i) (IBox2.ofInt 0)))
        else acc) (IBox2.ofInt 0))

lemma polyMul2_length {p q : List IBox2} (hp : 0 < p.length) (hq : 0 < q.length) :
    (polyMul2 p q).length = p.length + q.length - 1 := by
  unfold polyMul2
  have hpne : p.isEmpty = false := by cases p with | nil => simp at hp | cons _ _ => rfl
  have hqne : q.isEmpty = false := by cases q with | nil => simp at hq | cons _ _ => rfl
  simp [hpne, hqne]

/-- Exact `IBox2` polynomial coefficients for `4 * (trialMesh / cNorm) * trialProfile(t)^2`
expanded around `t_c = trialCellMidpoint jc` in `s = (j - jc) / W`, of length `D + 1`. -/
def profSqPoly2 (jc W D : ℕ) : List IBox2 :=
  let hNum : ℤ := 2742997
  let hDen : ℤ := 2624989 * 98304
  let cNormNum : ℤ := 212181325411832
  let cNormDen : ℤ := 10000000000000000
  let scale := IBox2.ofRat (4 * hNum * cNormDen) (hDen * cNormNum)
  let tNum : ℤ := (2 * (jc : ℤ) + 1) * hNum
  let tDen : ℤ := 2 * hDen
  let d1Num : ℤ := 100 * tDen + tNum
  let d1Den : ℤ := 100 * tDen
  let d2Num : ℤ := 5 * tDen + 907 * tNum
  let d2Den : ℤ := 5 * tDen
  let r1 := IBox2.ofRat ((W : ℤ) * hNum * d1Den) (100 * hDen * d1Num)
  let r2 := IBox2.ofRat (907 * (W : ℤ) * hNum * d2Den) (5 * hDen * d2Num)
  let inv1 := IBox2.ofRat d1Den d1Num
  let inv2 := IBox2.ofRat d2Den d2Num
  let inv1Sq := inv1.mulFast inv1
  let inv2Sq := inv2.mulFast inv2
  let k1 := (IBox2.ofRat 441 40000).mulFast inv1Sq
  let k2 := (IBox2.ofRat 32041 40000).mulFast inv2Sq
  let k3 := (IBox2.ofRat (-3759) 362780000).mulFast inv1
  let k4 := (IBox2.ofRat 3409413 18139000).mulFast inv2
  (List.range (D + 1)).map (fun k =>
    let sgn : ℤ := if k % 2 = 0 then 1 else -1
    let r1k := (r1.pow k).mulFast (IBox2.ofInt sgn)
    let r2k := (r2.pow k).mulFast (IBox2.ofInt sgn)
    let kp1 := IBox2.ofInt ((k + 1 : ℕ) : ℤ)
    let term1 := (k1.mulFast kp1).add k3
    let term2 := (k2.mulFast kp1).add k4
    scale.mulFast ((term1.mulFast r1k).add (term2.mulFast r2k)))

lemma profSqPoly2_length (jc W D : ℕ) : (profSqPoly2 jc W D).length = D + 1 := by
  simp [profSqPoly2]

/-- Exact Taylor coefficients for `1 - Real.log ((jc + 1/2 + W * s) / C)` in `s`, of length `D + 1`. -/
def rhoOneTwoPoly2 (C jc W D : ℕ) : List IBox2 :=
  let c0 := (IBox2.ofInt 1).sub (IBox2.logRat2 (2 * (jc : ℤ) + 1) (2 * (C : ℤ)))
  let rLog := IBox2.ofRat (2 * (W : ℤ)) (2 * (jc : ℤ) + 1)
  c0 :: (List.range D).map (fun m =>
    let k := m + 1
    let sgn : ℤ := if k % 2 = 1 then -1 else 1
    ((rLog.pow k).divNat k).mulFast (IBox2.ofInt sgn))

lemma rhoOneTwoPoly2_length (C jc W D : ℕ) : (rhoOneTwoPoly2 C jc W D).length = D + 1 := by
  simp [rhoOneTwoPoly2]

/-- Exact degree-10 polynomial coefficients for `1 - Real.log 2 - dickmanRhoPoly (x_c + r_d * s)`
in `s`, of length `11`. -/
def dickmanRhoPolyCoeffs : List (ℤ × ℤ) :=
  [(1, 2), (-3, 8), (5, 24), (-23, 192), (7, 96),
   (-271, 5760), (431, 13440), (-4937, 215040), (8297, 483840), (-42811, 3225600)]

def rhoTwoThreePoly2 (C jc W : ℕ) : List IBox2 :=
  let xc := IBox2.ofRat (2 * (jc : ℤ) + 1 - 4 * (C : ℤ)) (2 * (C : ℤ))
  let rd := IBox2.ofRat (W : ℤ) (C : ℤ)
  let c0Const := (IBox2.ofInt 1).sub (IBox2.logRat2 2 1)
  (List.range 11).map (fun k =>
    let polySum := (List.range 10).foldl (fun acc idx =>
      let deg := idx + 1
      if k ≤ deg then
        let pair := dickmanRhoPolyCoeffs.getD idx (0, 1)
        let coeff := IBox2.ofRat pair.1 pair.2
        let binom := IBox2.ofInt ((Nat.choose deg k : ℕ) : ℤ)
        let term := ((coeff.mulFast binom).mulFast (xc.pow (deg - k))).mulFast (rd.pow k)
        acc.sub term
      else acc) (if k == 0 then c0Const else IBox2.ofInt 0)
    polySum)

lemma rhoTwoThreePoly2_length (C jc W : ℕ) : (rhoTwoThreePoly2 C jc W).length = 11 := by
  simp [rhoTwoThreePoly2]

end MomentCertificationEngine

section MomentSoundnessTheorems

/-!
## Polynomial Multiplication & Exact Coefficient Soundness

We prove that `polyMul2`, `profSqPoly2`, `rhoOneTwoPoly2`, and `rhoTwoThreePoly2`
enclose their exact mathematical polynomial coefficients, and package the three
Regime 0 / 1 / 2 master block certification theorems.
-/

/-- Cauchy product identity for finite polynomial evaluation. -/
lemma poly_cauchy_mul_eval {p q : ℕ → ℝ} {D1 D2 : ℕ} (hD1 : 0 < D1) (hD2 : 0 < D2) (s : ℝ) :
    (∑ i ∈ Finset.range D1, p i * s ^ i) * (∑ j ∈ Finset.range D2, q j * s ^ j) =
      ∑ k ∈ Finset.range (D1 + D2 - 1),
        (∑ i ∈ Finset.range (k + 1),
          if i < D1 ∧ k - i < D2 then p i * q (k - i) else 0) * s ^ k := by
  have hrhs1 :
      ∑ k ∈ Finset.range (D1 + D2 - 1),
        (∑ i ∈ Finset.range (k + 1),
          if i < D1 ∧ k - i < D2 then p i * q (k - i) else 0) * s ^ k =
      ∑ k ∈ Finset.range (D1 + D2 - 1),
        ∑ i ∈ Finset.range D1,
          if i ≤ k ∧ k - i < D2 then p i * q (k - i) * s ^ k else 0 := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_mul]
    have hrewrite :
        ∑ i ∈ Finset.range (k + 1),
          (if i < D1 ∧ k - i < D2 then p i * q (k - i) else 0) * s ^ k =
        ∑ i ∈ Finset.range (k + 1),
          if i < D1 ∧ k - i < D2 then p i * q (k - i) * s ^ k else 0 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs <;> ring
    rw [hrewrite]
    have hsplit :
        (∑ i ∈ Finset.range (k + 1),
          if i < D1 ∧ k - i < D2 then p i * q (k - i) * s ^ k else 0) =
        (∑ i ∈ Finset.range D1,
          if i ≤ k ∧ k - i < D2 then p i * q (k - i) * s ^ k else 0) := by
      have h1 :
          ∑ i ∈ Finset.range (k + 1),
            (if i < D1 ∧ k - i < D2 then p i * q (k - i) * s ^ k else 0) =
          ∑ i ∈ (Finset.range (k + 1)).filter (fun i => i < D1 ∧ k - i < D2),
            p i * q (k - i) * s ^ k := by
        rw [Finset.sum_filter]
      have h2 :
          ∑ i ∈ Finset.range D1,
            (if i ≤ k ∧ k - i < D2 then p i * q (k - i) * s ^ k else 0) =
          ∑ i ∈ (Finset.range D1).filter (fun i => i ≤ k ∧ k - i < D2),
            p i * q (k - i) * s ^ k := by
        rw [Finset.sum_filter]
      rw [h1, h2]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    exact hsplit
  rw [hrhs1, Finset.sum_comm]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  rw [Finset.mul_sum]
  have hinner :
      ∑ k ∈ Finset.range (D1 + D2 - 1),
        (if i ≤ k ∧ k - i < D2 then p i * q (k - i) * s ^ k else 0) =
      ∑ k ∈ (Finset.range (D1 + D2 - 1)).filter (fun k => i ≤ k ∧ k - i < D2),
        p i * q (k - i) * s ^ k := by
    rw [Finset.sum_filter]
  rw [hinner]
  refine Finset.sum_bij (fun j _ => i + j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    omega
  · intro j1 _ j2 _ h
    omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨k - i, Finset.mem_range.mpr hk.2.2, by omega⟩
  · intro j _
    have hsub : i + j - i = j := Nat.add_sub_cancel_left i j
    rw [hsub, pow_add]
    ring

/-- Soundness of `polyMul2` on `IBox2` coefficient lists. -/
theorem mem_polyMul2 {p q : List IBox2} {fp fq : ℕ → ℝ} {D1 D2 : ℕ}
    (hD1 : 0 < D1) (hD2 : 0 < D2) (hp_len : p.length = D1) (hq_len : q.length = D2)
    (hp : ∀ i (hi : i < D1), (p[i]'(by omega)).mem (fp i))
    (hq : ∀ j (hj : j < D2), (q[j]'(by omega)).mem (fq j)) :
    ∀ k (hk : k < D1 + D2 - 1),
      ((polyMul2 p q)[k]'(by rw [polyMul2_length (by omega) (by omega), hp_len, hq_len]; exact hk)).mem
        (∑ i ∈ Finset.range (k + 1), if i < D1 ∧ k - i < D2 then fp i * fq (k - i) else 0) := by
  intro k hk
  unfold polyMul2
  have hpne : p.isEmpty = false := by cases p with | nil => simp at hp_len; omega | cons _ _ => rfl
  have hqne : q.isEmpty = false := by cases q with | nil => simp at hq_len; omega | cons _ _ => rfl
  simp only [hpne, hqne, Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.getElem_map,
    List.getElem_range]
  suffices h : ∀ (n : ℕ),
      ((List.range n).foldl (fun acc i =>
        if i < p.length && k - i < q.length then
          acc.add ((p.getD i (IBox2.ofInt 0)).mulFast (q.getD (k - i) (IBox2.ofInt 0)))
        else acc) (IBox2.ofInt 0)).mem
        (∑ i ∈ Finset.range n, if i < D1 ∧ k - i < D2 then fp i * fq (k - i) else 0) from h (k + 1)
  intro n
  induction n with
  | zero =>
      simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty]
      exact IBox2.mem_ofInt 0
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
      by_cases hcond : m < D1 ∧ k - m < D2
      · have hb : (m < p.length && k - m < q.length) = true := by
          simp [hp_len, hq_len, hcond.1, hcond.2]
        simp only [hb, ↓reduceIte, hcond, and_self]
        have hpm : (p.getD m (IBox2.ofInt 0)).mem (fp m) := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          exact hp m hcond.1
        have hqm : (q.getD (k - m) (IBox2.ofInt 0)).mem (fq (k - m)) := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          exact hq (k - m) hcond.2
        exact IBox2.mem_add ih (IBox2.mem_mulFast hpm hqm)
      · have hb : (m < p.length && k - m < q.length) = false := by
          simp only [hp_len, hq_len, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          tauto
        simp only [hb, Bool.false_eq_true, ↓reduceIte, hcond, add_zero]
        exact ih

/-- Exact real coefficient `k` of `4 * (trialMesh / cNorm) * trialProfile(t)^2` expanded around
`t_c = trialCellMidpoint jc` in `s = (j - jc) / W`. -/
noncomputable def profSqCoeff (jc W k : ℕ) : ℝ :=
  let scale : ℝ := 4 * ((trialMesh : ℝ) / (cNorm : ℝ))
  let tc : ℝ := (trialCellMidpoint jc : ℝ)
  let d1 : ℝ := 1 + (1 / 100 : ℝ) * tc
  let d2 : ℝ := 1 + (907 / 5 : ℝ) * tc
  let r1 : ℝ := (1 / 100 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) / d1
  let r2 : ℝ := (907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) / d2
  let k1 : ℝ := (441 / 40000 : ℝ) * d1⁻¹ ^ 2
  let k2 : ℝ := (32041 / 40000 : ℝ) * d2⁻¹ ^ 2
  let k3 : ℝ := (-3759 / 362780000 : ℝ) * d1⁻¹
  let k4 : ℝ := (3409413 / 18139000 : ℝ) * d2⁻¹
  scale * ((k1 * ((k + 1 : ℕ) : ℝ) + k3) * (r1 ^ k * (-1 : ℝ) ^ k) +
           (k2 * ((k + 1 : ℕ) : ℝ) + k4) * (r2 ^ k * (-1 : ℝ) ^ k))

/-- Soundness of `profSqPoly2` for every coefficient `k ≤ D`. -/
theorem mem_profSqPoly2 (jc W D : ℕ) :
    ∀ k (hk : k < D + 1),
      ((profSqPoly2 jc W D)[k]'(by rw [profSqPoly2_length]; exact hk)).mem (profSqCoeff jc W k) := by
  intro k hk
  unfold profSqPoly2 profSqCoeff
  simp only [List.getElem_map, List.getElem_range]
  set hNum : ℤ := 2742997
  set hDen : ℤ := 2624989 * 98304
  set cNormNum : ℤ := 212181325411832
  set cNormDen : ℤ := 10000000000000000
  set tNum : ℤ := (2 * (jc : ℤ) + 1) * hNum
  set tDen : ℤ := 2 * hDen
  set d1Num : ℤ := 100 * tDen + tNum
  set d1Den : ℤ := 100 * tDen
  set d2Num : ℤ := 5 * tDen + 907 * tNum
  set d2Den : ℤ := 5 * tDen
  have htDen_pos : (0 : ℤ) < tDen := by positivity
  have htNum_pos : (0 : ℤ) < tNum := by positivity
  have hd1Num_pos : (0 : ℤ) < d1Num := by positivity
  have hd2Num_pos : (0 : ℤ) < d2Num := by positivity
  have hMesh : (trialMesh : ℝ) = (hNum : ℝ) / (hDen : ℝ) := by
    unfold trialMesh; push_cast; norm_num [hNum, hDen]
  have hcNorm : (cNorm : ℝ) = (cNormNum : ℝ) / (cNormDen : ℝ) := by
    unfold cNorm; push_cast; norm_num [cNormNum, cNormDen]
  have htc : (trialCellMidpoint jc : ℝ) = (tNum : ℝ) / (tDen : ℝ) := by
    unfold trialCellMidpoint
    rw [Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat, hMesh]
    simp only [tNum, tDen]; push_cast; ring
  have hd1 : 1 + (1 / 100 : ℝ) * (trialCellMidpoint jc : ℝ) = (d1Num : ℝ) / (d1Den : ℝ) := by
    rw [htc]; simp only [d1Num, d1Den]; push_cast
    have ht : (tDen : ℝ) ≠ 0 := by exact_mod_cast htDen_pos.ne'
    field_simp [ht]
  have hd2 : 1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ) = (d2Num : ℝ) / (d2Den : ℝ) := by
    rw [htc]; simp only [d2Num, d2Den]; push_cast
    have ht : (tDen : ℝ) ≠ 0 := by exact_mod_cast htDen_pos.ne'
    field_simp [ht]
  have hscale_eq :
      4 * ((trialMesh : ℝ) / (cNorm : ℝ)) =
        ((4 * hNum * cNormDen : ℤ) : ℝ) / ((hDen * cNormNum : ℤ) : ℝ) := by
    rw [hMesh, hcNorm]; push_cast; ring
  have hinv1_eq : (1 + (1 / 100 : ℝ) * (trialCellMidpoint jc : ℝ))⁻¹ = (d1Den : ℝ) / (d1Num : ℝ) := by
    rw [hd1, inv_div]
  have hinv2_eq : (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ))⁻¹ = (d2Den : ℝ) / (d2Num : ℝ) := by
    rw [hd2, inv_div]
  have hr1_eq :
      (1 / 100 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) /
        (1 + (1 / 100 : ℝ) * (trialCellMidpoint jc : ℝ)) =
      (((W : ℤ) * hNum * d1Den : ℤ) : ℝ) / ((100 * hDen * d1Num : ℤ) : ℝ) := by
    rw [hMesh, hd1]; push_cast
    have hd1n : (d1Num : ℝ) ≠ 0 := by exact_mod_cast hd1Num_pos.ne'
    have hd1d : (d1Den : ℝ) ≠ 0 := by positivity
    have hhd : (hDen : ℝ) ≠ 0 := by positivity
    field_simp [hd1n, hd1d, hhd]
  have hr2_eq :
      (907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) /
        (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ)) =
      ((907 * (W : ℤ) * hNum * d2Den : ℤ) : ℝ) / ((5 * hDen * d2Num : ℤ) : ℝ) := by
    rw [hMesh, hd2]; push_cast
    have hd2n : (d2Num : ℝ) ≠ 0 := by exact_mod_cast hd2Num_pos.ne'
    have hd2d : (d2Den : ℝ) ≠ 0 := by positivity
    have hhd : (hDen : ℝ) ≠ 0 := by positivity
    field_simp [hd2n, hd2d, hhd]
  have hscale : (IBox2.ofRat (4 * hNum * cNormDen) (hDen * cNormNum)).mem
      (4 * ((trialMesh : ℝ) / (cNorm : ℝ))) := by
    rw [hscale_eq]; exact IBox2.mem_ofRat _ (by positivity)
  have hinv1 : (IBox2.ofRat d1Den d1Num).mem
      (1 + (1 / 100 : ℝ) * (trialCellMidpoint jc : ℝ))⁻¹ := by
    rw [hinv1_eq]; exact IBox2.mem_ofRat _ hd1Num_pos
  have hinv2 : (IBox2.ofRat d2Den d2Num).mem
      (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ))⁻¹ := by
    rw [hinv2_eq]; exact IBox2.mem_ofRat _ hd2Num_pos
  have hr1 : (IBox2.ofRat ((W : ℤ) * hNum * d1Den) (100 * hDen * d1Num)).mem
      ((1 / 100 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) /
        (1 + (1 / 100 : ℝ) * (trialCellMidpoint jc : ℝ))) := by
    rw [hr1_eq]; exact IBox2.mem_ofRat _ (by positivity)
  have hr2 : (IBox2.ofRat (907 * (W : ℤ) * hNum * d2Den) (5 * hDen * d2Num)).mem
      ((907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) /
        (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ))) := by
    rw [hr2_eq]; exact IBox2.mem_ofRat _ (by positivity)
  have hinv1Sq : ((IBox2.ofRat d1Den d1Num).mulFast (IBox2.ofRat d1Den d1Num)).mem
      ((1 + (1 / 100 : ℝ) * (trialCellMidpoint jc : ℝ))⁻¹ ^ 2) := by
    rw [sq]; exact IBox2.mem_mulFast hinv1 hinv1
  have hinv2Sq : ((IBox2.ofRat d2Den d2Num).mulFast (IBox2.ofRat d2Den d2Num)).mem
      ((1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ))⁻¹ ^ 2) := by
    rw [sq]; exact IBox2.mem_mulFast hinv2 hinv2
  have hk1 : ((IBox2.ofRat 441 40000).mulFast
      ((IBox2.ofRat d1Den d1Num).mulFast (IBox2.ofRat d1Den d1Num))).mem
      ((441 / 40000 : ℝ) * (1 + (1 / 100 : ℝ) * (trialCellMidpoint jc : ℝ))⁻¹ ^ 2) :=
    IBox2.mem_mulFast (by simpa using IBox2.mem_ofRat 441 (den := 40000) (by norm_num)) hinv1Sq
  have hk2 : ((IBox2.ofRat 32041 40000).mulFast
      ((IBox2.ofRat d2Den d2Num).mulFast (IBox2.ofRat d2Den d2Num))).mem
      ((32041 / 40000 : ℝ) * (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ))⁻¹ ^ 2) :=
    IBox2.mem_mulFast (by simpa using IBox2.mem_ofRat 32041 (den := 40000) (by norm_num)) hinv2Sq
  have hk3 : ((IBox2.ofRat (-3759) 362780000).mulFast (IBox2.ofRat d1Den d1Num)).mem
      ((-3759 / 362780000 : ℝ) * (1 + (1 / 100 : ℝ) * (trialCellMidpoint jc : ℝ))⁻¹) :=
    IBox2.mem_mulFast (by simpa using IBox2.mem_ofRat (-3759) (den := 362780000) (by norm_num)) hinv1
  have hk4 : ((IBox2.ofRat 3409413 18139000).mulFast (IBox2.ofRat d2Den d2Num)).mem
      ((3409413 / 18139000 : ℝ) * (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ))⁻¹) :=
    IBox2.mem_mulFast (by simpa using IBox2.mem_ofRat 3409413 (den := 18139000) (by norm_num)) hinv2
  have hsgn : (IBox2.ofInt (if k % 2 = 0 then 1 else -1)).mem ((-1 : ℝ) ^ k) := by
    split_ifs with h
    · have hval : (-1 : ℝ) ^ k = ((1 : ℤ) : ℝ) := by
        rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
        · simp [pow_mul]
        · omega
      rw [hval]; exact IBox2.mem_ofInt 1
    · have hval : (-1 : ℝ) ^ k = ((-1 : ℤ) : ℝ) := by
        rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
        · omega
        · simp [pow_succ, pow_mul]
      rw [hval]; exact IBox2.mem_ofInt (-1)
  have hkp1 : (IBox2.ofInt ((k + 1 : ℕ) : ℤ)).mem (((k + 1 : ℕ) : ℝ)) := by
    simpa using IBox2.mem_ofInt ((k + 1 : ℕ) : ℤ)
  exact IBox2.mem_mulFast hscale
    (IBox2.mem_add
      (IBox2.mem_mulFast (IBox2.mem_add (IBox2.mem_mulFast hk1 hkp1) hk3)
        (IBox2.mem_mulFast (IBox2.mem_pow hr1 k) hsgn))
      (IBox2.mem_mulFast (IBox2.mem_add (IBox2.mem_mulFast hk2 hkp1) hk4)
        (IBox2.mem_mulFast (IBox2.mem_pow hr2 k) hsgn)))

/-- Explicit rational pointwise Taylor error bound for `4 * (trialMesh / cNorm) * trialProfile(t)^2`
at degree `D` on `[jc - W, jc + W]`. -/
noncomputable def profSqErrBound (jc W D : ℕ) : ℝ :=
  let scale : ℝ := 4 * ((trialMesh : ℝ) / (cNorm : ℝ))
  let tc : ℝ := (trialCellMidpoint jc : ℝ)
  let d1 : ℝ := 1 + (1 / 100 : ℝ) * tc
  let d2 : ℝ := 1 + (907 / 5 : ℝ) * tc
  let r1 : ℝ := (1 / 100 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) / d1
  let r2 : ℝ := (907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) / d2
  scale *
    ((441 / 40000 : ℝ) * d1⁻¹ ^ 2 *
       ((((D + 2 : ℕ) : ℝ) * r1 ^ (D + 1) + ((D + 1 : ℕ) : ℝ) * r1 ^ (D + 2)) / (1 - r1) ^ 2) +
     (32041 / 40000 : ℝ) * d2⁻¹ ^ 2 *
       ((((D + 2 : ℕ) : ℝ) * r2 ^ (D + 1) + ((D + 1 : ℕ) : ℝ) * r2 ^ (D + 2)) / (1 - r2) ^ 2) +
     (3759 / 362780000 : ℝ) * d1⁻¹ * (r1 ^ (D + 1) / (1 - r1)) +
     (3409413 / 18139000 : ℝ) * d2⁻¹ * (r2 ^ (D + 1) / (1 - r2)))

lemma profSqErrBound_nonneg {jc W D : ℕ}
    (hr2 : (907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) /
      (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ)) < 1) :
    0 ≤ profSqErrBound jc W D := by
  unfold profSqErrBound
  have htc : (0 : ℝ) ≤ (trialCellMidpoint jc : ℝ) := by
    unfold trialCellMidpoint; push_cast; exact mul_nonneg (by positivity) trialMesh_pos.le
  have hd1 : (0 : ℝ) < 1 + (1 / 100 : ℝ) * (trialCellMidpoint jc : ℝ) := by positivity
  have hd2 : (0 : ℝ) < 1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ) := by positivity
  have hr1_lt_r2 :
      (1 / 100 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) / (1 + (1 / 100 : ℝ) * (trialCellMidpoint jc : ℝ)) ≤
      (907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) / (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ)) := by
    rw [div_le_div_iff₀ hd1 hd2]
    have hWm : 0 ≤ (W : ℝ) * (trialMesh : ℝ) := mul_nonneg (Nat.cast_nonneg W) trialMesh_pos.le
    nlinarith
  have h1r1 : 0 < 1 - (1 / 100 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) /
      (1 + (1 / 100 : ℝ) * (trialCellMidpoint jc : ℝ)) := by linarith
  have h1r2 : 0 < 1 - (907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) /
      (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ)) := by linarith
  have hscale : 0 ≤ 4 * ((trialMesh : ℝ) / (cNorm : ℝ)) := by
    exact mul_nonneg (by norm_num) (div_nonneg trialMesh_pos.le cNorm_pos.le)
  have hr1_nn : 0 ≤ (1 / 100 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) /
      (1 + (1 / 100 : ℝ) * (trialCellMidpoint jc : ℝ)) := by
    exact div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg W) trialMesh_pos.le)) hd1.le
  have hr2_nn : 0 ≤ (907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) /
      (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ)) := by
    exact div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg W) trialMesh_pos.le)) hd2.le
  positivity

/-- Pointwise Taylor error bound for `4 * (trialMesh / cNorm) * trialProfileValue j ^ 2`. -/
theorem profSq_taylor_abs_le {jc W D j : ℕ} (hW : 0 < W)
    (hs : |((j : ℝ) - (jc : ℝ)) / (W : ℝ)| ≤ 1)
    (hr2 : (907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) /
      (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ)) < 1) :
    |4 * ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2 -
      ∑ k ∈ Finset.range (D + 1),
        profSqCoeff jc W k * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ k| ≤
      profSqErrBound jc W D := by
  set s : ℝ := ((j : ℝ) - (jc : ℝ)) / (W : ℝ)
  set scale : ℝ := 4 * ((trialMesh : ℝ) / (cNorm : ℝ))
  set tc : ℝ := (trialCellMidpoint jc : ℝ)
  set tj : ℝ := (trialCellMidpoint j : ℝ)
  set d1 : ℝ := 1 + (1 / 100 : ℝ) * tc
  set d2 : ℝ := 1 + (907 / 5 : ℝ) * tc
  set r1 : ℝ := (1 / 100 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) / d1
  set r2 : ℝ := (907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) / d2
  have htc : 0 ≤ tc := by
    unfold tc trialCellMidpoint; push_cast; exact mul_nonneg (by positivity) trialMesh_pos.le
  have htjn : 0 ≤ tj := by
    unfold tj trialCellMidpoint; push_cast; exact mul_nonneg (by positivity) trialMesh_pos.le
  have hd1 : 0 < d1 := by positivity
  have hd2 : 0 < d2 := by positivity
  have hWr : (W : ℝ) ≠ 0 := (Nat.cast_pos.mpr hW).ne'
  have hdt : tj = tc + ((W : ℝ) * (trialMesh : ℝ)) * s := by
    unfold tj tc s trialCellMidpoint
    push_cast
    field_simp [hWr]
    ring
  have h1j : 1 + (1 / 100 : ℝ) * tj = d1 * (1 + r1 * s) := by
    rw [hdt]; unfold d1 r1; field_simp [hd1.ne']; ring
  have h2j : 1 + (907 / 5 : ℝ) * tj = d2 * (1 + r2 * s) := by
    rw [hdt]; unfold d2 r2; field_simp [hd2.ne']; ring
  have hr1_nn : 0 ≤ r1 := div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg W) trialMesh_pos.le)) hd1.le
  have hr2_nn : 0 ≤ r2 := div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg W) trialMesh_pos.le)) hd2.le
  have hr1_le_r2 : r1 ≤ r2 := by
    unfold r1 r2
    rw [div_le_div_iff₀ hd1 hd2]
    have hWm : 0 ≤ (W : ℝ) * (trialMesh : ℝ) := mul_nonneg (Nat.cast_nonneg W) trialMesh_pos.le
    unfold d1 d2; nlinarith
  have hr1_lt : r1 < 1 := lt_of_le_of_lt hr1_le_r2 hr2
  have hx1 : |r1 * s| ≤ r1 := by
    rw [abs_mul, abs_of_nonneg hr1_nn]
    exact (mul_le_mul_of_nonneg_left hs hr1_nn).trans (by ring_nf; rfl)
  have hx2 : |r2 * s| ≤ r2 := by
    rw [abs_mul, abs_of_nonneg hr2_nn]
    exact (mul_le_mul_of_nonneg_left hs hr2_nn).trans (by ring_nf; rfl)
  have h1x1 : 1 - r1 ≤ 1 + r1 * s := by linarith [(abs_le.mp hx1).1]
  have h1x2 : 1 - r2 ≤ 1 + r2 * s := by linarith [(abs_le.mp hx2).1]
  have h1x1_pos : 0 < 1 + r1 * s := by linarith
  have h1x2_pos : 0 < 1 + r2 * s := by linarith
  have he1_sq := inv_one_add_sq_sub_taylor_abs_le hr1_nn hr1_lt hx1 D
  have he2_sq := inv_one_add_sq_sub_taylor_abs_le hr2_nn hr2 hx2 D
  have he1_lin : |(1 + r1 * s)⁻¹ - ∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k * (r1 * s) ^ k| ≤
      r1 ^ (D + 1) / (1 - r1) := by
    have hg := inv_one_add_eq_geom_sum h1x1_pos.ne' D
    have hsum : ∑ k ∈ Finset.range (D + 1), (-(r1 * s)) ^ k =
        ∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k * (r1 * s) ^ k := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [neg_eq_neg_one_mul, mul_pow]
    rw [hsum] at hg
    have hsub : (1 + r1 * s)⁻¹ - ∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k * (r1 * s) ^ k =
        (-(r1 * s)) ^ (D + 1) / (1 + r1 * s) := by linarith
    rw [hsub, abs_div, abs_pow, abs_neg, abs_of_pos h1x1_pos]
    exact div_le_div₀ (pow_nonneg hr1_nn _) (pow_le_pow_left₀ (abs_nonneg _) hx1 _) (by linarith) h1x1
  have he2_lin : |(1 + r2 * s)⁻¹ - ∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k * (r2 * s) ^ k| ≤
      r2 ^ (D + 1) / (1 - r2) := by
    have hg := inv_one_add_eq_geom_sum h1x2_pos.ne' D
    have hsum : ∑ k ∈ Finset.range (D + 1), (-(r2 * s)) ^ k =
        ∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k * (r2 * s) ^ k := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [neg_eq_neg_one_mul, mul_pow]
    rw [hsum] at hg
    have hsub : (1 + r2 * s)⁻¹ - ∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k * (r2 * s) ^ k =
        (-(r2 * s)) ^ (D + 1) / (1 + r2 * s) := by linarith
    rw [hsub, abs_div, abs_pow, abs_neg, abs_of_pos h1x2_pos]
    exact div_le_div₀ (pow_nonneg hr2_nn _) (pow_le_pow_left₀ (abs_nonneg _) hx2 _) (by linarith) h1x2
  have hpf : (trialProfileValue j : ℝ) ^ 2 =
      (441 / 40000 : ℝ) * d1⁻¹ ^ 2 * (1 + r1 * s)⁻¹ ^ 2 +
      (32041 / 40000 : ℝ) * d2⁻¹ ^ 2 * (1 + r2 * s)⁻¹ ^ 2 +
      (-3759 / 362780000 : ℝ) * d1⁻¹ * (1 + r1 * s)⁻¹ +
      (3409413 / 18139000 : ℝ) * d2⁻¹ * (1 + r2 * s)⁻¹ := by
    rw [← trialProfile_midpoint j, trialProfile_sq_partial_fraction htjn, h1j, h2j]
    rw [mul_inv, mul_inv, mul_pow, mul_pow]
    ring
  have hsum_split :
      ∑ k ∈ Finset.range (D + 1), profSqCoeff jc W k * s ^ k =
      scale *
        ((441 / 40000 : ℝ) * d1⁻¹ ^ 2 *
           (∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) * (r1 * s) ^ k) +
         (32041 / 40000 : ℝ) * d2⁻¹ ^ 2 *
           (∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) * (r2 * s) ^ k) +
         (-3759 / 362780000 : ℝ) * d1⁻¹ *
           (∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k * (r1 * s) ^ k) +
         (3409413 / 18139000 : ℝ) * d2⁻¹ *
           (∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k * (r2 * s) ^ k)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    unfold profSqCoeff
    simp only [mul_pow]
    ring
  have hscale_nn : 0 ≤ scale := mul_nonneg (by norm_num) (div_nonneg trialMesh_pos.le cNorm_pos.le)
  rw [hpf, hsum_split]
  have hfactor :
      scale *
        ((441 / 40000 : ℝ) * d1⁻¹ ^ 2 * (1 + r1 * s)⁻¹ ^ 2 +
         (32041 / 40000 : ℝ) * d2⁻¹ ^ 2 * (1 + r2 * s)⁻¹ ^ 2 +
         (-3759 / 362780000 : ℝ) * d1⁻¹ * (1 + r1 * s)⁻¹ +
         (3409413 / 18139000 : ℝ) * d2⁻¹ * (1 + r2 * s)⁻¹) -
      scale *
        ((441 / 40000 : ℝ) * d1⁻¹ ^ 2 *
           (∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) * (r1 * s) ^ k) +
         (32041 / 40000 : ℝ) * d2⁻¹ ^ 2 *
           (∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) * (r2 * s) ^ k) +
         (-3759 / 362780000 : ℝ) * d1⁻¹ *
           (∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k * (r1 * s) ^ k) +
         (3409413 / 18139000 : ℝ) * d2⁻¹ *
           (∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k * (r2 * s) ^ k)) =
      scale *
        ((441 / 40000 : ℝ) * d1⁻¹ ^ 2 *
           ((1 + r1 * s)⁻¹ ^ 2 - ∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) * (r1 * s) ^ k) +
         (32041 / 40000 : ℝ) * d2⁻¹ ^ 2 *
           ((1 + r2 * s)⁻¹ ^ 2 - ∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) * (r2 * s) ^ k) +
         (-3759 / 362780000 : ℝ) * d1⁻¹ *
           ((1 + r1 * s)⁻¹ - ∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k * (r1 * s) ^ k) +
         (3409413 / 18139000 : ℝ) * d2⁻¹ *
           ((1 + r2 * s)⁻¹ - ∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k * (r2 * s) ^ k)) := by ring
  rw [hfactor, abs_mul, abs_of_nonneg hscale_nn]
  unfold profSqErrBound
  refine mul_le_mul_of_nonneg_left ?_ hscale_nn
  set A1 := (441 / 40000 : ℝ) * d1⁻¹ ^ 2 *
    ((1 + r1 * s)⁻¹ ^ 2 - ∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) * (r1 * s) ^ k)
  set A2 := (32041 / 40000 : ℝ) * d2⁻¹ ^ 2 *
    ((1 + r2 * s)⁻¹ ^ 2 - ∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) * (r2 * s) ^ k)
  set A3 := (-3759 / 362780000 : ℝ) * d1⁻¹ *
    ((1 + r1 * s)⁻¹ - ∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k * (r1 * s) ^ k)
  set A4 := (3409413 / 18139000 : ℝ) * d2⁻¹ *
    ((1 + r2 * s)⁻¹ - ∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k * (r2 * s) ^ k)
  calc |A1 + A2 + A3 + A4|
      ≤ |A1| + |A2| + |A3| + |A4| := by
        have h1 := abs_add_le (A1 + A2 + A3) A4
        have h2 := abs_add_le (A1 + A2) A3
        have h3 := abs_add_le A1 A2
        linarith
    _ ≤ _ := by
        have hA1 : |A1| ≤ (441 / 40000 : ℝ) * d1⁻¹ ^ 2 *
            ((((D + 2 : ℕ) : ℝ) * r1 ^ (D + 1) + ((D + 1 : ℕ) : ℝ) * r1 ^ (D + 2)) / (1 - r1) ^ 2) := by
          unfold A1; rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left he1_sq (by positivity)
        have hA2 : |A2| ≤ (32041 / 40000 : ℝ) * d2⁻¹ ^ 2 *
            ((((D + 2 : ℕ) : ℝ) * r2 ^ (D + 1) + ((D + 1 : ℕ) : ℝ) * r2 ^ (D + 2)) / (1 - r2) ^ 2) := by
          unfold A2; rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left he2_sq (by positivity)
        have hA3 : |A3| ≤ (3759 / 362780000 : ℝ) * d1⁻¹ * (r1 ^ (D + 1) / (1 - r1)) := by
          unfold A3
          have hnum3 : |(-3759 / 362780000 : ℝ)| = (3759 / 362780000 : ℝ) := by norm_num
          rw [abs_mul, abs_mul, hnum3, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left he1_lin (by positivity)
        have hA4 : |A4| ≤ (3409413 / 18139000 : ℝ) * d2⁻¹ * (r2 ^ (D + 1) / (1 - r2)) := by
          unfold A4; rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left he2_lin (by positivity)
        linarith

/-- Universal upper bound `4 * (trialMesh / cNorm) * trialProfileValue j ^ 2 ≤ 4 * (trialMesh / cNorm)`. -/
lemma profSq_le_scale (j : ℕ) :
    4 * ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2 ≤
      4 * ((trialMesh : ℝ) / (cNorm : ℝ)) := by
  have htj : 0 ≤ (trialCellMidpoint j : ℝ) := by
    unfold trialCellMidpoint; push_cast; exact mul_nonneg (by positivity) trialMesh_pos.le
  have hp_pos : 0 ≤ (trialProfileValue j : ℝ) := by
    rw [← trialProfile_midpoint j]; exact (trialProfile_pos _ htj).le
  have hp_le : (trialProfileValue j : ℝ) ≤ 1 := by
    rw [← trialProfile_midpoint j]; unfold trialProfile
    have h1 : (21 / 200 : ℝ) / (1 + (trialCellMidpoint j : ℝ) / 100) ≤ 21 / 200 :=
      div_le_self (by norm_num) (by linarith)
    have h2 : (179 / 200 : ℝ) / (1 + (907 / 5 : ℝ) * (trialCellMidpoint j : ℝ)) ≤ 179 / 200 :=
      div_le_self (by norm_num) (by linarith)
    linarith
  have hsq : (trialProfileValue j : ℝ) ^ 2 ≤ 1 := by nlinarith
  have hsc : 0 ≤ 4 * ((trialMesh : ℝ) / (cNorm : ℝ)) :=
    mul_nonneg (by norm_num) (div_nonneg trialMesh_pos.le cNorm_pos.le)
  nlinarith

/-- Exact real Taylor coefficients of `1 - Real.log ((jc + 1/2 + W*s) / C)` in `s`. -/
noncomputable def rhoOneTwoCoeff (C jc W k : ℕ) : ℝ :=
  match k with
  | 0 => 1 - Real.log ((2 * (jc : ℝ) + 1) / (2 * (C : ℝ)))
  | m + 1 =>
      let rLog : ℝ := (2 * (W : ℝ)) / (2 * (jc : ℝ) + 1)
      (rLog ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) * (if (m + 1) % 2 = 1 then -1 else 1)

/-- Soundness of `rhoOneTwoPoly2` for every coefficient `k ≤ D`. -/
theorem mem_rhoOneTwoPoly2 {C jc W D : ℕ} (hC : 0 < C) (hCjc : C ≤ jc) (hjc2C : 2 * jc + 1 ≤ 4 * C) :
    ∀ k (hk : k < D + 1),
      ((rhoOneTwoPoly2 C jc W D)[k]'(by rw [rhoOneTwoPoly2_length]; exact hk)).mem
        (rhoOneTwoCoeff C jc W k) := by
  intro k hk
  cases k with
  | zero =>
      unfold rhoOneTwoPoly2 rhoOneTwoCoeff
      simp only [List.getElem_cons_zero]
      have hlog := IBox2.mem_logRat2 (p := 2 * (jc : ℤ) + 1) (q := 2 * (C : ℤ))
        (by omega) (by omega) (by omega)
      have heq : ((2 * (jc : ℤ) + 1 : ℤ) : ℝ) / ((2 * (C : ℤ) : ℤ) : ℝ) =
          (2 * (jc : ℝ) + 1) / (2 * (C : ℝ)) := by push_cast; ring
      rw [heq] at hlog
      simpa using IBox2.mem_sub (IBox2.mem_ofInt 1) hlog
  | succ m =>
      unfold rhoOneTwoPoly2 rhoOneTwoCoeff
      simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]
      have hrLog : (IBox2.ofRat (2 * (W : ℤ)) (2 * (jc : ℤ) + 1)).mem
          ((2 * (W : ℝ)) / (2 * (jc : ℝ) + 1)) := by
        simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast] using
          IBox2.mem_ofRat (2 * (W : ℤ)) (den := 2 * (jc : ℤ) + 1) (by omega)
      have hpow := IBox2.mem_pow hrLog (m + 1)
      have hdiv := IBox2.mem_divNat (Nat.succ_pos m) hpow
      have hsgn : (IBox2.ofInt (if (m + 1) % 2 = 1 then -1 else 1)).mem
          (if (m + 1) % 2 = 1 then (-1 : ℝ) else 1) := by
        split_ifs
        · simpa only [Int.cast_neg, Int.cast_one] using IBox2.mem_ofInt (-1)
        · simpa only [Int.cast_one] using IBox2.mem_ofInt 1
      exact IBox2.mem_mulFast hdiv hsgn

/-- Pointwise Taylor error bound for `1 - Real.log ((j + 1/2) / C)` at degree `D`. -/
theorem rhoOneTwo_taylor_abs_le {C jc W D j : ℕ} (hC : 0 < C) (hW : 0 < W)
    (hD : 0 < D) (hs : |((j : ℝ) - (jc : ℝ)) / (W : ℝ)| ≤ 1)
    (hr : 2 * W < 2 * jc + 1) :
    |(1 - Real.log (((j : ℝ) + 1 / 2) / (C : ℝ))) -
      ∑ k ∈ Finset.range (D + 1),
        rhoOneTwoCoeff C jc W k * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ k| ≤
      ((2 * (W : ℝ)) / (2 * (jc : ℝ) + 1)) ^ (D + 1) /
        (((D + 1 : ℕ) : ℝ) * (1 - (2 * (W : ℝ)) / (2 * (jc : ℝ) + 1))) := by
  set s : ℝ := ((j : ℝ) - (jc : ℝ)) / (W : ℝ)
  set r : ℝ := (2 * (W : ℝ)) / (2 * (jc : ℝ) + 1)
  have hden : 0 < 2 * (jc : ℝ) + 1 := by positivity
  have hr_nn : 0 ≤ r := div_nonneg (by positivity) hden.le
  have hr_lt : r < 1 := by
    unfold r; rw [div_lt_one hden]
    have : (2 * W : ℝ) < (2 * jc + 1 : ℝ) := by exact_mod_cast hr
    linarith
  have hx_le : |r * s| ≤ r := by
    rw [abs_mul, abs_of_nonneg hr_nn]
    exact (mul_le_mul_of_nonneg_left hs hr_nn).trans (by ring_nf; rfl)
  have hx_lt : |r * s| < 1 := lt_of_le_of_lt hx_le hr_lt
  have h1x : 0 < 1 + r * s := by linarith [(abs_lt.mp hx_lt).1]
  have hWr : (W : ℝ) ≠ 0 := (Nat.cast_pos.mpr hW).ne'
  have hCr : (C : ℝ) ≠ 0 := (Nat.cast_pos.mpr hC).ne'
  have hratio : ((j : ℝ) + 1 / 2) / (C : ℝ) =
      ((2 * (jc : ℝ) + 1) / (2 * (C : ℝ))) * (1 + r * s) := by
    unfold r s; field_simp [hWr, hCr, hden.ne']; ring
  have hlog_split : Real.log (((j : ℝ) + 1 / 2) / (C : ℝ)) =
      Real.log ((2 * (jc : ℝ) + 1) / (2 * (C : ℝ))) + Real.log (1 + r * s) := by
    rw [hratio, Real.log_mul (by positivity) h1x.ne']
  have hsum_split :
      ∑ k ∈ Finset.range (D + 1), rhoOneTwoCoeff C jc W k * s ^ k =
      (1 - Real.log ((2 * (jc : ℝ) + 1) / (2 * (C : ℝ)))) -
      ∑ m ∈ Finset.range D, (-1 : ℝ) ^ m * (r * s) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_range_succ']
    have h0 : rhoOneTwoCoeff C jc W 0 * s ^ 0 =
        1 - Real.log ((2 * (jc : ℝ) + 1) / (2 * (C : ℝ))) := by
      simp [rhoOneTwoCoeff]
    rw [h0, sub_eq_add_neg, add_comm]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    unfold rhoOneTwoCoeff
    simp only [mul_pow]
    have hsgn : (if (m + 1) % 2 = 1 then (-1 : ℝ) else 1) = -((-1 : ℝ) ^ m) := by
      rcases Nat.even_or_odd' m with ⟨t, rfl | rfl⟩
      · have hodd : (2 * t + 1) % 2 = 1 := by omega
        simp [hodd, pow_mul]
      · have heven : (2 * t + 1 + 1) % 2 = 0 := by omega
        simp [heven, pow_succ, pow_mul]
    rw [hsgn]; ring
  rw [hlog_split, hsum_split]
  have hsub :
      1 - (Real.log ((2 * (jc : ℝ) + 1) / (2 * (C : ℝ))) + Real.log (1 + r * s)) -
      (1 - Real.log ((2 * (jc : ℝ) + 1) / (2 * (C : ℝ))) -
        ∑ m ∈ Finset.range D, (-1 : ℝ) ^ m * (r * s) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) =
      -(Real.log (1 + r * s) -
        ∑ m ∈ Finset.range D, (-1 : ℝ) ^ m * (r * s) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by ring
  rw [hsub, abs_neg]
  obtain ⟨P, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hD.ne'
  have htl := log_one_add_sub_taylor_abs_le hx_lt P
  refine htl.trans ?_
  have hnum : |r * s| ^ (P + 2) ≤ r ^ (P + 2) := pow_le_pow_left₀ (abs_nonneg _) hx_le (P + 2)
  have hden_le : ((P + 2 : ℕ) : ℝ) * (1 - r) ≤ ((P + 2 : ℕ) : ℝ) * (1 - |r * s|) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hden_pos : 0 < ((P + 2 : ℕ) : ℝ) * (1 - r) := mul_pos (by positivity) (by linarith)
  exact div_le_div₀ (pow_nonneg hr_nn _) hnum hden_pos hden_le

/-- Exact real coefficients of `1 - Real.log 2 - dickmanRhoPoly (xc + rd * s)` in `s`. -/
noncomputable def rhoTwoThreeCoeff (C jc W k : ℕ) : ℝ :=
  let xc : ℝ := (2 * (jc : ℝ) + 1 - 4 * (C : ℝ)) / (2 * (C : ℝ))
  let rd : ℝ := (W : ℝ) / (C : ℝ)
  let c0 : ℝ := if k = 0 then 1 - Real.log 2 else 0
  c0 - ∑ idx ∈ Finset.range 10,
    if k ≤ idx + 1 then
      let pair := dickmanRhoPolyCoeffs.getD idx (0, 1)
      ((pair.1 : ℝ) / (pair.2 : ℝ)) * ((Nat.choose (idx + 1) k : ℕ) : ℝ) *
        xc ^ (idx + 1 - k) * rd ^ k
    else 0

/-- Soundness of `rhoTwoThreePoly2` for every coefficient `k < 11`. -/
theorem mem_rhoTwoThreePoly2 {C jc W : ℕ} (hC : 0 < C) :
    ∀ k (hk : k < 11),
      ((rhoTwoThreePoly2 C jc W)[k]'(by rw [rhoTwoThreePoly2_length]; exact hk)).mem
        (rhoTwoThreeCoeff C jc W k) := by
  intro k hk
  unfold rhoTwoThreePoly2 rhoTwoThreeCoeff
  simp only [List.getElem_map, List.getElem_range]
  set xc : ℝ := (2 * (jc : ℝ) + 1 - 4 * (C : ℝ)) / (2 * (C : ℝ))
  set rd : ℝ := (W : ℝ) / (C : ℝ)
  have hxc : (IBox2.ofRat (2 * (jc : ℤ) + 1 - 4 * (C : ℤ)) (2 * (C : ℤ))).mem xc := by
    have heq : ((2 * (jc : ℤ) + 1 - 4 * (C : ℤ) : ℤ) : ℝ) / ((2 * (C : ℤ) : ℤ) : ℝ) = xc := by
      unfold xc; push_cast; ring
    rw [← heq]; exact IBox2.mem_ofRat _ (by omega)
  have hrd : (IBox2.ofRat (W : ℤ) (C : ℤ)).mem rd := by
    have heq : ((W : ℤ) : ℝ) / ((C : ℤ) : ℝ) = rd := by unfold rd; push_cast; rfl
    rw [← heq]; exact IBox2.mem_ofRat _ (by omega)
  have hinit : (if (k == 0) = true then (IBox2.ofInt 1).sub (IBox2.logRat2 2 1) else IBox2.ofInt 0).mem
      (if k = 0 then 1 - Real.log 2 else 0) := by
    by_cases hk0 : k = 0
    · subst hk0; simp only [beq_self_eq_true, ↓reduceIte]
      have hlog2 := IBox2.mem_logRat2 (p := 2) (q := 1) (by norm_num) (by norm_num) (by norm_num)
      simpa using IBox2.mem_sub (IBox2.mem_ofInt 1) hlog2
    · have hbeq : (k == 0) = false := beq_false_of_ne hk0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hk0]
      exact IBox2.mem_ofInt 0
  have hden_pos : ∀ idx < 10, (0 : ℤ) < (dickmanRhoPolyCoeffs.getD idx (0, 1)).2 := by
    decide
  suffices h : ∀ n (hn : n ≤ 10),
      ((List.range n).foldl (fun acc idx =>
        let deg := idx + 1
        if k ≤ deg then
          let pair := dickmanRhoPolyCoeffs.getD idx (0, 1)
          let coeff := IBox2.ofRat pair.1 pair.2
          let binom := IBox2.ofInt ((Nat.choose deg k : ℕ) : ℤ)
          let term := ((coeff.mulFast binom).mulFast
            ((IBox2.ofRat (2 * (jc : ℤ) + 1 - 4 * (C : ℤ)) (2 * (C : ℤ))).pow (deg - k))).mulFast
            ((IBox2.ofRat (W : ℤ) (C : ℤ)).pow k)
          acc.sub term
        else acc)
        (if (k == 0) = true then (IBox2.ofInt 1).sub (IBox2.logRat2 2 1) else IBox2.ofInt 0)).mem
        ((if k = 0 then 1 - Real.log 2 else 0) -
          ∑ idx ∈ Finset.range n,
            if k ≤ idx + 1 then
              let pair := dickmanRhoPolyCoeffs.getD idx (0, 1)
              ((pair.1 : ℝ) / (pair.2 : ℝ)) * ((Nat.choose (idx + 1) k : ℕ) : ℝ) *
                xc ^ (idx + 1 - k) * rd ^ k
            else 0) from h 10 le_rfl
  intro n hn
  induction n with
  | zero =>
      simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty, sub_zero]
      exact hinit
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, sub_add_eq_sub_sub]
      have ihm := ih (by omega)
      by_cases hkm : k ≤ m + 1
      · simp only [hkm, ↓reduceIte]
        have hcoeff := IBox2.mem_ofRat (dickmanRhoPolyCoeffs.getD m (0, 1)).1
          (den := (dickmanRhoPolyCoeffs.getD m (0, 1)).2) (hden_pos m (by omega))
        have hbin : (IBox2.ofInt ((Nat.choose (m + 1) k : ℕ) : ℤ)).mem
            ((Nat.choose (m + 1) k : ℕ) : ℝ) := by
          simpa using IBox2.mem_ofInt ((Nat.choose (m + 1) k : ℕ) : ℤ)
        have hterm := IBox2.mem_mulFast
          (IBox2.mem_mulFast (IBox2.mem_mulFast hcoeff hbin) (IBox2.mem_pow hxc (m + 1 - k)))
          (IBox2.mem_pow hrd k)
        exact IBox2.mem_sub ihm hterm
      · simp only [hkm, ↓reduceIte, sub_zero]
        exact ihm

/-- Exact binomial re-expansion identity: `∑_{k<11} rhoTwoThreeCoeff C jc W k * s^k =
1 - Real.log 2 - dickmanRhoPoly ((j + 1/2) / C - 2)`. -/
lemma rhoTwoThree_eval_eq {C jc W j : ℕ} (hC : 0 < C) (hW : 0 < W) :
    ∑ k ∈ Finset.range 11,
      rhoTwoThreeCoeff C jc W k * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ k =
    1 - Real.log 2 - dickmanRhoPoly (((j : ℝ) + 1 / 2) / (C : ℝ) - 2) := by
  set s : ℝ := ((j : ℝ) - (jc : ℝ)) / (W : ℝ)
  set xc : ℝ := (2 * (jc : ℝ) + 1 - 4 * (C : ℝ)) / (2 * (C : ℝ))
  set rd : ℝ := (W : ℝ) / (C : ℝ)
  have hCr : (C : ℝ) ≠ 0 := (Nat.cast_pos.mpr hC).ne'
  have hWr : (W : ℝ) ≠ 0 := (Nat.cast_pos.mpr hW).ne'
  have hx_eq : ((j : ℝ) + 1 / 2) / (C : ℝ) - 2 = xc + rd * s := by
    unfold xc rd s; field_simp [hCr, hWr]; ring
  rw [hx_eq]
  have hpow : ∀ (d : ℕ) (hd : d ≤ 10),
      (xc + rd * s) ^ d =
        ∑ k ∈ Finset.range 11,
          if k ≤ d then ((Nat.choose d k : ℕ) : ℝ) * xc ^ (d - k) * rd ^ k * s ^ k else 0 := by
    intro d hd
    rw [add_comm, add_pow]
    have hfilt :
        ∑ k ∈ Finset.range 11,
          (if k ≤ d then ((Nat.choose d k : ℕ) : ℝ) * xc ^ (d - k) * rd ^ k * s ^ k else 0) =
        ∑ k ∈ Finset.range (d + 1),
          ((Nat.choose d k : ℕ) : ℝ) * xc ^ (d - k) * rd ^ k * s ^ k := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [mul_pow]; ring
  have hsum_c0 : ∑ k ∈ Finset.range 11, (if k = 0 then 1 - Real.log 2 else 0) * s ^ k =
      1 - Real.log 2 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [hk]
    · intro h0; simp at h0
  have hsplit :
      ∑ k ∈ Finset.range 11, rhoTwoThreeCoeff C jc W k * s ^ k =
      (1 - Real.log 2) -
        ∑ idx ∈ Finset.range 10,
          let pair := dickmanRhoPolyCoeffs.getD idx (0, 1)
          ((pair.1 : ℝ) / (pair.2 : ℝ)) * (xc + rd * s) ^ (idx + 1) := by
    have h1 :
        ∑ k ∈ Finset.range 11, rhoTwoThreeCoeff C jc W k * s ^ k =
        (∑ k ∈ Finset.range 11, (if k = 0 then 1 - Real.log 2 else 0) * s ^ k) -
        (∑ k ∈ Finset.range 11,
          ∑ idx ∈ Finset.range 10,
            if k ≤ idx + 1 then
              let pair := dickmanRhoPolyCoeffs.getD idx (0, 1)
              ((pair.1 : ℝ) / (pair.2 : ℝ)) * ((Nat.choose (idx + 1) k : ℕ) : ℝ) *
                xc ^ (idx + 1 - k) * rd ^ k * s ^ k
            else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      unfold rhoTwoThreeCoeff
      rw [sub_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl (fun idx _ => ?_)
      split_ifs <;> ring
    rw [h1, hsum_c0, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun idx hidx => ?_)
    rw [Finset.mem_range] at hidx
    rw [hpow (idx + 1) (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    split_ifs <;> ring
  rw [hsplit]
  congr 1
  unfold dickmanRhoPoly dickmanRhoPolyCoeffs
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, List.getD_eq_getElem,
    List.getElem_cons_zero, List.getElem_cons_succ]
  norm_num

/-- Helper: integer bounds `jc ≤ a + W` and `b ≤ jc + W + 1` imply `|j - jc| ≤ W` on `Ico a b`. -/
lemma dist_le_of_nat_bounds {a b jc W : ℕ} (hlo : jc ≤ a + W) (hhi : b ≤ jc + W + 1) :
    ∀ j ∈ Finset.Ico a b, |(j : ℝ) - (jc : ℝ)| ≤ (W : ℝ) := by
  intro j hj
  rw [Finset.mem_Ico] at hj
  rw [abs_le]
  have h1 : (jc : ℝ) ≤ (a : ℝ) + (W : ℝ) := by exact_mod_cast hlo
  have h2 : (a : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
  have h3 : (j : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hj.2
  have h4 : (b : ℝ) ≤ (jc : ℝ) + (W : ℝ) + 1 := by exact_mod_cast hhi
  constructor <;> linarith

/-- Master certification theorem for a Regime 0 block (`b ≤ C`, `rhoBar C j = 1`). -/
theorem certify_regime0_block {C a b jc W P D : ℕ} {errTot : ℤ} {boxes : List IBox2}
    (hC : 0 < C) (hW : 0 < W) (hajc : a ≤ jc) (hab : a ≤ b) (hbC : b ≤ C)
    (hlo : jc ≤ a + W) (hhi : b ≤ jc + W + 1)
    (hr2 : (907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) /
      (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ)) < 1)
    (herr : ((b - a : ℕ) : ℝ) * profSqErrBound jc W D ≤ (errTot : ℝ) / (iScale2 : ℝ))
    (hchk : checkBoxListSub
      (momsFromPoly2 (profSqPoly2 jc W D)
        (powSumShifted2 (P + D) (b - a) (jc - a) W) P errTot) boxes = true) :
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
  have hpows : ∀ q (hq : q < P + (D + 1)),
      ((powSumShifted2 (P + D) (b - a) (jc - a) W)[q]'(by
        rw [powSumShifted2_length]; omega)).mem
        (∑ j ∈ Finset.Ico a b, (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ q) := by
    intro q hq
    rw [sum_Ico_eq_sum_range_shift hajc hab q]
    exact mem_powSumShifted2 (P := P + D) (L := b - a) (jc_rel := jc - a) (W := W) hW q (by omega)
  have hm := mem_momsFromPoly2 (a := a) (b := b) (jc := jc) (W := W) (P := P) (D := D + 1)
    hW hdist (profSqPoly2_length jc W D) (by rw [powSumShifted2_length]; omega)
    (mem_profSqPoly2 jc W D) hpows
    (g := fun j => 4 * normWeight C j) (errPt := profSqErrBound jc W D)
    (fun j hj => by
      have hjC : j < C := lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hbC
      have hnw : 4 * normWeight C j =
          4 * ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2 := by
        unfold normWeight; rw [rhoBar_eq_one_of_lt hC hjC]; ring
      rw [hnw]
      have hs : |((j : ℝ) - (jc : ℝ)) / (W : ℝ)| ≤ 1 := by
        rw [abs_div, abs_of_pos (Nat.cast_pos.mpr hW : (0 : ℝ) < (W : ℝ)), div_le_one (Nat.cast_pos.mpr hW)]
        exact hdist j hj
      exact profSq_taylor_abs_le hW hs hr2)
    herr p hp
  exact hsub.2 p (by rw [momsFromPoly2_length]; exact hp) _ hm

/-- Master certification theorem for a Regime 1 block (`C ≤ a`, `b ≤ 2 * C`). -/
theorem certify_regime1_block {C a b jc W P Dp Dr : ℕ} {errTot : ℤ} {boxes : List IBox2}
    (hC : 0 < C) (hW : 0 < W) (hDr : 0 < Dr) (hajc : a ≤ jc) (hjcb : jc < b) (hab : a ≤ b)
    (hCa : C ≤ a) (hb2C : b ≤ 2 * C)
    (hlo : jc ≤ a + W) (hhi : b ≤ jc + W + 1)
    (hr2 : (907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) /
      (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ)) < 1)
    (hrLog : 2 * W < 2 * jc + 1)
    (herr : ((b - a : ℕ) : ℝ) *
      (profSqErrBound jc W Dp +
        (4 * ((trialMesh : ℝ) / (cNorm : ℝ)) + profSqErrBound jc W Dp) *
          (1 / (4 * (a : ℝ) ^ 2) +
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
        (4 * ((trialMesh : ℝ) / (cNorm : ℝ)) + profSqErrBound jc W Dp) *
          (1 / (4 * (a : ℝ) ^ 2) +
            ((2 * (W : ℝ)) / (2 * (jc : ℝ) + 1)) ^ (Dr + 1) /
              (((Dr + 1 : ℕ) : ℝ) * (1 - (2 * (W : ℝ)) / (2 * (jc : ℝ) + 1)))))
    (fun j hj => by
      have hjIco := Finset.mem_Ico.mp hj
      set s : ℝ := ((j : ℝ) - (jc : ℝ)) / (W : ℝ)
      have hs : |s| ≤ 1 := by
        unfold s; rw [abs_div, abs_of_pos (Nat.cast_pos.mpr hW : (0 : ℝ) < (W : ℝ)), div_le_one (Nat.cast_pos.mpr hW)]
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
      have hmid := rhoBar_one_two_midpoint_bound hC (le_trans hCa hjIco.1) (by omega)
      have htl := rhoOneTwo_taylor_abs_le hC hW hDr hs hrLog
      have haj : (a : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjIco.1
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le hC hCa)
      have hinvj : 1 / (4 * (j : ℝ) ^ 2) ≤ 1 / (4 * (a : ℝ) ^ 2) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith
      have heg : |g - Pg| ≤ 1 / (4 * (a : ℝ) ^ 2) +
          ((2 * (W : ℝ)) / (2 * (jc : ℝ) + 1)) ^ (Dr + 1) /
            (((Dr + 1 : ℕ) : ℝ) * (1 - (2 * (W : ℝ)) / (2 * (jc : ℝ) + 1))) := by
        have htri := abs_sub_le g (1 - Real.log (((j : ℝ) + 1 / 2) / (C : ℝ))) Pg
        linarith
      have hg_abs : |g| ≤ 1 := by
        rw [abs_of_nonneg (rhoBar_nonneg C j)]; exact rhoBar_le_one C j
      have hf_nn : 0 ≤ f := by
        unfold f; exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg trialMesh_pos.le cNorm_pos.le)) (sq_nonneg _)
      have hPf_abs : |Pf| ≤ 4 * ((trialMesh : ℝ) / (cNorm : ℝ)) + profSqErrBound jc W Dp := by
        have h1 : |Pf| ≤ |f| + |f - Pf| := by
          have := abs_sub_le Pf f 0
          rw [sub_zero, sub_zero, abs_sub_comm Pf f] at this; linarith
        rw [abs_of_nonneg hf_nn] at h1
        have hfle := profSq_le_scale j
        linarith
      have hsplit_fg : f * g - Pf * Pg = (f - Pf) * g + Pf * (g - Pg) := by ring
      rw [hsplit_fg]
      calc |(f - Pf) * g + Pf * (g - Pg)|
          ≤ |(f - Pf) * g| + |Pf * (g - Pg)| := abs_add_le _ _
        _ = |f - Pf| * |g| + |Pf| * |g - Pg| := by rw [abs_mul, abs_mul]
        _ ≤ profSqErrBound jc W Dp * 1 +
              (4 * ((trialMesh : ℝ) / (cNorm : ℝ)) + profSqErrBound jc W Dp) *
                (1 / (4 * (a : ℝ) ^ 2) +
                  ((2 * (W : ℝ)) / (2 * (jc : ℝ) + 1)) ^ (Dr + 1) /
                    (((Dr + 1 : ℕ) : ℝ) * (1 - (2 * (W : ℝ)) / (2 * (jc : ℝ) + 1)))) := by
            have ht1 := mul_le_mul hef hg_abs (abs_nonneg g) (profSqErrBound_nonneg hr2)
            have ht2 := mul_le_mul hPf_abs heg (abs_nonneg (g - Pg))
              (add_nonneg (mul_nonneg (by norm_num) (div_nonneg trialMesh_pos.le cNorm_pos.le))
                (profSqErrBound_nonneg hr2))
            linarith
        _ = _ := by ring)
    herr p hp
  exact hsub.2 p (by rw [momsFromPoly2_length]; exact hp) _ hm

/-- Master certification theorem for a Regime 2 block (`2 * C ≤ a`, `100 * b ≤ 211 * C`). -/
theorem certify_regime2_block {C a b jc W P Dp : ℕ} {errTot : ℤ} {boxes : List IBox2}
    (hC : 0 < C) (hW : 0 < W) (hajc : a ≤ jc) (hab : a ≤ b)
    (h2Ca : 2 * C ≤ a) (hb211 : 100 * b ≤ 211 * C)
    (hlo : jc ≤ a + W) (hhi : b ≤ jc + W + 1)
    (hr2 : (907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) /
      (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ)) < 1)
    (herr : ((b - a : ℕ) : ℝ) *
      (profSqErrBound jc W Dp +
        (4 * ((trialMesh : ℝ) / (cNorm : ℝ)) + profSqErrBound jc W Dp) *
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
        (4 * ((trialMesh : ℝ) / (cNorm : ℝ)) + profSqErrBound jc W Dp) *
          ((4 : ℝ) / (10 : ℝ) ^ 12 + 1 / (24 * (C : ℝ) ^ 2)))
    (fun j hj => by
      have hjIco := Finset.mem_Ico.mp hj
      set s : ℝ := ((j : ℝ) - (jc : ℝ)) / (W : ℝ)
      have hs : |s| ≤ 1 := by
        unfold s; rw [abs_div, abs_of_pos (Nat.cast_pos.mpr hW : (0 : ℝ) < (W : ℝ)), div_le_one (Nat.cast_pos.mpr hW)]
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
      have hPf_abs : |Pf| ≤ 4 * ((trialMesh : ℝ) / (cNorm : ℝ)) + profSqErrBound jc W Dp := by
        have h1 : |Pf| ≤ |f| + |f - Pf| := by
          have := abs_sub_le Pf f 0
          rw [sub_zero, sub_zero, abs_sub_comm Pf f] at this; linarith
        rw [abs_of_nonneg hf_nn] at h1
        have hfle := profSq_le_scale j
        linarith
      have hsplit_fg : f * g - Pf * Pg = (f - Pf) * g + Pf * (g - Pg) := by ring
      rw [hsplit_fg]
      calc |(f - Pf) * g + Pf * (g - Pg)|
          ≤ |(f - Pf) * g| + |Pf * (g - Pg)| := abs_add_le _ _
        _ = |f - Pf| * |g| + |Pf| * |g - Pg| := by rw [abs_mul, abs_mul]
        _ ≤ profSqErrBound jc W Dp * 1 +
              (4 * ((trialMesh : ℝ) / (cNorm : ℝ)) + profSqErrBound jc W Dp) *
                ((4 : ℝ) / (10 : ℝ) ^ 12 + 1 / (24 * (C : ℝ) ^ 2)) := by
            have ht1 := mul_le_mul hef hg_abs (abs_nonneg g) (profSqErrBound_nonneg hr2)
            have ht2 := mul_le_mul hPf_abs heg (abs_nonneg (g - Pg))
              (add_nonneg (mul_nonneg (by norm_num) (div_nonneg trialMesh_pos.le cNorm_pos.le))
                (profSqErrBound_nonneg hr2))
            linarith
        _ = _ := by ring)
    herr p hp
  exact hsub.2 p (by rw [momsFromPoly2_length]; exact hp) _ hm

/-- Rebase and merge two adjacent sub-blocks `[a, m)` and `[m, b)` into `[a, b)`
around a new center `jc` and scale `W`. -/
theorem merge_two_subblocks {a m b jc1 W1 jc2 W2 jc W P : ℕ} {g : ℕ → ℝ}
    {B1 B2 Bout : List IBox2}
    (ham : a ≤ m) (hmb : m ≤ b) (hW1 : 0 < W1) (hW2 : 0 < W2) (hW : 0 < W)
    (h1_len : B1.length = P) (h2_len : B2.length = P)
    (h1 : ∀ p (hp : p < P), (B1[p]'(by omega)).mem
      (∑ j ∈ Finset.Ico a m, g j * (((j : ℝ) - (jc1 : ℝ)) / (W1 : ℝ)) ^ p))
    (h2 : ∀ p (hp : p < P), (B2[p]'(by omega)).mem
      (∑ j ∈ Finset.Ico m b, g j * (((j : ℝ) - (jc2 : ℝ)) / (W2 : ℝ)) ^ p))
    (hchk : checkBoxListSub
      (addBoxLists
        (rebaseMoms2 (IBox2.ofRat ((jc1 : ℤ) - (jc : ℤ)) (W : ℤ)) (IBox2.ofRat (W1 : ℤ) (W : ℤ)) P B1)
        (rebaseMoms2 (IBox2.ofRat ((jc2 : ℤ) - (jc : ℤ)) (W : ℤ)) (IBox2.ofRat (W2 : ℤ) (W : ℤ)) P B2))
      Bout = true) :
    Bout.length = P ∧
    ∀ p (hp : p < P),
      (Bout[p]'(by
        have hlen := (checkBoxListSub_sound hchk).1
        rw [addBoxLists_length _ _ (by rw [rebaseMoms2_length _ _ P B1 (by omega), rebaseMoms2_length _ _ P B2 (by omega)]),
          rebaseMoms2_length _ _ P B1 (by omega)] at hlen
        omega)).mem
        (∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ p) := by
  have hsub := checkBoxListSub_sound hchk
  have hadd_len :
      (addBoxLists
        (rebaseMoms2 (IBox2.ofRat ((jc1 : ℤ) - (jc : ℤ)) (W : ℤ)) (IBox2.ofRat (W1 : ℤ) (W : ℤ)) P B1)
        (rebaseMoms2 (IBox2.ofRat ((jc2 : ℤ) - (jc : ℤ)) (W : ℤ)) (IBox2.ofRat (W2 : ℤ) (W : ℤ)) P B2)).length = P := by
    rw [addBoxLists_length _ _ (by rw [rebaseMoms2_length _ _ P B1 (by omega), rebaseMoms2_length _ _ P B2 (by omega)]),
      rebaseMoms2_length _ _ P B1 (by omega)]
  have hlen : Bout.length = P := by rw [← hsub.1, hadd_len]
  refine ⟨hlen, fun p hp => ?_⟩
  have hWr : (W : ℝ) ≠ 0 := (Nat.cast_pos.mpr hW).ne'
  have hW1r : (W1 : ℝ) ≠ 0 := (Nat.cast_pos.mpr hW1).ne'
  have hW2r : (W2 : ℝ) ≠ 0 := (Nat.cast_pos.mpr hW2).ne'
  have hc1 : (IBox2.ofRat ((jc1 : ℤ) - (jc : ℤ)) (W : ℤ)).mem (((jc1 : ℝ) - (jc : ℝ)) / (W : ℝ)) := by
    simpa [Int.cast_sub, Int.cast_natCast] using
      IBox2.mem_ofRat ((jc1 : ℤ) - (jc : ℤ)) (den := (W : ℤ)) (by omega)
  have hd1 : (IBox2.ofRat (W1 : ℤ) (W : ℤ)).mem ((W1 : ℝ) / (W : ℝ)) := by
    simpa using IBox2.mem_ofRat (W1 : ℤ) (den := (W : ℤ)) (by omega)
  have hc2 : (IBox2.ofRat ((jc2 : ℤ) - (jc : ℤ)) (W : ℤ)).mem (((jc2 : ℝ) - (jc : ℝ)) / (W : ℝ)) := by
    simpa [Int.cast_sub, Int.cast_natCast] using
      IBox2.mem_ofRat ((jc2 : ℤ) - (jc : ℤ)) (den := (W : ℤ)) (by omega)
  have hd2 : (IBox2.ofRat (W2 : ℤ) (W : ℤ)).mem ((W2 : ℝ) / (W : ℝ)) := by
    simpa using IBox2.mem_ofRat (W2 : ℤ) (den := (W : ℤ)) (by omega)
  have heq1 : ∀ j : ℕ,
      ((jc1 : ℝ) - (jc : ℝ)) / (W : ℝ) + ((W1 : ℝ) / (W : ℝ)) * (((j : ℝ) - (jc1 : ℝ)) / (W1 : ℝ)) =
      ((j : ℝ) - (jc : ℝ)) / (W : ℝ) := by
    intro j; field_simp [hWr, hW1r]; ring
  have heq2 : ∀ j : ℕ,
      ((jc2 : ℝ) - (jc : ℝ)) / (W : ℝ) + ((W2 : ℝ) / (W : ℝ)) * (((j : ℝ) - (jc2 : ℝ)) / (W2 : ℝ)) =
      ((j : ℝ) - (jc : ℝ)) / (W : ℝ) := by
    intro j; field_simp [hWr, hW2r]; ring
  have hlen1 : (rebaseMoms2 (IBox2.ofRat ((jc1 : ℤ) - (jc : ℤ)) (W : ℤ))
      (IBox2.ofRat (W1 : ℤ) (W : ℤ)) P B1).length = P :=
    rebaseMoms2_length _ _ P B1 (by omega)
  have hlen2 : (rebaseMoms2 (IBox2.ofRat ((jc2 : ℤ) - (jc : ℤ)) (W : ℤ))
      (IBox2.ofRat (W2 : ℤ) (W : ℤ)) P B2).length = P :=
    rebaseMoms2_length _ _ P B2 (by omega)
  have hsum := mem_addBoxLists
    (f := fun r => ∑ j ∈ Finset.Ico a m, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ r)
    (g := fun r => ∑ j ∈ Finset.Ico m b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ r)
    (rebaseMoms2 (IBox2.ofRat ((jc1 : ℤ) - (jc : ℤ)) (W : ℤ)) (IBox2.ofRat (W1 : ℤ) (W : ℤ)) P B1)
    (rebaseMoms2 (IBox2.ofRat ((jc2 : ℤ) - (jc : ℤ)) (W : ℤ)) (IBox2.ofRat (W2 : ℤ) (W : ℤ)) P B2)
    0 (by rw [hlen1, hlen2])
    (fun i hi => by
      have hr := mem_rebaseMoms2 hc1 hd1 g (fun j => ((j : ℝ) - (jc1 : ℝ)) / (W1 : ℝ))
        P 0 B1 (by omega) (fun r hr => by simpa only [pow_zero, mul_one] using h1 r (by omega))
        i (by omega)
      simpa only [zero_add, heq1] using hr)
    (fun i hi => by
      have hr := mem_rebaseMoms2 hc2 hd2 g (fun j => ((j : ℝ) - (jc2 : ℝ)) / (W2 : ℝ))
        P 0 B2 (by omega) (fun r hr => by simpa only [pow_zero, mul_one] using h2 r (by omega))
        i (by omega)
      simpa only [zero_add, heq2] using hr)
    p (by rw [hadd_len]; exact hp)
  simp only [zero_add] at hsum
  rw [Finset.sum_Ico_consecutive _ ham hmb] at hsum
  exact hsub.2 p (by rw [hadd_len]; exact hp) _ hsum

/-- Direct certification of unit power-sum moments `∑_{i<L} ((i - ic) / W)^p` for `p < P + 1`. -/
theorem certify_unit_pows {L ic W P : ℕ} {boxes : List IBox2} (hW : 0 < W)
    (hchk : checkBoxListSub (powSumShifted2 P L ic W) boxes = true) :
    boxes.length = P + 1 ∧
    ∀ p (hp : p ≤ P),
      (boxes[p]'(by
        have hlen := (checkBoxListSub_sound hchk).1
        rw [powSumShifted2_length] at hlen; omega)).mem
        (∑ i ∈ Finset.range L, (((i : ℝ) - (ic : ℝ)) / (W : ℝ)) ^ p) := by
  have hsub := checkBoxListSub_sound hchk
  have hlen : boxes.length = P + 1 := by
    have := hsub.1; rw [powSumShifted2_length] at this; exact this.symm
  refine ⟨hlen, fun p hp => ?_⟩
  exact hsub.2 p (by rw [powSumShifted2_length]; omega) _
    (mem_powSumShifted2 (P := P) (L := L) (jc_rel := ic) (W := W) hW p hp)

end MomentSoundnessTheorems

end PrimeGap186
