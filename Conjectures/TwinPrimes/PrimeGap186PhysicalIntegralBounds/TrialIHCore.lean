import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHEngine
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.DickmanBounds

open scoped BigOperators
open MeasureTheory

namespace PrimeGap186

section HighPrecIntervalEngine

/-- Scale `10^20` for high-precision certified interval arithmetic (`IBox2`, `CBox2`). -/
def iScale2 : ℤ := 100000000000000000000

def iScale2Nat : ℕ := 100000000000000000000

lemma iScale2_pos : (0 : ℝ) < (iScale2 : ℝ) := by
  unfold iScale2; norm_num

lemma iScale2_int_pos : (0 : ℤ) < iScale2 := by
  decide

lemma iScale2Nat_pos : 0 < iScale2Nat := by
  decide

lemma iScale2Nat_cast : (iScale2Nat : ℤ) = iScale2 := rfl

/-- Closed real interval `[lo / iScale2, hi / iScale2]`. -/
structure IBox2 where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

def IBox2.mem (b : IBox2) (x : ℝ) : Prop :=
  (b.lo : ℝ) / (iScale2 : ℝ) ≤ x ∧ x ≤ (b.hi : ℝ) / (iScale2 : ℝ)

def IBox2.ofInt (n : ℤ) : IBox2 := ⟨n * iScale2, n * iScale2⟩

lemma IBox2.mem_ofInt (n : ℤ) : (IBox2.ofInt n).mem (n : ℝ) := by
  unfold IBox2.mem IBox2.ofInt
  have hs : (iScale2 : ℝ) ≠ 0 := iScale2_pos.ne'
  push_cast
  rw [mul_div_cancel_right₀ _ hs]
  exact ⟨le_rfl, le_rfl⟩

def IBox2.ofRat (num den : ℤ) : IBox2 :=
  ⟨intDivFloor (num * iScale2) den, intDivCeil (num * iScale2) den⟩

lemma IBox2.mem_ofRat (num : ℤ) {den : ℤ} (hden : 0 < den) :
    (IBox2.ofRat num den).mem ((num : ℝ) / (den : ℝ)) := by
  unfold IBox2.mem IBox2.ofRat
  have hs : (0 : ℝ) < (iScale2 : ℝ) := iScale2_pos
  have hd : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have h1 : ((intDivFloor (num * iScale2) den : ℤ) : ℝ) * (den : ℝ) ≤
      ((num * iScale2 : ℤ) : ℝ) := by
    exact_mod_cast Int.ediv_mul_le (num * iScale2) hden.ne'
  have h2 : ((num * iScale2 : ℤ) : ℝ) ≤
      ((intDivCeil (num * iScale2) den : ℤ) : ℝ) * (den : ℝ) := by
    have hc : (-(num * iScale2)) / den * den ≤ -(num * iScale2) :=
      Int.ediv_mul_le (-(num * iScale2)) hden.ne'
    have hc2 : num * iScale2 ≤ intDivCeil (num * iScale2) den * den := by
      unfold intDivCeil; linarith
    exact_mod_cast hc2
  push_cast at h1 h2
  constructor
  · rw [div_le_div_iff₀ hs hd]; linarith
  · rw [div_le_div_iff₀ hd hs]; linarith

def IBox2.add (a b : IBox2) : IBox2 := ⟨a.lo + b.lo, a.hi + b.hi⟩

lemma IBox2.mem_add {x y : ℝ} {a b : IBox2} (hx : a.mem x) (hy : b.mem y) :
    (a.add b).mem (x + y) := by
  unfold IBox2.mem IBox2.add at *
  push_cast
  rw [add_div, add_div]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

def IBox2.neg (a : IBox2) : IBox2 := ⟨-a.hi, -a.lo⟩

lemma IBox2.mem_neg {x : ℝ} {a : IBox2} (hx : a.mem x) :
    a.neg.mem (-x) := by
  unfold IBox2.mem IBox2.neg at *
  push_cast
  rw [neg_div, neg_div]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

def IBox2.sub (a b : IBox2) : IBox2 := a.add b.neg

lemma IBox2.mem_sub {x y : ℝ} {a b : IBox2} (hx : a.mem x) (hy : b.mem y) :
    (a.sub b).mem (x - y) := by
  rw [sub_eq_add_neg]
  exact IBox2.mem_add hx (IBox2.mem_neg hy)

def IBox2.widen (a : IBox2) (err : ℤ) : IBox2 := ⟨a.lo - err, a.hi + err⟩

lemma IBox2.mem_widen {x x₀ : ℝ} {a : IBox2} {err : ℤ}
    (ha : a.mem x₀) (herr : |x - x₀| ≤ (err : ℝ) / (iScale2 : ℝ)) :
    (a.widen err).mem x := by
  unfold IBox2.mem IBox2.widen at *
  have h1 := (abs_le.mp herr).1
  have h2 := (abs_le.mp herr).2
  push_cast
  rw [sub_div, add_div]
  exact ⟨by linarith [ha.1], by linarith [ha.2]⟩

def IBox2.mulFast (a b : IBox2) : IBox2 :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  let lo := intMinFast (intMinFast p1 p2) (intMinFast p3 p4)
  let hi := intMaxFast (intMaxFast p1 p2) (intMaxFast p3 p4)
  ⟨fdivNat lo iScale2Nat, cdivNat hi iScale2Nat⟩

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

private lemma min_div_of_nonneg (a b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    min a b / c = min (a / c) (b / c) := by
  by_cases h : a ≤ b
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc)]
  · rw [min_eq_right (le_of_not_ge h), min_eq_right (div_le_div_of_nonneg_right (le_of_not_ge h) hc)]

private lemma max_div_of_nonneg (a b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    max a b / c = max (a / c) (b / c) := by
  by_cases h : a ≤ b
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
  · rw [max_eq_left (le_of_not_ge h), max_eq_left (div_le_div_of_nonneg_right (le_of_not_ge h) hc)]

lemma IBox2.mem_mulFast {x y : ℝ} {a b : IBox2} (hx : a.mem x) (hy : b.mem y) :
    (a.mulFast b).mem (x * y) := by
  unfold IBox2.mem IBox2.mulFast
  simp only [intMinFast_eq, intMaxFast_eq]
  have hs : (0 : ℝ) < (iScale2 : ℝ) := iScale2_pos
  have hq := mul_mem_quad_bounds2 hx.1 hx.2 hy.1 hy.2
  set loI : ℤ := min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))
  set hiI : ℤ := max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))
  have hcast_lo : (loI : ℝ) / ((iScale2 : ℝ) * (iScale2 : ℝ)) ≤ x * y := by
    have h1 : (loI : ℝ) / ((iScale2 : ℝ) * (iScale2 : ℝ)) =
        min (min ((a.lo : ℝ) / (iScale2 : ℝ) * ((b.lo : ℝ) / (iScale2 : ℝ)))
                 ((a.lo : ℝ) / (iScale2 : ℝ) * ((b.hi : ℝ) / (iScale2 : ℝ))))
            (min ((a.hi : ℝ) / (iScale2 : ℝ) * ((b.lo : ℝ) / (iScale2 : ℝ)))
                 ((a.hi : ℝ) / (iScale2 : ℝ) * ((b.hi : ℝ) / (iScale2 : ℝ)))) := by
      dsimp [loI]
      have hpos : (0 : ℝ) ≤ (iScale2 : ℝ) * (iScale2 : ℝ) := (mul_pos hs hs).le
      simp only [Int.cast_min, Int.cast_mul, min_div_of_nonneg _ _ hpos, div_mul_div_comm]
    rw [h1]; exact hq.1
  have hcast_hi : x * y ≤ (hiI : ℝ) / ((iScale2 : ℝ) * (iScale2 : ℝ)) := by
    have h1 : (hiI : ℝ) / ((iScale2 : ℝ) * (iScale2 : ℝ)) =
        max (max ((a.lo : ℝ) / (iScale2 : ℝ) * ((b.lo : ℝ) / (iScale2 : ℝ)))
                 ((a.lo : ℝ) / (iScale2 : ℝ) * ((b.hi : ℝ) / (iScale2 : ℝ))))
            (max ((a.hi : ℝ) / (iScale2 : ℝ) * ((b.lo : ℝ) / (iScale2 : ℝ)))
                 ((a.hi : ℝ) / (iScale2 : ℝ) * ((b.hi : ℝ) / (iScale2 : ℝ)))) := by
      dsimp [hiI]
      have hpos : (0 : ℝ) ≤ (iScale2 : ℝ) * (iScale2 : ℝ) := (mul_pos hs hs).le
      simp only [Int.cast_max, Int.cast_mul, max_div_of_nonneg _ _ hpos, div_mul_div_comm]
    rw [h1]; exact hq.2
  have hs_nat : ((iScale2Nat : ℕ) : ℝ) = (iScale2 : ℝ) := by
    unfold iScale2Nat iScale2; norm_num
  constructor
  · have hfd := fdivNat_le_div_real2 loI iScale2Nat_pos
    rw [hs_nat] at hfd
    have hdiv := div_le_div_of_nonneg_right hfd hs.le
    rw [div_div] at hdiv
    exact hdiv.trans hcast_lo
  · have hcd := div_real_le_cdivNat2 hiI iScale2Nat_pos
    rw [hs_nat] at hcd
    have hdiv := div_le_div_of_nonneg_right hcd hs.le
    rw [div_div] at hdiv
    exact hcast_hi.trans hdiv

def IBox2.pow (a : IBox2) : ℕ → IBox2
  | 0 => IBox2.ofInt 1
  | 1 => a
  | n + 2 =>
      let h := a.pow ((n + 2) / 2)
      let sq := h.mulFast h
      if (n + 2) % 2 = 0 then sq else sq.mulFast a

lemma IBox2.mem_pow {x : ℝ} {a : IBox2} (ha : a.mem x) :
    ∀ n : ℕ, (a.pow n).mem (x ^ n)
  | 0 => by simpa [IBox2.pow] using IBox2.mem_ofInt 1
  | 1 => by simpa [IBox2.pow] using ha
  | n + 2 => by
      have hk : (n + 2) / 2 < n + 2 := by omega
      have ih := IBox2.mem_pow ha ((n + 2) / 2)
      have hsq := IBox2.mem_mulFast ih ih
      rw [IBox2.pow]
      split_ifs with hev
      · have heq : x ^ ((n + 2) / 2) * x ^ ((n + 2) / 2) = x ^ (n + 2) := by
          rw [← pow_add]; congr 1; omega
        rwa [heq] at hsq
      · have hmul := IBox2.mem_mulFast hsq ha
        have heq : x ^ ((n + 2) / 2) * x ^ ((n + 2) / 2) * x = x ^ (n + 2) := by
          rw [← pow_add, ← pow_succ]; congr 1; omega
        rwa [heq] at hmul
termination_by n => n

def IBox2.divNat (a : IBox2) (d : ℕ) : IBox2 :=
  ⟨fdivNat a.lo d, cdivNat a.hi d⟩

lemma IBox2.mem_divNat {x : ℝ} {a : IBox2} {d : ℕ} (hd : 0 < d) (ha : a.mem x) :
    (a.divNat d).mem (x / (d : ℝ)) := by
  unfold IBox2.mem IBox2.divNat
  have hs : (0 : ℝ) < (iScale2 : ℝ) := iScale2_pos
  have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  constructor
  · have hfd := fdivNat_le_div_real2 a.lo hd
    calc ((fdivNat a.lo d : ℤ) : ℝ) / (iScale2 : ℝ)
        ≤ ((a.lo : ℝ) / (d : ℝ)) / (iScale2 : ℝ) := div_le_div_of_nonneg_right hfd hs.le
      _ = ((a.lo : ℝ) / (iScale2 : ℝ)) / (d : ℝ) := by ring
      _ ≤ x / (d : ℝ) := div_le_div_of_nonneg_right ha.1 hd_r.le
  · have hcd := div_real_le_cdivNat2 a.hi hd
    calc x / (d : ℝ)
        ≤ ((a.hi : ℝ) / (iScale2 : ℝ)) / (d : ℝ) := div_le_div_of_nonneg_right ha.2 hd_r.le
      _ = ((a.hi : ℝ) / (d : ℝ)) / (iScale2 : ℝ) := by ring
      _ ≤ ((cdivNat a.hi d : ℤ) : ℝ) / (iScale2 : ℝ) := div_le_div_of_nonneg_right hcd hs.le

def IBox2.pi : IBox2 := ⟨314159265358979323846, 314159265358979323847⟩

lemma IBox2.mem_pi : IBox2.pi.mem Real.pi := by
  unfold IBox2.mem IBox2.pi iScale2
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  constructor <;> linarith

def IBox2.e : IBox2 := ⟨271828182845904523536, 271828182845904523537⟩

lemma IBox2.mem_e : IBox2.e.mem (Real.exp 1) := by
  unfold IBox2.mem IBox2.e iScale2
  have hbd := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 23) (by decide)
  have hsum_lo : (271828182845904523536 : ℝ) / (100000000000000000000 : ℝ) ≤
      (∑ m ∈ Finset.range 23, (1 : ℝ) ^ m / (Nat.factorial m : ℝ)) -
        |(1 : ℝ)| ^ 23 * ((24 : ℝ) / ((Nat.factorial 23 : ℝ) * 23)) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hsum_hi :
      (∑ m ∈ Finset.range 23, (1 : ℝ) ^ m / (Nat.factorial m : ℝ)) +
        |(1 : ℝ)| ^ 23 * ((24 : ℝ) / ((Nat.factorial 23 : ℝ) * 23)) ≤
      (271828182845904523537 : ℝ) / (100000000000000000000 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have h1 := (abs_le.mp hbd).1
  have h2 := (abs_le.mp hbd).2
  simp only [Nat.succ_eq_add_one] at h1 h2
  constructor <;> linarith

def IBox2.eInv : IBox2 := ⟨36787944117144232159, 36787944117144232160⟩

lemma IBox2.mem_eInv : IBox2.eInv.mem (Real.exp (-1)) := by
  unfold IBox2.mem IBox2.eInv iScale2
  have hbd := Real.exp_bound (x := (-1 : ℝ)) (by norm_num) (n := 23) (by decide)
  have hsum_lo : (36787944117144232159 : ℝ) / (100000000000000000000 : ℝ) ≤
      (∑ m ∈ Finset.range 23, (-1 : ℝ) ^ m / (Nat.factorial m : ℝ)) -
        |(-1 : ℝ)| ^ 23 * ((24 : ℝ) / ((Nat.factorial 23 : ℝ) * 23)) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hsum_hi :
      (∑ m ∈ Finset.range 23, (-1 : ℝ) ^ m / (Nat.factorial m : ℝ)) +
        |(-1 : ℝ)| ^ 23 * ((24 : ℝ) / ((Nat.factorial 23 : ℝ) * 23)) ≤
      (36787944117144232160 : ℝ) / (100000000000000000000 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have h1 := (abs_le.mp hbd).1
  have h2 := (abs_le.mp hbd).2
  simp only [Nat.succ_eq_add_one] at h1 h2
  constructor <;> linarith

/-- Degree-18 Taylor polynomial for `Real.exp x` on `|x| ≤ 1/2`. -/
def expPoly18Aux (r : IBox2) : ℕ → IBox2 → IBox2 → IBox2
  | 0, _, acc => acc
  | k + 1, cur, acc =>
      let n := 19 - (k + 1)
      let nxt := (cur.mulFast r).divNat n
      expPoly18Aux r k nxt (acc.add nxt)

def IBox2.expPoly18 (r : IBox2) : IBox2 :=
  (expPoly18Aux r 17 r ((IBox2.ofInt 1).add r)).widen 1

private lemma mem_expPoly18Aux {x : ℝ} {r : IBox2} (hr : r.mem x) :
    ∀ (k : ℕ) (hk : k ≤ 17) (cur acc : IBox2) (accVal : ℝ),
      cur.mem (x ^ (18 - k) / (Nat.factorial (18 - k) : ℝ)) →
      acc.mem accVal →
      (expPoly18Aux r k cur acc).mem
        (accVal + ∑ i ∈ Finset.range k,
          x ^ (19 - k + i) / (Nat.factorial (19 - k + i) : ℝ))
  | 0, _, _, _, _, _, hacc => by
      simp only [expPoly18Aux, Finset.range_zero, Finset.sum_empty, add_zero]
      exact hacc
  | k + 1, hk, cur, acc, accVal, hcur, hacc => by
      simp only [expPoly18Aux]
      have hn_pos : 0 < 19 - (k + 1) := by omega
      have hnext : ((cur.mulFast r).divNat (19 - (k + 1))).mem
          (x ^ (18 - k) / (Nat.factorial (18 - k) : ℝ)) := by
        have h1 := IBox2.mem_divNat hn_pos (IBox2.mem_mulFast hcur hr)
        have hfne : (Nat.factorial (18 - (k + 1)) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne : ((19 - (k + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        have heq1 : 18 - k = 18 - (k + 1) + 1 := by omega
        have heq2 : 19 - (k + 1) = 18 - (k + 1) + 1 := by omega
        have hval : x ^ (18 - (k + 1)) / (Nat.factorial (18 - (k + 1)) : ℝ) * x /
            ((19 - (k + 1) : ℕ) : ℝ) = x ^ (18 - k) / (Nat.factorial (18 - k) : ℝ) := by
          rw [heq1, heq2, pow_succ, Nat.factorial_succ]
          push_cast
          field_simp [hfne, hne]
        rwa [hval] at h1
      have ih := mem_expPoly18Aux hr k (by omega)
        ((cur.mulFast r).divNat (19 - (k + 1)))
        (acc.add ((cur.mulFast r).divNat (19 - (k + 1))))
        (accVal + x ^ (18 - k) / (Nat.factorial (18 - k) : ℝ))
        hnext (IBox2.mem_add hacc hnext)
      have hsum : accVal + ∑ i ∈ Finset.range (k + 1),
          x ^ (19 - (k + 1) + i) / (Nat.factorial (19 - (k + 1) + i) : ℝ) =
          (accVal + x ^ (18 - k) / (Nat.factorial (18 - k) : ℝ)) +
          ∑ i ∈ Finset.range k, x ^ (19 - k + i) / (Nat.factorial (19 - k + i) : ℝ) := by
        rw [Finset.sum_range_succ']
        have h0 : 19 - (k + 1) + 0 = 18 - k := by omega
        rw [h0]
        have hcongr : ∑ i ∈ Finset.range k,
            x ^ (19 - (k + 1) + (i + 1)) / (Nat.factorial (19 - (k + 1) + (i + 1)) : ℝ) =
            ∑ i ∈ Finset.range k, x ^ (19 - k + i) / (Nat.factorial (19 - k + i) : ℝ) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hi : 19 - (k + 1) + (i + 1) = 19 - k + i := by omega
          rw [hi]
        rw [hcongr]
        ring
      rw [hsum]
      exact ih

lemma IBox2.mem_expPoly18 {x : ℝ} {r : IBox2} (hr : r.mem x) (hsmall : |x| ≤ 1 / 2) :
    r.expPoly18.mem (Real.exp x) := by
  unfold IBox2.expPoly18
  have hcur1 : r.mem (x ^ (18 - 17) / (Nat.factorial (18 - 17) : ℝ)) := by
    simpa only [Nat.reduceSub, pow_one, Nat.factorial_one, Nat.cast_one, div_one] using hr
  have hacc1 : ((IBox2.ofInt 1).add r).mem (1 + x) :=
    IBox2.mem_add (by simpa only [Int.cast_one] using IBox2.mem_ofInt 1) hr
  have hpoly := mem_expPoly18Aux hr 17 le_rfl r ((IBox2.ofInt 1).add r) (1 + x) hcur1 hacc1
  have hsum_eq : (1 + x) + ∑ i ∈ Finset.range 17,
      x ^ (19 - 17 + i) / (Nat.factorial (19 - 17 + i) : ℝ) =
      ∑ m ∈ Finset.range 19, x ^ m / (Nat.factorial m : ℝ) := by
    rw [Finset.sum_range_succ' (n := 18), Finset.sum_range_succ' (n := 17)]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.reduceSub]
    have hc : ∑ k ∈ Finset.range 17, x ^ (2 + k) / (Nat.factorial (2 + k) : ℝ) =
        ∑ k ∈ Finset.range 17, x ^ (k + 1 + 1) / (Nat.factorial (k + 1 + 1) : ℝ) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hk : 2 + k = k + 1 + 1 := by omega
      rw [hk]
    rw [hc]; ring
  rw [hsum_eq] at hpoly
  have hbd := Real.exp_bound (hsmall.trans (by norm_num)) (n := 19) (by decide)
  have herr : |x| ^ 19 * ((20 : ℝ) / ((Nat.factorial 19 : ℝ) * 19)) ≤ ((1 : ℤ) : ℝ) / (iScale2 : ℝ) := by
    have hp := pow_le_pow_left₀ (abs_nonneg x) hsmall 19
    have hc : (1 / 2 : ℝ) ^ 19 * ((20 : ℝ) / ((Nat.factorial 19 : ℝ) * 19)) ≤
        ((1 : ℤ) : ℝ) / (iScale2 : ℝ) := by
      unfold iScale2; norm_num [Nat.factorial]
    exact (mul_le_mul_of_nonneg_right hp (by positivity)).trans hc
  exact IBox2.mem_widen hpoly (by simpa only [Nat.succ_eq_add_one] using hbd.trans herr)

/-- Fast, high-precision `Real.exp (num / den)` via integer rounding + `IBox2.e` + `expPoly18`. -/
def IBox2.expSplit2 (num den : ℤ) : IBox2 :=
  let n : ℤ := (2 * num + den) / (2 * den)
  let r : ℤ := num - n * den
  let ep := (IBox2.ofRat r den).expPoly18
  if intLeB 0 n then
    (IBox2.e.pow n.toNat).mulFast ep
  else
    (IBox2.eInv.pow (-n).toNat).mulFast ep

lemma IBox2.mem_expSplit2 (num : ℤ) {den : ℤ} (hden : 0 < den) :
    (IBox2.expSplit2 num den).mem (Real.exp ((num : ℝ) / (den : ℝ))) := by
  unfold IBox2.expSplit2
  set n : ℤ := (2 * num + den) / (2 * den)
  set r : ℤ := num - n * den
  have h2den : (0 : ℤ) < 2 * den := by omega
  have hdiv_le : n * (2 * den) ≤ 2 * num + den := Int.ediv_mul_le (2 * num + den) h2den.ne'
  have hdiv_lt : 2 * num + den < (n + 1) * (2 * den) := by
    have hrem := Int.emod_lt_of_pos (2 * num + den) h2den
    have heq := Int.mul_ediv_add_emod (2 * num + den) (2 * den)
    linarith
  have hr_bounds : -den ≤ 2 * r ∧ 2 * r ≤ den := by
    dsimp [r]; constructor <;> linarith
  have hden_r : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hsmall : |(r : ℝ) / (den : ℝ)| ≤ 1 / 2 := by
    rw [abs_le]
    have h1 : (-den : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hr_bounds.1
    have h2 : 2 * (r : ℝ) ≤ (den : ℝ) := by exact_mod_cast hr_bounds.2
    constructor
    · rw [le_div_iff₀ hden_r]; linarith only [h1]
    · rw [div_le_iff₀ hden_r]; linarith only [h2]
  have hep : (IBox2.ofRat r den).expPoly18.mem (Real.exp ((r : ℝ) / (den : ℝ))) :=
    IBox2.mem_expPoly18 (IBox2.mem_ofRat r hden) hsmall
  have hsplit : Real.exp ((num : ℝ) / (den : ℝ)) =
      Real.exp (n : ℝ) * Real.exp ((r : ℝ) / (den : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    have hreq : (r : ℝ) = (num : ℝ) - (n : ℝ) * (den : ℝ) := by dsimp [r]; push_cast; ring
    rw [hreq]; field_simp [hden_r.ne']; ring
  rw [hsplit]
  by_cases hn : 0 ≤ n
  · have hb : intLeB 0 n = true := (intLeB_eq_true_iff _ _).mpr hn
    simp only [hb, ↓reduceIte]
    have he_pow : (IBox2.e.pow n.toNat).mem (Real.exp (n : ℝ)) := by
      have h1 := IBox2.mem_pow IBox2.mem_e n.toNat
      have heq : Real.exp 1 ^ n.toNat = Real.exp (n : ℝ) := by
        rw [← Real.exp_nat_mul, mul_one]
        congr 1
        have hcast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
        exact_mod_cast hcast
      rwa [heq] at h1
    exact IBox2.mem_mulFast he_pow hep
  · have hb : intLeB 0 n = false := by
      cases hq : intLeB 0 n
      · rfl
      · exact (hn ((intLeB_eq_true_iff _ _).mp hq)).elim
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hneg_nn : 0 ≤ -n := by omega
    have he_pow : (IBox2.eInv.pow (-n).toNat).mem (Real.exp (n : ℝ)) := by
      have h1 := IBox2.mem_pow IBox2.mem_eInv (-n).toNat
      have heq : Real.exp (-1) ^ (-n).toNat = Real.exp (n : ℝ) := by
        rw [← Real.exp_nat_mul]
        congr 1
        have hcast : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg hneg_nn
        have hc_r : (((-n).toNat : ℕ) : ℝ) = -(n : ℝ) := by exact_mod_cast hcast
        rw [hc_r]; ring
      rwa [heq] at h1
    exact IBox2.mem_mulFast he_pow hep

/-- Universal Taylor remainder bounds for `Real.cos` and `Real.sin` on `0 ≤ x` for any order `N`. -/
lemma cos_sin_taylor_bound :
    ∀ (N : ℕ) (x : ℝ), 0 ≤ x →
      |Real.cos x - ∑ k ∈ Finset.range N,
        (-1 : ℝ) ^ k * x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)| ≤
        x ^ (2 * N) / (Nat.factorial (2 * N) : ℝ) ∧
      |Real.sin x - ∑ k ∈ Finset.range N,
        (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)| ≤
        x ^ (2 * N + 1) / (Nat.factorial (2 * N + 1) : ℝ)
  | 0, x, hx => by
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, mul_zero, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one]
      exact ⟨Real.abs_cos_le_one x, (Real.abs_sin_le_abs).trans (by rw [abs_of_nonneg hx])⟩
  | N + 1, x, hx => by
      have hcos_next : ∀ y : ℝ, 0 ≤ y →
          |Real.cos y - ∑ k ∈ Finset.range (N + 1),
            (-1 : ℝ) ^ k * y ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)| ≤
            y ^ (2 * (N + 1)) / (Nat.factorial (2 * (N + 1)) : ℝ) := by
        intro y hy
        set S : ℝ → ℝ := fun t =>
          ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)
        set R : ℝ → ℝ := fun t => t ^ (2 * N + 1) / (Nat.factorial (2 * N + 1) : ℝ)
        have hS_int : IntervalIntegrable S volume 0 y := by
          apply Continuous.intervalIntegrable; fun_prop
        have hR_int : IntervalIntegrable R volume 0 y := by
          apply Continuous.intervalIntegrable; fun_prop
        have hsin_int : IntervalIntegrable Real.sin volume 0 y :=
          Real.continuous_sin.intervalIntegrable 0 y
        have hlo := intervalIntegral.integral_mono_on hy (hS_int.sub hR_int) hsin_int
          (fun t ht => by
            have h := (abs_le.mp (cos_sin_taylor_bound N t ht.1).2).1
            dsimp [S, R]; linarith)
        have hhi := intervalIntegral.integral_mono_on hy hsin_int (hS_int.add hR_int)
          (fun t ht => by
            have h := (abs_le.mp (cos_sin_taylor_bound N t ht.1).2).2
            dsimp [S, R]; linarith)
        rw [intervalIntegral.integral_sub hS_int hR_int, integral_sin, Real.cos_zero] at hlo
        rw [intervalIntegral.integral_add hS_int hR_int, integral_sin, Real.cos_zero] at hhi
        have hIntR : ∫ t in (0 : ℝ)..y, R t =
            y ^ (2 * (N + 1)) / (Nat.factorial (2 * (N + 1)) : ℝ) := by
          dsimp [R]
          rw [intervalIntegral.integral_div, integral_pow, zero_pow (by omega), sub_zero]
          have h1 : 2 * N + 1 + 1 = 2 * (N + 1) := by omega
          have hfac : (Nat.factorial (2 * (N + 1)) : ℝ) =
              ((2 * N + 1 : ℕ) + 1 : ℝ) * (Nat.factorial (2 * N + 1) : ℝ) := by
            have h2 : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
            rw [h2, Nat.factorial_succ]; push_cast; ring
          rw [h1, div_div, hfac]
        have hIntS : ∫ t in (0 : ℝ)..y, S t =
            1 - ∑ k ∈ Finset.range (N + 1),
              (-1 : ℝ) ^ k * y ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) := by
          dsimp [S]
          have hsum_int : ∀ s : Finset ℕ,
              ∫ t in (0 : ℝ)..y, ∑ k ∈ s, (-1 : ℝ) ^ k * t ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ) =
                ∑ k ∈ s, ∫ t in (0 : ℝ)..y, (-1 : ℝ) ^ k * t ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ) := by
            intro s
            refine Finset.induction_on s (by simp) (fun a s' ha ih => ?_)
            simp only [Finset.sum_insert ha]
            have hca : Continuous (fun t : ℝ => (-1 : ℝ) ^ a * t ^ (2 * a + 1) / (Nat.factorial (2 * a + 1) : ℝ)) :=
              (continuous_const.mul (continuous_id.pow _)).div_const _
            have hcs : Continuous (fun t : ℝ => ∑ k ∈ s', (-1 : ℝ) ^ k * t ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)) :=
              continuous_finset_sum s' (fun k _ => (continuous_const.mul (continuous_id.pow _)).div_const _)
            rw [intervalIntegral.integral_add (hca.intervalIntegrable 0 y) (hcs.intervalIntegrable 0 y), ih]
          rw [hsum_int]
          rw [Finset.sum_range_succ']
          simp only [mul_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one]
          have hcongr : ∑ k ∈ Finset.range N,
              ∫ t in (0 : ℝ)..y, (-1 : ℝ) ^ k * t ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ) =
              -(∑ k ∈ Finset.range N,
                (-1 : ℝ) ^ (k + 1) * y ^ (2 * (k + 1)) / (Nat.factorial (2 * (k + 1)) : ℝ)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow,
              zero_pow (by omega), sub_zero]
            have h1 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
            rw [h1, pow_succ]
            have hf : (Nat.factorial (2 * (k + 1)) : ℝ) =
                ((2 * (k + 1) : ℕ) : ℝ) * (Nat.factorial (2 * k + 1) : ℝ) := by
              have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
              rw [h2, Nat.factorial_succ]; push_cast; ring
            rw [hf]
            have hf1 : (Nat.factorial (2 * k + 1) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hf2 : ((2 * (k + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hf1, hf2]
            ring
          rw [hcongr]; ring
        rw [hIntR, hIntS] at hlo hhi
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      refine ⟨hcos_next x hx, ?_⟩
      set C : ℝ → ℝ := fun t =>
        ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * t ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)
      set R2 : ℝ → ℝ := fun t => t ^ (2 * (N + 1)) / (Nat.factorial (2 * (N + 1)) : ℝ)
      have hC_int : IntervalIntegrable C volume 0 x := by
        apply Continuous.intervalIntegrable; fun_prop
      have hR2_int : IntervalIntegrable R2 volume 0 x := by
        apply Continuous.intervalIntegrable; fun_prop
      have hcos_int : IntervalIntegrable Real.cos volume 0 x :=
        Real.continuous_cos.intervalIntegrable 0 x
      have hlo := intervalIntegral.integral_mono_on hx (hC_int.sub hR2_int) hcos_int
        (fun t ht => by
          have h := (abs_le.mp (hcos_next t ht.1)).1
          dsimp [C, R2]; linarith)
      have hhi := intervalIntegral.integral_mono_on hx hcos_int (hC_int.add hR2_int)
        (fun t ht => by
          have h := (abs_le.mp (hcos_next t ht.1)).2
          dsimp [C, R2]; linarith)
      rw [intervalIntegral.integral_sub hC_int hR2_int, integral_cos, Real.sin_zero, sub_zero] at hlo
      rw [intervalIntegral.integral_add hC_int hR2_int, integral_cos, Real.sin_zero, sub_zero] at hhi
      have hIntR2 : ∫ t in (0 : ℝ)..x, R2 t =
          x ^ (2 * (N + 1) + 1) / (Nat.factorial (2 * (N + 1) + 1) : ℝ) := by
        dsimp [R2]
        rw [intervalIntegral.integral_div, integral_pow, zero_pow (by omega), sub_zero, div_div]
        congr 1
        rw [Nat.factorial_succ]; push_cast; ring
      have hIntC : ∫ t in (0 : ℝ)..x, C t =
          ∑ k ∈ Finset.range (N + 1),
            (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ) := by
        dsimp [C]
        have hsum_int : ∀ s : Finset ℕ,
            ∫ t in (0 : ℝ)..x, ∑ k ∈ s, (-1 : ℝ) ^ k * t ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) =
              ∑ k ∈ s, ∫ t in (0 : ℝ)..x, (-1 : ℝ) ^ k * t ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) := by
          intro s
          refine Finset.induction_on s (by simp) (fun a s' ha ih => ?_)
          simp only [Finset.sum_insert ha]
          have hca : Continuous (fun t : ℝ => (-1 : ℝ) ^ a * t ^ (2 * a) / (Nat.factorial (2 * a) : ℝ)) :=
            (continuous_const.mul (continuous_id.pow _)).div_const _
          have hcs : Continuous (fun t : ℝ => ∑ k ∈ s', (-1 : ℝ) ^ k * t ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) :=
            continuous_finset_sum s' (fun k _ => (continuous_const.mul (continuous_id.pow _)).div_const _)
          rw [intervalIntegral.integral_add (hca.intervalIntegrable 0 x) (hcs.intervalIntegrable 0 x), ih]
        rw [hsum_int]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow,
          zero_pow (by omega), sub_zero]
        have hf : (Nat.factorial (2 * k + 1) : ℝ) =
            ((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial (2 * k) : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [hf]
        have hf1 : (Nat.factorial (2 * k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf2 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hf1, hf2]
        ring
      rw [hIntR2, hIntC] at hlo hhi
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩

/-- Degree-18/19 Taylor evaluation of `(cos u, sin u)` on `0 ≤ u ≤ π/4`. -/
def cosSinPoly18Aux (u2 : IBox2) : ℕ → IBox2 → IBox2 → IBox2 → IBox2 → IBox2 × IBox2
  | 0, _, _, cAcc, sAcc => (cAcc, sAcc)
  | rem + 1, cTerm, sTerm, cAcc, sAcc =>
      let k := 10 - (rem + 1)
      let cNext := ((cTerm.mulFast u2).divNat ((2 * k - 1) * (2 * k))).neg
      let sNext := ((sTerm.mulFast u2).divNat ((2 * k) * (2 * k + 1))).neg
      cosSinPoly18Aux u2 rem cNext sNext (cAcc.add cNext) (sAcc.add sNext)

def IBox2.cosSinPoly18 (u : IBox2) : IBox2 × IBox2 :=
  let u2 := u.mulFast u
  let (c, s) := cosSinPoly18Aux u2 9 (IBox2.ofInt 1) u (IBox2.ofInt 1) u
  (c.widen 1, s.widen 1)

private lemma mem_cosSinPoly18Aux {x : ℝ} {u2 : IBox2} (hu2 : u2.mem (x ^ 2)) :
    ∀ (rem : ℕ) (hrem : rem ≤ 9) (cTerm sTerm cAcc sAcc : IBox2) (cVal sVal : ℝ),
      cTerm.mem ((-1 : ℝ) ^ (9 - rem) * x ^ (2 * (9 - rem)) / (Nat.factorial (2 * (9 - rem)) : ℝ)) →
      sTerm.mem ((-1 : ℝ) ^ (9 - rem) * x ^ (2 * (9 - rem) + 1) / (Nat.factorial (2 * (9 - rem) + 1) : ℝ)) →
      cAcc.mem cVal → sAcc.mem sVal →
      let res := cosSinPoly18Aux u2 rem cTerm sTerm cAcc sAcc
      res.1.mem (cVal + ∑ i ∈ Finset.range rem,
        (-1 : ℝ) ^ (10 - rem + i) * x ^ (2 * (10 - rem + i)) / (Nat.factorial (2 * (10 - rem + i)) : ℝ)) ∧
      res.2.mem (sVal + ∑ i ∈ Finset.range rem,
        (-1 : ℝ) ^ (10 - rem + i) * x ^ (2 * (10 - rem + i) + 1) / (Nat.factorial (2 * (10 - rem + i) + 1) : ℝ))
  | 0, _, _, _, _, _, _, _, _, _, hcAcc, hsAcc => by
      simp only [cosSinPoly18Aux, Finset.range_zero, Finset.sum_empty, add_zero]
      exact ⟨hcAcc, hsAcc⟩
  | rem + 1, hrem, cTerm, sTerm, cAcc, sAcc, cVal, sVal, hcTerm, hsTerm, hcAcc, hsAcc => by
      simp only [cosSinPoly18Aux]
      set k := 10 - (rem + 1)
      have hc_den : 0 < (2 * k - 1) * (2 * k) := Nat.mul_pos (by omega) (by omega)
      have hs_den : 0 < (2 * k) * (2 * k + 1) := Nat.mul_pos (by omega) (by omega)
      have hcNext : (((cTerm.mulFast u2).divNat ((2 * k - 1) * (2 * k))).neg).mem
          ((-1 : ℝ) ^ (9 - rem) * x ^ (2 * (9 - rem)) / (Nat.factorial (2 * (9 - rem)) : ℝ)) := by
        have h1 := IBox2.mem_neg (IBox2.mem_divNat hc_den (IBox2.mem_mulFast hcTerm hu2))
        have hf_eq : (Nat.factorial (2 * (9 - rem)) : ℝ) =
            (((2 * k - 1) * (2 * k) : ℕ) : ℝ) * (Nat.factorial (2 * (9 - (rem + 1))) : ℝ) := by
          have h2 : 2 * (9 - rem) = (2 * (9 - (rem + 1)) + 1) + 1 := by omega
          have h3 : 2 * (9 - (rem + 1)) + 1 = 2 * k - 1 := by omega
          have h4 : 2 * k - 1 + 1 = 2 * k := by omega
          rw [h2, Nat.factorial_succ, Nat.factorial_succ, h3, h4]
          push_cast; ring
        have hval : -((-1 : ℝ) ^ (9 - (rem + 1)) * x ^ (2 * (9 - (rem + 1))) /
            (Nat.factorial (2 * (9 - (rem + 1))) : ℝ) * x ^ 2 / (((2 * k - 1) * (2 * k) : ℕ) : ℝ)) =
            (-1 : ℝ) ^ (9 - rem) * x ^ (2 * (9 - rem)) / (Nat.factorial (2 * (9 - rem)) : ℝ) := by
          rw [hf_eq]
          have hp1 : 9 - rem = (9 - (rem + 1)) + 1 := by omega
          have hp2 : 2 * (9 - rem) = 2 * (9 - (rem + 1)) + 2 := by omega
          rw [hp2, pow_add, hp1, pow_succ]
          have hne1 : (Nat.factorial (2 * (9 - (rem + 1))) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hne2 : (((2 * k - 1) * (2 * k) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc_den.ne'
          field_simp [hne1, hne2]
          ring
        rwa [hval] at h1
      have hsNext : (((sTerm.mulFast u2).divNat ((2 * k) * (2 * k + 1))).neg).mem
          ((-1 : ℝ) ^ (9 - rem) * x ^ (2 * (9 - rem) + 1) / (Nat.factorial (2 * (9 - rem) + 1) : ℝ)) := by
        have h1 := IBox2.mem_neg (IBox2.mem_divNat hs_den (IBox2.mem_mulFast hsTerm hu2))
        have hf_eq : (Nat.factorial (2 * (9 - rem) + 1) : ℝ) =
            (((2 * k) * (2 * k + 1) : ℕ) : ℝ) * (Nat.factorial (2 * (9 - (rem + 1)) + 1) : ℝ) := by
          have h2 : 2 * (9 - rem) + 1 = (2 * (9 - (rem + 1)) + 1 + 1) + 1 := by omega
          have h3 : 2 * (9 - (rem + 1)) + 1 + 1 = 2 * k := by omega
          rw [h2, Nat.factorial_succ, Nat.factorial_succ, h3]
          push_cast; ring
        have hval : -((-1 : ℝ) ^ (9 - (rem + 1)) * x ^ (2 * (9 - (rem + 1)) + 1) /
            (Nat.factorial (2 * (9 - (rem + 1)) + 1) : ℝ) * x ^ 2 / (((2 * k) * (2 * k + 1) : ℕ) : ℝ)) =
            (-1 : ℝ) ^ (9 - rem) * x ^ (2 * (9 - rem) + 1) / (Nat.factorial (2 * (9 - rem) + 1) : ℝ) := by
          rw [hf_eq]
          have hp1 : 9 - rem = (9 - (rem + 1)) + 1 := by omega
          have hp2 : 2 * (9 - rem) + 1 = (2 * (9 - (rem + 1)) + 1) + 2 := by omega
          rw [hp2, pow_add, hp1, pow_succ]
          have hne1 : (Nat.factorial (2 * (9 - (rem + 1)) + 1) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hne2 : (((2 * k) * (2 * k + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_den.ne'
          field_simp [hne1, hne2]
          ring
        rwa [hval] at h1
      have ih := mem_cosSinPoly18Aux hu2 rem (by omega)
        (((cTerm.mulFast u2).divNat ((2 * k - 1) * (2 * k))).neg)
        (((sTerm.mulFast u2).divNat ((2 * k) * (2 * k + 1))).neg)
        (cAcc.add (((cTerm.mulFast u2).divNat ((2 * k - 1) * (2 * k))).neg))
        (sAcc.add (((sTerm.mulFast u2).divNat ((2 * k) * (2 * k + 1))).neg))
        (cVal + (-1 : ℝ) ^ (9 - rem) * x ^ (2 * (9 - rem)) / (Nat.factorial (2 * (9 - rem)) : ℝ))
        (sVal + (-1 : ℝ) ^ (9 - rem) * x ^ (2 * (9 - rem) + 1) / (Nat.factorial (2 * (9 - rem) + 1) : ℝ))
        hcNext hsNext (IBox2.mem_add hcAcc hcNext) (IBox2.mem_add hsAcc hsNext)
      constructor
      · have hsum : cVal + ∑ i ∈ Finset.range (rem + 1),
            (-1 : ℝ) ^ (10 - (rem + 1) + i) * x ^ (2 * (10 - (rem + 1) + i)) /
              (Nat.factorial (2 * (10 - (rem + 1) + i)) : ℝ) =
            (cVal + (-1 : ℝ) ^ (9 - rem) * x ^ (2 * (9 - rem)) / (Nat.factorial (2 * (9 - rem)) : ℝ)) +
            ∑ i ∈ Finset.range rem,
              (-1 : ℝ) ^ (10 - rem + i) * x ^ (2 * (10 - rem + i)) /
                (Nat.factorial (2 * (10 - rem + i)) : ℝ) := by
          rw [Finset.sum_range_succ']
          have h0 : 10 - (rem + 1) + 0 = 9 - rem := by omega
          rw [h0]
          have hc : ∑ i ∈ Finset.range rem,
              (-1 : ℝ) ^ (10 - (rem + 1) + (i + 1)) * x ^ (2 * (10 - (rem + 1) + (i + 1))) /
                (Nat.factorial (2 * (10 - (rem + 1) + (i + 1))) : ℝ) =
              ∑ i ∈ Finset.range rem,
                (-1 : ℝ) ^ (10 - rem + i) * x ^ (2 * (10 - rem + i)) /
                  (Nat.factorial (2 * (10 - rem + i)) : ℝ) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            have hi : 10 - (rem + 1) + (i + 1) = 10 - rem + i := by omega
            rw [hi]
          rw [hc]; ring
        rw [hsum]; exact ih.1
      · have hsum : sVal + ∑ i ∈ Finset.range (rem + 1),
            (-1 : ℝ) ^ (10 - (rem + 1) + i) * x ^ (2 * (10 - (rem + 1) + i) + 1) /
              (Nat.factorial (2 * (10 - (rem + 1) + i) + 1) : ℝ) =
            (sVal + (-1 : ℝ) ^ (9 - rem) * x ^ (2 * (9 - rem) + 1) / (Nat.factorial (2 * (9 - rem) + 1) : ℝ)) +
            ∑ i ∈ Finset.range rem,
              (-1 : ℝ) ^ (10 - rem + i) * x ^ (2 * (10 - rem + i) + 1) /
                (Nat.factorial (2 * (10 - rem + i) + 1) : ℝ) := by
          rw [Finset.sum_range_succ']
          have h0 : 10 - (rem + 1) + 0 = 9 - rem := by omega
          rw [h0]
          have hc : ∑ i ∈ Finset.range rem,
              (-1 : ℝ) ^ (10 - (rem + 1) + (i + 1)) * x ^ (2 * (10 - (rem + 1) + (i + 1)) + 1) /
                (Nat.factorial (2 * (10 - (rem + 1) + (i + 1)) + 1) : ℝ) =
              ∑ i ∈ Finset.range rem,
                (-1 : ℝ) ^ (10 - rem + i) * x ^ (2 * (10 - rem + i) + 1) /
                  (Nat.factorial (2 * (10 - rem + i) + 1) : ℝ) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            have hi : 10 - (rem + 1) + (i + 1) = 10 - rem + i := by omega
            rw [hi]
          rw [hc]; ring
        rw [hsum]; exact ih.2

lemma IBox2.mem_cosSinPoly18 {x : ℝ} {u : IBox2} (hx0 : 0 ≤ x) (hx1 : x ≤ 4 / 5) (hu : u.mem x) :
    (u.cosSinPoly18).1.mem (Real.cos x) ∧ (u.cosSinPoly18).2.mem (Real.sin x) := by
  unfold IBox2.cosSinPoly18
  dsimp only
  have hu2 : (u.mulFast u).mem (x ^ 2) := by
    rw [sq]; exact IBox2.mem_mulFast hu hu
  have hc0 : (IBox2.ofInt 1).mem ((-1 : ℝ) ^ (9 - 9) * x ^ (2 * (9 - 9)) / (Nat.factorial (2 * (9 - 9)) : ℝ)) := by
    simpa only [Nat.sub_self, mul_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one,
      Int.cast_one] using IBox2.mem_ofInt 1
  have hs0 : u.mem ((-1 : ℝ) ^ (9 - 9) * x ^ (2 * (9 - 9) + 1) / (Nat.factorial (2 * (9 - 9) + 1) : ℝ)) := by
    simpa only [Nat.sub_self, mul_zero, zero_add, pow_zero, one_mul, pow_one, Nat.factorial_one,
      Nat.cast_one, div_one] using hu
  have haux := mem_cosSinPoly18Aux hu2 9 le_rfl (IBox2.ofInt 1) u (IBox2.ofInt 1) u 1 x
    hc0 hs0 (by simpa only [Int.cast_one] using IBox2.mem_ofInt 1) hu
  have hcSum : 1 + ∑ i ∈ Finset.range 9,
      (-1 : ℝ) ^ (10 - 9 + i) * x ^ (2 * (10 - 9 + i)) / (Nat.factorial (2 * (10 - 9 + i)) : ℝ) =
      ∑ k ∈ Finset.range 10, (-1 : ℝ) ^ k * x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) := by
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [mul_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one, Nat.reduceSub]
    rw [add_comm (1 : ℝ)]; congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Nat.add_comm 1 k]
  have hsSum : x + ∑ i ∈ Finset.range 9,
      (-1 : ℝ) ^ (10 - 9 + i) * x ^ (2 * (10 - 9 + i) + 1) / (Nat.factorial (2 * (10 - 9 + i) + 1) : ℝ) =
      ∑ k ∈ Finset.range 10, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ) := by
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [mul_zero, zero_add, pow_zero, one_mul, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
      Nat.reduceSub]
    rw [add_comm x]; congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Nat.add_comm 1 k]
  have hbd := cos_sin_taylor_bound 10 x hx0
  have herr_c : x ^ 20 / (Nat.factorial 20 : ℝ) ≤ ((1 : ℤ) : ℝ) / (iScale2 : ℝ) := by
    have hp := pow_le_pow_left₀ hx0 hx1 20
    have hc : (4 / 5 : ℝ) ^ 20 / (Nat.factorial 20 : ℝ) ≤ ((1 : ℤ) : ℝ) / (iScale2 : ℝ) := by
      unfold iScale2; norm_num [Nat.factorial]
    exact (div_le_div_of_nonneg_right hp (by positivity)).trans hc
  have herr_s : x ^ 21 / (Nat.factorial 21 : ℝ) ≤ ((1 : ℤ) : ℝ) / (iScale2 : ℝ) := by
    have hp := pow_le_pow_left₀ hx0 hx1 21
    have hc : (4 / 5 : ℝ) ^ 21 / (Nat.factorial 21 : ℝ) ≤ ((1 : ℤ) : ℝ) / (iScale2 : ℝ) := by
      unfold iScale2; norm_num [Nat.factorial]
    exact (div_le_div_of_nonneg_right hp (by positivity)).trans hc
  obtain ⟨haux1, haux2⟩ := haux
  constructor
  · exact IBox2.mem_widen (by rwa [hcSum] at haux1) (hbd.1.trans herr_c)
  · exact IBox2.mem_widen (by rwa [hsSum] at haux2) (hbd.2.trans herr_s)

/-- Exact octant reduction for `(cos(2π k / M), sin(2π k / M))` when `M = 8 * K`. -/
def IBox2.cosSinOctant2 (K k : ℕ) : IBox2 × IBox2 :=
  let km := k % (8 * K)
  let q := km / K
  let rem := km % K
  let u := match q with
    | 0 => IBox2.pi.mulFast (IBox2.ofRat (rem : ℤ) (4 * (K : ℤ)))
    | 1 => IBox2.pi.mulFast (IBox2.ofRat ((K - rem : ℕ) : ℤ) (4 * (K : ℤ)))
    | 2 => IBox2.pi.mulFast (IBox2.ofRat (rem : ℤ) (4 * (K : ℤ)))
    | 3 => IBox2.pi.mulFast (IBox2.ofRat ((K - rem : ℕ) : ℤ) (4 * (K : ℤ)))
    | 4 => IBox2.pi.mulFast (IBox2.ofRat (rem : ℤ) (4 * (K : ℤ)))
    | 5 => IBox2.pi.mulFast (IBox2.ofRat ((K - rem : ℕ) : ℤ) (4 * (K : ℤ)))
    | 6 => IBox2.pi.mulFast (IBox2.ofRat (rem : ℤ) (4 * (K : ℤ)))
    | _ => IBox2.pi.mulFast (IBox2.ofRat ((K - rem : ℕ) : ℤ) (4 * (K : ℤ)))
  let (c, s) := u.cosSinPoly18
  match q with
  | 0 => (c, s)
  | 1 => (s, c)
  | 2 => (s.neg, c)
  | 3 => (c.neg, s)
  | 4 => (c.neg, s.neg)
  | 5 => (s.neg, c.neg)
  | 6 => (s, c.neg)
  | _ => (c, s.neg)

lemma IBox2.mem_cosSinOctant2 {K : ℕ} (hK : 0 < K) (k : ℕ) :
    let res := IBox2.cosSinOctant2 K k
    res.1.mem (Real.cos (2 * Real.pi * (k : ℝ) / ((8 * K : ℕ) : ℝ))) ∧
    res.2.mem (Real.sin (2 * Real.pi * (k : ℝ) / ((8 * K : ℕ) : ℝ))) := by
  unfold IBox2.cosSinOctant2
  set km := k % (8 * K)
  set q := km / K
  set rem := km % K
  have h8K : 0 < 8 * K := by omega
  have hkm_lt : km < 8 * K := Nat.mod_lt k h8K
  have hq_lt : q < 8 := Nat.div_lt_of_lt_mul (by omega)
  have hrem_lt : rem < K := Nat.mod_lt km hK
  have hkm_eq : km = q * K + rem := by
    have h := Nat.div_add_mod km K
    dsimp [q, rem]; linarith
  have hper_c : Real.cos (2 * Real.pi * (k : ℝ) / ((8 * K : ℕ) : ℝ)) =
      Real.cos (2 * Real.pi * (km : ℝ) / ((8 * K : ℕ) : ℝ)) := by
    have hdiv : (k : ℝ) = (km : ℝ) + ((k / (8 * K) : ℕ) : ℝ) * ((8 * K : ℕ) : ℝ) := by
      have h := Nat.div_add_mod k (8 * K)
      have h' : k = km + (k / (8 * K)) * (8 * K) := by dsimp [km]; linarith
      exact_mod_cast h'
    rw [hdiv]
    have hne : ((8 * K : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h8K.ne'
    have harg : 2 * Real.pi * ((km : ℝ) + ((k / (8 * K) : ℕ) : ℝ) * ((8 * K : ℕ) : ℝ)) /
        ((8 * K : ℕ) : ℝ) =
        2 * Real.pi * (km : ℝ) / ((8 * K : ℕ) : ℝ) + ((k / (8 * K) : ℕ) : ℝ) * (2 * Real.pi) := by
      field_simp [hne]
    rw [harg, Real.cos_add_nat_mul_two_pi]
  have hper_s : Real.sin (2 * Real.pi * (k : ℝ) / ((8 * K : ℕ) : ℝ)) =
      Real.sin (2 * Real.pi * (km : ℝ) / ((8 * K : ℕ) : ℝ)) := by
    have hdiv : (k : ℝ) = (km : ℝ) + ((k / (8 * K) : ℕ) : ℝ) * ((8 * K : ℕ) : ℝ) := by
      have h := Nat.div_add_mod k (8 * K)
      have h' : k = km + (k / (8 * K)) * (8 * K) := by dsimp [km]; linarith
      exact_mod_cast h'
    rw [hdiv]
    have hne : ((8 * K : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h8K.ne'
    have harg : 2 * Real.pi * ((km : ℝ) + ((k / (8 * K) : ℕ) : ℝ) * ((8 * K : ℕ) : ℝ)) /
        ((8 * K : ℕ) : ℝ) =
        2 * Real.pi * (km : ℝ) / ((8 * K : ℕ) : ℝ) + ((k / (8 * K) : ℕ) : ℝ) * (2 * Real.pi) := by
      field_simp [hne]
    rw [harg, Real.sin_add_nat_mul_two_pi]
  rw [hper_c, hper_s]
  have h4K : (0 : ℤ) < 4 * (K : ℤ) := by omega
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hpi_le : Real.pi / 4 ≤ 4 / 5 := by linarith [Real.pi_lt_d20]
  have hrem_poly :
      ((IBox2.pi.mulFast (IBox2.ofRat (rem : ℤ) (4 * (K : ℤ)))).cosSinPoly18).1.mem
        (Real.cos (Real.pi * ((rem : ℝ) / (4 * (K : ℝ))))) ∧
      ((IBox2.pi.mulFast (IBox2.ofRat (rem : ℤ) (4 * (K : ℤ)))).cosSinPoly18).2.mem
        (Real.sin (Real.pi * ((rem : ℝ) / (4 * (K : ℝ))))) := by
    have hu : (IBox2.pi.mulFast (IBox2.ofRat (rem : ℤ) (4 * (K : ℤ)))).mem
        (Real.pi * ((rem : ℝ) / (4 * (K : ℝ)))) := by
      have hr := IBox2.mem_ofRat (rem : ℤ) h4K
      have hcast : ((rem : ℤ) : ℝ) / ((4 * (K : ℤ) : ℤ) : ℝ) = (rem : ℝ) / (4 * (K : ℝ)) := by
        push_cast; ring
      rw [hcast] at hr
      exact IBox2.mem_mulFast IBox2.mem_pi hr
    have hx0 : 0 ≤ Real.pi * ((rem : ℝ) / (4 * (K : ℝ))) := by positivity
    have hx1 : Real.pi * ((rem : ℝ) / (4 * (K : ℝ))) ≤ 4 / 5 := by
      have hle : (rem : ℝ) / (4 * (K : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (rem : ℝ) ≤ (K : ℝ) := by exact_mod_cast hrem_lt.le
        linarith
      calc Real.pi * ((rem : ℝ) / (4 * (K : ℝ))) ≤ Real.pi * (1 / 4) :=
            mul_le_mul_of_nonneg_left hle Real.pi_pos.le
        _ = Real.pi / 4 := by ring
        _ ≤ 4 / 5 := hpi_le
    exact IBox2.mem_cosSinPoly18 hx0 hx1 hu
  have hcomp_poly :
      ((IBox2.pi.mulFast (IBox2.ofRat ((K - rem : ℕ) : ℤ) (4 * (K : ℤ)))).cosSinPoly18).1.mem
        (Real.cos (Real.pi * (((K - rem : ℕ) : ℝ) / (4 * (K : ℝ))))) ∧
      ((IBox2.pi.mulFast (IBox2.ofRat ((K - rem : ℕ) : ℤ) (4 * (K : ℤ)))).cosSinPoly18).2.mem
        (Real.sin (Real.pi * (((K - rem : ℕ) : ℝ) / (4 * (K : ℝ))))) := by
    have hu : (IBox2.pi.mulFast (IBox2.ofRat ((K - rem : ℕ) : ℤ) (4 * (K : ℤ)))).mem
        (Real.pi * (((K - rem : ℕ) : ℝ) / (4 * (K : ℝ)))) := by
      have hr := IBox2.mem_ofRat ((K - rem : ℕ) : ℤ) h4K
      have hcast : (((K - rem : ℕ) : ℤ) : ℝ) / ((4 * (K : ℤ) : ℤ) : ℝ) =
          ((K - rem : ℕ) : ℝ) / (4 * (K : ℝ)) := by push_cast; ring
      rw [hcast] at hr
      exact IBox2.mem_mulFast IBox2.mem_pi hr
    have hx0 : 0 ≤ Real.pi * (((K - rem : ℕ) : ℝ) / (4 * (K : ℝ))) := by positivity
    have hx1 : Real.pi * (((K - rem : ℕ) : ℝ) / (4 * (K : ℝ))) ≤ 4 / 5 := by
      have hle : ((K - rem : ℕ) : ℝ) / (4 * (K : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : ((K - rem : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K rem
        linarith
      calc Real.pi * (((K - rem : ℕ) : ℝ) / (4 * (K : ℝ))) ≤ Real.pi * (1 / 4) :=
            mul_le_mul_of_nonneg_left hle Real.pi_pos.le
        _ = Real.pi / 4 := by ring
        _ ≤ 4 / 5 := hpi_le
    exact IBox2.mem_cosSinPoly18 hx0 hx1 hu
  have hkm_cast : (km : ℝ) = (q : ℝ) * (K : ℝ) + (rem : ℝ) := by exact_mod_cast hkm_eq
  have hsub_cast : ((K - rem : ℕ) : ℝ) = (K : ℝ) - (rem : ℝ) := Nat.cast_sub hrem_lt.le
  have hangle : 2 * Real.pi * (km : ℝ) / ((8 * K : ℕ) : ℝ) =
      (q : ℝ) * (Real.pi / 4) + Real.pi * ((rem : ℝ) / (4 * (K : ℝ))) := by
    rw [hkm_cast]; push_cast; field_simp [hKr.ne']; ring
  have hangle_comp : 2 * Real.pi * (km : ℝ) / ((8 * K : ℕ) : ℝ) =
      ((q : ℝ) + 1) * (Real.pi / 4) - Real.pi * (((K - rem : ℕ) : ℝ) / (4 * (K : ℝ))) := by
    rw [hkm_cast, hsub_cast]; push_cast; field_simp [hKr.ne']; ring
  have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by
    clear_value q; omega
  rcases hq_cases with hq | hq | hq | hq | hq | hq | hq | hq
  · rw [hq] at hangle; simp only [show km / K = 0 from hq]
    simp only [Nat.cast_zero, zero_mul, zero_add] at hangle
    rw [hangle]; exact hrem_poly
  · rw [hq] at hangle_comp; simp only [show km / K = 1 from hq]
    have ha : 2 * Real.pi * (km : ℝ) / ((8 * K : ℕ) : ℝ) =
        Real.pi / 2 - Real.pi * (((K - rem : ℕ) : ℝ) / (4 * (K : ℝ))) := by
      rw [hangle_comp]; push_cast; ring
    rw [ha, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    exact ⟨hcomp_poly.2, hcomp_poly.1⟩
  · rw [hq] at hangle; simp only [show km / K = 2 from hq]
    have ha : 2 * Real.pi * (km : ℝ) / ((8 * K : ℕ) : ℝ) =
        Real.pi * ((rem : ℝ) / (4 * (K : ℝ))) + Real.pi / 2 := by
      rw [hangle]; push_cast; ring
    rw [ha, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    exact ⟨IBox2.mem_neg hrem_poly.2, hrem_poly.1⟩
  · rw [hq] at hangle_comp; simp only [show km / K = 3 from hq]
    have ha : 2 * Real.pi * (km : ℝ) / ((8 * K : ℕ) : ℝ) =
        Real.pi - Real.pi * (((K - rem : ℕ) : ℝ) / (4 * (K : ℝ))) := by
      rw [hangle_comp]; push_cast; ring
    rw [ha, Real.cos_pi_sub, Real.sin_pi_sub]
    exact ⟨IBox2.mem_neg hcomp_poly.1, hcomp_poly.2⟩
  · rw [hq] at hangle; simp only [show km / K = 4 from hq]
    have ha : 2 * Real.pi * (km : ℝ) / ((8 * K : ℕ) : ℝ) =
        Real.pi * ((rem : ℝ) / (4 * (K : ℝ))) + Real.pi := by
      rw [hangle]; push_cast; ring
    rw [ha, Real.cos_add_pi, Real.sin_add_pi]
    exact ⟨IBox2.mem_neg hrem_poly.1, IBox2.mem_neg hrem_poly.2⟩
  · rw [hq] at hangle_comp; simp only [show km / K = 5 from hq]
    have ha : 2 * Real.pi * (km : ℝ) / ((8 * K : ℕ) : ℝ) =
        (Real.pi / 2 - Real.pi * (((K - rem : ℕ) : ℝ) / (4 * (K : ℝ)))) + Real.pi := by
      rw [hangle_comp]; push_cast; ring
    rw [ha, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    exact ⟨IBox2.mem_neg hcomp_poly.2, IBox2.mem_neg hcomp_poly.1⟩
  · rw [hq] at hangle; simp only [show km / K = 6 from hq]
    have ha : 2 * Real.pi * (km : ℝ) / ((8 * K : ℕ) : ℝ) =
        (Real.pi * ((rem : ℝ) / (4 * (K : ℝ))) + Real.pi / 2) + Real.pi := by
      rw [hangle]; push_cast; ring
    rw [ha, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_neg]
    exact ⟨hrem_poly.2, IBox2.mem_neg hrem_poly.1⟩
  · rw [hq] at hangle_comp; simp only [show km / K = 7 from hq]
    have ha : 2 * Real.pi * (km : ℝ) / ((8 * K : ℕ) : ℝ) =
        -(Real.pi * (((K - rem : ℕ) : ℝ) / (4 * (K : ℝ)))) + 2 * Real.pi := by
      rw [hangle_comp]; push_cast; ring
    rw [ha, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_neg, Real.sin_neg]
    exact ⟨hcomp_poly.1, IBox2.mem_neg hcomp_poly.2⟩

/-- Complex interval box `[re.lo/10^20, re.hi/10^20] + i [im.lo/10^20, im.hi/10^20]`. -/
structure CBox2 where
  re : IBox2
  im : IBox2
  deriving DecidableEq, Repr

def CBox2.mem (b : CBox2) (z : ℂ) : Prop :=
  b.re.mem z.re ∧ b.im.mem z.im

def CBox2.ofIBox (a : IBox2) : CBox2 := ⟨a, IBox2.ofInt 0⟩

lemma CBox2.mem_ofIBox {x : ℝ} {a : IBox2} (ha : a.mem x) :
    (CBox2.ofIBox a).mem (x : ℂ) := by
  exact ⟨by simpa only [CBox2.ofIBox, Complex.ofReal_re] using ha,
    by simpa only [CBox2.ofIBox, Complex.ofReal_im, Int.cast_zero] using IBox2.mem_ofInt 0⟩

def CBox2.add (a b : CBox2) : CBox2 := ⟨a.re.add b.re, a.im.add b.im⟩

lemma CBox2.mem_add {z w : ℂ} {a b : CBox2} (ha : a.mem z) (hb : b.mem w) :
    (a.add b).mem (z + w) :=
  ⟨by simpa only [CBox2.add, Complex.add_re] using IBox2.mem_add ha.1 hb.1,
   by simpa only [CBox2.add, Complex.add_im] using IBox2.mem_add ha.2 hb.2⟩

def CBox2.neg (a : CBox2) : CBox2 := ⟨a.re.neg, a.im.neg⟩

lemma CBox2.mem_neg {z : ℂ} {a : CBox2} (ha : a.mem z) :
    a.neg.mem (-z) :=
  ⟨by simpa only [CBox2.neg, Complex.neg_re] using IBox2.mem_neg ha.1,
   by simpa only [CBox2.neg, Complex.neg_im] using IBox2.mem_neg ha.2⟩

def CBox2.sub (a b : CBox2) : CBox2 := a.add b.neg

lemma CBox2.mem_sub {z w : ℂ} {a b : CBox2} (ha : a.mem z) (hb : b.mem w) :
    (a.sub b).mem (z - w) := by
  rw [sub_eq_add_neg]; exact CBox2.mem_add ha (CBox2.mem_neg hb)

def CBox2.mulFast (a b : CBox2) : CBox2 :=
  ⟨(a.re.mulFast b.re).sub (a.im.mulFast b.im),
   (a.re.mulFast b.im).add (a.im.mulFast b.re)⟩

lemma CBox2.mem_mulFast {z w : ℂ} {a b : CBox2} (ha : a.mem z) (hb : b.mem w) :
    (a.mulFast b).mem (z * w) :=
  ⟨by simpa only [CBox2.mulFast, Complex.mul_re] using IBox2.mem_sub (IBox2.mem_mulFast ha.1 hb.1) (IBox2.mem_mulFast ha.2 hb.2),
   by simpa only [CBox2.mulFast, Complex.mul_im] using IBox2.mem_add (IBox2.mem_mulFast ha.1 hb.2) (IBox2.mem_mulFast ha.2 hb.1)⟩

def CBox2.pow (a : CBox2) : ℕ → CBox2
  | 0 => CBox2.ofIBox (IBox2.ofInt 1)
  | 1 => a
  | n + 2 =>
      let h := a.pow ((n + 2) / 2)
      let sq := h.mulFast h
      if (n + 2) % 2 = 0 then sq else sq.mulFast a

lemma CBox2.mem_pow {z : ℂ} {a : CBox2} (ha : a.mem z) :
    ∀ n : ℕ, (a.pow n).mem (z ^ n)
  | 0 => by simpa [CBox2.pow] using CBox2.mem_ofIBox (IBox2.mem_ofInt 1)
  | 1 => by simpa [CBox2.pow] using ha
  | n + 2 => by
      have hk : (n + 2) / 2 < n + 2 := by omega
      have ih := CBox2.mem_pow ha ((n + 2) / 2)
      have hsq := CBox2.mem_mulFast ih ih
      rw [CBox2.pow]
      split_ifs with hev
      · have heq : z ^ ((n + 2) / 2) * z ^ ((n + 2) / 2) = z ^ (n + 2) := by
          rw [← pow_add]; congr 1; omega
        rwa [heq] at hsq
      · have hmul := CBox2.mem_mulFast hsq ha
        have heq : z ^ ((n + 2) / 2) * z ^ ((n + 2) / 2) * z = z ^ (n + 2) := by
          rw [← pow_add, ← pow_succ]; congr 1; omega
        rwa [heq] at hmul
termination_by n => n

def CBox2.widen (b : CBox2) (err : ℤ) : CBox2 :=
  ⟨b.re.widen err, b.im.widen err⟩

lemma CBox2.mem_widen {z z₀ : ℂ} {b : CBox2} {err : ℤ}
    (hb : b.mem z₀) (herr : ‖z - z₀‖ ≤ (err : ℝ) / (iScale2 : ℝ)) :
    (b.widen err).mem z := by
  have hre : |z.re - z₀.re| ≤ (err : ℝ) / (iScale2 : ℝ) := by
    have h1 := Complex.abs_re_le_norm (z - z₀)
    simpa only [Complex.sub_re] using h1.trans herr
  have him : |z.im - z₀.im| ≤ (err : ℝ) / (iScale2 : ℝ) := by
    have h1 := Complex.abs_im_le_norm (z - z₀)
    simpa only [Complex.sub_im] using h1.trans herr
  exact ⟨IBox2.mem_widen hb.1 hre, IBox2.mem_widen hb.2 him⟩

def CBox2.ofPolar (rBox cBox sBox : IBox2) : CBox2 :=
  ⟨rBox.mulFast cBox, rBox.mulFast sBox⟩

lemma CBox2.mem_ofPolar {r θ : ℝ} {rBox cBox sBox : IBox2}
    (hr : rBox.mem r) (hc : cBox.mem (Real.cos θ)) (hs : sBox.mem (Real.sin θ)) :
    (CBox2.ofPolar rBox cBox sBox).mem ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  unfold CBox2.mem CBox2.ofPolar
  rw [Complex.exp_mul_I]
  constructor
  · have hre : ((r : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I)).re =
        r * Real.cos θ := by
      simp [Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
        Complex.cos_ofReal_im, Complex.sin_ofReal_im]
    rw [hre]; exact IBox2.mem_mulFast hr hc
  · have him : ((r : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I)).im =
        r * Real.sin θ := by
      simp [Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
        Complex.cos_ofReal_im, Complex.sin_ofReal_im]
    rw [him]; exact IBox2.mem_mulFast hr hs

def CBox2.divNat (b : CBox2) (d : ℕ) : CBox2 :=
  ⟨b.re.divNat d, b.im.divNat d⟩

lemma CBox2.mem_divNat {z : ℂ} {b : CBox2} {d : ℕ} (hd : 0 < d) (hb : b.mem z) :
    (b.divNat d).mem (z / (d : ℂ)) := by
  unfold CBox2.mem CBox2.divNat
  have hre : (z / (d : ℂ)).re = z.re / (d : ℝ) := by
    rw [show (d : ℂ) = ((d : ℝ) : ℂ) from by push_cast; rfl, Complex.div_ofReal_re]
  have him : (z / (d : ℂ)).im = z.im / (d : ℝ) := by
    rw [show (d : ℂ) = ((d : ℝ) : ℂ) from by push_cast; rfl, Complex.div_ofReal_im]
  rw [hre, him]
  exact ⟨IBox2.mem_divNat hd hb.1, IBox2.mem_divNat hd hb.2⟩

def CBox2.scaleInt (c : ℤ) (b : CBox2) : CBox2 :=
  if intLeB 0 c then
    ⟨⟨c * b.re.lo, c * b.re.hi⟩, ⟨c * b.im.lo, c * b.im.hi⟩⟩
  else
    ⟨⟨c * b.re.hi, c * b.re.lo⟩, ⟨c * b.im.hi, c * b.im.lo⟩⟩

lemma CBox2.mem_scaleInt (c : ℤ) {z : ℂ} {b : CBox2} (hb : b.mem z) :
    (b.scaleInt c).mem ((c : ℂ) * z) := by
  unfold CBox2.scaleInt CBox2.mem
  have hre : ((c : ℂ) * z).re = (c : ℝ) * z.re := by
    rw [show (c : ℂ) = ((c : ℝ) : ℂ) from by push_cast; rfl]; simp [Complex.mul_re]
  have him : ((c : ℂ) * z).im = (c : ℝ) * z.im := by
    rw [show (c : ℂ) = ((c : ℝ) : ℂ) from by push_cast; rfl]; simp [Complex.mul_im]
  rw [hre, him]
  by_cases hc : 0 ≤ c
  · have hbt : intLeB 0 c = true := (intLeB_eq_true_iff _ _).mpr hc
    simp only [hbt, ↓reduceIte, IBox2.mem]
    have hcr : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    constructor
    · constructor
      · push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hb.1.1 hcr
      · push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hb.1.2 hcr
    · constructor
      · push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hb.2.1 hcr
      · push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hb.2.2 hcr
  · have hbf : intLeB 0 c = false := by
      cases hq : intLeB 0 c
      · rfl
      · exact (hc ((intLeB_eq_true_iff _ _).mp hq)).elim
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, IBox2.mem]
    have hcr : (c : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hc)
    constructor
    · constructor
      · push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hb.1.2 hcr
      · push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hb.1.1 hcr
    · constructor
      · push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hb.2.2 hcr
      · push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hb.2.1 hcr

/-- High-precision enclosure of `exp(-σ * jc) * rootOfUnity (8 * K) ^ (m * jc)`. -/
def CBox2.expNegRoot2 (K m jc : ℕ) (sigmaNum sigmaDen : ℤ) : CBox2 :=
  let rBox := IBox2.expSplit2 (-(sigmaNum * (jc : ℤ))) sigmaDen
  let (cBox, sBox) := IBox2.cosSinOctant2 K (m * jc)
  CBox2.ofPolar rBox cBox sBox

lemma CBox2.mem_expNegRoot2 {K m jc : ℕ} (hK : 0 < K) {sigmaNum sigmaDen : ℤ}
    (hden : 0 < sigmaDen) :
    (CBox2.expNegRoot2 K m jc sigmaNum sigmaDen).mem
      ((Complex.exp (-(((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ)) *
        rootOfUnity (8 * K) ^ m) ^ jc) := by
  unfold CBox2.expNegRoot2
  have hr : (IBox2.expSplit2 (-(sigmaNum * (jc : ℤ))) sigmaDen).mem
      (Real.exp (-((sigmaNum : ℝ) / (sigmaDen : ℝ)) * (jc : ℝ))) := by
    have h1 := IBox2.mem_expSplit2 (-(sigmaNum * (jc : ℤ))) hden
    have heq : ((-(sigmaNum * (jc : ℤ)) : ℤ) : ℝ) / (sigmaDen : ℝ) =
        -((sigmaNum : ℝ) / (sigmaDen : ℝ)) * (jc : ℝ) := by push_cast; ring
    rwa [heq] at h1
  have hcs := IBox2.mem_cosSinOctant2 hK (m * jc)
  have hpol := CBox2.mem_ofPolar hr hcs.1 hcs.2
  have heq : ((Real.exp (-((sigmaNum : ℝ) / (sigmaDen : ℝ)) * (jc : ℝ)) : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * ((m * jc : ℕ) : ℝ) / ((8 * K : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
      (Complex.exp (-(((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ)) *
        rootOfUnity (8 * K) ^ m) ^ jc := by
    rw [mul_pow, ← Complex.exp_nat_mul, ← pow_mul, rootOfUnity_pow, Complex.ofReal_exp]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  rwa [heq] at hpol

/-- High-precision enclosure of `exp(σ * jc) * (rootOfUnity (8 * K) ^ (-m)) ^ jc`. -/
def CBox2.expPosConjRoot2 (K m jc : ℕ) (sigmaNum sigmaDen : ℤ) : CBox2 :=
  let rBox := IBox2.expSplit2 (sigmaNum * (jc : ℤ)) sigmaDen
  let (cBox, sBox) := IBox2.cosSinOctant2 K (m * jc)
  CBox2.ofPolar rBox cBox sBox.neg

lemma CBox2.mem_expPosConjRoot2 {K m jc : ℕ} (hK : 0 < K) {sigmaNum sigmaDen : ℤ}
    (hden : 0 < sigmaDen) :
    (CBox2.expPosConjRoot2 K m jc sigmaNum sigmaDen).mem
      ((Complex.exp ((((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ)) *
        rootOfUnity (8 * K) ^ (-(m : ℤ))) ^ jc) := by
  unfold CBox2.expPosConjRoot2
  have hr : (IBox2.expSplit2 (sigmaNum * (jc : ℤ)) sigmaDen).mem
      (Real.exp (((sigmaNum : ℝ) / (sigmaDen : ℝ)) * (jc : ℝ))) := by
    have h1 := IBox2.mem_expSplit2 (sigmaNum * (jc : ℤ)) hden
    have heq : (((sigmaNum * (jc : ℤ)) : ℤ) : ℝ) / (sigmaDen : ℝ) =
        ((sigmaNum : ℝ) / (sigmaDen : ℝ)) * (jc : ℝ) := by push_cast; ring
    rwa [heq] at h1
  have hcs := IBox2.mem_cosSinOctant2 hK (m * jc)
  have hc_neg : (IBox2.cosSinOctant2 K (m * jc)).1.mem
      (Real.cos (-(2 * Real.pi * ((m * jc : ℕ) : ℝ) / ((8 * K : ℕ) : ℝ)))) := by
    rw [Real.cos_neg]; exact hcs.1
  have hs_neg : (IBox2.cosSinOctant2 K (m * jc)).2.neg.mem
      (Real.sin (-(2 * Real.pi * ((m * jc : ℕ) : ℝ) / ((8 * K : ℕ) : ℝ)))) := by
    rw [Real.sin_neg]; exact IBox2.mem_neg hcs.2
  have hpol := CBox2.mem_ofPolar hr hc_neg hs_neg
  have heq : ((Real.exp (((sigmaNum : ℝ) / (sigmaDen : ℝ)) * (jc : ℝ)) : ℝ) : ℂ) *
      Complex.exp (((-(2 * Real.pi * ((m * jc : ℕ) : ℝ) / ((8 * K : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) =
      (Complex.exp ((((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ)) *
        rootOfUnity (8 * K) ^ (-(m : ℤ))) ^ jc := by
    rw [mul_pow, ← Complex.exp_nat_mul, ← zpow_natCast (rootOfUnity (8 * K) ^ (-(m : ℤ))),
      ← zpow_mul, rootOfUnity_zpow, Complex.ofReal_exp]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  rwa [heq] at hpol

end HighPrecIntervalEngine

section FastMomentBasisEngine

/-- Precompute the Taylor basis `[1, u, u^2/2!, ..., u^{Nt-1}/(Nt-1)!]` once per block width. -/
def evalBasis2Aux (u : CBox2) : ℕ → ℕ → CBox2 → List CBox2
  | 0, _, _ => []
  | rem + 1, k, cur => cur :: evalBasis2Aux u rem (k + 1) ((cur.mulFast u).divNat (k + 1))

def evalBasis2 (u : CBox2) (Nt : ℕ) : List CBox2 :=
  evalBasis2Aux u Nt 0 (CBox2.ofIBox (IBox2.ofInt 1))

lemma evalBasis2Aux_length (u : CBox2) : ∀ rem k cur, (evalBasis2Aux u rem k cur).length = rem
  | 0, _, _ => rfl
  | rem + 1, k, cur => by simp [evalBasis2Aux, evalBasis2Aux_length u rem]

lemma evalBasis2_length (u : CBox2) (Nt : ℕ) : (evalBasis2 u Nt).length = Nt :=
  evalBasis2Aux_length u Nt 0 _

private lemma mem_evalBasis2Aux {z : ℂ} {u : CBox2} (hu : u.mem z) :
    ∀ (rem k : ℕ) (cur : CBox2),
      cur.mem (z ^ k / (Nat.factorial k : ℂ)) →
      ∀ i (hi : i < rem),
        ((evalBasis2Aux u rem k cur)[i]'(by rw [evalBasis2Aux_length]; exact hi)).mem
          (z ^ (k + i) / (Nat.factorial (k + i) : ℂ))
  | 0, _, _, _, i, hi => by omega
  | rem + 1, k, cur, hcur, 0, _ => by
      simpa only [evalBasis2Aux, List.getElem_cons_zero, add_zero] using hcur
  | rem + 1, k, cur, hcur, i + 1, hi => by
      simp only [evalBasis2Aux, List.getElem_cons_succ]
      have hnext : ((cur.mulFast u).divNat (k + 1)).mem (z ^ (k + 1) / (Nat.factorial (k + 1) : ℂ)) := by
        have h1 := CBox2.mem_divNat (Nat.succ_pos k) (CBox2.mem_mulFast hcur hu)
        have hfne : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hkne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hval : z ^ k / (Nat.factorial k : ℂ) * z / ((k + 1 : ℕ) : ℂ) =
            z ^ (k + 1) / (Nat.factorial (k + 1) : ℂ) := by
          rw [pow_succ, Nat.factorial_succ]; push_cast; field_simp [hfne, hkne]
        rwa [hval] at h1
      have ih := mem_evalBasis2Aux hu rem (k + 1) ((cur.mulFast u).divNat (k + 1)) hnext i (by omega)
      have hidx : k + 1 + i = k + (i + 1) := by omega
      rwa [hidx] at ih

lemma mem_evalBasis2 {z : ℂ} {u : CBox2} (hu : u.mem z) (Nt : ℕ) :
    ∀ i (hi : i < Nt),
      ((evalBasis2 u Nt)[i]'(by rw [evalBasis2_length]; exact hi)).mem
        (z ^ i / (Nat.factorial i : ℂ)) := by
  intro i hi
  have h0 : (CBox2.ofIBox (IBox2.ofInt 1)).mem (z ^ 0 / (Nat.factorial 0 : ℂ)) := by
    simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Int.cast_one,
      Complex.ofReal_one] using CBox2.mem_ofIBox (IBox2.mem_ofInt 1)
  simpa only [evalBasis2, zero_add] using mem_evalBasis2Aux hu Nt 0 _ h0 i hi

/-- Fast unscaled interval dot product `∑ (m_i : ℝ) * b_i` with ONE final division by `iScale2`. -/
def dotIBoxCBox2Aux : List IBox2 → List CBox2 → ℤ → ℤ → ℤ → ℤ → CBox2
  | m :: ms, b :: bs, rLo, rHi, iLo, iHi =>
      let rp1 := m.lo * b.re.lo; let rp2 := m.lo * b.re.hi
      let rp3 := m.hi * b.re.lo; let rp4 := m.hi * b.re.hi
      let ip1 := m.lo * b.im.lo; let ip2 := m.lo * b.im.hi
      let ip3 := m.hi * b.im.lo; let ip4 := m.hi * b.im.hi
      dotIBoxCBox2Aux ms bs
        (rLo + intMinFast (intMinFast rp1 rp2) (intMinFast rp3 rp4))
        (rHi + intMaxFast (intMaxFast rp1 rp2) (intMaxFast rp3 rp4))
        (iLo + intMinFast (intMinFast ip1 ip2) (intMinFast ip3 ip4))
        (iHi + intMaxFast (intMaxFast ip1 ip2) (intMaxFast ip3 ip4))
  | _, _, rLo, rHi, iLo, iHi =>
      ⟨⟨fdivNat rLo iScale2Nat, cdivNat rHi iScale2Nat⟩,
       ⟨fdivNat iLo iScale2Nat, cdivNat iHi iScale2Nat⟩⟩

def dotIBoxCBox2 (moms : List IBox2) (basis : List CBox2) : CBox2 :=
  dotIBoxCBox2Aux moms basis 0 0 0 0

private lemma mem_dotIBoxCBox2Aux :
    ∀ (ms : List IBox2) (bs : List CBox2) (xs : List ℝ) (zs : List ℂ)
      (rLo rHi iLo iHi : ℤ) (acc : ℂ),
      (hlen : ms.length = bs.length) → (hxlen : xs.length = ms.length) → (hzlen : zs.length = bs.length) →
      (∀ i (hi : i < ms.length), (ms[i]'hi).mem (xs[i]'(by omega))) →
      (∀ i (hi : i < bs.length), (bs[i]'hi).mem (zs[i]'(by omega))) →
      (rLo : ℝ) / ((iScale2 : ℝ) * (iScale2 : ℝ)) ≤ acc.re →
      acc.re ≤ (rHi : ℝ) / ((iScale2 : ℝ) * (iScale2 : ℝ)) →
      (iLo : ℝ) / ((iScale2 : ℝ) * (iScale2 : ℝ)) ≤ acc.im →
      acc.im ≤ (iHi : ℝ) / ((iScale2 : ℝ) * (iScale2 : ℝ)) →
      (dotIBoxCBox2Aux ms bs rLo rHi iLo iHi).mem
        (acc + ∑ i ∈ Finset.range ms.length,
          ((xs.getD i 0 : ℝ) : ℂ) * zs.getD i 0)
  | [], [], [], [], rLo, rHi, iLo, iHi, acc, _, _, _, _, _, hr1, hr2, hi1, hi2 => by
      simp only [dotIBoxCBox2Aux, List.length_nil, Finset.range_zero, Finset.sum_empty, add_zero]
      have hs : (0 : ℝ) < (iScale2 : ℝ) := iScale2_pos
      have hs_nat : ((iScale2Nat : ℕ) : ℝ) = (iScale2 : ℝ) := by unfold iScale2Nat iScale2; norm_num
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · have h := fdivNat_le_div_real2 rLo iScale2Nat_pos
        rw [hs_nat] at h
        have hd := div_le_div_of_nonneg_right h hs.le
        rw [div_div] at hd; exact hd.trans hr1
      · have h := div_real_le_cdivNat2 rHi iScale2Nat_pos
        rw [hs_nat] at h
        have hd := div_le_div_of_nonneg_right h hs.le
        rw [div_div] at hd; exact hr2.trans hd
      · have h := fdivNat_le_div_real2 iLo iScale2Nat_pos
        rw [hs_nat] at h
        have hd := div_le_div_of_nonneg_right h hs.le
        rw [div_div] at hd; exact hd.trans hi1
      · have h := div_real_le_cdivNat2 iHi iScale2Nat_pos
        rw [hs_nat] at h
        have hd := div_le_div_of_nonneg_right h hs.le
        rw [div_div] at hd; exact hi2.trans hd
  | m :: ms, b :: bs, x :: xs, z :: zs, rLo, rHi, iLo, iHi, acc,
      hlen, hxlen, hzlen, hms, hbs, hr1, hr2, hi1, hi2 => by
      simp only [dotIBoxCBox2Aux, intMinFast_eq, intMaxFast_eq]
      have hs : (0 : ℝ) < (iScale2 : ℝ) := iScale2_pos
      have hs2 : (0 : ℝ) ≤ (iScale2 : ℝ) * (iScale2 : ℝ) := (mul_pos hs hs).le
      have hm0 : m.mem x := by simpa using hms 0 (Nat.succ_pos _)
      have hb0 : b.mem z := by simpa using hbs 0 (Nat.succ_pos _)
      have hqr := mul_mem_quad_bounds2 hm0.1 hm0.2 hb0.1.1 hb0.1.2
      have hqi := mul_mem_quad_bounds2 hm0.1 hm0.2 hb0.2.1 hb0.2.2
      set drLo : ℤ := min (min (m.lo * b.re.lo) (m.lo * b.re.hi)) (min (m.hi * b.re.lo) (m.hi * b.re.hi))
      set drHi : ℤ := max (max (m.lo * b.re.lo) (m.lo * b.re.hi)) (max (m.hi * b.re.lo) (m.hi * b.re.hi))
      set diLo : ℤ := min (min (m.lo * b.im.lo) (m.lo * b.im.hi)) (min (m.hi * b.im.lo) (m.hi * b.im.hi))
      set diHi : ℤ := max (max (m.lo * b.im.lo) (m.lo * b.im.hi)) (max (m.hi * b.im.lo) (m.hi * b.im.hi))
      have hdr1 : (drLo : ℝ) / ((iScale2 : ℝ) * (iScale2 : ℝ)) ≤ x * z.re := by
        dsimp [drLo]
        simp only [Int.cast_min, Int.cast_mul, min_div_of_nonneg _ _ hs2, div_mul_div_comm]
        exact hqr.1
      have hdr2 : x * z.re ≤ (drHi : ℝ) / ((iScale2 : ℝ) * (iScale2 : ℝ)) := by
        dsimp [drHi]
        simp only [Int.cast_max, Int.cast_mul, max_div_of_nonneg _ _ hs2, div_mul_div_comm]
        exact hqr.2
      have hdi1 : (diLo : ℝ) / ((iScale2 : ℝ) * (iScale2 : ℝ)) ≤ x * z.im := by
        dsimp [diLo]
        simp only [Int.cast_min, Int.cast_mul, min_div_of_nonneg _ _ hs2, div_mul_div_comm]
        exact hqi.1
      have hdi2 : x * z.im ≤ (diHi : ℝ) / ((iScale2 : ℝ) * (iScale2 : ℝ)) := by
        dsimp [diHi]
        simp only [Int.cast_max, Int.cast_mul, max_div_of_nonneg _ _ hs2, div_mul_div_comm]
        exact hqi.2
      have hacc_re : (acc + (x : ℂ) * z).re = acc.re + x * z.re := by simp [Complex.mul_re]
      have hacc_im : (acc + (x : ℂ) * z).im = acc.im + x * z.im := by simp [Complex.mul_im]
      have ih := mem_dotIBoxCBox2Aux ms bs xs zs (rLo + drLo) (rHi + drHi) (iLo + diLo) (iHi + diHi)
        (acc + (x : ℂ) * z)
        (by simp at hlen; exact hlen) (by simp at hxlen; exact hxlen) (by simp at hzlen; exact hzlen)
        (fun i hi => by simpa using hms (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi => by simpa using hbs (i + 1) (Nat.succ_lt_succ hi))
        (by rw [hacc_re]; push_cast; rw [add_div]; exact add_le_add hr1 hdr1)
        (by rw [hacc_re]; push_cast; rw [add_div]; exact add_le_add hr2 hdr2)
        (by rw [hacc_im]; push_cast; rw [add_div]; exact add_le_add hi1 hdi1)
        (by rw [hacc_im]; push_cast; rw [add_div]; exact add_le_add hi2 hdi2)
      have hsum : acc + ∑ i ∈ Finset.range (m :: ms).length,
          (((x :: xs).getD i 0 : ℝ) : ℂ) * (z :: zs).getD i 0 =
          (acc + (x : ℂ) * z) + ∑ i ∈ Finset.range ms.length,
            ((xs.getD i 0 : ℝ) : ℂ) * zs.getD i 0 := by
        simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]
        ring
      rwa [hsum]
  | [], _ :: _, _, _, _, _, _, _, _, hlen, _, _, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, _, _, _, hlen, _, _, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, hxlen, _, _, _, _, _, _, _ => by simp at hxlen
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, hzlen, _, _, _, _, _, _ => by simp at hzlen

lemma mem_dotIBoxCBox2 {ms : List IBox2} {bs : List CBox2} {f : ℕ → ℝ} {g : ℕ → ℂ} {n : ℕ}
    (hms_len : ms.length = n) (hbs_len : bs.length = n)
    (hms : ∀ i (hi : i < n), (ms[i]'(by omega)).mem (f i))
    (hbs : ∀ i (hi : i < n), (bs[i]'(by omega)).mem (g i)) :
    (dotIBoxCBox2 ms bs).mem (∑ i ∈ Finset.range n, ((f i : ℝ) : ℂ) * g i) := by
  unfold dotIBoxCBox2
  set xs := (List.range n).map f
  set zs := (List.range n).map g
  have h := mem_dotIBoxCBox2Aux ms bs xs zs 0 0 0 0 0
    (by omega) (by simp [xs, hms_len]) (by simp [zs, hbs_len])
    (fun i hi => by
      have hi' : i < n := by omega
      have hget : xs[i]'(by simp [xs]; omega) = f i := by simp [xs]
      rw [hget]; exact hms i hi')
    (fun i hi => by
      have hi' : i < n := by omega
      have hget : zs[i]'(by simp [zs]; omega) = g i := by simp [zs]
      rw [hget]; exact hbs i hi')
    (by simp) (by simp) (by simp) (by simp)
  have hsum : (0 : ℂ) + ∑ i ∈ Finset.range ms.length,
      ((xs.getD i 0 : ℝ) : ℂ) * zs.getD i 0 =
      ∑ i ∈ Finset.range n, ((f i : ℝ) : ℂ) * g i := by
    rw [zero_add, hms_len]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    have hx : xs.getD i 0 = f i := by
      rw [List.getD_eq_getElem _ _ (by simp [xs]; exact hi)]; simp [xs]
    have hz : zs.getD i 0 = g i := by
      rw [List.getD_eq_getElem _ _ (by simp [zs]; exact hi)]; simp [zs]
    rw [hx, hz]
  rwa [hsum] at h

/-- One-step affine shift of moment lists: `m'[n] = c * m[n] + d * m[n+1]`. -/
def stepMoms2 (c d : IBox2) : List IBox2 → List IBox2
  | a :: b :: rest => (c.mulFast a).add (d.mulFast b) :: stepMoms2 c d (b :: rest)
  | _ => []

lemma stepMoms2_length (c d : IBox2) :
    ∀ L : List IBox2, (stepMoms2 c d L).length = L.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by
      simp only [stepMoms2, List.length_cons, stepMoms2_length c d (b :: rest)]
      omega

lemma mem_stepMoms2 {c d : IBox2} {α β : ℝ} (hc : c.mem α) (hd : d.mem β) :
    ∀ (L : List IBox2) (f : ℕ → ℝ) (off : ℕ),
      (∀ i (hi : i < L.length), (L[i]'hi).mem (f (off + i))) →
      ∀ i (hi : i < (stepMoms2 c d L).length),
        ((stepMoms2 c d L)[i]'hi).mem (α * f (off + i) + β * f (off + i + 1))
  | [], _, _, _, _, hi => by simp [stepMoms2] at hi
  | [_], _, _, _, _, hi => by simp [stepMoms2] at hi
  | a :: b :: rest, f, off, hL, 0, _ => by
      simp only [stepMoms2, List.getElem_cons_zero, add_zero]
      have ha : a.mem (f off) := by
        have h0 := hL 0 (by simp)
        change a.mem (f (off + 0)) at h0
        rwa [add_zero] at h0
      have hb : b.mem (f (off + 1)) := hL 1 (by simp)
      exact IBox2.mem_add (IBox2.mem_mulFast hc ha) (IBox2.mem_mulFast hd hb)
  | a :: b :: rest, f, off, hL, i + 1, hi => by
      simp only [stepMoms2, List.getElem_cons_succ] at hi ⊢
      have hL' : ∀ j (hj : j < (b :: rest).length),
          ((b :: rest)[j]'hj).mem (f ((off + 1) + j)) := by
        intro j hj
        have h := hL (j + 1) (by simp at hj ⊢; omega)
        have hidx : off + (j + 1) = (off + 1) + j := by omega
        rwa [hidx] at h
      have ih := mem_stepMoms2 hc hd (b :: rest) f (off + 1) hL' i (Nat.lt_of_succ_lt_succ hi)
      have h1 : (off + 1) + i = off + (i + 1) := by omega
      have h2 : (off + 1) + i + 1 = off + (i + 1) + 1 := by omega
      rwa [h1] at ih

/-- Rebase moment list `[∑ g(j) x_j^n]` to `[∑ g(j) (α + β x_j)^k]` via iterated `stepMoms2`. -/
def rebaseMoms2 (c d : IBox2) : ℕ → List IBox2 → List IBox2
  | 0, _ => []
  | k + 1, [] => []
  | k + 1, m :: ms => m :: rebaseMoms2 c d k (stepMoms2 c d (m :: ms))

lemma rebaseMoms2_length (c d : IBox2) :
    ∀ k L, k ≤ L.length → (rebaseMoms2 c d k L).length = k
  | 0, _, _ => rfl
  | k + 1, [], hk => by simp at hk
  | k + 1, m :: ms, hk => by
      simp only [rebaseMoms2, List.length_cons]
      have hlen : k ≤ (stepMoms2 c d (m :: ms)).length := by
        rw [stepMoms2_length]; simp at hk ⊢; omega
      rw [rebaseMoms2_length c d k _ hlen]

lemma mem_rebaseMoms2 {c d : IBox2} {α β : ℝ} (hc : c.mem α) (hd : d.mem β)
    {s : Finset ℕ} (g x : ℕ → ℝ) :
    ∀ (k p : ℕ) (L : List IBox2) (hk : k ≤ L.length),
      (∀ i (hi : i < L.length),
        (L[i]'hi).mem (∑ j ∈ s, g j * (α + β * x j) ^ p * x j ^ i)) →
      ∀ r (hr : r < k),
        ((rebaseMoms2 c d k L)[r]'(by rw [rebaseMoms2_length c d k L (by omega)]; exact hr)).mem
          (∑ j ∈ s, g j * (α + β * x j) ^ (p + r))
  | 0, _, _, _, _, r, hr => by omega
  | k + 1, p, [], hk, _, _, _ => by simp at hk
  | k + 1, p, m :: ms, hk, hL, 0, _ => by
      simp only [rebaseMoms2, List.getElem_cons_zero, add_zero]
      have h0 := hL 0 (Nat.succ_pos _)
      simpa only [List.getElem_cons_zero, pow_zero, mul_one] using h0
  | k + 1, p, m :: ms, hk, hL, r + 1, hr => by
      simp only [rebaseMoms2, List.getElem_cons_succ]
      have hstep_len : k ≤ (stepMoms2 c d (m :: ms)).length := by
        rw [stepMoms2_length]; simp at hk ⊢; omega
      have hstep : ∀ i (hi : i < (stepMoms2 c d (m :: ms)).length),
          ((stepMoms2 c d (m :: ms))[i]'hi).mem
            (∑ j ∈ s, g j * (α + β * x j) ^ (p + 1) * x j ^ i) := by
        intro i hi
        have hm := mem_stepMoms2 hc hd (m :: ms)
          (fun n => ∑ j ∈ s, g j * (α + β * x j) ^ p * x j ^ n) 0
          (fun t ht => by simpa only [zero_add] using hL t ht) i hi
        have heq : α * (∑ j ∈ s, g j * (α + β * x j) ^ p * x j ^ (0 + i)) +
            β * (∑ j ∈ s, g j * (α + β * x j) ^ p * x j ^ (0 + i + 1)) =
            ∑ j ∈ s, g j * (α + β * x j) ^ (p + 1) * x j ^ i := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          simp only [zero_add, pow_succ]; ring
        rwa [heq] at hm
      have ih := mem_rebaseMoms2 hc hd g x k (p + 1) (stepMoms2 c d (m :: ms)) hstep_len hstep r (by omega)
      have hidx : p + 1 + r = p + (r + 1) := by omega
      rwa [hidx] at ih

/-- Certified `IBox2` power sums `∑_{j < L} ((j - jc_rel) / W)^p` for `p = 0..P` from `powSumRec`. -/
def powSumShifted2 (P L jc_rel W : ℕ) : List IBox2 :=
  let raw := powSumRec P L
  (List.range (P + 1)).map (fun p =>
    let num : ℤ := (List.range (p + 1)).foldl (fun acc r =>
      acc + ((Nat.choose p r : ℕ) : ℤ) * (-(jc_rel : ℤ)) ^ (p - r) * ((raw.getD r 0 : ℕ) : ℤ)) 0
    IBox2.ofRat num ((W : ℤ) ^ p))

lemma powSumShifted2_length (P L jc_rel W : ℕ) :
    (powSumShifted2 P L jc_rel W).length = P + 1 := by
  simp [powSumShifted2]

private lemma foldl_add_eq_sum_range (f : ℕ → ℤ) :
    ∀ n (init : ℤ), (List.range n).foldl (fun acc r => acc + f r) init =
      init + ∑ r ∈ Finset.range n, f r
  | 0, init => by simp
  | n + 1, init => by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        foldl_add_eq_sum_range f n init, Finset.sum_range_succ]
      ring

lemma mem_powSumShifted2 {P L jc_rel W : ℕ} (hW : 0 < W) :
    ∀ p (hp : p ≤ P),
      ((powSumShifted2 P L jc_rel W)[p]'(by rw [powSumShifted2_length]; omega)).mem
        (∑ j ∈ Finset.range L, (((j : ℝ) - (jc_rel : ℝ)) / (W : ℝ)) ^ p) := by
  intro p hp
  unfold powSumShifted2
  simp only [List.getElem_map, List.getElem_range]
  have hden : (0 : ℤ) < (W : ℤ) ^ p := pow_pos (by exact_mod_cast hW) p
  have hrat := IBox2.mem_ofRat
    ((List.range (p + 1)).foldl (fun acc r =>
      acc + ((Nat.choose p r : ℕ) : ℤ) * (-(jc_rel : ℤ)) ^ (p - r) *
        (((powSumRec P L).getD r 0 : ℕ) : ℤ)) 0) hden
  have hval : (((List.range (p + 1)).foldl (fun acc r =>
      acc + ((Nat.choose p r : ℕ) : ℤ) * (-(jc_rel : ℤ)) ^ (p - r) *
        (((powSumRec P L).getD r 0 : ℕ) : ℤ)) 0 : ℤ) : ℝ) / (((W : ℤ) ^ p : ℤ) : ℝ) =
      ∑ j ∈ Finset.range L, (((j : ℝ) - (jc_rel : ℝ)) / (W : ℝ)) ^ p := by
    rw [foldl_add_eq_sum_range, zero_add]
    push_cast
    have hsum_in : ∑ r ∈ Finset.range (p + 1),
        ((Nat.choose p r : ℕ) : ℝ) * (-(jc_rel : ℝ)) ^ (p - r) *
          (((powSumRec P L).getD r 0 : ℕ) : ℝ) =
        ∑ j ∈ Finset.range L, ((j : ℝ) - (jc_rel : ℝ)) ^ p := by
      have hget : ∀ r ∈ Finset.range (p + 1),
          (((powSumRec P L).getD r 0 : ℕ) : ℝ) = ∑ j ∈ Finset.range L, (j : ℝ) ^ r := by
        intro r hr
        rw [Finset.mem_range] at hr
        rw [powSumRec_getD P L r (by omega)]
        push_cast; rfl
      calc ∑ r ∈ Finset.range (p + 1),
            ((Nat.choose p r : ℕ) : ℝ) * (-(jc_rel : ℝ)) ^ (p - r) *
              (((powSumRec P L).getD r 0 : ℕ) : ℝ)
          = ∑ r ∈ Finset.range (p + 1),
            ((Nat.choose p r : ℕ) : ℝ) * (-(jc_rel : ℝ)) ^ (p - r) *
              (∑ j ∈ Finset.range L, (j : ℝ) ^ r) :=
            Finset.sum_congr rfl (fun r hr => by rw [hget r hr])
        _ = ∑ r ∈ Finset.range (p + 1), ∑ j ∈ Finset.range L,
            ((Nat.choose p r : ℕ) : ℝ) * (-(jc_rel : ℝ)) ^ (p - r) * (j : ℝ) ^ r := by
            refine Finset.sum_congr rfl (fun r _ => Finset.mul_sum _ _ _)
        _ = ∑ j ∈ Finset.range L, ∑ r ∈ Finset.range (p + 1),
            ((Nat.choose p r : ℕ) : ℝ) * (-(jc_rel : ℝ)) ^ (p - r) * (j : ℝ) ^ r := Finset.sum_comm
        _ = ∑ j ∈ Finset.range L, ((j : ℝ) - (jc_rel : ℝ)) ^ p := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [sub_eq_add_neg, add_pow]
            refine Finset.sum_congr rfl (fun r _ => ?_); ring
    rw [hsum_in, Finset.sum_div]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [div_pow]
  rwa [hval] at hrat

/-- Evaluate a single block `∑_{j ∈ [a, b)} g(j) * exp(w * j)` from a precomputed basis `evalBasis2 (w * W) Nt`. -/
def evalBlockFromBasis2 (expJcBox : CBox2) (moms : List IBox2) (basis : List CBox2) (err : ℤ) : CBox2 :=
  (expJcBox.mulFast (dotIBoxCBox2 (moms.take basis.length) basis)).widen err

theorem mem_evalBlockFromBasis2 {a b jc W Nt : ℕ} (hW : 0 < W)
    (hdist : ∀ j ∈ Finset.Ico a b, |(j : ℝ) - (jc : ℝ)| ≤ (W : ℝ))
    {w : ℂ} {expJcBox : CBox2} {basis : List CBox2}
    (hexp : expJcBox.mem (Complex.exp (w * (jc : ℂ))))
    (hbasis_len : basis.length = Nt)
    (hbasis : ∀ n (hn : n < Nt),
      (basis[n]'(by omega)).mem ((w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ)))
    {g : ℕ → ℝ} {moms : List IBox2} (hmoms_len : Nt ≤ moms.length)
    (hmoms : ∀ n (hn : n < Nt),
      (moms[n]'(by omega)).mem
        (∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n))
    {err : ℤ}
    (herr : Real.exp (w.re * (jc : ℝ)) *
      (∑ j ∈ Finset.Ico a b, |g j|) *
      (‖w * (W : ℂ)‖ ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp ‖w * (W : ℂ)‖) ≤
      (err : ℝ) / (iScale2 : ℝ)) :
    (evalBlockFromBasis2 expJcBox moms basis err).mem
      (∑ j ∈ Finset.Ico a b, (g j : ℂ) * Complex.exp (w * (j : ℂ))) := by
  unfold evalBlockFromBasis2
  have htake_len : (moms.take basis.length).length = Nt := by
    rw [List.length_take, hbasis_len]; omega
  have htake : ∀ n (hn : n < Nt),
      ((moms.take basis.length)[n]'(by omega)).mem
        (∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n) := by
    intro n hn
    rw [List.getElem_take]
    exact hmoms n hn
  have hdot := mem_dotIBoxCBox2 htake_len hbasis_len htake hbasis
  have hmul := CBox2.mem_mulFast hexp hdot
  have hbd := block_exp_taylor_bound hW hdist g w (fun z hz => complex_exp_sub_sum_le hz Nt)
  have heq_main : Complex.exp (w * (jc : ℂ)) *
      ∑ n ∈ Finset.range Nt,
        ((∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n : ℝ) : ℂ) *
          ((w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ)) =
      Complex.exp (w * (jc : ℂ)) *
      ∑ n ∈ Finset.range Nt,
        ((∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n : ℝ) : ℂ) *
          (w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ) := by
    congr 1
    refine Finset.sum_congr rfl (fun n _ => ?_)
    ring
  rw [heq_main] at hmul
  have hwn : ‖w * (W : ℂ)‖ = ‖w‖ * (W : ℝ) := by rw [norm_mul, Complex.norm_natCast]
  rw [hwn] at herr
  exact CBox2.mem_widen hmul (hbd.trans herr)

end FastMomentBasisEngine

end PrimeGap186
