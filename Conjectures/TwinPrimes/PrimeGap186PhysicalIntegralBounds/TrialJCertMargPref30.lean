import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertMargPref

/-!
# High-Precision IBox30 (Scale 10^30) Marginal Prefix Engine and Common Table

Provides 30-decimal-digit interval arithmetic `IBox30` and degree-26 polynomial
enclosures for `margPref C_sh q N` on the 44 common blocks covering `[0, 46580)`,
eliminating the 10-digit cancellation loss when multiplying by `shellKernelCoeff`.
-/

open scoped BigOperators
open Real

namespace PrimeGap186

def iScale30 : ℤ := 1000000000000000000000000000000
def iScale30Nat : ℕ := 1000000000000000000000000000000

lemma iScale30_pos : (0 : ℤ) < iScale30 := by decide

structure IBox30 where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

def IBox30.mem (b : IBox30) (x : ℝ) : Prop :=
  (b.lo : ℝ) / (iScale30 : ℝ) ≤ x ∧ x ≤ (b.hi : ℝ) / (iScale30 : ℝ)

def IBox30.ofInt (n : ℤ) : IBox30 := ⟨n * iScale30, n * iScale30⟩

def IBox30.ofRat (p q : ℤ) : IBox30 :=
  let num := p * iScale30
  ⟨num / q, (num + q - 1) / q⟩

def IBox30.add (a b : IBox30) : IBox30 := ⟨a.lo + b.lo, a.hi + b.hi⟩
def IBox30.sub (a b : IBox30) : IBox30 := ⟨a.lo - b.hi, a.hi - b.lo⟩
def IBox30.neg (a : IBox30) : IBox30 := ⟨-a.hi, -a.lo⟩
def IBox30.widen (a : IBox30) (e : ℤ) : IBox30 := ⟨a.lo - e, a.hi + e⟩
def IBox30.absHi (a : IBox30) : ℤ := intMaxFast (-a.lo) a.hi

def IBox30.mulFast (a b : IBox30) : IBox30 :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  let mn := intMinFast (intMinFast p1 p2) (intMinFast p3 p4)
  let mx := intMaxFast (intMaxFast p1 p2) (intMaxFast p3 p4)
  ⟨fdivNat mn iScale30Nat, cdivNat mx iScale30Nat⟩

def IBox30.divNat (a : IBox30) (d : ℕ) : IBox30 := ⟨fdivNat a.lo d, cdivNat a.hi d⟩

def IBox30.invPos (a : IBox30) : IBox30 :=
  let s2 : ℤ := iScale30 * iScale30
  ⟨s2 / a.hi, (s2 + a.lo - 1) / a.lo⟩

def IBox30.divPos (a b : IBox30) : IBox30 := a.mulFast b.invPos

def IBox30.pow (a : IBox30) : ℕ → IBox30
  | 0 => IBox30.ofInt 1
  | n + 1 => (a.pow n).mulFast a

def IBox30.toIBox (a : IBox30) : IBox :=
  ⟨fdivNat a.lo 1000000000000, cdivNat a.hi 1000000000000⟩

def IBox30.errToIBox (e : ℤ) : ℤ := cdivNat e 1000000000000

lemma IBox30.mem_ofInt (n : ℤ) : (IBox30.ofInt n).mem (n : ℝ) := by
  unfold IBox30.mem IBox30.ofInt
  have hs : (iScale30 : ℝ) ≠ 0 := by exact_mod_cast iScale30_pos.ne'
  push_cast; rw [mul_div_cancel_right₀ _ hs]; exact ⟨le_rfl, le_rfl⟩

lemma IBox30.mem_ofRat (p : ℤ) {q : ℤ} (hq : 0 < q) :
    (IBox30.ofRat p q).mem ((p : ℝ) / (q : ℝ)) := by
  unfold IBox30.mem IBox30.ofRat
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hsr : (0 : ℝ) < (iScale30 : ℝ) := by exact_mod_cast iScale30_pos
  constructor
  · rw [div_le_div_iff₀ hsr hqr]
    have h1 : ((p * iScale30 / q : ℤ) : ℝ) * (q : ℝ) ≤ ((p * iScale30 : ℤ) : ℝ) := by
      exact_mod_cast Int.ediv_mul_le (p * iScale30) hq.ne'
    push_cast at h1 ⊢; linarith
  · rw [div_le_div_iff₀ hqr hsr]
    have h2 : ((p * iScale30 : ℤ) : ℝ) ≤ (((p * iScale30 + q - 1) / q : ℤ) : ℝ) * (q : ℝ) := by
      have hmod := Int.mul_ediv_add_emod (p * iScale30 + q - 1) q
      have hrem : (p * iScale30 + q - 1) % q < q := Int.emod_lt_of_pos _ hq
      have hle : p * iScale30 ≤ q * ((p * iScale30 + q - 1) / q) := by omega
      exact_mod_cast (by linarith : p * iScale30 ≤ ((p * iScale30 + q - 1) / q) * q)
    push_cast at h2 ⊢; linarith

lemma IBox30.mem_add {a b : IBox30} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) :
    (a.add b).mem (x + y) := by
  unfold IBox30.mem IBox30.add at *
  push_cast; rw [add_div, add_div]; exact ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩

lemma IBox30.mem_sub {a b : IBox30} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) :
    (a.sub b).mem (x - y) := by
  unfold IBox30.mem IBox30.sub at *
  push_cast; rw [sub_div, sub_div]; exact ⟨sub_le_sub ha.1 hb.2, sub_le_sub ha.2 hb.1⟩

lemma IBox30.mem_neg {a : IBox30} {x : ℝ} (ha : a.mem x) : a.neg.mem (-x) := by
  unfold IBox30.mem IBox30.neg at *
  push_cast; rw [neg_div, neg_div]; exact ⟨neg_le_neg ha.2, neg_le_neg ha.1⟩

lemma IBox30.mem_widen {a : IBox30} {x y : ℝ} {e : ℤ}
    (ha : a.mem x) (hxy : |y - x| ≤ (e : ℝ) / (iScale30 : ℝ)) :
    (a.widen e).mem y := by
  unfold IBox30.mem IBox30.widen at *
  rw [abs_le] at hxy
  push_cast; rw [sub_div, add_div]; constructor <;> linarith

lemma IBox30.abs_le_absHi {a : IBox30} {x : ℝ} (ha : a.mem x) :
    |x| ≤ (a.absHi : ℝ) / (iScale30 : ℝ) := by
  unfold IBox30.mem IBox30.absHi at *
  have hmax : intMaxFast (-a.lo) a.hi = max (-a.lo) a.hi := intMaxFast_eq _ _
  rw [hmax, abs_le]
  have h1 : (-a.lo : ℤ) ≤ max (-a.lo) a.hi := le_max_left _ _
  have h2 : a.hi ≤ max (-a.lo) a.hi := le_max_right _ _
  have hs : (0 : ℝ) < (iScale30 : ℝ) := by exact_mod_cast iScale30_pos
  have h1r : (-(a.lo : ℝ)) / (iScale30 : ℝ) ≤ ((max (-a.lo) a.hi : ℤ) : ℝ) / (iScale30 : ℝ) := by
    apply div_le_div_of_nonneg_right _ hs.le; exact_mod_cast h1
  rw [neg_div] at h1r
  have h2r : (a.hi : ℝ) / (iScale30 : ℝ) ≤ ((max (-a.lo) a.hi : ℤ) : ℝ) / (iScale30 : ℝ) := by
    apply div_le_div_of_nonneg_right _ hs.le; exact_mod_cast h2
  constructor <;> linarith

lemma IBox30.absHi_nonneg {a : IBox30} (hne : a.lo ≤ a.hi) : 0 ≤ a.absHi := by
  unfold IBox30.absHi; rw [intMaxFast_eq]; omega

lemma IBox30.mem_mulFast {a b : IBox30} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) :
    (a.mulFast b).mem (x * y) := by
  unfold IBox30.mem IBox30.mulFast at *
  have hs : (0 : ℝ) < (iScale30 : ℝ) := by exact_mod_cast iScale30_pos
  have hsNat : 0 < iScale30Nat := by decide
  have hsc : ((iScale30Nat : ℕ) : ℤ) = iScale30 := rfl
  have hmn : intMinFast (intMinFast (a.lo * b.lo) (a.lo * b.hi)) (intMinFast (a.hi * b.lo) (a.hi * b.hi)) =
      min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) := by
    simp only [intMinFast_eq]
  have hmx : intMaxFast (intMaxFast (a.lo * b.lo) (a.lo * b.hi)) (intMaxFast (a.hi * b.lo) (a.hi * b.hi)) =
      max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) := by
    simp only [intMaxFast_eq]
  set mn := min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))
  set mx := max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))
  have hprod : (mn : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ)) ≤ x * y ∧
      x * y ≤ (mx : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ)) := by
    have ha1 : (a.lo : ℝ) ≤ x * (iScale30 : ℝ) := (div_le_iff₀ hs).mp ha.1
    have ha2 : x * (iScale30 : ℝ) ≤ (a.hi : ℝ) := (le_div_iff₀ hs).mp ha.2
    have hb1 : (b.lo : ℝ) ≤ y * (iScale30 : ℝ) := (div_le_iff₀ hs).mp hb.1
    have hb2 : y * (iScale30 : ℝ) ≤ (b.hi : ℝ) := (le_div_iff₀ hs).mp hb.2
    have hlin : ∀ (u v c1 c2 : ℝ), c1 ≤ u → u ≤ c2 →
        min (c1 * v) (c2 * v) ≤ u * v ∧ u * v ≤ max (c1 * v) (c2 * v) := by
      intro u v c1 c2 hc1 hc2
      by_cases hv : 0 ≤ v
      · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hc1 hv),
          (mul_le_mul_of_nonneg_right hc2 hv).trans (le_max_right _ _)⟩
      · have hv' : v ≤ 0 := le_of_not_ge hv
        exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hc2 hv'),
          (mul_le_mul_of_nonpos_right hc1 hv').trans (le_max_left _ _)⟩
    have hu := hlin (x * (iScale30 : ℝ)) (y * (iScale30 : ℝ)) (a.lo : ℝ) (a.hi : ℝ) ha1 ha2
    have hlo_v := hlin (y * (iScale30 : ℝ)) (a.lo : ℝ) (b.lo : ℝ) (b.hi : ℝ) hb1 hb2
    have hhi_v := hlin (y * (iScale30 : ℝ)) (a.hi : ℝ) (b.lo : ℝ) (b.hi : ℝ) hb1 hb2
    have hxy_lo : (mn : ℝ) ≤ (x * (iScale30 : ℝ)) * (y * (iScale30 : ℝ)) := by
      have h1 : (mn : ℝ) ≤ (a.lo : ℝ) * (b.lo : ℝ) := by exact_mod_cast (min_le_left _ _).trans (min_le_left _ _)
      have h2 : (mn : ℝ) ≤ (a.lo : ℝ) * (b.hi : ℝ) := by exact_mod_cast (min_le_left _ _).trans (min_le_right _ _)
      have h3 : (mn : ℝ) ≤ (a.hi : ℝ) * (b.lo : ℝ) := by exact_mod_cast (min_le_right _ _).trans (min_le_left _ _)
      have h4 : (mn : ℝ) ≤ (a.hi : ℝ) * (b.hi : ℝ) := by exact_mod_cast (min_le_right _ _).trans (min_le_right _ _)
      have hlo1 : (mn : ℝ) ≤ (a.lo : ℝ) * (y * (iScale30 : ℝ)) := by
        rw [mul_comm]; exact (le_min (by rw [mul_comm]; exact h1) (by rw [mul_comm]; exact h2)).trans hlo_v.1
      have hhi1 : (mn : ℝ) ≤ (a.hi : ℝ) * (y * (iScale30 : ℝ)) := by
        rw [mul_comm]; exact (le_min (by rw [mul_comm]; exact h3) (by rw [mul_comm]; exact h4)).trans hhi_v.1
      exact (le_min hlo1 hhi1).trans hu.1
    have hxy_hi : (x * (iScale30 : ℝ)) * (y * (iScale30 : ℝ)) ≤ (mx : ℝ) := by
      have h1 : (a.lo : ℝ) * (b.lo : ℝ) ≤ (mx : ℝ) := by exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)
      have h2 : (a.lo : ℝ) * (b.hi : ℝ) ≤ (mx : ℝ) := by exact_mod_cast (le_max_right _ _).trans (le_max_left _ _)
      have h3 : (a.hi : ℝ) * (b.lo : ℝ) ≤ (mx : ℝ) := by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
      have h4 : (a.hi : ℝ) * (b.hi : ℝ) ≤ (mx : ℝ) := by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)
      have hlo1 : (a.lo : ℝ) * (y * (iScale30 : ℝ)) ≤ (mx : ℝ) := by
        rw [mul_comm]; exact hlo_v.2.trans (max_le (by rw [mul_comm]; exact h1) (by rw [mul_comm]; exact h2))
      have hhi1 : (a.hi : ℝ) * (y * (iScale30 : ℝ)) ≤ (mx : ℝ) := by
        rw [mul_comm]; exact hhi_v.2.trans (max_le (by rw [mul_comm]; exact h3) (by rw [mul_comm]; exact h4))
      exact hu.2.trans (max_le hlo1 hhi1)
    have hs2 : (0 : ℝ) < (iScale30 : ℝ) * (iScale30 : ℝ) := mul_pos hs hs
    constructor
    · rw [div_le_iff₀ hs2]; linarith
    · rw [le_div_iff₀ hs2]; linarith
  dsimp only
  rw [hmn, hmx]
  constructor
  · rw [fdivNat_eq_ediv mn hsNat, hsc]
    have h1 : ((mn / iScale30 : ℤ) : ℝ) * (iScale30 : ℝ) ≤ (mn : ℝ) := by
      exact_mod_cast Int.ediv_mul_le mn iScale30_pos.ne'
    have h2 : ((mn / iScale30 : ℤ) : ℝ) / (iScale30 : ℝ) ≤ (mn : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ)) := by
      rw [div_le_div_iff₀ hs (mul_pos hs hs)]; nlinarith
    exact h2.trans hprod.1
  · rw [cdivNat_eq_intDivCeil mx hsNat, hsc]
    unfold intDivCeil
    have h1 : (mx : ℝ) ≤ (((mx + iScale30 - 1) / iScale30 : ℤ) : ℝ) * (iScale30 : ℝ) := by
      have hle : mx ≤ ((mx + iScale30 - 1) / iScale30) * iScale30 := by
        have hmod := Int.mul_ediv_add_emod (mx + iScale30 - 1) iScale30
        have hrem : (mx + iScale30 - 1) % iScale30 < iScale30 := Int.emod_lt_of_pos _ iScale30_pos
        nlinarith
      exact_mod_cast hle
    have h2 : (mx : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ)) ≤ (((mx + iScale30 - 1) / iScale30 : ℤ) : ℝ) / (iScale30 : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hs hs) hs]; nlinarith
    exact hprod.2.trans h2

lemma IBox30.mem_invPos {a : IBox30} {x : ℝ} (ha : a.mem x) (hpos : 0 < a.lo) :
    a.invPos.mem x⁻¹ := by
  unfold IBox30.mem IBox30.invPos at *
  have hs : (0 : ℝ) < (iScale30 : ℝ) := by exact_mod_cast iScale30_pos
  have halo : (0 : ℝ) < (a.lo : ℝ) := by exact_mod_cast hpos
  have hx : 0 < x := lt_of_lt_of_le (div_pos halo hs) ha.1
  have hahi : (0 : ℝ) < (a.hi : ℝ) := by
    have : (a.lo : ℝ) / (iScale30 : ℝ) ≤ (a.hi : ℝ) / (iScale30 : ℝ) := ha.1.trans ha.2
    have : (a.lo : ℝ) ≤ (a.hi : ℝ) := (div_le_div_iff_of_pos_right hs).mp this
    linarith
  have hahiZ : 0 < a.hi := by exact_mod_cast hahi
  constructor
  · have h1 : ((iScale30 * iScale30 / a.hi : ℤ) : ℝ) * (a.hi : ℝ) ≤ ((iScale30 * iScale30 : ℤ) : ℝ) := by
      exact_mod_cast Int.ediv_mul_le (iScale30 * iScale30) hahiZ.ne'
    have h2 : ((iScale30 * iScale30 / a.hi : ℤ) : ℝ) / (iScale30 : ℝ) ≤ ((a.hi : ℝ) / (iScale30 : ℝ))⁻¹ := by
      rw [inv_div, div_le_div_iff₀ hs hahi]; push_cast at h1; linarith
    exact h2.trans (inv_anti₀ hx ha.2)
  · have h1 : ((iScale30 * iScale30 : ℤ) : ℝ) ≤ (((iScale30 * iScale30 + a.lo - 1) / a.lo : ℤ) : ℝ) * (a.lo : ℝ) := by
      have hle : iScale30 * iScale30 ≤ ((iScale30 * iScale30 + a.lo - 1) / a.lo) * a.lo := by
        have hmod := Int.mul_ediv_add_emod (iScale30 * iScale30 + a.lo - 1) a.lo
        have hrem : (iScale30 * iScale30 + a.lo - 1) % a.lo < a.lo := Int.emod_lt_of_pos _ hpos
        nlinarith
      exact_mod_cast hle
    have h2 : ((a.lo : ℝ) / (iScale30 : ℝ))⁻¹ ≤ (((iScale30 * iScale30 + a.lo - 1) / a.lo : ℤ) : ℝ) / (iScale30 : ℝ) := by
      rw [inv_div, div_le_div_iff₀ halo hs]; push_cast at h1; linarith
    exact (inv_anti₀ (div_pos halo hs) ha.1).trans h2

lemma IBox30.mem_divPos {a b : IBox30} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) (hpos : 0 < b.lo) :
    (a.divPos b).mem (x / y) := by
  rw [div_eq_mul_inv]; exact IBox30.mem_mulFast ha (IBox30.mem_invPos hb hpos)

lemma IBox30.mem_pow {a : IBox30} {x : ℝ} (ha : a.mem x) : ∀ n : ℕ, (a.pow n).mem (x ^ n)
  | 0 => by simpa [IBox30.pow] using IBox30.mem_ofInt 1
  | n + 1 => by rw [pow_succ]; exact IBox30.mem_mulFast (IBox30.mem_pow ha n) ha

lemma IBox30.mem_toIBox {a : IBox30} {x : ℝ} (ha : a.mem x) : a.toIBox.mem x := by
  unfold IBox.mem IBox30.toIBox IBox30.mem at *
  have hd : 0 < (1000000000000 : ℕ) := by decide
  have hs18 : (0 : ℝ) < (iScale : ℝ) := by exact_mod_cast iScale_pos
  have hs30 : (iScale30 : ℝ) = (iScale : ℝ) * (1000000000000 : ℝ) := by norm_num [iScale30, iScale]
  constructor
  · rw [fdivNat_eq_ediv a.lo hd]
    have h1 : ((a.lo / (1000000000000 : ℤ) : ℤ) : ℝ) * (1000000000000 : ℝ) ≤ (a.lo : ℝ) := by
      exact_mod_cast Int.ediv_mul_le a.lo (by decide : (1000000000000 : ℤ) ≠ 0)
    have h2 : ((a.lo / (1000000000000 : ℤ) : ℤ) : ℝ) / (iScale : ℝ) ≤ (a.lo : ℝ) / (iScale30 : ℝ) := by
      rw [hs30, div_le_div_iff₀ hs18 (by positivity)]; nlinarith
    exact h2.trans ha.1
  · rw [cdivNat_eq_intDivCeil a.hi hd]
    unfold intDivCeil
    have h1 : (a.hi : ℝ) ≤ ((-(-a.hi / (1000000000000 : ℤ)) : ℤ) : ℝ) * (1000000000000 : ℝ) := by
      have hle : a.hi ≤ (-(-a.hi / (1000000000000 : ℤ))) * 1000000000000 := by omega
      exact_mod_cast hle
    have h2 : (a.hi : ℝ) / (iScale30 : ℝ) ≤ ((-(-a.hi / (1000000000000 : ℤ)) : ℤ) : ℝ) / (iScale : ℝ) := by
      rw [hs30, div_le_div_iff₀ (by positivity) hs18]; nlinarith only [h1, hs18]
    exact ha.2.trans h2

lemma IBox30.errToIBox_ge (e : ℤ) :
    (e : ℝ) / (iScale30 : ℝ) ≤ (IBox30.errToIBox e : ℝ) / (iScale : ℝ) := by
  unfold IBox30.errToIBox
  have hd : 0 < (1000000000000 : ℕ) := by decide
  rw [cdivNat_eq_intDivCeil e hd]
  unfold intDivCeil
  have hs18 : (0 : ℝ) < (iScale : ℝ) := by exact_mod_cast iScale_pos
  have hs30 : (iScale30 : ℝ) = (iScale : ℝ) * (1000000000000 : ℝ) := by norm_num [iScale30, iScale]
  have hle : e ≤ (-(-e / (1000000000000 : ℤ))) * 1000000000000 := by omega
  have h1 : (e : ℝ) ≤ ((-(-e / (1000000000000 : ℤ)) : ℤ) : ℝ) * (1000000000000 : ℝ) := by
    exact_mod_cast hle
  rw [hs30, div_le_div_iff₀ (by positivity) hs18]; nlinarith only [h1, hs18]

lemma IBox30.errToIBox_nonneg {e : ℤ} (he : 0 ≤ e) : 0 ≤ IBox30.errToIBox e := by
  unfold IBox30.errToIBox
  rw [cdivNat_eq_intDivCeil e (by decide : 0 < (1000000000000 : ℕ))]
  unfold intDivCeil; omega

/-- Degree-32 Taylor enclosure for `Real.exp x` on `0 ≤ x ≤ 1` in `IBox30`. -/
def IBox30.expTaylor32Aux (x : IBox30) : ℕ → IBox30 → IBox30
  | 0, acc => acc
  | k' + 1, acc =>
      let k := k' + 1
      let next := (IBox30.ofInt 1).add ((x.divPos (IBox30.ofInt (k : ℤ))).mulFast acc)
      IBox30.expTaylor32Aux x k' next

def IBox30.expTaylor32 (x : IBox30) : IBox30 :=
  let poly := IBox30.expTaylor32Aux x 31 (IBox30.ofInt 1)
  let absX : IBox30 := ⟨0, x.absHi⟩
  let rem := (((IBox30.ofInt 2).mulFast (absX.pow 32)).divPos (IBox30.ofInt (Nat.factorial 32 : ℤ))).hi
  poly.widen rem

lemma IBox30.mem_expTaylor32 {x : ℝ} {u : IBox30} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hu : u.mem x) :
    u.expTaylor32.mem (Real.exp x) := by
  unfold IBox30.expTaylor32
  have hhorner : ∀ (m : ℕ) (acc : IBox30) (v : ℝ), acc.mem v →
      (IBox30.expTaylor32Aux u m acc).mem
        (∑ j ∈ Finset.range m, x ^ j / (Nat.factorial j : ℝ) +
          x ^ m / (Nat.factorial m : ℝ) * v) := by
    intro m
    induction m with
    | zero =>
        intro acc v hacc
        simp only [IBox30.expTaylor32Aux, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
        exact hacc
    | succ k ih =>
        intro acc v hacc
        simp only [IBox30.expTaylor32Aux]
        have hkpos : (0 : ℤ) < (IBox30.ofInt ((k + 1 : ℕ) : ℤ)).lo := by
          unfold IBox30.ofInt; have := iScale30_pos; positivity
        have hstep : ((IBox30.ofInt 1).add ((u.divPos (IBox30.ofInt ((k + 1 : ℕ) : ℤ))).mulFast acc)).mem
            (1 + (x / ((k + 1 : ℕ) : ℝ)) * v) := by
          refine IBox30.mem_add (by simpa using IBox30.mem_ofInt 1) ?_
          exact IBox30.mem_mulFast (IBox30.mem_divPos hu (by simpa using IBox30.mem_ofInt ((k + 1 : ℕ) : ℤ)) hkpos) hacc
        have hrec := ih _ _ hstep
        convert hrec using 1
        rw [Finset.sum_range_succ, Nat.factorial_succ, pow_succ]
        push_cast; field_simp; ring
  have hpoly : (IBox30.expTaylor32Aux u 31 (IBox30.ofInt 1)).mem
      (∑ j ∈ Finset.range 32, x ^ j / (Nat.factorial j : ℝ)) := by
    have h0 := hhorner 31 (IBox30.ofInt 1) 1 (by simpa using IBox30.mem_ofInt 1)
    convert h0 using 1
    rw [Finset.sum_range_succ]; ring
  have htail := Real.exp_bound (x := x) (n := 32) (by rw [abs_of_nonneg hx0]; exact hx1) (by omega)
  have h32 : ((32 : ℕ).succ : ℝ) / ((Nat.factorial 32 : ℝ) * (32 : ℝ)) ≤ 2 / (Nat.factorial 32 : ℝ) := by
    have hfac : (0 : ℝ) < (Nat.factorial 32 : ℝ) := by positivity
    rw [div_le_div_iff₀ (mul_pos hfac (by norm_num)) hfac]
    push_cast; nlinarith
  have hrem_r : |Real.exp x - ∑ j ∈ Finset.range 32, x ^ j / (Nat.factorial j : ℝ)| ≤
      2 * |x| ^ 32 / (Nat.factorial 32 : ℝ) := by
    have h1 := htail
    have h2 : |x| ^ 32 * (((32 : ℕ).succ : ℝ) / ((Nat.factorial 32 : ℝ) * (32 : ℝ))) ≤
        |x| ^ 32 * (2 / (Nat.factorial 32 : ℝ)) :=
      mul_le_mul_of_nonneg_left h32 (pow_nonneg (abs_nonneg x) 32)
    have h3 : |x| ^ 32 * (2 / (Nat.factorial 32 : ℝ)) = 2 * |x| ^ 32 / (Nat.factorial 32 : ℝ) := by ring
    linarith
  have habs : (⟨0, u.absHi⟩ : IBox30).mem |x| := by
    constructor
    · simp only [Int.cast_zero, zero_div]; exact abs_nonneg x
    · exact IBox30.abs_le_absHi hu
  have hfacpos : (0 : ℤ) < (IBox30.ofInt (Nat.factorial 32 : ℤ)).lo := by
    unfold IBox30.ofInt; have := iScale30_pos; positivity
  have hrem_mem := IBox30.mem_divPos
    (IBox30.mem_mulFast (by simpa using IBox30.mem_ofInt 2) (IBox30.mem_pow habs 32))
    (by simpa using IBox30.mem_ofInt (Nat.factorial 32 : ℤ)) hfacpos
  exact IBox30.mem_widen hpoly (hrem_r.trans hrem_mem.2)

/-! ## Polynomial Arithmetic in IBox30 -/

def PolyMem30 (pBox : List IBox30) (pReal : List ℝ) : Prop :=
  ∃ hlen : pBox.length = pReal.length, ∀ i (hi : i < pBox.length),
    (pBox[i]'hi).mem (pReal[i]'(hlen ▸ hi))

def p30Add : List IBox30 → List IBox30 → List IBox30
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => a.add b :: p30Add p q

def p30Sub : List IBox30 → List IBox30 → List IBox30
  | [], q => q.map IBox30.neg
  | p, [] => p
  | a :: p, b :: q => a.sub b :: p30Sub p q

def p30Scale (c : IBox30) (p : List IBox30) : List IBox30 := p.map (fun x => c.mulFast x)

def p30Mul : List IBox30 → List IBox30 → List IBox30
  | [], _ => []
  | a :: p, q => p30Add (p30Scale a q) (IBox30.ofInt 0 :: p30Mul p q)

def p30TruncErrHi (p : List IBox30) (L : ℕ) : ℤ :=
  ((p.drop L).map IBox30.absHi).sum

def p30ProdTrunc (p1 p2 : List IBox30) (e1 e2 : ℤ) (D : ℕ) : List IBox30 × ℤ :=
  let full := p30Mul p1 p2
  let trunc := full.take D
  let tErr := p30TruncErrHi full D
  let m1 := (p1.map IBox30.absHi).sum
  let m2 := (p2.map IBox30.absHi).sum
  let err := ((((IBox30.mk 0 e1).mulFast (IBox30.mk 0 m2)).add
    ((IBox30.mk 0 m1).mulFast (IBox30.mk 0 e2))).add
    (((IBox30.mk 0 e1).mulFast (IBox30.mk 0 e2)).add (IBox30.mk 0 tErr))).hi
  (trunc, err)

def p30ComposeAffine (p : List IBox30) (c0 c1 : IBox30) : List IBox30 :=
  p.foldr (fun coeff acc => p30Add [coeff] (p30Mul acc [c0, c1])) []

def p30EvalAt1 (p : List IBox30) : IBox30 :=
  p.foldl IBox30.add (IBox30.ofInt 0)

def bernoulliRatTable : List (ℤ × ℤ) := [
  (1, 1), (-1, 2), (1, 6), (0, 1), (-1, 30), (0, 1), (1, 42), (0, 1), (-1, 30), (0, 1), (5, 66), (0, 1), (-691, 2730), (0, 1), (7, 6), (0, 1), (-3617, 510), (0, 1), (43867, 798), (0, 1), (-174611, 330), (0, 1), (854513, 138), (0, 1), (-236364091, 2730), (0, 1), (8553103, 6)
]

def faulhaberScaled30 (k W : ℕ) : List IBox30 :=
  let zero := IBox30.ofInt 0
  (List.range (k + 2)).map (fun deg =>
    if deg == 0 then zero
    else
      let r := k + 1 - deg
      let br := bernoulliRatTable.getD r (0, 1)
      let num := (Nat.choose (k + 1) r : ℤ) * br.1
      let den := ((k + 1 : ℕ) : ℤ) * br.2 * ((W : ℤ) ^ r)
      if num == 0 then zero else IBox30.ofRat num den)

def prefixIntegratePoly30 (mp0 : IBox30) (W : ℕ) (cs : List IBox30) : List IBox30 :=
  let wBox := IBox30.ofInt (W : ℤ)
  (List.range cs.length).foldl (fun acc k =>
    let ck := cs.getD k (IBox30.ofInt 0)
    p30Add acc (p30Scale (wBox.mulFast ck) (faulhaberScaled30 k W))) [mp0]

def invLinCoeffs30Aux (r : IBox30) : ℕ → IBox30 → List IBox30
  | 0, _ => []
  | n + 1, cur => cur :: invLinCoeffs30Aux r n (cur.mulFast r)

def invLinCoeffs30 (A B : IBox30) (D : ℕ) : List IBox30 :=
  let invA := A.invPos
  let r := (B.mulFast invA).neg
  invLinCoeffs30Aux r D invA

def invLinErr30 (A B : IBox30) (D : ℕ) : IBox30 :=
  let r := B.divPos A
  (r.pow D).divPos (A.mulFast ((IBox30.ofInt 1).sub r))

def profPoly30 (N₀ W D : ℕ) : List IBox30 :=
  let tc := IBox30.ofRat ((2 * (N₀ : ℤ) + 1) * 2742997) (2 * 258046918656)
  let wh := IBox30.ofRat ((W : ℤ) * 2742997) 258046918656
  let A1 := (IBox30.ofInt 1).add (tc.mulFast (IBox30.ofRat 1 100))
  let B1 := wh.mulFast (IBox30.ofRat 1 100)
  let A2 := (IBox30.ofInt 1).add (tc.mulFast (IBox30.ofRat 907 5))
  let B2 := wh.mulFast (IBox30.ofRat 907 5)
  p30Add (p30Scale (IBox30.ofRat 21 200) (invLinCoeffs30 A1 B1 D))
         (p30Scale (IBox30.ofRat 179 200) (invLinCoeffs30 A2 B2 D))

def profPolyErr30 (N₀ W D : ℕ) : IBox30 :=
  let tc := IBox30.ofRat ((2 * (N₀ : ℤ) + 1) * 2742997) (2 * 258046918656)
  let wh := IBox30.ofRat ((W : ℤ) * 2742997) 258046918656
  let A1 := (IBox30.ofInt 1).add (tc.mulFast (IBox30.ofRat 1 100))
  let B1 := wh.mulFast (IBox30.ofRat 1 100)
  let A2 := (IBox30.ofInt 1).add (tc.mulFast (IBox30.ofRat 907 5))
  let B2 := wh.mulFast (IBox30.ofRat 907 5)
  ((IBox30.ofRat 21 200).mulFast (invLinErr30 A1 B1 D)).add
    ((IBox30.ofRat 179 200).mulFast (invLinErr30 A2 B2 D))

def oneSubLogCoeffs30Aux (r : IBox30) : ℕ → ℕ → IBox30 → List IBox30
  | 0, _, _ => []
  | rem + 1, k, rPow =>
      let term := rPow.divPos (IBox30.ofInt (k : ℤ))
      let c := if k % 2 == 1 then term.neg else term
      c :: oneSubLogCoeffs30Aux r rem (k + 1) (rPow.mulFast r)

def oneSubLogCoeffs30 (A B logA : IBox30) (D : ℕ) : List IBox30 :=
  match D with
  | 0 => []
  | d + 1 =>
      let r := B.divPos A
      ((IBox30.ofInt 1).sub logA) :: oneSubLogCoeffs30Aux r d 1 r

def invLinSqCoeffs30Aux (r : IBox30) : ℕ → ℕ → IBox30 → List IBox30
  | 0, _, _ => []
  | rem + 1, k, cur => ((IBox30.ofInt (k : ℤ)).mulFast cur) :: invLinSqCoeffs30Aux r rem (k + 1) (cur.mulFast r)

def invLinSqCoeffs30 (A B : IBox30) (D : ℕ) : List IBox30 :=
  let invA := A.invPos
  let invA2 := invA.mulFast invA
  let r := (B.mulFast invA).neg
  invLinSqCoeffs30Aux r D 1 invA2

def invLinSqErr30 (A B : IBox30) (D : ℕ) : IBox30 :=
  let r := B.divPos A
  let d1 := A.mulFast ((IBox30.ofInt 1).sub r)
  let num := (IBox30.ofInt ((D + 1 : ℕ) : ℤ)).sub ((IBox30.ofInt (D : ℤ)).mulFast r)
  (num.mulFast (r.pow D)).divPos (d1.mulFast d1)

def rhoMidErr30 (N₀ W D : ℕ) : ℤ :=
  let m : ℤ := 2 * (N₀ : ℤ) + 1
  let m4 : ℤ := m * m * m * m
  let t1 := IBox30.ofRat 1 (15 * m4)
  let r := IBox30.ofRat (2 * (W : ℤ)) m
  let den := (IBox30.ofInt (D : ℤ)).mulFast ((IBox30.ofInt 1).sub r)
  let t2 := (r.pow D).divPos den
  let t3 := (IBox30.ofRat 1 6).mulFast (invLinSqErr30 (IBox30.ofInt m) (IBox30.ofInt (2 * (W : ℤ))) D)
  ((t1.add t2).add t3).hi

def midPowPoly30Aux (lin : List IBox30) : ℕ → List IBox30 → List IBox30
  | 0, acc => acc
  | n + 1, acc => midPowPoly30Aux lin n (p30Mul acc lin)

def midPowPoly30 (N₀ W q : ℕ) : List IBox30 :=
  let t0 := IBox30.ofRat ((2 * (N₀ : ℤ) + 1) * 2742997) (2 * 258046918656)
  let wh := IBox30.ofRat ((W : ℤ) * 2742997) 258046918656
  midPowPoly30Aux [t0, wh] q [IBox30.ofInt 1]

def margLtCBlockPoly30 (N₀ W q : ℕ) : List IBox30 × ℤ :=
  let tm := IBox30.ofRat 2742997 258046918656
  let pProf := p30Scale tm (profPoly30 N₀ W 26)
  let eProf := (tm.mulFast (profPolyErr30 N₀ W 26)).hi
  let pMid := midPowPoly30 N₀ W q
  let full := p30Mul pProf pMid
  let cs := full.take 26
  let truncHi := p30TruncErrHi full 26
  let midEnd := IBox30.ofRat ((2 * ((N₀ + W : ℕ) : ℤ) + 1) * 2742997) (2 * 258046918656)
  let eBox := ((IBox30.mk 0 eProf).mulFast (midEnd.pow q)).add (IBox30.mk 0 truncHi)
  let errHi := ((IBox30.ofInt (W : ℤ)).mulFast eBox).hi
  (cs, errHi)

def margMidBlockPoly30 (C_sh N₀ W : ℕ) (logA : IBox30) (q : ℕ) : List IBox30 × ℤ :=
  let tm := IBox30.ofRat 2742997 258046918656
  let pProf := p30Scale tm (profPoly30 N₀ W 26)
  let eProf := (tm.mulFast (profPolyErr30 N₀ W 26)).hi
  let A := IBox30.ofRat (2 * (N₀ : ℤ) + 1) (2 * (C_sh : ℤ))
  let B := IBox30.ofRat (W : ℤ) (C_sh : ℤ)
  let pRho0 := oneSubLogCoeffs30 A B logA 26
  let pEm := p30Scale (IBox30.ofRat 1 6) (invLinSqCoeffs30 (IBox30.ofInt (2 * (N₀ : ℤ) + 1)) (IBox30.ofInt (2 * (W : ℤ))) 26)
  let pRho := p30Add pRho0 pEm
  let eRho := rhoMidErr30 N₀ W 26
  let rp := p30ProdTrunc pRho pProf eRho eProf 26
  let pMid := midPowPoly30 N₀ W q
  let tot := p30ProdTrunc rp.1 pMid rp.2 0 26
  let errHi := ((IBox30.ofInt (W : ℤ)).mulFast (IBox30.mk 0 tot.2)).hi
  (tot.1, errHi)

def margLtCStep30 (mp0 : IBox30) (N₀ W q : ℕ) : IBox30 :=
  let res := margLtCBlockPoly30 N₀ W q
  (p30EvalAt1 (prefixIntegratePoly30 mp0 W res.1)).widen res.2

def margMidStep30 (mp0 : IBox30) (C_sh N₀ W : ℕ) (logA : IBox30) (q : ℕ) : IBox30 :=
  let res := margMidBlockPoly30 C_sh N₀ W logA q
  (p30EvalAt1 (prefixIntegratePoly30 mp0 W res.1)).widen res.2

def mpCommonEnds30 : List (List IBox30) := [
  [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
  [⟨578117408292685995535574613, 578117408292685995535575375⟩, ⟨172433244806378087568367, 172433244806378087569247⟩, ⟨69110714321096469164, 69110714321096470333⟩, ⟨31259336154974531, 31259336154976080⟩, ⟨15104457644569, 15104457646472⟩, ⟨7609050737, 7609053098⟩, ⟨3943368, 3946182⟩, ⟨445, 3820⟩, ⟨-1904, 2002⟩, ⟨-2216, 2316⟩, ⟨-2538, 2637⟩, ⟨-2910, 3015⟩, ⟨-3271, 3379⟩],
  [⟨1160885038943116644189894058, 1160885038943116644189895488⟩, ⟨717697379167085189122151, 717697379167085189123978⟩, ⟨601057527531220736818, 601057527531220739245⟩, ⟨569849384504047670, 569849384504050892⟩, ⟨578053949808034, 578053949812005⟩, ⟨611868039971, 611868044905⟩, ⟨666874353, 666880231⟩, ⟨739059, 746115⟩, ⟨-3178, 4992⟩, ⟨-4645, 4855⟩, ⟨-5318, 5530⟩, ⟨-6101, 6321⟩, ⟨-6863, 7086⟩],
  [⟨1752193615791385180523108052, 1752193615791385180523110193⟩, ⟨1688643594026503438756710, 1688643594026503438759554⟩, ⟨2222655357327096496500, 2222655357327096500284⟩, ⟨3322318205754216097, 3322318205754221139⟩, ⟨5321481636766772, 5321481636772993⟩, ⟨8901624896755, 8901624904502⟩, ⟨15340045045, 15340054275⟩, ⟨27008605, 27019693⟩, ⟨42024, 54867⟩, ⟨-7282, 7674⟩, ⟨-8376, 8713⟩, ⟨-9616, 9964⟩, ⟨-10823, 11174⟩],
  [⟨2354482024855595194074784995, 2354482024855595194074787906⟩, ⟨3151037546091906186688728, 3151037546091906186692682⟩, ⟨5807935937297484987605, 5807935937297484992865⟩, ⟨12195378870654900693, 12195378870654907731⟩, ⟨27481368861720551, 27481368861729242⟩, ⟨64726089702623, 64726089713456⟩, ⟨157127791656, 157127804576⟩, ⟨389906844, 389922376⟩, ⟨974903, 992911⟩, ⟨-7854, 13127⟩, ⟨-11757, 12232⟩, ⟨-13504, 13995⟩, ⟨-15207, 15703⟩],
  [⟨2962386836629365017237595722, 2962386836629365017237599452⟩, ⟨5156652574827240829983753, 5156652574827240829988895⟩, ⟨12467240495334070389715, 12467240495334070396572⟩, ⟨34445565965368866063, 34445565965368875257⟩, ⟨102280625615670493, 102280625615681873⟩, ⟨317678257799936, 317678257814127⟩, ⟨1017451059361, 1017451076303⟩, ⟨3332025223, 3332045604⟩, ⟨11086061, 11109707⟩, ⟨23788, 51357⟩, ⟨-15406, 16133⟩, ⟨-17761, 18410⟩, ⟨-20014, 20668⟩],
  [⟨3584496352029859683213964416, 3584496352029859683213968938⟩, ⟨7810478314774735207679681, 7810478314774735207686118⟩, ⟨23842041477692569717704, 23842041477692569726308⟩, ⟨83429767015920615326, 83429767015920626889⟩, ⟨314201238767532985, 314201238767547326⟩, ⟨1238656869908464, 1238656869926360⟩, ⟨5037492170331, 5037492191717⟩, ⟨20953973539, 20953999281⟩, ⟨88645393, 88675281⟩, ⟨362806, 397677⟩, ⟨-18088, 21827⟩, ⟨-22487, 23313⟩, ⟨-25350, 26183⟩],
  [⟨4215188160437007664762206686, 4215188160437007664762212057⟩, ⟨11177671463311892233900174, 11177671463311892233908013⟩, ⟨41885830100211795004189, 41885830100211795014703⟩, ⟨180476599128614260706, 180476599128614274849⟩, ⟨838051644238867657, 838051644238885213⟩, ⟨4076429406204398, 4076429406226339⟩, ⟨20463680190805, 20463680217049⟩, ⟨105095748420, 105095780032⟩, ⟨549103883, 549140619⟩, ⟨2886698, 2929588⟩, ⟨-8755, 40354⟩, ⟨-27676, 28696⟩, ⟨-31215, 32244⟩],
  [⟨4860925565766195616595301377, 4860925565766195616595307784⟩, ⟨15393486377297093717573709, 15393486377297093717583078⟩, ⟨69494206697194472642010, 69494206697194472654602⟩, ⟨361829217914288226717, 361829217914288243697⟩, ⟨2032907824865112572, 2032907824865133671⟩, ⟨11972246483870537, 11972246483896930⟩, ⟨72792972681451, 72792972713051⟩, ⟨452897653838, 452897691930⟩, ⟨2867178051, 2867222347⟩, ⟨18373989, 18425749⟩, ⟨89948, 149232⟩, ⟨-32835, 35251⟩, ⟨-37714, 38965⟩],
  [⟨5521328888019957474985268765, 5521328888019957474985276169⟩, ⟨20578544525026730016103802, 20578544525026730016114856⟩, ⟨110310627084105495184389, 110310627084105495199264⟩, ⟨683970093290400793578, 683970093290400813666⟩, ⟨4581942286862790464, 4581942286862815459⟩, ⟨32193616775178275, 32193616775209576⟩, ⟨233610523237618, 233610523275124⟩, ⟨1735005155680, 1735005200915⟩, ⟨13113334782, 13113387421⟩, ⟨100445623, 100507178⟩, ⟨743340, 813870⟩, ⟨-34007, 47029⟩, ⟨-44903, 46398⟩],
  [⟨6196046044948336806173215899, 6196046044948336806173224527⟩, ⟨26865245273539576743222158, 26865245273539576743235041⟩, ⟨169020755260242219902741, 169020755260242219920114⟩, ⟨1233494551461459735819, 1233494551461459759306⟩, ⟨9737037950902962865, 9737037950902992133⟩, ⟨80661223846227473, 80661223846264162⟩, ⟨690297520300474, 690297520344477⟩, ⟨6047442416991, 6047442470091⟩, ⟨53921473077, 53921534907⟩, ⟨487405386, 487477729⟩, ⟨4413929, 4496855⟩, ⟨-6253, 89060⟩, ⟨-52710, 54719⟩],
  [⟨6888965974103619031852717904, 6888965974103619031852727709⟩, ⟨34447910564020498724648887, 34447910564020498724663763⟩, ⟨252167451459701888728541, 252167451459701888748651⟩, ⟨2147077664168979937881, 2147077664168979965111⟩, ⟨19795339907295449642, 19795339907295483605⟩, ⟨191621207339890022, 191621207339932657⟩, ⟨1916784239766165, 1916784239817336⟩, ⟨19630636396955, 19630636458734⟩, ⟨204641055212, 204641127197⟩, ⟨2162924312, 2163008586⟩, ⟨23067771, 23164409⟩, ⟨194077, 305187⟩, ⟨-59137, 66143⟩],
  [⟨7602925127415915603161551177, 7602925127415915603161562438⟩, ⟨43550333644729954403543744, 43550333644729954403560982⟩, ⟨368431662913044853702685, 368431662913044853725790⟩, ⟨3634851425841218644957, 3634851425841218676305⟩, ⟨38868569791839502162, 38868569791839541309⟩, ⟨436584550615003447, 436584550615052644⟩, ⟨5068585758690759, 5068585758749840⟩, ⟨60255076522428, 60255076593804⟩, ⟨729176837071, 729176920292⟩, ⟨8947282437, 8947379921⟩, ⟨110957435, 111069257⟩, ⟨1325984, 1454596⟩, ⟨-54176, 90893⟩],
  [⟨8340030786493036501135018459, 8340030786493036501135031315⟩, ⟨54428026380297038230572137, 54428026380297038230591768⟩, ⟨529231956402871546136174, 529231956402871546162588⟩, ⟨6015947211459464721932, 6015947211459464757821⟩, ⟨74187078785575132738, 74187078785575177594⟩, ⟨961340494374698123, 961340494374754566⟩, ⟨12878289196097125, 12878289196164953⟩, ⟨176674443344967, 176674443426962⟩, ⟨2467456072096, 2467456167761⟩, ⟨34943269506, 34943381629⟩, ⟨500329176, 500457822⟩, ⟨7157543, 7305550⟩, ⟨22574, 189587⟩],
  [⟨9098582433928611920917854549, 9098582433928611920917868924⟩, ⟨67310817535735043422140459, 67310817535735043422162710⟩, ⟨748371359837836958403366, 748371359837836958433405⟩, ⟨9749429571080282619035, 9749429571080282659906⟩, ⟨137894057209601971782, 137894057209602022922⟩, ⟨2050105385448349544, 2050105385448413959⟩, ⟨31514136316210614, 31514136316288068⟩, ⟨496140484294118, 496140484387799⟩, ⟨7952148984501, 7952149093868⟩, ⟨129245611538, 129245739788⟩, ⟨2124091326, 2124238523⟩, ⟨35146260, 35315661⟩, ⟨493880, 685097⟩],
  [⟨9886805460393767220605629159, 9886805460393767220605645202⟩, ⟨82644718184262447358454135, 82644718184262447358479274⟩, ⟨1047118901793500193772434, 1047118901793500193806465⟩, ⟨15578534847111356813221, 15578534847111356859604⟩, ⟨251798819056308198644, 251798819056308256733⟩, ⟨4279155028217084666, 4279155028217157910⟩, ⟨75198887703759882, 75198887703848015⟩, ⟨1353505248375692, 1353505248482343⟩, ⟨24802906419316, 24802906543896⟩, ⟨460897699738, 460897845902⟩, ⟨8660595522, 8660763329⟩, ⟨164137267, 164330439⟩, ⟨3029913, 3248026⟩],
  [⟨10705246968798731990806408866, 10705246968798731990806426730⟩, ⟨100814563134855403983493277, 100814563134855403983521593⟩, ⟨1451069513669596529313944, 1451069513669596529352381⟩, ⟨24571786022190833355947, 24571786022190833408408⟩, ⟨452298410537578473450, 452298410537578539220⟩, ⟨8755406710540137811, 8755406710540220814⟩, ⟨175271375962886056, 175271375962985996⟩, ⟨3593815336239295, 3593815336360291⟩, ⟨75024208464772, 75024208606187⟩, ⟨1588215939511, 1588216105508⟩, ⟨33998763789, 33998954419⟩, ⟨734374377, 734593879⟩, ⟨15865132, 16113046⟩],
  [⟨11554546343282412464274986846, 11554546343282412464275006704⟩, ⟨122255157133398738151690827, 122255157133398738151722633⟩, ⟨1993062714020686202949165, 1993062714020686202992454⟩, ⟨38291024780440189002705, 38291024780440189061868⟩, ⟨800028733222349394537, 800028733222349468775⟩, ⟨17580672945577429984, 17580672945577523756⟩, ⟨399546567358554970, 399546567358667935⟩, ⟨9300678479196260, 9300678479333090⟩, ⟨220426189044120, 220426189204124⟩, ⟨5297524144547, 5297524332450⟩, ⟨128744044852, 128744260690⟩, ⟨3157375844, 3157624438⟩, ⟨77889775, 78170624⟩],
  [⟨12443216240768652232090871558, 12443216240768652232090893609⟩, ⟨147692583255578000523920567, 147692583255578000523956222⟩, ⟨2722126756830764993621619, 2722126756830764993670265⟩, ⟨59213654615557737179896, 59213654615557737246461⟩, ⟨1401233413304708091875, 1401233413304708175486⟩, ⟨34878060055606721063, 34878060055606826761⟩, ⟨897841539702912677, 897841539703040081⟩, ⟨23673279045840304, 23673279045994694⟩, ⟨635496164871044, 635496165051678⟩, ⟨17299091235300, 17299091447523⟩, ⟨476182716923, 476182960759⟩, ⟨13227470714, 13227751621⟩, ⟨370083676, 370401115⟩],
  [⟨13370924541263586285495659492, 13370924541263586285495683946⟩, ⟨177727583420850439179110400, 177727583420850439179150371⟩, ⟨3695726750116433815708679, 3695726750116433815763220⟩, ⟨90812310040050500375475, 90812310040050500450208⟩, ⟨2428041714320766934013, 2428041714320767027966⟩, ⟨68285231991355349820, 68285231991355468696⟩, ⟨1986059104106443869, 1986059104106587221⟩, ⟨59163836224191092, 59163836224364892⟩, ⟨1794342030345804, 1794342030549244⟩, ⟨55182439880162, 55182440119278⟩, ⟨1716047465478, 1716047740274⟩, ⟨53852737480, 53853054125⟩, ⟨1702685158, 1703043067⟩],
  [⟨14344698193594280614602160326, 14344698193594280614602187422⟩, ⟨213305312812794652638301481, 213305312812794652638346130⟩, ⟨4997148909259073514389498, 4997148909259073514450552⟩, ⟨138474764986817987061113, 138474764986817987144872⟩, ⟨4175676203071389466505, 4175676203071389571900⟩, ⟨132441312627182604588, 132441312627182738041⟩, ⟨4344008035748518317, 4344008035748679328⟩, ⟨145927119615748782, 145927119615944078⟩, ⟨4990568856629996, 4990568856858699⟩, ⟨173060678884098, 173060679153028⟩, ⟨6068338654876, 6068338963998⟩, ⟨214725953508, 214726309784⟩, ⟨7655499418, 7655902213⟩],
  [⟨15370576900545641741689931318, 15370576900545641741689961324⟩, ⟨255529184308643379302450976, 255529184308643379302500925⟩, ⟨6737056657877261767819840, 6737056657877261767888109⟩, ⟨210254041327848420781523, 210254041327848420875291⟩, ⟨7140333265467592522735, 7140333265467592640808⟩, ⟨255029763766602360224, 255029763766602509851⟩, ⟨9418830682247975996, 9418830682248156594⟩, ⟨356248909159076866, 356248909159296013⟩, ⟨13716966781643788, 13716966781900528⟩, ⟨535527097947625, 535527098249647⟩, ⟨21140539881313, 21140540228535⟩, ⟨842141572280, 842141972550⟩, ⟨33800970066, 33801422699⟩],
  [⟨16451844342904029523473316674, 16451844342904029523473350135⟩, ⟨305583070776050430549059939, 305583070776050430549115645⟩, ⟨9056772207975992654695566, 9056772207975992654771799⟩, ⟨317881361924105935324636, 317881361924105935429470⟩, ⟨12139517535855924230117, 12139517535855924362209⟩, ⟨487497077055159338878, 487497077055159506396⟩, ⟨20240829144127225089, 20240829144127427364⟩, ⟨860598809679152308, 860598809679397861⟩, ⟨37247448004039924, 37247448004327710⟩, ⟨1634530456535498, 1634530456874166⟩, ⟨72524904392157, 72524904781591⟩, ⟨3247172370565, 3247172819583⟩, ⟨146484736169, 146485244032⟩],
  [⟨17595690316716444161599494505, 17595690316716444161599531499⟩, ⟨365049720358536274069247575, 365049720358536274069309628⟩, ⟨12151770966952738103469932, 12151770966952738103554972⟩, ⟨479141578162897554889253, 479141578162897555006338⟩, ⟨20550985258083262890106, 20550985258083263037722⟩, ⟨926726611382261837803, 926726611382262025143⟩, ⟨43201433546365879863, 43201433546366106162⟩, ⟨2062153014820584907, 2062153014820859730⟩, ⟨100193337425474881, 100193337425797091⟩, ⟨4935568193805745, 4935568194185058⟩, ⟨245820434636643, 245820435072895⟩, ⟨12354105885868, 12354106388959⟩, ⟨625554338641, 625554907769⟩],
  [⟨18808647208162721210218540523, 18808647208162721210218581411⟩, ⟨435779652773533091889049965, 435779652773533091889119006⟩, ⟨16280650599041951159566948, 16280650599041951159661731⟩, ⟨720426959758926810701038, 720426959758926810831679⟩, ⟨34666532305086390410339, 34666532305086390575144⟩, ⟨1753392174571261148253, 1753392174571261357542⟩, ⟨91666001766616976723, 91666001766617229637⟩, ⟨4906467421215208579, 4906467421215515832⟩, ⟨267296801464665757, 267296801465026123⟩, ⟨14763072421227364, 14763072421651740⟩, ⟨824376980179016, 824376980667178⟩, ⟨46448860088505, 46448860651549⟩, ⟨2636787680979, 2636788318047⟩],
  [⟨20098639381592427631851710274, 20098639381592427631851755461⟩, ⟨520057297620849972876783285, 520057297620849972876860132⟩, ⟨21792537610681253955018137, 21792537610681253955123699⟩, ⟨1081295949868411812726451, 1081295949868411812872097⟩, ⟨58318012494703411811795, 58318012494703411995642⟩, ⟨3305150850284397472534, 3305150850284397706155⟩, ⟨193582424348516268800, 193582424348516551214⟩, ⟨11607084360181337875, 11607084360181681082⟩, ⟨708290134800353180, 708290134800755854⟩, ⟨43816097449152173, 43816097449626516⟩, ⟨2740343041453228, 2740343041998965⟩, ⟨172927143335735, 172927143965291⟩, ⟨10994164260905, 10994164973349⟩],
  [⟨21473061043570581685226623367, 21473061043570581685226673297⟩, ⟨620558500700491604121780498, 620558500700491604121866192⟩, ⟨29149135046926420607219165, 29149135046926420607336664⟩, ⟨1620354523927241082684662, 1620354523927241082846922⟩, ⟨97858896521329055387334, 97858896521329055592273⟩, ⟨6208544385582780521603, 6208544385582780782176⟩, ⟨406990907358784423286, 406990907358784738383⟩, ⟨27309277072281656759, 27309277072282039811⟩, ⟨1864796127733799191, 1864796127734248758⟩, ⟨129080953402123159, 129080953402652895⟩, ⟨9032825375697880, 9032825376307442⟩, ⟨637761760049983, 637761760753273⟩, ⟨45365292208670, 45365293004678⟩],
  [⟨22942348714431026452612381389, 22942348714431026452612436555⟩, ⟨740700478515907908242980712, 740700478515907908243075945⟩, ⟨38983146433821005591265085, 38983146433821005591396224⟩, ⟨2426128842019504120230682, 2426128842019504120411341⟩, ⟨163949721665510625803308, 163949721665510626031618⟩, ⟨11634942890444773895230, 11634942890444774185678⟩, ⟨852977856701084458300, 852977856701084809632⟩, ⟨64001097981607800707, 64001097981608227939⟩, ⟨4886481449825466881, 4886481449825968455⟩, ⟨378171818655239793, 378171818655830966⟩, ⟨29586537175678908, 29586537176359280⟩, ⟨2335385738500460, 2335385739285554⟩, ⟨185713220724827, 185713221613557⟩],
  [⟨24516306790064750621757344358, 24516306790064750621757405313⟩, ⟨884507677399046317486706107, 884507677399046317486812140⟩, ⟨52135698768726276111737743, 52135698768726276111883669⟩, ⟨3630277800094491685164900, 3630277800094491685365990⟩, ⟨274304068265629247347226, 274304068265629247601424⟩, ⟨21758554997838369913402, 21758554997838370236959⟩, ⟨1782619639885184554240, 1782619639885184945741⟩, ⟨149453963291982641251, 149453963291983117468⟩, ⟨12749056003851449268, 12749056003852008512⟩, ⟨1102317455953581278, 1102317455954240594⟩, ⟨96344867652787535, 96344867653546439⟩, ⟨8495637000141114, 8495637001016942⟩, ⟨754696388652506, 754696389644086⟩],
  [⟨26207487666566251677250068037, 26207487666566251677250136452⟩, ⟨1057045341296874659334108331, 1057045341296874659334226468⟩, ⟨69756063802345959381888454, 69756063802345959382050677⟩, ⟨5431560413502880387999660, 5431560413502880388223345⟩, ⟨458628582240710391364521, 458628582240710391647435⟩, ⟨40639182755029678673823, 40639182755029679034100⟩, ⟨3718502906077380068012, 3718502906077380504070⟩, ⟨348140360460081019403, 348140360460081549967⟩, ⟨33160780703755615223, 33160780703756238455⟩, ⟨3201304653921558173, 3201304653922293113⟩, ⟨312394681254641165, 312394681255487233⟩, ⟨30754712382597233, 30754712383573771⟩, ⟨3050127099900768, 3050127101006514⟩],
  [⟨28027836319547162962320374474, 28027836319547162962320449974⟩, ⟨1264295806176486335016248797, 1264295806176486335016380093⟩, ⟨93375465553125633352940667, 93375465553125633353120840⟩, ⟨8126031740137090599807487, 8126031740137090600056211⟩, ⟨766314680972502829249441, 766314680972502829564188⟩, ⟨75808963793996383768504, 75808963793996384169499⟩, ⟨7742487345990600832062, 7742487345990601317534⟩, ⟨808995724921091250838, 808995724921091841681⟩, ⟨85992064063126856610, 85992064063127550820⟩, ⟨9263526570819759608, 9263526570820578442⟩, ⟨1008671986212637379, 1008671986213580140⟩, ⟨110800333732186482, 110800333733274760⟩, ⟨12260827928941837, 12260827930174245⟩],
  [⟨29990398165532723919415013435, 29990398165532723919415096769⟩, ⟨1513500041717180724715201252, 1513500041717180724715349021⟩, ⟨125050368878748345012292887, 125050368878748345012492940⟩, ⟨12156002104957618269093224, 12156002104957618269370336⟩, ⟨1279546355446433873383145, 1279546355446433873733162⟩, ⟨141234603218226248289398, 141234603218226248735523⟩, ⟨16090879311032569954363, 16090879311032570494608⟩, ⟨1875284806051383029644, 1875284806051383687302⟩, ⟨222312468673515234882, 222312468673516007777⟩, ⟨26707949885823505528, 26707949885824417375⟩, ⟨3243056330238233785, 3243056330239283757⟩, ⟨397257661925284282, 397257661926496453⟩, ⟨49019321976914241, 49019321978287107⟩],
  [⟨32112202895328175571659223040, 32112202895328175571659315048⟩, ⟨1813833776590781962551058583, 1813833776590781962551222848⟩, ⟨167603064677204080926669561, 167603064677204080926891657⟩, ⟨18190945121079495243146394, 18190945121079495243454260⟩, ⟨2136270070263650128651990, 2136270070263650129041123⟩, ⟨262973070946993201739284, 262973070946993202235466⟩, ⟨33406247898463740358086, 33406247898463740959088⟩, ⟨4340469728156150326240, 4340469728156151058020⟩, ⟨573612076524071374808, 573612076524072235002⟩, ⟨76816559821701785319, 76816559821702800366⟩, ⟨10397062349372214994, 10397062349373383930⟩, ⟨1419570590611428602, 1419570590612778255⟩, ⟨195240744873092605, 195240744874621338⟩],
  [⟨34411077500202653169289744415, 34411077500202653169289846024⟩, ⟨2176409523753653671214087221, 2176409523753653671214269770⟩, ⟨224843567649506152147035622, 224843567649506152147282158⟩, ⟨27236354718773842572941292, 27236354718773842573283274⟩, ⟨3567045722251988334546113, 3567045722251988334978629⟩, ⟨489505968854646831089693, 489505968854646831641397⟩, ⟨69307113873925843942824, 69307113873925844611234⟩, ⟨10035414180184707641132, 10035414180184708455157⟩, ⟨1477847617020020034629, 1477847617020020991699⟩, ⟨220523366786154521374, 220523366786155650949⟩, ⟨33256870095223364122, 33256870095224665090⟩, ⟨5059246219900701269, 5059246219902203515⟩, ⟨775260408941065503, 775260408942767241⟩],
  [⟨36905710459895628567891623372, 36905710459895628567891735613⟩, ⟨2614646174680006361650780345, 2614646174680006361650982862⟩, ⟨301903569428871140467576984, 301903569428871140467850773⟩, ⟨40799690166287163296816455, 40799690166287163297196253⟩, ⟨5956614727197833238667027, 5956614727197833239147654⟩, ⟨910897871030618159630480, 910897871030618160243766⟩, ⟨143688424348033971288130, 143688424348033972031309⟩, ⟨23177053705661406704158, 23177053705661407609416⟩, ⟨3801868293109798688537, 3801868293109799753086⟩, ⟨631892173101918183668, 631892173101919440314⟩, ⟨106138736768629610962, 106138736768631058425⟩, ⟨17983332302027240660, 17983332302028912212⟩, ⟨3069123724350139833, 3069123724352033540⟩],
  [⟨39618431015578835880392334534, 39618431015578835880392458554⟩, ⟨3145259602073586758154270583, 3145259602073586758154495071⟩, ⟨405792033454295248540545483, 405792033454295248540849491⟩, ⟨61159383057592722711201133, 61159383057592722711622884⟩, ⟨9950433505997945991610526, 9950433505997945992144522⟩, ⟨1695079542121113325800780, 1695079542121113326482393⟩, ⟨297806556379801757988059, 297806556379801758814206⟩, ⟨53494776837788409641385, 53494776837788410647888⟩, ⟨9771422273560697936971, 9771422273560699120802⟩, ⟨1808375818986974911845, 1808375818986976309523⟩, ⟨338211666228830771597, 338211666228832381662⟩, ⟨63803129056675677745, 63803129056677537224⟩, ⟨12123678055711501319, 12123678055713608115⟩],
  [⟨42572334877469501947061174557, 42572334877469501947061311626⟩, ⟨3788404855381097099125763962, 3788404855381097099126016003⟩, ⟨545955669918336158310941766, 545955669918336158311279224⟩, ⟨91734922031226753971311626, 91734922031226753971779907⟩, ⟨16626548379421568362059600, 16626548379421568362652793⟩, ⟨3154170536462167743330268, 3154170536462167744087678⟩, ⟨616995167598736438813428, 616995167598736439731618⟩, ⟨123384921123742745287657, 123384921123742746406495⟩, ⟨25088810353427419884741, 25088810353427421200924⟩, ⟨5168458874922160461420, 5168458874922162015593⟩, ⟨1075959148626182020255, 1075959148626183810758⟩, ⟨225929415120711783470, 225929415120713851490⟩, ⟨47783758236909864868, 47783758236912208132⟩],
  [⟨45794000336383665689564288099, 45794000336383665689564439633⟩, ⟨4568971640372477104767256903, 4568971640372477104767535377⟩, ⟨735255935396639855073523222, 735255935396639855073897855⟩, ⟨137686752361695915731099360, 137686752361695915731619264⟩, ⟨27791665642023941841012248, 27791665642023941841671113⟩, ⟨5869550697664565073075542, 5869550697664565073917050⟩, ⟨1277996638952541048943360, 1277996638952541049963671⟩, ⟨284440500003209951595856, 284440500003209952839349⟩, ⟨64366632282775378958975, 64366632282775380422027⟩, ⟨14756140783080601548108, 14756140783080603275951⟩, ⟨3418409396886753638474, 3418409396886755629217⟩, ⟨798742932078537466844, 798742932078539766312⟩, ⟨187980368113043977914, 187980368113046583622⟩],
  [⟨49312061052324136873701538867, 49312061052324136873701706426⟩, ⟨5517251734552062745753772819, 5517251734552062745754083753⟩, ⟨991102439573959118149647199, 991102439573959118150066839⟩, ⟨206779235347806305450659582, 206779235347806305451236725⟩, ⟨46467887698148643544320605, 46467887698148643545052308⟩, ⟨10922584256017406676648515, 10922584256017406677583309⟩, ⟨2646411663802165163157360, 2646411663802165164290959⟩, ⟨655362961444184436206590, 655362961444184437588372⟩, ⟨165000652086949621391584, 165000652086949623017579⟩, ⟨42083599447215712015389, 42083599447215713935925⟩, ⟨10845904663905141379488, 10845904663905143592405⟩, ⟨2819294108381381184782, 2819294108381383741061⟩, ⟨738125084792711191475, 738125084792714088397⟩],
  [⟨53159758801987485912923336201, 53159758801987485912923521526⟩, ⟨6670804570905801677005298937, 6670804570905801677005647035⟩, ⟨1337266506192085572002676539, 1337266506192085572003142687⟩, ⟨310755291725495118949067324, 310755291725495118949708568⟩, ⟨77727963410469363489310490, 77727963410469363490123512⟩, ⟨20329560687563266625116296, 20329560687563266626154608⟩, ⟨5479832082300828699497379, 5479832082300828700756691⟩, ⟨1509583643188499680771811, 1509583643188499682307055⟩, ⟨422765686465722038436083, 422765686465722040242903⟩, ⟨119935489557724839007220, 119935489557724841141609⟩, ⟨34380218995900196646211, 34380218995900199105707⟩, ⟨9939897894331269834930, 9939897894331272676236⟩, ⟨2894430595303961669856, 2894430595303964889998⟩],
  [⟨57372264605072402952852094863, 57372264605072402952852299879⟩, ⟨8075202130862143141699274427, 8075202130862143141699663914⟩, ⟨1805913653657544635366611692, 1805913653657544635367128940⟩, ⟨467288744337018524022617342, 467288744337018524023329024⟩, ⟨130060537299237186560974332, 130060537299237186561876999⟩, ⟨37841683745515053435547781, 37841683745515053436702600⟩, ⟨11345329936212242058131909, 11345329936212242059530698⟩, ⟨3475963961224646618804839, 3475963961224646620510359⟩, ⟨1082582680344576842049845, 1082582680344576844057308⟩, ⟨341535210869714617860154, 341535210869714620231843⟩, ⟨108870683871001306636753, 108870683871001309369869⟩, ⟨35001775154374360708157, 35001775154374363865750⟩, ⟨11333669890993884006326, 11333669890993887585146⟩],
  [⟨61753967729099192588642023414, 61753967729099192588642249146⟩, ⟨9694941402739691061428999805, 9694941402739691061429431579⟩, ⟨2405171514446584090110740579, 2405171514446584090111311630⟩, ⟨689183964542486035519171460, 689183964542486035519957690⟩, ⟨212293603888483779520923720, 212293603888483779521920764⟩, ⟨68342239157564165729581517, 68342239157564165730857237⟩, ⟨22667502602718632781983719, 22667502602718632783529343⟩, ⟨7682360994132968906078618, 7682360994132968907963401⟩, ⟨2646618091035869972574276, 2646618091035869974792984⟩, ⟨923552357237862437259256, 923552357237862439880776⟩, ⟨325628415710731020819154, 325628415710731023840352⟩, ⟨115792124876595914498928, 115792124876595917989530⟩, ⟨41469740474446117901210, 41469740474446121857674⟩],
  [⟨66089995644381636506356442433, 66089995644381636506356688879⟩, ⟨11459140220111338228542257810, 11459140220111338228542730749⟩, ⟨3123470911114671110584266871, 3123470911114671110584892272⟩, ⟨981845326742188451902862474, 981845326742188451903724138⟩, ⟨331617200854493206897053553, 331617200854493206898144981⟩, ⟨117026349939003600235598494, 117026349939003600236995113⟩, ⟨42544316169975500342130081, 42544316169975500343822538⟩, ⟨15803245336558224642865361, 15803245336558224644929404⟩, ⟨5966748302356789089020760, 5966748302356789091450708⟩, ⟨2281866135417952016758451, 2281866135417952019629802⟩, ⟨881706841602125066458394, 881706841602125069767674⟩, ⟨343595671762560374224508, 343595671762560378048118⟩, ⟨134853372073947379291854, 134853372073947383625957⟩],
  [⟨70387683485993978078449444173, 70387683485993978078449711332⟩, ⟨13367651317802916909782820019, 13367651317802916909783337044⟩, ⟨3971495548276758903820440800, 3971495548276758903821121671⟩, ⟨1358875215882798397424793002, 1358875215882798397425729617⟩, ⟨499341512361030229007572370, 499341512361030229008758381⟩, ⟨191682983763851596875648530, 191682983763851596877166052⟩, ⟨75794342251951117550958028, 75794342251951117552797321⟩, ⟨30620428801641080060097355, 30620428801641080062340661⟩, ⟨12573502141461045631612231, 12573502141461045634253418⟩, ⟨5229394203985213976780281, 5229394203985213979901462⟩, ⟨2197457300948380373994091, 2197457300948380377591451⟩, ⟨931265126634620370641073, 931265126634620374797690⟩, ⟨397477617204472165383599, 397477617204472170095345⟩],
  [⟨74107205884164511585100366990, 74107205884164511585100652239⟩, ⟨15148949835432421587234133311, 15148949835432421587234687725⟩, ⟨4824894650181363671373334700, 4824894650181363671374063594⟩, ⟨1767884739187771180626342750, 1767884739187771180627344672⟩, ⟨695442672931966789242169892, 695442672931966789243438622⟩, ⟨285740190958311302538317082, 285740190958311302539940066⟩, ⟨120924698152891541462814386, 120924698152891541464781741⟩, ⟨52282985893345862434532182, 52282985893345862436931814⟩, ⟨22975443751278495210629577, 22975443751278495213454968⟩, ⟨10226081920735696427479199, 10226081920735696430818230⟩, ⟨4598569280200808298429635, 4598569280200808302278183⟩, ⟨2085526783428708451302282, 2085526783428708455749257⟩, ⟨952559358995710824602220, 952559358995710829643226⟩]
]

def checkMpCommon30Step (i : ℕ) : Bool :=
  let blk := margPrefCommonBlocks.getD i (0, 0)
  let N₀ := blk.1
  let N₁ := blk.2
  let W := N₁ - N₀
  let row0 := mpCommonEnds30.getD i []
  let row1 := mpCommonEnds30.getD (i + 1) []
  decide (N₀ < N₁ ∧ N₁ ≤ 46580 ∧ row0.length = 13 ∧ row1.length = 13) &&
  (List.range 13).all (fun q =>
    let step := margLtCStep30 (row0.getD q (IBox30.ofInt 0)) N₀ W q
    let tgt := row1.getD q (IBox30.ofInt 0)
    decide (tgt.lo ≤ step.lo ∧ step.hi ≤ tgt.hi))

lemma mpCommonEnds30_zero :
    mpCommonEnds30.getD 0 [] = List.replicate 13 (IBox30.ofInt 0) := by decide +kernel

lemma mpCommon30_ok_0_4 : (List.range 4).all (fun j => checkMpCommon30Step (0 + j)) = true := by decide +kernel
lemma mpCommon30_ok_4_8 : (List.range 4).all (fun j => checkMpCommon30Step (4 + j)) = true := by decide +kernel
lemma mpCommon30_ok_8_12 : (List.range 4).all (fun j => checkMpCommon30Step (8 + j)) = true := by decide +kernel
lemma mpCommon30_ok_12_16 : (List.range 4).all (fun j => checkMpCommon30Step (12 + j)) = true := by decide +kernel
lemma mpCommon30_ok_16_20 : (List.range 4).all (fun j => checkMpCommon30Step (16 + j)) = true := by decide +kernel
lemma mpCommon30_ok_20_24 : (List.range 4).all (fun j => checkMpCommon30Step (20 + j)) = true := by decide +kernel
lemma mpCommon30_ok_24_28 : (List.range 4).all (fun j => checkMpCommon30Step (24 + j)) = true := by decide +kernel
lemma mpCommon30_ok_28_32 : (List.range 4).all (fun j => checkMpCommon30Step (28 + j)) = true := by decide +kernel
lemma mpCommon30_ok_32_36 : (List.range 4).all (fun j => checkMpCommon30Step (32 + j)) = true := by decide +kernel
lemma mpCommon30_ok_36_40 : (List.range 4).all (fun j => checkMpCommon30Step (36 + j)) = true := by decide +kernel
lemma mpCommon30_ok_40_44 : (List.range 4).all (fun j => checkMpCommon30Step (40 + j)) = true := by decide +kernel

lemma checkMpCommon30Step_all {i : ℕ} (hi : i < 44) : checkMpCommon30Step i = true := by
  have h : ∀ k < 4, ∀ base, (List.range 4).all (fun j => checkMpCommon30Step (base + j)) = true →
      checkMpCommon30Step (base + k) = true := by
    intro k hk base hall
    rw [List.all_eq_true] at hall
    exact hall k (List.mem_range.mpr hk)
  interval_cases i
  · exact h 0 (by omega) 0 mpCommon30_ok_0_4
  · exact h 1 (by omega) 0 mpCommon30_ok_0_4
  · exact h 2 (by omega) 0 mpCommon30_ok_0_4
  · exact h 3 (by omega) 0 mpCommon30_ok_0_4
  · exact h 0 (by omega) 4 mpCommon30_ok_4_8
  · exact h 1 (by omega) 4 mpCommon30_ok_4_8
  · exact h 2 (by omega) 4 mpCommon30_ok_4_8
  · exact h 3 (by omega) 4 mpCommon30_ok_4_8
  · exact h 0 (by omega) 8 mpCommon30_ok_8_12
  · exact h 1 (by omega) 8 mpCommon30_ok_8_12
  · exact h 2 (by omega) 8 mpCommon30_ok_8_12
  · exact h 3 (by omega) 8 mpCommon30_ok_8_12
  · exact h 0 (by omega) 12 mpCommon30_ok_12_16
  · exact h 1 (by omega) 12 mpCommon30_ok_12_16
  · exact h 2 (by omega) 12 mpCommon30_ok_12_16
  · exact h 3 (by omega) 12 mpCommon30_ok_12_16
  · exact h 0 (by omega) 16 mpCommon30_ok_16_20
  · exact h 1 (by omega) 16 mpCommon30_ok_16_20
  · exact h 2 (by omega) 16 mpCommon30_ok_16_20
  · exact h 3 (by omega) 16 mpCommon30_ok_16_20
  · exact h 0 (by omega) 20 mpCommon30_ok_20_24
  · exact h 1 (by omega) 20 mpCommon30_ok_20_24
  · exact h 2 (by omega) 20 mpCommon30_ok_20_24
  · exact h 3 (by omega) 20 mpCommon30_ok_20_24
  · exact h 0 (by omega) 24 mpCommon30_ok_24_28
  · exact h 1 (by omega) 24 mpCommon30_ok_24_28
  · exact h 2 (by omega) 24 mpCommon30_ok_24_28
  · exact h 3 (by omega) 24 mpCommon30_ok_24_28
  · exact h 0 (by omega) 28 mpCommon30_ok_28_32
  · exact h 1 (by omega) 28 mpCommon30_ok_28_32
  · exact h 2 (by omega) 28 mpCommon30_ok_28_32
  · exact h 3 (by omega) 28 mpCommon30_ok_28_32
  · exact h 0 (by omega) 32 mpCommon30_ok_32_36
  · exact h 1 (by omega) 32 mpCommon30_ok_32_36
  · exact h 2 (by omega) 32 mpCommon30_ok_32_36
  · exact h 3 (by omega) 32 mpCommon30_ok_32_36
  · exact h 0 (by omega) 36 mpCommon30_ok_36_40
  · exact h 1 (by omega) 36 mpCommon30_ok_36_40
  · exact h 2 (by omega) 36 mpCommon30_ok_36_40
  · exact h 3 (by omega) 36 mpCommon30_ok_36_40
  · exact h 0 (by omega) 40 mpCommon30_ok_40_44
  · exact h 1 (by omega) 40 mpCommon30_ok_40_44
  · exact h 2 (by omega) 40 mpCommon30_ok_40_44
  · exact h 3 (by omega) 40 mpCommon30_ok_40_44

end PrimeGap186
