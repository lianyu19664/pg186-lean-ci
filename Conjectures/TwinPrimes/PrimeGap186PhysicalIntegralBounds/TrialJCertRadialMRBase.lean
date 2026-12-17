import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertRadialPoly

open scoped BigOperators
open Real

namespace PrimeGap186

section TrialJCertRadialMR

/-!
# Fast Midpoint-Radius (MR30) Radial Kernel Polynomial Builder

Replaces degree-26 `IBox30` Horner affine composition (`p30ComposeAffine`) and
degree-26 `IBox30` shell kernel polynomial multiplication (`shellKernelPolyBox30`)
with hoisted midpoint-radius dot products at scale `iScale30 = 10^30`, truncating
directly to degree `L` with a rigorous triangle-inequality tail bound.
-/

lemma iScale30Nat_pos : 0 < iScale30Nat := by decide

lemma iScale30Nat_cast_int : ((iScale30Nat : ℕ) : ℤ) = iScale30 := by decide

lemma iScale30_real_pos : (0 : ℝ) < (iScale30 : ℝ) := by
  exact_mod_cast iScale30_pos

private lemma fdivNat_le_real_mr (a : ℤ) {d : ℕ} (hd : 0 < d) :
    ((fdivNat a d : ℤ) : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  rw [fdivNat_eq_ediv a hd]
  have hdr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hdr]
  have h1 : (a / (d : ℤ)) * (d : ℤ) ≤ a := Int.ediv_mul_le a (by omega)
  exact_mod_cast h1

private lemma real_le_fdivNat_add_one_mr (a : ℤ) {d : ℕ} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ ((fdivNat a d : ℤ) : ℝ) + 1 := by
  rw [fdivNat_eq_ediv a hd]
  have hdr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hdr]
  have hmod := Int.mul_ediv_add_emod a (d : ℤ)
  have hlt : a % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos a (by omega)
  have h1 : a ≤ ((a / (d : ℤ)) + 1) * (d : ℤ) := by nlinarith
  have h2 : (a : ℝ) ≤ (((a / (d : ℤ)) + 1 : ℤ) : ℝ) * (d : ℝ) := by exact_mod_cast h1
  push_cast at h2; linarith

private lemma real_le_cdivNat_mr (a : ℤ) {d : ℕ} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ ((cdivNat a d : ℤ) : ℝ) := by
  rw [cdivNat_eq_intDivCeil a hd]
  have h := le_intDivCeil a (by omega : (0 : ℤ) < (d : ℤ))
  simpa using h

lemma cdivNat_nonneg_mr {a : ℤ} (ha : 0 ≤ a) {d : ℕ} (hd : 0 < d) :
    0 ≤ cdivNat a d := by
  have h1 : (0 : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
    have ha' : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    exact div_nonneg ha' hd'.le
  have h2 : (0 : ℝ) ≤ ((cdivNat a d : ℤ) : ℝ) := h1.trans (real_le_cdivNat_mr a hd)
  exact_mod_cast h2

/-! ### Fast Pascal Table (`O(N^2)` in Kernel) -/

def pascalStepMR : List ℕ → List ℕ
  | [] => [1]
  | a :: t => a :: (List.zipWith (· + ·) (a :: t) (t ++ [0]))

def pascalRowMR : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => pascalStepMR (pascalRowMR n)

private lemma pascalRowMR_len : ∀ n, (pascalRowMR n).length = n + 1
  | 0 => rfl
  | n + 1 => by
      simp only [pascalRowMR, pascalStepMR]
      cases hr : pascalRowMR n with
      | nil => have := pascalRowMR_len n; rw [hr] at this; simp at this
      | cons a t =>
          have hlen := pascalRowMR_len n
          rw [hr] at hlen
          simp only [List.length_cons] at hlen
          simp only [List.length_cons, List.length_zipWith, List.length_append, List.length_singleton]
          omega

lemma pascalRowMR_getD : ∀ n k, (pascalRowMR n).getD k 0 = Nat.choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by simp [pascalRowMR, Nat.choose]
  | n + 1, k => by
      simp only [pascalRowMR, pascalStepMR]
      cases hr : pascalRowMR n with
      | nil => have := pascalRowMR_len n; rw [hr] at this; simp at this
      | cons a t =>
          have hlen : t.length = n := by
            have := pascalRowMR_len n; rw [hr] at this; simpa using this
          cases k with
          | zero =>
              have h0 := pascalRowMR_getD n 0
              rw [hr] at h0
              simpa [Nat.choose_zero_right] using h0
          | succ k =>
              simp only [List.getD_cons_succ]
              by_cases hk : k < n + 1
              · have hzl : (List.zipWith (· + ·) (a :: t) (t ++ [0])).length = n + 1 := by
                  simp [hlen]
                rw [List.getD_eq_getElem _ _ (by omega : k < (List.zipWith (· + ·) (a :: t) (t ++ [0])).length)]
                rw [List.getElem_zipWith]
                have h1 : (a :: t)[k]'(by simp [hlen]; omega) = Nat.choose n k := by
                  have := pascalRowMR_getD n k
                  rw [hr, List.getD_eq_getElem _ _ (by simp [hlen]; omega)] at this
                  exact this
                have h2 : (t ++ [0])[k]'(by simp [hlen]; omega) = Nat.choose n (k + 1) := by
                  by_cases hk2 : k < n
                  · rw [List.getElem_append_left (by omega)]
                    have := pascalRowMR_getD n (k + 1)
                    rw [hr, List.getD_cons_succ, List.getD_eq_getElem _ _ (by omega : k < t.length)] at this
                    exact this
                  · have hkeq : k = n := by omega
                    rw [List.getElem_append_right (by omega)]
                    simp [hkeq, hlen, Nat.choose_eq_zero_of_lt (by omega : n < n + 1)]
                rw [h1, h2, Nat.choose_succ_succ]
              · have hzl : (List.zipWith (· + ·) (a :: t) (t ++ [0])).length = n + 1 := by
                  simp [hlen]
                rw [List.getD_eq_default _ _ (by omega)]
                exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def pascalTableMRAux : ℕ → List ℕ → List (List ℕ)
  | 0, _ => []
  | m + 1, row => row :: pascalTableMRAux m (pascalStepMR row)

private lemma pascalTableMRAux_getD : ∀ m n row, n < m →
    (pascalTableMRAux m row).getD n [] = (pascalStepMR^[n]) row
  | 0, _, _, h => by omega
  | m + 1, 0, row, _ => rfl
  | m + 1, n + 1, row, h => by
      simp only [pascalTableMRAux, List.getD_cons_succ, Function.iterate_succ_apply]
      exact pascalTableMRAux_getD m n (pascalStepMR row) (by omega)

private lemma pascalStepMR_iter (n : ℕ) : (pascalStepMR^[n]) [1] = pascalRowMR n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

def pascalTableMR (N : ℕ) : List (List ℕ) := pascalTableMRAux (N + 1) [1]

lemma pascalTableMR_getD {N n k : ℕ} (hn : n ≤ N) :
    ((pascalTableMR N).getD n []).getD k 0 = Nat.choose n k := by
  unfold pascalTableMR
  rw [pascalTableMRAux_getD (N + 1) n [1] (by omega), pascalStepMR_iter, pascalRowMR_getD]

/-! ### Midpoint-Radius Arithmetic at Scale `iScale30` -/

def mr30Mem (p : ℤ × ℤ) (x : ℝ) : Prop :=
  0 ≤ p.2 ∧ |x - (p.1 : ℝ) / (iScale30 : ℝ)| ≤ (p.2 : ℝ) / (iScale30 : ℝ)

def mr30Zero : ℤ × ℤ := (0, 0)
def mr30One : ℤ × ℤ := (iScale30, 0)
def mr30Abs (a : ℤ) : ℤ := if intLeB 0 a then a else -a
def mr30AbsHi (p : ℤ × ℤ) : ℤ := mr30Abs p.1 + p.2

private lemma mr30Abs_eq (a : ℤ) : ((mr30Abs a : ℤ) : ℝ) = |(a : ℝ)| := by
  unfold mr30Abs
  by_cases h : 0 ≤ a
  · have hb : intLeB 0 a = true := (intLeB_eq_true_iff 0 a).mpr h
    simp only [hb, ↓reduceIte]
    exact (abs_of_nonneg (by exact_mod_cast h)).symm
  · have hb : intLeB 0 a = false := by
      cases hc : intLeB 0 a
      · rfl
      · exact (h ((intLeB_eq_true_iff 0 a).mp hc)).elim
    simp only [hb, Bool.false_eq_true, ↓reduceIte, Int.cast_neg]
    exact (abs_of_neg (by exact_mod_cast (show a < 0 by omega))).symm

private lemma mr30Abs_nonneg (a : ℤ) : 0 ≤ mr30Abs a := by
  have h : (0 : ℝ) ≤ ((mr30Abs a : ℤ) : ℝ) := by rw [mr30Abs_eq]; exact abs_nonneg _
  exact_mod_cast h

lemma mr30Mem_zero : mr30Mem mr30Zero 0 := by
  simp [mr30Mem, mr30Zero]

lemma mr30Mem_one : mr30Mem mr30One 1 := by
  refine ⟨le_rfl, ?_⟩
  have hs : (iScale30 : ℝ) ≠ 0 := iScale30_real_pos.ne'
  simp [mr30One, div_self hs]

lemma mr30AbsHi_ge {p : ℤ × ℤ} {x : ℝ} (hp : mr30Mem p x) :
    |x| ≤ (mr30AbsHi p : ℝ) / (iScale30 : ℝ) := by
  have hs := iScale30_real_pos
  have h1 : |x| ≤ |x - (p.1 : ℝ) / (iScale30 : ℝ)| + |(p.1 : ℝ) / (iScale30 : ℝ)| := by
    have := abs_add_le (x - (p.1 : ℝ) / (iScale30 : ℝ)) ((p.1 : ℝ) / (iScale30 : ℝ))
    simpa [sub_add_cancel] using this
  have h2 : |(p.1 : ℝ) / (iScale30 : ℝ)| = ((mr30Abs p.1 : ℤ) : ℝ) / (iScale30 : ℝ) := by
    rw [abs_div, abs_of_pos hs, mr30Abs_eq]
  calc |x| ≤ (p.2 : ℝ) / (iScale30 : ℝ) + ((mr30Abs p.1 : ℤ) : ℝ) / (iScale30 : ℝ) := by
        linarith [hp.2, h1, h2]
    _ = (mr30AbsHi p : ℝ) / (iScale30 : ℝ) := by
        unfold mr30AbsHi; push_cast; ring

lemma mr30AbsHi_nonneg {p : ℤ × ℤ} (hr : 0 ≤ p.2) : 0 ≤ mr30AbsHi p := by
  unfold mr30AbsHi; have := mr30Abs_nonneg p.1; omega

def ibox30ToMR (b : IBox30) : ℤ × ℤ :=
  (fdivNat (b.lo + b.hi) 2, cdivNat (b.hi - b.lo + 1) 2)

lemma ibox30ToMR_mem {b : IBox30} {x : ℝ} (hb : b.mem x) : mr30Mem (ibox30ToMR b) x := by
  unfold IBox30.mem at hb
  unfold mr30Mem ibox30ToMR
  have hs := iScale30_real_pos
  have hlo : (b.lo : ℝ) ≤ x * (iScale30 : ℝ) := (div_le_iff₀ hs).mp hb.1
  have hhi : x * (iScale30 : ℝ) ≤ (b.hi : ℝ) := (le_div_iff₀ hs).mp hb.2
  have hle : b.lo ≤ b.hi := by
    have : (b.lo : ℝ) ≤ (b.hi : ℝ) := hlo.trans hhi
    exact_mod_cast this
  have hr_nn : 0 ≤ cdivNat (b.hi - b.lo + 1) 2 := cdivNat_nonneg_mr (by omega) (by decide)
  dsimp only
  refine ⟨hr_nn, ?_⟩
  have hm_eq : fdivNat (b.lo + b.hi) 2 = (b.lo + b.hi) / (2 : ℤ) :=
    fdivNat_eq_ediv (b.lo + b.hi) (by decide : 0 < 2)
  have hmod_nn : 0 ≤ (b.lo + b.hi) % (2 : ℤ) := Int.emod_nonneg (b.lo + b.hi) (by decide)
  have hmod_lt : (b.lo + b.hi) % (2 : ℤ) < 2 := Int.emod_lt_of_pos (b.lo + b.hi) (by decide)
  have hdiv_eq : (2 : ℤ) * ((b.lo + b.hi) / 2) + (b.lo + b.hi) % 2 = b.lo + b.hi :=
    Int.mul_ediv_add_emod (b.lo + b.hi) 2
  have hr_ge_r := real_le_cdivNat_mr (b.hi - b.lo + 1) (by decide : 0 < 2)
  have hr_ge_z : b.hi - b.lo + 1 ≤ 2 * cdivNat (b.hi - b.lo + 1) 2 := by
    have h1 : ((b.hi - b.lo + 1 : ℤ) : ℝ) ≤ (2 : ℝ) * ((cdivNat (b.hi - b.lo + 1) 2 : ℤ) : ℝ) := by
      have h2 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (2 : ℝ))).mp (by simpa using hr_ge_r)
      linarith
    exact_mod_cast h1
  have hlo_z : fdivNat (b.lo + b.hi) 2 - cdivNat (b.hi - b.lo + 1) 2 ≤ b.lo := by omega
  have hhi_z : b.hi ≤ fdivNat (b.lo + b.hi) 2 + cdivNat (b.hi - b.lo + 1) 2 := by omega
  have hlo_r : ((fdivNat (b.lo + b.hi) 2 : ℤ) : ℝ) - ((cdivNat (b.hi - b.lo + 1) 2 : ℤ) : ℝ) ≤ (b.lo : ℝ) := by
    exact_mod_cast hlo_z
  have hhi_r : (b.hi : ℝ) ≤ ((fdivNat (b.lo + b.hi) 2 : ℤ) : ℝ) + ((cdivNat (b.hi - b.lo + 1) 2 : ℤ) : ℝ) := by
    exact_mod_cast hhi_z
  rw [abs_le]
  constructor
  · have h1 : (((fdivNat (b.lo + b.hi) 2 : ℤ) : ℝ) - ((cdivNat (b.hi - b.lo + 1) 2 : ℤ) : ℝ)) / (iScale30 : ℝ) ≤
        (b.lo : ℝ) / (iScale30 : ℝ) := div_le_div_of_nonneg_right hlo_r hs.le
    have h2 : (((fdivNat (b.lo + b.hi) 2 : ℤ) : ℝ) - ((cdivNat (b.hi - b.lo + 1) 2 : ℤ) : ℝ)) / (iScale30 : ℝ) =
        ((fdivNat (b.lo + b.hi) 2 : ℤ) : ℝ) / (iScale30 : ℝ) - ((cdivNat (b.hi - b.lo + 1) 2 : ℤ) : ℝ) / (iScale30 : ℝ) :=
      sub_div _ _ _
    linarith [hb.1]
  · have h1 : (b.hi : ℝ) / (iScale30 : ℝ) ≤
        (((fdivNat (b.lo + b.hi) 2 : ℤ) : ℝ) + ((cdivNat (b.hi - b.lo + 1) 2 : ℤ) : ℝ)) / (iScale30 : ℝ) :=
      div_le_div_of_nonneg_right hhi_r hs.le
    have h2 : (((fdivNat (b.lo + b.hi) 2 : ℤ) : ℝ) + ((cdivNat (b.hi - b.lo + 1) 2 : ℤ) : ℝ)) / (iScale30 : ℝ) =
        ((fdivNat (b.lo + b.hi) 2 : ℤ) : ℝ) / (iScale30 : ℝ) + ((cdivNat (b.hi - b.lo + 1) 2 : ℤ) : ℝ) / (iScale30 : ℝ) :=
      add_div _ _ _
    linarith [hb.2]

def mr30ToIBox (p : ℤ × ℤ) : IBox :=
  ⟨fdivNat (p.1 - p.2) 1000000000000, cdivNat (p.1 + p.2) 1000000000000⟩

lemma mr30ToIBox_mem {p : ℤ × ℤ} {x : ℝ} (hp : mr30Mem p x) : (mr30ToIBox p).mem x := by
  have hs30 := iScale30_real_pos
  have hs18 := iScale_pos
  have h12 : (0 : ℝ) < (1000000000000 : ℝ) := by norm_num
  have hscale : (iScale30 : ℝ) = (iScale : ℝ) * (1000000000000 : ℝ) := by
    unfold iScale30 iScale; norm_num
  have habs := abs_le.mp hp.2
  unfold IBox.mem mr30ToIBox
  constructor
  · have hf := fdivNat_le_real_mr (p.1 - p.2) (by decide : 0 < 1000000000000)
    have hlo : (((p.1 - p.2 : ℤ) : ℝ)) / (iScale30 : ℝ) ≤ x := by
      push_cast; rw [sub_div]; linarith [habs.1]
    have hdiv : ((fdivNat (p.1 - p.2) 1000000000000 : ℤ) : ℝ) / (iScale : ℝ) ≤
        (((p.1 - p.2 : ℤ) : ℝ)) / (iScale30 : ℝ) := by
      rw [hscale, ← div_div, div_right_comm]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hf) hs18.le
    exact hdiv.trans hlo
  · have hc := real_le_cdivNat_mr (p.1 + p.2) (by decide : 0 < 1000000000000)
    have hhi : x ≤ (((p.1 + p.2 : ℤ) : ℝ)) / (iScale30 : ℝ) := by
      push_cast; rw [add_div]; linarith [habs.2]
    have hdiv : (((p.1 + p.2 : ℤ) : ℝ)) / (iScale30 : ℝ) ≤
        ((cdivNat (p.1 + p.2) 1000000000000 : ℤ) : ℝ) / (iScale : ℝ) := by
      rw [hscale, ← div_div, div_right_comm]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hc) hs18.le
    exact hhi.trans hdiv

def mr30Add (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 + b.1, a.2 + b.2)
def mr30Sub (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 - b.1, a.2 + b.2)
def mr30ScaleNat (c : ℕ) (a : ℤ × ℤ) : ℤ × ℤ := ((c : ℤ) * a.1, (c : ℤ) * a.2)

lemma mr30Add_mem {a b : ℤ × ℤ} {x y : ℝ} (ha : mr30Mem a x) (hb : mr30Mem b y) :
    mr30Mem (mr30Add a b) (x + y) := by
  unfold mr30Add mr30Mem
  dsimp only
  refine ⟨by have := ha.1; have := hb.1; omega, ?_⟩
  have h1 : (x + y) - ((a.1 + b.1 : ℤ) : ℝ) / (iScale30 : ℝ) =
      (x - (a.1 : ℝ) / (iScale30 : ℝ)) + (y - (b.1 : ℝ) / (iScale30 : ℝ)) := by
    push_cast; ring
  rw [h1]
  have h2 := abs_add_le (x - (a.1 : ℝ) / (iScale30 : ℝ)) (y - (b.1 : ℝ) / (iScale30 : ℝ))
  have h3 : ((a.2 + b.2 : ℤ) : ℝ) / (iScale30 : ℝ) =
      (a.2 : ℝ) / (iScale30 : ℝ) + (b.2 : ℝ) / (iScale30 : ℝ) := by push_cast; ring
  rw [h3]; linarith [ha.2, hb.2]

lemma mr30Sub_mem {a b : ℤ × ℤ} {x y : ℝ} (ha : mr30Mem a x) (hb : mr30Mem b y) :
    mr30Mem (mr30Sub a b) (x - y) := by
  unfold mr30Sub mr30Mem
  dsimp only
  refine ⟨by have := ha.1; have := hb.1; omega, ?_⟩
  have h1 : (x - y) - ((a.1 - b.1 : ℤ) : ℝ) / (iScale30 : ℝ) =
      (x - (a.1 : ℝ) / (iScale30 : ℝ)) - (y - (b.1 : ℝ) / (iScale30 : ℝ)) := by
    push_cast; ring
  rw [h1]
  have h2 := abs_sub (x - (a.1 : ℝ) / (iScale30 : ℝ)) (y - (b.1 : ℝ) / (iScale30 : ℝ))
  have h3 : ((a.2 + b.2 : ℤ) : ℝ) / (iScale30 : ℝ) =
      (a.2 : ℝ) / (iScale30 : ℝ) + (b.2 : ℝ) / (iScale30 : ℝ) := by push_cast; ring
  rw [h3]; linarith [ha.2, hb.2]

lemma mr30ScaleNat_mem (c : ℕ) {a : ℤ × ℤ} {x : ℝ} (ha : mr30Mem a x) :
    mr30Mem (mr30ScaleNat c a) ((c : ℝ) * x) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg c) ha.1, ?_⟩
  unfold mr30ScaleNat
  have h1 : (c : ℝ) * x - (((c : ℤ) * a.1 : ℤ) : ℝ) / (iScale30 : ℝ) =
      (c : ℝ) * (x - (a.1 : ℝ) / (iScale30 : ℝ)) := by push_cast; ring
  rw [h1, abs_mul, abs_of_nonneg (Nat.cast_nonneg c)]
  have h2 : (((c : ℤ) * a.2 : ℤ) : ℝ) / (iScale30 : ℝ) =
      (c : ℝ) * ((a.2 : ℝ) / (iScale30 : ℝ)) := by push_cast; ring
  rw [h2]
  exact mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg c)

def mr30Mul (a b : ℤ × ℤ) : ℤ × ℤ :=
  (fdivNat (a.1 * b.1) iScale30Nat,
   cdivNat (mr30Abs a.1 * b.2 + mr30Abs b.1 * a.2 + a.2 * b.2) iScale30Nat + 1)

private lemma mr30_prod_err {a b : ℤ × ℤ} {x y : ℝ} (ha : mr30Mem a x) (hb : mr30Mem b y) :
    |x * y - ((a.1 * b.1 : ℤ) : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ))| ≤
      ((mr30Abs a.1 * b.2 + mr30Abs b.1 * a.2 + a.2 * b.2 : ℤ) : ℝ) /
        ((iScale30 : ℝ) * (iScale30 : ℝ)) := by
  have hs := iScale30_real_pos
  set dx := x - (a.1 : ℝ) / (iScale30 : ℝ)
  set dy := y - (b.1 : ℝ) / (iScale30 : ℝ)
  have hrew : x * y - ((a.1 * b.1 : ℤ) : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ)) =
      ((a.1 : ℝ) / (iScale30 : ℝ)) * dy + ((b.1 : ℝ) / (iScale30 : ℝ)) * dx + dx * dy := by
    dsimp [dx, dy]; push_cast; ring
  rw [hrew]
  have h1 := abs_add_le (((a.1 : ℝ) / (iScale30 : ℝ)) * dy + ((b.1 : ℝ) / (iScale30 : ℝ)) * dx) (dx * dy)
  have h2 := abs_add_le (((a.1 : ℝ) / (iScale30 : ℝ)) * dy) (((b.1 : ℝ) / (iScale30 : ℝ)) * dx)
  have ha1 : |((a.1 : ℝ) / (iScale30 : ℝ)) * dy| ≤
      ((mr30Abs a.1 : ℤ) : ℝ) / (iScale30 : ℝ) * ((b.2 : ℝ) / (iScale30 : ℝ)) := by
    rw [abs_mul, abs_div, abs_of_pos hs, ← mr30Abs_eq]
    exact mul_le_mul_of_nonneg_left hb.2 (div_nonneg (by exact_mod_cast mr30Abs_nonneg a.1) hs.le)
  have hb1 : |((b.1 : ℝ) / (iScale30 : ℝ)) * dx| ≤
      ((mr30Abs b.1 : ℤ) : ℝ) / (iScale30 : ℝ) * ((a.2 : ℝ) / (iScale30 : ℝ)) := by
    rw [abs_mul, abs_div, abs_of_pos hs, ← mr30Abs_eq]
    exact mul_le_mul_of_nonneg_left ha.2 (div_nonneg (by exact_mod_cast mr30Abs_nonneg b.1) hs.le)
  have hab : |dx * dy| ≤ ((a.2 : ℝ) / (iScale30 : ℝ)) * ((b.2 : ℝ) / (iScale30 : ℝ)) := by
    rw [abs_mul]
    exact mul_le_mul ha.2 hb.2 (abs_nonneg _) (div_nonneg (by exact_mod_cast ha.1) hs.le)
  calc |((a.1 : ℝ) / (iScale30 : ℝ)) * dy + ((b.1 : ℝ) / (iScale30 : ℝ)) * dx + dx * dy|
      ≤ ((mr30Abs a.1 : ℤ) : ℝ) / (iScale30 : ℝ) * ((b.2 : ℝ) / (iScale30 : ℝ)) +
        ((mr30Abs b.1 : ℤ) : ℝ) / (iScale30 : ℝ) * ((a.2 : ℝ) / (iScale30 : ℝ)) +
        ((a.2 : ℝ) / (iScale30 : ℝ)) * ((b.2 : ℝ) / (iScale30 : ℝ)) := by linarith
    _ = ((mr30Abs a.1 * b.2 + mr30Abs b.1 * a.2 + a.2 * b.2 : ℤ) : ℝ) /
          ((iScale30 : ℝ) * (iScale30 : ℝ)) := by push_cast; ring

private lemma mr30_scale_round {val err : ℤ} {x : ℝ} (herr : 0 ≤ err)
    (hx : |x - (val : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ))| ≤
      (err : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ))) :
    mr30Mem (fdivNat val iScale30Nat, cdivNat err iScale30Nat + 1) x := by
  have hs := iScale30_real_pos
  have hc_nn : 0 ≤ cdivNat err iScale30Nat := cdivNat_nonneg_mr herr iScale30Nat_pos
  refine ⟨by omega, ?_⟩
  have hf_lo := fdivNat_le_real_mr val iScale30Nat_pos
  have hf_hi := real_le_fdivNat_add_one_mr val iScale30Nat_pos
  have hc_ge := real_le_cdivNat_mr err iScale30Nat_pos
  have hcast : ((iScale30Nat : ℕ) : ℝ) = (iScale30 : ℝ) := by exact_mod_cast iScale30Nat_cast_int
  rw [hcast] at hf_lo hf_hi hc_ge
  have hround : |(val : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ)) -
      ((fdivNat val iScale30Nat : ℤ) : ℝ) / (iScale30 : ℝ)| ≤ 1 / (iScale30 : ℝ) := by
    rw [abs_le]
    constructor
    · have : ((fdivNat val iScale30Nat : ℤ) : ℝ) ≤ (val : ℝ) / (iScale30 : ℝ) := hf_lo
      have hdiv := div_le_div_of_nonneg_right this hs.le
      rw [div_div] at hdiv
      linarith [div_pos (by norm_num : (0 : ℝ) < 1) hs]
    · have : (val : ℝ) / (iScale30 : ℝ) - ((fdivNat val iScale30Nat : ℤ) : ℝ) ≤ 1 := by linarith
      have hdiv := div_le_div_of_nonneg_right this hs.le
      rw [sub_div, div_div] at hdiv
      exact hdiv
  have htri : |x - ((fdivNat val iScale30Nat : ℤ) : ℝ) / (iScale30 : ℝ)| ≤
      |x - (val : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ))| +
      |(val : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ)) -
        ((fdivNat val iScale30Nat : ℤ) : ℝ) / (iScale30 : ℝ)| := by
    have := abs_add_le (x - (val : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ)))
      ((val : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ)) - ((fdivNat val iScale30Nat : ℤ) : ℝ) / (iScale30 : ℝ))
    simpa [sub_add_sub_cancel] using this
  have hceil : (err : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ)) ≤
      ((cdivNat err iScale30Nat : ℤ) : ℝ) / (iScale30 : ℝ) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hc_ge hs.le
  calc |x - ((fdivNat val iScale30Nat : ℤ) : ℝ) / (iScale30 : ℝ)|
      ≤ ((cdivNat err iScale30Nat : ℤ) : ℝ) / (iScale30 : ℝ) + 1 / (iScale30 : ℝ) := by linarith
    _ = ((cdivNat err iScale30Nat + 1 : ℤ) : ℝ) / (iScale30 : ℝ) := by push_cast; ring

lemma mr30Mul_mem {a b : ℤ × ℤ} {x y : ℝ} (ha : mr30Mem a x) (hb : mr30Mem b y) :
    mr30Mem (mr30Mul a b) (x * y) := by
  have herr : 0 ≤ mr30Abs a.1 * b.2 + mr30Abs b.1 * a.2 + a.2 * b.2 := by
    have h1 := mr30Abs_nonneg a.1; have h2 := mr30Abs_nonneg b.1
    have h3 := ha.1; have h4 := hb.1; nlinarith
  exact mr30_scale_round herr (mr30_prod_err ha hb)

def mr30DotAux : List (ℤ × ℤ) → List (ℤ × ℤ) → ℤ → ℤ → ℤ × ℤ
  | [], _, accM, accR => (accM, accR)
  | _, [], accM, accR => (accM, accR)
  | (m1, r1) :: xs, (m2, r2) :: ys, accM, accR =>
      mr30DotAux xs ys (accM + m1 * m2) (accR + mr30Abs m1 * r2 + mr30Abs m2 * r1 + r1 * r2)

def mr30Dot (xs ys : List (ℤ × ℤ)) : ℤ × ℤ :=
  let p := mr30DotAux xs ys 0 0
  (fdivNat p.1 iScale30Nat, cdivNat p.2 iScale30Nat + 1)

private lemma mr30DotAux_shift (xs ys : List (ℤ × ℤ)) (aM aR : ℤ) :
    mr30DotAux xs ys aM aR =
      (aM + (mr30DotAux xs ys 0 0).1, aR + (mr30DotAux xs ys 0 0).2) := by
  induction xs generalizing ys aM aR with
  | nil => simp [mr30DotAux]
  | cons x xs ih =>
      cases ys with
      | nil => simp [mr30DotAux]
      | cons y ys =>
          simp only [mr30DotAux]
          rw [ih ys (aM + x.1 * y.1) (aR + mr30Abs x.1 * y.2 + mr30Abs y.1 * x.2 + x.2 * y.2),
              ih ys (0 + x.1 * y.1) (0 + mr30Abs x.1 * y.2 + mr30Abs y.1 * x.2 + x.2 * y.2)]
          ext <;> dsimp <;> omega

private lemma mr30DotAux_mem : ∀ (xs ys : List (ℤ × ℤ)) (f g : ℕ → ℝ) (n : ℕ),
    n ≤ xs.length → n ≤ ys.length → (n = xs.length ∨ n = ys.length) →
    (∀ i < n, mr30Mem (xs.getD i mr30Zero) (f i) ∧ mr30Mem (ys.getD i mr30Zero) (g i)) →
    0 ≤ (mr30DotAux xs ys 0 0).2 ∧
    |(∑ i ∈ Finset.range n, f i * g i) -
        ((mr30DotAux xs ys 0 0).1 : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ))| ≤
      ((mr30DotAux xs ys 0 0).2 : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ))
  | [], _, _, _, 0, _, _, _, _ => by simp [mr30DotAux]
  | [], _, _, _, n + 1, h1, _, _, _ => by simp at h1
  | _ :: _, [], _, _, 0, _, _, _, _ => by simp [mr30DotAux]
  | _ :: _, [], _, _, n + 1, _, h2, _, _ => by simp at h2
  | x :: xs, y :: ys, f, g, 0, _, _, h3, _ => by simp at h3
  | x :: xs, y :: ys, f, g, n + 1, h1, h2, h3, hmem => by
      simp only [List.length_cons] at h1 h2 h3
      have h0 := hmem 0 (Nat.zero_lt_succ n)
      simp only [List.getD_cons_zero] at h0
      have htail := mr30DotAux_mem xs ys (fun i => f (i + 1)) (fun i => g (i + 1)) n
        (by omega) (by omega) (by omega) (fun i hi => by
          have := hmem (i + 1) (by omega)
          simpa [List.getD_cons_succ] using this)
      have hstep : mr30DotAux (x :: xs) (y :: ys) 0 0 =
          (x.1 * y.1 + (mr30DotAux xs ys 0 0).1,
           mr30Abs x.1 * y.2 + mr30Abs y.1 * x.2 + x.2 * y.2 + (mr30DotAux xs ys 0 0).2) := by
        simp only [mr30DotAux]
        rw [mr30DotAux_shift]
        ext <;> dsimp <;> omega
      rw [hstep]
      have hprod := mr30_prod_err h0.1 h0.2
      have hp_nn : 0 ≤ mr30Abs x.1 * y.2 + mr30Abs y.1 * x.2 + x.2 * y.2 := by
        have := mr30Abs_nonneg x.1; have := mr30Abs_nonneg y.1
        have := h0.1.1; have := h0.2.1; nlinarith
      refine ⟨by omega, ?_⟩
      rw [Finset.sum_range_succ']
      have hrew : (∑ k ∈ Finset.range n, f (k + 1) * g (k + 1)) + f 0 * g 0 -
          ((x.1 * y.1 + (mr30DotAux xs ys 0 0).1 : ℤ) : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ)) =
          (f 0 * g 0 - ((x.1 * y.1 : ℤ) : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ))) +
          ((∑ k ∈ Finset.range n, f (k + 1) * g (k + 1)) -
            ((mr30DotAux xs ys 0 0).1 : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ))) := by
        push_cast; ring
      rw [hrew]
      have htri := abs_add_le (f 0 * g 0 - ((x.1 * y.1 : ℤ) : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ)))
        ((∑ k ∈ Finset.range n, f (k + 1) * g (k + 1)) -
          ((mr30DotAux xs ys 0 0).1 : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ)))
      have hsum : ((mr30Abs x.1 * y.2 + mr30Abs y.1 * x.2 + x.2 * y.2 + (mr30DotAux xs ys 0 0).2 : ℤ) : ℝ) /
          ((iScale30 : ℝ) * (iScale30 : ℝ)) =
          ((mr30Abs x.1 * y.2 + mr30Abs y.1 * x.2 + x.2 * y.2 : ℤ) : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ)) +
          ((mr30DotAux xs ys 0 0).2 : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ)) := by push_cast; ring
      rw [hsum]; linarith [htri, hprod, htail.2]

lemma mr30Dot_mem {xs ys : List (ℤ × ℤ)} {f g : ℕ → ℝ} {n : ℕ}
    (h1 : n ≤ xs.length) (h2 : n ≤ ys.length) (h3 : n = xs.length ∨ n = ys.length)
    (hmem : ∀ i < n, mr30Mem (xs.getD i mr30Zero) (f i) ∧ mr30Mem (ys.getD i mr30Zero) (g i)) :
    mr30Mem (mr30Dot xs ys) (∑ i ∈ Finset.range n, f i * g i) := by
  have h := mr30DotAux_mem xs ys f g n h1 h2 h3 hmem
  exact mr30_scale_round h.1 h.2

/-! ### Exact Integer Linear Combination Divided by `10^10` -/

def mr30IntDot10Aux : List ℤ → List (ℤ × ℤ) → ℤ → ℤ → ℤ × ℤ
  | [], _, accM, accR => (accM, accR)
  | _, [], accM, accR => (accM, accR)
  | c :: cs, (m, r) :: xs, accM, accR =>
      if c == 0 then mr30IntDot10Aux cs xs accM accR
      else mr30IntDot10Aux cs xs (accM + c * m) (accR + mr30Abs c * r)

def mr30IntDot10 (cs : List ℤ) (xs : List (ℤ × ℤ)) : ℤ × ℤ :=
  let p := mr30IntDot10Aux cs xs 0 0
  (fdivNat p.1 10000000000, cdivNat p.2 10000000000 + 1)

private lemma mr30IntDot10Aux_shift (cs : List ℤ) (xs : List (ℤ × ℤ)) (aM aR : ℤ) :
    mr30IntDot10Aux cs xs aM aR =
      (aM + (mr30IntDot10Aux cs xs 0 0).1, aR + (mr30IntDot10Aux cs xs 0 0).2) := by
  induction cs generalizing xs aM aR with
  | nil => simp [mr30IntDot10Aux]
  | cons c cs ih =>
      cases xs with
      | nil => simp [mr30IntDot10Aux]
      | cons x xs =>
          simp only [mr30IntDot10Aux]
          by_cases hc : (c == 0) = true
          · simp only [hc, ↓reduceIte]; exact ih xs aM aR
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            rw [ih xs (aM + c * x.1) (aR + mr30Abs c * x.2),
                ih xs (0 + c * x.1) (0 + mr30Abs c * x.2)]
            ext <;> dsimp <;> omega

private lemma mr30IntDot10Aux_mem : ∀ (cs : List ℤ) (xs : List (ℤ × ℤ)) (f : ℕ → ℝ) (n : ℕ),
    cs.length = n → xs.length = n →
    (∀ i < n, mr30Mem (xs.getD i mr30Zero) (f i)) →
    0 ≤ (mr30IntDot10Aux cs xs 0 0).2 ∧
    |(∑ i ∈ Finset.range n, (cs.getD i 0 : ℝ) * f i) -
        ((mr30IntDot10Aux cs xs 0 0).1 : ℝ) / (iScale30 : ℝ)| ≤
      ((mr30IntDot10Aux cs xs 0 0).2 : ℝ) / (iScale30 : ℝ)
  | [], [], _, 0, _, _, _ => by simp [mr30IntDot10Aux]
  | [], _ :: _, _, _, h1, h2, _ => by simp at h1 h2; omega
  | _ :: _, [], _, _, h1, h2, _ => by simp at h1 h2; omega
  | _ :: _, _ :: _, _, 0, h1, _, _ => by simp at h1
  | c :: cs, x :: xs, f, n + 1, h1, h2, hmem => by
      simp only [List.length_cons] at h1 h2
      have h0 : mr30Mem x (f 0) := by simpa [List.getD_cons_zero] using hmem 0 (Nat.zero_lt_succ n)
      have htail := mr30IntDot10Aux_mem cs xs (fun i => f (i + 1)) n (by omega) (by omega) (fun i hi => by
        simpa [List.getD_cons_succ] using hmem (i + 1) (by omega))
      rw [Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      by_cases hc : c = 0
      · subst hc
        have hb : ((0 : ℤ) == 0) = true := rfl
        simp only [mr30IntDot10Aux, hb, ↓reduceIte, Int.cast_zero, zero_mul, add_zero]
        exact htail
      · have hb : (c == 0) = false := beq_false_of_ne hc
        have hstep : mr30IntDot10Aux (c :: cs) (x :: xs) 0 0 =
            (c * x.1 + (mr30IntDot10Aux cs xs 0 0).1,
             mr30Abs c * x.2 + (mr30IntDot10Aux cs xs 0 0).2) := by
          simp only [mr30IntDot10Aux, hb, Bool.false_eq_true, ↓reduceIte]
          rw [mr30IntDot10Aux_shift]
          ext <;> dsimp <;> omega
        rw [hstep]
        have hc_nn : 0 ≤ mr30Abs c * x.2 := mul_nonneg (mr30Abs_nonneg c) h0.1
        refine ⟨by omega, ?_⟩
        have hrew : (∑ k ∈ Finset.range n, (cs.getD k 0 : ℝ) * f (k + 1)) + (c : ℝ) * f 0 -
            ((c * x.1 + (mr30IntDot10Aux cs xs 0 0).1 : ℤ) : ℝ) / (iScale30 : ℝ) =
            (c : ℝ) * (f 0 - (x.1 : ℝ) / (iScale30 : ℝ)) +
            ((∑ k ∈ Finset.range n, (cs.getD k 0 : ℝ) * f (k + 1)) -
              ((mr30IntDot10Aux cs xs 0 0).1 : ℝ) / (iScale30 : ℝ)) := by
          push_cast; ring
        rw [hrew]
        have htri := abs_add_le ((c : ℝ) * (f 0 - (x.1 : ℝ) / (iScale30 : ℝ)))
          ((∑ k ∈ Finset.range n, (cs.getD k 0 : ℝ) * f (k + 1)) -
            ((mr30IntDot10Aux cs xs 0 0).1 : ℝ) / (iScale30 : ℝ))
        have hterm : |(c : ℝ) * (f 0 - (x.1 : ℝ) / (iScale30 : ℝ))| ≤
            ((mr30Abs c * x.2 : ℤ) : ℝ) / (iScale30 : ℝ) := by
          rw [abs_mul, ← mr30Abs_eq]
          have : ((mr30Abs c * x.2 : ℤ) : ℝ) / (iScale30 : ℝ) =
              ((mr30Abs c : ℤ) : ℝ) * ((x.2 : ℝ) / (iScale30 : ℝ)) := by push_cast; ring
          rw [this]
          exact mul_le_mul_of_nonneg_left h0.2 (by exact_mod_cast mr30Abs_nonneg c)
        have hsum : ((mr30Abs c * x.2 + (mr30IntDot10Aux cs xs 0 0).2 : ℤ) : ℝ) / (iScale30 : ℝ) =
            ((mr30Abs c * x.2 : ℤ) : ℝ) / (iScale30 : ℝ) +
            ((mr30IntDot10Aux cs xs 0 0).2 : ℝ) / (iScale30 : ℝ) := by push_cast; ring
        rw [hsum]; linarith [htri, hterm, htail.2]

lemma mr30IntDot10_mem {cs : List ℤ} {xs : List (ℤ × ℤ)} {f : ℕ → ℝ} {n : ℕ}
    (h1 : cs.length = n) (h2 : xs.length = n)
    (hmem : ∀ i < n, mr30Mem (xs.getD i mr30Zero) (f i)) :
    mr30Mem (mr30IntDot10 cs xs)
      (∑ i ∈ Finset.range n, ((cs.getD i 0 : ℝ) / 10000000000) * f i) := by
  have h := mr30IntDot10Aux_mem cs xs f n h1 h2 hmem
  have hd : (0 : ℕ) < 10000000000 := by decide
  have hdr : (0 : ℝ) < (10000000000 : ℝ) := by norm_num
  have hs := iScale30_real_pos
  have hc_nn : 0 ≤ cdivNat (mr30IntDot10Aux cs xs 0 0).2 10000000000 := cdivNat_nonneg_mr h.1 hd
  unfold mr30IntDot10 mr30Mem
  dsimp only
  refine ⟨by omega, ?_⟩
  have hsum_eq : (∑ i ∈ Finset.range n, ((cs.getD i 0 : ℝ) / 10000000000) * f i) =
      (∑ i ∈ Finset.range n, (cs.getD i 0 : ℝ) * f i) / 10000000000 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum_eq]
  set Ssum := ∑ i ∈ Finset.range n, (cs.getD i 0 : ℝ) * f i
  set p := mr30IntDot10Aux cs xs 0 0
  have hdiv1 : |Ssum / 10000000000 - ((p.1 : ℝ) / 10000000000) / (iScale30 : ℝ)| ≤
      ((p.2 : ℝ) / 10000000000) / (iScale30 : ℝ) := by
    have hrew : Ssum / 10000000000 - ((p.1 : ℝ) / 10000000000) / (iScale30 : ℝ) =
        (Ssum - (p.1 : ℝ) / (iScale30 : ℝ)) / 10000000000 := by ring
    rw [hrew, abs_div, abs_of_pos hdr, div_right_comm]
    exact div_le_div_of_nonneg_right h.2 hdr.le
  have hf_lo := fdivNat_le_real_mr p.1 hd
  have hf_hi := real_le_fdivNat_add_one_mr p.1 hd
  have hc_ge := real_le_cdivNat_mr p.2 hd
  have hcast : ((10000000000 : ℕ) : ℝ) = (10000000000 : ℝ) := by norm_num
  rw [hcast] at hf_lo hf_hi hc_ge
  have hround : |((p.1 : ℝ) / 10000000000) / (iScale30 : ℝ) -
      ((fdivNat p.1 10000000000 : ℤ) : ℝ) / (iScale30 : ℝ)| ≤ 1 / (iScale30 : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hs]
    apply div_le_div_of_nonneg_right _ hs.le
    rw [abs_le]; constructor <;> linarith
  have htri := abs_add_le (Ssum / 10000000000 - ((p.1 : ℝ) / 10000000000) / (iScale30 : ℝ))
    (((p.1 : ℝ) / 10000000000) / (iScale30 : ℝ) - ((fdivNat p.1 10000000000 : ℤ) : ℝ) / (iScale30 : ℝ))
  have hceil : ((p.2 : ℝ) / 10000000000) / (iScale30 : ℝ) ≤
      ((cdivNat p.2 10000000000 : ℤ) : ℝ) / (iScale30 : ℝ) :=
    div_le_div_of_nonneg_right hc_ge hs.le
  have hrhs : ((cdivNat p.2 10000000000 + 1 : ℤ) : ℝ) / (iScale30 : ℝ) =
      ((cdivNat p.2 10000000000 : ℤ) : ℝ) / (iScale30 : ℝ) + 1 / (iScale30 : ℝ) := by
    push_cast; ring
  rw [hrhs]
  have hsimp : Ssum / 10000000000 - ((fdivNat p.1 10000000000 : ℤ) : ℝ) / (iScale30 : ℝ) =
      (Ssum / 10000000000 - ((p.1 : ℝ) / 10000000000) / (iScale30 : ℝ)) +
      (((p.1 : ℝ) / 10000000000) / (iScale30 : ℝ) - ((fdivNat p.1 10000000000 : ℤ) : ℝ) / (iScale30 : ℝ)) := by ring
  rw [hsimp]; linarith

/-! ### List-Level `MR30` Polynomials and `evalPoly` -/

def ListMR30 (ps : List (ℤ × ℤ)) (rs : List ℝ) : Prop :=
  ∃ h : ps.length = rs.length, ∀ i (hi : i < ps.length), mr30Mem (ps[i]'hi) (rs[i]'(h ▸ hi))

lemma evalPoly_eq_sum_mr (rs : List ℝ) (x : ℝ) :
    evalPoly rs x = ∑ k ∈ Finset.range rs.length, (rs.getD k 0) * x ^ k := by
  induction rs with
  | nil => simp [evalPoly]
  | cons a t ih =>
      simp only [evalPoly, List.length_cons, ih]
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
      have hsum : ∑ k ∈ Finset.range t.length, x * (t.getD k 0 * x ^ k) =
          ∑ k ∈ Finset.range t.length, t.getD k 0 * x ^ (k + 1) :=
        Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
      rw [hsum]; ring

lemma ListMR30.getD_mem {ps : List (ℤ × ℤ)} {rs : List ℝ} (h : ListMR30 ps rs)
    {i : ℕ} (hi : i < ps.length) :
    mr30Mem (ps.getD i mr30Zero) (rs.getD i 0) := by
  rcases h with ⟨hlen, hmem⟩
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (hlen ▸ hi)]
  exact hmem i hi

lemma ListMR30.of_polyMem30 {psB : List IBox30} {rs : List ℝ} (h : PolyMem30 psB rs) :
    ListMR30 (psB.map ibox30ToMR) rs := by
  rcases h with ⟨hlen, hmem⟩
  refine ⟨by simpa using hlen, fun i hi => ?_⟩
  have hi' : i < psB.length := by simpa using hi
  rw [List.getElem_map]
  exact ibox30ToMR_mem (hmem i hi')

lemma ListMR30.to_polyMem : ∀ {ps : List (ℤ × ℤ)} {rs : List ℝ}, ListMR30 ps rs →
    PolyMem (ps.map mr30ToIBox) rs
  | [], [], _ => trivial
  | p :: ps, r :: rs, ⟨hlen, hmem⟩ => by
      refine ⟨mr30ToIBox_mem (hmem 0 (by simp)), ListMR30.to_polyMem ⟨by simpa using hlen, fun i hi => ?_⟩⟩
      have h1 := hmem (i + 1) (by simp; omega)
      simpa only [List.getElem_cons_succ] using h1
  | _ :: _, [], ⟨hlen, _⟩ => by simp at hlen
  | [], _ :: _, ⟨hlen, _⟩ => by simp at hlen

def mr30PolyAdd (p q : List (ℤ × ℤ)) : List (ℤ × ℤ) := List.zipWith mr30Add p q
def mr30PolySub (p q : List (ℤ × ℤ)) : List (ℤ × ℤ) := List.zipWith mr30Sub p q

lemma mr30PolyAdd_mem {p q : List (ℤ × ℤ)} {pR qR : List ℝ}
    (hp : ListMR30 p pR) (hq : ListMR30 q qR) (hlen : p.length = q.length) :
    ∃ rR : List ℝ, ListMR30 (mr30PolyAdd p q) rR ∧
      ∀ x, evalPoly rR x = evalPoly pR x + evalPoly qR x := by
  rcases hp with ⟨hpL, hpM⟩
  rcases hq with ⟨hqL, hqM⟩
  refine ⟨List.zipWith (· + ·) pR qR, ?_, fun x => ?_⟩
  · refine ⟨by simp [mr30PolyAdd, hpL, hqL, hlen], fun i hi => ?_⟩
    have hiP : i < p.length := by simp [mr30PolyAdd] at hi; omega
    have hiQ : i < q.length := hlen ▸ hiP
    simp only [mr30PolyAdd, List.getElem_zipWith]
    exact mr30Add_mem (hpM i hiP) (hqM i hiQ)
  · rw [evalPoly_eq_sum_mr, evalPoly_eq_sum_mr, evalPoly_eq_sum_mr]
    have hL1 : (List.zipWith (· + ·) pR qR).length = pR.length := by
      simp [← hpL, ← hqL, hlen]
    have hL2 : qR.length = pR.length := by omega
    rw [hL1, hL2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < pR.length := Finset.mem_range.mp hk
    rw [List.getD_eq_getElem _ _ (by omega : k < (List.zipWith (· + ·) pR qR).length),
        List.getElem_zipWith,
        List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ (by omega : k < qR.length)]
    ring

lemma mr30PolySub_mem {p q : List (ℤ × ℤ)} {pR qR : List ℝ}
    (hp : ListMR30 p pR) (hq : ListMR30 q qR) (hlen : p.length = q.length) :
    ∃ rR : List ℝ, ListMR30 (mr30PolySub p q) rR ∧
      ∀ x, evalPoly rR x = evalPoly pR x - evalPoly qR x := by
  rcases hp with ⟨hpL, hpM⟩
  rcases hq with ⟨hqL, hqM⟩
  refine ⟨List.zipWith (· - ·) pR qR, ?_, fun x => ?_⟩
  · refine ⟨by simp [mr30PolySub, hpL, hqL, hlen], fun i hi => ?_⟩
    have hiP : i < p.length := by simp [mr30PolySub] at hi; omega
    have hiQ : i < q.length := hlen ▸ hiP
    simp only [mr30PolySub, List.getElem_zipWith]
    exact mr30Sub_mem (hpM i hiP) (hqM i hiQ)
  · rw [evalPoly_eq_sum_mr, evalPoly_eq_sum_mr, evalPoly_eq_sum_mr]
    have hL1 : (List.zipWith (· - ·) pR qR).length = pR.length := by
      simp [← hpL, ← hqL, hlen]
    have hL2 : qR.length = pR.length := by omega
    rw [hL1, hL2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < pR.length := Finset.mem_range.mp hk
    rw [List.getD_eq_getElem _ _ (by omega : k < (List.zipWith (· - ·) pR qR).length),
        List.getElem_zipWith,
        List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ (by omega : k < qR.length)]
    ring

/-! ### Hoisted Affine Composition Truncated to Degree `L` -/

def mr30PowTableAux (a : ℤ × ℤ) : ℕ → ℤ × ℤ → List (ℤ × ℤ)
  | 0, _ => []
  | n + 1, cur => cur :: mr30PowTableAux a n (mr30Mul cur a)

def mr30PowTable (a : ℤ × ℤ) (N : ℕ) : List (ℤ × ℤ) :=
  mr30PowTableAux a N mr30One

private lemma mr30PowTableAux_len (a : ℤ × ℤ) : ∀ n cur, (mr30PowTableAux a n cur).length = n
  | 0, _ => rfl
  | n + 1, cur => by simp [mr30PowTableAux, mr30PowTableAux_len a n]

private lemma mr30PowTableAux_getD {a : ℤ × ℤ} {x : ℝ} (ha : mr30Mem a x) :
    ∀ (n k : ℕ) (cur : ℤ × ℤ) (y : ℝ), mr30Mem cur y → k < n →
      mr30Mem ((mr30PowTableAux a n cur).getD k mr30Zero) (y * x ^ k)
  | 0, _, _, _, _, h => by omega
  | n + 1, 0, cur, y, hcur, _ => by simpa [mr30PowTableAux] using hcur
  | n + 1, k + 1, cur, y, hcur, h => by
      simp only [mr30PowTableAux, List.getD_cons_succ]
      have h1 := mr30PowTableAux_getD ha n k (mr30Mul cur a) (y * x) (mr30Mul_mem hcur ha) (by omega)
      convert h1 using 1; rw [pow_succ']; ring

lemma mr30PowTable_getD {a : ℤ × ℤ} {x : ℝ} (ha : mr30Mem a x) {N k : ℕ} (hk : k < N) :
    mr30Mem ((mr30PowTable a N).getD k mr30Zero) (x ^ k) := by
  have h := mr30PowTableAux_getD ha N k mr30One 1 mr30Mem_one hk
  simpa [mr30PowTable] using h

def intPowTable30Aux (a : ℤ) : ℕ → ℤ → List ℤ
  | 0, _ => []
  | n + 1, cur => cur :: intPowTable30Aux a n (cdivNat (cur * a) iScale30Nat)

def intPowTable30 (a : ℤ) (N : ℕ) : List ℤ :=
  intPowTable30Aux a N iScale30

private lemma intPowTable30Aux_getD {a : ℤ} {x : ℝ} (ha0 : 0 ≤ a) (hx0 : 0 ≤ x)
    (hax : x ≤ (a : ℝ) / (iScale30 : ℝ)) :
    ∀ (n k : ℕ) (cur : ℤ) (y : ℝ), 0 ≤ cur → 0 ≤ y → y ≤ (cur : ℝ) / (iScale30 : ℝ) → k < n →
      0 ≤ (intPowTable30Aux a n cur).getD k 0 ∧
      y * x ^ k ≤ (((intPowTable30Aux a n cur).getD k 0 : ℤ) : ℝ) / (iScale30 : ℝ)
  | 0, _, _, _, _, _, _, h => by omega
  | n + 1, 0, cur, y, hc0, _, hy, _ => by simpa [intPowTable30Aux] using ⟨hc0, hy⟩
  | n + 1, k + 1, cur, y, hc0, hy0, hy, h => by
      simp only [intPowTable30Aux, List.getD_cons_succ]
      have hs := iScale30_real_pos
      have hnext0 : 0 ≤ cdivNat (cur * a) iScale30Nat :=
        cdivNat_nonneg_mr (mul_nonneg hc0 ha0) iScale30Nat_pos
      have hnext : y * x ≤ ((cdivNat (cur * a) iScale30Nat : ℤ) : ℝ) / (iScale30 : ℝ) := by
        have hmul := mul_le_mul hy hax hx0 (div_nonneg (by exact_mod_cast hc0) hs.le)
        have hce := real_le_cdivNat_mr (cur * a) iScale30Nat_pos
        have hcast : ((iScale30Nat : ℕ) : ℝ) = (iScale30 : ℝ) := by exact_mod_cast iScale30Nat_cast_int
        rw [hcast] at hce
        have hdiv : ((cur * a : ℤ) : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ)) ≤
            ((cdivNat (cur * a) iScale30Nat : ℤ) : ℝ) / (iScale30 : ℝ) := by
          rw [← div_div]; exact div_le_div_of_nonneg_right hce hs.le
        have hrew : (cur : ℝ) / (iScale30 : ℝ) * ((a : ℝ) / (iScale30 : ℝ)) =
            ((cur * a : ℤ) : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ)) := by push_cast; ring
        rw [hrew] at hmul; exact hmul.trans hdiv
      have h1 := intPowTable30Aux_getD ha0 hx0 hax n k (cdivNat (cur * a) iScale30Nat) (y * x)
        hnext0 (mul_nonneg hy0 hx0) hnext (by omega)
      convert h1 using 1; rw [pow_succ']; ring

lemma intPowTable30_getD {a : ℤ} {x : ℝ} (ha0 : 0 ≤ a) (hx0 : 0 ≤ x)
    (hax : x ≤ (a : ℝ) / (iScale30 : ℝ)) {N k : ℕ} (hk : k < N) :
    0 ≤ (intPowTable30 a N).getD k 0 ∧
    x ^ k ≤ (((intPowTable30 a N).getD k 0 : ℤ) : ℝ) / (iScale30 : ℝ) := by
  have hs := iScale30_real_pos
  have h1 := intPowTable30Aux_getD ha0 hx0 hax N k iScale30 1 (le_of_lt iScale30_pos)
    zero_le_one (by rw [div_self hs.ne']) hk
  simpa [intPowTable30] using h1

structure AffineMatMR where
  rows : List (List (ℤ × ℤ))
  tailW : List ℤ

def mkAffineMatMR (c0 c1 : ℤ × ℤ) (D L : ℕ) : AffineMatMR :=
  let pt := pascalTableMR D
  let p0 := mr30PowTable c0 (D + 1)
  let p1 := mr30PowTable c1 (D + 1)
  let rows := (List.range L).map (fun j =>
    let p1j := p1.getD j mr30Zero
    (List.range (D + 1 - j)).map (fun t =>
      let k := j + t
      let binom := (pt.getD k []).getD j 0
      mr30ScaleNat binom (mr30Mul (p0.getD t mr30Zero) p1j)))
  let a0p := intPowTable30 (mr30AbsHi c0) (D + 1)
  let a1p := intPowTable30 (mr30AbsHi c1) (D + 1)
  let tailW := (List.range (D + 1 - L)).map (fun t =>
    let k := L + t
    let row := pt.getD k []
    let s := (List.range (t + 1)).foldl (fun acc u =>
      let j := L + u
      acc + ((row.getD j 0 : ℕ) : ℤ) * (a0p.getD (k - j) 0) * (a1p.getD j 0)) 0
    cdivNat s iScale30Nat)
  ⟨rows, tailW⟩

def mr30AbsDotAux : List (ℤ × ℤ) → List ℤ → ℤ → ℤ
  | [], _, acc => acc
  | _, [], acc => acc
  | a :: xs, w :: ws, acc => mr30AbsDotAux xs ws (acc + mr30AbsHi a * w)

private lemma mr30AbsDotAux_shift (xs : List (ℤ × ℤ)) (ws : List ℤ) (a : ℤ) :
    mr30AbsDotAux xs ws a = a + mr30AbsDotAux xs ws 0 := by
  induction xs generalizing ws a with
  | nil => simp [mr30AbsDotAux]
  | cons x xs ih =>
      cases ws with
      | nil => simp [mr30AbsDotAux]
      | cons w ws =>
          simp only [mr30AbsDotAux]
          rw [ih ws (a + mr30AbsHi x * w), ih ws (0 + mr30AbsHi x * w)]
          omega

private lemma mr30AbsDotAux_mem : ∀ (xs : List (ℤ × ℤ)) (ws : List ℤ) (f g : ℕ → ℝ) (n : ℕ),
    n ≤ xs.length → n ≤ ws.length → (n = xs.length ∨ n = ws.length) →
    (∀ i < n, mr30Mem (xs.getD i mr30Zero) (f i) ∧ 0 ≤ ws.getD i 0 ∧
      0 ≤ g i ∧ g i ≤ ((ws.getD i 0 : ℤ) : ℝ) / (iScale30 : ℝ)) →
    0 ≤ mr30AbsDotAux xs ws 0 ∧
    (∑ i ∈ Finset.range n, |f i| * g i) ≤
      ((mr30AbsDotAux xs ws 0 : ℤ) : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ))
  | [], _, _, _, 0, _, _, _, _ => by simp [mr30AbsDotAux]
  | [], _, _, _, n + 1, h1, _, _, _ => by simp at h1
  | _ :: _, [], _, _, 0, _, _, _, _ => by simp [mr30AbsDotAux]
  | _ :: _, [], _, _, n + 1, _, h2, _, _ => by simp at h2
  | _ :: _, _ :: _, _, _, 0, _, _, h3, _ => by simp at h3
  | x :: xs, w :: ws, f, g, n + 1, h1, h2, h3, hmem => by
      simp only [List.length_cons] at h1 h2 h3
      have h0 := hmem 0 (Nat.zero_lt_succ n)
      simp only [List.getD_cons_zero] at h0
      have htail := mr30AbsDotAux_mem xs ws (fun i => f (i + 1)) (fun i => g (i + 1)) n
        (by omega) (by omega) (by omega) (fun i hi => by
          simpa [List.getD_cons_succ] using hmem (i + 1) (by omega))
      have hstep : mr30AbsDotAux (x :: xs) (w :: ws) 0 =
          mr30AbsHi x * w + mr30AbsDotAux xs ws 0 := by
        simp only [mr30AbsDotAux]; rw [mr30AbsDotAux_shift]; omega
      rw [hstep]
      have hx0 : 0 ≤ mr30AbsHi x := mr30AbsHi_nonneg h0.1.1
      refine ⟨by have := h0.2.1; have := htail.1; nlinarith, ?_⟩
      rw [Finset.sum_range_succ']
      have hterm : |f 0| * g 0 ≤ ((mr30AbsHi x * w : ℤ) : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ)) := by
        have h1 := mr30AbsHi_ge h0.1
        have h2 := mul_le_mul h1 h0.2.2.2 h0.2.2.1 (div_nonneg (by exact_mod_cast hx0) iScale30_real_pos.le)
        convert h2 using 1; push_cast; ring
      have hsum : ((mr30AbsHi x * w + mr30AbsDotAux xs ws 0 : ℤ) : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ)) =
          ((mr30AbsHi x * w : ℤ) : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ)) +
          ((mr30AbsDotAux xs ws 0 : ℤ) : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ)) := by push_cast; ring
      rw [hsum]; linarith [hterm, htail.2]

def applyAffineMatMR (mat : AffineMatMR) (L : ℕ) (pref : List (ℤ × ℤ)) : List (ℤ × ℤ) × ℤ :=
  let pOut := (List.range L).map (fun j => mr30Dot (pref.drop j) (mat.rows.getD j []))
  let tailErr := cdivNat (mr30AbsDotAux (pref.drop L) mat.tailW 0) iScale30Nat
  (pOut, tailErr)

private lemma foldl_add_range_int (f : ℕ → ℤ) : ∀ n (init : ℤ),
    (List.range n).foldl (fun acc u => acc + f u) init = init + ∑ u ∈ Finset.range n, f u
  | 0, init => by simp
  | n + 1, init => by
      rw [List.range_succ, List.foldl_append, foldl_add_range_int f n init, Finset.sum_range_succ]
      simp [add_assoc]

lemma applyAffineMatMR_mem {c0 c1 : ℤ × ℤ} {c0R c1R : ℝ} {D L : ℕ}
    {pref : List (ℤ × ℤ)} {prefR : List ℝ}
    (hc0 : mr30Mem c0 c0R) (hc1 : mr30Mem c1 c1R)
    (hpref : ListMR30 pref prefR) (hlen : pref.length ≤ D + 1) (hLD : L ≤ D + 1) :
    let res := applyAffineMatMR (mkAffineMatMR c0 c1 D L) L pref
    res.1.length = L ∧ 0 ≤ res.2 ∧
    ∃ pOutR : List ℝ, ListMR30 res.1 pOutR ∧
      ∀ v : ℝ, |v| ≤ 1 →
        |evalPoly prefR (c0R + c1R * v) - evalPoly pOutR v| ≤ (res.2 : ℝ) / (iScale30 : ℝ) := by
  set mat := mkAffineMatMR c0 c1 D L
  set pOut := (List.range L).map (fun j => mr30Dot (pref.drop j) (mat.rows.getD j []))
  set tailErr := cdivNat (mr30AbsDotAux (pref.drop L) mat.tailW 0) iScale30Nat
  have hlenR : prefR.length = pref.length := hpref.1.symm
  set pOutR : List ℝ := (List.range L).map (fun j =>
    ∑ t ∈ Finset.range (pref.length - j),
      (prefR.getD (j + t) 0) * ((Nat.choose (j + t) j : ℝ) * (c0R ^ t * c1R ^ j)))
  have hpOut_len : pOut.length = L := by simp [pOut]
  have hpOutR_len : pOutR.length = L := by simp [pOutR]
  have hrow_mem : ∀ j < L, ∀ t < D + 1 - j,
      mr30Mem ((mat.rows.getD j []).getD t mr30Zero)
        ((Nat.choose (j + t) j : ℝ) * (c0R ^ t * c1R ^ j)) := by
    intro j hj t ht
    have h1 : mat.rows.getD j [] =
        (List.range (D + 1 - j)).map (fun t =>
          mr30ScaleNat (((pascalTableMR D).getD (j + t) []).getD j 0)
            (mr30Mul ((mr30PowTable c0 (D + 1)).getD t mr30Zero)
              ((mr30PowTable c1 (D + 1)).getD j mr30Zero))) := by
      dsimp [mat, mkAffineMatMR]
      rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
    rw [h1, List.getD_eq_getElem _ _ (by simp [ht]), List.getElem_map, List.getElem_range]
    rw [pascalTableMR_getD (by omega : j + t ≤ D)]
    exact mr30ScaleNat_mem _ (mr30Mul_mem (mr30PowTable_getD hc0 (by omega))
      (mr30PowTable_getD hc1 (by omega)))
  have hlistMR : ListMR30 pOut pOutR := by
    refine ⟨by omega, fun j hj => ?_⟩
    have hjL : j < L := by simpa [hpOut_len] using hj
    have hpj : pOut[j]'hj = mr30Dot (pref.drop j) (mat.rows.getD j []) := by
      simp [pOut]
    have hrj : pOutR[j]'(by omega) =
        ∑ t ∈ Finset.range (pref.length - j),
          (prefR.getD (j + t) 0) * ((Nat.choose (j + t) j : ℝ) * (c0R ^ t * c1R ^ j)) := by
      simp [pOutR]
    rw [hpj, hrj]
    have hrowLen : (mat.rows.getD j []).length = D + 1 - j := by
      dsimp [mat, mkAffineMatMR]
      rw [List.getD_eq_getElem _ _ (by simp [hjL]), List.getElem_map, List.getElem_range]
      simp
    refine mr30Dot_mem (by simp) (by omega) (Or.inl (by simp)) (fun t ht => ?_)
    have hlt : j + t < pref.length := by omega
    constructor
    · have hdrop : (pref.drop j).getD t mr30Zero = pref.getD (j + t) mr30Zero := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_drop,
            List.getD_eq_getElem _ _ hlt]
      rw [hdrop]; exact hpref.getD_mem hlt
    · exact hrow_mem j hjL t (by omega)
  have htailW_mem : ∀ t < D + 1 - L,
      0 ≤ mat.tailW.getD t 0 ∧
      (∑ u ∈ Finset.range (t + 1),
        (Nat.choose (L + t) (L + u) : ℝ) * |c0R| ^ (t - u) * |c1R| ^ (L + u)) ≤
        ((mat.tailW.getD t 0 : ℤ) : ℝ) / (iScale30 : ℝ) := by
    intro t ht
    have htw : mat.tailW.getD t 0 =
        cdivNat ((List.range (t + 1)).foldl (fun acc u =>
          acc + ((((pascalTableMR D).getD (L + t) []).getD (L + u) 0 : ℕ) : ℤ) *
            ((intPowTable30 (mr30AbsHi c0) (D + 1)).getD (L + t - (L + u)) 0) *
            ((intPowTable30 (mr30AbsHi c1) (D + 1)).getD (L + u) 0)) 0) iScale30Nat := by
      dsimp [mat, mkAffineMatMR]
      rw [List.getD_eq_getElem _ _ (by simp [ht]), List.getElem_map, List.getElem_range]
    rw [htw, foldl_add_range_int, zero_add]
    have ha0 := mr30AbsHi_nonneg hc0.1
    have ha1 := mr30AbsHi_nonneg hc1.1
    have hterm : ∀ u ∈ Finset.range (t + 1),
        0 ≤ ((((pascalTableMR D).getD (L + t) []).getD (L + u) 0 : ℕ) : ℤ) *
          ((intPowTable30 (mr30AbsHi c0) (D + 1)).getD (L + t - (L + u)) 0) *
          ((intPowTable30 (mr30AbsHi c1) (D + 1)).getD (L + u) 0) ∧
        (Nat.choose (L + t) (L + u) : ℝ) * |c0R| ^ (t - u) * |c1R| ^ (L + u) ≤
          ((((((pascalTableMR D).getD (L + t) []).getD (L + u) 0 : ℕ) : ℤ) *
            ((intPowTable30 (mr30AbsHi c0) (D + 1)).getD (L + t - (L + u)) 0) *
            ((intPowTable30 (mr30AbsHi c1) (D + 1)).getD (L + u) 0) : ℤ) : ℝ) /
            ((iScale30 : ℝ) * (iScale30 : ℝ)) := by
      intro u hu
      have hu' : u < t + 1 := Finset.mem_range.mp hu
      have hsub : L + t - (L + u) = t - u := by omega
      rw [hsub, pascalTableMR_getD (by omega : L + t ≤ D)]
      have hp0 := intPowTable30_getD ha0 (abs_nonneg c0R) (mr30AbsHi_ge hc0) (by omega : t - u < D + 1)
      have hp1 := intPowTable30_getD ha1 (abs_nonneg c1R) (mr30AbsHi_ge hc1) (by omega : L + u < D + 1)
      refine ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hp0.1) hp1.1, ?_⟩
      have hmul := mul_le_mul hp0.2 hp1.2 (pow_nonneg (abs_nonneg _) _)
        (div_nonneg (by exact_mod_cast hp0.1) iScale30_real_pos.le)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (Nat.choose (L + t) (L + u)))
      convert hmul2 using 1 <;> push_cast <;> ring
    have hsum_nn : 0 ≤ ∑ u ∈ Finset.range (t + 1),
        ((((pascalTableMR D).getD (L + t) []).getD (L + u) 0 : ℕ) : ℤ) *
          ((intPowTable30 (mr30AbsHi c0) (D + 1)).getD (L + t - (L + u)) 0) *
          ((intPowTable30 (mr30AbsHi c1) (D + 1)).getD (L + u) 0) :=
      Finset.sum_nonneg fun u hu => (hterm u hu).1
    refine ⟨cdivNat_nonneg_mr hsum_nn iScale30Nat_pos, ?_⟩
    have hsum_le : (∑ u ∈ Finset.range (t + 1),
        (Nat.choose (L + t) (L + u) : ℝ) * |c0R| ^ (t - u) * |c1R| ^ (L + u)) ≤
        ((∑ u ∈ Finset.range (t + 1),
          ((((pascalTableMR D).getD (L + t) []).getD (L + u) 0 : ℕ) : ℤ) *
            ((intPowTable30 (mr30AbsHi c0) (D + 1)).getD (L + t - (L + u)) 0) *
            ((intPowTable30 (mr30AbsHi c1) (D + 1)).getD (L + u) 0) : ℤ) : ℝ) /
          ((iScale30 : ℝ) * (iScale30 : ℝ)) := by
      rw [Int.cast_sum, Finset.sum_div]
      exact Finset.sum_le_sum fun u hu => (hterm u hu).2
    set sZ : ℤ := ∑ u ∈ Finset.range (t + 1),
      ((((pascalTableMR D).getD (L + t) []).getD (L + u) 0 : ℕ) : ℤ) *
        ((intPowTable30 (mr30AbsHi c0) (D + 1)).getD (L + t - (L + u)) 0) *
        ((intPowTable30 (mr30AbsHi c1) (D + 1)).getD (L + u) 0)
    have hce := real_le_cdivNat_mr sZ iScale30Nat_pos
    have hcast : ((iScale30Nat : ℕ) : ℝ) = (iScale30 : ℝ) := by exact_mod_cast iScale30Nat_cast_int
    rw [hcast] at hce
    have hdiv := div_le_div_of_nonneg_right hce iScale30_real_pos.le
    rw [div_div] at hdiv
    exact hsum_le.trans hdiv
  have htailW_len : mat.tailW.length = D + 1 - L := by simp [mat, mkAffineMatMR]
  have hdot := mr30AbsDotAux_mem (pref.drop L) mat.tailW
    (fun t => prefR.getD (L + t) 0)
    (fun t => ∑ u ∈ Finset.range (t + 1),
      (Nat.choose (L + t) (L + u) : ℝ) * |c0R| ^ (t - u) * |c1R| ^ (L + u))
    (pref.length - L) (by simp) (by omega) (Or.inl (by simp)) (fun t ht => by
      have hlt : L + t < pref.length := by omega
      have hdrop : (pref.drop L).getD t mr30Zero = pref.getD (L + t) mr30Zero := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_drop,
            List.getD_eq_getElem _ _ hlt]
      rw [hdrop]
      have htw := htailW_mem t (by omega)
      refine ⟨hpref.getD_mem hlt, htw.1,
        Finset.sum_nonneg fun u _ => by positivity, htw.2⟩)
  have htailErr_nn : 0 ≤ tailErr := cdivNat_nonneg_mr hdot.1 iScale30Nat_pos
  refine ⟨hpOut_len, htailErr_nn, pOutR, hlistMR, fun v hv => ?_⟩
  -- Algebraic identity: evalPoly prefR (c0R + c1R * v) - evalPoly pOutR v = tail sum
  have heval1 : evalPoly prefR (c0R + c1R * v) =
      ∑ k ∈ Finset.range pref.length,
        (prefR.getD k 0) * ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * (c0R ^ (k - j) * c1R ^ j) * v ^ j := by
    rw [evalPoly_eq_sum_mr, hlenR]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [add_comm c0R (c1R * v), add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow]; ring
  have heval2 : evalPoly pOutR v =
      ∑ k ∈ Finset.range pref.length,
        (prefR.getD k 0) * ∑ j ∈ Finset.range (min L (k + 1)),
          (Nat.choose k j : ℝ) * (c0R ^ (k - j) * c1R ^ j) * v ^ j := by
    rw [evalPoly_eq_sum_mr, hpOutR_len]
    have hlhs : ∑ j ∈ Finset.range L, (pOutR.getD j 0) * v ^ j =
        ∑ j ∈ Finset.range L, ∑ t ∈ Finset.range (pref.length - j),
          (prefR.getD (j + t) 0) * ((Nat.choose (j + t) j : ℝ) * (c0R ^ t * c1R ^ j) * v ^ j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjL : j < L := Finset.mem_range.mp hj
      have hget : pOutR.getD j 0 = ∑ t ∈ Finset.range (pref.length - j),
          (prefR.getD (j + t) 0) * ((Nat.choose (j + t) j : ℝ) * (c0R ^ t * c1R ^ j)) := by
        dsimp [pOutR]
        rw [List.getD_eq_getElem _ _ (by simp [hjL]), List.getElem_map, List.getElem_range]
      rw [hget, Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [hlhs]
    -- Rewrite both sides as sums over the same Finset of pairs (k, j) with k < pref.length, j < L, j <= k
    have hA : ∑ j ∈ Finset.range L, ∑ t ∈ Finset.range (pref.length - j),
        (prefR.getD (j + t) 0) * ((Nat.choose (j + t) j : ℝ) * (c0R ^ t * c1R ^ j) * v ^ j) =
        ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range pref.length,
          if j ≤ k then (prefR.getD k 0) * ((Nat.choose k j : ℝ) * (c0R ^ (k - j) * c1R ^ j) * v ^ j) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun t _ => j + t) (fun t ht => ?_) (fun t1 _ t2 _ h => by omega)
        (fun k hk => ?_) (fun t _ => ?_)
      · rw [Finset.mem_filter, Finset.mem_range]; have := Finset.mem_range.mp ht; omega
      · rw [Finset.mem_filter, Finset.mem_range] at hk
        exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
      · simp
    have hB : ∑ k ∈ Finset.range pref.length,
        (prefR.getD k 0) * ∑ j ∈ Finset.range (min L (k + 1)),
          (Nat.choose k j : ℝ) * (c0R ^ (k - j) * c1R ^ j) * v ^ j =
        ∑ k ∈ Finset.range pref.length, ∑ j ∈ Finset.range L,
          if j ≤ k then (prefR.getD k 0) * ((Nat.choose k j : ℝ) * (c0R ^ (k - j) * c1R ^ j) * v ^ j) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [hA, hB, Finset.sum_comm]
  have hdiff : evalPoly prefR (c0R + c1R * v) - evalPoly pOutR v =
      ∑ t ∈ Finset.range (pref.length - L),
        (prefR.getD (L + t) 0) * ∑ u ∈ Finset.range (t + 1),
          (Nat.choose (L + t) (L + u) : ℝ) * (c0R ^ (t - u) * c1R ^ (L + u)) * v ^ (L + u) := by
    rw [heval1, heval2, ← Finset.sum_sub_distrib]
    have h1 : ∑ k ∈ Finset.range pref.length,
        ((prefR.getD k 0) * ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * (c0R ^ (k - j) * c1R ^ j) * v ^ j -
         (prefR.getD k 0) * ∑ j ∈ Finset.range (min L (k + 1)),
          (Nat.choose k j : ℝ) * (c0R ^ (k - j) * c1R ^ j) * v ^ j) =
        ∑ k ∈ (Finset.range pref.length).filter (fun k => L ≤ k),
          (prefR.getD k 0) * ∑ j ∈ Finset.Ico L (k + 1),
            (Nat.choose k j : ℝ) * (c0R ^ (k - j) * c1R ^ j) * v ^ j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : L ≤ k
      · simp only [hk, ↓reduceIte, ← mul_sub]
        congr 1
        have hmin : min L (k + 1) = L := Nat.min_eq_left (by omega)
        rw [hmin, ← Finset.sum_range_add_sum_Ico _ (by omega : L ≤ k + 1)]
        ring
      · simp only [hk, ↓reduceIte]
        have hmin : min L (k + 1) = k + 1 := Nat.min_eq_right (by omega)
        rw [hmin, sub_self]
    rw [h1]
    refine Finset.sum_bij (fun k _ => k - L) (fun k hk => ?_) (fun k1 hk1 k2 hk2 h => ?_)
      (fun t ht => ?_) (fun k hk => ?_)
    · rw [Finset.mem_filter, Finset.mem_range] at hk; exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_filter] at hk1 hk2; omega
    · rw [Finset.mem_range] at ht
      exact ⟨L + t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    · rw [Finset.mem_filter] at hk
      have hkeq : L + (k - L) = k := by omega
      rw [hkeq]
      congr 1
      refine Finset.sum_bij (fun j _ => j - L) (fun j hj => ?_) (fun j1 hj1 j2 hj2 h => ?_)
        (fun u hu => ?_) (fun j hj => ?_)
      · rw [Finset.mem_Ico] at hj; exact Finset.mem_range.mpr (by omega)
      · rw [Finset.mem_Ico] at hj1 hj2; omega
      · rw [Finset.mem_range] at hu
        exact ⟨L + u, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · rw [Finset.mem_Ico] at hj
        have hjeq : L + (j - L) = j := by omega
        have hsub : k - L - (j - L) = k - j := by omega
        rw [hjeq, hsub]
  rw [hdiff]
  have habs_le : |∑ t ∈ Finset.range (pref.length - L),
      (prefR.getD (L + t) 0) * ∑ u ∈ Finset.range (t + 1),
        (Nat.choose (L + t) (L + u) : ℝ) * (c0R ^ (t - u) * c1R ^ (L + u)) * v ^ (L + u)| ≤
      ∑ t ∈ Finset.range (pref.length - L),
        |prefR.getD (L + t) 0| * ∑ u ∈ Finset.range (t + 1),
          (Nat.choose (L + t) (L + u) : ℝ) * |c0R| ^ (t - u) * |c1R| ^ (L + u) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_pow, abs_pow]
    have hvpow : |v| ^ (L + u) ≤ 1 := pow_le_one₀ (abs_nonneg v) hv
    calc (Nat.choose (L + t) (L + u) : ℝ) * (|c0R| ^ (t - u) * |c1R| ^ (L + u)) * |v| ^ (L + u)
        ≤ (Nat.choose (L + t) (L + u) : ℝ) * (|c0R| ^ (t - u) * |c1R| ^ (L + u)) * 1 :=
          mul_le_mul_of_nonneg_left hvpow (by positivity)
      _ = (Nat.choose (L + t) (L + u) : ℝ) * |c0R| ^ (t - u) * |c1R| ^ (L + u) := by ring
  have hce := real_le_cdivNat_mr (mr30AbsDotAux (pref.drop L) mat.tailW 0) iScale30Nat_pos
  have hcast : ((iScale30Nat : ℕ) : ℝ) = (iScale30 : ℝ) := by exact_mod_cast iScale30Nat_cast_int
  rw [hcast] at hce
  have hdiv : ((mr30AbsDotAux (pref.drop L) mat.tailW 0 : ℤ) : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ)) ≤
      (tailErr : ℝ) / (iScale30 : ℝ) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hce iScale30_real_pos.le
  exact habs_le.trans (hdot.2.trans hdiv)

/-! ### Hoisted `MR30` Polynomial Multiplication Truncated to `L` -/

def mr30PolyConvAux (p q : List (ℤ × ℤ)) (d : ℕ) : ℕ → ℤ → ℤ → ℤ × ℤ
  | 0, accM, accR => (fdivNat accM iScale30Nat, cdivNat accR iScale30Nat + 1)
  | i + 1, accM, accR =>
      let a := p.getD i mr30Zero
      let b := q.getD (d - i) mr30Zero
      mr30PolyConvAux p q d i (accM + a.1 * b.1) (accR + mr30Abs a.1 * b.2 + mr30Abs b.1 * a.2 + a.2 * b.2)

private lemma mr30PolyConvAux_eq (p q : List (ℤ × ℤ)) (d : ℕ) :
    ∀ n aM aR, mr30PolyConvAux p q d n aM aR =
      (fdivNat (aM + ∑ i ∈ Finset.range n, (p.getD i mr30Zero).1 * (q.getD (d - i) mr30Zero).1) iScale30Nat,
       cdivNat (aR + ∑ i ∈ Finset.range n,
         (mr30Abs (p.getD i mr30Zero).1 * (q.getD (d - i) mr30Zero).2 +
          mr30Abs (q.getD (d - i) mr30Zero).1 * (p.getD i mr30Zero).2 +
          (p.getD i mr30Zero).2 * (q.getD (d - i) mr30Zero).2)) iScale30Nat + 1)
  | 0, aM, aR => by simp [mr30PolyConvAux]
  | n + 1, aM, aR => by
      simp only [mr30PolyConvAux, mr30PolyConvAux_eq p q d n, Finset.sum_range_succ]
      congr 2 <;> ring

def mr30PolyMulTrunc (L : ℕ) (p q : List (ℤ × ℤ)) : List (ℤ × ℤ) × ℤ :=
  let pLen := p.length
  let qLen := q.length
  let coeffs := (List.range L).map (fun d =>
    mr30PolyConvAux p q d (min (d + 1) pLen) 0 0)
  let tailSum := (List.range pLen).foldl (fun acc i =>
    acc + (let ai := mr30AbsHi (p.getD i mr30Zero)
      if L ≤ i then
        ai * ((List.range qLen).foldl (fun s j => s + mr30AbsHi (q.getD j mr30Zero)) 0)
      else
        let j0 := L - i
        if qLen ≤ j0 then 0
        else ai * ((List.range (qLen - j0)).foldl (fun s t => s + mr30AbsHi (q.getD (j0 + t) mr30Zero)) 0))) 0
  (coeffs, cdivNat tailSum iScale30Nat)

lemma mr30PolyMulTrunc_mem {L : ℕ} {p q : List (ℤ × ℤ)} {pR qR : List ℝ}
    (hp : ListMR30 p pR) (hq : ListMR30 q qR) (hqL : q.length = L) :
    let res := mr30PolyMulTrunc L p q
    res.1.length = L ∧ 0 ≤ res.2 ∧
    ∃ rR : List ℝ, ListMR30 res.1 rR ∧
      ∀ v : ℝ, |v| ≤ 1 →
        |evalPoly pR v * evalPoly qR v - evalPoly rR v| ≤ (res.2 : ℝ) / (iScale30 : ℝ) := by
  have hpLen : pR.length = p.length := hp.1.symm
  have hqLen : qR.length = L := by rw [← hq.1, hqL]
  set rR : List ℝ := (List.range L).map (fun d =>
    ∑ i ∈ Finset.range (min (d + 1) p.length), (pR.getD i 0) * (qR.getD (d - i) 0))
  have hcoeffs_mem : ListMR30 ((mr30PolyMulTrunc L p q).1) rR := by
    refine ⟨by simp [mr30PolyMulTrunc, rR], fun d hd => ?_⟩
    have hdL : d < L := by simpa [mr30PolyMulTrunc] using hd
    simp only [mr30PolyMulTrunc, rR, List.getElem_map, List.getElem_range]
    rw [mr30PolyConvAux_eq, zero_add, zero_add]
    have hterm : ∀ i ∈ Finset.range (min (d + 1) p.length),
        0 ≤ mr30Abs (p.getD i mr30Zero).1 * (q.getD (d - i) mr30Zero).2 +
            mr30Abs (q.getD (d - i) mr30Zero).1 * (p.getD i mr30Zero).2 +
            (p.getD i mr30Zero).2 * (q.getD (d - i) mr30Zero).2 ∧
        |(pR.getD i 0) * (qR.getD (d - i) 0) -
          (((p.getD i mr30Zero).1 * (q.getD (d - i) mr30Zero).1 : ℤ) : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ))| ≤
          ((mr30Abs (p.getD i mr30Zero).1 * (q.getD (d - i) mr30Zero).2 +
            mr30Abs (q.getD (d - i) mr30Zero).1 * (p.getD i mr30Zero).2 +
            (p.getD i mr30Zero).2 * (q.getD (d - i) mr30Zero).2 : ℤ) : ℝ) /
            ((iScale30 : ℝ) * (iScale30 : ℝ)) := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      simp only [lt_min_iff] at hi'
      have hp_i := hp.getD_mem hi'.2
      have hq_i := hq.getD_mem (by omega : d - i < q.length)
      refine ⟨?_, mr30_prod_err hp_i hq_i⟩
      have := mr30Abs_nonneg (p.getD i mr30Zero).1
      have := mr30Abs_nonneg (q.getD (d - i) mr30Zero).1
      have := hp_i.1; have := hq_i.1; nlinarith
    have herr_nn : 0 ≤ ∑ i ∈ Finset.range (min (d + 1) p.length),
        (mr30Abs (p.getD i mr30Zero).1 * (q.getD (d - i) mr30Zero).2 +
         mr30Abs (q.getD (d - i) mr30Zero).1 * (p.getD i mr30Zero).2 +
         (p.getD i mr30Zero).2 * (q.getD (d - i) mr30Zero).2) :=
      Finset.sum_nonneg fun i hi => (hterm i hi).1
    refine mr30_scale_round herr_nn ?_
    rw [Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Int.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun i hi => (hterm i hi).2
  have htail_nn : 0 ≤ (mr30PolyMulTrunc L p q).2 := by
    unfold mr30PolyMulTrunc
    dsimp only
    apply cdivNat_nonneg_mr _ iScale30Nat_pos
    rw [foldl_add_range_int, zero_add]
    refine Finset.sum_nonneg fun i hi => ?_
    have hiP : i < p.length := Finset.mem_range.mp hi
    have hai : 0 ≤ mr30AbsHi (p.getD i mr30Zero) := mr30AbsHi_nonneg (hp.getD_mem hiP).1
    split_ifs with h1 h2
    · rw [foldl_add_range_int, zero_add]
      exact mul_nonneg hai (Finset.sum_nonneg fun j hj =>
        mr30AbsHi_nonneg (hq.getD_mem (Finset.mem_range.mp hj)).1)
    · exact le_rfl
    · rw [foldl_add_range_int, zero_add]
      exact mul_nonneg hai (Finset.sum_nonneg fun t ht =>
        mr30AbsHi_nonneg (hq.getD_mem (by have := Finset.mem_range.mp ht; omega)).1)
  refine ⟨by simp [mr30PolyMulTrunc], htail_nn, rR, hcoeffs_mem, fun v hv => ?_⟩
  have hprod_eq : evalPoly pR v * evalPoly qR v =
      ∑ i ∈ Finset.range p.length, ∑ j ∈ Finset.range L,
        (pR.getD i 0) * (qR.getD j 0) * v ^ (i + j) := by
    rw [evalPoly_eq_sum_mr, evalPoly_eq_sum_mr, hpLen, hqLen, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  have hrR_eq : evalPoly rR v =
      ∑ i ∈ Finset.range p.length, ∑ j ∈ Finset.range L,
        if i + j < L then (pR.getD i 0) * (qR.getD j 0) * v ^ (i + j) else 0 := by
    rw [evalPoly_eq_sum_mr]
    have hrlen : rR.length = L := by simp [rR]
    rw [hrlen]
    have hL1 : ∑ d ∈ Finset.range L, (rR.getD d 0) * v ^ d =
        ∑ d ∈ Finset.range L, ∑ i ∈ Finset.range (min (d + 1) p.length),
          (pR.getD i 0) * (qR.getD (d - i) 0) * v ^ d := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdL : d < L := Finset.mem_range.mp hd
      have hget : rR.getD d 0 = ∑ i ∈ Finset.range (min (d + 1) p.length),
          (pR.getD i 0) * (qR.getD (d - i) 0) := by
        dsimp [rR]
        rw [List.getD_eq_getElem _ _ (by simp [hdL]), List.getElem_map, List.getElem_range]
      rw [hget, Finset.sum_mul]
    rw [hL1]
    have hA : ∑ d ∈ Finset.range L, ∑ i ∈ Finset.range (min (d + 1) p.length),
        (pR.getD i 0) * (qR.getD (d - i) 0) * v ^ d =
        ∑ d ∈ Finset.range L, ∑ i ∈ Finset.range p.length,
          if i ≤ d then (pR.getD i 0) * (qR.getD (d - i) 0) * v ^ d else 0 := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [hA, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun d _ => d - i) (fun d hd => ?_) (fun d1 hd1 d2 hd2 h => ?_)
      (fun j hj => ?_) (fun d hd => ?_)
    · rw [Finset.mem_filter, Finset.mem_range] at hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
    · rw [Finset.mem_filter] at hd1 hd2; omega
    · rw [Finset.mem_filter, Finset.mem_range] at hj
      exact ⟨i + j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    · rw [Finset.mem_filter] at hd
      have : i + (d - i) = d := by omega
      rw [this]
  rw [hprod_eq, hrR_eq, ← Finset.sum_sub_distrib]
  have habs_le : |∑ i ∈ Finset.range p.length,
      ((∑ j ∈ Finset.range L, (pR.getD i 0) * (qR.getD j 0) * v ^ (i + j)) -
       (∑ j ∈ Finset.range L, if i + j < L then (pR.getD i 0) * (qR.getD j 0) * v ^ (i + j) else 0))| ≤
      ∑ i ∈ Finset.range p.length,
        |pR.getD i 0| * ∑ j ∈ (Finset.range L).filter (fun j => L ≤ i + j), |qR.getD j 0| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← Finset.sum_sub_distrib]
    have hfilt : ∑ j ∈ Finset.range L,
        ((pR.getD i 0) * (qR.getD j 0) * v ^ (i + j) -
         if i + j < L then (pR.getD i 0) * (qR.getD j 0) * v ^ (i + j) else 0) =
        ∑ j ∈ (Finset.range L).filter (fun j => L ≤ i + j),
          (pR.getD i 0) * (qR.getD j 0) * v ^ (i + j) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i + j < L
      · have h2 : ¬ L ≤ i + j := by omega
        simp [h, h2]
      · have h2 : L ≤ i + j := by omega
        simp [h, h2]
    rw [hfilt, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul, abs_pow]
    have hvpow : |v| ^ (i + j) ≤ 1 := pow_le_one₀ (abs_nonneg v) hv
    calc |pR.getD i 0| * |qR.getD j 0| * |v| ^ (i + j)
        ≤ |pR.getD i 0| * |qR.getD j 0| * 1 := mul_le_mul_of_nonneg_left hvpow (by positivity)
      _ = |pR.getD i 0| * |qR.getD j 0| := mul_one _
  have hbound : (∑ i ∈ Finset.range p.length,
      |pR.getD i 0| * ∑ j ∈ (Finset.range L).filter (fun j => L ≤ i + j), |qR.getD j 0|) ≤
      ((mr30PolyMulTrunc L p q).2 : ℝ) / (iScale30 : ℝ) := by
    unfold mr30PolyMulTrunc
    dsimp only
    set tailSum := (List.range p.length).foldl (fun acc i =>
      acc + (let ai := mr30AbsHi (p.getD i mr30Zero)
        if L ≤ i then
          ai * ((List.range q.length).foldl (fun s j => s + mr30AbsHi (q.getD j mr30Zero)) 0)
        else
          let j0 := L - i
          if q.length ≤ j0 then 0
          else ai * ((List.range (q.length - j0)).foldl (fun s t => s + mr30AbsHi (q.getD (j0 + t) mr30Zero)) 0))) 0
    have hts : (∑ i ∈ Finset.range p.length,
        |pR.getD i 0| * ∑ j ∈ (Finset.range L).filter (fun j => L ≤ i + j), |qR.getD j 0|) ≤
        (tailSum : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ)) := by
      dsimp only [tailSum]
      rw [foldl_add_range_int, zero_add, Int.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun i hi => ?_
      have hiP : i < p.length := Finset.mem_range.mp hi
      have hpi := mr30AbsHi_ge (hp.getD_mem hiP)
      have hai0 : 0 ≤ mr30AbsHi (p.getD i mr30Zero) := mr30AbsHi_nonneg (hp.getD_mem hiP).1
      split_ifs with h1 h2
      · rw [foldl_add_range_int, zero_add, hqL]
        have hqsum : ∑ j ∈ (Finset.range L).filter (fun j => L ≤ i + j), |qR.getD j 0| ≤
            ((∑ j ∈ Finset.range L, mr30AbsHi (q.getD j mr30Zero) : ℤ) : ℝ) / (iScale30 : ℝ) := by
          rw [Int.cast_sum, Finset.sum_div]
          have hfeq : (Finset.range L).filter (fun j => L ≤ i + j) = Finset.range L := by
            ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfeq]
          exact Finset.sum_le_sum fun j hj =>
            mr30AbsHi_ge (hq.getD_mem (by have := Finset.mem_range.mp hj; omega))
        have hmul := mul_le_mul hpi hqsum (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (div_nonneg (by exact_mod_cast hai0) iScale30_real_pos.le)
        convert hmul using 1; push_cast; ring
      · have hemp : (Finset.range L).filter (fun j => L ≤ i + j) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
        rw [hemp, Finset.sum_empty, mul_zero]; simp
      · rw [foldl_add_range_int, zero_add]
        have hqsum : ∑ j ∈ (Finset.range L).filter (fun j => L ≤ i + j), |qR.getD j 0| ≤
            ((∑ t ∈ Finset.range (q.length - (L - i)), mr30AbsHi (q.getD (L - i + t) mr30Zero) : ℤ) : ℝ) /
              (iScale30 : ℝ) := by
          rw [Int.cast_sum, Finset.sum_div]
          have hbij : ∑ j ∈ (Finset.range L).filter (fun j => L ≤ i + j), |qR.getD j 0| =
              ∑ t ∈ Finset.range (q.length - (L - i)), |qR.getD (L - i + t) 0| := by
            refine Finset.sum_bij (fun j _ => j - (L - i)) (fun j hj => ?_)
              (fun j1 hj1 j2 hj2 h => ?_) (fun t ht => ?_) (fun j hj => ?_)
            · rw [Finset.mem_filter, Finset.mem_range] at hj; exact Finset.mem_range.mpr (by omega)
            · rw [Finset.mem_filter] at hj1 hj2; omega
            · rw [Finset.mem_range] at ht
              exact ⟨L - i + t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
            · rw [Finset.mem_filter] at hj
              have : L - i + (j - (L - i)) = j := by omega
              rw [this]
          rw [hbij]
          exact Finset.sum_le_sum fun t ht =>
            mr30AbsHi_ge (hq.getD_mem (by have := Finset.mem_range.mp ht; omega))
        have hmul := mul_le_mul hpi hqsum (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (div_nonneg (by exact_mod_cast hai0) iScale30_real_pos.le)
        convert hmul using 1; push_cast; ring
    have hce := real_le_cdivNat_mr tailSum iScale30Nat_pos
    have hcast : ((iScale30Nat : ℕ) : ℝ) = (iScale30 : ℝ) := by exact_mod_cast iScale30Nat_cast_int
    rw [hcast] at hce
    have hdiv : (tailSum : ℝ) / ((iScale30 : ℝ) * (iScale30 : ℝ)) ≤
        ((cdivNat tailSum iScale30Nat : ℤ) : ℝ) / (iScale30 : ℝ) := by
      rw [← div_div]; exact div_le_div_of_nonneg_right hce iScale30_real_pos.le
    exact hts.trans hdiv
  exact habs_le.trans hbound


end TrialJCertRadialMR

end PrimeGap186
