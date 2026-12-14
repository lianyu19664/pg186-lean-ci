import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJDFTBridge

open scoped BigOperators

namespace PrimeGap186

section TrialJPolyEngine

/-- Fast integer containment check: `outer.lo ≤ inner.lo ∧ inner.hi ≤ outer.hi`. -/
def IBox.contains (outer inner : IBox) : Bool :=
  intLeB outer.lo inner.lo && intLeB inner.hi outer.hi

lemma IBox.mem_of_contains {outer inner : IBox} {x : ℝ}
    (h : outer.contains inner = true) (hx : inner.mem x) : outer.mem x := by
  unfold IBox.contains at h
  rw [Bool.and_eq_true, intLeB_eq_true_iff, intLeB_eq_true_iff] at h
  have hs : (0 : ℝ) < (iScale : ℝ) := iScale_pos
  exact ⟨(div_le_div_of_nonneg_right (Int.cast_le.mpr h.1) hs.le).trans hx.1,
    hx.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr h.2) hs.le)⟩

/-- Fast complex box containment check. -/
def CBox.contains (outer inner : CBox) : Bool :=
  outer.re.contains inner.re && outer.im.contains inner.im

lemma CBox.mem_of_contains {outer inner : CBox} {z : ℂ}
    (h : outer.contains inner = true) (hz : inner.mem z) : outer.mem z := by
  unfold CBox.contains at h
  rw [Bool.and_eq_true] at h
  exact ⟨IBox.mem_of_contains h.1 hz.1, IBox.mem_of_contains h.2 hz.2⟩

/-- Scaled integer upper bound on `|x|` for `x ∈ a`. -/
def IBox.absUpper (a : IBox) : ℤ :=
  intMaxFast (Int.neg a.lo) a.hi

lemma IBox.abs_le_absUpper {a : IBox} {x : ℝ} (ha : a.mem x) :
    |x| ≤ (a.absUpper : ℝ) / (iScale : ℝ) := by
  unfold IBox.absUpper
  rw [intMaxFast_eq]
  have hs : (0 : ℝ) < (iScale : ℝ) := iScale_pos
  have h1 : (-a.lo : ℝ) ≤ ((max (Int.neg a.lo) a.hi : ℤ) : ℝ) := by
    have := le_max_left (Int.neg a.lo) a.hi
    exact_mod_cast this
  have h2 : (a.hi : ℝ) ≤ ((max (Int.neg a.lo) a.hi : ℤ) : ℝ) := by
    have := le_max_right (Int.neg a.lo) a.hi
    exact_mod_cast this
  rw [abs_le]
  constructor
  · have hlo : -(((max (Int.neg a.lo) a.hi : ℤ) : ℝ) / (iScale : ℝ)) ≤ (a.lo : ℝ) / (iScale : ℝ) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith only [h1]) hs.le
    exact hlo.trans ha.1
  · exact ha.2.trans (div_le_div_of_nonneg_right h2 hs.le)

/-- Certified upper bound on `‖z‖` from a `CBox` enclosure via `re^2 + im^2 ≤ r^2`. -/
lemma CBox.norm_le_of_sq {b : CBox} {z : ℂ} (hb : b.mem z) {rNum : ℤ} (hr : 0 ≤ rNum)
    (hsq : b.re.absUpper * b.re.absUpper + b.im.absUpper * b.im.absUpper ≤ rNum * rNum) :
    ‖z‖ ≤ (rNum : ℝ) / (iScale : ℝ) := by
  have hs : (0 : ℝ) < (iScale : ℝ) := iScale_pos
  have hre : |z.re| ≤ (b.re.absUpper : ℝ) / (iScale : ℝ) := IBox.abs_le_absUpper hb.1
  have him : |z.im| ≤ (b.im.absUpper : ℝ) / (iScale : ℝ) := IBox.abs_le_absUpper hb.2
  have hre2 : z.re ^ 2 ≤ ((b.re.absUpper : ℝ) / (iScale : ℝ)) ^ 2 := by
    rw [← sq_abs z.re]
    exact pow_le_pow_left₀ (abs_nonneg _) hre 2
  have him2 : z.im ^ 2 ≤ ((b.im.absUpper : ℝ) / (iScale : ℝ)) ^ 2 := by
    rw [← sq_abs z.im]
    exact pow_le_pow_left₀ (abs_nonneg _) him 2
  have hsq_r : ((b.re.absUpper : ℝ) / (iScale : ℝ)) ^ 2 + ((b.im.absUpper : ℝ) / (iScale : ℝ)) ^ 2 ≤
      ((rNum : ℝ) / (iScale : ℝ)) ^ 2 := by
    have hint : ((b.re.absUpper : ℝ) * (b.re.absUpper : ℝ) +
        (b.im.absUpper : ℝ) * (b.im.absUpper : ℝ)) ≤ (rNum : ℝ) * (rNum : ℝ) := by
      exact_mod_cast hsq
    rw [div_pow, div_pow, div_pow, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith only [hint]
  have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hle_sq : ‖z‖ ^ 2 ≤ ((rNum : ℝ) / (iScale : ℝ)) ^ 2 := by linarith only [hnorm_sq, hre2, him2, hsq_r]
  have hr_nn : (0 : ℝ) ≤ (rNum : ℝ) / (iScale : ℝ) := div_nonneg (Int.cast_nonneg hr) hs.le
  nlinarith only [hle_sq, norm_nonneg z, hr_nn]

/-- Evaluate a real polynomial given by its coefficient list `[c_0, c_1, ...]` via Horner's rule. -/
noncomputable def evalPoly : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

lemma evalPoly_eq_sum : ∀ (cs : List ℝ) (x : ℝ),
    evalPoly cs x = ∑ i : Fin cs.length, (cs[i.val]'i.isLt) * x ^ i.val
  | [], _ => by simp [evalPoly]
  | c :: cs, x => by
      simp only [evalPoly, evalPoly_eq_sum cs x]
      change c + x * ∑ i : Fin cs.length, (cs[i.val]'i.isLt) * x ^ i.val =
        ∑ i : Fin (cs.length + 1), ((c :: cs)[i.val]'i.isLt) * x ^ i.val
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, List.getElem_cons_zero, Fin.val_succ,
        List.getElem_cons_succ, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [pow_succ]; ring

/-- Evaluate an `IBox` polynomial via Horner's rule. -/
def evalPolyBox : List IBox → IBox → IBox
  | [], _ => IBox.ofInt 0
  | c :: cs, x => c.add (x.mulFast (evalPolyBox cs x))

lemma mem_evalPolyBox : ∀ (csB : List IBox) (cs : List ℝ) (xB : IBox) (x : ℝ)
    (hlen : csB.length = cs.length),
    xB.mem x →
    (∀ i (hi : i < csB.length), (csB[i]'hi).mem (cs[i]'(by omega))) →
    (evalPolyBox csB xB).mem (evalPoly cs x)
  | [], [], _, _, _, _, _ => by
      simpa only [evalPolyBox, evalPoly, Int.cast_zero] using IBox.mem_ofInt 0
  | cB :: csB, c :: cs, xB, x, hlen, hx, hmem => by
      have hlen' : csB.length = cs.length := by simp only [List.length_cons] at hlen; omega
      have hc : cB.mem c := hmem 0 (by simp)
      have hrest : ∀ i (hi : i < csB.length), (csB[i]'hi).mem (cs[i]'(by omega)) :=
        fun i hi => hmem (i + 1) (by simp; omega)
      have ih := mem_evalPolyBox csB cs xB x (by simp at hlen; omega) hx hrest
      exact IBox.mem_add hc (IBox.mem_mulFast hx ih)
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen
  | [], _ :: _, _, _, hlen, _, _ => by simp at hlen

/-- Exact integer shifted power sums `[∑_{j ∈ [a, b)} (j - jc)^0, ..., ∑_{j ∈ [a, b)} (j - jc)^P]`
computed in `O(log(b - a) + P^2)` via `powSumRec`. -/
def shiftedPowSums (a b jc P : ℕ) : List ℤ :=
  let ps := powSumRec P (b - a)
  let delta : ℤ := (a : ℤ) - (jc : ℤ)
  (List.range (P + 1)).map (fun p =>
    (List.range (p + 1)).foldl
      (fun acc r => acc + (Nat.choose p r : ℤ) * (delta ^ (p - r)) * ((ps.getD r 0 : ℕ) : ℤ)) 0)

lemma shiftedPowSums_length (a b jc P : ℕ) : (shiftedPowSums a b jc P).length = P + 1 := by
  simp [shiftedPowSums]

lemma shiftedPowSums_getD (a b jc P : ℕ) (hab : a ≤ b) {p : ℕ} (hp : p ≤ P) :
    ((shiftedPowSums a b jc P).getD p 0 : ℝ) =
      ∑ j ∈ Finset.Ico a b, ((j : ℝ) - (jc : ℝ)) ^ p := by
  unfold shiftedPowSums
  dsimp only
  set ps := powSumRec P (b - a)
  set delta : ℤ := (a : ℤ) - (jc : ℤ)
  have hlt : p < ((List.range (P + 1)).map (fun p =>
      (List.range (p + 1)).foldl
        (fun acc r => acc + (Nat.choose p r : ℤ) * (delta ^ (p - r)) * ((ps.getD r 0 : ℕ) : ℤ)) 0)).length := by
    simp; omega
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getElem_range]
  have hfold : ∀ m : ℕ, m ≤ p + 1 →
      (((List.range m).foldl
        (fun acc r => acc + (Nat.choose p r : ℤ) * (delta ^ (p - r)) * ((ps.getD r 0 : ℕ) : ℤ)) 0 : ℤ) : ℝ) =
      ∑ r ∈ Finset.range m, (Nat.choose p r : ℝ) * (((a : ℝ) - (jc : ℝ)) ^ (p - r)) *
        (∑ t ∈ Finset.range (b - a), (t : ℝ) ^ r) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ihm =>
        intro hm
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Int.cast_add, ihm (by omega), Finset.sum_range_succ]
        congr 1
        have hget : ps.getD m 0 = ∑ t ∈ Finset.range (b - a), t ^ m :=
          powSumRec_getD P (b - a) m (by omega)
        rw [hget]
        dsimp [delta]
        push_cast
        rfl
  rw [hfold (p + 1) le_rfl]
  have hIco : ∑ j ∈ Finset.Ico a b, ((j : ℝ) - (jc : ℝ)) ^ p =
      ∑ t ∈ Finset.range (b - a), (((a : ℝ) - (jc : ℝ)) + (t : ℝ)) ^ p := by
    refine Finset.sum_bij (fun j _ => j - a) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Ico] at hj₁ hj₂; omega
    · intro t ht; rw [Finset.mem_range] at ht
      exact ⟨a + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Ico] at hj
      have hcast : ((j - a : ℕ) : ℝ) = (j : ℝ) - (a : ℝ) := Nat.cast_sub hj.1
      rw [hcast]; ring
  rw [hIco]
  have hbin : ∀ t ∈ Finset.range (b - a),
      (((a : ℝ) - (jc : ℝ)) + (t : ℝ)) ^ p =
      ∑ r ∈ Finset.range (p + 1), (Nat.choose p r : ℝ) * (((a : ℝ) - (jc : ℝ)) ^ (p - r)) * (t : ℝ) ^ r := by
    intro t _
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    ring
  rw [Finset.sum_congr rfl hbin, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.mul_sum]

/-- Certified `n`-th scaled moment `∑_{j ∈ [a, b)} g j * ((j - jc)/W)^n` from a degree-`D`
polynomial approximation `|g j - evalPoly cs ((j - jc)/W)| ≤ err`. -/
def polyMomentBox (a b jc W n : ℕ) (csB : List IBox) (sps : List ℤ) (errInt : ℤ) : IBox :=
  let sumBox := (List.range csB.length).foldl (fun acc k =>
    let ck := csB.getD k (IBox.ofInt 0)
    let sp := sps.getD (k + n) 0
    let wPow : ℤ := ((W : ℤ) ^ (k + n))
    let term := ck.mulFast (IBox.ofRat sp wPow)
    acc.add term) (IBox.ofInt 0)
  sumBox.widen (((b - a : ℕ) : ℤ) * errInt)

lemma mem_polyMomentBox {a b jc W n P : ℕ} (hab : a ≤ b) (hW : 0 < W)
    (hdist : ∀ j ∈ Finset.Ico a b, |(j : ℝ) - (jc : ℝ)| ≤ (W : ℝ))
    (g : ℕ → ℝ) (cs : List ℝ) (csB : List IBox) (hlen : csB.length = cs.length)
    (hP : cs.length + n ≤ P + 1)
    (hcs : ∀ k (hk : k < csB.length), (csB[k]'hk).mem (cs[k]'(by omega)))
    {errInt : ℤ} (herr_nn : 0 ≤ errInt)
    (happrox : ∀ j ∈ Finset.Ico a b,
      |g j - evalPoly cs (((j : ℝ) - (jc : ℝ)) / (W : ℝ))| ≤ (errInt : ℝ) / (iScale : ℝ)) :
    (polyMomentBox a b jc W n csB (shiftedPowSums a b jc P) errInt).mem
      (∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n) := by
  unfold polyMomentBox
  dsimp only
  set sps := shiftedPowSums a b jc P
  have hWr_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  have hpoly_sum :
      (∑ j ∈ Finset.Ico a b, evalPoly cs (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) *
        (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n) =
      ∑ k ∈ Finset.range cs.length,
        (cs.getD k 0) * ((sps.getD (k + n) 0 : ℝ) / ((W : ℝ) ^ (k + n))) := by
    have h1' : ∀ j ∈ Finset.Ico a b,
        evalPoly cs (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n =
        ∑ k : Fin cs.length,
          (cs[k.val]'k.isLt) * (((j : ℝ) - (jc : ℝ)) ^ (k.val + n) / (W : ℝ) ^ (k.val + n)) := by
      intro j _
      rw [evalPoly_eq_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [mul_assoc, ← pow_add, div_pow]
    rw [Finset.sum_congr rfl h1', Finset.sum_comm]
    have hget : ∑ k : Fin cs.length, ∑ j ∈ Finset.Ico a b,
        (cs[k.val]'k.isLt) * (((j : ℝ) - (jc : ℝ)) ^ (k.val + n) / (W : ℝ) ^ (k.val + n)) =
        ∑ k : Fin cs.length, ∑ j ∈ Finset.Ico a b,
          (cs.getD k.val 0) * (((j : ℝ) - (jc : ℝ)) ^ (k.val + n) / (W : ℝ) ^ (k.val + n)) := by
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [List.getD_eq_getElem _ _ k.isLt]
    rw [hget]
    rw [Fin.sum_univ_eq_sum_range (fun k => ∑ j ∈ Finset.Ico a b, (cs.getD k 0) * (((j : ℝ) - (jc : ℝ)) ^ (k + n) / (W : ℝ) ^ (k + n)))]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    rw [← Finset.mul_sum, ← Finset.sum_div]
    rw [shiftedPowSums_getD a b jc P hab (by omega)]
  have hfold : ∀ m : ℕ, m ≤ csB.length →
      ((List.range m).foldl (fun acc k =>
        let ck := csB.getD k (IBox.ofInt 0)
        let sp := sps.getD (k + n) 0
        let wPow : ℤ := ((W : ℤ) ^ (k + n))
        acc.add (ck.mulFast (IBox.ofRat sp wPow))) (IBox.ofInt 0)).mem
      (∑ k ∈ Finset.range m, (cs.getD k 0) * ((sps.getD (k + n) 0 : ℝ) / ((W : ℝ) ^ (k + n)))) := by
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
        have hck : (csB.getD m (IBox.ofInt 0)).mem (cs.getD m 0) := by
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
          exact hcs m (by omega)
        have hwPow_pos : (0 : ℤ) < (W : ℤ) ^ (m + n) := pow_pos (Int.natCast_pos.mpr hW) (m + n)
        have hrat := IBox.mem_ofRat (sps.getD (m + n) 0) hwPow_pos
        have hcast : ((sps.getD (m + n) 0 : ℤ) : ℝ) / (((W : ℤ) ^ (m + n) : ℤ) : ℝ) =
            ((sps.getD (m + n) 0 : ℤ) : ℝ) / ((W : ℝ) ^ (m + n)) := by push_cast; rfl
        rw [hcast] at hrat
        exact IBox.mem_mulFast hck hrat
  have hmain := hfold csB.length le_rfl
  have hpoly_sum' : ∑ k ∈ Finset.range csB.length, (cs.getD k 0) * ((sps.getD (k + n) 0 : ℝ) / ((W : ℝ) ^ (k + n))) =
      ∑ j ∈ Finset.Ico a b, evalPoly cs (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n := by
    rw [hlen, ← hpoly_sum]
  rw [hpoly_sum'] at hmain
  have herr : |(∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n) -
      (∑ j ∈ Finset.Ico a b, evalPoly cs (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) *
        (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n)| ≤
      ((((b - a : ℕ) : ℤ) * errInt : ℤ) : ℝ) / (iScale : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.Ico a b,
            |g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n -
              evalPoly cs (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n|
        ≤ ∑ _j ∈ Finset.Ico a b, (errInt : ℝ) / (iScale : ℝ) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          rw [← sub_mul, abs_mul, abs_pow]
          have hle1 : |((j : ℝ) - (jc : ℝ)) / (W : ℝ)| ≤ 1 := by
            rw [abs_div, abs_of_pos hWr_pos, div_le_one hWr_pos]
            exact hdist j hj
          have hpow1 : |((j : ℝ) - (jc : ℝ)) / (W : ℝ)| ^ n ≤ 1 :=
            pow_le_one₀ (abs_nonneg _) hle1
          calc |g j - evalPoly cs (((j : ℝ) - (jc : ℝ)) / (W : ℝ))| *
                |((j : ℝ) - (jc : ℝ)) / (W : ℝ)| ^ n
              ≤ |g j - evalPoly cs (((j : ℝ) - (jc : ℝ)) / (W : ℝ))| * 1 :=
                mul_le_mul_of_nonneg_left hpow1 (abs_nonneg _)
            _ = |g j - evalPoly cs (((j : ℝ) - (jc : ℝ)) / (W : ℝ))| := mul_one _
            _ ≤ (errInt : ℝ) / (iScale : ℝ) := happrox j hj
      _ = ((b - a : ℕ) : ℝ) * ((errInt : ℝ) / (iScale : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ = ((((b - a : ℕ) : ℤ) * errInt : ℤ) : ℝ) / (iScale : ℝ) := by
          push_cast; ring
  exact IBox.mem_widen hmain herr

/-- Analytic geometric-series bound for `1 / (1 + a * t)` expanded around `t_c` of degree `D`. -/
lemma inv_linear_taylor_bound {a tc t r : ℝ} (ha : 0 ≤ a) (htc : 0 ≤ tc)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : a * |t - tc| / (1 + a * tc) ≤ r) (D : ℕ) :
    |1 / (1 + a * t) -
      ∑ k ∈ Finset.range D, (1 / (1 + a * tc)) * (-a / (1 + a * tc)) ^ k * (t - tc) ^ k| ≤
    (1 / (1 + a * tc)) * (r ^ D / (1 - r)) := by
  have hden_pos : 0 < 1 + a * tc := by nlinarith only [ha, htc]
  set x : ℝ := a * (t - tc) / (1 + a * tc)
  have hx_abs : |x| ≤ r := by
    dsimp [x]
    rw [abs_div, abs_mul, abs_of_nonneg ha, abs_of_pos hden_pos]
    exact hstep
  have h1x_pos : 0 < 1 + x := by
    have := (abs_le.mp hx_abs).1
    linarith only [this, hr1]
  have h1x_ne : 1 + x ≠ 0 := h1x_pos.ne'
  have hident : 1 / (1 + a * t) = (1 / (1 + a * tc)) * (1 / (1 + x)) := by
    dsimp [x]
    have hden_t : 1 + a * t = (1 + a * tc) * (1 + a * (t - tc) / (1 + a * tc)) := by
      field_simp [hden_pos.ne']; ring
    rw [hden_t]
    field_simp [hden_pos.ne', h1x_ne]
  have hsum_eq : ∑ k ∈ Finset.range D, (1 / (1 + a * tc)) * (-a / (1 + a * tc)) ^ k * (t - tc) ^ k =
      (1 / (1 + a * tc)) * ∑ k ∈ Finset.range D, (-x) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    dsimp [x]
    rw [mul_assoc, ← mul_pow]
    congr 2
    ring
  rw [hident, hsum_eq, ← mul_sub, abs_mul, abs_of_pos (div_pos one_pos hden_pos)]
  have hsub : 1 / (1 + x) - ∑ k ∈ Finset.range D, (-x) ^ k = (-x) ^ D / (1 + x) := by
    have hmul : (∑ k ∈ Finset.range D, (-x) ^ k) * (1 + x) = 1 - (-x) ^ D := by
      have h := geom_sum_mul_neg (-x) D
      have h1 : 1 - (-x) = 1 + x := by ring
      rw [h1] at h
      exact h
    rw [eq_div_iff h1x_ne, sub_mul, one_div_mul_cancel h1x_ne, hmul]
    ring
  rw [hsub, abs_div, abs_pow, abs_neg, abs_of_pos h1x_pos]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos one_pos hden_pos).le
  have hnum : |x| ^ D ≤ r ^ D := pow_le_pow_left₀ (abs_nonneg _) hx_abs D
  have hden_lb : 1 - r ≤ 1 + x := by linarith only [(abs_le.mp hx_abs).1]
  exact div_le_div₀ (pow_nonneg hr0 D) hnum (by linarith only [hr1]) hden_lb

/-- Analytic Taylor bound for `1 / (1 + a * t)^2` expanded around `t_c` of degree `D`. -/
lemma inv_linear_sq_taylor_bound {a tc t r : ℝ} (ha : 0 ≤ a) (htc : 0 ≤ tc)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : a * |t - tc| / (1 + a * tc) ≤ r) (D : ℕ) :
    |1 / (1 + a * t) ^ 2 -
      ∑ k ∈ Finset.range D, (1 / (1 + a * tc) ^ 2) * ((k + 1 : ℕ) : ℝ) * (-a / (1 + a * tc)) ^ k * (t - tc) ^ k| ≤
    (1 / (1 + a * tc) ^ 2) * (((D + 1 : ℕ) : ℝ) * r ^ D / (1 - r) ^ 2) := by
  have hden_pos : 0 < 1 + a * tc := by nlinarith only [ha, htc]
  set x : ℝ := a * (t - tc) / (1 + a * tc)
  have hx_abs : |x| ≤ r := by
    dsimp [x]
    rw [abs_div, abs_mul, abs_of_nonneg ha, abs_of_pos hden_pos]
    exact hstep
  have h1x_pos : 0 < 1 + x := by linarith only [(abs_le.mp hx_abs).1, hr1]
  have hident : 1 / (1 + a * t) ^ 2 = (1 / (1 + a * tc) ^ 2) * (1 / (1 + x) ^ 2) := by
    dsimp [x]
    have hden_t : 1 + a * t = (1 + a * tc) * (1 + a * (t - tc) / (1 + a * tc)) := by
      field_simp [hden_pos.ne']; ring
    rw [hden_t, mul_pow]
    field_simp [hden_pos.ne', h1x_pos.ne']
  have hsum_eq : ∑ k ∈ Finset.range D,
        (1 / (1 + a * tc) ^ 2) * ((k + 1 : ℕ) : ℝ) * (-a / (1 + a * tc)) ^ k * (t - tc) ^ k =
      (1 / (1 + a * tc) ^ 2) * ∑ k ∈ Finset.range D, ((k + 1 : ℕ) : ℝ) * (-x) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    dsimp [x]
    have hmul : (-a / (1 + a * tc)) ^ k * (t - tc) ^ k = (-x) ^ k := by
      rw [← mul_pow]; congr 1; dsimp [x]; ring
    rw [mul_assoc, mul_assoc, hmul]
  rw [hident, hsum_eq, ← mul_sub, abs_mul, abs_of_pos (div_pos one_pos (pow_pos hden_pos 2))]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos one_pos (pow_pos hden_pos 2)).le
  have hmul_sq : ∀ n : ℕ,
      (1 + x) ^ 2 * (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * (-x) ^ k) =
        1 - (-x) ^ n * (((n + 1 : ℕ) : ℝ) + (n : ℝ) * x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
        rw [Finset.sum_range_succ, mul_add, ihn]
        push_cast
        rw [pow_succ]
        ring
  have h1x2_pos : 0 < (1 + x) ^ 2 := sq_pos_of_pos h1x_pos
  have hrem : 1 / (1 + x) ^ 2 - ∑ k ∈ Finset.range D, ((k + 1 : ℕ) : ℝ) * (-x) ^ k =
      (-x) ^ D * (((D + 1 : ℕ) : ℝ) + (D : ℝ) * x) / (1 + x) ^ 2 := by
    rw [eq_div_iff h1x2_pos.ne', sub_mul, one_div_mul_cancel h1x2_pos.ne', mul_comm _ ((1 + x) ^ 2), hmul_sq D]
    ring
  rw [hrem, abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos h1x2_pos]
  have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hD1_nn : (0 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := Nat.cast_nonneg (D + 1)
  have hlin_nn : 0 ≤ ((D + 1 : ℕ) : ℝ) + (D : ℝ) * x := by
    have hx_gt : -1 < x := by linarith only [(abs_le.mp hx_abs).1, hr1]
    have hD1 : ((D + 1 : ℕ) : ℝ) = (D : ℝ) + 1 := by push_cast; ring
    rw [hD1]; nlinarith only [hD_nn, hx_gt]
  rw [abs_of_nonneg hlin_nn]
  have h1r_pos : 0 < 1 - r := by linarith only [hr1]
  have h1r2_pos : 0 < (1 - r) ^ 2 := sq_pos_of_pos h1r_pos
  have hpow : |x| ^ D ≤ r ^ D := pow_le_pow_left₀ (abs_nonneg _) hx_abs D
  have hfrac : (((D + 1 : ℕ) : ℝ) + (D : ℝ) * x) / (1 + x) ^ 2 ≤ ((D + 1 : ℕ) : ℝ) / (1 - r) ^ 2 := by
    rw [div_le_div_iff₀ h1x2_pos h1r2_pos]
    by_cases hx0 : x ≤ 0
    · have hnum : ((D + 1 : ℕ) : ℝ) + (D : ℝ) * x ≤ ((D + 1 : ℕ) : ℝ) := by nlinarith only [hD_nn, hx0]
      have hden : (1 - r) ^ 2 ≤ (1 + x) ^ 2 := by
        have h1 : 1 - r ≤ 1 + x := by linarith only [(abs_le.mp hx_abs).1]
        nlinarith only [h1r_pos, h1]
      exact mul_le_mul hnum hden h1r2_pos.le hD1_nn
    · push Not at hx0
      have h1r_le1 : (1 - r) ^ 2 ≤ 1 := by nlinarith only [hr0, hr1]
      have hnum : ((D + 1 : ℕ) : ℝ) + (D : ℝ) * x ≤ ((D + 1 : ℕ) : ℝ) * (1 + x) ^ 2 := by
        have hD1 : ((D + 1 : ℕ) : ℝ) = (D : ℝ) + 1 := by push_cast; ring
        rw [hD1]; nlinarith only [hD_nn, hx0, sq_nonneg x, mul_nonneg hD_nn hx0.le]
      nlinarith only [hlin_nn, h1r_le1, hnum]
  calc |x| ^ D * (((D + 1 : ℕ) : ℝ) + (D : ℝ) * x) / (1 + x) ^ 2
      = |x| ^ D * ((((D + 1 : ℕ) : ℝ) + (D : ℝ) * x) / (1 + x) ^ 2) := by ring
    _ ≤ r ^ D * (((D + 1 : ℕ) : ℝ) / (1 - r) ^ 2) :=
        mul_le_mul hpow hfrac (div_nonneg hlin_nn h1x2_pos.le) (pow_nonneg hr0 D)
    _ = ((D + 1 : ℕ) : ℝ) * r ^ D / (1 - r) ^ 2 := by ring

/-- Analytic Taylor bound for `1 - log (u / C)` around `u_c` of degree `D`. -/
lemma one_sub_log_taylor_bound {C uc u r : ℝ} (hC : 0 < C) (huc : 0 < uc)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hstep : |u - uc| / uc ≤ r) (D : ℕ) :
    |(1 - Real.log (u / C)) -
      ((1 - Real.log (uc / C)) -
        ∑ k ∈ Finset.range D, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * ((u - uc) / uc) ^ (k + 1))| ≤
    r ^ (D + 1) / (1 - r) := by
  set x : ℝ := (u - uc) / uc
  have hx_abs : |x| ≤ r := by
    dsimp [x]; rw [abs_div, abs_of_pos huc]; exact hstep
  have hx_lt1 : |x| < 1 := lt_of_le_of_lt hx_abs hr1
  have h1x_pos : 0 < 1 + x := by linarith only [(abs_le.mp hx_abs).1, hr1]
  have hu_eq : u / C = (uc / C) * (1 + x) := by
    dsimp [x]; field_simp [hC.ne', huc.ne']; ring
  have hlog : Real.log (u / C) = Real.log (uc / C) + Real.log (1 + x) := by
    rw [hu_eq, Real.log_mul (div_pos huc hC).ne' h1x_pos.ne']
  have hsub : (1 - Real.log (u / C)) -
      ((1 - Real.log (uc / C)) -
        ∑ k ∈ Finset.range D, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * x ^ (k + 1)) =
      -(Real.log (1 + x) - ∑ k ∈ Finset.range D, (-1 : ℝ) ^ k * x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
    rw [hlog]
    have hs : ∑ k ∈ Finset.range D, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * x ^ (k + 1) =
        ∑ k ∈ Finset.range D, (-1 : ℝ) ^ k * x ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hs]; ring
  rw [hsub, abs_neg]
  cases D with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, zero_add, pow_one]
      have h1r_pos : 0 < 1 - r := by linarith only [hr1]
      rw [abs_le]
      constructor
      · have hlog_neg : -Real.log (1 + x) ≤ -x / (1 + x) := by
          have h := Real.log_le_sub_one_of_pos (div_pos one_pos h1x_pos)
          rw [Real.log_div one_ne_zero h1x_pos.ne', Real.log_one, zero_sub] at h
          have heq : 1 / (1 + x) - 1 = -x / (1 + x) := by field_simp [h1x_pos.ne']; ring
          linarith only [h, heq]
        have hbd2 : -x / (1 + x) ≤ r / (1 - r) := by
          rw [div_le_div_iff₀ h1x_pos h1r_pos]
          have h1 : -x ≤ r := by linarith only [(abs_le.mp hx_abs).1]
          have h2 : 1 - r ≤ 1 + x := by linarith only [(abs_le.mp hx_abs).1]
          nlinarith only [h1, h2, hr0, h1r_pos]
        linarith only [hlog_neg, hbd2]
      · have hlog_pos : Real.log (1 + x) ≤ x := by
          have h := Real.log_le_sub_one_of_pos h1x_pos
          linarith only [h]
        have hxr : x ≤ r := (abs_le.mp hx_abs).2
        have hrr : r ≤ r / (1 - r) := by
          rw [le_div_iff₀ h1r_pos]
          nlinarith only [hr0, hr1]
        linarith only [hlog_pos, hxr, hrr]
  | succ P =>
      have hbd := log_one_add_sub_taylor_abs_le hx_lt1 P
      refine hbd.trans ?_
      have hnum : |x| ^ (P + 2) ≤ r ^ (P + 2) := pow_le_pow_left₀ (abs_nonneg _) hx_abs (P + 2)
      have h1r_pos : 0 < 1 - r := by linarith only [hr1]
      have hP2_ge1 : (1 : ℝ) ≤ ((P + 2 : ℕ) : ℝ) := by
        have : 1 ≤ P + 2 := by omega
        exact_mod_cast this
      have hden : 1 - r ≤ ((P + 2 : ℕ) : ℝ) * (1 - |x|) := by
        have h1 : 1 - r ≤ 1 - |x| := by linarith only [hx_abs]
        nlinarith only [h1, h1r_pos, hP2_ge1]
      exact div_le_div₀ (pow_nonneg hr0 (P + 2)) hnum h1r_pos hden

end TrialJPolyEngine

end PrimeGap186
