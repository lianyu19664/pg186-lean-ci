import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCapRunner
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertRadialPoly

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186 Complex

/-- Angular polynomial degree of each of the 11 basis functions. -/
def trialAngularDeg : Fin 11 → ℕ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 5 | ⟨5, _⟩ => 6
  | ⟨6, _⟩ => 4 | ⟨7, _⟩ => 5 | ⟨8, _⟩ => 6 | ⟨9, _⟩ => 6 | ⟨10, _⟩ => 6

/-- Every tuple in `pairTuples39 s₁ s₂` has `p.2.length ≤ 6`, entries `< 13`, and
`p.2.sum = trialAngularDeg s₁ + trialAngularDeg s₂`. -/
lemma pairTuples39_deg_sum (s₁ s₂ : Fin 11) :
    ∀ p ∈ pairTuples39 s₁ s₂, p.2.length ≤ 6 ∧ (∀ e ∈ p.2, e < 13) ∧
      p.2.sum = trialAngularDeg s₁ + trialAngularDeg s₂ := by
  revert s₁ s₂
  decide +kernel

/-- Tight complex exponential `exp(-7 * (jc - shift) / 20000) * rootOfUnity jM ^ (m * jc)`. -/
def cbExpNegRootTight (m jc shift : ℕ) : CBox :=
  let e := expNegTightBox (7 * (jc - shift)) 20000
  let rem : ℕ := (m * jc) % jM
  let th := IBox.pi.mulFast (IBox.ofRat (2 * (rem : ℤ)) (jM : ℤ))
  let cs := th.cosSinHalve 8
  CBox.ofPolar e cs.1 cs.2

lemma mem_cbExpNegRootTight {m jc shift : ℕ} (hsh : shift ≤ jc) (hjc : jc - shift ≤ 91428) :
    (cbExpNegRootTight m jc shift).mem
      (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (((jc - shift : ℕ) : ℝ) : ℂ)) * rootOfUnity jM ^ (m * jc)) := by
  unfold cbExpNegRootTight; dsimp only
  have hM : 0 < jM := by decide
  set rem : ℕ := (m * jc) % jM
  set θ : ℝ := Real.pi * (2 * (rem : ℝ) / (jM : ℝ))
  have he := mem_expNegTightBox (p := 7 * (jc - shift)) (q := 20000) (by decide) (by omega)
  have he' : (expNegTightBox (7 * (jc - shift)) 20000).mem (Real.exp (-(7 * ((jc - shift : ℕ) : ℝ)) / 20000)) := by
    convert he using 1; push_cast; ring
  have hθ_nn : 0 ≤ θ := by dsimp [θ]; positivity
  have hth : (IBox.pi.mulFast (IBox.ofRat (2 * (rem : ℤ)) (jM : ℤ))).mem θ := by
    refine IBox.mem_mulFast IBox.mem_pi ?_
    have hm := IBox.mem_ofRat (2 * (rem : ℤ)) (by decide : (0 : ℤ) < (jM : ℤ))
    convert hm using 1; push_cast; ring
  have hcs := IBox.mem_cosSinHalve 8 hθ_nn hth
  have hpolar := CBox.mem_ofPolar he' hcs.1 hcs.2
  have hval : Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (((jc - shift : ℕ) : ℝ) : ℂ)) * rootOfUnity jM ^ (m * jc) =
      Complex.exp (((-(7 * ((jc - shift : ℕ) : ℝ)) / 20000 : ℝ) : ℂ) + (θ : ℂ) * Complex.I) := by
    rw [rootOfUnity_pow_mod hM, rootOfUnity_pow, Complex.exp_add]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg Complex.exp ?_; push_cast; ring
    · refine congrArg Complex.exp ?_; dsimp [θ]; push_cast; ring
  rwa [hval]

/-- Scaled version of `mem_evalBlockFromBasis` when `z_jc` encloses `(s : ℂ) * exp(w * jc)` for `s ≥ 0`. -/
lemma mem_evalBlockFromBasis_scale {a b jc W Nt : ℕ} (hW : 0 < W)
    (hdist : ∀ j ∈ Finset.Ico a b, |(j : ℝ) - (jc : ℝ)| ≤ (W : ℝ))
    {g : ℕ → ℝ} {w : ℂ} {s : ℝ} (hs : 0 ≤ s) {z_jc : CBox}
    (hz : z_jc.mem ((s : ℂ) * Complex.exp (w * (jc : ℂ))))
    {basis : List CBox} (hblen : basis.length = Nt)
    (hbasis : ∀ n < Nt, (basis.getD n (CBox.ofIBox (IBox.ofInt 0))).mem
      ((w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ)))
    {moms : List IBox} (hmlen : Nt ≤ moms.length)
    (hmoms : ∀ n < Nt, (moms.getD n (IBox.ofInt 0)).mem
      (∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n))
    {err : ℤ}
    (herr : s * Real.exp (w.re * (jc : ℝ)) * (∑ j ∈ Finset.Ico a b, |g j|) *
      ((‖w‖ * (W : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (W : ℝ))) ≤
      (err : ℝ) / (iScale : ℝ)) :
    (evalBlockFromBasis z_jc moms basis err).mem
      ((s : ℂ) * ∑ j ∈ Finset.Ico a b, (g j : ℂ) * Complex.exp (w * (j : ℂ))) := by
  have hWr : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  have hdot : ((List.zipWith (fun b m => b.mulIBox m) basis moms).foldl CBox.add (CBox.ofIBox (IBox.ofInt 0))).mem
      (∑ n ∈ Finset.range Nt, ((w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ)) *
        ((∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n : ℝ) : ℂ)) := by
    have hlen_zip : (List.zipWith (fun b m => b.mulIBox m) basis moms).length = Nt := by
      rw [List.length_zipWith, hblen]; omega
    have hfold : ∀ (k : ℕ) (hk : k ≤ Nt),
        (((List.zipWith (fun b m => b.mulIBox m) basis moms).take k).foldl CBox.add (CBox.ofIBox (IBox.ofInt 0))).mem
          (∑ n ∈ Finset.range k, ((w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ)) *
            ((∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n : ℝ) : ℂ)) := by
      intro k
      induction k with
      | zero =>
        intro _; simpa using CBox.mem_ofIBox (IBox.mem_ofInt 0)
      | succ k ih =>
        intro hk
        have hklt : k < (List.zipWith (fun b m => b.mulIBox m) basis moms).length := by omega
        rw [List.take_succ_eq_append_getElem hklt, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
        have hprev := ih (by omega)
        have hitem : ((List.zipWith (fun (b : CBox) (m : IBox) => b.mulIBox m) basis moms)[k]'hklt).mem
            (((w * (W : ℂ)) ^ k / (Nat.factorial k : ℂ)) *
              ((∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ k : ℝ) : ℂ)) := by
          rw [List.getElem_zipWith]
          have hb := hbasis k (by omega)
          have hm := hmoms k (by omega)
          rw [List.getD_eq_getElem _ _ (by omega)] at hb hm
          rw [mul_comm]
          exact CBox.mem_mulIBox hm hb
        exact CBox.mem_add hprev hitem
    have hfull := hfold Nt le_rfl
    rwa [List.take_of_length_le hlen_zip.le] at hfull
  have hmain := CBox.mem_mulFast hz hdot
  have htrunc : ‖(s : ℂ) * ∑ j ∈ Finset.Ico a b, (g j : ℂ) * Complex.exp (w * (j : ℂ)) -
      ((s : ℂ) * Complex.exp (w * (jc : ℂ))) *
        (∑ n ∈ Finset.range Nt, ((w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ)) *
          ((∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n : ℝ) : ℂ))‖ ≤
      (err : ℝ) / (iScale : ℝ) := by
    have hfac : (s : ℂ) * ∑ j ∈ Finset.Ico a b, (g j : ℂ) * Complex.exp (w * (j : ℂ)) -
        ((s : ℂ) * Complex.exp (w * (jc : ℂ))) *
          (∑ n ∈ Finset.range Nt, ((w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ)) *
            ((∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n : ℝ) : ℂ)) =
        (s : ℂ) * Complex.exp (w * (jc : ℂ)) *
          ∑ j ∈ Finset.Ico a b, (g j : ℂ) *
            (Complex.exp (w * (((j : ℝ) - (jc : ℝ)) : ℂ)) -
              ∑ n ∈ Finset.range Nt, (w * (((j : ℝ) - (jc : ℝ)) : ℂ)) ^ n / (Nat.factorial n : ℂ)) := by
      have hswap : ∑ n ∈ Finset.range Nt, ((w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ)) *
            ((∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n : ℝ) : ℂ) =
          ∑ j ∈ Finset.Ico a b, (g j : ℂ) *
            ∑ n ∈ Finset.range Nt, (w * (((j : ℝ) - (jc : ℝ)) : ℂ)) ^ n / (Nat.factorial n : ℂ) := by
        simp_rw [Complex.ofReal_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun n _ => ?_
        push_cast
        have hWne : (W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
        rw [mul_pow, div_pow, mul_pow]
        field_simp [hWne]
      rw [hswap, mul_assoc (s : ℂ) (Complex.exp (w * (jc : ℂ))), ← mul_sub, mul_assoc (s : ℂ)]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hexp : Complex.exp (w * (jc : ℂ)) * Complex.exp (w * (((j : ℝ) - (jc : ℝ)) : ℂ)) =
          Complex.exp (w * (j : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [← hexp]; ring
    rw [hfac, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
      Complex.norm_exp, show (w * (jc : ℂ)).re = w.re * (jc : ℝ) by simp [Complex.mul_re]]
    have hsum_bd : ‖∑ j ∈ Finset.Ico a b, (g j : ℂ) *
        (Complex.exp (w * (((j : ℝ) - (jc : ℝ)) : ℂ)) -
          ∑ n ∈ Finset.range Nt, (w * (((j : ℝ) - (jc : ℝ)) : ℂ)) ^ n / (Nat.factorial n : ℂ))‖ ≤
        (∑ j ∈ Finset.Ico a b, |g j|) *
          ((‖w‖ * (W : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (W : ℝ))) := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have harg_le : ‖w * (((j : ℝ) - (jc : ℝ)) : ℂ)‖ ≤ ‖w‖ * (W : ℝ) := by
        rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hdist j hj) (norm_nonneg _)
      exact complex_exp_sub_sum_le harg_le Nt
    calc s * Real.exp (w.re * (jc : ℝ)) * ‖∑ j ∈ Finset.Ico a b, _‖
        ≤ s * Real.exp (w.re * (jc : ℝ)) * ((∑ j ∈ Finset.Ico a b, |g j|) *
            ((‖w‖ * (W : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (W : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsum_bd (mul_nonneg hs (Real.exp_nonneg _))
      _ = s * Real.exp (w.re * (jc : ℝ)) * (∑ j ∈ Finset.Ico a b, |g j|) *
            ((‖w‖ * (W : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (W : ℝ))) := by ring
      _ ≤ (err : ℝ) / (iScale : ℝ) := herr
  unfold evalBlockFromBasis
  exact CBox.mem_widen hmain htrunc

/-- Single-block soundness for `evalPBlockDegsAux` with `10^e` scaling, `expNegTightBox`,
`cbExpNegRootTight`, and exponential shift `shift`. -/
lemma mem_evalPBlockDegsAuxTight10 {a b jc m Nt shift : ℕ}
    (hm : m < 112) (hsh : shift ≤ jc) (hjc : jc - shift ≤ 91428) (hNt : Nt + 13 ≤ 37)
    (hdist : ∀ j ∈ Finset.Ico a b, |(j : ℝ) - (jc : ℝ)| ≤ (1400 : ℝ))
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j)
    {moms : List IBox} (hmlen : moms.length = 36)
    (hmoms : ∀ r < 36, (moms.getD r (IBox.ofInt 0)).mem
      (∑ j ∈ Finset.Ico a b, (8 * f j) * (((j : ℝ) - (jc : ℝ)) / 1400) ^ r)) :
    let uBox := expArgNegBox jM m 1400 jSigmaNum jSigmaDen
    let basis := evalCBasis uBox Nt
    let z_jc := cbExpNegRootTight m jc shift
    let expNeg := expNegTightBox (7 * (jc - shift)) 20000
    let cBox := IBox.ofRat (10 * (2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)
    let dBox := IBox.ofRat (10 * 1400 * 2742997) 258046918656
    (evalPBlockDegsAux basis z_jc (jRemBox1400Iter m Nt) expNeg cBox dBox 13 moms).length = 13 ∧
    ∀ e < 13, ((evalPBlockDegsAux basis z_jc (jRemBox1400Iter m Nt) expNeg cBox dBox 13 moms).getD e
      (CBox.ofIBox (IBox.ofInt 0))).mem
      ((Real.exp ((7 / 20000 : ℝ) * (shift : ℝ)) : ℂ) *
        ∑ j ∈ Finset.Ico a b, (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ e : ℝ) : ℂ) *
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) := by
  set w : ℂ := (-((7 / 20000 : ℝ)) : ℝ) + ((2 * Real.pi * (m : ℝ) / (jM : ℝ)) : ℝ) * Complex.I
  set uBox := expArgNegBox jM m 1400 jSigmaNum jSigmaDen
  set basis := evalCBasis uBox Nt
  set z_jc := cbExpNegRootTight m jc shift
  set expNeg := expNegTightBox (7 * (jc - shift)) 20000
  set cBox := IBox.ofRat (10 * (2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)
  set dBox := IBox.ofRat (10 * 1400 * 2742997) 258046918656
  set s : ℝ := Real.exp ((7 / 20000 : ℝ) * (shift : ℝ))
  have hs_nn : 0 ≤ s := Real.exp_nonneg _
  have hu : uBox.mem (w * (1400 : ℂ)) := by
    have h := mem_expArgNegBox (M := jM) (m := m) (W := 1400) (sigmaNum := jSigmaNum) (sigmaDen := jSigmaDen) (by decide) (by decide)
    convert h using 1; dsimp [w, jSigmaNum, jSigmaDen]; push_cast; ring
  have hbas := mem_evalCBasis hu Nt
  have hw_exp : ∀ j : ℕ, Complex.exp (w * (j : ℂ)) =
      Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j) := by
    intro j
    have h := exp_neg_root_pow_eq jM m j (7 / 20000 : ℝ)
    rw [mul_pow, ← Complex.exp_nat_mul, ← pow_mul] at h
    have h1 : Complex.exp (w * (j : ℂ)) =
        Complex.exp ((-((7 / 20000 : ℝ) : ℂ) + (2 * Real.pi * (m : ℝ) / (jM : ℝ) : ℝ) * Complex.I) * (j : ℂ)) := by
      dsimp [w]; congr 1
    rw [h1, ← h, mul_comm (j : ℂ)]
  have hz : z_jc.mem ((s : ℂ) * Complex.exp (w * (jc : ℂ))) := by
    have h : z_jc.mem (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (((jc - shift : ℕ) : ℝ) : ℂ)) * rootOfUnity jM ^ (m * jc)) :=
      mem_cbExpNegRootTight (m := m) hsh hjc
    have hval : (s : ℂ) * Complex.exp (w * (jc : ℂ)) =
        Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (((jc - shift : ℕ) : ℝ) : ℂ)) * rootOfUnity jM ^ (m * jc) := by
      rw [hw_exp jc, ← mul_assoc]
      congr 1
      dsimp only [s]
      rw [Complex.ofReal_exp, ← Complex.exp_add, Nat.cast_sub hsh]
      congr 1
      push_cast; ring
    rw [hval]
    exact h
  have hexpNeg : expNeg.mem (s * Real.exp (w.re * (jc : ℝ))) := by
    have h := mem_expNegTightBox (p := 7 * (jc - shift)) (q := 20000) (by decide) (by omega)
    convert h using 1
    have hsub : ((jc - shift : ℕ) : ℝ) = (jc : ℝ) - (shift : ℝ) := Nat.cast_sub hsh
    dsimp [s, w]; rw [← Real.exp_add, Nat.cast_mul, hsub]; congr 1; simp; ring
  have hc_m : cBox.mem (10 * (trialCellMidpoint jc : ℝ)) := by
    have h := IBox.mem_ofRat (10 * (2 * (jc : ℤ) + 1) * 2742997) (by decide : (0 : ℤ) < 2 * 258046918656)
    convert h using 1; unfold trialCellMidpoint trialMesh; push_cast; ring
  have hd_m : dBox.mem (10 * (1400 : ℝ) * (trialMesh : ℝ)) := by
    have h := IBox.mem_ofRat (10 * 1400 * 2742997) (by decide : (0 : ℤ) < 258046918656)
    convert h using 1; unfold trialMesh; push_cast; ring
  have hmid_eq : ∀ j : ℕ, 10 * (trialCellMidpoint jc : ℝ) + (10 * (1400 : ℝ) * (trialMesh : ℝ)) * (((j : ℝ) - (jc : ℝ)) / 1400) =
      10 * (trialCellMidpoint j : ℝ) := by
    intro j; unfold trialCellMidpoint trialMesh; push_cast; ring
  rcases mem_jRemBox1400Iter (m := m) (Nt := Nt) hm with ⟨Brem, hBrem_le, hBrem_mem⟩
  have hstep : ∀ (rem e0 : ℕ) (ms : List IBox),
      Nt + rem ≤ ms.length + 1 → rem ≤ ms.length →
      (∀ r < ms.length, (ms.getD r (IBox.ofInt 0)).mem
        (∑ j ∈ Finset.Ico a b, ((8 * f j) * (10 * (trialCellMidpoint j : ℝ)) ^ e0) * (((j : ℝ) - (jc : ℝ)) / 1400) ^ r)) →
      (evalPBlockDegsAux basis z_jc (jRemBox1400Iter m Nt) expNeg cBox dBox rem ms).length = rem ∧
      ∀ k < rem, ((evalPBlockDegsAux basis z_jc (jRemBox1400Iter m Nt) expNeg cBox dBox rem ms).getD k
        (CBox.ofIBox (IBox.ofInt 0))).mem
        ((s : ℂ) * ∑ j ∈ Finset.Ico a b, (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ (e0 + k) : ℝ) : ℂ) *
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) := by
    intro rem
    induction rem with
    | zero => intro e0 ms _ _ _; exact ⟨rfl, fun k hk => by omega⟩
    | succ r ih =>
      intro e0 ms hlen hrem_le hms
      have hms_pos : 0 < ms.length := by omega
      have hNt_le : Nt ≤ ms.length := by omega
      have hm0 := hms 0 hms_pos
      have hm0_abs : ∑ j ∈ Finset.Ico a b, |(8 * f j) * (10 * (trialCellMidpoint j : ℝ)) ^ e0| ≤
          ((ms.getD 0 (IBox.ofInt 0)).absHi : ℝ) / (iScale : ℝ) := by
        have hnn : ∀ j ∈ Finset.Ico a b, 0 ≤ (8 * f j) * (10 * (trialCellMidpoint j : ℝ)) ^ e0 := fun j _ =>
          mul_nonneg (mul_nonneg (by norm_num) (hf_nn j)) (pow_nonneg (mul_nonneg (by norm_num) (by unfold trialCellMidpoint trialMesh; positivity)) _)
        have hsum_eq : ∑ j ∈ Finset.Ico a b, |(8 * f j) * (10 * (trialCellMidpoint j : ℝ)) ^ e0| =
            ∑ j ∈ Finset.Ico a b, ((8 * f j) * (10 * (trialCellMidpoint j : ℝ)) ^ e0) * (((j : ℝ) - (jc : ℝ)) / 1400) ^ 0 := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [abs_of_nonneg (hnn j hj), pow_zero, mul_one]
        rw [hsum_eq]
        exact (le_abs_self _).trans (IBox.abs_le_absHi hm0)
      have hm0_box : (IBox.mk 0 (ms.getD 0 (IBox.ofInt 0)).absHi).mem
          (∑ j ∈ Finset.Ico a b, |(8 * f j) * (10 * (trialCellMidpoint j : ℝ)) ^ e0|) :=
        ⟨by simp only [Int.cast_zero, zero_div]; exact Finset.sum_nonneg (fun j _ => abs_nonneg _), hm0_abs⟩
      have herr_mem := IBox.mem_mulFast (IBox.mem_mulFast hBrem_mem hexpNeg) hm0_box
      have herr_le : s * Real.exp (w.re * (jc : ℝ)) * (∑ j ∈ Finset.Ico a b, |(8 * f j) * (10 * (trialCellMidpoint j : ℝ)) ^ e0|) *
          ((‖w‖ * (1400 : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (1400 : ℝ))) ≤
          ((((jRemBox1400Iter m Nt).mulFast expNeg).mulFast (IBox.mk 0 (ms.getD 0 (IBox.ofInt 0)).absHi)).hi : ℝ) / (iScale : ℝ) := by
        have hnn_fac : 0 ≤ s * Real.exp (w.re * (jc : ℝ)) * (∑ j ∈ Finset.Ico a b, |(8 * f j) * (10 * (trialCellMidpoint j : ℝ)) ^ e0|) :=
          mul_nonneg (mul_nonneg hs_nn (Real.exp_nonneg _)) (Finset.sum_nonneg (fun j _ => abs_nonneg _))
        have h1 := mul_le_mul_of_nonneg_left hBrem_le hnn_fac
        have h2 := herr_mem.2
        linarith only [h1, h2]
      have hhead := mem_evalBlockFromBasis_scale (a := a) (b := b) (jc := jc) (W := 1400) (Nt := Nt)
        (by decide) hdist (g := fun j => (8 * f j) * (10 * (trialCellMidpoint j : ℝ)) ^ e0) (w := w) hs_nn hz
        hbas.1 hbas.2 hNt_le (fun n hn => hms n (lt_of_lt_of_le hn hNt_le)) herr_le
      have hhead_eq : ∑ j ∈ Finset.Ico a b, ((((8 * f j) * (10 * (trialCellMidpoint j : ℝ)) ^ e0 : ℝ) : ℂ) * Complex.exp (w * (j : ℂ))) =
          ∑ j ∈ Finset.Ico a b, (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ (e0 + 0) : ℝ) : ℂ) *
            (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j)) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [add_zero]; congr 1; exact hw_exp j
      rw [hhead_eq] at hhead
      have hlen_step := length_stepLinearMoms cBox dBox ms
      have hstep_m := mem_stepLinearMoms hc_m hd_m (fun k hk => by
        rw [← List.getD_eq_getElem _ (IBox.ofInt 0) hk]; exact hms k hk)
      have hnext_hms : ∀ k < (stepLinearMoms cBox dBox ms).length,
          ((stepLinearMoms cBox dBox ms).getD k (IBox.ofInt 0)).mem
            (∑ j ∈ Finset.Ico a b, ((8 * f j) * (10 * (trialCellMidpoint j : ℝ)) ^ (e0 + 1)) * (((j : ℝ) - (jc : ℝ)) / 1400) ^ k) := by
        intro k hk
        have hm_k := hstep_m k hk
        rw [List.getD_eq_getElem _ _ hk]
        convert hm_k using 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [pow_succ, hmid_eq j]; ring
      have htail := ih (e0 + 1) (stepLinearMoms cBox dBox ms) (by omega) (by omega) hnext_hms
      refine ⟨by simp [evalPBlockDegsAux, htail.1], fun k hk => ?_⟩
      cases k with
      | zero => simpa [evalPBlockDegsAux] using hhead
      | succ k' =>
        have hk'' : k' < r := by omega
        have ht := htail.2 k' hk''
        have heq : e0 + 1 + k' = e0 + (k' + 1) := by omega
        rw [heq] at ht
        simpa [evalPBlockDegsAux] using ht
  have hres := hstep 13 0 moms (by omega) (by omega) (fun r hr => by simpa [pow_zero, mul_one] using hmoms r (hmlen ▸ hr))
  exact ⟨hres.1, fun e he => by simpa [zero_add] using hres.2 e he⟩

/-- Fold `10^e`-scaled `W = 1400` raw-moment blocks with exponential shift `shift` and `expNegTightBox`. -/
def evalPBlocksFoldTight10 (m Nt shift : ℕ)
    (blocks : List (ℕ × ℕ × ℕ × List IBox)) (init : List CBox) : List CBox :=
  let uBox := expArgNegBox jM m 1400 jSigmaNum jSigmaDen
  let basis := evalCBasis uBox Nt
  let remBox := jRemBox1400Iter m Nt
  let dBox := IBox.ofRat (10 * 1400 * 2742997) 258046918656
  blocks.foldl (fun acc blk =>
    let jc := blk.2.2.1
    let moms := blk.2.2.2
    let eSh := expNegTightBox (7 * (jc - shift)) 20000
    let z_jc := cbExpNegRootTight m jc shift
    let cBox := IBox.ofRat (10 * (2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)
    let blkRes := evalPBlockDegsAux basis z_jc remBox eSh cBox dBox 13 moms
    List.zipWith CBox.add acc blkRes) init

/-- Full `10^e`-scaled evaluator for `Q_e(z_m) = 10^e * 8 * P_e(z_m)` on `[0, N_tr)` using
`pCommonBlocks15` (shift `0`) and `tailBlocks` (shift `35265`, multiplied once by `exp(-σ * 35265)`). -/
def evalCapPeMain10 (m : ℕ) (tailBlocks : List (ℕ × ℕ × ℕ × List IBox)) : List CBox :=
  let z13 := List.replicate 13 (CBox.ofIBox (IBox.ofInt 0))
  let cRes := evalPBlocksFoldTight10 m 24 0 pCommonBlocks15 z13
  let tSh := evalPBlocksFoldTight10 m 24 35265 tailBlocks z13
  let eShift := expNegTightBox (7 * 35265) 20000
  let tRes := tSh.map (fun z => ⟨z.re.mulFast eShift, z.im.mulFast eShift⟩)
  List.zipWith CBox.add cRes tRes

/-- Unwidened `evalCapPeMidFull` (`Nt = 30`, `numDegs = 7`) for `tailBlocks` covering `[35265, N_tr)`. -/
def evalCapPeMidFull (m : ℕ) (tailBlocks : List (ℕ × ℕ × ℕ × List IBox)) : List CBox :=
  let zero7 := List.replicate 7 (CBox.ofIBox (IBox.ofInt 0))
  let pCommon := evalPBlocksFoldIter m 30 7 pCommonBlocks15 zero7
  evalPBlocksFoldIter m 30 7 tailBlocks pCommon

/-- Evaluate the `11 × 11` `Psi` matrix from `10^e`-scaled `Q_e = 10^e * 8 * P_e` by dividing
each `(s₁, s₂)` entry by `10^(trialAngularDeg s₁ + trialAngularDeg s₂)`. -/
def evalPsiMat10 (Q : List CBox) : List (List CBox) :=
  let q0_33 := (Q.getD 0 (CBox.ofIBox (IBox.ofInt 0))).pow 33
  (List.finRange 11).map (fun s₁ =>
    (List.finRange 11).map (fun s₂ =>
      (evalPairAngularBox Q q0_33 s₁ s₂).divNat (10 ^ (trialAngularDeg s₁ + trialAngularDeg s₂))))

lemma mem_evalBlockGenPoly39Box_scaled10 {N_tr : ℕ} {f : ℕ → ℝ} {z : ℂ}
    {Q_boxes : List CBox} {q0_33 : CBox}
    (hQ : ∀ e, e < 13 → (Q_boxes.getD e (CBox.ofIBox (IBox.ofInt 0))).mem
      (((10 : ℝ) ^ e : ℂ) * shellGenPolyN N_tr f e z))
    (hq33 : q0_33.mem (shellGenPolyN N_tr f 0 z ^ 33))
    {B : List ℕ} (hB_len : B.length ≤ 6) (hB_lt : ∀ e ∈ B, e < 13) :
    (evalBlockGenPoly39Box Q_boxes q0_33 B).mem
      (((10 : ℝ) ^ B.sum : ℂ) * blockGenPoly39 N_tr f B z) := by
  unfold evalBlockGenPoly39Box blockGenPoly39; dsimp only
  have hprod : ∀ (L : List ℕ) (acc : CBox) (accVal : ℂ),
      (∀ e ∈ L, e < 13) → acc.mem accVal →
      (L.foldl (fun a e => a.mulFast (Q_boxes.getD e (CBox.ofIBox (IBox.ofInt 0)))) acc).mem
        (accVal * (((10 : ℝ) ^ L.sum : ℂ) * (L.map (fun e => shellGenPolyN N_tr f e z)).prod)) := by
    intro L
    induction L with
    | nil =>
      intro acc accVal _ hacc
      simpa only [List.foldl_nil, List.sum_nil, pow_zero, Complex.ofReal_one, List.map_nil, List.prod_nil, mul_one] using hacc
    | cons e rest ih =>
      intro acc accVal hL hacc
      simp only [List.foldl_cons, List.sum_cons, List.map_cons, List.prod_cons, pow_add]
      have he := hQ e (hL e (by simp))
      have hstep := ih (acc.mulFast (Q_boxes.getD e (CBox.ofIBox (IBox.ofInt 0))))
        (accVal * (((10 : ℝ) ^ e : ℂ) * shellGenPolyN N_tr f e z))
        (fun x hx => hL x (by simp [hx])) (CBox.mem_mulFast hacc he)
      convert hstep using 1; push_cast; ring
  have h1 := hprod B (CBox.ofIBox (IBox.ofInt 1)) 1 hB_lt
    (by simpa only [Int.cast_one, Complex.ofReal_one] using CBox.mem_ofIBox (IBox.mem_ofInt 1))
  rw [one_mul] at h1
  have hq0 : (Q_boxes.getD 0 (CBox.ofIBox (IBox.ofInt 0))).mem (shellGenPolyN N_tr f 0 z) := by
    simpa using hQ 0 (by decide)
  have h2 := CBox.mem_powFast hq0 (6 - B.length)
  have h3 := CBox.mem_mulFast (CBox.mem_mulFast h1 h2) hq33
  have hexp : 39 - B.length = (6 - B.length) + 33 := by omega
  rw [hexp, pow_add]
  convert h3 using 1; ring

lemma mem_psiMatLookup_evalPsiMat10 {N_tr : ℕ} {f : ℕ → ℝ} {z : ℂ}
    {Q_boxes : List CBox}
    (hQ : ∀ e, e < 13 → (Q_boxes.getD e (CBox.ofIBox (IBox.ofInt 0))).mem
      (((10 : ℝ) ^ e : ℂ) * shellGenPolyN N_tr f e z))
    (s₁ s₂ : Fin 11) :
    (psiMatLookup (evalPsiMat10 Q_boxes) s₁ s₂).mem
      (((pairTuples39 s₁ s₂).map (fun p =>
        (p.1 : ℂ) * blockGenPoly39 N_tr f p.2 z)).sum) := by
  have hq0 : (Q_boxes.getD 0 (CBox.ofIBox (IBox.ofInt 0))).mem (shellGenPolyN N_tr f 0 z) := by
    simpa using hQ 0 (by decide)
  have hq33 : ((Q_boxes.getD 0 (CBox.ofIBox (IBox.ofInt 0))).pow 33).mem
      (shellGenPolyN N_tr f 0 z ^ 33) := CBox.mem_pow hq0 33
  have hdeg := pairTuples39_deg_sum s₁ s₂
  have hfold : ∀ (L : List (ℕ × List ℕ)) (acc : CBox) (accVal : ℂ),
      (∀ p ∈ L, p.2.length ≤ 6 ∧ (∀ e ∈ p.2, e < 13) ∧
        p.2.sum = trialAngularDeg s₁ + trialAngularDeg s₂) →
      acc.mem accVal →
      (L.foldl (fun a p =>
        a.add ((CBox.ofIBox (IBox.ofInt (p.1 : ℤ))).mulFast
          (evalBlockGenPoly39Box Q_boxes ((Q_boxes.getD 0 (CBox.ofIBox (IBox.ofInt 0))).pow 33) p.2))) acc).mem
        (accVal + (((10 : ℝ) ^ (trialAngularDeg s₁ + trialAngularDeg s₂) : ℂ) *
          (L.map (fun p => (p.1 : ℂ) * blockGenPoly39 N_tr f p.2 z)).sum)) := by
    intro L
    induction L with
    | nil =>
      intro acc accVal _ hacc
      simpa only [List.foldl_nil, List.map_nil, List.sum_nil, mul_zero, add_zero] using hacc
    | cons p ps ih =>
      intro acc accVal hL hacc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hp := hL p (by simp)
      have hbg := mem_evalBlockGenPoly39Box_scaled10 hQ hq33 hp.1 hp.2.1
      rw [hp.2.2] at hbg
      have hc : (CBox.ofIBox (IBox.ofInt (p.1 : ℤ))).mem (p.1 : ℂ) := by
        simpa only [Int.cast_natCast, Complex.ofReal_natCast] using CBox.mem_ofIBox (IBox.mem_ofInt (p.1 : ℤ))
      have hterm := CBox.mem_mulFast hc hbg
      have hrec := ih _ _ (fun q hq => hL q (by simp [hq])) (CBox.mem_add hacc hterm)
      convert hrec using 1; ring
  have hraw := hfold (pairTuples39 s₁ s₂) (CBox.ofIBox (IBox.ofInt 0)) 0 hdeg
    (by simpa using CBox.mem_ofIBox (IBox.mem_ofInt 0))
  rw [zero_add] at hraw
  have h10pos : 0 < 10 ^ (trialAngularDeg s₁ + trialAngularDeg s₂) := by positivity
  have hdiv := CBox.mem_divNat h10pos hraw
  unfold psiMatLookup evalPsiMat10
  have h1 : s₁.1 < ((List.finRange 11).map (fun s₁ =>
      (List.finRange 11).map (fun s₂ =>
        (evalPairAngularBox Q_boxes ((Q_boxes.getD 0 (CBox.ofIBox (IBox.ofInt 0))).pow 33) s₁ s₂).divNat
          (10 ^ (trialAngularDeg s₁ + trialAngularDeg s₂))))).length := by simp [s₁.2]
  rw [List.getD_eq_getElem _ _ h1, List.getElem_map, List.getElem_finRange]
  rw [List.getD_eq_getElem _ _ (by simp [s₂.2]), List.getElem_map, List.getElem_finRange]
  simp only [Fin.cast_mk, Fin.eta]
  unfold evalPairAngularBox
  convert hdiv using 1
  push_cast
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num : (10 : ℂ) ≠ 0))]

/-- Evaluate `∑_{(m, Q_m)} c_m * Re(evalHankelBlockBox ...)` over a list of `(m, Q_m)` pairs
using `10^e`-scaled `evalPsiMat10`, sharing `sps` across all frequencies in the chunk. -/
def evalBlockMChunk10 (a b rc W L Nt P : ℕ) (maskBox : IBox)
    (pBox : Fin 11 → List IBox) (err : Fin 11 → ℤ)
    (ms : List (ℕ × List CBox)) : IBox :=
  let sps := shiftedPowSums a b rc P
  ms.foldl (fun acc pair =>
    let m := pair.1
    let Q := pair.2
    let psiMat := evalPsiMat10 Q
    let EBox := evalRBlockPowListBox a b rc W L Nt m sps
    let term := evalHankelBlockBox a b L maskBox pBox err (psiMatLookup psiMat) EBox
    let coeff := if m == 0 then IBox.ofInt 1 else IBox.ofInt 2
    acc.add (coeff.mulFast term.re)) (IBox.ofInt 0)

/-- Evaluate `∑_{(m, Q_m)} c_m * Re(evalHankelDiffBlockBox ...)` over a list of `(m, Q_m)` pairs
using `10^e`-scaled `evalPsiMat10`, sharing `sps` across all frequencies in the chunk. -/
def evalDiffBlockMChunk10 (a b rc W L Nt P : ℕ) (maskBox : IBox)
    (pABox pBBox : Fin 11 → List IBox) (errA errB : Fin 11 → ℤ)
    (ms : List (ℕ × List CBox)) : IBox :=
  let sps := shiftedPowSums a b rc P
  ms.foldl (fun acc pair =>
    let m := pair.1
    let Q := pair.2
    let psiMat := evalPsiMat10 Q
    let EBox := evalRBlockPowListBox a b rc W L Nt m sps
    let term := evalHankelDiffBlockBox a b L maskBox pABox pBBox errA errB (psiMatLookup psiMat) EBox
    let coeff := if m == 0 then IBox.ofInt 1 else IBox.ofInt 2
    acc.add (coeff.mulFast term.re)) (IBox.ofInt 0)

theorem mem_evalBlockMChunk10 {a b rc W L Nt P N_tr : ℕ}
    (hab : a ≤ b) (hW : 0 < W) (hb : b ≤ 98264) (hrc : rc ≤ 98264) (hW_le : W ≤ 1400)
    (hP : 2 * L + Nt ≤ P + 1)
    (hdist : ∀ r ∈ Finset.Ico a b, |(r : ℝ) - (rc : ℝ)| ≤ (W : ℝ))
    {f : ℕ → ℝ} {maskVal : ℝ} {maskBox : IBox} (hmask : maskBox.mem maskVal)
    {K : Fin 11 → ℕ → ℝ} {pBox : Fin 11 → List IBox} {p : Fin 11 → List ℝ}
    {err : Fin 11 → ℤ}
    (hlen : ∀ s, (pBox s).length = L) (hp : ∀ s, PolyMem (pBox s) (p s))
    (herr_nn : ∀ s, 0 ≤ err s)
    (happrox : ∀ s, ∀ r ∈ Finset.Ico a b,
      |K s r - evalPoly (p s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤ (err s : ℝ) / (iScale : ℝ))
    (ms : List (ℕ × List CBox))
    (hms : ∀ pair ∈ ms, pair.1 < 112 ∧ ∀ e < 13,
      (pair.2.getD e (CBox.ofIBox (IBox.ofInt 0))).mem
        (((10 : ℝ) ^ e : ℂ) * shellGenPolyN N_tr (fun j => 8 * f j) e
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))) :
    (evalBlockMChunk10 a b rc W L Nt P maskBox pBox err ms).mem
      ((ms.map (fun pair =>
        (if pair.1 = 0 then (1 : ℝ) else 2) *
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Ico a b, (((maskVal * K s₁ r * K s₂ r : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) *
          (((pairTuples39 s₁ s₂).map (fun q =>
            (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
              (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum)).re)).sum) := by
  unfold evalBlockMChunk10
  have hfold : ∀ (l : List (ℕ × List CBox)) (init : IBox) (x0 : ℝ),
      (∀ pair ∈ l, pair.1 < 112 ∧ ∀ e < 13,
        (pair.2.getD e (CBox.ofIBox (IBox.ofInt 0))).mem
          (((10 : ℝ) ^ e : ℂ) * shellGenPolyN N_tr (fun j => 8 * f j) e
            (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))) →
      init.mem x0 →
      (l.foldl (fun acc pair =>
        let m := pair.1
        let Q := pair.2
        let psiMat := evalPsiMat10 Q
        let EBox := evalRBlockPowListBox a b rc W L Nt m (shiftedPowSums a b rc P)
        let term := evalHankelBlockBox a b L maskBox pBox err (psiMatLookup psiMat) EBox
        let coeff := if m == 0 then IBox.ofInt 1 else IBox.ofInt 2
        acc.add (coeff.mulFast term.re)) init).mem
        (x0 + (l.map (fun pair =>
          (if pair.1 = 0 then (1 : ℝ) else 2) *
          (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
            (∑ r ∈ Finset.Ico a b, (((maskVal * K s₁ r * K s₂ r : ℝ) : ℂ) *
              (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) *
            (((pairTuples39 s₁ s₂).map (fun q =>
              (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
                (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum)).re)).sum) := by
    intro l
    induction l with
    | nil => intro init x0 _ hinit; simpa using hinit
    | cons pair tl ih =>
      intro init x0 hl hinit
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hp_mem := hl pair (List.mem_cons_self ..)
      have hE := mem_evalRBlockPowListBox hab hW hrc hW_le hp_mem.1 hdist hP
      have hPsi : ∀ s₁ s₂ : Fin 11,
          (psiMatLookup (evalPsiMat10 pair.2) s₁ s₂).mem
            (((pairTuples39 s₁ s₂).map (fun q =>
              (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
                (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum) :=
        fun s₁ s₂ => mem_psiMatLookup_evalPsiMat10 hp_mem.2 s₁ s₂
      have hterm := mem_evalHankelBlockBox hab hW hb hdist hmask hlen hp herr_nn happrox hPsi hE
      have hcoeff : (if pair.1 == 0 then IBox.ofInt 1 else IBox.ofInt 2).mem
          (if pair.1 = 0 then (1 : ℝ) else 2) := by
        by_cases h0 : pair.1 = 0
        · have hb0 : (pair.1 == 0) = true := beq_iff_eq.mpr h0
          simpa [h0, hb0] using IBox.mem_ofInt 1
        · have hb0 : (pair.1 == 0) = false := beq_false_of_ne h0
          simpa [h0, hb0] using IBox.mem_ofInt 2
      have hadd := IBox.mem_add hinit (IBox.mem_mulFast hcoeff hterm.1)
      have hrec := ih _ _ (fun q hq => hl q (List.mem_cons_of_mem _ hq)) hadd
      simpa [add_assoc] using hrec
  have h := hfold ms (IBox.ofInt 0) 0 hms (by simpa using IBox.mem_ofInt 0)
  simpa only [zero_add] using h

theorem mem_evalDiffBlockMChunk10 {a b rc W L Nt P N_tr : ℕ}
    (hab : a ≤ b) (hW : 0 < W) (hb : b ≤ 98264) (hrc : rc ≤ 98264) (hW_le : W ≤ 1400)
    (hP : 2 * L + Nt ≤ P + 1)
    (hdist : ∀ r ∈ Finset.Ico a b, |(r : ℝ) - (rc : ℝ)| ≤ (W : ℝ))
    {f : ℕ → ℝ} {maskVal : ℝ} {maskBox : IBox} (hmask : maskBox.mem maskVal)
    {KA KB : Fin 11 → ℕ → ℝ}
    {pABox pBBox : Fin 11 → List IBox} {pA pB : Fin 11 → List ℝ}
    {errA errB : Fin 11 → ℤ}
    (hlenA : ∀ s, (pABox s).length = L) (hlenB : ∀ s, (pBBox s).length = L)
    (hpA : ∀ s, PolyMem (pABox s) (pA s)) (hpB : ∀ s, PolyMem (pBBox s) (pB s))
    (herrA_nn : ∀ s, 0 ≤ errA s) (herrB_nn : ∀ s, 0 ≤ errB s)
    (happroxA : ∀ s, ∀ r ∈ Finset.Ico a b,
      |KA s r - evalPoly (pA s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤ (errA s : ℝ) / (iScale : ℝ))
    (happroxB : ∀ s, ∀ r ∈ Finset.Ico a b,
      |KB s r - evalPoly (pB s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤ (errB s : ℝ) / (iScale : ℝ))
    (ms : List (ℕ × List CBox))
    (hms : ∀ pair ∈ ms, pair.1 < 112 ∧ ∀ e < 13,
      (pair.2.getD e (CBox.ofIBox (IBox.ofInt 0))).mem
        (((10 : ℝ) ^ e : ℂ) * shellGenPolyN N_tr (fun j => 8 * f j) e
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))) :
    (evalDiffBlockMChunk10 a b rc W L Nt P maskBox pABox pBBox errA errB ms).mem
      ((ms.map (fun pair =>
        (if pair.1 = 0 then (1 : ℝ) else 2) *
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Ico a b, (((maskVal * (KA s₁ r * KA s₂ r - KB s₁ r * KB s₂ r) : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) *
          (((pairTuples39 s₁ s₂).map (fun q =>
            (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
              (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum)).re)).sum) := by
  unfold evalDiffBlockMChunk10
  have hfold : ∀ (l : List (ℕ × List CBox)) (init : IBox) (x0 : ℝ),
      (∀ pair ∈ l, pair.1 < 112 ∧ ∀ e < 13,
        (pair.2.getD e (CBox.ofIBox (IBox.ofInt 0))).mem
          (((10 : ℝ) ^ e : ℂ) * shellGenPolyN N_tr (fun j => 8 * f j) e
            (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))) →
      init.mem x0 →
      (l.foldl (fun acc pair =>
        let m := pair.1
        let Q := pair.2
        let psiMat := evalPsiMat10 Q
        let EBox := evalRBlockPowListBox a b rc W L Nt m (shiftedPowSums a b rc P)
        let term := evalHankelDiffBlockBox a b L maskBox pABox pBBox errA errB (psiMatLookup psiMat) EBox
        let coeff := if m == 0 then IBox.ofInt 1 else IBox.ofInt 2
        acc.add (coeff.mulFast term.re)) init).mem
        (x0 + (l.map (fun pair =>
          (if pair.1 = 0 then (1 : ℝ) else 2) *
          (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
            (∑ r ∈ Finset.Ico a b, (((maskVal * (KA s₁ r * KA s₂ r - KB s₁ r * KB s₂ r) : ℝ) : ℂ) *
              (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) *
            (((pairTuples39 s₁ s₂).map (fun q =>
              (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
                (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum)).re)).sum) := by
    intro l
    induction l with
    | nil => intro init x0 _ hinit; simpa using hinit
    | cons pair tl ih =>
      intro init x0 hl hinit
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hp_mem := hl pair (List.mem_cons_self ..)
      have hE := mem_evalRBlockPowListBox hab hW hrc hW_le hp_mem.1 hdist hP
      have hPsi : ∀ s₁ s₂ : Fin 11,
          (psiMatLookup (evalPsiMat10 pair.2) s₁ s₂).mem
            (((pairTuples39 s₁ s₂).map (fun q =>
              (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
                (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum) :=
        fun s₁ s₂ => mem_psiMatLookup_evalPsiMat10 hp_mem.2 s₁ s₂
      have hterm := mem_evalHankelDiffBlockBox hab hW hb hdist hmask hlenA hlenB hpA hpB herrA_nn herrB_nn happroxA happroxB hPsi hE
      have hcoeff : (if pair.1 == 0 then IBox.ofInt 1 else IBox.ofInt 2).mem
          (if pair.1 = 0 then (1 : ℝ) else 2) := by
        by_cases h0 : pair.1 = 0
        · have hb0 : (pair.1 == 0) = true := beq_iff_eq.mpr h0
          simpa [h0, hb0] using IBox.mem_ofInt 1
        · have hb0 : (pair.1 == 0) = false := beq_false_of_ne h0
          simpa [h0, hb0] using IBox.mem_ofInt 2
      have hadd := IBox.mem_add hinit (IBox.mem_mulFast hcoeff hterm.1)
      have hrec := ih _ _ (fun q hq => hl q (List.mem_cons_of_mem _ hq)) hadd
      simpa [add_assoc] using hrec
  have h := hfold ms (IBox.ofInt 0) 0 hms (by simpa using IBox.mem_ofInt 0)
  simpa only [zero_add] using h


theorem mem_evalPBlocksFoldTight10 {m Nt shift A B : ℕ} (hm : m < 112) (hNt : Nt + 13 ≤ 37)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j)
    {blocks : List (ℕ × ℕ × ℕ × List IBox)}
    (hne : 0 < blocks.length)
    (hstart : (blocks.getD 0 (0, 0, 0, [])).1 = A)
    (hend : (blocks.getD (blocks.length - 1) (0, 0, 0, [])).2.1 = B)
    (hlink : ∀ i, i + 1 < blocks.length →
      (blocks.getD i (0, 0, 0, [])).2.1 = (blocks.getD (i + 1) (0, 0, 0, [])).1)
    (hblks : ∀ blk ∈ blocks,
      blk.1 ≤ blk.2.1 ∧ shift ≤ blk.2.2.1 ∧ blk.2.2.1 - shift ≤ 91428 ∧
      blk.2.2.1 ≤ blk.1 + 1400 ∧ blk.2.1 ≤ blk.2.2.1 + 1401 ∧
      blk.2.2.2.length = 36 ∧
      ∀ r < 36, (blk.2.2.2.getD r (IBox.ofInt 0)).mem
        (∑ j ∈ Finset.Ico blk.1 blk.2.1, (8 * f j) * (((j : ℝ) - (blk.2.2.1 : ℝ)) / 1400) ^ r))
    {init : List CBox} {initV : ℕ → ℂ}
    (hinit_len : init.length = 13)
    (hinit : ∀ e < 13, (init.getD e (CBox.ofIBox (IBox.ofInt 0))).mem (initV e)) :
    (evalPBlocksFoldTight10 m Nt shift blocks init).length = 13 ∧
    ∀ e < 13, ((evalPBlocksFoldTight10 m Nt shift blocks init).getD e (CBox.ofIBox (IBox.ofInt 0))).mem
      (initV e + (Real.exp ((7 / 20000 : ℝ) * (shift : ℝ)) : ℂ) *
        ∑ j ∈ Finset.Ico A B, (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ e : ℝ) : ℂ) *
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) := by
  unfold evalPBlocksFoldTight10
  dsimp only
  induction blocks generalizing A init initV with
  | nil => simp at hne
  | cons hd tl ih =>
    have hhd := hblks hd (List.mem_cons_self ..)
    have hhd_a : hd.1 = A := by simpa using hstart
    have hdist : ∀ j ∈ Finset.Ico hd.1 hd.2.1, |(j : ℝ) - (hd.2.2.1 : ℝ)| ≤ (1400 : ℝ) := by
      intro j hj; rw [Finset.mem_Ico] at hj
      have h1 : (hd.1 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj.1
      have h2 : (j : ℝ) + 1 ≤ (hd.2.1 : ℝ) := by exact_mod_cast hj.2
      have h3 : (hd.2.2.1 : ℝ) ≤ (hd.1 : ℝ) + 1400 := by exact_mod_cast hhd.2.2.2.1
      have h4 : (hd.2.1 : ℝ) ≤ (hd.2.2.1 : ℝ) + 1401 := by exact_mod_cast hhd.2.2.2.2.1
      rw [abs_le]; constructor <;> linarith
    let basis := evalCBasis (expArgNegBox jM m 1400 jSigmaNum jSigmaDen) Nt
    let remBox := jRemBox1400Iter m Nt
    let dBox := IBox.ofRat (10 * 1400 * 2742997) 258046918656
    let z_jc := cbExpNegRootTight m hd.2.2.1 shift
    let eSh := expNegTightBox (7 * (hd.2.2.1 - shift)) 20000
    let cBox := IBox.ofRat (10 * (2 * (hd.2.2.1 : ℤ) + 1) * 2742997) (2 * 258046918656)
    have hblk := mem_evalPBlockDegsAuxTight10 (shift := shift) hm hhd.2.1 hhd.2.2.1 hNt hdist hf_nn
      hhd.2.2.2.2.2.1 hhd.2.2.2.2.2.2
    have hzip_len : (List.zipWith CBox.add init (evalPBlockDegsAux basis z_jc remBox eSh cBox dBox 13 hd.2.2.2)).length = 13 := by
      rw [List.length_zipWith, hinit_len, hblk.1, min_self]
    have hzip_mem : ∀ e < 13, ((List.zipWith CBox.add init (evalPBlockDegsAux basis z_jc remBox eSh cBox dBox 13 hd.2.2.2)).getD e
        (CBox.ofIBox (IBox.ofInt 0))).mem
        (initV e + (Real.exp ((7 / 20000 : ℝ) * (shift : ℝ)) : ℂ) *
          ∑ j ∈ Finset.Ico hd.1 hd.2.1, (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ e : ℝ) : ℂ) *
            (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) := by
      intro e he
      rw [List.getD_eq_getElem _ _ (by rw [hzip_len]; exact he), List.getElem_zipWith]
      have h1 := hinit e he; rw [List.getD_eq_getElem _ _ (by rw [hinit_len]; exact he)] at h1
      have h2 := hblk.2 e he; rw [List.getD_eq_getElem _ _ (by rw [hblk.1]; exact he)] at h2
      exact CBox.mem_add h1 h2
    cases tl with
    | nil =>
      have hhd_b : hd.2.1 = B := by simpa using hend
      refine ⟨by simpa only [List.foldl_cons, List.foldl_nil] using hzip_len, fun e he => ?_⟩
      have hm := hzip_mem e he
      rw [hhd_a, hhd_b] at hm
      simpa only [List.foldl_cons, List.foldl_nil] using hm
    | cons hd2 tl2 =>
      have hlink0 : hd.2.1 = hd2.1 := by simpa using hlink 0 (by simp)
      have hend' : ((hd2 :: tl2).getD ((hd2 :: tl2).length - 1) (0, 0, 0, [])).2.1 = B := by
        simpa only [List.length_cons, Nat.add_sub_cancel, List.getD_cons_succ] using hend
      have hlink' : ∀ i, i + 1 < (hd2 :: tl2).length →
          ((hd2 :: tl2).getD i (0, 0, 0, [])).2.1 = ((hd2 :: tl2).getD (i + 1) (0, 0, 0, [])).1 := fun i hi => by
        have := hlink (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
        simpa only [List.getD_cons_succ] using this
      have hrec := ih (A := hd2.1) (by simp) (by simp) hend' hlink'
        (fun b hb => hblks b (List.mem_cons_of_mem _ hb)) hzip_len hzip_mem
      refine ⟨by simpa only [List.foldl_cons] using hrec.1, fun e he => ?_⟩
      have hr := hrec.2 e he
      have hA_le_mid : A ≤ hd2.1 := by rw [← hhd_a, ← hlink0]; exact hhd.1
      have hmid_le_B : hd2.1 ≤ B := by
        have hstep_le : ∀ (l : List (ℕ × ℕ × ℕ × List IBox)) (X : ℕ), 0 < l.length →
            (l.getD 0 (0, 0, 0, [])).1 = X → (l.getD (l.length - 1) (0, 0, 0, [])).2.1 = B →
            (∀ i, i + 1 < l.length → (l.getD i (0, 0, 0, [])).2.1 = (l.getD (i + 1) (0, 0, 0, [])).1) →
            (∀ b ∈ l, b.1 ≤ b.2.1) → X ≤ B := by
          intro l; induction l with
          | nil => intro _ h; simp at h
          | cons a1 rest ihr =>
            intro X _ hs1 he1 hl1 hb1
            have ha1 : a1.1 = X := by simpa using hs1
            have hab1 : a1.1 ≤ a1.2.1 := hb1 a1 (List.mem_cons_self ..)
            cases rest with
            | nil =>
              have ha1b : a1.2.1 = B := by simpa using he1
              omega
            | cons a2 r2 =>
              have hlk : a1.2.1 = a2.1 := by simpa using hl1 0 (by simp)
              have he1' : ((a2 :: r2).getD ((a2 :: r2).length - 1) (0, 0, 0, [])).2.1 = B := by
                simpa only [List.length_cons, Nat.add_sub_cancel, List.getD_cons_succ] using he1
              have htail := ihr a2.1 (by simp) (by simp) he1'
                (fun i hi => by
                  have := hl1 (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
                  simpa only [List.getD_cons_succ] using this)
                (fun b hb => hb1 b (List.mem_cons_of_mem _ hb))
              omega
        exact hstep_le (hd2 :: tl2) hd2.1 (by simp) (by simp) hend' hlink'
          (fun b hb => (hblks b (List.mem_cons_of_mem _ hb)).1)
      have hsum : initV e + (Real.exp ((7 / 20000 : ℝ) * (shift : ℝ)) : ℂ) *
          (∑ j ∈ Finset.Ico hd.1 hd.2.1, (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ e : ℝ) : ℂ) *
            (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) +
          (Real.exp ((7 / 20000 : ℝ) * (shift : ℝ)) : ℂ) *
          (∑ j ∈ Finset.Ico hd2.1 B, (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ e : ℝ) : ℂ) *
            (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) =
          initV e + (Real.exp ((7 / 20000 : ℝ) * (shift : ℝ)) : ℂ) *
          (∑ j ∈ Finset.Ico A B, (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ e : ℝ) : ℂ) *
            (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) := by
        rw [add_assoc, ← mul_add, hhd_a, hlink0, Finset.sum_Ico_consecutive _ hA_le_mid hmid_le_B]
      rw [hsum] at hr
      simpa only [List.foldl_cons] using hr

private lemma pCommonBlocks15_chain_scale :
    0 < pCommonBlocks15.length ∧
    (pCommonBlocks15.getD 0 (0, 0, 0, [])).1 = 0 ∧
    (pCommonBlocks15.getD (pCommonBlocks15.length - 1) (0, 0, 0, [])).2.1 = 35265 ∧
    (List.range (pCommonBlocks15.length - 1)).all (fun i =>
      (pCommonBlocks15.getD i (0, 0, 0, [])).2.1 == (pCommonBlocks15.getD (i + 1) (0, 0, 0, [])).1) = true ∧
    pCommonBlocks15.all (fun blk => decide (blk.2.2.1 ≤ 91428)) = true := by
  decide +kernel

theorem mem_evalCapPeMain10 {C N_tr m : ℕ} (hm : m < 112) (hN1 : 35265 ≤ N_tr)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j)
    (hf_lt : ∀ j < 35265, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)
    {tailBlocks : List (ℕ × ℕ × ℕ × List IBox)}
    (htne : 0 < tailBlocks.length)
    (htstart : (tailBlocks.getD 0 (0, 0, 0, [])).1 = 35265)
    (htend : (tailBlocks.getD (tailBlocks.length - 1) (0, 0, 0, [])).2.1 = N_tr)
    (htlink : ∀ i, i + 1 < tailBlocks.length →
      (tailBlocks.getD i (0, 0, 0, [])).2.1 = (tailBlocks.getD (i + 1) (0, 0, 0, [])).1)
    (htblks : ∀ blk ∈ tailBlocks,
      blk.1 ≤ blk.2.1 ∧ 35265 ≤ blk.2.2.1 ∧ blk.2.2.1 ≤ 98264 ∧
      blk.2.2.1 ≤ blk.1 + 1400 ∧ blk.2.1 ≤ blk.2.2.1 + 1401 ∧
      blk.2.2.2.length = 36 ∧
      ∀ r < 36, (blk.2.2.2.getD r (IBox.ofInt 0)).mem
        (∑ j ∈ Finset.Ico blk.1 blk.2.1, (8 * f j) * (((j : ℝ) - (blk.2.2.1 : ℝ)) / 1400) ^ r)) :
    (evalCapPeMain10 m tailBlocks).length = 13 ∧
    ∀ e < 13, ((evalCapPeMain10 m tailBlocks).getD e (CBox.ofIBox (IBox.ofInt 0))).mem
      (((10 : ℝ) ^ e : ℂ) * shellGenPolyN N_tr (fun j => 8 * f j) e
        (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m)) := by
  have hz_len : (List.replicate 13 (CBox.ofIBox (IBox.ofInt 0))).length = 13 := by simp
  have hz_mem : ∀ e < 13, ((List.replicate 13 (CBox.ofIBox (IBox.ofInt 0))).getD e (CBox.ofIBox (IBox.ofInt 0))).mem (0 : ℂ) := by
    intro e he
    rw [List.getD_eq_getElem _ _ (by simp [he]), List.getElem_replicate]
    simpa using CBox.mem_ofIBox (IBox.mem_ofInt 0)
  have hpc_meta := pCommonBlocks15_chain_scale
  have hpc_link : ∀ i, i + 1 < pCommonBlocks15.length →
      (pCommonBlocks15.getD i (0, 0, 0, [])).2.1 = (pCommonBlocks15.getD (i + 1) (0, 0, 0, [])).1 := by
    intro i hi
    have h := List.all_eq_true.mp hpc_meta.2.2.2.1 i (List.mem_range.mpr (by omega))
    exact eq_of_beq h
  have hpc_jc : ∀ blk ∈ pCommonBlocks15, blk.2.2.1 ≤ 91428 := fun blk hblk =>
    of_decide_eq_true (List.all_eq_true.mp hpc_meta.2.2.2.2 blk hblk)
  have hpc_blks : ∀ blk ∈ pCommonBlocks15,
      blk.1 ≤ blk.2.1 ∧ 0 ≤ blk.2.2.1 ∧ blk.2.2.1 - 0 ≤ 91428 ∧
      blk.2.2.1 ≤ blk.1 + 1400 ∧ blk.2.1 ≤ blk.2.2.1 + 1401 ∧
      blk.2.2.2.length = 36 ∧
      ∀ r < 36, (blk.2.2.2.getD r (IBox.ofInt 0)).mem
        (∑ j ∈ Finset.Ico blk.1 blk.2.1, (8 * f j) * (((j : ℝ) - (blk.2.2.1 : ℝ)) / 1400) ^ r) := by
    intro blk hblk
    have h := mem_pCommonBlocks15 hf_lt blk hblk
    exact ⟨h.1, Nat.zero_le _, by have := hpc_jc blk hblk; omega, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hpt_blks : ∀ blk ∈ tailBlocks,
      blk.1 ≤ blk.2.1 ∧ 35265 ≤ blk.2.2.1 ∧ blk.2.2.1 - 35265 ≤ 91428 ∧
      blk.2.2.1 ≤ blk.1 + 1400 ∧ blk.2.1 ≤ blk.2.2.1 + 1401 ∧
      blk.2.2.2.length = 36 ∧
      ∀ r < 36, (blk.2.2.2.getD r (IBox.ofInt 0)).mem
        (∑ j ∈ Finset.Ico blk.1 blk.2.1, (8 * f j) * (((j : ℝ) - (blk.2.2.1 : ℝ)) / 1400) ^ r) := by
    intro blk hblk
    have h := htblks blk hblk
    exact ⟨h.1, h.2.1, by omega, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  have hpc := mem_evalPBlocksFoldTight10 (m := m) (Nt := 24) (shift := 0) (A := 0) (B := 35265)
    hm (by decide) hf_nn hpc_meta.1 hpc_meta.2.1 hpc_meta.2.2.1 hpc_link hpc_blks hz_len hz_mem
  have hpt := mem_evalPBlocksFoldTight10 (m := m) (Nt := 24) (shift := 35265) (A := 35265) (B := N_tr)
    hm (by decide) hf_nn htne htstart htend htlink hpt_blks hz_len hz_mem
  have heSh := mem_expNegTightBox (p := 7 * 35265) (q := 20000) (by decide) (by decide)
  have heSh' : (expNegTightBox (7 * 35265) 20000).mem (Real.exp (-((7 / 20000 : ℝ) * (35265 : ℝ)))) := by
    convert heSh using 1; push_cast; ring
  unfold evalCapPeMain10; dsimp only
  set pc := evalPBlocksFoldTight10 m 24 0 pCommonBlocks15 (List.replicate 13 (CBox.ofIBox (IBox.ofInt 0)))
  set pt := evalPBlocksFoldTight10 m 24 35265 tailBlocks (List.replicate 13 (CBox.ofIBox (IBox.ofInt 0)))
  set eSh := expNegTightBox (7 * 35265) 20000
  have hlen : (List.zipWith CBox.add pc
      (pt.map (fun z => ⟨z.re.mulFast eSh, z.im.mulFast eSh⟩))).length = 13 := by
    rw [List.length_zipWith, List.length_map, hpc.1, hpt.1, min_self]
  refine ⟨hlen, fun e he => ?_⟩
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact he), List.getElem_zipWith, List.getElem_map]
  have h1 := hpc.2 e he; rw [List.getD_eq_getElem _ _ (by rw [hpc.1]; exact he), zero_add] at h1
  simp only [Nat.cast_zero, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul] at h1
  have h2 := hpt.2 e he; rw [List.getD_eq_getElem _ _ (by rw [hpt.1]; exact he), zero_add] at h2
  have h2_mul : (CBox.mk (pt[e]'(by rw [hpt.1]; exact he) |>.re.mulFast eSh)
      (pt[e]'(by rw [hpt.1]; exact he) |>.im.mulFast eSh)).mem
      (∑ j ∈ Finset.Ico 35265 N_tr, (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ e : ℝ) : ℂ) *
        (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) := by
    have hm2 : (CBox.mk (pt[e]'(by rw [hpt.1]; exact he) |>.re.mulFast eSh)
        (pt[e]'(by rw [hpt.1]; exact he) |>.im.mulFast eSh)).mem
        (((Real.exp ((7 / 20000 : ℝ) * (35265 : ℝ)) : ℂ) *
          ∑ j ∈ Finset.Ico 35265 N_tr, (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ e : ℝ) : ℂ) *
            (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) *
          (Real.exp (-((7 / 20000 : ℝ) * (35265 : ℝ))) : ℂ)) :=
      ⟨by rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; exact IBox.mem_mulFast h2.1 heSh',
       by rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]; exact IBox.mem_mulFast h2.2 heSh'⟩
    have hcancel : (Real.exp ((7 / 20000 : ℝ) * (35265 : ℝ)) : ℂ) *
        (Real.exp (-((7 / 20000 : ℝ) * (35265 : ℝ))) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    have hval : ∑ j ∈ Finset.Ico 35265 N_tr, (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ e : ℝ) : ℂ) *
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j)) =
        ((Real.exp ((7 / 20000 : ℝ) * (35265 : ℝ)) : ℂ) *
          ∑ j ∈ Finset.Ico 35265 N_tr, (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ e : ℝ) : ℂ) *
            (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) *
          (Real.exp (-((7 / 20000 : ℝ) * (35265 : ℝ))) : ℂ) := by
      calc ∑ j ∈ Finset.Ico 35265 N_tr, _
          = 1 * ∑ j ∈ Finset.Ico 35265 N_tr, _ := (one_mul _).symm
        _ = ((Real.exp ((7 / 20000 : ℝ) * (35265 : ℝ)) : ℂ) *
            (Real.exp (-((7 / 20000 : ℝ) * (35265 : ℝ))) : ℂ)) * ∑ j ∈ Finset.Ico 35265 N_tr, _ := by rw [hcancel]
        _ = _ := by ring
    rw [hval]
    exact hm2
  have hsum := CBox.mem_add h1 h2_mul
  have htot : ((10 : ℝ) ^ e : ℂ) * shellGenPolyN N_tr (fun j => 8 * f j) e
        (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m) =
      (∑ j ∈ Finset.Ico 0 35265, (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ e : ℝ) : ℂ) *
        (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) +
      (∑ j ∈ Finset.Ico 35265 N_tr, (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ e : ℝ) : ℂ) *
        (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j))) := by
    have hterm_eq : ∀ j : ℕ, ((10 : ℝ) ^ e : ℂ) *
        ((((8 * f j : ℝ) * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m) ^ j) =
        (((8 * f j : ℝ) * (10 * (trialCellMidpoint j : ℝ)) ^ e : ℝ) : ℂ) *
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ) * (j : ℂ)) * rootOfUnity jM ^ (m * j)) := by
      intro j
      rw [mul_pow, ← Complex.exp_nat_mul, ← pow_mul, mul_comm (j : ℂ)]
      push_cast; rw [mul_pow]; ring
    unfold shellGenPolyN genPoly
    rw [Finset.mul_sum, ← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 35265) hN1]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => hterm_eq j) (Finset.sum_congr rfl fun j _ => hterm_eq j)
  rw [htot]
  exact hsum

theorem mem_evalCapPeMidFull {C N_tr m : ℕ} (hm : m < 112) (hN1 : 35265 ≤ N_tr)
    {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j)
    (hf_lt : ∀ j < 35265, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2)
    {tailBlocks : List (ℕ × ℕ × ℕ × List IBox)}
    (htne : 0 < tailBlocks.length)
    (htstart : (tailBlocks.getD 0 (0, 0, 0, [])).1 = 35265)
    (htend : (tailBlocks.getD (tailBlocks.length - 1) (0, 0, 0, [])).2.1 = N_tr)
    (htlink : ∀ i, i + 1 < tailBlocks.length →
      (tailBlocks.getD i (0, 0, 0, [])).2.1 = (tailBlocks.getD (i + 1) (0, 0, 0, [])).1)
    (htblks : ∀ blk ∈ tailBlocks,
      blk.1 ≤ blk.2.1 ∧ blk.2.2.1 ≤ 98264 ∧
      blk.2.2.1 ≤ blk.1 + 1400 ∧ blk.2.1 ≤ blk.2.2.1 + 1401 ∧
      blk.2.2.2.length = 36 ∧
      ∀ r < 36, (blk.2.2.2.getD r (IBox.ofInt 0)).mem
        (∑ j ∈ Finset.Ico blk.1 blk.2.1, (8 * f j) * (((j : ℝ) - (blk.2.2.1 : ℝ)) / 1400) ^ r)) :
    (evalCapPeMidFull m tailBlocks).length = 7 ∧
    ∀ e < 7, ((evalCapPeMidFull m tailBlocks).getD e (CBox.ofIBox (IBox.ofInt 0))).mem
      (shellGenPolyN N_tr (fun j => 8 * f j) e
        (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m)) := by
  have hz_len : (List.replicate 7 (CBox.ofIBox (IBox.ofInt 0))).length = 7 := by simp
  have hz_mem : ∀ e < 7, ((List.replicate 7 (CBox.ofIBox (IBox.ofInt 0))).getD e (CBox.ofIBox (IBox.ofInt 0))).mem (0 : ℂ) := by
    intro e he
    rw [List.getD_eq_getElem _ _ (by simp [he]), List.getElem_replicate]
    simpa using CBox.mem_ofIBox (IBox.mem_ofInt 0)
  have hpc_meta := pCommonBlocks15_chain_scale
  have hpc_link : ∀ i, i + 1 < pCommonBlocks15.length →
      (pCommonBlocks15.getD i (0, 0, 0, [])).2.1 = (pCommonBlocks15.getD (i + 1) (0, 0, 0, [])).1 := by
    intro i hi
    exact eq_of_beq (List.all_eq_true.mp hpc_meta.2.2.2.1 i (List.mem_range.mpr (by omega)))
  have hpc_jc : ∀ blk ∈ pCommonBlocks15, blk.2.2.1 ≤ 98264 := fun blk hblk =>
    le_trans (of_decide_eq_true (List.all_eq_true.mp hpc_meta.2.2.2.2 blk hblk)) (by decide)
  have hpc := mem_evalPBlocksFoldIter (m := m) (Nt := 30) (numDegs := 7) (A := 0) (B := 35265)
    hm (by decide) (by decide) hf_nn hpc_meta.1 hpc_meta.2.1 hpc_meta.2.2.1 hpc_link
    (fun blk hblk => by
      have h := mem_pCommonBlocks15 hf_lt blk hblk
      exact ⟨h.1, hpc_jc blk hblk, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
    hz_len hz_mem
  have hpt := mem_evalPBlocksFoldIter (m := m) (Nt := 30) (numDegs := 7) (A := 35265) (B := N_tr)
    hm (by decide) (by decide) hf_nn htne htstart htend htlink htblks hpc.1 hpc.2
  unfold evalCapPeMidFull
  refine ⟨hpt.1, fun e he => ?_⟩
  have h := hpt.2 e he
  rw [zero_add, Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 35265) hN1, Nat.Ico_zero_eq_range] at h
  convert h using 1
  unfold shellGenPolyN genPoly
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, ← Complex.exp_nat_mul, ← pow_mul, mul_comm (j : ℂ)]

/-! ### Reusable Cap Certificate Bridge Lemmas -/

lemma normWeight_nonneg_cap (C j : ℕ) : 0 ≤ normWeight C j := by
  unfold normWeight
  exact div_nonneg (mul_nonneg (mul_nonneg trialMesh_pos.le (rhoBar_nonneg C j)) (sq_nonneg _)) cNorm_pos.le

lemma normWeight_antitone_cap {C : ℕ} (hC : 0 < C) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    normWeight C j₂ ≤ normWeight C j₁ := by
  unfold normWeight
  refine div_le_div_of_nonneg_right ?_ cNorm_pos.le
  have hrho : rhoBar C j₂ ≤ rhoBar C j₁ := rhoBar_antitone hC hj
  have hprof : (trialProfileValue j₂ : ℝ) ^ 2 ≤ (trialProfileValue j₁ : ℝ) ^ 2 := by
    have hle : (trialCellMidpoint j₁ : ℝ) ≤ (trialCellMidpoint j₂ : ℝ) := by
      unfold trialCellMidpoint trialMesh
      have hjr : (j₁ : ℝ) ≤ (j₂ : ℝ) := Nat.cast_le.mpr hj
      push_cast; linarith
    have h0 : (0 : ℝ) ≤ (trialCellMidpoint j₁ : ℝ) := by unfold trialCellMidpoint trialMesh; positivity
    have hp_anti := trialProfile_antitone h0 hle
    have hp1 : (trialProfileValue j₁ : ℝ) = trialProfile (trialCellMidpoint j₁ : ℝ) := by
      unfold trialProfileValue trialProfile; push_cast; rfl
    have hp2 : (trialProfileValue j₂ : ℝ) = trialProfile (trialCellMidpoint j₂ : ℝ) := by
      unfold trialProfileValue trialProfile; push_cast; rfl
    rw [hp1, hp2]
    have hnn2 := trialProfile_nonneg (h0.trans hle)
    nlinarith only [hp_anti, hnn2]
  have h1 : (trialMesh : ℝ) * rhoBar C j₂ ≤ (trialMesh : ℝ) * rhoBar C j₁ :=
    mul_le_mul_of_nonneg_left hrho trialMesh_pos.le
  exact mul_le_mul h1 hprof (sq_nonneg _) (mul_nonneg trialMesh_pos.le (rhoBar_nonneg C j₁))

/-- Tail-block soundness for `normWeight C` (modes `0` and `1` only). -/
lemma mem_tailBlocks_normWeight {C : ℕ} (hC : 35265 ≤ C)
    (spec : List (ℕ × ℕ × ℕ × ℕ × ℤ × ℤ × List IBox))
    (hok : ∀ t ∈ spec,
      checkPTailBlock C t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2 = true ∧
      35265 ≤ t.2.2.2.1 ∧ t.1 < 2 ∧ (t.1 = 0 → t.2.2.1 ≤ C)) :
    ∀ blk ∈ spec.map (fun t => (t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.2.2)),
      blk.1 ≤ blk.2.1 ∧ 35265 ≤ blk.2.2.1 ∧ blk.2.2.1 ≤ 98264 ∧
      blk.2.2.1 ≤ blk.1 + 1400 ∧ blk.2.1 ≤ blk.2.2.1 + 1401 ∧
      blk.2.2.2.length = 36 ∧
      ∀ r < 36, (blk.2.2.2.getD r (IBox.ofInt 0)).mem
        (∑ j ∈ Finset.Ico blk.1 blk.2.1, (8 * normWeight C j) * (((j : ℝ) - (blk.2.2.1 : ℝ)) / 1400) ^ r) := by
  intro blk hblk
  rcases List.mem_map.mp hblk with ⟨t, ht, rfl⟩
  have h1 := hok t ht
  have hCpos : 0 < C := by omega
  have hm := mem_pTailBlock_of_check hC h1.1 (f := normWeight C)
    (fun hm0 j hj => normWeight_eq_of_lt hCpos (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 (h1.2.2.2 hm0)))
    (fun _ j _ => by unfold normWeight; ring)
    (fun h0 h1' => by exfalso; omega)
  exact ⟨hm.1, h1.2.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2⟩

/-- Tail-block soundness for `normWeightLo C` (modes `0`, `1`, and `2`). -/
lemma mem_tailBlocks_normWeightLo {C : ℕ} (hC : 35265 ≤ C)
    (spec : List (ℕ × ℕ × ℕ × ℕ × ℤ × ℤ × List IBox))
    (hok : ∀ t ∈ spec,
      checkPTailBlock C t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2 = true ∧
      35265 ≤ t.2.2.2.1 ∧ (t.1 = 0 → t.2.2.1 ≤ C) ∧ (t.1 = 1 → t.2.2.1 ≤ 2 * C)) :
    ∀ blk ∈ spec.map (fun t => (t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.2.2)),
      blk.1 ≤ blk.2.1 ∧ 35265 ≤ blk.2.2.1 ∧ blk.2.2.1 ≤ 98264 ∧
      blk.2.2.1 ≤ blk.1 + 1400 ∧ blk.2.1 ≤ blk.2.2.1 + 1401 ∧
      blk.2.2.2.length = 36 ∧
      ∀ r < 36, (blk.2.2.2.getD r (IBox.ofInt 0)).mem
        (∑ j ∈ Finset.Ico blk.1 blk.2.1, (8 * normWeightLo C j) * (((j : ℝ) - (blk.2.2.1 : ℝ)) / 1400) ^ r) := by
  intro blk hblk
  rcases List.mem_map.mp hblk with ⟨t, ht, rfl⟩
  have h1 := hok t ht
  have hCpos : 0 < C := by omega
  have hm := mem_pTailBlock_of_check hC h1.1 (f := normWeightLo C)
    (fun hm0 j hj => normWeightLo_eq_of_lt hCpos (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 (h1.2.2.1 hm0)))
    (fun hm1 j hj => by
      have hj2C : j < 2 * C := lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 (h1.2.2.2 hm1)
      unfold normWeightLo rhoBarLo; simp only [hj2C, ↓reduceIte]; ring)
    (fun _ _ j _ => by unfold normWeightLo; ring)
  exact ⟨hm.1, h1.2.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2⟩

/-- Radial polynomial enclosure for `trialKernel0 s r / 10^10` on `[a, b)`. -/
def k0PolyBox (t0A i0A t0B i0B a b rc W L : ℕ) :
    (Fin 11 → List IBox) × (Fin 11 → ℤ) × (Fin 11 → ℤ) :=
  shellPolyTruncBox 0 0 89197 t0A i0A t0B i0B a b rc W L

/-- Radial polynomial enclosure for `trialKernel01 s r / 10^10` on `[a, b)`. -/
def k01PolyBox (t0A i0A t0B i0B t1A i1A t1B i1B a b rc W L : ℕ) :
    (Fin 11 → List IBox) × (Fin 11 → ℤ) × (Fin 11 → ℤ) :=
  let r0 := shellPolyTruncBox 0 0 89197 t0A i0A t0B i0B a b rc W L
  let r1 := shellPolyTruncBox 1 89197 95599 t1A i1A t1B i1B a b rc W L
  addKernelPoly r0.1 r1.1 r0.2.1 r1.2.1 r0.2.2 r1.2.2

/-- Radial polynomial enclosure for `trialKernel012 s r / 10^10` on `[a, b)`. -/
def k012PolyBox (t0A i0A t0B i0B t1A i1A t1B i1B t2A i2A t2B i2B a b rc W L : ℕ) :
    (Fin 11 → List IBox) × (Fin 11 → ℤ) × (Fin 11 → ℤ) :=
  let r01 := k01PolyBox t0A i0A t0B i0B t1A i1A t1B i1B a b rc W L
  let r2 := shellPolyTruncBox 2 95599 98264 t2A i2A t2B i2B a b rc W L
  addKernelPoly r01.1 r2.1 r01.2.1 r2.2.1 r01.2.2 r2.2.2

lemma mem_k0PolyBox {t0A i0A t0B i0B a b rc W L : ℕ} (hW : 0 < W)
    (hdist : ∀ r ∈ Finset.Ico a b, |(r : ℝ) - (rc : ℝ)| ≤ (W : ℝ))
    (hokA : checkMpRadialEval 0 t0A i0A 0 a b = true)
    (hokB : checkMpRadialEval 0 t0B i0B 89197 a b = true) :
    let res := k0PolyBox t0A i0A t0B i0B a b rc W L
    ∃ p : Fin 11 → List ℝ,
      (∀ s, (res.1 s).length = L) ∧ (∀ s, PolyMem (res.1 s) (p s)) ∧
      (∀ s, 0 ≤ res.2.1 s) ∧ (∀ s, 0 ≤ res.2.2 s) ∧
      (∀ s, ∀ r ∈ Finset.Ico a b,
        |trialKernel0 s r / (10000000000 : ℝ) - evalPoly (p s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤
          (res.2.1 s : ℝ) / (iScale : ℝ)) ∧
      (∀ s, ∀ r ∈ Finset.Ico a b,
        |trialKernel0 s r / (10000000000 : ℝ)| ≤ (res.2.2 s : ℝ) / (iScale : ℝ)) := by
  simpa [k0PolyBox, trialKernel0, shellCapOfId] using
    mem_shellPolyTruncBox (shId := 0) (A_sh := 0) (B_sh := 89197) (L := L)
      (by decide) (by decide) hW hdist hokA hokB

lemma mem_k01PolyBox {t0A i0A t0B i0B t1A i1A t1B i1B a b rc W L : ℕ} (hW : 0 < W)
    (hdist : ∀ r ∈ Finset.Ico a b, |(r : ℝ) - (rc : ℝ)| ≤ (W : ℝ))
    (hok0A : checkMpRadialEval 0 t0A i0A 0 a b = true)
    (hok0B : checkMpRadialEval 0 t0B i0B 89197 a b = true)
    (hok1A : checkMpRadialEval 1 t1A i1A 89197 a b = true)
    (hok1B : checkMpRadialEval 1 t1B i1B 95599 a b = true) :
    let res := k01PolyBox t0A i0A t0B i0B t1A i1A t1B i1B a b rc W L
    ∃ p : Fin 11 → List ℝ,
      (∀ s, (res.1 s).length = L) ∧ (∀ s, PolyMem (res.1 s) (p s)) ∧
      (∀ s, 0 ≤ res.2.1 s) ∧ (∀ s, 0 ≤ res.2.2 s) ∧
      (∀ s, ∀ r ∈ Finset.Ico a b,
        |trialKernel01 s r / (10000000000 : ℝ) - evalPoly (p s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤
          (res.2.1 s : ℝ) / (iScale : ℝ)) ∧
      (∀ s, ∀ r ∈ Finset.Ico a b,
        |trialKernel01 s r / (10000000000 : ℝ)| ≤ (res.2.2 s : ℝ) / (iScale : ℝ)) := by
  rcases mem_k0PolyBox (L := L) hW hdist hok0A hok0B with ⟨p0, hl0, hp0, he0, hk0, ha0, hK0⟩
  rcases mem_shellPolyTruncBox (shId := 1) (A_sh := 89197) (B_sh := 95599) (L := L)
      (by decide) (by decide) hW hdist hok1A hok1B with ⟨p1, hl1, hp1, he1, hk1, ha1, hK1⟩
  have hadd := mem_addKernelPoly hl0 hl1 hp0 hp1 ha0 ha1 hK0 hK1
  refine ⟨fun s => List.zipWith (· + ·) (p0 s) (p1 s), hadd.1, hadd.2.1,
    fun s => add_nonneg (he0 s) (he1 s), fun s => add_nonneg (hk0 s) (hk1 s),
    fun s r hr => ?_, fun s r hr => ?_⟩
  · have h := hadd.2.2.1 s r hr
    simpa [k01PolyBox, k0PolyBox, trialKernel01, shellCapOfId, add_div] using h
  · have h := hadd.2.2.2 s r hr
    simpa [k01PolyBox, k0PolyBox, trialKernel01, shellCapOfId, add_div] using h

lemma mem_k012PolyBox {t0A i0A t0B i0B t1A i1A t1B i1B t2A i2A t2B i2B a b rc W L : ℕ} (hW : 0 < W)
    (hdist : ∀ r ∈ Finset.Ico a b, |(r : ℝ) - (rc : ℝ)| ≤ (W : ℝ))
    (hok0A : checkMpRadialEval 0 t0A i0A 0 a b = true)
    (hok0B : checkMpRadialEval 0 t0B i0B 89197 a b = true)
    (hok1A : checkMpRadialEval 1 t1A i1A 89197 a b = true)
    (hok1B : checkMpRadialEval 1 t1B i1B 95599 a b = true)
    (hok2A : checkMpRadialEval 2 t2A i2A 95599 a b = true)
    (hok2B : checkMpRadialEval 2 t2B i2B 98264 a b = true) :
    let res := k012PolyBox t0A i0A t0B i0B t1A i1A t1B i1B t2A i2A t2B i2B a b rc W L
    ∃ p : Fin 11 → List ℝ,
      (∀ s, (res.1 s).length = L) ∧ (∀ s, PolyMem (res.1 s) (p s)) ∧
      (∀ s, 0 ≤ res.2.1 s) ∧ (∀ s, 0 ≤ res.2.2 s) ∧
      (∀ s, ∀ r ∈ Finset.Ico a b,
        |trialKernel012 s r / (10000000000 : ℝ) - evalPoly (p s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤
          (res.2.1 s : ℝ) / (iScale : ℝ)) ∧
      (∀ s, ∀ r ∈ Finset.Ico a b,
        |trialKernel012 s r / (10000000000 : ℝ)| ≤ (res.2.2 s : ℝ) / (iScale : ℝ)) := by
  rcases mem_k01PolyBox (L := L) hW hdist hok0A hok0B hok1A hok1B with ⟨p01, hl01, hp01, he01, hk01, ha01, hK01⟩
  rcases mem_shellPolyTruncBox (shId := 2) (A_sh := 95599) (B_sh := 98264) (L := L)
      (by decide) (by decide) hW hdist hok2A hok2B with ⟨p2, hl2, hp2, he2, hk2, ha2, hK2⟩
  have hadd := mem_addKernelPoly hl01 hl2 hp01 hp2 ha01 ha2 hK01 hK2
  refine ⟨fun s => List.zipWith (· + ·) (p01 s) (p2 s), hadd.1, hadd.2.1,
    fun s => add_nonneg (he01 s) (he2 s), fun s => add_nonneg (hk01 s) (hk2 s),
    fun s r hr => ?_, fun s r hr => ?_⟩
  · have h := hadd.2.2.1 s r hr
    simpa [k012PolyBox, trialKernel012, shellCapOfId, add_div] using h
  · have h := hadd.2.2.2 s r hr
    simpa [k012PolyBox, trialKernel012, shellCapOfId, add_div] using h

/-- Exact `IBox` enclosures of the radial mask constants divided by `10^12`. -/
def maskOneDiv12Box : IBox := IBox.ofRat 1 1000000000000
def maskAlphaPlusDiv12Box : IBox := IBox.ofRat 4955584887 5000000000000000000000
def maskNegC2Div12Box : IBox := IBox.ofRat (-843183) 1000000000000000000000
def maskC1Div12Box : IBox := IBox.ofRat 2479900401 2500000000000000000000
def maskC0Div12Box : IBox := IBox.ofRat 44415113 5000000000000000000000

lemma mem_maskOneDiv12Box : maskOneDiv12Box.mem ((1 : ℝ) / (10 : ℝ) ^ 12) := by
  unfold maskOneDiv12Box
  have h := IBox.mem_ofRat 1 (by decide : (0 : ℤ) < 1000000000000)
  convert h using 1; norm_num

lemma mem_maskAlphaPlusDiv12Box : maskAlphaPlusDiv12Box.mem (jAlphaPlus / (10 : ℝ) ^ 12) := by
  unfold maskAlphaPlusDiv12Box
  have h := IBox.mem_ofRat 4955584887 (by decide : (0 : ℤ) < 5000000000000000000000)
  convert h using 1; unfold jAlphaPlus; norm_num

lemma mem_maskNegC2Div12Box : maskNegC2Div12Box.mem ((-jC2) / (10 : ℝ) ^ 12) := by
  unfold maskNegC2Div12Box
  have h := IBox.mem_ofRat (-843183) (by decide : (0 : ℤ) < 1000000000000000000000)
  convert h using 1; unfold jC2; norm_num

lemma mem_maskC1Div12Box : maskC1Div12Box.mem (jC1 / (10 : ℝ) ^ 12) := by
  unfold maskC1Div12Box
  have h := IBox.mem_ofRat 2479900401 (by decide : (0 : ℤ) < 2500000000000000000000)
  convert h using 1; unfold jC1; norm_num

lemma mem_maskC0Div12Box : maskC0Div12Box.mem (jC0 / (10 : ℝ) ^ 12) := by
  unfold maskC0Div12Box
  have h := IBox.mem_ofRat 44415113 (by decide : (0 : ℤ) < 5000000000000000000000)
  convert h using 1; unfold jC0; norm_num

/-- Helper: `|r - rc| ≤ W` from `rc ≤ a + W` and `b ≤ rc + W + 1` for `r ∈ [a, b)`. -/
lemma dist_le_of_bounds {a b rc W : ℕ} (h1 : rc ≤ a + W) (h2 : b ≤ rc + W + 1) :
    ∀ r ∈ Finset.Ico a b, |(r : ℝ) - (rc : ℝ)| ≤ (W : ℝ) := by
  intro r hr
  rw [Finset.mem_Ico] at hr
  rw [abs_le]
  constructor
  · have : (rc : ℝ) ≤ (r : ℝ) + (W : ℝ) := by exact_mod_cast (by omega : rc ≤ r + W)
    linarith
  · have : (r : ℝ) ≤ (rc : ℝ) + (W : ℝ) := by exact_mod_cast (by omega : r ≤ rc + W)
    linarith

/-- Sum a real function over contiguous `Finset.Ico` blocks covering `[A0, B0)`. -/
lemma sum_Ico_of_blocks {g : ℕ → ℝ} {A0 B0 : ℕ} (blks : List (ℕ × ℕ))
    (hne : 0 < blks.length)
    (hstart : (blks.getD 0 (0, 0)).1 = A0)
    (hend : (blks.getD (blks.length - 1) (0, 0)).2 = B0)
    (hle : ∀ p ∈ blks, p.1 ≤ p.2)
    (hlink : ∀ i, i + 1 < blks.length → (blks.getD i (0, 0)).2 = (blks.getD (i + 1) (0, 0)).1) :
    (blks.map (fun p => ∑ r ∈ Finset.Ico p.1 p.2, g r)).sum = ∑ r ∈ Finset.Ico A0 B0, g r := by
  induction blks generalizing A0 with
  | nil => simp at hne
  | cons p tl ih =>
      cases tl with
      | nil =>
          simp only [List.getD_cons_zero] at hstart
          simp only [List.length_singleton, Nat.sub_self, List.getD_cons_zero] at hend
          simp [hstart, hend]
      | cons q rest =>
          simp only [List.getD_cons_zero] at hstart
          have h01 : p.2 = q.1 := by
            have := hlink 0 (by simp)
            simpa using this
          have hrest := ih (A0 := q.1) (by simp) (by simp)
            (by simpa using hend) (fun x hx => hle x (List.mem_cons_of_mem _ hx))
            (fun i hi => by
              have := hlink (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
              simpa using this)
          rw [List.map_cons, List.sum_cons, hrest]
          have hp_le : A0 ≤ p.2 := by rw [← hstart]; exact hle p (List.mem_cons_self ..)
          have hq_le : q.1 ≤ B0 := by
            have haux : ∀ (l : List (ℕ × ℕ)) (x : ℕ), 0 < l.length →
                (l.getD 0 (0, 0)).1 = x → (∀ y ∈ l, y.1 ≤ y.2) →
                (∀ i, i + 1 < l.length → (l.getD i (0, 0)).2 = (l.getD (i + 1) (0, 0)).1) →
                x ≤ (l.getD (l.length - 1) (0, 0)).2 := by
              intro l
              induction l with
              | nil => intro x h; simp at h
              | cons u vs ihv =>
                  intro x _ hs hl hlk
                  cases vs with
                  | nil =>
                      simp only [List.getD_cons_zero] at hs
                      simp only [List.length_singleton, Nat.sub_self, List.getD_cons_zero]
                      rw [← hs]; exact hl u (List.mem_cons_self ..)
                  | cons v ws =>
                      simp only [List.getD_cons_zero] at hs
                      have huv : u.2 = v.1 := by simpa using hlk 0 (by simp)
                      have h1 : x ≤ v.1 := by rw [← hs, ← huv]; exact hl u (List.mem_cons_self ..)
                      have h2 := ihv v.1 (by simp) (by simp) (fun y hy => hl y (List.mem_cons_of_mem _ hy))
                        (fun i hi => by
                          have := hlk (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
                          simpa using this)
                      simpa using le_trans h1 h2
            have hq_end := haux (q :: rest) q.1 (by simp) (by simp)
              (fun y hy => hle y (List.mem_cons_of_mem _ hy))
              (fun i hi => by
                have := hlink (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
                simpa using this)
            have hend' : ((q :: rest).getD ((q :: rest).length - 1) (0, 0)).2 = B0 := by
              simpa only [List.length_cons, Nat.add_sub_cancel, List.getD_cons_succ] using hend
            rwa [hend'] at hq_end
          have hp2_le : p.2 ≤ B0 := h01.symm ▸ hq_le
          rw [hstart, ← h01]
          exact Finset.sum_Ico_consecutive g hp_le hp2_le

/-- Complex version of `sum_Ico_of_blocks`. -/
lemma sum_Ico_of_blocks_complex {g : ℕ → ℂ} {A0 B0 : ℕ} (blks : List (ℕ × ℕ))
    (hne : 0 < blks.length)
    (hstart : (blks.getD 0 (0, 0)).1 = A0)
    (hend : (blks.getD (blks.length - 1) (0, 0)).2 = B0)
    (hle : ∀ p ∈ blks, p.1 ≤ p.2)
    (hlink : ∀ i, i + 1 < blks.length → (blks.getD i (0, 0)).2 = (blks.getD (i + 1) (0, 0)).1) :
    (blks.map (fun p => ∑ r ∈ Finset.Ico p.1 p.2, g r)).sum = ∑ r ∈ Finset.Ico A0 B0, g r := by
  apply Complex.ext
  · have hre := sum_Ico_of_blocks (g := fun r => (g r).re) blks hne hstart hend hle hlink
    have hmap : ∀ l : List (ℕ × ℕ), ((l.map (fun p => ∑ r ∈ Finset.Ico p.1 p.2, g r)).sum).re =
        (l.map (fun p => ∑ r ∈ Finset.Ico p.1 p.2, (g r).re)).sum := by
      intro l; induction l with
      | nil => simp
      | cons p tl ih => simp [Complex.add_re, Complex.re_sum, ih]
    rw [hmap blks, hre, Complex.re_sum]
  · have him := sum_Ico_of_blocks (g := fun r => (g r).im) blks hne hstart hend hle hlink
    have hmap : ∀ l : List (ℕ × ℕ), ((l.map (fun p => ∑ r ∈ Finset.Ico p.1 p.2, g r)).sum).im =
        (l.map (fun p => ∑ r ∈ Finset.Ico p.1 p.2, (g r).im)).sum := by
      intro l; induction l with
      | nil => simp
      | cons p tl ih => simp [Complex.add_im, Complex.im_sum, ih]
    rw [hmap blks, him, Complex.im_sum]

/-- Bridge from per-radial-block `Re` lower bounds (over `ms` with `ms.map Prod.fst = List.range K`)
to the scaled `jFreqTerm` main sum hypothesis of `main_lo_of_scaled_sum`. -/
theorem sum_block_re_ge_jFreqTerm {N_tr K A0 B0 : ℕ} (hAB : A0 ≤ B0) (hBN : B0 ≤ N_tr)
    {f : ℕ → ℝ} {W : Fin 11 → Fin 11 → ℕ → ℝ}
    (hW0 : ∀ s₁ s₂ r, r < A0 ∨ B0 ≤ r → W s₁ s₂ r = 0)
    (ms : List (ℕ × List CBox)) (hms_idx : ms.map Prod.fst = List.range K)
    (blks : List (ℕ × ℕ × ℤ))
    (hne : 0 < blks.length)
    (hstart : (blks.getD 0 (0, 0, 0)).1 = A0)
    (hend : (blks.getD (blks.length - 1) (0, 0, 0)).2.1 = B0)
    (hle : ∀ b ∈ blks, b.1 ≤ b.2.1)
    (hlink : ∀ i, i + 1 < blks.length → (blks.getD i (0, 0, 0)).2.1 = (blks.getD (i + 1) (0, 0, 0)).1)
    (hblks : ∀ b ∈ blks, (b.2.2 : ℝ) / (iScale : ℝ) ≤
      (ms.map (fun pair =>
        (if pair.1 = 0 then (1 : ℝ) else 2) *
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Ico b.1 b.2.1, ((((W s₁ s₂ r / (10 : ℝ) ^ 32 : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) *
          (((pairTuples39 s₁ s₂).map (fun q =>
            (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
              (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum))).re)).sum) :
    (((blks.map (fun b => b.2.2)).sum : ℤ) : ℝ) / (iScale : ℝ) ≤
      ∑ m ∈ Finset.range K, (if m = 0 then (1 : ℝ) else 2) *
        (jFreqTerm (2 * jH) (7 / 20000) N_tr (fun j => 8 * f j)
          (fun s₁ s₂ r => W s₁ s₂ r / (10 : ℝ) ^ 32) m).re := by
  let termB : (ℕ × ℕ × ℤ) → ℕ → ℝ := fun b m =>
    (if m = 0 then (1 : ℝ) else 2) *
    (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
      (∑ r ∈ Finset.Ico b.1 b.2.1, ((((W s₁ s₂ r / (10 : ℝ) ^ 32 : ℝ) : ℂ) *
        (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ))))) *
      (((pairTuples39 s₁ s₂).map (fun q =>
        (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m))).sum))).re
  have hms_sum : ∀ b : ℕ × ℕ × ℤ,
      (ms.map (fun pair => termB b pair.1)).sum = ∑ m ∈ Finset.range K, termB b m := by
    intro b
    have h1 : (ms.map (fun pair => termB b pair.1)) = (ms.map Prod.fst).map (termB b) := by
      rw [List.map_map]; rfl
    rw [h1, hms_idx]
    clear h1 hms_idx
    induction K with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih, Finset.sum_range_succ]
  have hsum_le : (((blks.map (fun b => b.2.2)).sum : ℤ) : ℝ) / (iScale : ℝ) ≤
      (blks.map (fun b => ∑ m ∈ Finset.range K, termB b m)).sum := by
    have haux : ∀ l : List (ℕ × ℕ × ℤ),
        (∀ b ∈ l, (b.2.2 : ℝ) / (iScale : ℝ) ≤ ∑ m ∈ Finset.range K, termB b m) →
        (((l.map (fun b => b.2.2)).sum : ℤ) : ℝ) / (iScale : ℝ) ≤
          (l.map (fun b => ∑ m ∈ Finset.range K, termB b m)).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons b tl ih =>
          intro hl
          simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div]
          exact add_le_add (hl b (List.mem_cons_self ..)) (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)))
    exact haux blks (fun b hb => by rw [← hms_sum b]; exact hblks b hb)
  have hswap : ∀ l : List (ℕ × ℕ × ℤ), (l.map (fun b => ∑ m ∈ Finset.range K, termB b m)).sum =
      ∑ m ∈ Finset.range K, (l.map (fun b => termB b m)).sum := by
    intro l; induction l with
    | nil => simp
    | cons b tl ih => rw [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m _ => by simp
  rw [hswap blks] at hsum_le
  refine hsum_le.trans_eq (Finset.sum_congr rfl fun m _ => ?_)
  have hre_sum : (blks.map (fun b => termB b m)).sum =
      (if m = 0 then (1 : ℝ) else 2) *
      (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        ((blks.map (fun b => ∑ r ∈ Finset.Ico b.1 b.2.1,
          (((W s₁ s₂ r / (10 : ℝ) ^ 32 : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))))).sum) *
        (((pairTuples39 s₁ s₂).map (fun q =>
          (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
            (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m))).sum)).re := by
    have haux : ∀ l : List (ℕ × ℕ × ℤ),
        (l.map (fun b => termB b m)).sum =
        (if m = 0 then (1 : ℝ) else 2) *
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          ((l.map (fun b => ∑ r ∈ Finset.Ico b.1 b.2.1,
            (((W s₁ s₂ r / (10 : ℝ) ^ 32 : ℝ) : ℂ) *
              (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))))).sum) *
          (((pairTuples39 s₁ s₂).map (fun q =>
            (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
              (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ m))).sum)).re := by
      intro l
      induction l with
      | nil => simp
      | cons b tl ih =>
          simp only [List.map_cons, List.sum_cons, ih, termB]
          rw [← mul_add, ← Complex.add_re]
          apply congrArg (fun z : ℂ => (if m = 0 then (1 : ℝ) else 2) * z.re)
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s₁ _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s₂ _ => ?_
          rw [← Finset.sum_mul]; ring
    exact haux blks
  rw [hre_sum]
  apply congrArg (fun z : ℂ => (if m = 0 then (1 : ℝ) else 2) * z.re)
  unfold jFreqTerm
  refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_
  have hrad : (blks.map (fun b => ∑ r ∈ Finset.Ico b.1 b.2.1,
      (((W s₁ s₂ r / (10 : ℝ) ^ 32 : ℝ) : ℂ) *
        (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))))).sum =
      jRadialDFT (2 * jH) (7 / 20000) N_tr (fun s₁ s₂ r => W s₁ s₂ r / (10 : ℝ) ^ 32) s₁ s₂ m := by
    let pairs := blks.map (fun b => (b.1, b.2.1))
    have hmap : blks.map (fun b => ∑ r ∈ Finset.Ico b.1 b.2.1,
        (((W s₁ s₂ r / (10 : ℝ) ^ 32 : ℝ) : ℂ) *
          (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ))))) =
        pairs.map (fun p => ∑ r ∈ Finset.Ico p.1 p.2,
          (((W s₁ s₂ r / (10 : ℝ) ^ 32 : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ))))) := by
      simp [pairs]
    rw [hmap]
    have hico := sum_Ico_of_blocks_complex (g := fun r =>
        (((W s₁ s₂ r / (10 : ℝ) ^ 32 : ℝ) : ℂ) *
          (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))))
      pairs (by simpa [pairs] using hne)
      (by
        cases blks with
        | nil => simp at hne
        | cons b tl => simpa [pairs] using hstart)
      (by
        have hlenp : pairs.length = blks.length := by simp [pairs]
        rw [hlenp, List.getD_eq_getElem _ _ (by omega), List.getElem_map]
        have he := hend
        rw [List.getD_eq_getElem _ _ (by omega)] at he
        exact he)
      (fun p hp => by rcases List.mem_map.mp hp with ⟨b, hb, rfl⟩; exact hle b hb)
      (fun i hi => by
        have hi' : i + 1 < blks.length := by simpa [pairs] using hi
        have hl := hlink i hi'
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hl
        rw [List.getD_eq_getElem _ _ (by simpa [pairs] using Nat.lt_of_succ_lt hi'),
            List.getD_eq_getElem _ _ (by simpa [pairs] using hi'),
            List.getElem_map, List.getElem_map]
        exact hl)
    rw [hico]
    unfold jRadialDFT
    have h2H : 2 * jH = jM := by decide
    rw [h2H]
    have hterm : ∀ r : ℕ,
        (((W s₁ s₂ r / (10 : ℝ) ^ 32 : ℝ) : ℂ) *
          (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) =
        (((W s₁ s₂ r / (10 : ℝ) ^ 32 : ℝ) : ℂ) * Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) *
          (rootOfUnity jM ^ (-(r : ℤ))) ^ m) := by
      intro r
      rw [mul_assoc]
      congr 2
      rw [← zpow_natCast, ← zpow_mul]
      congr 1; push_cast; ring
    rw [Finset.sum_congr rfl (fun r _ => hterm r)]
    symm
    refine Finset.sum_subset (fun r hr => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hr).2 hBN))
      (fun r _ hnot => ?_)
    have h0 : W s₁ s₂ r = 0 := hW0 s₁ s₂ r (by
      rw [Finset.mem_Ico] at hnot; omega)
    simp [h0]
  have hang := expandSignature39_eq_pairTuples39 N_tr (fun j => 8 * f j) s₁ s₂
    (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity (2 * jH) ^ m)
  have h2H : 2 * jH = jM := by decide
  rw [hrad, hang, h2H]

/-- Bridge from per-radial-block `L1` bounds on `W / 10^32` to the `hR` hypothesis of `certifyCapLower_of_four`. -/
theorem sum_rBd32_of_blocks {N_tr A0 B0 : ℕ} (hAB : A0 ≤ B0) (hBN : B0 ≤ N_tr)
    {W : Fin 11 → Fin 11 → ℕ → ℝ}
    (hW0 : ∀ s₁ s₂ r, r < A0 ∨ B0 ≤ r → W s₁ s₂ r = 0)
    (blks : List (ℕ × ℕ × (Fin 11 → Fin 11 → ℤ)))
    (hne : 0 < blks.length)
    (hstart : (blks.getD 0 (0, 0, fun _ _ => 0)).1 = A0)
    (hend : (blks.getD (blks.length - 1) (0, 0, fun _ _ => 0)).2.1 = B0)
    (hle : ∀ b ∈ blks, b.1 ≤ b.2.1)
    (hlink : ∀ i, i + 1 < blks.length →
      (blks.getD i (0, 0, fun _ _ => 0)).2.1 = (blks.getD (i + 1) (0, 0, fun _ _ => 0)).1)
    (hblks : ∀ b ∈ blks, ∀ s₁ s₂ : Fin 11,
      ∑ r ∈ Finset.Ico b.1 b.2.1, |W s₁ s₂ r / (10 : ℝ) ^ 32| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤
        (b.2.2 s₁ s₂ : ℝ) / (iScale : ℝ))
    (rBd32 : Fin 11 → Fin 11 → ℤ)
    (hr_sum : ∀ s₁ s₂ : Fin 11, (blks.map (fun b => b.2.2 s₁ s₂)).sum ≤ rBd32 s₁ s₂) :
    ∀ s₁ s₂ : Fin 11,
      ∑ r ∈ Finset.range N_tr, |W s₁ s₂ r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤
        ((rBd32 s₁ s₂ : ℝ) / (iScale : ℝ)) * (10 : ℝ) ^ 32 := by
  intro s₁ s₂
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ 32 := by positivity
  have hscale : ∑ r ∈ Finset.range N_tr, |W s₁ s₂ r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) =
      (∑ r ∈ Finset.Ico A0 B0, |W s₁ s₂ r / (10 : ℝ) ^ 32| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ))) * (10 : ℝ) ^ 32 := by
    rw [Finset.sum_mul]
    have hsub : ∑ r ∈ Finset.range N_tr, |W s₁ s₂ r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) =
        ∑ r ∈ Finset.Ico A0 B0, |W s₁ s₂ r| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) := by
      symm
      refine Finset.sum_subset (fun r hr => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hr).2 hBN))
        (fun r _ hnot => ?_)
      have h0 : W s₁ s₂ r = 0 := hW0 s₁ s₂ r (by rw [Finset.mem_Ico] at hnot; omega)
      simp [h0]
    rw [hsub]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [abs_div, abs_of_pos h10pos]; field_simp
  rw [hscale]
  refine mul_le_mul_of_nonneg_right ?_ h10pos.le
  let pairs := blks.map (fun b => (b.1, b.2.1))
  have hico := sum_Ico_of_blocks (g := fun r => |W s₁ s₂ r / (10 : ℝ) ^ 32| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)))
    pairs (by simpa [pairs] using hne)
    (by cases blks with | nil => simp at hne | cons b tl => simpa [pairs] using hstart)
    (by
      have hlenp : pairs.length = blks.length := by simp [pairs]
      rw [hlenp, List.getD_eq_getElem _ _ (by omega), List.getElem_map]
      have he := hend; rw [List.getD_eq_getElem _ _ (by omega)] at he; exact he)
    (fun p hp => by rcases List.mem_map.mp hp with ⟨b, hb, rfl⟩; exact hle b hb)
    (fun i hi => by
      have hi' : i + 1 < blks.length := by simpa [pairs] using hi
      have hl := hlink i hi'
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hl
      rw [List.getD_eq_getElem _ _ (by simpa [pairs] using Nat.lt_of_succ_lt hi'),
          List.getD_eq_getElem _ _ (by simpa [pairs] using hi'),
          List.getElem_map, List.getElem_map]
      exact hl)
  rw [← hico]
  have hsum : (pairs.map (fun p => ∑ r ∈ Finset.Ico p.1 p.2,
      |W s₁ s₂ r / (10 : ℝ) ^ 32| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)))).sum ≤
      (((blks.map (fun b => b.2.2 s₁ s₂)).sum : ℤ) : ℝ) / (iScale : ℝ) := by
    have haux : ∀ l : List (ℕ × ℕ × (Fin 11 → Fin 11 → ℤ)),
        (∀ b ∈ l, ∑ r ∈ Finset.Ico b.1 b.2.1,
          |W s₁ s₂ r / (10 : ℝ) ^ 32| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)) ≤ (b.2.2 s₁ s₂ : ℝ) / (iScale : ℝ)) →
        (l.map (fun b => ∑ r ∈ Finset.Ico b.1 b.2.1,
          |W s₁ s₂ r / (10 : ℝ) ^ 32| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ)))).sum ≤
        (((l.map (fun b => b.2.2 s₁ s₂)).sum : ℤ) : ℝ) / (iScale : ℝ) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons b tl ih =>
          intro hl
          simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div]
          exact add_le_add (hl b (List.mem_cons_self ..)) (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)))
    have h1 := haux blks (fun b hb => hblks b hb s₁ s₂)
    have hmap_eq : pairs.map (fun p => ∑ r ∈ Finset.Ico p.1 p.2,
        |W s₁ s₂ r / (10 : ℝ) ^ 32| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ))) =
        blks.map (fun b => ∑ r ∈ Finset.Ico b.1 b.2.1,
        |W s₁ s₂ r / (10 : ℝ) ^ 32| * Real.exp ((7 / 20000 : ℝ) * (r : ℝ))) := by
      simp [pairs]
    rw [hmap_eq]
    exact h1
  exact hsum.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (hr_sum s₁ s₂)) iScale_pos.le)


end PrimeGap186PhysicalIntegralBounds
