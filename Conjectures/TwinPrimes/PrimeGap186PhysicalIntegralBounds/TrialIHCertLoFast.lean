import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLoEngine

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertLoFast

/-!
## Fast Low-Frequency Batch Evaluation (`m < 200`)

Uses shifted complex dot products (`shiftedDots2`), affine `CBox2` stepping (`stepCBox2`),
a single shared `dots4096` for all 22 `unitMoms_4096` `Q`-blocks, and shared `z_jc` across
the three `P`-tails, eliminating all `precompStepMoms` tables and keeping kernel memory low.
-/

/-- Multiply a `CBox2` by a real interval `IBox2`. -/
def mulIBoxCBox2 (c : IBox2) (z : CBox2) : CBox2 :=
  ⟨c.mulFast z.re, c.mulFast z.im⟩

private lemma mem_mulIBoxCBox2 {c : IBox2} {α : ℝ} {z : CBox2} {v : ℂ}
    (hc : c.mem α) (hz : z.mem v) :
    (mulIBoxCBox2 c z).mem ((α : ℂ) * v) := by
  unfold mulIBoxCBox2 CBox2.mem
  refine ⟨?_, ?_⟩
  · simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using IBox2.mem_mulFast hc hz.1
  · simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using IBox2.mem_mulFast hc hz.2

/-- One-step affine shift of `CBox2` lists: `d'[s] = c * d[s] + d * d[s+1]`. -/
def stepCBox2 (c d : IBox2) : List CBox2 → List CBox2
  | a :: b :: rest => (mulIBoxCBox2 c a).add (mulIBoxCBox2 d b) :: stepCBox2 c d (b :: rest)
  | _ => []

private lemma stepCBox2_length (c d : IBox2) :
    ∀ L : List CBox2, (stepCBox2 c d L).length = L.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by
      simp only [stepCBox2, List.length_cons, stepCBox2_length c d (b :: rest)]
      omega

private lemma mem_stepCBox2 {c d : IBox2} {α β : ℝ} (hc : c.mem α) (hd : d.mem β) :
    ∀ (L : List CBox2) (f : ℕ → ℂ) (off : ℕ),
      (∀ i (hi : i < L.length), (L[i]'hi).mem (f (off + i))) →
      ∀ i (hi : i < (stepCBox2 c d L).length),
        ((stepCBox2 c d L)[i]'hi).mem ((α : ℂ) * f (off + i) + (β : ℂ) * f (off + i + 1))
  | [], _, _, _, _, hi => by simp [stepCBox2] at hi
  | [_], _, _, _, _, hi => by simp [stepCBox2] at hi
  | a :: b :: rest, f, off, hL, 0, _ => by
      simp only [stepCBox2, List.getElem_cons_zero, add_zero]
      have ha : a.mem (f off) := by
        have h0 := hL 0 (by simp)
        change a.mem (f (off + 0)) at h0
        rwa [add_zero] at h0
      have hb : b.mem (f (off + 1)) := hL 1 (by simp)
      exact CBox2.mem_add (mem_mulIBoxCBox2 hc ha) (mem_mulIBoxCBox2 hd hb)
  | a :: b :: rest, f, off, hL, i + 1, hi => by
      simp only [stepCBox2, List.getElem_cons_succ] at hi ⊢
      have hL' : ∀ j (hj : j < (b :: rest).length),
          ((b :: rest)[j]'hj).mem (f ((off + 1) + j)) := by
        intro j hj
        have h := hL (j + 1) (by simp at hj ⊢; omega)
        have hidx : off + (j + 1) = (off + 1) + j := by omega
        rwa [hidx] at h
      have ih := mem_stepCBox2 hc hd (b :: rest) f (off + 1) hL' i (Nat.lt_of_succ_lt_succ hi)
      have h1 : (off + 1) + i = off + (i + 1) := by omega
      rwa [h1] at ih

/-- Compute `k` shifted real-complex dot products `D_s = dot(moms.drop s, basis)` for `s < k`. -/
def shiftedDots2 (basis : List CBox2) : ℕ → List IBox2 → List CBox2
  | 0, _ => []
  | k + 1, moms => dotIBoxCBox2 (moms.take basis.length) basis :: shiftedDots2 basis k moms.tail

private lemma shiftedDots2_length (basis : List CBox2) :
    ∀ k moms, (shiftedDots2 basis k moms).length = k
  | 0, _ => rfl
  | k + 1, moms => by
      simp only [shiftedDots2, List.length_cons, shiftedDots2_length basis k moms.tail]

private lemma mem_shiftedDots2 {basis : List CBox2} {b : ℕ → ℂ} {Nt : ℕ}
    (hblen : basis.length = Nt)
    (hbasis : ∀ n (hn : n < Nt), (basis[n]'(by omega)).mem (b n)) :
    ∀ (k off : ℕ) (moms : List IBox2) (f : ℕ → ℝ),
      Nt + k - 1 ≤ moms.length →
      (∀ p (hp : p < moms.length), (moms[p]'hp).mem (f (off + p))) →
      ∀ s (hs : s < (shiftedDots2 basis k moms).length),
        ((shiftedDots2 basis k moms)[s]'hs).mem
          (∑ n ∈ Finset.range Nt, ((f (off + s + n) : ℝ) : ℂ) * b n)
  | 0, _, _, _, _, _, _, hs => by simp [shiftedDots2] at hs
  | k + 1, off, moms, f, hlen, hmoms, 0, _ => by
      simp only [shiftedDots2, List.getElem_cons_zero, add_zero]
      have htake_len : (moms.take basis.length).length = Nt := by
        rw [List.length_take, hblen]; omega
      refine mem_dotIBoxCBox2 htake_len hblen (fun n hn => ?_) hbasis
      rw [List.getElem_take]
      exact hmoms n (by omega)
  | k + 1, off, moms, f, hlen, hmoms, s + 1, hs => by
      simp only [shiftedDots2, List.getElem_cons_succ] at hs ⊢
      have hm_tail : ∀ p (hp : p < moms.tail.length),
          (moms.tail[p]'hp).mem (f ((off + 1) + p)) := by
        intro p hp
        cases moms with
        | nil => simp at hp
        | cons x xs =>
            simp only [List.tail_cons] at hp ⊢
            have h := hmoms (p + 1) (by simp at hp ⊢; omega)
            have hidx : off + (p + 1) = (off + 1) + p := by omega
            rwa [hidx] at h
      have hlen_tail : Nt + k - 1 ≤ moms.tail.length := by
        rw [List.length_tail]; omega
      have ih := mem_shiftedDots2 hblen hbasis k (off + 1) moms.tail f hlen_tail hm_tail s (Nat.lt_of_succ_lt_succ hs)
      have hidx : (off + 1) + s = off + (s + 1) := by omega
      have heq : ∑ n ∈ Finset.range Nt, ((f ((off + 1) + s + n) : ℝ) : ℂ) * b n =
          ∑ n ∈ Finset.range Nt, ((f (off + (s + 1) + n) : ℝ) : ℂ) * b n := by
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [hidx]
      rwa [heq] at ih

/-- Evaluate degrees `0..rem-1` of any block directly from its 13 shifted dot products `dots`. -/
def evalBlockDegsFromDots (z_jc : CBox2) (remBox expBox cBox dBox uMaxBox : IBox2) :
    ℕ → List CBox2 → IBox2 → List CBox2
  | 0, _, _ => []
  | rem + 1, dots, uPow =>
      let d0 := dots.headD (CBox2.ofIBox (IBox2.ofInt 0))
      let err := errFromBoxes remBox expBox uPow
      (z_jc.mulFast d0).widen err ::
        evalBlockDegsFromDots z_jc remBox expBox cBox dBox uMaxBox rem
          (stepCBox2 cBox dBox dots) (uPow.mulFast uMaxBox)

private lemma mem_evalBlockDegsFromDots {a b jc : ℕ}
    (hlo : jc ≤ a + 2048) (hhi : b ≤ jc + 2048 + 1)
    {w : ℂ} {g φ : ℕ → ℝ} {α β M_u G_bd r_hi : ℝ}
    (hphi_aff : ∀ j ∈ Finset.Ico a b,
      φ j = α + β * (((j : ℝ) - (jc : ℝ)) / (2048 : ℝ)))
    (hMu_nn : 0 ≤ M_u)
    (hphi_bd : ∀ j ∈ Finset.Ico a b, |φ j| ≤ M_u)
    (hG_nn : 0 ≤ G_bd)
    (hg_bd : ∑ j ∈ Finset.Ico a b, |g j| ≤ G_bd)
    (hr_nn : 0 ≤ r_hi)
    (htail_le : ‖w * (2048 : ℂ)‖ ^ 26 / (Nat.factorial 26 : ℝ) * Real.exp ‖w * (2048 : ℂ)‖ ≤ r_hi)
    {z_jc : CBox2} {remBox expBox cBox dBox uMaxBox : IBox2}
    (hexpC : z_jc.mem (Complex.exp (w * (jc : ℂ))))
    (hrem : remBox.mem r_hi)
    (hexpR : expBox.mem (Real.exp (w.re * (jc : ℝ))))
    (hc : cBox.mem α) (hd : dBox.mem β) (hMu : uMaxBox.mem M_u) :
    ∀ (rem e0 : ℕ) (dots : List CBox2) (uPow : IBox2),
      rem ≤ dots.length →
      (∀ s (hs : s < dots.length), (dots[s]'hs).mem
        (∑ n ∈ Finset.range 26,
          ((∑ j ∈ Finset.Ico a b, g j * (φ j) ^ e0 *
              (((j : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ (s + n) : ℝ) : ℂ) *
            ((w * (2048 : ℂ)) ^ n / (Nat.factorial n : ℂ)))) →
      uPow.mem (G_bd * M_u ^ e0) →
      let res := evalBlockDegsFromDots z_jc remBox expBox cBox dBox uMaxBox rem dots uPow
      res.length = rem ∧
      ∀ r < rem, (res.getD r (CBox2.ofIBox (IBox2.ofInt 0))).mem
        (∑ j ∈ Finset.Ico a b,
          (((g j * (φ j) ^ (e0 + r)) : ℝ) : ℂ) * Complex.exp (w * (j : ℂ)))
  | 0, _, _, _, _, _, _ => ⟨rfl, fun _ hr => by omega⟩
  | rem + 1, e0, dots, uPow, hdlen, hdots, huPow => by
      dsimp only [evalBlockDegsFromDots]
      have hW : (0 : ℕ) < 2048 := by omega
      have hdist := dist_le_of_nat_bounds hlo hhi
      have hd0 : (dots.headD (CBox2.ofIBox (IBox2.ofInt 0))).mem
          (∑ n ∈ Finset.range 26,
            ((∑ j ∈ Finset.Ico a b, g j * (φ j) ^ e0 *
                (((j : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ n : ℝ) : ℂ) *
              ((w * (2048 : ℂ)) ^ n / (Nat.factorial n : ℂ))) := by
        cases dots with
        | nil => simp at hdlen
        | cons x xs =>
            simp only [List.headD_cons]
            have h0 := hdots 0 (Nat.succ_pos _)
            simpa only [List.getElem_cons_zero, zero_add] using h0
      have hmul := CBox2.mem_mulFast hexpC hd0
      have hsum_le : ∑ j ∈ Finset.Ico a b, |g j * (φ j) ^ e0| ≤ G_bd * M_u ^ e0 := by
        calc ∑ j ∈ Finset.Ico a b, |g j * (φ j) ^ e0|
            = ∑ j ∈ Finset.Ico a b, |g j| * |φ j| ^ e0 := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [abs_mul, abs_pow]
          _ ≤ ∑ j ∈ Finset.Ico a b, |g j| * M_u ^ e0 := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (abs_nonneg _) (hphi_bd j hj) e0) (abs_nonneg _)
          _ = (∑ j ∈ Finset.Ico a b, |g j|) * M_u ^ e0 := by rw [← Finset.sum_mul]
          _ ≤ G_bd * M_u ^ e0 := mul_le_mul_of_nonneg_right hg_bd (pow_nonneg hMu_nn e0)
      have herr_bd :
          Real.exp (w.re * (jc : ℝ)) * (∑ j ∈ Finset.Ico a b, |g j * (φ j) ^ e0|) *
            (‖w * (2048 : ℂ)‖ ^ 26 / (Nat.factorial 26 : ℝ) * Real.exp ‖w * (2048 : ℂ)‖) ≤
          (errFromBoxes remBox expBox uPow : ℝ) / (iScale2 : ℝ) := by
        have h1 : Real.exp (w.re * (jc : ℝ)) * (∑ j ∈ Finset.Ico a b, |g j * (φ j) ^ e0|) *
            (‖w * (2048 : ℂ)‖ ^ 26 / (Nat.factorial 26 : ℝ) * Real.exp ‖w * (2048 : ℂ)‖) ≤
            Real.exp (w.re * (jc : ℝ)) * (G_bd * M_u ^ e0) * r_hi :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le) htail_le
            (by positivity) (mul_nonneg (Real.exp_pos _).le (mul_nonneg hG_nn (pow_nonneg hMu_nn e0)))
        have h2 := errFromBoxes_sound hr_nn (Real.exp_pos _).le
          (mul_nonneg hG_nn (pow_nonneg hMu_nn e0)) hrem hexpR huPow
        exact h1.trans h2
      have hbd := block_exp_taylor_bound hW hdist (fun j => g j * (φ j) ^ e0) w
        (fun z hz => complex_exp_sub_sum_le hz 26)
      have hwn : ‖w * (2048 : ℂ)‖ = ‖w‖ * (2048 : ℝ) := by rw [norm_mul]; norm_num
      rw [hwn] at herr_bd
      have hhead : ((z_jc.mulFast (dots.headD (CBox2.ofIBox (IBox2.ofInt 0)))).widen
          (errFromBoxes remBox expBox uPow)).mem
          (∑ j ∈ Finset.Ico a b,
            (((g j * (φ j) ^ e0) : ℝ) : ℂ) * Complex.exp (w * (j : ℂ))) :=
        CBox2.mem_widen hmul (hbd.trans herr_bd)
      have hstep_len : rem ≤ (stepCBox2 cBox dBox dots).length := by
        rw [stepCBox2_length]; omega
      have hstep_dots : ∀ s (hs : s < (stepCBox2 cBox dBox dots).length),
          ((stepCBox2 cBox dBox dots)[s]'hs).mem
            (∑ n ∈ Finset.range 26,
              ((∑ j ∈ Finset.Ico a b, g j * (φ j) ^ (e0 + 1) *
                  (((j : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ (s + n) : ℝ) : ℂ) *
                ((w * (2048 : ℂ)) ^ n / (Nat.factorial n : ℂ))) := by
        intro s hs
        have hst := mem_stepCBox2 hc hd dots
          (fun t => ∑ n ∈ Finset.range 26,
            ((∑ j ∈ Finset.Ico a b, g j * (φ j) ^ e0 *
                (((j : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ (t + n) : ℝ) : ℂ) *
              ((w * (2048 : ℂ)) ^ n / (Nat.factorial n : ℂ)))
          0 (fun i hi => by simpa only [zero_add] using hdots i hi) s hs
        have heq : (α : ℂ) * (∑ n ∈ Finset.range 26,
              ((∑ j ∈ Finset.Ico a b, g j * (φ j) ^ e0 *
                  (((j : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ (0 + s + n) : ℝ) : ℂ) *
                ((w * (2048 : ℂ)) ^ n / (Nat.factorial n : ℂ))) +
            (β : ℂ) * (∑ n ∈ Finset.range 26,
              ((∑ j ∈ Finset.Ico a b, g j * (φ j) ^ e0 *
                  (((j : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ (0 + s + 1 + n) : ℝ) : ℂ) *
                ((w * (2048 : ℂ)) ^ n / (Nat.factorial n : ℂ))) =
            ∑ n ∈ Finset.range 26,
              ((∑ j ∈ Finset.Ico a b, g j * (φ j) ^ (e0 + 1) *
                  (((j : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ (s + n) : ℝ) : ℂ) *
                ((w * (2048 : ℂ)) ^ n / (Nat.factorial n : ℂ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun n _ => ?_)
          have hinner : α * (∑ j ∈ Finset.Ico a b, g j * (φ j) ^ e0 *
                (((j : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ (0 + s + n)) +
              β * (∑ j ∈ Finset.Ico a b, g j * (φ j) ^ e0 *
                (((j : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ (0 + s + 1 + n)) =
              ∑ j ∈ Finset.Ico a b, g j * (φ j) ^ (e0 + 1) *
                (((j : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ (s + n) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun j hj => ?_)
            have hpow : 0 + s + 1 + n = (s + n) + 1 := by omega
            rw [hpow, zero_add, pow_succ, pow_succ, hphi_aff j hj]
            ring
          rw [← hinner]
          push_cast
          ring
        rwa [heq] at hst
      have huPow' : (uPow.mulFast uMaxBox).mem (G_bd * M_u ^ (e0 + 1)) := by
        have h := IBox2.mem_mulFast huPow hMu
        have heq : G_bd * M_u ^ e0 * M_u = G_bd * M_u ^ (e0 + 1) := by rw [pow_succ]; ring
        rwa [heq] at h
      have ih := mem_evalBlockDegsFromDots hlo hhi hphi_aff hMu_nn hphi_bd hG_nn hg_bd hr_nn htail_le
        hexpC hrem hexpR hc hd hMu rem (e0 + 1) (stepCBox2 cBox dBox dots) (uPow.mulFast uMaxBox)
        hstep_len hstep_dots huPow'
      refine ⟨by simp [ih.1], fun r hr => ?_⟩
      cases r with
      | zero => simpa only [List.getD_cons_zero, add_zero] using hhead
      | succ r' =>
          simp only [List.getD_cons_succ]
          have h := ih.2 r' (by omega)
          have hidx : e0 + 1 + r' = e0 + (r' + 1) := by omega
          rwa [hidx] at h

/-- Evaluate a single `P`-block using `shiftedDots2` + `evalBlockDegsFromDots`. -/
def evalPBlockWithZ (basis : List CBox2) (remBox dBox : IBox2)
    (z_jc : CBox2) (expNeg cBox pMaxBox : IBox2) (moms : List IBox2) : List CBox2 :=
  let dots := shiftedDots2 basis 13 moms
  let pPow0 := moms.getD 0 (IBox2.ofInt 0)
  evalBlockDegsFromDots z_jc remBox expNeg cBox dBox pMaxBox 13 dots pPow0

/-- Accumulate `P`-blocks (for `pBlocksShared`). -/
def evalPBlocksFast (basis : List CBox2) (remBox : IBox2) (m : ℕ)
    (blocks : List (ℕ × ℕ × ℕ × List IBox2)) (init : List CBox2) : List CBox2 :=
  let hNum : ℤ := 2742997
  let hDen : ℤ := 2624989 * 98304
  let dBox := IBox2.ofRat (10 * 2048 * hNum) hDen
  blocks.foldl (fun acc blk =>
    let b : ℕ := blk.2.1
    let jc : ℕ := blk.2.2.1
    let moms := blk.2.2.2
    let z_jc := CBox2.expNegRoot2 65536 m jc 1 4000
    let expNeg := IBox2.expSplit2 (-(jc : ℤ)) 4000
    let cBox := IBox2.ofRat (10 * (2 * (jc : ℤ) + 1) * hNum) (2 * hDen)
    let pMaxBox := IBox2.ofRat (10 * (2 * (b : ℤ) + 1) * hNum) (2 * hDen)
    addCBoxLists acc (evalPBlockWithZ basis remBox dBox z_jc expNeg cBox pMaxBox moms)) init

/-- Shared tail triples `(a, b, jc, moms68225, moms49152, moms46580)` for blocks `13..26`. -/
def pTailTriples : List (ℕ × ℕ × ℕ × List IBox2 × List IBox2 × List IBox2) :=
  [(49152, 53248, 51200, pMoms_hi_13, pMomsT_49152_13, pMomsT_46580_13),
   (53248, 57344, 55296, pMoms_hi_14, pMomsT_49152_14, pMomsT_46580_14),
   (57344, 61440, 59392, pMoms_hi_15, pMomsT_49152_15, pMomsT_46580_15),
   (61440, 65536, 63488, pMoms_hi_16, pMomsT_49152_16, pMomsT_46580_16),
   (65536, 68225, 66880, pMoms_hi_17, pMomsT_49152_17, pMomsT_46580_17),
   (68225, 72321, 70273, pMomsT_68225_18, pMomsT_49152_18, pMomsT_46580_18),
   (72321, 76417, 74369, pMomsT_68225_19, pMomsT_49152_19, pMomsT_46580_19),
   (76417, 80513, 78465, pMomsT_68225_20, pMomsT_49152_20, pMomsT_46580_20),
   (80513, 84609, 82561, pMomsT_68225_21, pMomsT_49152_21, pMomsT_46580_21),
   (84609, 88705, 86657, pMomsT_68225_22, pMomsT_49152_22, pMomsT_46580_22),
   (88705, 92801, 90753, pMomsT_68225_23, pMomsT_49152_23, pMomsT_46580_23),
   (92801, 93160, 92980, pMomsT_68225_24, pMomsT_49152_24, pMomsT_46580_24),
   (93160, 97256, 95208, pMomsT_68225_25, pMomsT_49152_25, pMomsT_46580_25),
   (97256, 98264, 97760, pMomsT_68225_26, pMomsT_49152_26, pMomsT_46580_26)]

/-- Accumulate all three `P`-tails simultaneously, sharing `z_jc`, `expNeg`, `cBox`, `pMaxBox`. -/
def evalPTailsTriplesFast (basis : List CBox2) (remBox : IBox2) (m : ℕ)
    (triples : List (ℕ × ℕ × ℕ × List IBox2 × List IBox2 × List IBox2))
    (init0 init1 init2 : List CBox2) : List CBox2 × List CBox2 × List CBox2 :=
  let hNum : ℤ := 2742997
  let hDen : ℤ := 2624989 * 98304
  let dBox := IBox2.ofRat (10 * 2048 * hNum) hDen
  triples.foldl (fun acc t =>
    let b : ℕ := t.2.1
    let jc : ℕ := t.2.2.1
    let m0 := t.2.2.2.1
    let m1 := t.2.2.2.2.1
    let m2 := t.2.2.2.2.2
    let z_jc := CBox2.expNegRoot2 65536 m jc 1 4000
    let expNeg := IBox2.expSplit2 (-(jc : ℤ)) 4000
    let cBox := IBox2.ofRat (10 * (2 * (jc : ℤ) + 1) * hNum) (2 * hDen)
    let pMaxBox := IBox2.ofRat (10 * (2 * (b : ℤ) + 1) * hNum) (2 * hDen)
    (addCBoxLists acc.1 (evalPBlockWithZ basis remBox dBox z_jc expNeg cBox pMaxBox m0),
     addCBoxLists acc.2.1 (evalPBlockWithZ basis remBox dBox z_jc expNeg cBox pMaxBox m1),
     addCBoxLists acc.2.2 (evalPBlockWithZ basis remBox dBox z_jc expNeg cBox pMaxBox m2)))
    (init0, init1, init2)

/-- Single `Q`-block step using precomputed shifted dot products `dots`. -/
def evalQBlockFromDots (remBox dBox : IBox2) (m : ℕ) (a b jc : ℕ) (dots : List CBox2) :
    List CBox2 :=
  let hNum : ℤ := 2742997
  let hDen : ℤ := 2624989 * 98304
  let z_jc := CBox2.expPosConjRoot2 65536 m jc 1 4000
  let expPos := IBox2.expSplit2 (jc : ℤ) 4000
  let cBox := (IBox2.ofRat (10 * ((jc : ℤ) + 20) * hNum) hDen).sub (IBox2.ofInt 9)
  let ua : ℤ := Int.natAbs (10 * ((a : ℤ) + 20) * hNum - 9 * hDen)
  let ub : ℤ := Int.natAbs (10 * (((b - 1 : ℕ) : ℤ) + 20) * hNum - 9 * hDen)
  let uMaxBox := IBox2.ofRat (intMaxFast ua ub) hDen
  let uPow0 := IBox2.ofInt ((b - a : ℕ) : ℤ)
  evalBlockDegsFromDots z_jc remBox expPos cBox dBox uMaxBox 13 dots uPow0

/-- Accumulate `21` uniform `4096`-width `Q`-blocks for Shell 0 using a single shared `dots4096`. -/
def evalQShell0PrefixFast (remBox dBox : IBox2) (m : ℕ) (dots4096 : List CBox2) :
    List CBox2 :=
  let init := List.replicate 13 (CBox2.ofIBox (IBox2.ofInt 0))
  (List.range 21).foldl (fun acc i =>
    addCBoxLists acc (evalQBlockFromDots remBox dBox m (4096 * i) (4096 * (i + 1)) (4096 * i + 2048) dots4096))
    init

/-- Fast evaluation of `threeShellFreqRe m` without `precompStepMoms`. -/
def evalAllShellsFast (m : ℕ) : IBox2 :=
  let hNum : ℤ := 2742997
  let hDen : ℤ := 2624989 * 98304
  let dBox := IBox2.ofRat (10 * 2048 * hNum) hDen
  let uNeg : CBox2 := ⟨IBox2.ofRat (-2048) 4000, IBox2.pi.mulFast (IBox2.ofRat (2 * (m : ℤ)) 256)⟩
  let uPos : CBox2 := ⟨IBox2.ofRat 2048 4000, (IBox2.pi.mulFast (IBox2.ofRat (2 * (m : ℤ)) 256)).neg⟩
  let basisP := evalBasis2 uNeg 26
  let basisQ := evalBasis2 uPos 26
  let remBox := remBoxForM m
  let zero13 := List.replicate 13 (CBox2.ofIBox (IBox2.ofInt 0))
  let pShared := evalPBlocksFast basisP remBox m pBlocksShared zero13
  let z12 := CBox2.expNegRoot2 65536 m 47866 1 4000
  let exp12 := IBox2.expSplit2 (-(47866 : ℤ)) 4000
  let c12 := IBox2.ofRat (10 * (2 * (47866 : ℤ) + 1) * hNum) (2 * hDen)
  let pMax12 := IBox2.ofRat (10 * (2 * (49152 : ℤ) + 1) * hNum) (2 * hDen)
  let b12Mid := evalPBlockWithZ basisP remBox dBox z12 exp12 c12 pMax12 pMoms_mid_12
  let b12Low := evalPBlockWithZ basisP remBox dBox z12 exp12 c12 pMax12 pMomsT_46580_12
  let p0_12 := addCBoxLists pShared b12Mid
  let p1_12 := p0_12
  let p2_12 := addCBoxLists pShared b12Low
  let pTails := evalPTailsTriplesFast basisP remBox m pTailTriples p0_12 p1_12 p2_12
  let dots4096 := shiftedDots2 basisQ 13 unitMoms_4096
  let q0Pre := evalQShell0PrefixFast remBox dBox m dots4096
  let q0 := addCBoxLists q0Pre
    (evalQBlockFromDots remBox dBox m 86016 89197 87606 (shiftedDots2 basisQ 13 unitMoms_3181))
  let q1Pre := evalQBlockFromDots remBox dBox m 89197 93293 91245 dots4096
  let q1 := addCBoxLists q1Pre
    (evalQBlockFromDots remBox dBox m 93293 95599 94446 (shiftedDots2 basisQ 13 unitMoms_2306))
  let q2 := evalQBlockFromDots remBox dBox m 95599 98264 96931 (shiftedDots2 basisQ 13 unitMoms_2665)
  let s0 := evalRescaledTable2 q0 pTails.1
  let s1 := evalRescaledTable2 q1 pTails.2.1
  let s2 := evalRescaledTable2 q2 pTails.2.2
  let tot := (s0.re.add s1.re).add s2.re
  if m == 0 then tot else tot.add tot

/-! ### Soundness Proofs for `evalAllShellsFast` -/

private lemma mem_evalPBlockWithZ {C a b jc m : ℕ}
    (hlo : jc ≤ a + 2048) (hhi : b ≤ jc + 2048 + 1)
    {basis : List CBox2} (hblen : basis.length = 26)
    (hbasis : ∀ n (hn : n < 26),
      (basis[n]'(by omega)).mem ((wNeg m * (2048 : ℂ)) ^ n / (Nat.factorial n : ℂ)))
    {moms : List IBox2} (hmlen : moms.length = 38)
    (hmoms : ∀ p (hp : p < moms.length),
      (moms[p]'hp).mem
        (∑ j ∈ Finset.Ico a b,
          (4 * normWeight C j) * (((j : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ p)) :
    let hNum : ℤ := 2742997
    let hDen : ℤ := 2624989 * 98304
    let dBox := IBox2.ofRat (10 * 2048 * hNum) hDen
    let z_jc := CBox2.expNegRoot2 65536 m jc 1 4000
    let expNeg := IBox2.expSplit2 (-(jc : ℤ)) 4000
    let cBox := IBox2.ofRat (10 * (2 * (jc : ℤ) + 1) * hNum) (2 * hDen)
    let pMaxBox := IBox2.ofRat (10 * (2 * (b : ℤ) + 1) * hNum) (2 * hDen)
    let res := evalPBlockWithZ basis (remBoxForM m) dBox z_jc expNeg cBox pMaxBox moms
    res.length = 13 ∧
    ∀ e < 13, (res.getD e (CBox2.ofIBox (IBox2.ofInt 0))).mem
      (∑ j ∈ Finset.Ico a b,
        (((4 * normWeight C j * (10 * (trialCellMidpoint j : ℝ)) ^ e) : ℝ) : ℂ) *
          Complex.exp (wNeg m * (j : ℂ))) := by
  dsimp only [evalPBlockWithZ]
  let hNum : ℤ := 2742997
  let hDen : ℤ := 2624989 * 98304
  have hMesh : (trialMesh : ℝ) = (hNum : ℝ) / (hDen : ℝ) := by
    unfold trialMesh; push_cast; norm_num [hNum, hDen]
  have hexpC : (CBox2.expNegRoot2 65536 m jc 1 4000).mem (Complex.exp (wNeg m * (jc : ℂ))) := by
    rw [exp_wNeg_mul_eq]
    simpa using CBox2.mem_expNegRoot2 (K := 65536) (m := m) (jc := jc) (sigmaNum := 1) (sigmaDen := 4000)
      (by norm_num) (by norm_num)
  have hexpR : (IBox2.expSplit2 (-(jc : ℤ)) 4000).mem (Real.exp ((wNeg m).re * (jc : ℝ))) := by
    have h := IBox2.mem_expSplit2 (-(jc : ℤ)) (den := 4000) (by norm_num)
    have heq : ((-(jc : ℤ) : ℤ) : ℝ) / ((4000 : ℤ) : ℝ) = (wNeg m).re * (jc : ℝ) := by
      unfold wNeg; simp; ring
    rwa [heq] at h
  have hcBox : (IBox2.ofRat (10 * (2 * (jc : ℤ) + 1) * hNum) (2 * hDen)).mem
      (10 * (trialCellMidpoint jc : ℝ)) := by
    have heq : ((10 * (2 * (jc : ℤ) + 1) * hNum : ℤ) : ℝ) / ((2 * hDen : ℤ) : ℝ) =
        10 * (trialCellMidpoint jc : ℝ) := by
      unfold trialCellMidpoint; rw [Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_div,
        Rat.cast_one, Rat.cast_ofNat, hMesh]; push_cast; ring
    rw [← heq]; exact IBox2.mem_ofRat _ (by positivity)
  have hdBox : (IBox2.ofRat (10 * 2048 * hNum) hDen).mem (10 * (2048 : ℝ) * (trialMesh : ℝ)) := by
    have heq : ((10 * 2048 * hNum : ℤ) : ℝ) / (hDen : ℝ) = 10 * (2048 : ℝ) * (trialMesh : ℝ) := by
      rw [hMesh]; push_cast; ring
    rw [← heq]; exact IBox2.mem_ofRat _ (by positivity)
  have hpMaxBox : (IBox2.ofRat (10 * (2 * (b : ℤ) + 1) * hNum) (2 * hDen)).mem
      (10 * (trialCellMidpoint b : ℝ)) := by
    have heq : ((10 * (2 * (b : ℤ) + 1) * hNum : ℤ) : ℝ) / ((2 * hDen : ℤ) : ℝ) =
        10 * (trialCellMidpoint b : ℝ) := by
      unfold trialCellMidpoint; rw [Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_div,
        Rat.cast_one, Rat.cast_ofNat, hMesh]; push_cast; ring
    rw [← heq]; exact IBox2.mem_ofRat _ (by positivity)
  have hphi_aff : ∀ j ∈ Finset.Ico a b,
      10 * (trialCellMidpoint j : ℝ) =
        10 * (trialCellMidpoint jc : ℝ) +
          (10 * (2048 : ℝ) * (trialMesh : ℝ)) * (((j : ℝ) - (jc : ℝ)) / (2048 : ℝ)) := by
    intro j _
    unfold trialCellMidpoint
    rw [Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    ring
  have hMu_nn : 0 ≤ 10 * (trialCellMidpoint b : ℝ) := by
    unfold trialCellMidpoint; push_cast; exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) trialMesh_pos.le)
  have hphi_bd : ∀ j ∈ Finset.Ico a b, |10 * (trialCellMidpoint j : ℝ)| ≤ 10 * (trialCellMidpoint b : ℝ) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hj_nn : 0 ≤ 10 * (trialCellMidpoint j : ℝ) := by
      unfold trialCellMidpoint; push_cast; exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) trialMesh_pos.le)
    rw [abs_of_nonneg hj_nn]
    unfold trialCellMidpoint
    push_cast
    have hjb : (j : ℝ) ≤ (b : ℝ) := by exact_mod_cast hj.2.le
    nlinarith [trialMesh_pos]
  have hg_nn : ∀ j, 0 ≤ 4 * normWeight C j := fun j => mul_nonneg (by norm_num) (normWeight_nonneg C j)
  have hG_nn : 0 ≤ ∑ j ∈ Finset.Ico a b, 4 * normWeight C j := Finset.sum_nonneg (fun j _ => hg_nn j)
  have hg_bd : ∑ j ∈ Finset.Ico a b, |4 * normWeight C j| ≤ ∑ j ∈ Finset.Ico a b, 4 * normWeight C j := by
    refine le_of_eq (Finset.sum_congr rfl (fun j _ => abs_of_nonneg (hg_nn j)))
  have hm0 : (moms.getD 0 (IBox2.ofInt 0)).mem
      ((∑ j ∈ Finset.Ico a b, 4 * normWeight C j) * (10 * (trialCellMidpoint b : ℝ)) ^ 0) := by
    have h0 := hmoms 0 (by omega)
    rw [List.getD_eq_getElem _ _ (by omega)]
    simpa [pow_zero, mul_one] using h0
  have hdots := mem_shiftedDots2 hblen hbasis 13 0 moms
    (fun p => ∑ j ∈ Finset.Ico a b, (4 * normWeight C j) * (((j : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ p)
    (by omega) (fun p hp => by simpa only [zero_add] using hmoms p hp)
  have hres := mem_evalBlockDegsFromDots hlo hhi hphi_aff hMu_nn hphi_bd hG_nn hg_bd
    (by positivity) (tail_mono_le (norm_nonneg _) (norm_wNeg_mul_2048_le m))
    hexpC (mem_remBoxForM m) hexpR hcBox hdBox hpMaxBox 13 0
    (shiftedDots2 basis 13 moms) (moms.getD 0 (IBox2.ofInt 0))
    (by rw [shiftedDots2_length])
    (fun s hs => by
      have h := hdots s hs
      simpa only [zero_add, pow_zero, mul_one] using h)
    hm0
  exact ⟨hres.1, fun e he => by simpa only [zero_add] using hres.2 e he⟩

private def blocksContig' : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | cur, B, [] => decide (cur = B)
  | cur, B, (a, b) :: rest => decide (a = cur ∧ a ≤ b) && blocksContig' b B rest

private lemma mem_evalPBlocksFast {C m : ℕ} {basis : List CBox2} (hblen : basis.length = 26)
    (hbasis : ∀ n (hn : n < 26),
      (basis[n]'(by omega)).mem ((wNeg m * (2048 : ℂ)) ^ n / (Nat.factorial n : ℂ))) :
    ∀ (blocks : List (ℕ × ℕ × ℕ × List IBox2)) (A cur : ℕ) (init : List CBox2),
      init.length = 13 →
      (∀ e < 13, (init.getD e (CBox2.ofIBox (IBox2.ofInt 0))).mem
        (∑ j ∈ Finset.Ico A cur,
          (((4 * normWeight C j * (10 * (trialCellMidpoint j : ℝ)) ^ e) : ℝ) : ℂ) *
            Complex.exp (wNeg m * (j : ℂ)))) →
      ∀ B : ℕ,
      (∀ blk ∈ blocks, blk.2.2.1 ≤ blk.1 + 2048 ∧ blk.2.1 ≤ blk.2.2.1 + 2048 + 1 ∧
        blk.2.2.2.length = 38 ∧
        ∀ p (hp : p < blk.2.2.2.length), (blk.2.2.2[p]'hp).mem
          (∑ j ∈ Finset.Ico blk.1 blk.2.1,
            (4 * normWeight C j) * (((j : ℝ) - (blk.2.2.1 : ℝ)) / (2048 : ℝ)) ^ p)) →
      (A ≤ cur ∧ blocksContig' cur B (blocks.map (fun b => (b.1, b.2.1)))) →
      let res := evalPBlocksFast basis (remBoxForM m) m blocks init
      res.length = 13 ∧
      ∀ e < 13, (res.getD e (CBox2.ofIBox (IBox2.ofInt 0))).mem
        (∑ j ∈ Finset.Ico A B,
          (((4 * normWeight C j * (10 * (trialCellMidpoint j : ℝ)) ^ e) : ℝ) : ℂ) *
            Complex.exp (wNeg m * (j : ℂ)))
  | [], A, cur, init, hilen, hinit, B, _, ⟨_, hcontig⟩ => by
      simp only [List.map_nil, blocksContig'] at hcontig
      have hcb : cur = B := of_decide_eq_true hcontig
      subst hcb
      exact ⟨hilen, hinit⟩
  | blk :: rest, A, cur, init, hilen, hinit, B, hvalid, ⟨hAcur, hcontig⟩ => by
      simp only [List.map_cons, blocksContig', Bool.and_eq_true, decide_eq_true_eq] at hcontig
      rcases hcontig with ⟨⟨h1, h2⟩, hrest_c⟩
      have hbv := hvalid blk (List.mem_cons_self ..)
      have hblk := mem_evalPBlockWithZ hbv.1 hbv.2.1 hblen hbasis hbv.2.2.1 hbv.2.2.2
      have hadd := addCBoxLists_getD hilen hblk.1 hinit hblk.2
      have hadd' : ∀ e < 13,
          ((addCBoxLists init (evalPBlockWithZ basis (remBoxForM m)
            (IBox2.ofRat (10 * 2048 * 2742997) (2624989 * 98304))
            (CBox2.expNegRoot2 65536 m blk.2.2.1 1 4000)
            (IBox2.expSplit2 (-(blk.2.2.1 : ℤ)) 4000)
            (IBox2.ofRat (10 * (2 * (blk.2.2.1 : ℤ) + 1) * 2742997) (2 * (2624989 * 98304)))
            (IBox2.ofRat (10 * (2 * (blk.2.1 : ℤ) + 1) * 2742997) (2 * (2624989 * 98304)))
            blk.2.2.2)).getD e (CBox2.ofIBox (IBox2.ofInt 0))).mem
          (∑ j ∈ Finset.Ico A blk.2.1,
            (((4 * normWeight C j * (10 * (trialCellMidpoint j : ℝ)) ^ e) : ℝ) : ℂ) *
              Complex.exp (wNeg m * (j : ℂ))) := by
        intro e he
        have h := hadd.2 e he
        rw [h1, Finset.sum_Ico_consecutive _ hAcur (h1 ▸ h2)] at h
        exact h
      unfold evalPBlocksFast
      dsimp only
      rw [List.foldl_cons]
      exact mem_evalPBlocksFast hblen hbasis rest A blk.2.1 _ hadd.1 hadd' B
        (fun b hb => hvalid b (List.mem_cons_of_mem blk hb)) ⟨hAcur.trans (h1 ▸ h2), hrest_c⟩

private lemma mem_evalPTailsTriplesFast {m : ℕ} {basis : List CBox2} (hblen : basis.length = 26)
    (hbasis : ∀ n (hn : n < 26),
      (basis[n]'(by omega)).mem ((wNeg m * (2048 : ℂ)) ^ n / (Nat.factorial n : ℂ))) :
    ∀ (triples : List (ℕ × ℕ × ℕ × List IBox2 × List IBox2 × List IBox2)) (A cur : ℕ)
      (init0 init1 init2 : List CBox2),
      init0.length = 13 → init1.length = 13 → init2.length = 13 →
      (∀ e < 13, (init0.getD e (CBox2.ofIBox (IBox2.ofInt 0))).mem
        (∑ j ∈ Finset.Ico A cur,
          (((4 * normWeight 68225 j * (10 * (trialCellMidpoint j : ℝ)) ^ e) : ℝ) : ℂ) *
            Complex.exp (wNeg m * (j : ℂ)))) →
      (∀ e < 13, (init1.getD e (CBox2.ofIBox (IBox2.ofInt 0))).mem
        (∑ j ∈ Finset.Ico A cur,
          (((4 * normWeight 49152 j * (10 * (trialCellMidpoint j : ℝ)) ^ e) : ℝ) : ℂ) *
            Complex.exp (wNeg m * (j : ℂ)))) →
      (∀ e < 13, (init2.getD e (CBox2.ofIBox (IBox2.ofInt 0))).mem
        (∑ j ∈ Finset.Ico A cur,
          (((4 * normWeight 46580 j * (10 * (trialCellMidpoint j : ℝ)) ^ e) : ℝ) : ℂ) *
            Complex.exp (wNeg m * (j : ℂ)))) →
      ∀ B : ℕ,
      (∀ t ∈ triples, t.2.2.1 ≤ t.1 + 2048 ∧ t.2.1 ≤ t.2.2.1 + 2048 + 1 ∧
        t.2.2.2.1.length = 38 ∧
        (∀ p (hp : p < t.2.2.2.1.length), (t.2.2.2.1[p]'hp).mem
          (∑ j ∈ Finset.Ico t.1 t.2.1,
            (4 * normWeight 68225 j) * (((j : ℝ) - (t.2.2.1 : ℝ)) / (2048 : ℝ)) ^ p)) ∧
        t.2.2.2.2.1.length = 38 ∧
        (∀ p (hp : p < t.2.2.2.2.1.length), (t.2.2.2.2.1[p]'hp).mem
          (∑ j ∈ Finset.Ico t.1 t.2.1,
            (4 * normWeight 49152 j) * (((j : ℝ) - (t.2.2.1 : ℝ)) / (2048 : ℝ)) ^ p)) ∧
        t.2.2.2.2.2.length = 38 ∧
        (∀ p (hp : p < t.2.2.2.2.2.length), (t.2.2.2.2.2[p]'hp).mem
          (∑ j ∈ Finset.Ico t.1 t.2.1,
            (4 * normWeight 46580 j) * (((j : ℝ) - (t.2.2.1 : ℝ)) / (2048 : ℝ)) ^ p))) →
      (A ≤ cur ∧ blocksContig' cur B (triples.map (fun t => (t.1, t.2.1)))) →
      let res := evalPTailsTriplesFast basis (remBoxForM m) m triples init0 init1 init2
      (res.1.length = 13 ∧
        ∀ e < 13, (res.1.getD e (CBox2.ofIBox (IBox2.ofInt 0))).mem
          (∑ j ∈ Finset.Ico A B,
            (((4 * normWeight 68225 j * (10 * (trialCellMidpoint j : ℝ)) ^ e) : ℝ) : ℂ) *
              Complex.exp (wNeg m * (j : ℂ)))) ∧
      (res.2.1.length = 13 ∧
        ∀ e < 13, (res.2.1.getD e (CBox2.ofIBox (IBox2.ofInt 0))).mem
          (∑ j ∈ Finset.Ico A B,
            (((4 * normWeight 49152 j * (10 * (trialCellMidpoint j : ℝ)) ^ e) : ℝ) : ℂ) *
              Complex.exp (wNeg m * (j : ℂ)))) ∧
      (res.2.2.length = 13 ∧
        ∀ e < 13, (res.2.2.getD e (CBox2.ofIBox (IBox2.ofInt 0))).mem
          (∑ j ∈ Finset.Ico A B,
            (((4 * normWeight 46580 j * (10 * (trialCellMidpoint j : ℝ)) ^ e) : ℝ) : ℂ) *
              Complex.exp (wNeg m * (j : ℂ))))
  | [], A, cur, init0, init1, init2, h0l, h1l, h2l, h0, h1, h2, B, _, ⟨_, hcontig⟩ => by
      simp only [List.map_nil, blocksContig'] at hcontig
      have hcb : cur = B := of_decide_eq_true hcontig
      subst hcb
      exact ⟨⟨h0l, h0⟩, ⟨h1l, h1⟩, ⟨h2l, h2⟩⟩
  | t :: rest, A, cur, init0, init1, init2, h0l, h1l, h2l, h0, h1, h2, B, hvalid, ⟨hAcur, hcontig⟩ => by
      simp only [List.map_cons, blocksContig', Bool.and_eq_true, decide_eq_true_eq] at hcontig
      rcases hcontig with ⟨⟨hc1, hc2⟩, hrest_c⟩
      have htv := hvalid t (List.mem_cons_self ..)
      have hb0 := mem_evalPBlockWithZ htv.1 htv.2.1 hblen hbasis htv.2.2.1 htv.2.2.2.1
      have hb1 := mem_evalPBlockWithZ htv.1 htv.2.1 hblen hbasis htv.2.2.2.2.1 htv.2.2.2.2.2.1
      have hb2 := mem_evalPBlockWithZ htv.1 htv.2.1 hblen hbasis htv.2.2.2.2.2.2.1 htv.2.2.2.2.2.2.2
      have ha0 := addCBoxLists_getD h0l hb0.1 h0 hb0.2
      have ha1 := addCBoxLists_getD h1l hb1.1 h1 hb1.2
      have ha2 := addCBoxLists_getD h2l hb2.1 h2 hb2.2
      have ha0' : ∀ e < 13,
          ((addCBoxLists init0 (evalPBlockWithZ basis (remBoxForM m)
            (IBox2.ofRat (10 * 2048 * 2742997) (2624989 * 98304))
            (CBox2.expNegRoot2 65536 m t.2.2.1 1 4000)
            (IBox2.expSplit2 (-(t.2.2.1 : ℤ)) 4000)
            (IBox2.ofRat (10 * (2 * (t.2.2.1 : ℤ) + 1) * 2742997) (2 * (2624989 * 98304)))
            (IBox2.ofRat (10 * (2 * (t.2.1 : ℤ) + 1) * 2742997) (2 * (2624989 * 98304)))
            t.2.2.2.1)).getD e (CBox2.ofIBox (IBox2.ofInt 0))).mem
          (∑ j ∈ Finset.Ico A t.2.1,
            (((4 * normWeight 68225 j * (10 * (trialCellMidpoint j : ℝ)) ^ e) : ℝ) : ℂ) *
              Complex.exp (wNeg m * (j : ℂ))) := fun e he => by
        have h := ha0.2 e he; rw [hc1, Finset.sum_Ico_consecutive _ hAcur (hc1 ▸ hc2)] at h; exact h
      have ha1' : ∀ e < 13,
          ((addCBoxLists init1 (evalPBlockWithZ basis (remBoxForM m)
            (IBox2.ofRat (10 * 2048 * 2742997) (2624989 * 98304))
            (CBox2.expNegRoot2 65536 m t.2.2.1 1 4000)
            (IBox2.expSplit2 (-(t.2.2.1 : ℤ)) 4000)
            (IBox2.ofRat (10 * (2 * (t.2.2.1 : ℤ) + 1) * 2742997) (2 * (2624989 * 98304)))
            (IBox2.ofRat (10 * (2 * (t.2.1 : ℤ) + 1) * 2742997) (2 * (2624989 * 98304)))
            t.2.2.2.2.1)).getD e (CBox2.ofIBox (IBox2.ofInt 0))).mem
          (∑ j ∈ Finset.Ico A t.2.1,
            (((4 * normWeight 49152 j * (10 * (trialCellMidpoint j : ℝ)) ^ e) : ℝ) : ℂ) *
              Complex.exp (wNeg m * (j : ℂ))) := fun e he => by
        have h := ha1.2 e he; rw [hc1, Finset.sum_Ico_consecutive _ hAcur (hc1 ▸ hc2)] at h; exact h
      have ha2' : ∀ e < 13,
          ((addCBoxLists init2 (evalPBlockWithZ basis (remBoxForM m)
            (IBox2.ofRat (10 * 2048 * 2742997) (2624989 * 98304))
            (CBox2.expNegRoot2 65536 m t.2.2.1 1 4000)
            (IBox2.expSplit2 (-(t.2.2.1 : ℤ)) 4000)
            (IBox2.ofRat (10 * (2 * (t.2.2.1 : ℤ) + 1) * 2742997) (2 * (2624989 * 98304)))
            (IBox2.ofRat (10 * (2 * (t.2.1 : ℤ) + 1) * 2742997) (2 * (2624989 * 98304)))
            t.2.2.2.2.2)).getD e (CBox2.ofIBox (IBox2.ofInt 0))).mem
          (∑ j ∈ Finset.Ico A t.2.1,
            (((4 * normWeight 46580 j * (10 * (trialCellMidpoint j : ℝ)) ^ e) : ℝ) : ℂ) *
              Complex.exp (wNeg m * (j : ℂ))) := fun e he => by
        have h := ha2.2 e he; rw [hc1, Finset.sum_Ico_consecutive _ hAcur (hc1 ▸ hc2)] at h; exact h
      unfold evalPTailsTriplesFast
      dsimp only
      rw [List.foldl_cons]
      exact mem_evalPTailsTriplesFast hblen hbasis rest A t.2.1 _ _ _
        ha0.1 ha1.1 ha2.1 ha0' ha1' ha2' B
        (fun x hx => hvalid x (List.mem_cons_of_mem t hx)) ⟨hAcur.trans (hc1 ▸ hc2), hrest_c⟩

private lemma mem_evalQBlockFromDots {a b jc m : ℕ} (_hab : a < b)
    (hlo : jc ≤ a + 2048) (hhi : b ≤ jc + 2048 + 1)
    {dots : List CBox2} (hdlen : dots.length = 13)
    (hdots : ∀ s (hs : s < dots.length), (dots[s]'hs).mem
      (∑ n ∈ Finset.range 26,
        ((∑ r ∈ Finset.Ico a b,
            (((r : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ (s + n) : ℝ) : ℂ) *
          ((wPos m * (2048 : ℂ)) ^ n / (Nat.factorial n : ℂ)))) :
    let hNum : ℤ := 2742997
    let hDen : ℤ := 2624989 * 98304
    let dBox := IBox2.ofRat (10 * 2048 * hNum) hDen
    let res := evalQBlockFromDots (remBoxForM m) dBox m a b jc dots
    res.length = 13 ∧
    ∀ k < 13, (res.getD k (CBox2.ofIBox (IBox2.ofInt 0))).mem
      (∑ r ∈ Finset.Ico a b,
        (((10 * radialU r) ^ k : ℝ) : ℂ) * Complex.exp (wPos m * (r : ℂ))) := by
  dsimp only [evalQBlockFromDots]
  let hNum : ℤ := 2742997
  let hDen : ℤ := 2624989 * 98304
  have hMesh : (trialMesh : ℝ) = (hNum : ℝ) / (hDen : ℝ) := by
    unfold trialMesh; push_cast; norm_num [hNum, hDen]
  have hexpC : (CBox2.expPosConjRoot2 65536 m jc 1 4000).mem (Complex.exp (wPos m * (jc : ℂ))) := by
    rw [exp_wPos_mul_eq]
    simpa using CBox2.mem_expPosConjRoot2 (K := 65536) (m := m) (jc := jc) (sigmaNum := 1) (sigmaDen := 4000)
      (by norm_num) (by norm_num)
  have hexpR : (IBox2.expSplit2 (jc : ℤ) 4000).mem (Real.exp ((wPos m).re * (jc : ℝ))) := by
    have h := IBox2.mem_expSplit2 (jc : ℤ) (den := 4000) (by norm_num)
    have heq : ((jc : ℤ) : ℝ) / ((4000 : ℤ) : ℝ) = (wPos m).re * (jc : ℝ) := by
      unfold wPos; simp; ring
    rwa [heq] at h
  have hcBox : ((IBox2.ofRat (10 * ((jc : ℤ) + 20) * hNum) hDen).sub (IBox2.ofInt 9)).mem
      (10 * radialU jc) := by
    have h1 : (IBox2.ofRat (10 * ((jc : ℤ) + 20) * hNum) hDen).mem
        (10 * (((jc : ℝ) + 20) * (trialMesh : ℝ))) := by
      have heq : ((10 * ((jc : ℤ) + 20) * hNum : ℤ) : ℝ) / (hDen : ℝ) =
          10 * (((jc : ℝ) + 20) * (trialMesh : ℝ)) := by rw [hMesh]; push_cast; ring
      rw [← heq]; exact IBox2.mem_ofRat _ (by positivity)
    have hsub := IBox2.mem_sub h1 (IBox2.mem_ofInt 9)
    have heq2 : 10 * (((jc : ℝ) + 20) * (trialMesh : ℝ)) - ((9 : ℤ) : ℝ) = 10 * radialU jc := by
      unfold radialU; push_cast; ring
    rwa [heq2] at hsub
  have hdBox : (IBox2.ofRat (10 * 2048 * hNum) hDen).mem (10 * (2048 : ℝ) * (trialMesh : ℝ)) := by
    have heq : ((10 * 2048 * hNum : ℤ) : ℝ) / (hDen : ℝ) = 10 * (2048 : ℝ) * (trialMesh : ℝ) := by
      rw [hMesh]; push_cast; ring
    rw [← heq]; exact IBox2.mem_ofRat _ (by positivity)
  set M_u : ℝ := max |10 * radialU a| |10 * radialU (b - 1)|
  have hMu_nn : 0 ≤ M_u := le_trans (abs_nonneg _) (le_max_left _ _)
  have hMu_box : (IBox2.ofRat
      (intMaxFast (Int.natAbs (10 * ((a : ℤ) + 20) * hNum - 9 * hDen))
                  (Int.natAbs (10 * (((b - 1 : ℕ) : ℤ) + 20) * hNum - 9 * hDen))) hDen).mem M_u := by
    have hDen_pos : (0 : ℝ) < (hDen : ℝ) := by positivity
    have hnatAbs_cast : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
      intro z; cases z <;> simp [Int.negSucc_eq]
    have habs_div : ∀ x : ℝ, |x| / (hDen : ℝ) = |x / (hDen : ℝ)| := fun x => by
      rw [abs_div, abs_of_pos hDen_pos]
    have hua : (((Int.natAbs (10 * ((a : ℤ) + 20) * hNum - 9 * hDen) : ℕ) : ℤ) : ℝ) / (hDen : ℝ) =
        |10 * radialU a| := by
      unfold radialU; rw [hMesh, Int.cast_natCast, hnatAbs_cast, habs_div]
      apply congrArg abs; push_cast; rw [sub_div, mul_div_cancel_right₀ _ hDen_pos.ne']; ring
    have hub : (((Int.natAbs (10 * (((b - 1 : ℕ) : ℤ) + 20) * hNum - 9 * hDen) : ℕ) : ℤ) : ℝ) / (hDen : ℝ) =
        |10 * radialU (b - 1)| := by
      unfold radialU; rw [hMesh, Int.cast_natCast, hnatAbs_cast, habs_div]
      apply congrArg abs; push_cast; rw [sub_div, mul_div_cancel_right₀ _ hDen_pos.ne']; ring
    have hmax_div : ∀ x y : ℝ, max x y / (hDen : ℝ) = max (x / (hDen : ℝ)) (y / (hDen : ℝ)) := by
      intro x y
      rcases le_total x y with hxy | hyx
      · rw [max_eq_right hxy, max_eq_right (div_le_div_of_nonneg_right hxy hDen_pos.le)]
      · rw [max_eq_left hyx, max_eq_left (div_le_div_of_nonneg_right hyx hDen_pos.le)]
    have hmax_eq :
        ((intMaxFast (Int.natAbs (10 * ((a : ℤ) + 20) * hNum - 9 * hDen))
          (Int.natAbs (10 * (((b - 1 : ℕ) : ℤ) + 20) * hNum - 9 * hDen)) : ℤ) : ℝ) / (hDen : ℝ) = M_u := by
      rw [intMaxFast_eq, Int.cast_max, hmax_div, hua, hub]
    rw [← hmax_eq]; exact IBox2.mem_ofRat _ (by positivity)
  have hphi_aff : ∀ r ∈ Finset.Ico a b,
      10 * radialU r =
        10 * radialU jc + (10 * (2048 : ℝ) * (trialMesh : ℝ)) * (((r : ℝ) - (jc : ℝ)) / (2048 : ℝ)) := by
    intro r _; unfold radialU; ring
  have hphi_bd : ∀ r ∈ Finset.Ico a b, |10 * radialU r| ≤ M_u := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    have hra : 10 * radialU a ≤ 10 * radialU r := by
      unfold radialU
      have h1 : (a : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.1
      nlinarith [trialMesh_pos]
    have hrb : 10 * radialU r ≤ 10 * radialU (b - 1) := by
      unfold radialU
      have h2 : (r : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ b - 1)
      nlinarith [trialMesh_pos]
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (10 * radialU a), le_max_left |10 * radialU a| |10 * radialU (b - 1)|],
           by linarith [le_abs_self (10 * radialU (b - 1)), le_max_right |10 * radialU a| |10 * radialU (b - 1)|]⟩
  have hg_bd : ∑ _r ∈ Finset.Ico a b, |(1 : ℝ)| ≤ ((b - a : ℕ) : ℝ) := by
    simp [Nat.card_Ico]
  have huPow0 : (IBox2.ofInt ((b - a : ℕ) : ℤ)).mem (((b - a : ℕ) : ℝ) * M_u ^ 0) := by
    simpa [pow_zero, mul_one] using IBox2.mem_ofInt ((b - a : ℕ) : ℤ)
  have hres := mem_evalBlockDegsFromDots (g := fun _ => (1 : ℝ)) (φ := fun r => 10 * radialU r)
    hlo hhi hphi_aff hMu_nn hphi_bd (Nat.cast_nonneg _) hg_bd
    (by positivity) (tail_mono_le (norm_nonneg _) (norm_wPos_mul_2048_le m))
    hexpC (mem_remBoxForM m) hexpR hcBox hdBox hMu_box 13 0 dots (IBox2.ofInt ((b - a : ℕ) : ℤ))
    (by omega)
    (fun s hs => by
      have h := hdots s hs
      simpa only [one_mul, pow_zero, mul_one] using h)
    huPow0
  exact ⟨hres.1, fun k hk => by simpa only [zero_add, one_mul] using hres.2 k hk⟩

private lemma pBlocksShared_valid' (C : ℕ) (hC : 46580 ≤ C) :
    ∀ blk ∈ pBlocksShared, blk.2.2.1 ≤ blk.1 + 2048 ∧ blk.2.1 ≤ blk.2.2.1 + 2048 + 1 ∧
      blk.2.2.2.length = 38 ∧
      ∀ p (hp : p < blk.2.2.2.length), (blk.2.2.2[p]'hp).mem
        (∑ j ∈ Finset.Ico blk.1 blk.2.1,
          (4 * normWeight C j) * (((j : ℝ) - (blk.2.2.1 : ℝ)) / (2048 : ℝ)) ^ p) := by
  intro blk hmem
  simp only [pBlocksShared, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only; exact ⟨by omega, by omega, (mem_pMoms_shared_0 C hC).1, (mem_pMoms_shared_0 C hC).2⟩
  · dsimp only; exact ⟨by omega, by omega, (mem_pMoms_shared_1 C hC).1, (mem_pMoms_shared_1 C hC).2⟩
  · dsimp only; exact ⟨by omega, by omega, (mem_pMoms_shared_2 C hC).1, (mem_pMoms_shared_2 C hC).2⟩
  · dsimp only; exact ⟨by omega, by omega, (mem_pMoms_shared_3 C hC).1, (mem_pMoms_shared_3 C hC).2⟩
  · dsimp only; exact ⟨by omega, by omega, (mem_pMoms_shared_4 C hC).1, (mem_pMoms_shared_4 C hC).2⟩
  · dsimp only; exact ⟨by omega, by omega, (mem_pMoms_shared_5 C hC).1, (mem_pMoms_shared_5 C hC).2⟩
  · dsimp only; exact ⟨by omega, by omega, (mem_pMoms_shared_6 C hC).1, (mem_pMoms_shared_6 C hC).2⟩
  · dsimp only; exact ⟨by omega, by omega, (mem_pMoms_shared_7 C hC).1, (mem_pMoms_shared_7 C hC).2⟩
  · dsimp only; exact ⟨by omega, by omega, (mem_pMoms_shared_8 C hC).1, (mem_pMoms_shared_8 C hC).2⟩
  · dsimp only; exact ⟨by omega, by omega, (mem_pMoms_shared_9 C hC).1, (mem_pMoms_shared_9 C hC).2⟩
  · dsimp only; exact ⟨by omega, by omega, (mem_pMoms_shared_10 C hC).1, (mem_pMoms_shared_10 C hC).2⟩
  · dsimp only; exact ⟨by omega, by omega, (mem_pMoms_shared_11 C hC).1, (mem_pMoms_shared_11 C hC).2⟩

private lemma pTailTriples_valid :
    ∀ t ∈ pTailTriples, t.2.2.1 ≤ t.1 + 2048 ∧ t.2.1 ≤ t.2.2.1 + 2048 + 1 ∧
      t.2.2.2.1.length = 38 ∧
      (∀ p (hp : p < t.2.2.2.1.length), (t.2.2.2.1[p]'hp).mem
        (∑ j ∈ Finset.Ico t.1 t.2.1,
          (4 * normWeight 68225 j) * (((j : ℝ) - (t.2.2.1 : ℝ)) / (2048 : ℝ)) ^ p)) ∧
      t.2.2.2.2.1.length = 38 ∧
      (∀ p (hp : p < t.2.2.2.2.1.length), (t.2.2.2.2.1[p]'hp).mem
        (∑ j ∈ Finset.Ico t.1 t.2.1,
          (4 * normWeight 49152 j) * (((j : ℝ) - (t.2.2.1 : ℝ)) / (2048 : ℝ)) ^ p)) ∧
      t.2.2.2.2.2.length = 38 ∧
      (∀ p (hp : p < t.2.2.2.2.2.length), (t.2.2.2.2.2[p]'hp).mem
        (∑ j ∈ Finset.Ico t.1 t.2.1,
          (4 * normWeight 46580 j) * (((j : ℝ) - (t.2.2.1 : ℝ)) / (2048 : ℝ)) ^ p)) := by
  intro t hmem
  simp only [pTailTriples, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only; exact ⟨by omega, by omega, (mem_pMoms_hi_13 68225 le_rfl).1, (mem_pMoms_hi_13 68225 le_rfl).2, mem_pMomsT_49152_13.1, mem_pMomsT_49152_13.2, mem_pMomsT_46580_13.1, mem_pMomsT_46580_13.2⟩
  · dsimp only; exact ⟨by omega, by omega, (mem_pMoms_hi_14 68225 le_rfl).1, (mem_pMoms_hi_14 68225 le_rfl).2, mem_pMomsT_49152_14.1, mem_pMomsT_49152_14.2, mem_pMomsT_46580_14.1, mem_pMomsT_46580_14.2⟩
  · dsimp only; exact ⟨by omega, by omega, (mem_pMoms_hi_15 68225 le_rfl).1, (mem_pMoms_hi_15 68225 le_rfl).2, mem_pMomsT_49152_15.1, mem_pMomsT_49152_15.2, mem_pMomsT_46580_15.1, mem_pMomsT_46580_15.2⟩
  · dsimp only; exact ⟨by omega, by omega, (mem_pMoms_hi_16 68225 le_rfl).1, (mem_pMoms_hi_16 68225 le_rfl).2, mem_pMomsT_49152_16.1, mem_pMomsT_49152_16.2, mem_pMomsT_46580_16.1, mem_pMomsT_46580_16.2⟩
  · dsimp only; exact ⟨by omega, by omega, (mem_pMoms_hi_17 68225 le_rfl).1, (mem_pMoms_hi_17 68225 le_rfl).2, mem_pMomsT_49152_17.1, mem_pMomsT_49152_17.2, mem_pMomsT_46580_17.1, mem_pMomsT_46580_17.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_68225_18.1, mem_pMomsT_68225_18.2, mem_pMomsT_49152_18.1, mem_pMomsT_49152_18.2, mem_pMomsT_46580_18.1, mem_pMomsT_46580_18.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_68225_19.1, mem_pMomsT_68225_19.2, mem_pMomsT_49152_19.1, mem_pMomsT_49152_19.2, mem_pMomsT_46580_19.1, mem_pMomsT_46580_19.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_68225_20.1, mem_pMomsT_68225_20.2, mem_pMomsT_49152_20.1, mem_pMomsT_49152_20.2, mem_pMomsT_46580_20.1, mem_pMomsT_46580_20.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_68225_21.1, mem_pMomsT_68225_21.2, mem_pMomsT_49152_21.1, mem_pMomsT_49152_21.2, mem_pMomsT_46580_21.1, mem_pMomsT_46580_21.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_68225_22.1, mem_pMomsT_68225_22.2, mem_pMomsT_49152_22.1, mem_pMomsT_49152_22.2, mem_pMomsT_46580_22.1, mem_pMomsT_46580_22.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_68225_23.1, mem_pMomsT_68225_23.2, mem_pMomsT_49152_23.1, mem_pMomsT_49152_23.2, mem_pMomsT_46580_23.1, mem_pMomsT_46580_23.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_68225_24.1, mem_pMomsT_68225_24.2, mem_pMomsT_49152_24.1, mem_pMomsT_49152_24.2, mem_pMomsT_46580_24.1, mem_pMomsT_46580_24.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_68225_25.1, mem_pMomsT_68225_25.2, mem_pMomsT_49152_25.1, mem_pMomsT_49152_25.2, mem_pMomsT_46580_25.1, mem_pMomsT_46580_25.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_68225_26.1, mem_pMomsT_68225_26.2, mem_pMomsT_49152_26.1, mem_pMomsT_49152_26.2, mem_pMomsT_46580_26.1, mem_pMomsT_46580_26.2⟩

private lemma zero13_mem_empty' (a : ℕ) :
    (List.replicate 13 (CBox2.ofIBox (IBox2.ofInt 0))).length = 13 ∧
    ∀ k < 13, ((List.replicate 13 (CBox2.ofIBox (IBox2.ofInt 0))).getD k (CBox2.ofIBox (IBox2.ofInt 0))).mem
      (∑ _r ∈ Finset.Ico a a, (0 : ℂ)) := by
  refine ⟨by simp, fun k hk => ?_⟩
  rw [Finset.Ico_self, Finset.sum_empty, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
  simpa using CBox2.mem_ofIBox (IBox2.mem_ofInt 0)

private lemma mem_dots4096_for_block {m a b jc : ℕ} {basis : List CBox2}
    (hblen : basis.length = 26)
    (hbasis : ∀ n (hn : n < 26),
      (basis[n]'(by omega)).mem ((wPos m * (2048 : ℂ)) ^ n / (Nat.factorial n : ℂ)))
    (hajc : a ≤ jc) (hab : a ≤ b) (hlen : b - a = 4096) (hrel : jc - a = 2048) :
    ∀ s (hs : s < (shiftedDots2 basis 13 unitMoms_4096).length),
      ((shiftedDots2 basis 13 unitMoms_4096)[s]'hs).mem
        (∑ n ∈ Finset.range 26,
          ((∑ r ∈ Finset.Ico a b, (((r : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ (s + n) : ℝ) : ℂ) *
            ((wPos m * (2048 : ℂ)) ^ n / (Nat.factorial n : ℂ))) := by
  have hm := mem_shiftedDots2 hblen hbasis 13 0 unitMoms_4096
    (fun p => ∑ r ∈ Finset.Ico a b, (((r : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ p)
    (by rw [mem_unitMoms_4096.1])
    (fun p hp => by
      simp only [zero_add]
      rw [show (2048 : ℝ) = ((2048 : ℕ) : ℝ) by norm_num,
        sum_Ico_eq_sum_range_shift (W := 2048) hajc hab p, hlen, hrel]
      exact mem_unitMoms_4096.2 p hp)
  intro s hs
  simpa only [zero_add] using hm s hs

private lemma mem_evalQShell0PrefixFast {m : ℕ} {basis : List CBox2}
    (hblen : basis.length = 26)
    (hbasis : ∀ n (hn : n < 26),
      (basis[n]'(by omega)).mem ((wPos m * (2048 : ℂ)) ^ n / (Nat.factorial n : ℂ))) :
    let hNum : ℤ := 2742997
    let hDen : ℤ := 2624989 * 98304
    let dBox := IBox2.ofRat (10 * 2048 * hNum) hDen
    let dots4096 := shiftedDots2 basis 13 unitMoms_4096
    let res := evalQShell0PrefixFast (remBoxForM m) dBox m dots4096
    res.length = 13 ∧
    ∀ k < 13, (res.getD k (CBox2.ofIBox (IBox2.ofInt 0))).mem
      (∑ r ∈ Finset.Ico 0 86016,
        (((10 * radialU r) ^ k : ℝ) : ℂ) * Complex.exp (wPos m * (r : ℂ))) := by
  dsimp only [evalQShell0PrefixFast]
  let hNum : ℤ := 2742997
  let hDen : ℤ := 2624989 * 98304
  let dBox := IBox2.ofRat (10 * 2048 * hNum) hDen
  let dots4096 := shiftedDots2 basis 13 unitMoms_4096
  have haux : ∀ n : ℕ,
      let res := (List.range n).foldl (fun acc i =>
        addCBoxLists acc (evalQBlockFromDots (remBoxForM m) dBox m
          (4096 * i) (4096 * (i + 1)) (4096 * i + 2048) dots4096))
        (List.replicate 13 (CBox2.ofIBox (IBox2.ofInt 0)))
      res.length = 13 ∧
      ∀ k < 13, (res.getD k (CBox2.ofIBox (IBox2.ofInt 0))).mem
        (∑ r ∈ Finset.Ico 0 (4096 * n),
          (((10 * radialU r) ^ k : ℝ) : ℂ) * Complex.exp (wPos m * (r : ℂ))) := by
    intro n
    induction n with
    | zero =>
        simp only [List.range_zero, List.foldl_nil, mul_zero]
        have hz := zero13_mem_empty' 0
        exact ⟨hz.1, fun k hk => by simpa [Finset.Ico_self] using hz.2 k hk⟩
    | succ i ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hblk := mem_evalQBlockFromDots (a := 4096 * i) (b := 4096 * (i + 1)) (jc := 4096 * i + 2048)
          (by omega) (by omega) (by omega) (shiftedDots2_length basis 13 unitMoms_4096)
          (mem_dots4096_for_block hblen hbasis (by omega) (by omega) (by omega) (by omega))
        have hadd := addCBoxLists_getD ih.1 hblk.1 ih.2 hblk.2
        refine ⟨hadd.1, fun k hk => ?_⟩
        have h := hadd.2 k hk
        rw [Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega : 4096 * i ≤ 4096 * (i + 1))] at h
        exact h
  have h21 := haux 21
  rw [show 4096 * 21 = 86016 by norm_num] at h21
  exact h21

/-- Master soundness theorem for `evalAllShellsFast`: encloses `threeShellFreqRe m` for every `m`. -/
theorem mem_evalAllShellsFast (m : ℕ) :
    (evalAllShellsFast m).mem (threeShellFreqRe m) := by
  unfold evalAllShellsFast threeShellFreqRe
  set uNeg : CBox2 := ⟨IBox2.ofRat (-2048) 4000, IBox2.pi.mulFast (IBox2.ofRat (2 * (m : ℤ)) 256)⟩
  set uPos : CBox2 := ⟨IBox2.ofRat 2048 4000, (IBox2.pi.mulFast (IBox2.ofRat (2 * (m : ℤ)) 256)).neg⟩
  set basisP := evalBasis2 uNeg 26
  set basisQ := evalBasis2 uPos 26
  have hbP_len : basisP.length = 26 := evalBasis2_length uNeg 26
  have hbQ_len : basisQ.length = 26 := evalBasis2_length uPos 26
  have hbP : ∀ n (hn : n < 26), (basisP[n]'(by omega)).mem ((wNeg m * (2048 : ℂ)) ^ n / (Nat.factorial n : ℂ)) :=
    mem_evalBasis2 (mem_uNegBox m) 26
  have hbQ : ∀ n (hn : n < 26), (basisQ[n]'(by omega)).mem ((wPos m * (2048 : ℂ)) ^ n / (Nat.factorial n : ℂ)) :=
    mem_evalBasis2 (mem_uPosBox m) 26
  have hz := zero13_mem_empty' 0
  have hPsh : ∀ C (hC : 46580 ≤ C),
      (evalPBlocksFast basisP (remBoxForM m) m pBlocksShared
        (List.replicate 13 (CBox2.ofIBox (IBox2.ofInt 0)))).length = 13 ∧
      ∀ e < 13, ((evalPBlocksFast basisP (remBoxForM m) m pBlocksShared
        (List.replicate 13 (CBox2.ofIBox (IBox2.ofInt 0)))).getD e
        (CBox2.ofIBox (IBox2.ofInt 0))).mem
        (∑ j ∈ Finset.Ico 0 46580,
          (((4 * normWeight C j * (10 * (trialCellMidpoint j : ℝ)) ^ e) : ℝ) : ℂ) *
            Complex.exp (wNeg m * (j : ℂ))) := by
    intro C hC
    exact mem_evalPBlocksFast hbP_len hbP pBlocksShared 0 0 _ hz.1
      (fun e he => by simpa [Finset.Ico_self] using hz.2 e he) 46580
      (pBlocksShared_valid' C hC) ⟨le_rfl, by decide⟩
  have hb12_68 := mem_evalPBlockWithZ (C := 68225) (a := 46580) (b := 49152) (jc := 47866)
    (by omega) (by omega) hbP_len hbP
    (mem_pMoms_mid_12 68225 (by omega)).1 (mem_pMoms_mid_12 68225 (by omega)).2
  have hb12_49 := mem_evalPBlockWithZ (C := 49152) (a := 46580) (b := 49152) (jc := 47866)
    (by omega) (by omega) hbP_len hbP
    (mem_pMoms_mid_12 49152 le_rfl).1 (mem_pMoms_mid_12 49152 le_rfl).2
  have hb12_46 := mem_evalPBlockWithZ (C := 46580) (a := 46580) (b := 49152) (jc := 47866)
    (by omega) (by omega) hbP_len hbP
    mem_pMomsT_46580_12.1 mem_pMomsT_46580_12.2
  have hp0_12 := addCBoxLists_getD (hPsh 68225 (by omega)).1 hb12_68.1 (hPsh 68225 (by omega)).2 hb12_68.2
  have hp1_12 := addCBoxLists_getD (hPsh 49152 (by omega)).1 hb12_49.1 (hPsh 49152 (by omega)).2 hb12_49.2
  have hp2_12 := addCBoxLists_getD (hPsh 46580 le_rfl).1 hb12_46.1 (hPsh 46580 le_rfl).2 hb12_46.2
  have hp0_12' : ∀ e < 13, ((addCBoxLists _ _).getD e (CBox2.ofIBox (IBox2.ofInt 0))).mem
      (∑ j ∈ Finset.Ico 0 49152,
        (((4 * normWeight 68225 j * (10 * (trialCellMidpoint j : ℝ)) ^ e) : ℝ) : ℂ) *
          Complex.exp (wNeg m * (j : ℂ))) := fun e he => by
    have h := hp0_12.2 e he; rw [Finset.sum_Ico_consecutive _ (by omega) (by omega)] at h; exact h
  have hp1_12' : ∀ e < 13, ((addCBoxLists _ _).getD e (CBox2.ofIBox (IBox2.ofInt 0))).mem
      (∑ j ∈ Finset.Ico 0 49152,
        (((4 * normWeight 49152 j * (10 * (trialCellMidpoint j : ℝ)) ^ e) : ℝ) : ℂ) *
          Complex.exp (wNeg m * (j : ℂ))) := fun e he => by
    have h := hp1_12.2 e he; rw [Finset.sum_Ico_consecutive _ (by omega) (by omega)] at h; exact h
  have hp2_12' : ∀ e < 13, ((addCBoxLists _ _).getD e (CBox2.ofIBox (IBox2.ofInt 0))).mem
      (∑ j ∈ Finset.Ico 0 49152,
        (((4 * normWeight 46580 j * (10 * (trialCellMidpoint j : ℝ)) ^ e) : ℝ) : ℂ) *
          Complex.exp (wNeg m * (j : ℂ))) := fun e he => by
    have h := hp2_12.2 e he; rw [Finset.sum_Ico_consecutive _ (by omega) (by omega)] at h; exact h
  have hPTails := mem_evalPTailsTriplesFast hbP_len hbP pTailTriples 0 49152 _ _ _
    hp0_12.1 hp1_12.1 hp2_12.1 hp0_12' hp1_12' hp2_12' 98264 pTailTriples_valid ⟨by omega, by decide⟩
  have hQ0Pre := mem_evalQShell0PrefixFast hbQ_len hbQ
  have hQ0Tail := mem_evalQBlockFromDots (a := 86016) (b := 89197) (jc := 87606)
    (by omega) (by omega) (by omega) (shiftedDots2_length basisQ 13 unitMoms_3181)
    (fun s hs => by
      have hm := mem_shiftedDots2 hbQ_len hbQ 13 0 unitMoms_3181
        (fun p => ∑ r ∈ Finset.Ico (86016 : ℕ) 89197, (((r : ℝ) - ((87606 : ℕ) : ℝ)) / (2048 : ℝ)) ^ p)
        (by rw [mem_unitMoms_3181.1])
        (fun p hp => by
          simp only [zero_add]
          rw [show (2048 : ℝ) = ((2048 : ℕ) : ℝ) by norm_num,
            sum_Ico_eq_sum_range_shift (W := 2048) (by omega) (by omega) p]
          convert mem_unitMoms_3181.2 p hp using 2; norm_num)
      simpa only [zero_add] using hm s hs)
  have hQ0 := addCBoxLists_getD hQ0Pre.1 hQ0Tail.1 hQ0Pre.2 hQ0Tail.2
  have hQ0' : ∀ k < 13, ((addCBoxLists _ _).getD k (CBox2.ofIBox (IBox2.ofInt 0))).mem
      (∑ r ∈ Finset.Ico 0 89197,
        (((10 * radialU r) ^ k : ℝ) : ℂ) * Complex.exp (wPos m * (r : ℂ))) := fun k hk => by
    have h := hQ0.2 k hk; rw [Finset.sum_Ico_consecutive _ (by omega) (by omega)] at h; exact h
  have hQ1Pre := mem_evalQBlockFromDots (a := 89197) (b := 93293) (jc := 91245)
    (by omega) (by omega) (by omega) (shiftedDots2_length basisQ 13 unitMoms_4096)
    (mem_dots4096_for_block hbQ_len hbQ (by omega) (by omega) (by omega) (by omega))
  have hQ1Tail := mem_evalQBlockFromDots (a := 93293) (b := 95599) (jc := 94446)
    (by omega) (by omega) (by omega) (shiftedDots2_length basisQ 13 unitMoms_2306)
    (fun s hs => by
      have hm := mem_shiftedDots2 hbQ_len hbQ 13 0 unitMoms_2306
        (fun p => ∑ r ∈ Finset.Ico (93293 : ℕ) 95599, (((r : ℝ) - ((94446 : ℕ) : ℝ)) / (2048 : ℝ)) ^ p)
        (by rw [mem_unitMoms_2306.1])
        (fun p hp => by
          simp only [zero_add]
          rw [show (2048 : ℝ) = ((2048 : ℕ) : ℝ) by norm_num,
            sum_Ico_eq_sum_range_shift (W := 2048) (by omega) (by omega) p]
          convert mem_unitMoms_2306.2 p hp using 2; norm_num)
      simpa only [zero_add] using hm s hs)
  have hQ1 := addCBoxLists_getD hQ1Pre.1 hQ1Tail.1 hQ1Pre.2 hQ1Tail.2
  have hQ1' : ∀ k < 13, ((addCBoxLists _ _).getD k (CBox2.ofIBox (IBox2.ofInt 0))).mem
      (∑ r ∈ Finset.Ico 89197 95599,
        (((10 * radialU r) ^ k : ℝ) : ℂ) * Complex.exp (wPos m * (r : ℂ))) := fun k hk => by
    have h := hQ1.2 k hk; rw [Finset.sum_Ico_consecutive _ (by omega) (by omega)] at h; exact h
  have hQ2 := mem_evalQBlockFromDots (a := 95599) (b := 98264) (jc := 96931)
    (by omega) (by omega) (by omega) (shiftedDots2_length basisQ 13 unitMoms_2665)
    (fun s hs => by
      have hm := mem_shiftedDots2 hbQ_len hbQ 13 0 unitMoms_2665
        (fun p => ∑ r ∈ Finset.Ico (95599 : ℕ) 98264, (((r : ℝ) - ((96931 : ℕ) : ℝ)) / (2048 : ℝ)) ^ p)
        (by rw [mem_unitMoms_2665.1])
        (fun p hp => by
          simp only [zero_add]
          rw [show (2048 : ℝ) = ((2048 : ℕ) : ℝ) by norm_num,
            sum_Ico_eq_sum_range_shift (W := 2048) (by omega) (by omega) p]
          convert mem_unitMoms_2665.2 p hp using 2; norm_num)
      simpa only [zero_add] using hm s hs)
  have hs0 := mem_evalRescaledTable2 (M := 524288) (σ := 1 / 4000) (A := 0) (B_end := 89197) (C := 68225) (m := m)
    (fun k hk => by rw [← sum_Q_eq_scaled_radialDFTWeight]; exact hQ0' k hk)
    (fun e he => by rw [← sum_P_eq_scaled_shellGenPoly]; exact hPTails.1.2 e he)
  have hs1 := mem_evalRescaledTable2 (M := 524288) (σ := 1 / 4000) (A := 89197) (B_end := 95599) (C := 49152) (m := m)
    (fun k hk => by rw [← sum_Q_eq_scaled_radialDFTWeight]; exact hQ1' k hk)
    (fun e he => by rw [← sum_P_eq_scaled_shellGenPoly]; exact hPTails.2.1.2 e he)
  have hs2 := mem_evalRescaledTable2 (M := 524288) (σ := 1 / 4000) (A := 95599) (B_end := 98264) (C := 46580) (m := m)
    (fun k hk => by rw [← sum_Q_eq_scaled_radialDFTWeight]; exact hQ2.2 k hk)
    (fun e he => by rw [← sum_P_eq_scaled_shellGenPoly]; exact hPTails.2.2.2 e he)
  have htot := IBox2.mem_add (IBox2.mem_add hs0.1 hs1.1) hs2.1
  rw [← Complex.add_re, ← Complex.add_re] at htot
  by_cases hm0 : m = 0
  · subst hm0
    simp only [beq_self_eq_true, ↓reduceIte, one_mul]
    exact htot
  · have hbeq : (m == 0) = false := beq_false_of_ne hm0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hm0]
    have h2 := IBox2.mem_add htot htot
    rwa [← two_mul] at h2

/-- Check a batch of `(m, targetBox)` enclosures using `evalAllShellsFast`. -/
def checkFreqBatch (entries : List (ℕ × IBox2)) : Bool :=
  entries.all (fun p => checkBoxSub (evalAllShellsFast p.1) p.2)

private def sumReal : List ℝ → ℝ
  | [] => 0
  | x :: xs => x + sumReal xs

private lemma sumReal_append (xs ys : List ℝ) :
    sumReal (xs ++ ys) = sumReal xs + sumReal ys := by
  induction xs with
  | nil => simp [sumReal]
  | cons x xs ih => simp [sumReal, ih, add_assoc]

private lemma list_sum_mem_bounds (f : ℕ → ℝ) :
    ∀ (L : List (ℕ × IBox2)),
      (∀ p ∈ L, p.2.mem (f p.1)) →
      (((L.map (fun p => p.2.lo)).sum : ℤ) : ℝ) / (iScale2 : ℝ) ≤
        sumReal (L.map (fun p => f p.1)) ∧
      sumReal (L.map (fun p => f p.1)) ≤
        (((L.map (fun p => p.2.hi)).sum : ℤ) : ℝ) / (iScale2 : ℝ)
  | [], _ => by
      simp only [List.map_nil, List.sum_nil, Int.cast_zero, zero_div, sumReal]
      exact ⟨le_rfl, le_rfl⟩
  | p :: rest, hmem => by
      have hp := hmem p (List.mem_cons_self ..)
      have hrest := list_sum_mem_bounds f rest (fun q hq => hmem q (List.mem_cons_of_mem p hq))
      unfold IBox2.mem at hp
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, sumReal]
      exact ⟨add_le_add hp.1 hrest.1, add_le_add hp.2 hrest.2⟩

private lemma sumReal_map_Ico (f : ℕ → ℝ) (start len : ℕ) :
    sumReal (((List.range len).map (fun i => start + i)).map f) =
      ∑ m ∈ Finset.Ico start (start + len), f m := by
  induction len with
  | zero => simp [sumReal]
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.map_append,
        List.map_singleton, sumReal_append, ih, ← Nat.add_assoc,
        Finset.sum_Ico_succ_top (Nat.le_add_right start n)]
      simp [sumReal]

private lemma sum_Ico_bounds_of_mem (f : ℕ → ℝ) {start len : ℕ} {entries : List (ℕ × IBox2)}
    {loSum hiSum : ℤ}
    (hmem : ∀ p ∈ entries, p.2.mem (f p.1))
    (hidx : entries.map Prod.fst = (List.range len).map (fun i => start + i))
    (hlo : loSum ≤ (entries.map (fun p => p.2.lo)).sum)
    (hhi : (entries.map (fun p => p.2.hi)).sum ≤ hiSum) :
    (loSum : ℝ) / (iScale2 : ℝ) ≤ ∑ m ∈ Finset.Ico start (start + len), f m ∧
    ∑ m ∈ Finset.Ico start (start + len), f m ≤ (hiSum : ℝ) / (iScale2 : ℝ) := by
  have hbounds := list_sum_mem_bounds f entries hmem
  have h1 : entries.map (fun p => f p.1) = (entries.map Prod.fst).map f := by
    rw [List.map_map]; rfl
  rw [h1, hidx, sumReal_map_Ico] at hbounds
  have hsc : (0 : ℝ) < (iScale2 : ℝ) := iScale2_pos
  have hlo_r : (loSum : ℝ) / (iScale2 : ℝ) ≤
      (((entries.map (fun p => p.2.lo)).sum : ℤ) : ℝ) / (iScale2 : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr hlo) hsc.le
  have hhi_r : (((entries.map (fun p => p.2.hi)).sum : ℤ) : ℝ) / (iScale2 : ℝ) ≤
      (hiSum : ℝ) / (iScale2 : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr hhi) hsc.le
  exact ⟨hlo_r.trans hbounds.1, hbounds.2.trans hhi_r⟩

/-- Master batch soundness theorem for `∑ m ∈ Finset.Ico start (start + len), threeShellFreqRe m`. -/
theorem sum_Ico_bounds_of_checkFreqBatch {start len : ℕ} {entries : List (ℕ × IBox2)}
    {loSum hiSum : ℤ}
    (hchk : checkFreqBatch entries = true)
    (hidx : entries.map Prod.fst = (List.range len).map (fun i => start + i))
    (hlo : loSum ≤ (entries.map (fun p => p.2.lo)).sum)
    (hhi : (entries.map (fun p => p.2.hi)).sum ≤ hiSum) :
    (loSum : ℝ) / (iScale2 : ℝ) ≤ ∑ m ∈ Finset.Ico start (start + len), threeShellFreqRe m ∧
    ∑ m ∈ Finset.Ico start (start + len), threeShellFreqRe m ≤ (hiSum : ℝ) / (iScale2 : ℝ) :=
  sum_Ico_bounds_of_mem threeShellFreqRe (fun p hp => by
    unfold checkFreqBatch at hchk
    have h1 := List.all_eq_true.mp hchk p hp
    exact mem_of_checkBoxSub (mem_evalAllShellsFast p.1) h1) hidx hlo hhi

end TrialIHCertLoFast

end PrimeGap186
