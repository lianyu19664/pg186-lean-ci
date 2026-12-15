import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsDFTWindows

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set

namespace PrimeGap186

section BlockMomentShellEvaluator

/-- Scaled frequency parameter `w * W` for `exp((-σ + i * 2 * π * m / (8 * K)) * j)`
at block half-width `W`. -/
def shellGenStepBox2 (K m W : ℕ) (sigmaNum sigmaDen : ℤ) : CBox2 :=
  ⟨IBox2.ofRat (-(sigmaNum * (W : ℤ))) sigmaDen,
    (IBox2.ofRat (2 * (m : ℤ) * (W : ℤ)) (8 * (K : ℤ))).mulFast IBox2.pi⟩

private lemma mem_shellGenStepBox2 {K m W : ℕ} (hK : 0 < K)
    {sigmaNum sigmaDen : ℤ} (hden : 0 < sigmaDen) :
    (shellGenStepBox2 K m W sigmaNum sigmaDen).mem
      ((-(((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ) +
        (((2 * Real.pi * (m : ℝ) / ((8 * K : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) * (W : ℂ)) := by
  unfold shellGenStepBox2
  constructor
  · have h1 := IBox2.mem_ofRat (-(sigmaNum * (W : ℤ))) hden
    have heq : ((-(sigmaNum * (W : ℤ)) : ℤ) : ℝ) / (sigmaDen : ℝ) =
        ((-(((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ) +
          (((2 * Real.pi * (m : ℝ) / ((8 * K : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) * (W : ℂ)).re := by
      simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im]
      push_cast
      ring
    rwa [heq] at h1
  · have h8K : (0 : ℤ) < 8 * (K : ℤ) := by omega
    have h1 := IBox2.mem_ofRat (2 * (m : ℤ) * (W : ℤ)) h8K
    have hmul := IBox2.mem_mulFast h1 IBox2.mem_pi
    have heq : (((2 * (m : ℤ) * (W : ℤ)) : ℤ) : ℝ) / ((8 * (K : ℤ) : ℤ) : ℝ) * Real.pi =
        ((-(((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ) +
          (((2 * Real.pi * (m : ℝ) / ((8 * K : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) * (W : ℂ)).im := by
      simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im]
      push_cast
      ring
    rwa [heq] at hmul

/-- One block specification for evaluating `∑ j ∈ Ico a b, g(j) * z^j` via `TrialIHCore`. -/
structure ShellBlockSpec2 where
  a : ℕ
  b : ℕ
  jc : ℕ
  W : ℕ
  Nt : ℕ
  moms : List IBox2
  err : ℤ

/-- Evaluate a single block `∑ j ∈ Ico a b, g(j) * (exp(-σ) * rootOfUnity (8*K) ^ m)^j`. -/
def evalShellBlock2 (K m : ℕ) (sigmaNum sigmaDen : ℤ) (blk : ShellBlockSpec2) : CBox2 :=
  let expJc := CBox2.expNegRoot2 K m blk.jc sigmaNum sigmaDen
  let basis := evalBasis2 (shellGenStepBox2 K m blk.W sigmaNum sigmaDen) blk.Nt
  evalBlockFromBasis2 expJc blk.moms basis blk.err

/-- Soundness of `evalShellBlock2` for a single index block `[blk.a, blk.b)`. -/
theorem mem_evalShellBlock2 {K m : ℕ} (hK : 0 < K)
    {sigmaNum sigmaDen : ℤ} (hden : 0 < sigmaDen)
    (blk : ShellBlockSpec2) (g : ℕ → ℝ)
    (hW : 0 < blk.W)
    (hdist : ∀ j ∈ Finset.Ico blk.a blk.b, |(j : ℝ) - (blk.jc : ℝ)| ≤ (blk.W : ℝ))
    (hmoms_len : blk.Nt ≤ blk.moms.length)
    (hmoms : ∀ n (hn : n < blk.Nt),
      (blk.moms[n]'(by omega)).mem
        (∑ j ∈ Finset.Ico blk.a blk.b, g j * (((j : ℝ) - (blk.jc : ℝ)) / (blk.W : ℝ)) ^ n))
    (herr : Real.exp (-((sigmaNum : ℝ) / (sigmaDen : ℝ)) * (blk.jc : ℝ)) *
      (∑ j ∈ Finset.Ico blk.a blk.b, |g j|) *
      (‖(-(((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ) +
          ((2 * Real.pi * (m : ℝ) / ((8 * K : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) * (blk.W : ℂ)‖ ^ blk.Nt /
        (Nat.factorial blk.Nt : ℝ) *
        Real.exp ‖(-(((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ) +
          ((2 * Real.pi * (m : ℝ) / ((8 * K : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) * (blk.W : ℂ)‖) ≤
      (blk.err : ℝ) / (iScale2 : ℝ)) :
    (evalShellBlock2 K m sigmaNum sigmaDen blk).mem
      (∑ j ∈ Finset.Ico blk.a blk.b,
        (g j : ℂ) * (Complex.exp (-(((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ)) *
          rootOfUnity (8 * K) ^ m) ^ j) := by
  unfold evalShellBlock2
  dsimp only
  set σ : ℝ := (sigmaNum : ℝ) / (sigmaDen : ℝ)
  set w : ℂ := -(σ : ℂ) + ((2 * Real.pi * (m : ℝ) / ((8 * K : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I
  have hexp : (CBox2.expNegRoot2 K m blk.jc sigmaNum sigmaDen).mem (Complex.exp (w * (blk.jc : ℂ))) := by
    have h1 := CBox2.mem_expNegRoot2 (K := K) (m := m) (jc := blk.jc) (sigmaNum := sigmaNum) hK hden
    have heq : (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K) ^ m) ^ blk.jc =
        Complex.exp (w * (blk.jc : ℂ)) := by
      rw [mul_pow, ← Complex.exp_nat_mul, ← pow_mul, rootOfUnity_pow, ← Complex.exp_add]
      congr 1
      dsimp only [w]
      push_cast
      ring
    rwa [heq] at h1
  have hstep : (shellGenStepBox2 K m blk.W sigmaNum sigmaDen).mem (w * (blk.W : ℂ)) :=
    mem_shellGenStepBox2 (K := K) (m := m) (W := blk.W) (sigmaNum := sigmaNum) hK hden
  have hbasis_len : (evalBasis2 (shellGenStepBox2 K m blk.W sigmaNum sigmaDen) blk.Nt).length = blk.Nt :=
    evalBasis2_length _ blk.Nt
  have hbasis : ∀ n (hn : n < blk.Nt),
      ((evalBasis2 (shellGenStepBox2 K m blk.W sigmaNum sigmaDen) blk.Nt)[n]'(by rw [hbasis_len]; exact hn)).mem
        ((w * (blk.W : ℂ)) ^ n / (Nat.factorial n : ℂ)) :=
    mem_evalBasis2 hstep blk.Nt
  have hwre : w.re = -σ := by
    change (-(σ : ℂ) + ((2 * Real.pi * (m : ℝ) / ((8 * K : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I).re = -σ
    rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have herr' : Real.exp (w.re * (blk.jc : ℝ)) *
      (∑ j ∈ Finset.Ico blk.a blk.b, |g j|) *
      (‖w * (blk.W : ℂ)‖ ^ blk.Nt / (Nat.factorial blk.Nt : ℝ) * Real.exp ‖w * (blk.W : ℂ)‖) ≤
      (blk.err : ℝ) / (iScale2 : ℝ) := by
    rw [hwre]
    exact herr
  have hmain := mem_evalBlockFromBasis2 (a := blk.a) (b := blk.b) (jc := blk.jc)
    (W := blk.W) (Nt := blk.Nt) hW hdist hexp hbasis_len hbasis hmoms_len hmoms herr'
  have hsum_eq : ∑ j ∈ Finset.Ico blk.a blk.b, (g j : ℂ) * Complex.exp (w * (j : ℂ)) =
      ∑ j ∈ Finset.Ico blk.a blk.b,
        (g j : ℂ) * (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K) ^ m) ^ j := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    rw [mul_pow, ← Complex.exp_nat_mul, ← pow_mul, rootOfUnity_pow, ← Complex.exp_add]
    congr 1
    dsimp only [w]
    push_cast
    ring
  rwa [hsum_eq] at hmain

/-- Sum of `evalShellBlock2` across a partition of `[0, N)` into contiguous blocks. -/
def evalShellGenPoly2 (K m : ℕ) (sigmaNum sigmaDen : ℤ) (blks : List ShellBlockSpec2) : CBox2 :=
  blks.foldl (fun acc blk => acc.add (evalShellBlock2 K m sigmaNum sigmaDen blk))
    (CBox2.ofIBox (IBox2.ofInt 0))

private lemma foldl_evalShell_mem {K m : ℕ} {sigmaNum sigmaDen : ℤ} {g : ℕ → ℝ} :
    ∀ (blks : List ShellBlockSpec2) (start stop : ℕ) (accB : CBox2) (accV : ℂ),
      accB.mem accV →
      (blks = [] → start = stop) →
      (∀ (b : ShellBlockSpec2) (rest : List ShellBlockSpec2),
        blks = b :: rest → b.a = start ∧ b.a ≤ b.b ∧
          (evalShellBlock2 K m sigmaNum sigmaDen b).mem
            (∑ j ∈ Finset.Ico b.a b.b,
              (g j : ℂ) * (Complex.exp (-(((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ)) *
                rootOfUnity (8 * K) ^ m) ^ j)) →
      (∀ i (hi : i + 1 < blks.length),
        (blks[i]'(by omega)).b = (blks[i + 1]'hi).a ∧
        (blks[i + 1]'hi).a ≤ (blks[i + 1]'hi).b ∧
        (evalShellBlock2 K m sigmaNum sigmaDen (blks[i + 1]'hi)).mem
          (∑ j ∈ Finset.Ico (blks[i + 1]'hi).a (blks[i + 1]'hi).b,
            (g j : ℂ) * (Complex.exp (-(((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ)) *
              rootOfUnity (8 * K) ^ m) ^ j)) →
      (∀ hne : blks ≠ [], (blks.getLast hne).b = stop) →
      (blks.foldl (fun acc blk => acc.add (evalShellBlock2 K m sigmaNum sigmaDen blk)) accB).mem
        (accV + ∑ j ∈ Finset.Ico start stop,
          (g j : ℂ) * (Complex.exp (-(((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ)) *
            rootOfUnity (8 * K) ^ m) ^ j)
  | [], start, stop, accB, accV, hacc, hempty, _, _, _ => by
      have hss : start = stop := hempty rfl
      subst hss
      simpa using hacc
  | b :: rest, start, stop, accB, accV, hacc, _, hhead, hchain, hlast => by
      rcases hhead b rest rfl with ⟨hba, hbab, hbmem⟩
      subst hba
      simp only [List.foldl_cons]
      have hacc' := CBox2.mem_add hacc hbmem
      cases rest with
      | nil =>
          have hstop : b.b = stop := hlast (List.cons_ne_nil b [])
          subst hstop
          simpa using hacc'
      | cons b2 rest2 =>
          have h0 := hchain 0 (by simp)
          have hbb2 : b.b = b2.a := h0.1
          have hhead2 : ∀ (b' : ShellBlockSpec2) (r' : List ShellBlockSpec2),
              b2 :: rest2 = b' :: r' → b'.a = b.b ∧ b'.a ≤ b'.b ∧
                (evalShellBlock2 K m sigmaNum sigmaDen b').mem
                  (∑ j ∈ Finset.Ico b'.a b'.b,
                    (g j : ℂ) * (Complex.exp (-(((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ)) *
                      rootOfUnity (8 * K) ^ m) ^ j) := by
            intro b' r' heq
            injection heq with hb' _
            subst hb'
            exact ⟨h0.1.symm, h0.2.1, h0.2.2⟩
          have hchain2 : ∀ i (hi : i + 1 < (b2 :: rest2).length),
              ((b2 :: rest2)[i]'(by omega)).b = ((b2 :: rest2)[i + 1]'hi).a ∧
              ((b2 :: rest2)[i + 1]'hi).a ≤ ((b2 :: rest2)[i + 1]'hi).b ∧
              (evalShellBlock2 K m sigmaNum sigmaDen ((b2 :: rest2)[i + 1]'hi)).mem
                (∑ j ∈ Finset.Ico ((b2 :: rest2)[i + 1]'hi).a ((b2 :: rest2)[i + 1]'hi).b,
                  (g j : ℂ) * (Complex.exp (-(((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ)) *
                    rootOfUnity (8 * K) ^ m) ^ j) := by
            intro i hi
            exact hchain (i + 1) (by simp at hi ⊢; omega)
          have hlast2 : ∀ hne : (b2 :: rest2) ≠ [], ((b2 :: rest2).getLast hne).b = stop := by
            intro hne
            have hgl : (b :: b2 :: rest2).getLast (List.cons_ne_nil b _) =
                (b2 :: rest2).getLast hne := rfl
            rw [← hgl]
            exact hlast (List.cons_ne_nil b _)
          have hrec := foldl_evalShell_mem (K := K) (m := m) (sigmaNum := sigmaNum)
            (sigmaDen := sigmaDen) (g := g) (b2 :: rest2) b.b stop
            (accB.add (evalShellBlock2 K m sigmaNum sigmaDen b))
            (accV + ∑ j ∈ Finset.Ico b.a b.b,
              (g j : ℂ) * (Complex.exp (-(((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ)) *
                rootOfUnity (8 * K) ^ m) ^ j)
            hacc' (by intro h; cases h) hhead2 hchain2 hlast2
          have hle_stop : b.b ≤ stop := by
            clear hrec hacc' hacc hbmem hhead hhead2
            have hmono : ∀ (L : List ShellBlockSpec2) (s : ℕ),
                (∀ hne : L ≠ [], s = (L.head hne).a) →
                (∀ i (hi : i < L.length), (L[i]'hi).a ≤ (L[i]'hi).b) →
                (∀ i (hi : i + 1 < L.length), (L[i]'(by omega)).b = (L[i + 1]'hi).a) →
                ∀ hne : L ≠ [], s ≤ (L.getLast hne).b := by
              intro L
              induction L with
              | nil => intro _ _ _ _ hne; exact absurd rfl hne
              | cons x xs ih =>
                  intro s hs hle hch _
                  have hsx : s = x.a := hs (List.cons_ne_nil x xs)
                  subst hsx
                  cases xs with
                  | nil =>
                      simpa using hle 0 (by simp)
                  | cons y ys =>
                      have hxy : x.b = y.a := hch 0 (by simp)
                      have hxa : x.a ≤ x.b := hle 0 (by simp)
                      have hrest := ih y.a (fun _ => rfl)
                        (fun i hi => hle (i + 1) (by simp at hi ⊢; omega))
                        (fun i hi => hch (i + 1) (by simp at hi ⊢; omega))
                        (List.cons_ne_nil y ys)
                      have hgl : (x :: y :: ys).getLast (List.cons_ne_nil x _) =
                          (y :: ys).getLast (List.cons_ne_nil y ys) := rfl
                      rw [hgl]
                      omega
            rw [← hlast2 (List.cons_ne_nil b2 rest2)]
            exact hmono (b2 :: rest2) b.b (fun _ => hbb2)
              (fun i hi => by
                cases i with
                | zero => exact h0.2.1
                | succ k => exact (hchain2 k (by simp at hi ⊢; omega)).2.1)
              (fun i hi => (hchain2 i hi).1)
              (List.cons_ne_nil b2 rest2)
          have hsplit : ∑ j ∈ Finset.Ico b.a stop,
              (g j : ℂ) * (Complex.exp (-(((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ)) *
                rootOfUnity (8 * K) ^ m) ^ j =
              (∑ j ∈ Finset.Ico b.a b.b,
                (g j : ℂ) * (Complex.exp (-(((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ)) *
                  rootOfUnity (8 * K) ^ m) ^ j) +
              (∑ j ∈ Finset.Ico b.b stop,
                (g j : ℂ) * (Complex.exp (-(((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ)) *
                  rootOfUnity (8 * K) ^ m) ^ j) :=
            (Finset.sum_Ico_consecutive _ hbab hle_stop).symm
          have heq : accV +
              (∑ j ∈ Finset.Ico b.a b.b,
                (g j : ℂ) * (Complex.exp (-(((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ)) *
                  rootOfUnity (8 * K) ^ m) ^ j) +
              (∑ j ∈ Finset.Ico b.b stop,
                (g j : ℂ) * (Complex.exp (-(((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ)) *
                  rootOfUnity (8 * K) ^ m) ^ j) =
              accV + ∑ j ∈ Finset.Ico b.a stop,
                (g j : ℂ) * (Complex.exp (-(((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ)) *
                  rootOfUnity (8 * K) ^ m) ^ j := by
            rw [hsplit]; ring
          rwa [heq] at hrec

/-- Soundness of `evalShellGenPoly2` for a contiguous block partition of `[0, N)`. -/
theorem mem_evalShellGenPoly2 {K m N : ℕ} {sigmaNum sigmaDen : ℤ}
    {f : ℕ → ℝ} {e : ℕ} {blks : List ShellBlockSpec2}
    (hne : blks ≠ [])
    (hstart : (blks.head hne).a = 0)
    (hstop : (blks.getLast hne).b = N)
    (hcont : ∀ i (hi : i + 1 < blks.length), (blks[i]'(by omega)).b = (blks[i + 1]'hi).a)
    (hblocks : ∀ i (hi : i < blks.length),
      (blks[i]'hi).a ≤ (blks[i]'hi).b ∧
      (evalShellBlock2 K m sigmaNum sigmaDen (blks[i]'hi)).mem
        (∑ j ∈ Finset.Ico (blks[i]'hi).a (blks[i]'hi).b,
          ((f j * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) *
            (Complex.exp (-(((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ)) *
              rootOfUnity (8 * K) ^ m) ^ j)) :
    (evalShellGenPoly2 K m sigmaNum sigmaDen blks).mem
      (sourceShellGenPoly N f e
        (Complex.exp (-(((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ)) * rootOfUnity (8 * K) ^ m)) := by
  unfold evalShellGenPoly2
  have h0 : (CBox2.ofIBox (IBox2.ofInt 0)).mem (0 : ℂ) := by
    simpa using CBox2.mem_ofIBox (IBox2.mem_ofInt 0)
  have hrec := foldl_evalShell_mem (K := K) (m := m) (sigmaNum := sigmaNum)
    (sigmaDen := sigmaDen) (g := fun j => f j * (trialCellMidpoint j : ℝ) ^ e)
    blks 0 N (CBox2.ofIBox (IBox2.ofInt 0)) 0 h0
    (fun hempty => absurd hempty hne)
    (fun b rest heq => by
      subst heq
      have h0b := hblocks 0 (by simp)
      exact ⟨by simpa using hstart, h0b.1, h0b.2⟩)
    (fun i hi => ⟨hcont i hi, (hblocks (i + 1) hi).1, (hblocks (i + 1) hi).2⟩)
    (fun _ => hstop)
  rw [zero_add, ← Finset.range_eq_Ico] at hrec
  simpa [sourceShellGenPoly, genPoly] using hrec

end BlockMomentShellEvaluator

section PureChernoffVerifier

/-- Pure `m = 0` tilted Chernoff integer verifier against
`sourceTargetBound target / cNorm ^ 40 = (target * 23685317815) / (40 * 10 ^ 42)`. -/
def checkSourceChernoff2 (rMaxBox mValBox : IBox2) (target : ℕ) : Bool :=
  let prod := rMaxBox.mulFast mValBox
  decide (0 ≤ rMaxBox.lo ∧ prod.hi * 40 * (10 : ℤ) ^ 22 ≤ (target : ℤ) * 23685317815)

/-- Soundness of `checkSourceChernoff2` via `chernoff_radial_sum_le`. -/
theorem checkSourceChernoff2_sound {r1 r2 D target : ℕ} (hr2 : r2 < D)
    {σ R_max M_val : ℝ} (R c : ℕ → ℝ) (hc_nn : ∀ n, 0 ≤ c n)
    {rMaxBox mValBox : IBox2}
    (hR_mem : rMaxBox.mem R_max) (hM_mem : mValBox.mem M_val)
    (hR : ∀ r ∈ Finset.Icc r1 r2, R r * Real.exp (σ * (r : ℝ)) ≤ R_max)
    (hM : ∑ n ∈ Finset.range D, c n * Real.exp (-σ * (n : ℝ)) ≤ M_val)
    (hchk : checkSourceChernoff2 rMaxBox mValBox target = true) :
    ∑ r ∈ Finset.Icc r1 r2, R r * c r ≤
      ((target : ℝ) * 23685317815) / (40 * (10 : ℝ) ^ 42) := by
  unfold checkSourceChernoff2 at hchk
  dsimp only at hchk
  rw [decide_eq_true_eq] at hchk
  rcases hchk with ⟨hrlo, hle⟩
  have hR_nn : 0 ≤ R_max := by
    have h0 : (0 : ℝ) ≤ (rMaxBox.lo : ℝ) / (iScale2 : ℝ) :=
      div_nonneg (by exact_mod_cast hrlo) iScale2_pos.le
    exact h0.trans hR_mem.1
  have hch := chernoff_radial_sum_le hr2 hR_nn R c hc_nn hR hM
  have hprod := IBox2.mem_mulFast hR_mem hM_mem
  have hbound : ((rMaxBox.mulFast mValBox).hi : ℝ) / (iScale2 : ℝ) ≤
      ((target : ℝ) * 23685317815) / (40 * (10 : ℝ) ^ 42) := by
    have hsc : (iScale2 : ℝ) = (10 : ℝ) ^ 20 := by unfold iScale2; norm_num
    rw [hsc, div_le_div_iff₀ (by positivity) (by positivity)]
    have hleR : ((rMaxBox.mulFast mValBox).hi : ℝ) * 40 * (10 : ℝ) ^ 22 ≤
        (target : ℝ) * 23685317815 := by exact_mod_cast hle
    have hlhs : ((rMaxBox.mulFast mValBox).hi : ℝ) * (40 * (10 : ℝ) ^ 42) =
        (((rMaxBox.mulFast mValBox).hi : ℝ) * 40 * (10 : ℝ) ^ 22) * (10 : ℝ) ^ 20 := by ring
    rw [hlhs]
    exact mul_le_mul_of_nonneg_right hleR (by positivity)
  exact hch.trans (hprod.2.trans hbound)

end PureChernoffVerifier

end PrimeGap186
