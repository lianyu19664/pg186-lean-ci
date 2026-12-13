import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHMomentsA
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHMomentsA2
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertTightB1
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertTightB2
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHTuples

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertLoEngine

/-!
## Low-Frequency Evaluation Engine (`m < 200`)

Assembles the 27 certified `P`-blocks for each cap (`68225`, `49152`, `46580`) and
the certified `Q`-blocks for each shell (`[0, 89197)`, `[89197, 95599)`, `[95599, 98264)`),
and evaluates `(if m = 0 then 1 else 2) * (∑_{s < 3} shellFreqTerm 524288 (1/4000) A_s B_s C_s m).re`
in `IBox2` arithmetic with complete soundness.
-/

/-- Certified `P`-blocks `(a, b, jc, moms)` for the shared prefix `[0, 46580)`. -/
def pBlocksShared : List (ℕ × ℕ × ℕ × List IBox2) :=
  [(0, 4096, 2048, pMoms_shared_0), (4096, 8192, 6144, pMoms_shared_1),
   (8192, 12288, 10240, pMoms_shared_2), (12288, 16384, 14336, pMoms_shared_3),
   (16384, 20480, 18432, pMoms_shared_4), (20480, 24576, 22528, pMoms_shared_5),
   (24576, 28672, 26624, pMoms_shared_6), (28672, 32768, 30720, pMoms_shared_7),
   (32768, 36864, 34816, pMoms_shared_8), (36864, 40960, 38912, pMoms_shared_9),
   (40960, 45056, 43008, pMoms_shared_10), (45056, 46580, 45818, pMoms_shared_11)]

/-- Tail `P`-blocks `[46580, 98264)` for `C = 68225`. -/
def pBlocksTail68225 : List (ℕ × ℕ × ℕ × List IBox2) :=
  [(46580, 49152, 47866, pMoms_mid_12),
   (49152, 53248, 51200, pMoms_hi_13), (53248, 57344, 55296, pMoms_hi_14),
   (57344, 61440, 59392, pMoms_hi_15), (61440, 65536, 63488, pMoms_hi_16),
   (65536, 68225, 66880, pMoms_hi_17),
   (68225, 72321, 70273, pMomsT_68225_18), (72321, 76417, 74369, pMomsT_68225_19),
   (76417, 80513, 78465, pMomsT_68225_20), (80513, 84609, 82561, pMomsT_68225_21),
   (84609, 88705, 86657, pMomsT_68225_22), (88705, 92801, 90753, pMomsT_68225_23),
   (92801, 93160, 92980, pMomsT_68225_24), (93160, 97256, 95208, pMomsT_68225_25),
   (97256, 98264, 97760, pMomsT_68225_26)]

/-- Tail `P`-blocks `[46580, 98264)` for `C = 49152`. -/
def pBlocksTail49152 : List (ℕ × ℕ × ℕ × List IBox2) :=
  [(46580, 49152, 47866, pMoms_mid_12),
   (49152, 53248, 51200, pMomsT_49152_13), (53248, 57344, 55296, pMomsT_49152_14),
   (57344, 61440, 59392, pMomsT_49152_15), (61440, 65536, 63488, pMomsT_49152_16),
   (65536, 68225, 66880, pMomsT_49152_17),
   (68225, 72321, 70273, pMomsT_49152_18), (72321, 76417, 74369, pMomsT_49152_19),
   (76417, 80513, 78465, pMomsT_49152_20), (80513, 84609, 82561, pMomsT_49152_21),
   (84609, 88705, 86657, pMomsT_49152_22), (88705, 92801, 90753, pMomsT_49152_23),
   (92801, 93160, 92980, pMomsT_49152_24), (93160, 97256, 95208, pMomsT_49152_25),
   (97256, 98264, 97760, pMomsT_49152_26)]

/-- Tail `P`-blocks `[46580, 98264)` for `C = 46580`. -/
def pBlocksTail46580 : List (ℕ × ℕ × ℕ × List IBox2) :=
  [(46580, 49152, 47866, pMomsT_46580_12),
   (49152, 53248, 51200, pMomsT_46580_13), (53248, 57344, 55296, pMomsT_46580_14),
   (57344, 61440, 59392, pMomsT_46580_15), (61440, 65536, 63488, pMomsT_46580_16),
   (65536, 68225, 66880, pMomsT_46580_17),
   (68225, 72321, 70273, pMomsT_46580_18), (72321, 76417, 74369, pMomsT_46580_19),
   (76417, 80513, 78465, pMomsT_46580_20), (80513, 84609, 82561, pMomsT_46580_21),
   (84609, 88705, 86657, pMomsT_46580_22), (88705, 92801, 90753, pMomsT_46580_23),
   (92801, 93160, 92980, pMomsT_46580_24), (93160, 97256, 95208, pMomsT_46580_25),
   (97256, 98264, 97760, pMomsT_46580_26)]

/-- Certified `Q`-blocks `(a, b, jc, moms)` for Shell 0 `[0, 89197)`. -/
def qBlocksShell0 : List (ℕ × ℕ × ℕ × List IBox2) :=
  (List.range 21).map (fun i => (4096 * i, 4096 * (i + 1), 4096 * i + 2048, unitMoms_4096)) ++
  [(86016, 89197, 87606, unitMoms_3181)]

/-- Certified `Q`-blocks `(a, b, jc, moms)` for Shell 1 `[89197, 95599)`. -/
def qBlocksShell1 : List (ℕ × ℕ × ℕ × List IBox2) :=
  [(89197, 93293, 91245, unitMoms_4096), (93293, 95599, 94446, unitMoms_2306)]

/-- Certified `Q`-blocks `(a, b, jc, moms)` for Shell 2 `[95599, 98264)`. -/
def qBlocksShell2 : List (ℕ × ℕ × ℕ × List IBox2) :=
  [(95599, 98264, 96931, unitMoms_2665)]

/-- Frequency-dependent Taylor remainder enclosure `u_hi^26 / 26! * exp(u_hi)` where
`u_hi = (81920000 + 3927000 * m) / 160000000 ≥ 2048/4000 + 2*π*m/256`. -/
def remBoxForM (m : ℕ) : IBox2 :=
  let num : ℤ := 81920000 + 3927000 * (m : ℤ)
  let den : ℤ := 160000000
  let uHi := IBox2.ofRat num den
  ((uHi.pow 26).divNat (Nat.factorial 26)).mulFast (IBox2.expSplit2 num den)

/-- Extract a nonnegative integer tail error bound in `iScale2` units from `rem * exp * sum`. -/
def errFromBoxes (remBox expBox sumBox : IBox2) : ℤ :=
  intMaxFast 0 ((remBox.mulFast expBox).mulFast sumBox).hi

/-- Add two `List CBox2` elementwise. -/
def addCBoxLists : List CBox2 → List CBox2 → List CBox2
  | a :: as, b :: bs => a.add b :: addCBoxLists as bs
  | _, _ => []

/-- Evaluate degrees `e = 0..12` of a single `P`-block using dynamic `moms[0]` tail errors. -/
def evalPBlockDegsAux (basis : List CBox2) (z_jc : CBox2) (remBox expNeg cBox dBox : IBox2) :
    ℕ → List IBox2 → List CBox2
  | 0, _ => []
  | rem + 1, moms =>
      let err := errFromBoxes remBox expNeg (moms.getD 0 (IBox2.ofInt 0))
      evalBlockFromBasis2 z_jc moms basis err ::
        evalPBlockDegsAux basis z_jc remBox expNeg cBox dBox rem (stepMoms2 cBox dBox moms)

/-- Evaluate degrees `k = 0..12` of a single `Q`-block using dynamic `uPow` tail errors. -/
def evalQBlockDegsAux (basis : List CBox2) (z_jc : CBox2)
    (remBox expPos cBox dBox uMaxBox : IBox2) :
    ℕ → List IBox2 → IBox2 → List CBox2
  | 0, _, _ => []
  | rem + 1, moms, uPow =>
      let err := errFromBoxes remBox expPos uPow
      evalBlockFromBasis2 z_jc moms basis err ::
        evalQBlockDegsAux basis z_jc remBox expPos cBox dBox uMaxBox rem
          (stepMoms2 cBox dBox moms) (uPow.mulFast uMaxBox)

/-- Accumulate `P`-block contributions over a list of blocks. -/
def evalPBlocksFold (basis : List CBox2) (remBox : IBox2) (m : ℕ)
    (blocks : List (ℕ × ℕ × ℕ × List IBox2)) (init : List CBox2) : List CBox2 :=
  let hNum : ℤ := 2742997
  let hDen : ℤ := 2624989 * 98304
  let dBox := IBox2.ofRat (10 * 2048 * hNum) hDen
  blocks.foldl (fun acc blk =>
    let jc := blk.2.2.1
    let moms := blk.2.2.2
    let z_jc := CBox2.expNegRoot2 65536 m jc 1 4000
    let expNeg := IBox2.expSplit2 (-(jc : ℤ)) 4000
    let cBox := IBox2.ofRat (10 * (2 * (jc : ℤ) + 1) * hNum) (2 * hDen)
    addCBoxLists acc (evalPBlockDegsAux basis z_jc remBox expNeg cBox dBox 13 moms)) init

/-- Accumulate `Q`-block contributions over a list of blocks. -/
def evalQBlocksFold (basis : List CBox2) (remBox : IBox2) (m : ℕ)
    (blocks : List (ℕ × ℕ × ℕ × List IBox2)) : List CBox2 :=
  let hNum : ℤ := 2742997
  let hDen : ℤ := 2624989 * 98304
  let dBox := IBox2.ofRat (10 * 2048 * hNum) hDen
  let init := List.replicate 13 (CBox2.ofIBox (IBox2.ofInt 0))
  blocks.foldl (fun acc blk =>
    let a := blk.1
    let b := blk.2.1
    let jc := blk.2.2.1
    let moms := blk.2.2.2
    let z_jc := CBox2.expPosConjRoot2 65536 m jc 1 4000
    let expPos := IBox2.expSplit2 (jc : ℤ) 4000
    let cBox := (IBox2.ofRat (10 * ((jc : ℤ) + 20) * hNum) hDen).sub (IBox2.ofInt 9)
    let ua : ℤ := Int.natAbs (10 * ((a : ℤ) + 20) * hNum - 9 * hDen)
    let ub : ℤ := Int.natAbs (10 * (((b - 1 : ℕ) : ℤ) + 20) * hNum - 9 * hDen)
    let uMaxBox := IBox2.ofRat (intMaxFast ua ub) hDen
    let uPow0 := IBox2.ofInt (Int.ofNat (Nat.sub b a))
    addCBoxLists acc (evalQBlockDegsAux basis z_jc remBox expPos cBox dBox uMaxBox 13 moms uPow0)) init

/-- Evaluate `(if m = 0 then 1 else 2) * (∑_{s < 3} shellFreqTerm 524288 (1/4000) A_s B_s C_s m).re`
as an `IBox2`. -/
def evalAllShellsAtFreq2 (m : ℕ) : IBox2 :=
  let uNeg : CBox2 := ⟨IBox2.ofRat (-2048) 4000, IBox2.pi.mulFast (IBox2.ofRat (2 * (m : ℤ)) 256)⟩
  let uPos : CBox2 := ⟨IBox2.ofRat 2048 4000, (IBox2.pi.mulFast (IBox2.ofRat (2 * (m : ℤ)) 256)).neg⟩
  let basisP := evalBasis2 uNeg 26
  let basisQ := evalBasis2 uPos 26
  let remBox := remBoxForM m
  let zero13 := List.replicate 13 (CBox2.ofIBox (IBox2.ofInt 0))
  let pShared := evalPBlocksFold basisP remBox m pBlocksShared zero13
  let p0 := evalPBlocksFold basisP remBox m pBlocksTail68225 pShared
  let p1 := evalPBlocksFold basisP remBox m pBlocksTail49152 pShared
  let p2 := evalPBlocksFold basisP remBox m pBlocksTail46580 pShared
  let q0 := evalQBlocksFold basisQ remBox m qBlocksShell0
  let q1 := evalQBlocksFold basisQ remBox m qBlocksShell1
  let q2 := evalQBlocksFold basisQ remBox m qBlocksShell2
  let s0 := evalRescaledTable2 q0 p0
  let s1 := evalRescaledTable2 q1 p1
  let s2 := evalRescaledTable2 q2 p2
  let tot := ((s0.re.add s1.re).add s2.re)
  if m == 0 then tot else tot.add tot

/-- Evaluate `4 * shellGenPoly C 0 (exp(-1/4000) * ζ^m)` only (used for Region 2). -/
def evalP0Blocks (blocks : List (ℕ × ℕ × ℕ × List IBox2)) (m : ℕ) : CBox2 :=
  let uNeg : CBox2 := ⟨IBox2.ofRat (-2048) 4000, IBox2.pi.mulFast (IBox2.ofRat (2 * (m : ℤ)) 256)⟩
  let basisP := evalBasis2 uNeg 26
  let remBox := remBoxForM m
  blocks.foldl (fun acc blk =>
    let jc := blk.2.2.1
    let moms := blk.2.2.2
    let z_jc := CBox2.expNegRoot2 65536 m jc 1 4000
    let expNeg := IBox2.expSplit2 (-(jc : ℤ)) 4000
    let err := errFromBoxes remBox expNeg (moms.getD 0 (IBox2.ofInt 0))
    acc.add (evalBlockFromBasis2 z_jc moms basisP err))
    (CBox2.ofIBox (IBox2.ofInt 0))


/-!
### Soundness Proofs for `evalAllShellsAtFreq2` and `evalP0Blocks`
-/

noncomputable def wNeg (m : ℕ) : ℂ :=
  ⟨-(1 / 4000 : ℝ), 2 * Real.pi * (m : ℝ) / (524288 : ℝ)⟩

noncomputable def wPos (m : ℕ) : ℂ :=
  ⟨(1 / 4000 : ℝ), -(2 * Real.pi * (m : ℝ) / (524288 : ℝ))⟩

lemma exp_wNeg_mul_eq (m jc : ℕ) :
    Complex.exp (wNeg m * (jc : ℂ)) =
      (Complex.exp (-((1 / 4000 : ℝ) : ℂ)) * rootOfUnity (8 * 65536) ^ m) ^ jc := by
  have hbase : Complex.exp (wNeg m) =
      Complex.exp (-((1 / 4000 : ℝ) : ℂ)) * rootOfUnity (8 * 65536) ^ m := by
    unfold wNeg rootOfUnity
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp <;> ring
  rw [← hbase, ← Complex.exp_nat_mul, mul_comm]

lemma exp_wPos_mul_eq (m jc : ℕ) :
    Complex.exp (wPos m * (jc : ℂ)) =
      (Complex.exp (((1 / 4000 : ℝ) : ℂ)) * rootOfUnity (8 * 65536) ^ (-(m : ℤ))) ^ jc := by
  have hbase : Complex.exp (wPos m) =
      Complex.exp (((1 / 4000 : ℝ) : ℂ)) * rootOfUnity (8 * 65536) ^ (-(m : ℤ)) := by
    unfold wPos rootOfUnity
    rw [← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp <;> ring
  rw [← hbase, ← Complex.exp_nat_mul, mul_comm]

lemma norm_wNeg_mul_2048_le (m : ℕ) :
    ‖wNeg m * (2048 : ℂ)‖ ≤ ((81920000 + 3927000 * (m : ℤ) : ℤ) : ℝ) / (160000000 : ℝ) := by
  have hnorm : ‖wNeg m * (2048 : ℂ)‖ ≤ |(wNeg m * (2048 : ℂ)).re| + |(wNeg m * (2048 : ℂ)).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  have hre : |(wNeg m * (2048 : ℂ)).re| = 2048 / 4000 := by
    unfold wNeg
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero]
    norm_num
  have him : |(wNeg m * (2048 : ℂ)).im| = 2 * Real.pi * (m : ℝ) / 256 := by
    unfold wNeg
    have hpos : 0 ≤ 2 * Real.pi * (m : ℝ) / 524288 * 2048 := by positivity
    simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_add]
    rw [abs_of_nonneg hpos]; ring
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  rw [hre, him] at hnorm
  push_cast
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

lemma norm_wPos_mul_2048_le (m : ℕ) :
    ‖wPos m * (2048 : ℂ)‖ ≤ ((81920000 + 3927000 * (m : ℤ) : ℤ) : ℝ) / (160000000 : ℝ) := by
  have heq : ‖wPos m * (2048 : ℂ)‖ = ‖wNeg m * (2048 : ℂ)‖ := by
    rw [norm_mul, norm_mul]
    congr 1
    have hconj : wPos m = -wNeg m := by
      unfold wPos wNeg; apply Complex.ext <;> simp
    rw [hconj, norm_neg]
  rw [heq]; exact norm_wNeg_mul_2048_le m

lemma mem_remBoxForM (m : ℕ) :
    let uHi : ℝ := ((81920000 + 3927000 * (m : ℤ) : ℤ) : ℝ) / (160000000 : ℝ)
    (remBoxForM m).mem (uHi ^ 26 / (Nat.factorial 26 : ℝ) * Real.exp uHi) := by
  unfold remBoxForM
  have hden : (0 : ℤ) < 160000000 := by norm_num
  have hu := IBox2.mem_ofRat (81920000 + 3927000 * (m : ℤ)) hden
  have hpow := IBox2.mem_pow hu 26
  have hdiv := IBox2.mem_divNat (Nat.factorial_pos 26) hpow
  have hexp := IBox2.mem_expSplit2 (81920000 + 3927000 * (m : ℤ)) hden
  exact IBox2.mem_mulFast hdiv hexp

lemma errFromBoxes_sound {remBox expBox sumBox : IBox2} {r e s : ℝ}
    (hr_nn : 0 ≤ r) (he_nn : 0 ≤ e) (hs_nn : 0 ≤ s)
    (hr : remBox.mem r) (he : expBox.mem e) (hs : sumBox.mem s) :
    e * s * r ≤ (errFromBoxes remBox expBox sumBox : ℝ) / (iScale2 : ℝ) := by
  have hprod := IBox2.mem_mulFast (IBox2.mem_mulFast hr he) hs
  have hhi : r * e * s ≤ (((remBox.mulFast expBox).mulFast sumBox).hi : ℝ) / (iScale2 : ℝ) := hprod.2
  have hmax : (((remBox.mulFast expBox).mulFast sumBox).hi : ℝ) ≤
      (errFromBoxes remBox expBox sumBox : ℝ) := by
    unfold errFromBoxes
    rw [intMaxFast_eq]
    exact_mod_cast le_max_right 0 _
  have hdiv := div_le_div_of_nonneg_right hmax iScale2_pos.le
  linarith

lemma tail_mono_le {u uHi : ℝ} (hu0 : 0 ≤ u) (hle : u ≤ uHi) :
    u ^ 26 / (Nat.factorial 26 : ℝ) * Real.exp u ≤
      uHi ^ 26 / (Nat.factorial 26 : ℝ) * Real.exp uHi := by
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr hle) (Real.exp_pos u).le (by positivity)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hu0 hle 26) (by positivity)

lemma addCBoxLists_getD {xs ys : List CBox2} {f g : ℕ → ℂ} {n : ℕ}
    (hxs : xs.length = n) (hys : ys.length = n)
    (hx : ∀ i < n, (xs.getD i (CBox2.ofIBox (IBox2.ofInt 0))).mem (f i))
    (hy : ∀ i < n, (ys.getD i (CBox2.ofIBox (IBox2.ofInt 0))).mem (g i)) :
    (addCBoxLists xs ys).length = n ∧
    ∀ i < n, ((addCBoxLists xs ys).getD i (CBox2.ofIBox (IBox2.ofInt 0))).mem (f i + g i) := by
  induction n generalizing xs ys f g with
  | zero =>
      cases xs <;> cases ys <;> simp_all [addCBoxLists]
  | succ k ih =>
      cases xs with
      | nil => simp at hxs
      | cons a as =>
        cases ys with
        | nil => simp at hys
        | cons b bs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hxs hys
          have hsub := ih (f := fun i => f (i + 1)) (g := fun i => g (i + 1)) hxs hys
            (fun i hi => by simpa using hx (i + 1) (Nat.succ_lt_succ hi))
            (fun i hi => by simpa using hy (i + 1) (Nat.succ_lt_succ hi))
          refine ⟨by simp [addCBoxLists, hsub.1], fun i hi => ?_⟩
          cases i with
          | zero =>
              simpa [addCBoxLists] using CBox2.mem_add (hx 0 (Nat.succ_pos k)) (hy 0 (Nat.succ_pos k))
          | succ j =>
              simpa [addCBoxLists] using hsub.2 j (Nat.lt_of_succ_lt_succ hi)

/-- Soundness of `evalPBlockDegsAux` for a single certified `P`-block `(a, b, jc, moms)`. -/
lemma mem_evalPBlockDegsAux {C a b jc m : ℕ}
    (hlo : jc ≤ a + 2048) (hhi : b ≤ jc + 2048 + 1)
    {basis : List CBox2} (hblen : basis.length = 26)
    (hbasis : ∀ n (hn : n < 26),
      (basis[n]'(by omega)).mem ((wNeg m * (2048 : ℂ)) ^ n / (Nat.factorial n : ℂ))) :
    ∀ (rem e0 : ℕ) (moms : List IBox2),
      26 + rem - 1 ≤ moms.length →
      (∀ p (hp : p < moms.length),
        (moms[p]'hp).mem
          (∑ j ∈ Finset.Ico a b,
            (4 * normWeight C j * (10 * (trialCellMidpoint j : ℝ)) ^ e0) *
              (((j : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ p)) →
      let z_jc := CBox2.expNegRoot2 65536 m jc 1 4000
      let expNeg := IBox2.expSplit2 (-(jc : ℤ)) 4000
      let hNum : ℤ := 2742997
      let hDen : ℤ := 2624989 * 98304
      let cBox := IBox2.ofRat (10 * (2 * (jc : ℤ) + 1) * hNum) (2 * hDen)
      let dBox := IBox2.ofRat (10 * 2048 * hNum) hDen
      let res := evalPBlockDegsAux basis z_jc (remBoxForM m) expNeg cBox dBox rem moms
      res.length = rem ∧
      ∀ r < rem, (res.getD r (CBox2.ofIBox (IBox2.ofInt 0))).mem
        (∑ j ∈ Finset.Ico a b,
          (((4 * normWeight C j * (10 * (trialCellMidpoint j : ℝ)) ^ (e0 + r)) : ℝ) : ℂ) *
            Complex.exp (wNeg m * (j : ℂ)))
  | 0, _, _, _, _ => ⟨rfl, fun _ hr => by omega⟩
  | rem + 1, e0, moms, hmlen, hmoms => by
      dsimp only [evalPBlockDegsAux]
      have hW : (0 : ℕ) < 2048 := by omega
      have hdist := dist_le_of_nat_bounds hlo hhi
      have hexpC : (CBox2.expNegRoot2 65536 m jc 1 4000).mem (Complex.exp (wNeg m * (jc : ℂ))) := by
        rw [exp_wNeg_mul_eq]
        have h := CBox2.mem_expNegRoot2 (K := 65536) (m := m) (jc := jc) (sigmaNum := 1) (sigmaDen := 4000)
          (by norm_num) (by norm_num)
        simpa using h
      have hexpR : (IBox2.expSplit2 (-(jc : ℤ)) 4000).mem (Real.exp ((wNeg m).re * (jc : ℝ))) := by
        have h := IBox2.mem_expSplit2 (-(jc : ℤ)) (den := 4000) (by norm_num)
        have heq : ((-(jc : ℤ) : ℤ) : ℝ) / ((4000 : ℤ) : ℝ) = (wNeg m).re * (jc : ℝ) := by
          unfold wNeg; simp; ring
        rwa [heq] at h
      have hgnn : ∀ j, 0 ≤ 4 * normWeight C j * (10 * (trialCellMidpoint j : ℝ)) ^ e0 := by
        intro j
        have ht : 0 ≤ (trialCellMidpoint j : ℝ) := by
          unfold trialCellMidpoint; push_cast; exact mul_nonneg (by positivity) trialMesh_pos.le
        exact mul_nonneg (mul_nonneg (by norm_num) (normWeight_nonneg C j)) (pow_nonneg (by linarith) e0)
      have hm0 : (moms.getD 0 (IBox2.ofInt 0)).mem
          (∑ j ∈ Finset.Ico a b, |4 * normWeight C j * (10 * (trialCellMidpoint j : ℝ)) ^ e0|) := by
        have h0 := hmoms 0 (by omega)
        rw [List.getD_eq_getElem _ _ (by omega)]
        simpa [abs_of_nonneg (hgnn _)] using h0
      have huHi_mem := mem_remBoxForM m
      have herr_bd :
          Real.exp ((wNeg m).re * (jc : ℝ)) *
            (∑ j ∈ Finset.Ico a b, |4 * normWeight C j * (10 * (trialCellMidpoint j : ℝ)) ^ e0|) *
            (‖wNeg m * (2048 : ℂ)‖ ^ 26 / (Nat.factorial 26 : ℝ) * Real.exp ‖wNeg m * (2048 : ℂ)‖) ≤
          (errFromBoxes (remBoxForM m) (IBox2.expSplit2 (-(jc : ℤ)) 4000)
            (moms.getD 0 (IBox2.ofInt 0)) : ℝ) / (iScale2 : ℝ) := by
        have htm := tail_mono_le (norm_nonneg _) (norm_wNeg_mul_2048_le m)
        have h1 : Real.exp ((wNeg m).re * (jc : ℝ)) *
            (∑ j ∈ Finset.Ico a b, |4 * normWeight C j * (10 * (trialCellMidpoint j : ℝ)) ^ e0|) *
            (‖wNeg m * (2048 : ℂ)‖ ^ 26 / (Nat.factorial 26 : ℝ) * Real.exp ‖wNeg m * (2048 : ℂ)‖) ≤
            Real.exp ((wNeg m).re * (jc : ℝ)) *
            (∑ j ∈ Finset.Ico a b, |4 * normWeight C j * (10 * (trialCellMidpoint j : ℝ)) ^ e0|) *
            ((((81920000 + 3927000 * (m : ℤ) : ℤ) : ℝ) / (160000000 : ℝ)) ^ 26 / (Nat.factorial 26 : ℝ) *
              Real.exp (((81920000 + 3927000 * (m : ℤ) : ℤ) : ℝ) / (160000000 : ℝ))) :=
          mul_le_mul_of_nonneg_left htm
            (mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
        have h2 := errFromBoxes_sound (by positivity) (Real.exp_pos _).le
          (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) huHi_mem hexpR hm0
        exact h1.trans h2
      have hhead := mem_evalBlockFromBasis2 (a := a) (b := b) (jc := jc) (W := 2048) (Nt := 26)
        hW hdist hexpC hblen hbasis (by omega) (fun n hn => hmoms n (by omega)) herr_bd
      let hNum : ℤ := 2742997
      let hDen : ℤ := 2624989 * 98304
      have hMesh : (trialMesh : ℝ) = (hNum : ℝ) / (hDen : ℝ) := by
        unfold trialMesh; push_cast; norm_num [hNum, hDen]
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
      have hstep_len : (stepMoms2 (IBox2.ofRat (10 * (2 * (jc : ℤ) + 1) * hNum) (2 * hDen))
          (IBox2.ofRat (10 * 2048 * hNum) hDen) moms).length = moms.length - 1 := stepMoms2_length _ _ moms
      have hstep_moms : ∀ p (hp : p < (stepMoms2 (IBox2.ofRat (10 * (2 * (jc : ℤ) + 1) * hNum) (2 * hDen))
          (IBox2.ofRat (10 * 2048 * hNum) hDen) moms).length),
          ((stepMoms2 (IBox2.ofRat (10 * (2 * (jc : ℤ) + 1) * hNum) (2 * hDen))
            (IBox2.ofRat (10 * 2048 * hNum) hDen) moms)[p]'hp).mem
            (∑ j ∈ Finset.Ico a b,
              (4 * normWeight C j * (10 * (trialCellMidpoint j : ℝ)) ^ (e0 + 1)) *
                (((j : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ p) := by
        intro p hp
        have hs := mem_stepMoms2 hcBox hdBox moms
          (fun q => ∑ j ∈ Finset.Ico a b,
            (4 * normWeight C j * (10 * (trialCellMidpoint j : ℝ)) ^ e0) *
              (((j : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ q) 0
          (fun i hi => by simpa only [zero_add] using hmoms i hi) p hp
        have hcomb :
            10 * (trialCellMidpoint jc : ℝ) *
              (∑ j ∈ Finset.Ico a b,
                (4 * normWeight C j * (10 * (trialCellMidpoint j : ℝ)) ^ e0) *
                  (((j : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ p) +
            10 * (2048 : ℝ) * (trialMesh : ℝ) *
              (∑ j ∈ Finset.Ico a b,
                (4 * normWeight C j * (10 * (trialCellMidpoint j : ℝ)) ^ e0) *
                  (((j : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ (p + 1)) =
            ∑ j ∈ Finset.Ico a b,
              (4 * normWeight C j * (10 * (trialCellMidpoint j : ℝ)) ^ (e0 + 1)) *
                (((j : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ p := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have hlin : 10 * (trialCellMidpoint jc : ℝ) +
              10 * (2048 : ℝ) * (trialMesh : ℝ) * (((j : ℝ) - (jc : ℝ)) / (2048 : ℝ)) =
              10 * (trialCellMidpoint j : ℝ) := by
            unfold trialCellMidpoint; push_cast; ring
          rw [pow_succ, pow_succ]
          calc 10 * (trialCellMidpoint jc : ℝ) *
                (4 * normWeight C j * (10 * (trialCellMidpoint j : ℝ)) ^ e0 *
                  (((j : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ p) +
              10 * (2048 : ℝ) * (trialMesh : ℝ) *
                (4 * normWeight C j * (10 * (trialCellMidpoint j : ℝ)) ^ e0 *
                  ((((j : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ p * (((j : ℝ) - (jc : ℝ)) / (2048 : ℝ))))
              = (10 * (trialCellMidpoint jc : ℝ) +
                  10 * (2048 : ℝ) * (trialMesh : ℝ) * (((j : ℝ) - (jc : ℝ)) / (2048 : ℝ))) *
                (4 * normWeight C j * (10 * (trialCellMidpoint j : ℝ)) ^ e0 *
                  (((j : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ p) := by ring
            _ = 10 * (trialCellMidpoint j : ℝ) *
                (4 * normWeight C j * (10 * (trialCellMidpoint j : ℝ)) ^ e0 *
                  (((j : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ p) := by rw [hlin]
            _ = _ := by ring
        simpa only [zero_add, hcomb] using hs
      have ih := mem_evalPBlockDegsAux hlo hhi hblen hbasis rem (e0 + 1)
        (stepMoms2 (IBox2.ofRat (10 * (2 * (jc : ℤ) + 1) * hNum) (2 * hDen))
          (IBox2.ofRat (10 * 2048 * hNum) hDen) moms)
        (by rw [hstep_len]; omega) hstep_moms
      refine ⟨by rw [List.length_cons, ih.1], fun r hr => ?_⟩
      cases r with
      | zero => simpa only [List.getD_cons_zero, add_zero] using hhead
      | succ k =>
          have hidx : e0 + (k + 1) = e0 + 1 + k := by omega
          simpa only [List.getD_cons_succ, hidx] using ih.2 k (Nat.lt_of_succ_lt_succ hr)

/-- Soundness of `evalQBlockDegsAux` for a single certified `Q`-block `(a, b, jc, moms)`. -/
lemma mem_evalQBlockDegsAux {a b jc m : ℕ} (hab : a < b)
    (hlo : jc ≤ a + 2048) (hhi : b ≤ jc + 2048 + 1)
    {basis : List CBox2} (hblen : basis.length = 26)
    (hbasis : ∀ n (hn : n < 26),
      (basis[n]'(by omega)).mem ((wPos m * (2048 : ℂ)) ^ n / (Nat.factorial n : ℂ))) :
    ∀ (rem k0 : ℕ) (moms : List IBox2) (uPow : IBox2),
      26 + rem - 1 ≤ moms.length →
      (∀ p (hp : p < moms.length),
        (moms[p]'hp).mem
          (∑ r ∈ Finset.Ico a b,
            ((10 * radialU r) ^ k0) * (((r : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ p)) →
      uPow.mem (((b - a : ℕ) : ℝ) * (max |10 * radialU a| |10 * radialU (b - 1)|) ^ k0) →
      let z_jc := CBox2.expPosConjRoot2 65536 m jc 1 4000
      let expPos := IBox2.expSplit2 (jc : ℤ) 4000
      let hNum : ℤ := 2742997
      let hDen : ℤ := 2624989 * 98304
      let cBox := (IBox2.ofRat (10 * ((jc : ℤ) + 20) * hNum) hDen).sub (IBox2.ofInt 9)
      let dBox := IBox2.ofRat (10 * 2048 * hNum) hDen
      let ua : ℤ := Int.natAbs (10 * ((a : ℤ) + 20) * hNum - 9 * hDen)
      let ub : ℤ := Int.natAbs (10 * (((b - 1 : ℕ) : ℤ) + 20) * hNum - 9 * hDen)
      let uMaxBox := IBox2.ofRat (intMaxFast ua ub) hDen
      let res := evalQBlockDegsAux basis z_jc (remBoxForM m) expPos cBox dBox uMaxBox rem moms uPow
      res.length = rem ∧
      ∀ k < rem, (res.getD k (CBox2.ofIBox (IBox2.ofInt 0))).mem
        (∑ r ∈ Finset.Ico a b,
          (((10 * radialU r) ^ (k0 + k) : ℝ) : ℂ) * Complex.exp (wPos m * (r : ℂ)))
  | 0, _, _, _, _, _, _ => ⟨rfl, fun _ hk => by omega⟩
  | rem + 1, k0, moms, uPow, hmlen, hmoms, huPow => by
      dsimp only [evalQBlockDegsAux]
      have hW : (0 : ℕ) < 2048 := by omega
      have hdist := dist_le_of_nat_bounds hlo hhi
      have hexpC : (CBox2.expPosConjRoot2 65536 m jc 1 4000).mem (Complex.exp (wPos m * (jc : ℂ))) := by
        rw [exp_wPos_mul_eq]
        have h := CBox2.mem_expPosConjRoot2 (K := 65536) (m := m) (jc := jc) (sigmaNum := 1) (sigmaDen := 4000)
          (by norm_num) (by norm_num)
        simpa using h
      have hexpR : (IBox2.expSplit2 (jc : ℤ) 4000).mem (Real.exp ((wPos m).re * (jc : ℝ))) := by
        have h := IBox2.mem_expSplit2 (jc : ℤ) (den := 4000) (by norm_num)
        have heq : ((jc : ℤ) : ℝ) / ((4000 : ℤ) : ℝ) = (wPos m).re * (jc : ℝ) := by
          unfold wPos; simp; ring
        rwa [heq] at h
      set M_u : ℝ := max |10 * radialU a| |10 * radialU (b - 1)|
      have hMu_nn : 0 ≤ M_u := le_trans (abs_nonneg _) (le_max_left _ _)
      have hsum_le : ∑ r ∈ Finset.Ico a b, |(10 * radialU r) ^ k0| ≤
          ((b - a : ℕ) : ℝ) * M_u ^ k0 := by
        calc ∑ r ∈ Finset.Ico a b, |(10 * radialU r) ^ k0|
            ≤ ∑ _r ∈ Finset.Ico a b, M_u ^ k0 := by
              refine Finset.sum_le_sum (fun r hr => ?_)
              rw [Finset.mem_Ico] at hr
              rw [abs_pow]
              refine pow_le_pow_left₀ (abs_nonneg _) ?_ k0
              have hra : 10 * radialU a ≤ 10 * radialU r := by
                unfold radialU
                have : (a : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.1
                nlinarith [trialMesh_pos]
              have hrb : 10 * radialU r ≤ 10 * radialU (b - 1) := by
                unfold radialU
                have : (r : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ b - 1)
                nlinarith [trialMesh_pos]
              rw [abs_le]
              constructor
              · have h1 : -|10 * radialU a| ≤ 10 * radialU a := neg_abs_le _
                have h2 : |10 * radialU a| ≤ M_u := le_max_left _ _
                linarith
              · have h1 : 10 * radialU (b - 1) ≤ |10 * radialU (b - 1)| := le_abs_self _
                have h2 : |10 * radialU (b - 1)| ≤ M_u := le_max_right _ _
                linarith
          _ = ((b - a : ℕ) : ℝ) * M_u ^ k0 := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have herr_bd :
          Real.exp ((wPos m).re * (jc : ℝ)) *
            (∑ r ∈ Finset.Ico a b, |(10 * radialU r) ^ k0|) *
            (‖wPos m * (2048 : ℂ)‖ ^ 26 / (Nat.factorial 26 : ℝ) * Real.exp ‖wPos m * (2048 : ℂ)‖) ≤
          (errFromBoxes (remBoxForM m) (IBox2.expSplit2 (jc : ℤ) 4000) uPow : ℝ) / (iScale2 : ℝ) := by
        have htm := tail_mono_le (norm_nonneg _) (norm_wPos_mul_2048_le m)
        have h1 : Real.exp ((wPos m).re * (jc : ℝ)) *
            (∑ r ∈ Finset.Ico a b, |(10 * radialU r) ^ k0|) *
            (‖wPos m * (2048 : ℂ)‖ ^ 26 / (Nat.factorial 26 : ℝ) * Real.exp ‖wPos m * (2048 : ℂ)‖) ≤
            Real.exp ((wPos m).re * (jc : ℝ)) * (((b - a : ℕ) : ℝ) * M_u ^ k0) *
            ((((81920000 + 3927000 * (m : ℤ) : ℤ) : ℝ) / (160000000 : ℝ)) ^ 26 / (Nat.factorial 26 : ℝ) *
              Real.exp (((81920000 + 3927000 * (m : ℤ) : ℤ) : ℝ) / (160000000 : ℝ))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le) htm (by positivity)
            (mul_nonneg (Real.exp_pos _).le (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hMu_nn k0)))
        have h2 := errFromBoxes_sound (by positivity) (Real.exp_pos _).le
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hMu_nn k0))
          (mem_remBoxForM m) hexpR huPow
        exact h1.trans h2
      have hhead := mem_evalBlockFromBasis2 (a := a) (b := b) (jc := jc) (W := 2048) (Nt := 26)
        hW hdist hexpC hblen hbasis (by omega) (fun n hn => hmoms n (by omega)) herr_bd
      let hNum : ℤ := 2742997
      let hDen : ℤ := 2624989 * 98304
      have hMesh : (trialMesh : ℝ) = (hNum : ℝ) / (hDen : ℝ) := by
        unfold trialMesh; push_cast; norm_num [hNum, hDen]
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
      have huMax : (IBox2.ofRat
          (intMaxFast (Int.natAbs (10 * ((a : ℤ) + 20) * hNum - 9 * hDen))
            (Int.natAbs (10 * (((b - 1 : ℕ) : ℤ) + 20) * hNum - 9 * hDen))) hDen).mem M_u := by
        have hDen_pos : (0 : ℝ) < (hDen : ℝ) := by positivity
        have hnatAbs_cast : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
          intro z; cases z <;> simp [Int.negSucc_eq]
        have hua : (((Int.natAbs (10 * ((a : ℤ) + 20) * hNum - 9 * hDen) : ℕ) : ℤ) : ℝ) / (hDen : ℝ) =
            |10 * radialU a| := by
          unfold radialU; rw [hMesh, Int.cast_natCast, hnatAbs_cast]
          rw [← abs_of_pos hDen_pos, ← abs_div]; congr 1; push_cast; rw [sub_div, mul_div_cancel_right₀ _ hDen_pos.ne']; ring
        have hub : (((Int.natAbs (10 * (((b - 1 : ℕ) : ℤ) + 20) * hNum - 9 * hDen) : ℕ) : ℤ) : ℝ) / (hDen : ℝ) =
            |10 * radialU (b - 1)| := by
          unfold radialU; rw [hMesh, Int.cast_natCast, hnatAbs_cast]
          rw [← abs_of_pos hDen_pos, ← abs_div]; congr 1; push_cast; rw [sub_div, mul_div_cancel_right₀ _ hDen_pos.ne']; ring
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
      have hstep_len : (stepMoms2 ((IBox2.ofRat (10 * ((jc : ℤ) + 20) * hNum) hDen).sub (IBox2.ofInt 9))
          (IBox2.ofRat (10 * 2048 * hNum) hDen) moms).length = moms.length - 1 := stepMoms2_length _ _ moms
      have hstep_moms : ∀ p (hp : p < (stepMoms2
          ((IBox2.ofRat (10 * ((jc : ℤ) + 20) * hNum) hDen).sub (IBox2.ofInt 9))
          (IBox2.ofRat (10 * 2048 * hNum) hDen) moms).length),
          ((stepMoms2 ((IBox2.ofRat (10 * ((jc : ℤ) + 20) * hNum) hDen).sub (IBox2.ofInt 9))
            (IBox2.ofRat (10 * 2048 * hNum) hDen) moms)[p]'hp).mem
            (∑ r ∈ Finset.Ico a b,
              ((10 * radialU r) ^ (k0 + 1)) * (((r : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ p) := by
        intro p hp
        have hs := mem_stepMoms2 hcBox hdBox moms
          (fun q => ∑ r ∈ Finset.Ico a b,
            ((10 * radialU r) ^ k0) * (((r : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ q) 0
          (fun i hi => by simpa only [zero_add] using hmoms i hi) p hp
        have hcomb :
            10 * radialU jc * (∑ r ∈ Finset.Ico a b, (10 * radialU r) ^ k0 * (((r : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ p) +
            10 * (2048 : ℝ) * (trialMesh : ℝ) *
              (∑ r ∈ Finset.Ico a b, (10 * radialU r) ^ k0 * (((r : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ (p + 1)) =
            ∑ r ∈ Finset.Ico a b, (10 * radialU r) ^ (k0 + 1) * (((r : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ p := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          have hlin : 10 * radialU jc + 10 * (2048 : ℝ) * (trialMesh : ℝ) * (((r : ℝ) - (jc : ℝ)) / (2048 : ℝ)) =
              10 * radialU r := by unfold radialU; ring
          rw [pow_succ, pow_succ]
          calc 10 * radialU jc * ((10 * radialU r) ^ k0 * (((r : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ p) +
              10 * (2048 : ℝ) * (trialMesh : ℝ) *
                ((10 * radialU r) ^ k0 * ((((r : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ p * (((r : ℝ) - (jc : ℝ)) / (2048 : ℝ))))
              = (10 * radialU jc + 10 * (2048 : ℝ) * (trialMesh : ℝ) * (((r : ℝ) - (jc : ℝ)) / (2048 : ℝ))) *
                ((10 * radialU r) ^ k0 * (((r : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ p) := by ring
            _ = 10 * radialU r * ((10 * radialU r) ^ k0 * (((r : ℝ) - (jc : ℝ)) / (2048 : ℝ)) ^ p) := by rw [hlin]
            _ = _ := by ring
        simpa only [zero_add, hcomb] using hs
      have huPow_next : (uPow.mulFast (IBox2.ofRat
          (intMaxFast (Int.natAbs (10 * ((a : ℤ) + 20) * hNum - 9 * hDen))
            (Int.natAbs (10 * (((b - 1 : ℕ) : ℤ) + 20) * hNum - 9 * hDen))) hDen)).mem
          (((b - a : ℕ) : ℝ) * M_u ^ (k0 + 1)) := by
        have hm := IBox2.mem_mulFast huPow huMax
        have heq : ((b - a : ℕ) : ℝ) * M_u ^ k0 * M_u = ((b - a : ℕ) : ℝ) * M_u ^ (k0 + 1) := by
          rw [pow_succ]; ring
        rwa [heq] at hm
      have ih := mem_evalQBlockDegsAux hab hlo hhi hblen hbasis rem (k0 + 1)
        (stepMoms2 ((IBox2.ofRat (10 * ((jc : ℤ) + 20) * hNum) hDen).sub (IBox2.ofInt 9))
          (IBox2.ofRat (10 * 2048 * hNum) hDen) moms)
        (uPow.mulFast (IBox2.ofRat
          (intMaxFast (Int.natAbs (10 * ((a : ℤ) + 20) * hNum - 9 * hDen))
            (Int.natAbs (10 * (((b - 1 : ℕ) : ℤ) + 20) * hNum - 9 * hDen))) hDen))
        (by rw [hstep_len]; omega) hstep_moms huPow_next
      refine ⟨by rw [List.length_cons, ih.1], fun k hk => ?_⟩
      cases k with
      | zero => simpa only [List.getD_cons_zero, add_zero] using hhead
      | succ j =>
          have hidx : k0 + (j + 1) = k0 + 1 + j := by omega
          simpa only [List.getD_cons_succ, hidx] using ih.2 j (Nat.lt_of_succ_lt_succ hk)

/-- Inductive soundness of `evalPBlocksFold` over a contiguous chain of certified `P`-blocks. -/
lemma mem_evalPBlocksFold {C m : ℕ} {basis : List CBox2} (hblen : basis.length = 26)
    (hbasis : ∀ n (hn : n < 26),
      (basis[n]'(by omega)).mem ((wNeg m * (2048 : ℂ)) ^ n / (Nat.factorial n : ℂ))) :
    ∀ (blocks : List (ℕ × ℕ × ℕ × List IBox2)) (a0 a1 : ℕ) (init : List CBox2),
      init.length = 13 →
      (∀ e < 13, (init.getD e (CBox2.ofIBox (IBox2.ofInt 0))).mem
        (∑ j ∈ Finset.Ico a0 a1,
          (((4 * normWeight C j * (10 * (trialCellMidpoint j : ℝ)) ^ e) : ℝ) : ℂ) *
            Complex.exp (wNeg m * (j : ℂ)))) →
      ∀ (aEnd : ℕ),
      (∀ blk ∈ blocks, blk.2.2.1 ≤ blk.1 + 2048 ∧ blk.2.1 ≤ blk.2.2.1 + 2048 + 1 ∧
        blk.2.2.2.length = 38 ∧
        ∀ p (hp : p < blk.2.2.2.length), (blk.2.2.2[p]'hp).mem
          (∑ j ∈ Finset.Ico blk.1 blk.2.1,
            (4 * normWeight C j) * (((j : ℝ) - (blk.2.2.1 : ℝ)) / (2048 : ℝ)) ^ p)) →
      (a0 ≤ a1 ∧ (blocks.foldl (fun cur blk => if cur = blk.1 ∧ blk.1 ≤ blk.2.1 then blk.2.1 else 9999999) a1 = aEnd ∧ aEnd ≤ 98264)) →
      (evalPBlocksFold basis (remBoxForM m) m blocks init).length = 13 ∧
      ∀ e < 13, ((evalPBlocksFold basis (remBoxForM m) m blocks init).getD e (CBox2.ofIBox (IBox2.ofInt 0))).mem
        (∑ j ∈ Finset.Ico a0 aEnd,
          (((4 * normWeight C j * (10 * (trialCellMidpoint j : ℝ)) ^ e) : ℝ) : ℂ) *
            Complex.exp (wNeg m * (j : ℂ)))
  | [], a0, a1, init, hilen, hinit, aEnd, _, ⟨_, hchain, _⟩ => by
      simp only [List.foldl_nil] at hchain; subst hchain
      exact ⟨hilen, hinit⟩
  | (a, b, jc, moms) :: rest, a0, a1, init, hilen, hinit, aEnd, hblks, ⟨ha01, hchain, haEnd⟩ => by
      simp only [List.foldl_cons] at hchain
      have hcond : a1 = a ∧ a ≤ b := by
        by_contra h
        have hbad : (if a1 = a ∧ a ≤ b then b else 9999999) = 9999999 := if_neg h
        rw [hbad] at hchain
        have hstay : ∀ (L : List (ℕ × ℕ × ℕ × List IBox2)) (x : ℕ), 9999999 ≤ x →
            9999999 ≤ L.foldl (fun cur blk => if cur = blk.1 ∧ blk.1 ≤ blk.2.1 then blk.2.1 else 9999999) x := by
          intro L; induction L with
          | nil => intro x hx; exact hx
          | cons hd tl iht =>
              intro x hx; simp only [List.foldl_cons]
              apply iht; split_ifs with hc
              · omega
              · exact le_rfl
        have hge := hstay rest 9999999 le_rfl
        omega
      rcases hcond with ⟨ha1, hab⟩
      subst a1
      simp only [hab, and_self, ↓reduceIte] at hchain
      have hhd := hblks (a, b, jc, moms) (by simp)
      dsimp only at hhd
      have hmlen : moms.length = 38 := hhd.2.2.1
      have hblk := mem_evalPBlockDegsAux (C := C) (a := a) (b := b) (jc := jc) (m := m)
        hhd.1 hhd.2.1 hblen hbasis 13 0 moms (by omega)
        (fun p hp => by simpa only [pow_zero, mul_one] using hhd.2.2.2 p (by omega))
      have hadd := addCBoxLists_getD hilen hblk.1 hinit
        (fun e he => by simpa only [zero_add] using hblk.2 e he)
      have hmerge : ∀ e < 13,
          ((addCBoxLists init (evalPBlockDegsAux basis (CBox2.expNegRoot2 65536 m jc 1 4000)
            (remBoxForM m) (IBox2.expSplit2 (-(jc : ℤ)) 4000)
            (IBox2.ofRat (10 * (2 * (jc : ℤ) + 1) * 2742997) (2 * (2624989 * 98304)))
            (IBox2.ofRat (10 * 2048 * 2742997) (2624989 * 98304)) 13 moms)).getD e
            (CBox2.ofIBox (IBox2.ofInt 0))).mem
          (∑ j ∈ Finset.Ico a0 b,
            (((4 * normWeight C j * (10 * (trialCellMidpoint j : ℝ)) ^ e) : ℝ) : ℂ) *
              Complex.exp (wNeg m * (j : ℂ))) := by
        intro e he
        have h := hadd.2 e he
        rwa [Finset.sum_Ico_consecutive _ ha01 hab] at h
      simpa only [evalPBlocksFold, List.foldl_cons] using
        mem_evalPBlocksFold hblen hbasis rest a0 b _ hadd.1 hmerge aEnd
          (fun blk hmem => hblks blk (List.mem_cons_of_mem _ hmem))
          ⟨le_trans ha01 hab, hchain, haEnd⟩

/-- Inductive soundness of `evalQBlocksFold` over a contiguous chain of certified `Q`-blocks. -/
lemma mem_evalQBlocksFoldAux {m : ℕ} {basis : List CBox2} (hblen : basis.length = 26)
    (hbasis : ∀ n (hn : n < 26),
      (basis[n]'(by omega)).mem ((wPos m * (2048 : ℂ)) ^ n / (Nat.factorial n : ℂ))) :
    ∀ (blocks : List (ℕ × ℕ × ℕ × List IBox2)) (a0 a1 : ℕ) (init : List CBox2),
      init.length = 13 →
      (∀ k < 13, (init.getD k (CBox2.ofIBox (IBox2.ofInt 0))).mem
        (∑ r ∈ Finset.Ico a0 a1,
          (((10 * radialU r) ^ k : ℝ) : ℂ) * Complex.exp (wPos m * (r : ℂ)))) →
      ∀ (aEnd : ℕ),
      (∀ blk ∈ blocks, blk.1 < blk.2.1 ∧ blk.2.2.1 ≤ blk.1 + 2048 ∧ blk.2.1 ≤ blk.2.2.1 + 2048 + 1 ∧
        blk.2.2.2.length = 38 ∧
        ∀ p (hp : p < blk.2.2.2.length), (blk.2.2.2[p]'hp).mem
          (∑ r ∈ Finset.Ico blk.1 blk.2.1,
            (((r : ℝ) - (blk.2.2.1 : ℝ)) / (2048 : ℝ)) ^ p)) →
      (a0 ≤ a1 ∧ (blocks.foldl (fun cur blk => if cur = blk.1 ∧ blk.1 < blk.2.1 then blk.2.1 else 9999999) a1 = aEnd ∧ aEnd ≤ 98264)) →
      let hNum : ℤ := 2742997
      let hDen : ℤ := 2624989 * 98304
      let dBox := IBox2.ofRat (10 * 2048 * hNum) hDen
      let res := blocks.foldl (fun acc blk =>
        let a := blk.1; let b := blk.2.1; let jc := blk.2.2.1; let moms := blk.2.2.2
        let z_jc := CBox2.expPosConjRoot2 65536 m jc 1 4000
        let expPos := IBox2.expSplit2 (jc : ℤ) 4000
        let cBox := (IBox2.ofRat (10 * ((jc : ℤ) + 20) * hNum) hDen).sub (IBox2.ofInt 9)
        let ua : ℤ := Int.natAbs (10 * ((a : ℤ) + 20) * hNum - 9 * hDen)
        let ub : ℤ := Int.natAbs (10 * (((b - 1 : ℕ) : ℤ) + 20) * hNum - 9 * hDen)
        let uMaxBox := IBox2.ofRat (intMaxFast ua ub) hDen
        let uPow0 := IBox2.ofInt (Int.ofNat (Nat.sub b a))
        addCBoxLists acc (evalQBlockDegsAux basis z_jc (remBoxForM m) expPos cBox dBox uMaxBox 13 moms uPow0)) init
      res.length = 13 ∧
      ∀ k < 13, (res.getD k (CBox2.ofIBox (IBox2.ofInt 0))).mem
        (∑ r ∈ Finset.Ico a0 aEnd,
          (((10 * radialU r) ^ k : ℝ) : ℂ) * Complex.exp (wPos m * (r : ℂ)))
  | [], a0, a1, init, hilen, hinit, aEnd, _, ⟨_, hchain, _⟩ => by
      simp only [List.foldl_nil] at hchain; subst hchain
      exact ⟨hilen, hinit⟩
  | (a, b, jc, moms) :: rest, a0, a1, init, hilen, hinit, aEnd, hblks, ⟨ha01, hchain, haEnd⟩ => by
      simp only [List.foldl_cons] at hchain
      have hcond : a1 = a ∧ a < b := by
        by_contra h
        have hbad : (if a1 = a ∧ a < b then b else 9999999) = 9999999 := if_neg h
        rw [hbad] at hchain
        have hstay : ∀ (L : List (ℕ × ℕ × ℕ × List IBox2)) (x : ℕ), 9999999 ≤ x →
            9999999 ≤ L.foldl (fun cur blk => if cur = blk.1 ∧ blk.1 < blk.2.1 then blk.2.1 else 9999999) x := by
          intro L; induction L with
          | nil => intro x hx; exact hx
          | cons hd tl iht =>
              intro x hx; simp only [List.foldl_cons]
              apply iht; split_ifs with hc
              · omega
              · exact le_rfl
        have hge := hstay rest 9999999 le_rfl
        omega
      rcases hcond with ⟨ha1, hab⟩
      subst a1
      simp only [hab, and_self, ↓reduceIte] at hchain
      have hhd := hblks (a, b, jc, moms) (by simp)
      dsimp only at hhd
      have huPow0 : (IBox2.ofInt (Int.ofNat (Nat.sub b a))).mem
          (((b - a : ℕ) : ℝ) * (max |10 * radialU a| |10 * radialU (b - 1)|) ^ 0) := by
        simpa only [pow_zero, mul_one, Int.ofNat_eq_natCast, Int.cast_natCast] using IBox2.mem_ofInt (Int.ofNat (Nat.sub b a))
      have hmlen : moms.length = 38 := hhd.2.2.2.1
      have hblk := mem_evalQBlockDegsAux (a := a) (b := b) (jc := jc) (m := m)
        hab hhd.2.1 hhd.2.2.1 hblen hbasis 13 0 moms (IBox2.ofInt (Int.ofNat (Nat.sub b a))) (by omega)
        (fun p hp => by simpa only [pow_zero, one_mul] using hhd.2.2.2.2 p (by omega)) huPow0
      have hadd := addCBoxLists_getD hilen hblk.1 hinit
        (fun k hk => by simpa only [zero_add] using hblk.2 k hk)
      have hmerge : ∀ k < 13,
          ((addCBoxLists init (evalQBlockDegsAux basis (CBox2.expPosConjRoot2 65536 m jc 1 4000)
            (remBoxForM m) (IBox2.expSplit2 (jc : ℤ) 4000)
            ((IBox2.ofRat (10 * ((jc : ℤ) + 20) * 2742997) (2624989 * 98304)).sub (IBox2.ofInt 9))
            (IBox2.ofRat (10 * 2048 * 2742997) (2624989 * 98304))
            (IBox2.ofRat (intMaxFast (Int.natAbs (10 * ((a : ℤ) + 20) * 2742997 - 9 * (2624989 * 98304)))
              (Int.natAbs (10 * (((b - 1 : ℕ) : ℤ) + 20) * 2742997 - 9 * (2624989 * 98304)))) (2624989 * 98304))
            13 moms (IBox2.ofInt (Int.ofNat (Nat.sub b a))))).getD k
            (CBox2.ofIBox (IBox2.ofInt 0))).mem
          (∑ r ∈ Finset.Ico a0 b,
            (((10 * radialU r) ^ k : ℝ) : ℂ) * Complex.exp (wPos m * (r : ℂ))) := by
        intro k hk
        have h := hadd.2 k hk
        rwa [Finset.sum_Ico_consecutive _ ha01 hab.le] at h
      dsimp only [List.foldl_cons]
      exact mem_evalQBlocksFoldAux hblen hbasis rest a0 b _ hadd.1 hmerge aEnd
        (fun blk hmem => hblks blk (List.mem_cons_of_mem _ hmem))
        ⟨le_trans ha01 hab.le, hchain, haEnd⟩

/-- Bridge `∑_{j < 98264}` to `4 * 10^e * shellGenPoly C e (exp(-1/4000) * ζ^m)`. -/
lemma sum_P_eq_scaled_shellGenPoly (C e m : ℕ) :
    ∑ j ∈ Finset.Ico 0 98264,
      (((4 * normWeight C j * (10 * (trialCellMidpoint j : ℝ)) ^ e) : ℝ) : ℂ) *
        Complex.exp (wNeg m * (j : ℂ)) =
    ((4 * (10 : ℝ) ^ e : ℝ) : ℂ) *
      shellGenPoly C e (Complex.exp (-((1 / 4000 : ℝ) : ℂ)) * rootOfUnity 524288 ^ m) := by
  unfold shellGenPoly genPoly
  rw [Nat.Ico_zero_eq_range, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [exp_wNeg_mul_eq]
  have hM : 8 * 65536 = 524288 := by norm_num
  rw [hM, mul_pow]
  push_cast
  ring

/-- Bridge `∑_{r ∈ Ico A B}` to `10^k * radialDFTWeight 524288 (1/4000) A B k m`. -/
lemma sum_Q_eq_scaled_radialDFTWeight (A B k m : ℕ) :
    ∑ r ∈ Finset.Ico A B,
      (((10 * radialU r) ^ k : ℝ) : ℂ) * Complex.exp (wPos m * (r : ℂ)) =
    (((10 : ℝ) ^ k : ℝ) : ℂ) * radialDFTWeight 524288 (1 / 4000) A B k m := by
  unfold radialDFTWeight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [exp_wPos_mul_eq]
  have hM : 8 * 65536 = 524288 := by norm_num
  rw [hM, mul_pow, mul_pow, ← Complex.exp_nat_mul]
  push_cast
  have hexp : Complex.exp (((r : ℂ) * (1 / 4000 : ℂ))) = ((Real.exp ((r : ℝ) * (1 / 4000 : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  simp only [hexp]; ring

lemma mem_uNegBox (m : ℕ) :
    (⟨IBox2.ofRat (-2048) 4000, IBox2.pi.mulFast (IBox2.ofRat (2 * (m : ℤ)) 256)⟩ : CBox2).mem
      (wNeg m * (2048 : ℂ)) := by
  unfold CBox2.mem wNeg
  refine ⟨?_, ?_⟩
  · simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero]
    have h := IBox2.mem_ofRat (-2048) (den := 4000) (by norm_num)
    have heq : ((-2048 : ℤ) : ℝ) / ((4000 : ℤ) : ℝ) = (-(1 / 4000 : ℝ) * 2048) := by norm_num
    rwa [heq] at h
  · simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_add]
    have h := IBox2.mem_mulFast IBox2.mem_pi (IBox2.mem_ofRat (2 * (m : ℤ)) (den := 256) (by norm_num))
    have heq : Real.pi * (((2 * (m : ℤ) : ℤ) : ℝ) / ((256 : ℤ) : ℝ)) =
        2 * Real.pi * (m : ℝ) / 524288 * 2048 := by push_cast; ring
    rwa [heq] at h

lemma mem_uPosBox (m : ℕ) :
    (⟨IBox2.ofRat 2048 4000, (IBox2.pi.mulFast (IBox2.ofRat (2 * (m : ℤ)) 256)).neg⟩ : CBox2).mem
      (wPos m * (2048 : ℂ)) := by
  unfold CBox2.mem wPos
  refine ⟨?_, ?_⟩
  · simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero]
    have h := IBox2.mem_ofRat 2048 (den := 4000) (by norm_num)
    have heq : ((2048 : ℤ) : ℝ) / ((4000 : ℤ) : ℝ) = ((1 / 4000 : ℝ) * 2048) := by norm_num
    rwa [heq] at h
  · simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_add]
    have h := IBox2.mem_neg (IBox2.mem_mulFast IBox2.mem_pi
      (IBox2.mem_ofRat (2 * (m : ℤ)) (den := 256) (by norm_num)))
    have heq : -(Real.pi * (((2 * (m : ℤ) : ℤ) : ℝ) / ((256 : ℤ) : ℝ))) =
        -(2 * Real.pi * (m : ℝ) / 524288) * 2048 := by push_cast; ring
    rwa [heq] at h

private lemma pBlocksShared_valid (C : ℕ) (hC : 46580 ≤ C) :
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

private lemma pBlocksTail68225_valid :
    ∀ blk ∈ pBlocksTail68225, blk.2.2.1 ≤ blk.1 + 2048 ∧ blk.2.1 ≤ blk.2.2.1 + 2048 + 1 ∧
      blk.2.2.2.length = 38 ∧
      ∀ p (hp : p < blk.2.2.2.length), (blk.2.2.2[p]'hp).mem
        (∑ j ∈ Finset.Ico blk.1 blk.2.1,
          (4 * normWeight 68225 j) * (((j : ℝ) - (blk.2.2.1 : ℝ)) / (2048 : ℝ)) ^ p) := by
  intro blk hmem
  simp only [pBlocksTail68225, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only; exact ⟨by omega, by omega, (mem_pMoms_mid_12 68225 (by omega)).1, (mem_pMoms_mid_12 68225 (by omega)).2⟩
  · dsimp only; exact ⟨by omega, by omega, (mem_pMoms_hi_13 68225 le_rfl).1, (mem_pMoms_hi_13 68225 le_rfl).2⟩
  · dsimp only; exact ⟨by omega, by omega, (mem_pMoms_hi_14 68225 le_rfl).1, (mem_pMoms_hi_14 68225 le_rfl).2⟩
  · dsimp only; exact ⟨by omega, by omega, (mem_pMoms_hi_15 68225 le_rfl).1, (mem_pMoms_hi_15 68225 le_rfl).2⟩
  · dsimp only; exact ⟨by omega, by omega, (mem_pMoms_hi_16 68225 le_rfl).1, (mem_pMoms_hi_16 68225 le_rfl).2⟩
  · dsimp only; exact ⟨by omega, by omega, (mem_pMoms_hi_17 68225 le_rfl).1, (mem_pMoms_hi_17 68225 le_rfl).2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_68225_18.1, mem_pMomsT_68225_18.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_68225_19.1, mem_pMomsT_68225_19.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_68225_20.1, mem_pMomsT_68225_20.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_68225_21.1, mem_pMomsT_68225_21.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_68225_22.1, mem_pMomsT_68225_22.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_68225_23.1, mem_pMomsT_68225_23.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_68225_24.1, mem_pMomsT_68225_24.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_68225_25.1, mem_pMomsT_68225_25.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_68225_26.1, mem_pMomsT_68225_26.2⟩

private lemma pBlocksTail49152_valid :
    ∀ blk ∈ pBlocksTail49152, blk.2.2.1 ≤ blk.1 + 2048 ∧ blk.2.1 ≤ blk.2.2.1 + 2048 + 1 ∧
      blk.2.2.2.length = 38 ∧
      ∀ p (hp : p < blk.2.2.2.length), (blk.2.2.2[p]'hp).mem
        (∑ j ∈ Finset.Ico blk.1 blk.2.1,
          (4 * normWeight 49152 j) * (((j : ℝ) - (blk.2.2.1 : ℝ)) / (2048 : ℝ)) ^ p) := by
  intro blk hmem
  simp only [pBlocksTail49152, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only; exact ⟨by omega, by omega, (mem_pMoms_mid_12 49152 le_rfl).1, (mem_pMoms_mid_12 49152 le_rfl).2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_49152_13.1, mem_pMomsT_49152_13.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_49152_14.1, mem_pMomsT_49152_14.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_49152_15.1, mem_pMomsT_49152_15.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_49152_16.1, mem_pMomsT_49152_16.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_49152_17.1, mem_pMomsT_49152_17.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_49152_18.1, mem_pMomsT_49152_18.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_49152_19.1, mem_pMomsT_49152_19.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_49152_20.1, mem_pMomsT_49152_20.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_49152_21.1, mem_pMomsT_49152_21.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_49152_22.1, mem_pMomsT_49152_22.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_49152_23.1, mem_pMomsT_49152_23.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_49152_24.1, mem_pMomsT_49152_24.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_49152_25.1, mem_pMomsT_49152_25.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_49152_26.1, mem_pMomsT_49152_26.2⟩

private lemma pBlocksTail46580_valid :
    ∀ blk ∈ pBlocksTail46580, blk.2.2.1 ≤ blk.1 + 2048 ∧ blk.2.1 ≤ blk.2.2.1 + 2048 + 1 ∧
      blk.2.2.2.length = 38 ∧
      ∀ p (hp : p < blk.2.2.2.length), (blk.2.2.2[p]'hp).mem
        (∑ j ∈ Finset.Ico blk.1 blk.2.1,
          (4 * normWeight 46580 j) * (((j : ℝ) - (blk.2.2.1 : ℝ)) / (2048 : ℝ)) ^ p) := by
  intro blk hmem
  simp only [pBlocksTail46580, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_46580_12.1, mem_pMomsT_46580_12.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_46580_13.1, mem_pMomsT_46580_13.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_46580_14.1, mem_pMomsT_46580_14.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_46580_15.1, mem_pMomsT_46580_15.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_46580_16.1, mem_pMomsT_46580_16.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_46580_17.1, mem_pMomsT_46580_17.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_46580_18.1, mem_pMomsT_46580_18.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_46580_19.1, mem_pMomsT_46580_19.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_46580_20.1, mem_pMomsT_46580_20.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_46580_21.1, mem_pMomsT_46580_21.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_46580_22.1, mem_pMomsT_46580_22.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_46580_23.1, mem_pMomsT_46580_23.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_46580_24.1, mem_pMomsT_46580_24.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_46580_25.1, mem_pMomsT_46580_25.2⟩
  · dsimp only; exact ⟨by omega, by omega, mem_pMomsT_46580_26.1, mem_pMomsT_46580_26.2⟩

private lemma qBlocksShell0_valid :
    ∀ blk ∈ qBlocksShell0, blk.1 < blk.2.1 ∧ blk.2.2.1 ≤ blk.1 + 2048 ∧ blk.2.1 ≤ blk.2.2.1 + 2048 + 1 ∧
      blk.2.2.2.length = 38 ∧
      ∀ p (hp : p < blk.2.2.2.length), (blk.2.2.2[p]'hp).mem
        (∑ r ∈ Finset.Ico blk.1 blk.2.1, (((r : ℝ) - (blk.2.2.1 : ℝ)) / (2048 : ℝ)) ^ p) := by
  intro blk hmem
  unfold qBlocksShell0 at hmem
  rw [List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨i, hi, rfl⟩ | hlast
  · rw [List.mem_range] at hi
    dsimp only; refine ⟨by omega, by omega, by omega, mem_unitMoms_4096.1, fun p hp => ?_⟩
    rw [show (2048 : ℝ) = ((2048 : ℕ) : ℝ) by norm_num, sum_Ico_eq_sum_range_shift (W := 2048) (by omega) (by omega) p]
    have h1 : 4096 * (i + 1) - 4096 * i = 4096 := by omega
    have h2 : 4096 * i + 2048 - 4096 * i = 2048 := by omega
    rw [h1, h2]; exact mem_unitMoms_4096.2 p hp
  · simp only [List.mem_singleton] at hlast; subst hlast
    dsimp only; refine ⟨by omega, by omega, by omega, mem_unitMoms_3181.1, fun p hp => ?_⟩
    rw [show (2048 : ℝ) = ((2048 : ℕ) : ℝ) by norm_num, sum_Ico_eq_sum_range_shift (W := 2048) (by omega) (by omega) p]
    exact mem_unitMoms_3181.2 p hp

private lemma qBlocksShell1_valid :
    ∀ blk ∈ qBlocksShell1, blk.1 < blk.2.1 ∧ blk.2.2.1 ≤ blk.1 + 2048 ∧ blk.2.1 ≤ blk.2.2.1 + 2048 + 1 ∧
      blk.2.2.2.length = 38 ∧
      ∀ p (hp : p < blk.2.2.2.length), (blk.2.2.2[p]'hp).mem
        (∑ r ∈ Finset.Ico blk.1 blk.2.1, (((r : ℝ) - (blk.2.2.1 : ℝ)) / (2048 : ℝ)) ^ p) := by
  intro blk hmem
  simp only [qBlocksShell1, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · dsimp only; refine ⟨by omega, by omega, by omega, mem_unitMoms_4096.1, fun p hp => ?_⟩
    rw [show (2048 : ℝ) = ((2048 : ℕ) : ℝ) by norm_num, sum_Ico_eq_sum_range_shift (W := 2048) (by omega) (by omega) p]
    exact mem_unitMoms_4096.2 p hp
  · dsimp only; refine ⟨by omega, by omega, by omega, mem_unitMoms_2306.1, fun p hp => ?_⟩
    rw [show (2048 : ℝ) = ((2048 : ℕ) : ℝ) by norm_num, sum_Ico_eq_sum_range_shift (W := 2048) (by omega) (by omega) p]
    exact mem_unitMoms_2306.2 p hp

private lemma qBlocksShell2_valid :
    ∀ blk ∈ qBlocksShell2, blk.1 < blk.2.1 ∧ blk.2.2.1 ≤ blk.1 + 2048 ∧ blk.2.1 ≤ blk.2.2.1 + 2048 + 1 ∧
      blk.2.2.2.length = 38 ∧
      ∀ p (hp : p < blk.2.2.2.length), (blk.2.2.2[p]'hp).mem
        (∑ r ∈ Finset.Ico blk.1 blk.2.1, (((r : ℝ) - (blk.2.2.1 : ℝ)) / (2048 : ℝ)) ^ p) := by
  intro blk hmem
  simp only [qBlocksShell2, List.mem_singleton] at hmem; subst hmem
  dsimp only; refine ⟨by omega, by omega, by omega, mem_unitMoms_2665.1, fun p hp => ?_⟩
  rw [show (2048 : ℝ) = ((2048 : ℕ) : ℝ) by norm_num, sum_Ico_eq_sum_range_shift (W := 2048) (by omega) (by omega) p]
  exact mem_unitMoms_2665.2 p hp

private lemma zero13_mem_empty (a : ℕ) :
    (List.replicate 13 (CBox2.ofIBox (IBox2.ofInt 0))).length = 13 ∧
    ∀ k < 13, ((List.replicate 13 (CBox2.ofIBox (IBox2.ofInt 0))).getD k (CBox2.ofIBox (IBox2.ofInt 0))).mem
      (∑ _r ∈ Finset.Ico a a, (0 : ℂ)) := by
  refine ⟨by simp, fun k hk => ?_⟩
  rw [Finset.Ico_self, Finset.sum_empty, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
  simpa using CBox2.mem_ofIBox (IBox2.mem_ofInt 0)

/-- Master soundness theorem for `evalAllShellsAtFreq2`: encloses `threeShellFreqRe m` for every `m`. -/
theorem mem_evalAllShellsAtFreq2 (m : ℕ) :
    (evalAllShellsAtFreq2 m).mem (threeShellFreqRe m) := by
  unfold evalAllShellsAtFreq2 threeShellFreqRe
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
  have hz := zero13_mem_empty 0
  have hPsh : ∀ C (hC : 46580 ≤ C),
      (evalPBlocksFold basisP (remBoxForM m) m pBlocksShared (List.replicate 13 (CBox2.ofIBox (IBox2.ofInt 0)))).length = 13 ∧
      ∀ e < 13, ((evalPBlocksFold basisP (remBoxForM m) m pBlocksShared (List.replicate 13 (CBox2.ofIBox (IBox2.ofInt 0)))).getD e
        (CBox2.ofIBox (IBox2.ofInt 0))).mem
        (∑ j ∈ Finset.Ico 0 46580,
          (((4 * normWeight C j * (10 * (trialCellMidpoint j : ℝ)) ^ e) : ℝ) : ℂ) * Complex.exp (wNeg m * (j : ℂ))) := by
    intro C hC
    exact mem_evalPBlocksFold hbP_len hbP pBlocksShared 0 0 _ hz.1
      (fun e he => by simpa [Finset.Ico_self] using hz.2 e he) 46580
      (pBlocksShared_valid C hC) ⟨le_rfl, by decide, by omega⟩
  have hP0 := mem_evalPBlocksFold hbP_len hbP pBlocksTail68225 0 46580 _
    (hPsh 68225 (by omega)).1 (hPsh 68225 (by omega)).2 98264 pBlocksTail68225_valid ⟨by omega, by decide, le_rfl⟩
  have hP1 := mem_evalPBlocksFold hbP_len hbP pBlocksTail49152 0 46580 _
    (hPsh 49152 (by omega)).1 (hPsh 49152 (by omega)).2 98264 pBlocksTail49152_valid ⟨by omega, by decide, le_rfl⟩
  have hP2 := mem_evalPBlocksFold hbP_len hbP pBlocksTail46580 0 46580 _
    (hPsh 46580 le_rfl).1 (hPsh 46580 le_rfl).2 98264 pBlocksTail46580_valid ⟨by omega, by decide, le_rfl⟩
  have hQ0 := mem_evalQBlocksFoldAux hbQ_len hbQ qBlocksShell0 0 0 _ hz.1
    (fun k hk => by simpa [Finset.Ico_self] using hz.2 k hk) 89197 qBlocksShell0_valid ⟨le_rfl, by decide, by omega⟩
  have hQ1 := mem_evalQBlocksFoldAux hbQ_len hbQ qBlocksShell1 89197 89197 _ (zero13_mem_empty 89197).1
    (fun k hk => by simpa [Finset.Ico_self] using (zero13_mem_empty 89197).2 k hk) 95599 qBlocksShell1_valid ⟨le_rfl, by decide, by omega⟩
  have hQ2 := mem_evalQBlocksFoldAux hbQ_len hbQ qBlocksShell2 95599 95599 _ (zero13_mem_empty 95599).1
    (fun k hk => by simpa [Finset.Ico_self] using (zero13_mem_empty 95599).2 k hk) 98264 qBlocksShell2_valid ⟨le_rfl, by decide, le_rfl⟩
  have hs0 := mem_evalRescaledTable2 (M := 524288) (σ := 1 / 4000) (A := 0) (B_end := 89197) (C := 68225) (m := m)
    (fun k hk => by rw [← sum_Q_eq_scaled_radialDFTWeight]; exact hQ0.2 k hk)
    (fun e he => by rw [← sum_P_eq_scaled_shellGenPoly]; exact hP0.2 e he)
  have hs1 := mem_evalRescaledTable2 (M := 524288) (σ := 1 / 4000) (A := 89197) (B_end := 95599) (C := 49152) (m := m)
    (fun k hk => by rw [← sum_Q_eq_scaled_radialDFTWeight]; exact hQ1.2 k hk)
    (fun e he => by rw [← sum_P_eq_scaled_shellGenPoly]; exact hP1.2 e he)
  have hs2 := mem_evalRescaledTable2 (M := 524288) (σ := 1 / 4000) (A := 95599) (B_end := 98264) (C := 46580) (m := m)
    (fun k hk => by rw [← sum_Q_eq_scaled_radialDFTWeight]; exact hQ2.2 k hk)
    (fun e he => by rw [← sum_P_eq_scaled_shellGenPoly]; exact hP2.2 e he)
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

/-- Certify a single frequency `m` by `checkBoxSub (evalAllShellsAtFreq2 m) target = true`. -/
lemma certify_freq_box {m : ℕ} {target : IBox2}
    (hchk : checkBoxSub (evalAllShellsAtFreq2 m) target = true) :
    target.mem (threeShellFreqRe m) :=
  mem_of_checkBoxSub (mem_evalAllShellsAtFreq2 m) hchk

/-- Soundness of `evalP0Blocks` for `4 * shellGenPoly C 0 (exp(-1/4000) * ζ^m)`. -/
theorem mem_evalP0Blocks {C m : ℕ} (blocks : List (ℕ × ℕ × ℕ × List IBox2))
    (hblks : ∀ blk ∈ blocks, blk.2.2.1 ≤ blk.1 + 2048 ∧ blk.2.1 ≤ blk.2.2.1 + 2048 + 1 ∧
      blk.2.2.2.length = 38 ∧
      ∀ p (hp : p < blk.2.2.2.length), (blk.2.2.2[p]'hp).mem
        (∑ j ∈ Finset.Ico blk.1 blk.2.1,
          (4 * normWeight C j) * (((j : ℝ) - (blk.2.2.1 : ℝ)) / (2048 : ℝ)) ^ p))
    (hchain : blocks.foldl (fun cur blk => if cur = blk.1 ∧ blk.1 ≤ blk.2.1 then blk.2.1 else 9999999) 0 = 98264) :
    (evalP0Blocks blocks m).mem
      (((4 : ℝ) : ℂ) * shellGenPoly C 0 (Complex.exp (-((1 / 4000 : ℝ) : ℂ)) * rootOfUnity 524288 ^ m)) := by
  unfold evalP0Blocks
  set uNeg : CBox2 := ⟨IBox2.ofRat (-2048) 4000, IBox2.pi.mulFast (IBox2.ofRat (2 * (m : ℤ)) 256)⟩
  set basisP := evalBasis2 uNeg 26
  have hbP_len : basisP.length = 26 := evalBasis2_length uNeg 26
  have hbP : ∀ n (hn : n < 26), (basisP[n]'(by omega)).mem ((wNeg m * (2048 : ℂ)) ^ n / (Nat.factorial n : ℂ)) :=
    mem_evalBasis2 (mem_uNegBox m) 26
  suffices h : ∀ (L : List (ℕ × ℕ × ℕ × List IBox2)) (a1 : ℕ) (acc : CBox2),
      acc.mem (∑ j ∈ Finset.Ico 0 a1, ((4 * normWeight C j : ℝ) : ℂ) * Complex.exp (wNeg m * (j : ℂ))) →
      (∀ blk ∈ L, blk.2.2.1 ≤ blk.1 + 2048 ∧ blk.2.1 ≤ blk.2.2.1 + 2048 + 1 ∧
        blk.2.2.2.length = 38 ∧
        ∀ p (hp : p < blk.2.2.2.length), (blk.2.2.2[p]'hp).mem
          (∑ j ∈ Finset.Ico blk.1 blk.2.1,
            (4 * normWeight C j) * (((j : ℝ) - (blk.2.2.1 : ℝ)) / (2048 : ℝ)) ^ p)) →
      L.foldl (fun cur blk => if cur = blk.1 ∧ blk.1 ≤ blk.2.1 then blk.2.1 else 9999999) a1 = 98264 →
      (L.foldl (fun acc blk =>
        let jc := blk.2.2.1; let moms := blk.2.2.2
        let z_jc := CBox2.expNegRoot2 65536 m jc 1 4000
        let expNeg := IBox2.expSplit2 (-(jc : ℤ)) 4000
        let err := errFromBoxes (remBoxForM m) expNeg (moms.getD 0 (IBox2.ofInt 0))
        acc.add (evalBlockFromBasis2 z_jc moms basisP err)) acc).mem
        (∑ j ∈ Finset.Ico 0 98264, ((4 * normWeight C j : ℝ) : ℂ) * Complex.exp (wNeg m * (j : ℂ))) by
    have hres := h blocks 0 (CBox2.ofIBox (IBox2.ofInt 0))
      (by simpa [Finset.Ico_self] using CBox2.mem_ofIBox (IBox2.mem_ofInt 0)) hblks hchain
    have hbridge := sum_P_eq_scaled_shellGenPoly C 0 m
    simp only [pow_zero, mul_one] at hbridge
    rwa [hbridge] at hres
  intro L
  induction L with
  | nil =>
      intro a1 acc hacc _ hch
      simp only [List.foldl_nil] at hch ⊢; subst hch; exact hacc
  | cons hd tl ih =>
      rcases hd with ⟨a, b, jc, moms⟩
      intro a1 acc hacc hL hch
      simp only [List.foldl_cons] at hch ⊢
      have hcond : a1 = a ∧ a ≤ b := by
        by_contra h
        have hbad : (if a1 = a ∧ a ≤ b then b else 9999999) = 9999999 := if_neg h
        rw [hbad] at hch
        have hstay : ∀ (R : List (ℕ × ℕ × ℕ × List IBox2)) (x : ℕ), 9999999 ≤ x →
            9999999 ≤ R.foldl (fun cur blk => if cur = blk.1 ∧ blk.1 ≤ blk.2.1 then blk.2.1 else 9999999) x := by
          intro R; induction R with
          | nil => intro x hx; exact hx
          | cons _ t iht => intro x hx; simp only [List.foldl_cons]; apply iht; split_ifs <;> omega
        have := hstay tl 9999999 le_rfl; omega
      rcases hcond with ⟨ha1, hab⟩
      subst a1
      simp only [hab, and_self, ↓reduceIte] at hch
      have hhd := hL (a, b, jc, moms) (by simp); dsimp only at hhd
      have hblk := (mem_evalPBlockDegsAux (C := C) (a := a) (b := b) (jc := jc) (m := m)
        hhd.1 hhd.2.1 hbP_len hbP 1 0 moms (by omega)
        (fun p hp => by simpa only [pow_zero, mul_one] using hhd.2.2.2 p (by omega))).2 0 (by omega)
      simp only [evalPBlockDegsAux, List.getD_cons_zero, add_zero, pow_zero, mul_one] at hblk
      have hadd := CBox2.mem_add hacc hblk
      rw [Finset.sum_Ico_consecutive _ (Nat.zero_le a) hab] at hadd
      exact ih b _ hadd (fun blk hmem => hL blk (List.mem_cons_of_mem _ hmem)) hch

/-- Full 27-block `P`-lists for each cap, with `evalP0Blocks` soundness. -/
def pBlocks68225 : List (ℕ × ℕ × ℕ × List IBox2) := pBlocksShared ++ pBlocksTail68225
def pBlocks49152 : List (ℕ × ℕ × ℕ × List IBox2) := pBlocksShared ++ pBlocksTail49152
def pBlocks46580 : List (ℕ × ℕ × ℕ × List IBox2) := pBlocksShared ++ pBlocksTail46580

lemma mem_evalP0_68225 (m : ℕ) :
    (evalP0Blocks pBlocks68225 m).mem
      (((4 : ℝ) : ℂ) * shellGenPoly 68225 0 (Complex.exp (-((1 / 4000 : ℝ) : ℂ)) * rootOfUnity 524288 ^ m)) :=
  mem_evalP0Blocks pBlocks68225 (fun blk hmem => by
    unfold pBlocks68225 at hmem; rw [List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact pBlocksShared_valid 68225 (by omega) blk h1
    · exact pBlocksTail68225_valid blk h2) (by decide)

lemma mem_evalP0_49152 (m : ℕ) :
    (evalP0Blocks pBlocks49152 m).mem
      (((4 : ℝ) : ℂ) * shellGenPoly 49152 0 (Complex.exp (-((1 / 4000 : ℝ) : ℂ)) * rootOfUnity 524288 ^ m)) :=
  mem_evalP0Blocks pBlocks49152 (fun blk hmem => by
    unfold pBlocks49152 at hmem; rw [List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact pBlocksShared_valid 49152 (by omega) blk h1
    · exact pBlocksTail49152_valid blk h2) (by decide)

lemma mem_evalP0_46580 (m : ℕ) :
    (evalP0Blocks pBlocks46580 m).mem
      (((4 : ℝ) : ℂ) * shellGenPoly 46580 0 (Complex.exp (-((1 / 4000 : ℝ) : ℂ)) * rootOfUnity 524288 ^ m)) :=
  mem_evalP0Blocks pBlocks46580 (fun blk hmem => by
    unfold pBlocks46580 at hmem; rw [List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact pBlocksShared_valid 46580 le_rfl blk h1
    · exact pBlocksTail46580_valid blk h2) (by decide)

end TrialIHCertLoEngine

end PrimeGap186
